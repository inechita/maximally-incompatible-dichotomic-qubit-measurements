#!/usr/bin/env python3
"""Certificate for the six-point cut lemma used by QubitMeasurements/CutSix.

Writes Tables.lean and Data0.lean ... Data15.lean into the directory given as argument
(default: QubitMeasurements/CutSix in this script's parent directory).

What is certified.  Let W be a 6x6 weight matrix all of whose cuts are nonnegative.  Then W is a
nonnegative combination of the matrices -b b^T (off the diagonal), with b an integer vector of
coordinate sum 1 of one of the types (1,1,-1,0,0,0), (1,1,1,-1,-1,0), (2,1,1,-1,-1,-1).  A state is
a set T of cuts on which W vanishes.  For each state the certificate names a vector b that is tight
on T; subtracting the largest admissible multiple of -b b^T makes a further cut m vanish.  For each
possible m it gives a balanced nonnegative integer identity between cuts, which forces more cuts to
vanish, and a permutation of {0,...,5} carrying an earlier state into the resulting set.

Nothing here is trusted: every property is re-checked by the Lean kernel (CutSix/Sound.lean).
Requires numpy and scipy (HiGHS); runs in a few seconds.
"""
import itertools, heapq, os, re, sys, time
from fractions import Fraction as Fr
from math import lcm
import numpy as np
from scipy.optimize import linprog
t0=time.time()
pairs=[(i,j) for i in range(6) for j in range(i+1,6)]
def inS(m,i): return (2*m)>>i&1
cut=np.array([[inS(m,i)^inS(m,j) for i,j in pairs] for m in range(32)])
bs=set()
for rep in [(1,1,-1,0,0,0),(1,1,1,-1,-1,0),(2,1,1,-1,-1,-1)]:
    for p in set(itertools.permutations(rep)):
        for s in itertools.product([1,-1],repeat=6):
            b=tuple(a*c for a,c in zip(p,s))
            if sum(b)==1: bs.add(b)
            if sum(b)==-1: bs.add(tuple(-a for a in b))
bs=sorted(bs)
def bS(b,m): return sum(b[i] for i in range(6) if inS(m,i))
Z=[sum(1<<m for m in range(32) if bS(b,m) in (0,1)) for b in bs]
assert all(z&1 for z in Z)
FULL=(1<<32)-1; START=1   # cut 0 is identically zero
bits=lambda T:[m for m in range(32) if T>>m&1]
sig=list(itertools.permutations(range(6)))
def image(p,m):
    S=sum(1<<p[i] for i in range(6) if inS(m,i))
    if S&1: S=63-S
    return S>>1
img=np.array([[image(p,m) for m in range(32)] for p in sig])
inv={p:k for k,p in enumerate(sig)}
invidx=[inv[tuple(sorted(range(6),key=lambda i:p[i]))] for p in sig]
pw=np.left_shift(np.int64(1),img)      # 720 x 32
cc={}
def canon(T):
    if T not in cc:
        v=pw[:,bits(T)].sum(axis=1); k=int(v.argmin()); cc[T]=(int(v[k]),k)
    return cc[T]
gc={}
def gens(T): return [k for k in range(len(bs)) if Z[k]&T==T]
def clos(T):
    if T not in gc:
        C=FULL
        for k in range(len(bs)):
            if Z[k]&T==T: C&=Z[k]
        gc[T]=C
    return gc[T]
heap=[(0,START)];choice={};pend={START}
while heap:
    _,T=heapq.heappop(heap)
    if T in choice: continue
    if T==FULL: choice[T]=None; continue
    best=None
    for k in gens(T):
        ch={canon(clos(T|1<<m))[0] for m in bits(FULL&~Z[k])}
        sc=(len([c for c in ch if c not in choice and c not in pend]),len(ch))
        if best is None or sc<best[0]: best=(sc,k,ch)
    choice[T]=best[1]
    for C in best[2]:
        if C not in choice: pend.add(C); heapq.heappush(heap,(bin(C).count('1'),C))
order=sorted(choice,key=lambda T:(-bin(T).count('1'),T)); index={T:i for i,T in enumerate(order)}
assert order[0]==FULL and order[-1]==START
def identity(Tp,C):
    a=bits(C&~Tp); b=[m for m in bits(Tp) if m]
    na,nb=len(a),len(b)
    A=np.vstack([cut[a],cut[b],-cut[b]]).T.astype(float)
    r=linprog(np.ones(na+2*nb),A_eq=A,b_eq=np.zeros(15),bounds=[(1,None)]*na+[(0,None)]*(2*nb),method='highs-ds')
    assert r.status==0
    x=[Fr(float(v)).limit_denominator(60) for v in r.x]
    d=lcm(*[v.denominator for v in x]); x=[int(v*d) for v in x]
    P=[0]*32;N=[0]*32
    for m,v in zip(a,x): P[m]=v
    for i,m in enumerate(b):
        w=x[na+i]-x[na+nb+i]
        if w>0:P[m]=w
        else:N[m]=-w
    P=np.array(P);N=np.array(N)
    assert (P@cut==N@cut).all() and all(P[m]>0 for m in a) and all(N[m]==0 or Tp>>m&1 for m in range(32))
    return P,N
states=[];mxc=0;nid=0;idc={}
usedb=sorted({k for k in choice.values() if k is not None}); bidx={k:i for i,k in enumerate(usedb)}
for i,T in enumerate(order):
    if i==0: states.append((0,[])); continue
    k=choice[T];es=[]
    assert Z[k]&T==T
    for m in reversed(bits(FULL&~Z[k])):
        Tp=T|1<<m;C=clos(Tp);cT,pk=canon(C);j=index[cT];assert j<i
        s=invidx[pk]
        assert all(C>>int(img[s][x])&1 for x in bits(cT))
        if C==Tp: P=N=np.zeros(32,int)
        else:
            if Tp not in idc: idc[Tp]=identity(Tp,C)
            P,N=idc[Tp]; nid+=1
        mxc=max(mxc,int(P.max()),int(N.max()))
        es.append((j,s,[int(v) for v in P],[int(v) for v in N]))
    states.append((bidx[k],es))
d=(dict(order=order,states=states,bs=[bs[k] for k in usedb],Zb=[Z[k] for k in usedb],sig=sig,img=img.tolist(),cut=cut.tolist()))
print('states',len(states),'edges',sum(len(e) for _,e in states),'identities',nid,'max coef',mxc,'nnz avg',np.mean([sum(v>0 for v in P)+sum(v>0 for v in N) for _,es in states for _,_,P,N in es]),'bvecs',len(usedb),'max j edges',max(len(e) for _,e in states),round(time.time()-t0,1),'s')

# ---- Lean output ----
out=sys.argv[1] if len(sys.argv)>1 else os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','QubitMeasurements','CutSix')
used=sorted({e[1] for _,es in d['states'] for e in es}); pi={p:i for i,p in enumerate(used)}
mask=sum(T<<(32*k) for k,T in enumerate(d['order']))
perm=sum(d['sig'][p][i]<<(18*k+3*i) for k,p in enumerate(used) for i in range(6))
img=sum(d['img'][p][m]<<(160*k+5*m) for k,p in enumerate(used) for m in range(32))
bt=sum((b[i]+2)<<(18*k+3*i) for k,b in enumerate(d['bs']) for i in range(6))
zt=sum(z<<(32*k) for k,z in enumerate(d['Zb']))
inS=lambda m,i:(2*m)>>i&1
V=[sum((inS(s,t//6)^inS(s,t%6))<<(12*t) for t in range(36)) for s in range(32)]
vt=sum(v<<(432*s) for s,v in enumerate(V))
print('perms used',len(used),'bvecs',len(d['bs']),'states',len(d['states']))
def lit(name,doc,x):
    return f"/-- {doc} -/\ndef {name} : ℕ :=\n  {hex(x)}\n\n"
s='''/-
Lookup tables for the certificate of the six-point cut lemma.  Generated by
`scripts/cut6_certificate.py`; every property used of them is checked by the Lean kernel.
-/
import Mathlib.Data.Nat.Notation

namespace CutSix

'''
s+=lit('maskTab','32-bit masks of tight cuts, one per certificate state',mask)
s+=lit('permTab','permutations of `{0,…,5}`: six 3-bit digits each',perm)
s+=lit('imgTab','action of the permutations on cut codes: 32 five-bit digits each',img)
s+=lit('bTab','facet vectors `b`: six 3-bit digits `bᵢ + 2` each',bt)
s+=lit('zTab','32-bit masks of the cuts on which the facet vectors are tight',zt)
s+=lit('vTab','packed separation vectors of the 32 cuts, 36 twelve-bit digits each',vt)
s+=f"/-- number of permutations in `permTab` -/\ndef nPerm : ℕ := {len(used)}\n\n/-- number of facet vectors in `bTab` -/\ndef nB : ℕ := {len(d['bs'])}\n\nend CutSix\n"
open(out+'/Tables.lean','w').write(s)
# chunks, balanced by number of edges
st=[]
for k,(q,es) in enumerate(d['states']):
    if k==0: continue
    row=[q]
    for j,p,P,N in es:
        assert max(P)<64 and max(N)<64
        row.append(j+(pi[p]<<11)+(sum(v<<(6*m) for m,v in enumerate(P))<<21)+(sum(v<<(6*m) for m,v in enumerate(N))<<213))
    st.append(row)
nch=16; tot=sum(len(r) for r in st); chunks=[[]];c=0
for r in st:
    if c>tot/nch and len(chunks)<nch: chunks.append([]);c=0
    chunks[-1].append(r);c+=len(r)
start=1
for i,ch in enumerate(chunks):
    body=",\n".join("  ["+", ".join(map(str,[r[0]]+[hex(x) for x in r[1:]]))+"]" for r in ch)
    open(out+f'/Data{i}.lean','w').write(f'''/-
Certificate states {start}–{start+len(ch)-1}.  Generated by `scripts/cut6_certificate.py`.
-/
import QubitMeasurements.CutSix.Checker

namespace CutSix

/-- certificate states {start}–{start+len(ch)-1} -/
def data{i} : List (List ℕ) := [
{body}]

set_option maxRecDepth 100000 in
theorem data{i}_ok : chunkOK {start} data{i} = true := by
  decide +kernel

theorem data{i}_length : data{i}.length = {len(ch)} := by
  decide +kernel

end CutSix
''')
    start+=len(ch)
