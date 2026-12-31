# Maximally incompatible dichotomic qubit measurements

This repository contains Lean 4 proofs of the two main results of the paper

> Ion Nechita and Monique Laurent, *Most incompatible dichotomic qubit measurements: four and six settings via the cut polytope and the elliptope*. [arXiv:2612.36545](https://arxiv.org/abs/2612.36545)

The paper finds the most incompatible tuples of four and of six two-outcome measurements on a qubit.

This file first presents [the problem](#the-problem) and the results of the paper. It then describes the Lean code: [the statements](#the-lean-statements) of the main results, [how to check the proofs](#checking-the-proofs-on-your-computer) on your computer, and [the contents of the `lean` folder](#contents-of-the-lean-folder). It ends with a list of [conjectures](#conjectures) for eight and nine measurements, on which we welcome collaborations.

## The problem

**Measurements.** A *dichotomic measurement* on $\mathbb{C}^d$ is a pair $E=(E_+,E_-)$ of positive semidefinite matrices with $E_++E_-=I$. A $g$-tuple $(E^{(1)},\ldots,E^{(g)})$ of dichotomic measurements is *compatible* if all its members are marginals of one measurement: there are positive semidefinite matrices $J_\eta$, indexed by the sign vectors $\eta\in\lbrace\pm1\rbrace^g$ and summing to $I$, such that

```math
E^{(i)}_x=\sum_{\eta\,:\,\eta_i=x}J_\eta\qquad\text{for all } i=1,\ldots,g \text{ and } x=\pm1 .
```

**Compatibility degree.** Mixing a measurement with white noise gives $E_\pm(s)=sE_\pm+(1-s)I/2$, for $s\in[0,1]$. Every tuple is compatible at $s=0$. The *compatibility degree* $\gamma(E)$ is the largest $s$ for which the noisy tuple $(E^{(1)}(s),\ldots,E^{(g)}(s))$ is compatible, and

```math
\gamma(d,g)=\inf\bigl\{\gamma(E)\;:\;E \text{ a } g\text{-tuple of dichotomic measurements on }\mathbb{C}^d\bigr\} .
```

A tuple that attains this infimum is called *most incompatible*. The problem is to compute $\gamma(2,g)$ and to find the most incompatible tuples of qubit measurements.

**Vector problem.** A unit vector $u\in\mathbb{R}^3$ defines the *sharp* qubit measurement $E_\pm=(I\pm u\cdot\sigma)/2$ with Bloch axis $u$, where $\sigma=(\sigma_1,\sigma_2,\sigma_3)$ are the Pauli matrices. In the Bloch representation the problem becomes a question about vectors in $\mathbb{R}^3$. For $x=(x_1,\ldots,x_g)\in(\mathbb{R}^3)^g$ let

```math
L(x)=\sum_{i=1}^g\lVert x_i\rVert,\qquad
M(x)=\max_{\varepsilon\in\{\pm1\}^g}\Bigl\lVert\sum_{i=1}^g\varepsilon_ix_i\Bigr\rVert,\qquad
R_g=\max\bigl\{L(x)\;:\;x\in(\mathbb{R}^3)^g,\ M(x)\leq1\bigr\} .
```

Then

```math
\gamma(2,g)=\frac1{R_g}
```

by [BEKMN, Proposition 6.12], and if $x$ attains the maximum $R_g$, the sharp measurements along the directions of $x_1,\ldots,x_g$ form a most incompatible $g$-tuple.

**Results.**

| $g$ | $R_g$ | $\gamma(2,g)$ | Bloch axes of a most incompatible tuple | Picture |
|:---:|:---:|:---:|:---|:---:|
| 4 | $\sqrt{13}/2$ | $2/\sqrt{13}\approx0.5547$ | three coplanar lines at $60^\circ$ to each other,<br> and the line perpendicular to their plane | <img src="figures/bloch-g4.png" width="180" alt="Bloch sphere with three coplanar axes at 60 degrees to each other and the axis perpendicular to their plane"> |
| 6 | $6/\sqrt{10}$ | $\sqrt{10}/6\approx0.5270$ | the six edge directions of a regular tetrahedron:<br> $(1,\pm1,0)$, $(1,0,\pm1)$, $(0,1,\pm1)$ | <img src="figures/bloch-g6.png" width="180" alt="Bloch sphere with the six edge directions of a regular tetrahedron as axes"> |

These results first appeared as conjectures, in numerical form, in the work of Bavaresco et al. [BQGMCT]: by numerical optimization, they found the values $0.5547$ and $0.5270$ [BQGMCT, Table I] and proposed the configurations above as candidates for the most incompatible sets of four and six qubit measurements.

## The Lean statements

The definitions of $L$, $M$ and $R_g$ are in [`Basic.lean`](lean/QubitMeasurements/Basic.lean):

```lean
/-- The length sum `L(x) = ∑ᵢ ‖xᵢ‖` of a `g`-tuple of vectors in `ℝ³`. -/
noncomputable def normSum {g : ℕ} (x : Fin g → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i, ‖x i‖

/-- The largest signed sum `M(x) = max_{ε ∈ {±1}^g} ‖∑ᵢ εᵢ xᵢ‖`. -/
noncomputable def maxSignedSum {g : ℕ} (x : Fin g → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun ε : Fin g → ℤˣ => ‖∑ i, ε i • x i‖

/-- `R_g = max {L(x) : x ∈ (ℝ³)^g, M(x) ≤ 1}`; the maximum is attained by `isGreatest_R`. -/
noncomputable def R (g : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ x : Fin g → EuclideanSpace ℝ (Fin 3), maxSignedSum x ≤ 1 ∧ normSum x = r}
```

The keyword `noncomputable` means that Lean does not produce a program that evaluates the definition, because it uses real square roots, maxima or suprema, which Mathlib defines without an algorithm. The definitions are still exact, and the keyword adds no assumption to the proofs.

Here `ℤˣ` is the set $\lbrace1,-1\rbrace$. `R` is defined as a supremum, and the theorem `isGreatest_R` proves that it is a maximum for every $g$.

The symbol `‖v‖` is the norm that Mathlib attaches to the type of `v`. For `EuclideanSpace ℝ (Fin 3)`, it is the Euclidean norm $\sqrt{v_1^2+v_2^2+v_3^2}$, as in the definitions of $L$ and $M$ above. The type matters: for `Fin 3 → ℝ`, which is also $\mathbb{R}^3$, the same symbol means the maximum norm $\max_i|v_i|$.

The two main results are in [`MainResults.lean`](lean/QubitMeasurements/MainResults.lean):

```lean
/-- `R₄ = √13 / 2`. -/
theorem R_four : R 4 = √13 / 2
```

```lean
/-- `R₆ = 6 / √10`. -/
theorem R_six : R 6 = 6 / √10
```

**Five vectors.** [`R_five_exact`](lean/QubitMeasurements/Five.lean) gives $R_5$ in the geometric parametrization `Five.value`. [`R_five`](lean/QubitMeasurements/FiveRoot/Value.lean) proves the original conjecture that $R_5$ is the largest real root of the degree-22 polynomial in its statement.

**Optimizers.** [`R_five_optimizers`](lean/QubitMeasurements/FiveOrbit.lean) and [`R_six_optimizers`](lean/QubitMeasurements/SixOrbit.lean) characterize all maximizing tuples. A tuple is optimal exactly when it agrees with `Five.witness` or `SixVec.xtetra`, respectively, up to one orthogonal transformation, a permutation and independent sign changes. These proofs follow [Amos J. Maley, Theorems 1.1 and 6.1](https://doi.org/10.5281/zenodo.25574378) in the vector model of Ion Nechita and Monique Laurent and use their value theorem `R_six`.

### Seven settings

Amos J. Maley added the seven-setting results from [*Seven Binary Qubit Measurements: Exact White-Noise Threshold and Uniqueness*](https://doi.org/10.5281/zenodo.25737835), Theorem 1.1. The vector maximum is

```math
R_7=\frac{4}{3}+\frac{1}{\sqrt{3}},\qquad \gamma(2,7)=\frac{3}{4+\sqrt{3}}.
```

[`R_seven` and `R_seven_optimizers`](lean/QubitMeasurements/SevenResults.lean) use the definitions above. Every maximizing tuple is the normalized axes-and-diagonals witness up to a common proper rotation, permutation and independent signs. The converse is included.

[`Seven.Physical.threshold_and_unique`](lean/QubitMeasurements/Seven/TenReduced84.lean) also treats all valid binary qubit effects, including biased and unsharp effects, with fair-coin white noise. Equality holds exactly for the sharp measurements along three perpendicular axes and four body diagonals of their cube, up to the same symmetries. [Validity and noisy marginals](lean/QubitMeasurements/Seven/PhysicalEffects.lean) and [the sharp measurement orbit](lean/QubitMeasurements/Seven/PhysicalEndpoint.lean) are explicit.

The earlier proofs for two, three, four, five and six settings concern the vector problem. The operational result here concerns seven settings.

For general $g$, we welcome collaborations on formalizing the link between the vector problem and the quantum information problem of finding the most incompatible dichotomic qubit measurements, that is, the identity $\gamma(2,g)=1/R_g$ of [BEKMN, Proposition 6.12]. Quantum measurements (POVMs) are already defined in two Lean libraries, [`QuantumInfo`](https://github.com/leanprover-community/physlib/tree/master/QuantumInfo) in Physlib and [QICLean](https://github.com/LionSR/QICLean), and either or both could be the starting point.

## Checking the proofs on your computer

These steps check the values for $g=2,3,4,5,6,7$, both optimizer classifications and the seven-setting operational threshold. You need Git, an internet connection and space for Lean, Mathlib and the compiled proof modules.

1. Install Lean's version manager `elan`, following the [official instructions](https://lean-lang.org/install/). It downloads the right version of Lean (4.33.1) by itself in step 3.

2. Download this repository and go to its `lean` folder:

   ```sh
   git clone https://github.com/inechita/maximally-incompatible-dichotomic-qubit-measurements.git
   cd maximally-incompatible-dichotomic-qubit-measurements/lean
   ```

3. Download the compiled Mathlib library. Without this step, Lean compiles Mathlib itself, which takes hours.

   ```sh
   lake exe cache get
   ```

4. Check all the proofs. The seven-setting proof includes many finite certificates. A fresh build can take hours. For the earlier two-, three-, four- and six-setting results alone, use `lake build QubitMeasurements.MainResults`.

   ```sh
   lake build
   ```

   The last line should be `Build completed successfully`, with no warning about `sorry`.

5. Check that the proofs are complete and use no extra axioms:

   ```sh
   lake env lean QubitMeasurements/Audit.lean
   ```

   The output should be exactly:

   ```text
   'QubitSettings.R_two' depends on axioms: [propext, Classical.choice, Quot.sound]
   'QubitSettings.R_three' depends on axioms: [propext, Classical.choice, Quot.sound]
   'QubitSettings.R_four' depends on axioms: [propext, Classical.choice, Quot.sound]
   'QubitSettings.R_five_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
   'QubitSettings.R_five_squared_greatest' depends on axioms: [propext, Classical.choice, Quot.sound]
   'QubitSettings.R_five' depends on axioms: [propext, Classical.choice, Quot.sound]
   'QubitSettings.R_five_optimizers' depends on axioms: [propext, Classical.choice, Quot.sound]
   'QubitSettings.R_six' depends on axioms: [propext, Classical.choice, Quot.sound]
   'QubitSettings.R_six_optimizers' depends on axioms: [propext, Classical.choice, Quot.sound]
   'QubitSettings.R_six_optimizer_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
   'QubitSettings.R_seven' depends on axioms: [propext, Classical.choice, Quot.sound]
   'QubitSettings.R_seven_optimizers' depends on axioms: [propext, Classical.choice, Quot.sound]
   'QubitSettings.Seven.vector_value_and_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
   'QubitSettings.Seven.Physical.threshold_and_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
   'QubitSettings.Seven.Physical.gamma_seven' depends on axioms: [propext, Classical.choice, Quot.sound]
   'QubitSettings.Seven.Physical.optimal_effects' depends on axioms: [propext, Classical.choice, Quot.sound]
   ```

   These are the three standard axioms of Lean. An incomplete proof would show `sorryAx` in the list. The same file also restates the six values with all the definitions above written out, so you can check that they say what you expect.

### Linux builds with limited memory

After fetching the Mathlib cache, run the following from `lean/` in place of `lake build`. This needs Python 3 and `flock` from util-linux.

```sh
python3 build_serial.py
```

The helper runs the same Lake default target with one compiler at a time, `-j1` and `-DElab.async=false`. It uses the selected toolchain and a temporary directory, leaving the installation alone. After an interruption, keep the working tree, toolchain, manifest and `.lake` directory in place and repeat the command. Lake checks which products are current. Then run the audit from step 5.

Allow substantial disk space and time for the first build. During verification with pinned dependencies, asynchronous elaboration reached the memory guard on both `TenMixedWeighted` and the much smaller `TenJoint837Case3n7`. Neither stop was an operating-system out-of-memory kill. Both modules passed with synchronous elaboration, and verification continued from the successful products. These observations do not establish a minimum RAM requirement.

## Contents of the `lean` folder

| File in `lean/QubitMeasurements/` | Content |
|:---|:---|
| `Basic.lean` | definitions of $L$, $M$, $R_g$; the maximum is attained |
| `MainResults.lean` | the values of $R_g$ for $g=2,3,4,6$, all proved |
| `SevenResults.lean` | the maximum for seven settings and its optimizing tuples |
| `Seven/` and `Companion/` | vector proof, finite certificates and binary qubit measurement correspondence |
| `Conjectures.lean` | statements for $g=8,9$, **not proved**: each one ends in `sorry`; excluded from the default build |
| `AtMostThree.lean` | $R_g\leq\sqrt g$ for all $g$, with equality for $g\leq3$ |
| `FourVectors.lean` | the inequality $4L^2\leq13M^2$ for four vectors, and an optimal configuration |
| `SixVectors.lean` | the inequality $2L^2+3Q\leq9M^2$ for six vectors, where $Q=\sum_i\lVert x_i\rVert^2$, and the tetrahedral configuration |
| `CutSix/` | the lemma behind $g=6$: if $X$ is a $6\times6$ correlation matrix, then $\frac13I+\frac23X$ lies in the cut polytope |
| `FourAndSix.lean` | the maximum for $g=4$ and $g=6$, from the files above |
| `Five.lean` | exact value for five vectors in the geometric parametrization |
| `FiveRoot/Value.lean` | degree-22 greatest-root characterization of $R_5$ |
| `FiveOrbit.lean`, `SixOrbit.lean` | optimizer classifications for five and six vectors |
| `Audit.lean` | the check of step 5 |

`Conjectures.lean` is not imported by any other file and is not part of `lake build`. To check that its statements are well formed, run `lake build QubitMeasurements.Conjectures`; it reports two `sorry` warnings.

The files `CutSix/Tables.lean` and `CutSix/Data0.lean` to `CutSix/Data15.lean` contain a finite certificate produced by the script `lean/scripts/cut6_certificate.py` (Python with `numpy` and `scipy`). You do not need to run or trust the script, because Lean checks the certificate itself.

## Conjectures

Numerical optimization suggests the following values for the remaining open cases.

| $g$ | $R_g$ | $\gamma(2,g)$ | Bloch axes of the best known tuple |
|:---:|:---:|:---:|:---|
| 8 | $\approx1.922223$ | $\approx0.5202$ | no simple description known |
| 9 | $(3\sqrt6-2\sqrt3)/2\approx1.942184$ | $\approx0.5149$ | the three coordinate axes and the six face diagonals of a cube |

For $g=8$, we do not know a closed form. The values of $\gamma(2,g)$ agree with the numerical upper bounds in [BQGMCT, Table I]. For eight and nine settings, a proof that no other configuration does better remains open here.

The file [`Conjectures.lean`](lean/QubitMeasurements/Conjectures.lean) contains the precise Lean statements for these two remaining values of $R_g$, with `sorry` in place of the proofs. We welcome collaborations on this problem.

## References

[BEKMN] A. Bluhm, E. Evert, I. Klep, V. Magron, I. Nechita, *Inclusion constants for free spectrahedra with applications to quantum incompatibility*, International Mathematics Research Notices 2026(23), rnag255 (2026). [doi:10.1093/imrn/rnag255](https://doi.org/10.1093/imrn/rnag255)

[BQGMCT] J. Bavaresco, M. T. Quintino, L. Guerini, T. O. Maciel, D. Cavalcanti, M. Terra Cunha, *Most incompatible measurements for robust steering tests*, Physical Review A 96, 022110 (2017). [doi:10.1103/PhysRevA.96.022110](https://doi.org/10.1103/PhysRevA.96.022110)

[NL] I. Nechita, M. Laurent, *Most incompatible dichotomic qubit measurements: four and six settings via the cut polytope and the elliptope* (2026). [arXiv:2612.36545](https://arxiv.org/abs/2612.36545)

## License

[Apache License 2.0](LICENSE).
