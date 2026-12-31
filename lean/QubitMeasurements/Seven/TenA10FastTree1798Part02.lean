import QubitMeasurements.Seven.TenA10FastTree1798Part01

/-! Twelve-contact comparisons via unweighted exchange faces. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.A10Plain

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

theorem pooled1798B_250 : Proves book1798 ![0,22,31,5,33,7,8,9,10,11] :=
  thin safe1798_60 ![0,7,8,1,9,2,3,4,5,6] (by decide +kernel)

theorem pooled1798B_251 : Proves book1798 ![0,22,31,5,32,7,8,9,10,11] :=
  by_pair 5 4 pair1798_10 pooled1798B_249 pooled1798B_250 (by decide +kernel)

theorem pooled1798B_252 : Proves book1798 ![0,22,32,5,6,33,8,9,10,11] :=
  thin safe1798_61 ![0,9,12,2,3,13,4,5,6,7] (by decide +kernel)

theorem pooled1798B_253 : Proves book1798 ![0,22,33,28,6,7,8,9,10,11] :=
  thin safe1798_58 ![0,7,9,8,1,2,3,4,5,6] (by decide +kernel)

theorem pooled1798B_254 : Proves book1798 ![0,28,33,5,6,7,8,9,10,11] :=
  thin safe1798_55 ![0,9,11,2,3,4,5,6,7,8] (by decide +kernel)

theorem pooled1798B_255 : Proves book1798 ![0,22,33,5,6,7,8,9,10,11] :=
  by_pair 3 1 pair1798_2 pooled1798B_253 pooled1798B_254 (by decide +kernel)

theorem pooled1798B_256 : Proves book1798 ![0,22,32,5,6,7,8,9,10,11] :=
  by_pair 5 2 pair1798_10 pooled1798B_252 pooled1798B_255 (by decide +kernel)

theorem pooled1798B_257 : Proves book1798 ![0,22,31,5,6,7,8,9,10,11] :=
  by_pair 4 2 pair1798_8 pooled1798B_251 pooled1798B_256 (by decide +kernel)

theorem pooled1798B_258 : Proves book1798 ![0,31,3,5,6,7,8,9,10,11] :=
  thin safe1798_55 ![0,10,1,2,3,4,5,6,7,8] (by decide +kernel)

theorem pooled1798B_259 : Proves book1798 ![0,22,3,5,6,7,8,9,10,11] :=
  by_pair 2 1 pair1798_3 pooled1798B_257 pooled1798B_258 (by decide +kernel)

theorem pooled1798B_260 : Proves book1798 ![0,13,3,5,6,7,8,9,10,11] :=
  by_pair 0 1 pair1798_1 pooled1798B_248 pooled1798B_259 (by decide +kernel)

theorem pooled1798B_261 : Proves book1798 ![22,12,13,28,6,7,8,9,29,11] :=
  thin safe1798_32 ![14,7,8,15,2,3,4,5,16,6] (by decide +kernel)

theorem pooled1798B_262 : Proves book1798 ![22,12,13,29,23,24,8,9,10,11] :=
  thin safe1798_21 ![13,6,7,17,14,15,2,3,4,5] (by decide +kernel)

theorem pooled1798B_263 : Proves book1798 ![22,12,13,29,24,7,8,9,25,11] :=
  thin safe1798_41 ![7,5,6,10,8,1,2,3,9,4] (by decide +kernel)

theorem pooled1798B_264 : Proves book1798 ![22,12,13,29,25,7,8,9,10,26] :=
  thin safe1798_25 ![7,5,6,10,8,1,2,3,4,9] (by decide +kernel)

theorem pooled1798B_265 : Proves book1798 ![22,12,13,29,26,7,8,27,10,11] :=
  thin safe1798_52 ![7,5,6,12,10,1,2,11,3,4] (by decide +kernel)

theorem pooled1798B_266 : Proves book1798 ![22,12,44,29,27,7,8,9,10,11] :=
  thin safe1798_8 ![7,6,12,9,8,1,2,3,4,5] (by decide +kernel)

theorem pooled1798B_267 : Proves book1798 ![44,12,13,29,27,7,8,9,10,11] :=
  thin safe1798_103 ![14,6,7,10,8,1,2,3,4,5] (by decide +kernel)

theorem pooled1798B_268 : Proves book1798 ![22,12,13,29,27,7,8,9,10,11] :=
  by_pair 2 0 pair1798_5 pooled1798B_266 pooled1798B_267 (by decide +kernel)

theorem pooled1798B_269 : Proves book1798 ![22,12,13,29,26,7,8,9,10,11] :=
  by_pair 7 4 pair1798_22 pooled1798B_265 pooled1798B_268 (by decide +kernel)

theorem pooled1798B_270 : Proves book1798 ![22,12,13,29,25,7,8,9,10,11] :=
  by_pair 9 4 pair1798_21 pooled1798B_264 pooled1798B_269 (by decide +kernel)

theorem pooled1798B_271 : Proves book1798 ![22,12,13,29,24,7,8,9,10,11] :=
  by_pair 8 4 pair1798_20 pooled1798B_263 pooled1798B_270 (by decide +kernel)

theorem pooled1798B_272 : Proves book1798 ![22,12,13,29,23,7,8,9,10,11] :=
  by_pair 5 4 pair1798_19 pooled1798B_262 pooled1798B_271 (by decide +kernel)

theorem pooled1798B_273 : Proves book1798 ![23,12,13,29,6,24,8,9,10,11] :=
  thin safe1798_21 ![14,6,7,17,1,15,2,3,4,5] (by decide +kernel)

theorem pooled1798B_274 : Proves book1798 ![24,12,13,29,30,7,8,9,25,11] :=
  thin safe1798_41 ![8,5,6,10,11,1,2,3,9,4] (by decide +kernel)

theorem pooled1798B_275 : Proves book1798 ![25,12,13,29,30,7,8,9,10,26] :=
  thin safe1798_42 ![6,4,5,8,9,0,1,2,3,7] (by decide +kernel)

theorem pooled1798B_276 : Proves book1798 ![26,12,13,29,30,7,8,9,10,11] :=
  thin safe1798_38 ![10,6,7,11,12,1,2,3,4,5] (by decide +kernel)

theorem pooled1798B_277 : Proves book1798 ![25,12,13,29,30,7,8,9,10,11] :=
  by_pair 9 0 pair1798_21 pooled1798B_275 pooled1798B_276 (by decide +kernel)

theorem pooled1798B_278 : Proves book1798 ![24,12,13,29,30,7,8,9,10,11] :=
  by_pair 8 0 pair1798_20 pooled1798B_274 pooled1798B_277 (by decide +kernel)

theorem pooled1798B_279 : Proves book1798 ![24,12,13,30,6,7,8,9,25,11] :=
  thin safe1798_41 ![8,5,6,11,0,1,2,3,9,4] (by decide +kernel)

theorem pooled1798B_280 : Proves book1798 ![25,12,13,30,6,7,8,9,10,26] :=
  thin safe1798_148 ![9,5,6,11,0,1,2,3,4,10] (by decide +kernel)

theorem pooled1798B_281 : Proves book1798 ![26,12,13,30,14,15,8,9,10,11] :=
  thin safe1798_21 ![16,6,7,18,8,9,2,3,4,5] (by decide +kernel)

theorem pooled1798B_282 : Proves book1798 ![26,12,13,30,15,7,8,9,10,11] :=
  thin safe1798_38 ![10,6,7,12,8,1,2,3,4,5] (by decide +kernel)

theorem pooled1798B_283 : Proves book1798 ![26,12,13,30,14,7,8,9,10,11] :=
  by_pair 5 4 pair1798_27 pooled1798B_281 pooled1798B_282 (by decide +kernel)

theorem pooled1798B_284 : Proves book1798 ![26,12,14,30,6,7,8,9,10,11] :=
  thin safe1798_189 ![11,7,8,12,1,2,3,4,5,6] (by decide +kernel)

theorem pooled1798B_285 : Proves book1798 ![26,12,13,30,6,7,8,9,10,11] :=
  by_pair 4 2 pair1798_26 pooled1798B_283 pooled1798B_284 (by decide +kernel)

theorem pooled1798B_286 : Proves book1798 ![25,12,13,30,6,7,8,9,10,11] :=
  by_pair 9 0 pair1798_21 pooled1798B_280 pooled1798B_285 (by decide +kernel)

theorem pooled1798B_287 : Proves book1798 ![24,12,13,30,6,7,8,9,10,11] :=
  by_pair 8 0 pair1798_20 pooled1798B_279 pooled1798B_286 (by decide +kernel)

theorem pooled1798B_288 : Proves book1798 ![24,12,13,29,6,7,8,9,10,11] :=
  by_pair 4 3 pair1798_25 pooled1798B_278 pooled1798B_287 (by decide +kernel)

theorem pooled1798B_289 : Proves book1798 ![23,12,13,29,6,7,8,9,10,11] :=
  by_pair 5 0 pair1798_19 pooled1798B_273 pooled1798B_288 (by decide +kernel)

theorem pooled1798B_290 : Proves book1798 ![22,12,13,29,6,7,8,9,10,11] :=
  by_pair 4 0 pair1798_18 pooled1798B_272 pooled1798B_289 (by decide +kernel)

theorem pooled1798B_291 : Proves book1798 ![22,12,13,28,6,7,8,9,10,11] :=
  by_pair 8 3 pair1798_4 pooled1798B_261 pooled1798B_290 (by decide +kernel)

theorem pooled1798B_292 : Proves book1798 ![28,12,13,5,6,7,8,9,29,11] :=
  thin safe1798_32 ![15,7,8,1,2,3,4,5,16,6] (by decide +kernel)

theorem pooled1798B_293 : Proves book1798 ![29,12,13,16,6,7,8,9,17,11] :=
  thin safe1798_32 ![16,7,8,9,2,3,4,5,10,6] (by decide +kernel)

theorem pooled1798B_294 : Proves book1798 ![29,12,13,17,30,7,8,9,10,11] :=
  thin safe1798_38 ![11,6,7,9,12,1,2,3,4,5] (by decide +kernel)

theorem pooled1798B_295 : Proves book1798 ![30,12,13,17,14,15,8,9,10,11] :=
  thin safe1798_21 ![18,6,7,10,8,9,2,3,4,5] (by decide +kernel)

theorem pooled1798B_296 : Proves book1798 ![30,12,13,17,15,7,8,9,10,11] :=
  thin safe1798_38 ![12,6,7,9,8,1,2,3,4,5] (by decide +kernel)

theorem pooled1798B_297 : Proves book1798 ![30,12,13,17,14,7,8,9,10,11] :=
  by_pair 5 4 pair1798_27 pooled1798B_295 pooled1798B_296 (by decide +kernel)

theorem pooled1798B_298 : Proves book1798 ![30,12,14,17,6,7,8,9,10,11] :=
  thin safe1798_189 ![12,7,8,9,1,2,3,4,5,6] (by decide +kernel)

theorem pooled1798B_299 : Proves book1798 ![30,12,13,17,6,7,8,9,10,11] :=
  by_pair 4 2 pair1798_26 pooled1798B_297 pooled1798B_298 (by decide +kernel)

theorem pooled1798B_300 : Proves book1798 ![29,12,13,17,6,7,8,9,10,11] :=
  by_pair 4 0 pair1798_25 pooled1798B_294 pooled1798B_299 (by decide +kernel)

theorem pooled1798B_301 : Proves book1798 ![29,12,13,16,6,7,8,9,10,11] :=
  by_pair 8 3 pair1798_32 pooled1798B_293 pooled1798B_300 (by decide +kernel)

theorem pooled1798B_302 : Proves book1798 ![29,12,16,5,6,7,8,9,10,11] :=
  thin safe1798_33 ![9,7,8,0,1,2,3,4,5,6] (by decide +kernel)

theorem pooled1798B_303 : Proves book1798 ![29,12,13,5,6,7,8,9,10,11] :=
  by_pair 3 2 pair1798_31 pooled1798B_301 pooled1798B_302 (by decide +kernel)

theorem pooled1798B_304 : Proves book1798 ![28,12,13,5,6,7,8,9,10,11] :=
  by_pair 8 0 pair1798_4 pooled1798B_292 pooled1798B_303 (by decide +kernel)

theorem pooled1798B_305 : Proves book1798 ![22,12,13,5,6,7,8,9,10,11] :=
  by_pair 3 0 pair1798_2 pooled1798B_291 pooled1798B_304 (by decide +kernel)

theorem pooled1798B_306 : Proves book1798 ![0,12,22,28,6,7,8,9,10,11] :=
  thin safe1798_31 ![0,7,8,9,1,2,3,4,5,6] (by decide +kernel)

theorem pooled1798B_307 : Proves book1798 ![0,12,28,5,6,7,8,9,10,11] :=
  thin safe1798_30 ![0,8,9,1,2,3,4,5,6,7] (by decide +kernel)

theorem pooled1798B_308 : Proves book1798 ![0,12,22,5,6,7,8,9,10,11] :=
  by_pair 3 2 pair1798_2 pooled1798B_306 pooled1798B_307 (by decide +kernel)

theorem pooled1798B_309 : Proves book1798 ![0,12,13,5,6,7,8,9,10,11] :=
  by_pair 0 2 pair1798_1 pooled1798B_305 pooled1798B_308 (by decide +kernel)

theorem pooled1798B_310 : Proves book1798 ![22,2,13,12,23,24,8,9,10,11] :=
  thin safe1798_21 ![13,0,7,6,14,15,2,3,4,5] (by decide +kernel)

theorem pooled1798B_311 : Proves book1798 ![22,2,13,12,24,7,8,9,25,11] :=
  thin safe1798_17 ![8,0,7,6,9,2,3,4,10,5] (by decide +kernel)

theorem pooled1798B_312 : Proves book1798 ![22,2,13,12,25,7,8,9,10,26] :=
  thin safe1798_25 ![7,0,6,5,8,1,2,3,4,9] (by decide +kernel)

theorem pooled1798B_313 : Proves book1798 ![22,2,13,12,26,7,8,27,10,11] :=
  thin safe1798_26 ![7,0,6,5,8,1,2,9,3,4] (by decide +kernel)

theorem pooled1798B_314 : Proves book1798 ![22,43,44,12,27,7,8,9,10,11] :=
  thin safe1798_8 ![7,11,12,6,8,1,2,3,4,5] (by decide +kernel)

theorem pooled1798B_315 : Proves book1798 ![44,43,13,12,27,7,8,9,10,11] :=
  thin safe1798_9 ![10,9,7,6,8,1,2,3,4,5] (by decide +kernel)

theorem pooled1798B_316 : Proves book1798 ![22,43,13,12,27,7,8,9,10,11] :=
  by_pair 2 0 pair1798_5 pooled1798B_314 pooled1798B_315 (by decide +kernel)

theorem pooled1798B_317 : Proves book1798 ![43,2,13,12,27,7,8,9,10,11] :=
  thin safe1798_7 ![10,1,8,7,9,2,3,4,5,6] (by decide +kernel)

theorem pooled1798B_318 : Proves book1798 ![22,2,13,12,27,7,8,9,10,11] :=
  by_pair 1 0 pair1798_7 pooled1798B_316 pooled1798B_317 (by decide +kernel)

theorem pooled1798B_319 : Proves book1798 ![22,2,13,12,26,7,8,9,10,11] :=
  by_pair 7 4 pair1798_22 pooled1798B_313 pooled1798B_318 (by decide +kernel)

theorem pooled1798B_320 : Proves book1798 ![22,2,13,12,25,7,8,9,10,11] :=
  by_pair 9 4 pair1798_21 pooled1798B_312 pooled1798B_319 (by decide +kernel)

theorem pooled1798B_321 : Proves book1798 ![22,2,13,12,24,7,8,9,10,11] :=
  by_pair 8 4 pair1798_20 pooled1798B_311 pooled1798B_320 (by decide +kernel)

theorem pooled1798B_322 : Proves book1798 ![22,2,13,12,23,7,8,9,10,11] :=
  by_pair 5 4 pair1798_19 pooled1798B_310 pooled1798B_321 (by decide +kernel)

theorem pooled1798B_323 : Proves book1798 ![23,2,13,12,6,24,8,9,10,11] :=
  node1798B_31

theorem pooled1798B_324 : Proves book1798 ![24,2,13,12,6,7,8,9,25,11] :=
  node1798B_32

theorem pooled1798B_325 : Proves book1798 ![25,21,13,12,6,7,8,9,10,26] :=
  node1798B_34

theorem pooled1798B_326 : Proves book1798 ![26,21,13,12,14,15,8,9,10,11] :=
  thin safe1798_21 ![16,12,7,6,8,9,2,3,4,5] (by decide +kernel)

theorem pooled1798B_327 : Proves book1798 ![26,21,13,12,15,7,8,9,10,11] :=
  thin safe1798_22 ![10,9,7,6,8,1,2,3,4,5] (by decide +kernel)

theorem pooled1798B_328 : Proves book1798 ![26,21,13,12,14,7,8,9,10,11] :=
  by_pair 5 4 pair1798_27 pooled1798B_326 pooled1798B_327 (by decide +kernel)

theorem pooled1798B_329 : Proves book1798 ![26,21,14,12,6,7,8,9,10,11] :=
  thin safe1798_184 ![11,10,9,8,2,3,4,5,6,7] (by decide +kernel)

theorem pooled1798B_330 : Proves book1798 ![26,21,13,12,6,7,8,9,10,11] :=
  by_pair 4 2 pair1798_26 pooled1798B_328 pooled1798B_329 (by decide +kernel)

theorem pooled1798B_331 : Proves book1798 ![25,21,13,12,6,7,8,9,10,11] :=
  by_pair 9 0 pair1798_21 pooled1798B_325 pooled1798B_330 (by decide +kernel)

theorem pooled1798B_332 : Proves book1798 ![25,2,21,12,6,7,8,9,10,11] :=
  node1798B_33

theorem pooled1798B_333 : Proves book1798 ![25,2,13,12,6,7,8,9,10,11] :=
  by_pair 1 2 pair1798_37 pooled1798B_331 pooled1798B_332 (by decide +kernel)

theorem pooled1798B_334 : Proves book1798 ![24,2,13,12,6,7,8,9,10,11] :=
  by_pair 8 0 pair1798_20 pooled1798B_324 pooled1798B_333 (by decide +kernel)

theorem pooled1798B_335 : Proves book1798 ![23,2,13,12,6,7,8,9,10,11] :=
  by_pair 5 0 pair1798_19 pooled1798B_323 pooled1798B_334 (by decide +kernel)

theorem pooled1798B_336 : Proves book1798 ![22,2,13,12,6,7,8,9,10,11] :=
  by_pair 4 0 pair1798_18 pooled1798B_322 pooled1798B_335 (by decide +kernel)

theorem pooled1798B_337 : Proves book1798 ![0,2,22,12,6,7,8,9,10,11] :=
  node1798B_30

theorem pooled1798B_338 : Proves book1798 ![0,2,13,12,6,7,8,9,10,11] :=
  by_pair 0 2 pair1798_1 pooled1798B_336 pooled1798B_337 (by decide +kernel)

theorem pooled1798B_339 : Proves book1798 ![0,2,13,5,6,7,8,9,10,11] :=
  by_pair 1 3 pair1798_6 pooled1798B_309 pooled1798B_338 (by decide +kernel)

theorem pooled1798B_340 : Proves book1798 ![0,2,3,5,6,7,8,9,10,11] :=
  by_pair 1 2 pair1798_0 pooled1798B_260 pooled1798B_339 (by decide +kernel)

theorem face1798B : Bounded source1798 (((Finset.univ : Finset (Fin 12)).erase 4).erase 1) :=
  from_selector (![0,0,1,2,0,3,4,5,6,7,8,9] : Fin 12 → Fin 10)
    (by decide +kernel) (by decide +kernel) payable1798 pooled1798B_340

theorem pooled1798C_342 : Proves book1798 ![1,13,3,4,5,7,8,9,10,11] :=
  thin safe1798_171 ![0,10,1,2,3,4,5,6,7,8] (by decide +kernel)

theorem pooled1798C_343 : Proves book1798 ![1,12,13,4,5,7,8,9,10,11] :=
  thin safe1798_171 ![0,9,10,2,3,4,5,6,7,8] (by decide +kernel)

theorem pooled1798C_344 : Proves book1798 ![1,2,13,4,12,7,8,9,10,11] :=
  thin safe1798_172 ![0,1,9,2,8,3,4,5,6,7] (by decide +kernel)

theorem pooled1798C_345 : Proves book1798 ![1,2,13,4,5,7,8,9,10,11] :=
  by_pair 1 4 pair1798_6 pooled1798C_343 pooled1798C_344 (by decide +kernel)

theorem pooled1798C_346 : Proves book1798 ![1,2,3,4,5,7,8,9,10,11] :=
  by_pair 1 2 pair1798_0 pooled1798C_342 pooled1798C_345 (by decide +kernel)

theorem face1798C : Bounded source1798 (((Finset.univ : Finset (Fin 12)).erase 0).erase 6) :=
  from_selector (![0,0,1,2,3,4,0,5,6,7,8,9] : Fin 12 → Fin 10)
    (by decide +kernel) (by decide +kernel) payable1798 pooled1798C_346

theorem pooled1798D_348 : Proves book1798 ![13,18,4,16,6,7,8,9,17,11] :=
  thin safe1798_65 ![7,10,0,8,1,2,3,4,9,5] (by decide +kernel)

theorem pooled1798D_349 : Proves book1798 ![13,18,4,17,19,7,8,9,20,11] :=
  thin safe1798_65 ![7,10,0,9,11,2,3,4,12,5] (by decide +kernel)

theorem pooled1798D_350 : Proves book1798 ![13,18,4,17,20,7,8,9,10,11] :=
  thin safe1798_74 ![6,8,0,7,9,1,2,3,4,5] (by decide +kernel)

theorem pooled1798D_351 : Proves book1798 ![13,18,4,17,19,7,8,9,10,11] :=
  by_pair 8 4 pair1798_36 pooled1798D_349 pooled1798D_350 (by decide +kernel)

theorem pooled1798D_352 : Proves book1798 ![13,19,4,17,6,7,8,9,20,11] :=
  thin safe1798_65 ![7,11,0,9,1,2,3,4,12,5] (by decide +kernel)

theorem pooled1798D_353 : Proves book1798 ![13,20,4,17,14,15,8,9,10,11] :=
  thin safe1798_185 ![6,10,0,9,7,8,1,2,3,4] (by decide +kernel)

theorem pooled1798D_354 : Proves book1798 ![13,20,4,17,15,7,8,9,10,11] :=
  thin safe1798_71 ![6,9,0,8,7,1,2,3,4,5] (by decide +kernel)

theorem pooled1798D_355 : Proves book1798 ![13,20,4,17,14,7,8,9,10,11] :=
  by_pair 5 4 pair1798_27 pooled1798D_353 pooled1798D_354 (by decide +kernel)

theorem pooled1798D_356 : Proves book1798 ![14,20,4,17,6,7,8,9,10,11] :=
  thin safe1798_189 ![8,10,0,9,1,2,3,4,5,6] (by decide +kernel)

theorem pooled1798D_357 : Proves book1798 ![13,20,4,17,6,7,8,9,10,11] :=
  by_pair 4 0 pair1798_26 pooled1798D_355 pooled1798D_356 (by decide +kernel)

theorem pooled1798D_358 : Proves book1798 ![13,19,4,17,6,7,8,9,10,11] :=
  by_pair 8 1 pair1798_36 pooled1798D_352 pooled1798D_357 (by decide +kernel)

theorem pooled1798D_359 : Proves book1798 ![13,18,4,17,6,7,8,9,10,11] :=
  by_pair 4 1 pair1798_35 pooled1798D_351 pooled1798D_358 (by decide +kernel)

theorem pooled1798D_360 : Proves book1798 ![13,18,4,16,6,7,8,9,10,11] :=
  by_pair 8 3 pair1798_32 pooled1798D_348 pooled1798D_359 (by decide +kernel)

theorem pooled1798D_361 : Proves book1798 ![16,18,4,5,6,7,8,9,10,11] :=
  thin safe1798_64 ![9,10,1,2,3,4,5,6,7,8] (by decide +kernel)

theorem pooled1798D_362 : Proves book1798 ![13,18,4,5,6,7,8,9,10,11] :=
  by_pair 3 0 pair1798_31 pooled1798D_360 pooled1798D_361 (by decide +kernel)

theorem pooled1798D_363 : Proves book1798 ![18,3,4,5,6,7,8,9,10,11] :=
  thin safe1798_64 ![10,0,1,2,3,4,5,6,7,8] (by decide +kernel)

theorem pooled1798D_364 : Proves book1798 ![13,3,4,5,6,7,8,9,10,11] :=
  by_pair 1 0 pair1798_33 pooled1798D_362 pooled1798D_363 (by decide +kernel)

theorem pooled1798D_365 : Proves book1798 ![12,13,4,16,6,7,8,9,17,11] :=
  thin safe1798_65 ![6,7,0,8,1,2,3,4,9,5] (by decide +kernel)

theorem pooled1798D_366 : Proves book1798 ![12,13,4,17,14,15,8,9,10,11] :=
  thin safe1798_185 ![5,6,0,9,7,8,1,2,3,4] (by decide +kernel)

theorem pooled1798D_367 : Proves book1798 ![12,13,4,17,15,7,8,9,10,11] :=
  thin safe1798_38 ![6,7,0,9,8,1,2,3,4,5] (by decide +kernel)

theorem pooled1798D_368 : Proves book1798 ![12,13,4,17,14,7,8,9,10,11] :=
  by_pair 5 4 pair1798_27 pooled1798D_366 pooled1798D_367 (by decide +kernel)

theorem pooled1798D_369 : Proves book1798 ![12,14,4,17,6,7,8,9,10,11] :=
  thin safe1798_189 ![7,8,0,9,1,2,3,4,5,6] (by decide +kernel)

theorem pooled1798D_370 : Proves book1798 ![12,13,4,17,6,7,8,9,10,11] :=
  by_pair 4 1 pair1798_26 pooled1798D_368 pooled1798D_369 (by decide +kernel)

theorem pooled1798D_371 : Proves book1798 ![12,13,4,16,6,7,8,9,10,11] :=
  by_pair 8 3 pair1798_32 pooled1798D_365 pooled1798D_370 (by decide +kernel)

theorem pooled1798D_372 : Proves book1798 ![12,16,4,5,6,7,8,9,10,11] :=
  thin safe1798_187 ![8,9,0,1,2,3,4,5,6,7] (by decide +kernel)

theorem pooled1798D_373 : Proves book1798 ![12,13,4,5,6,7,8,9,10,11] :=
  by_pair 3 1 pair1798_31 pooled1798D_371 pooled1798D_372 (by decide +kernel)

theorem pooled1798D_374 : Proves book1798 ![21,13,4,12,14,15,8,9,10,11] :=
  thin safe1798_185 ![11,6,0,5,7,8,1,2,3,4] (by decide +kernel)

end

end QubitSettings.Seven.Census.Deletion.Ten.A10Plain
