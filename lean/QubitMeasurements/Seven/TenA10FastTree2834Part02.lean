import QubitMeasurements.Seven.TenA10FastTree2834Part01

/-! Twelve-contact comparisons via unweighted exchange faces. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.A10Plain

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

theorem node2834A_250 : Proves book2834 ![0,42,2,35,15,5,6,7,12,10,11] :=
  by_pair 5 1 pair2834_27 node2834A_238 node2834A_249 (by decide +kernel)

theorem node2834A_251 : Proves book2834 ![0,42,2,33,15,5,6,7,12,10,11] :=
  by_pair 5 3 pair2834_11 node2834A_227 node2834A_250 (by decide +kernel)

theorem node2834A_252 : Proves book2834 ![0,42,2,33,4,5,6,7,15,10,11] :=
  thin safe2834_29 ![0,10,1,9,2,3,4,5,8,6,7] (by decide +kernel)

theorem node2834A_253 : Proves book2834 ![0,42,2,33,4,5,6,7,12,10,11] :=
  by_pair 4 8 pair2834_1 node2834A_251 node2834A_252 (by decide +kernel)

theorem node2834A_254 : Proves book2834 ![24,1,2,42,15,5,6,14,12,10,11] :=
  thin safe2834_3 ![11,0,1,12,10,2,3,9,8,6,7] (by decide +kernel)

theorem node2834A_255 : Proves book2834 ![0,1,28,42,15,5,6,24,12,10,11] :=
  thin safe2834_4 ![0,1,18,24,10,3,4,14,9,7,8] (by decide +kernel)

theorem node2834A_256 : Proves book2834 ![0,1,2,42,15,5,6,28,12,10,11] :=
  thin safe2834_5 ![0,1,2,11,9,3,4,10,8,6,7] (by decide +kernel)

theorem node2834A_257 : Proves book2834 ![0,1,2,42,15,5,6,24,12,10,11] :=
  by_pair 2 7 pair2834_4 node2834A_255 node2834A_256 (by decide +kernel)

theorem node2834A_258 : Proves book2834 ![0,1,2,42,15,5,6,14,12,10,11] :=
  by_pair 0 7 pair2834_3 node2834A_254 node2834A_257 (by decide +kernel)

theorem node2834A_259 : Proves book2834 ![24,1,2,42,15,5,6,7,14,10,11] :=
  thin safe2834_3 ![11,0,1,12,10,2,3,4,9,6,7] (by decide +kernel)

theorem node2834A_260 : Proves book2834 ![0,1,2,42,15,5,6,7,24,10,11] :=
  thin safe2834_2 ![0,1,2,12,10,4,5,6,11,8,9] (by decide +kernel)

theorem node2834A_261 : Proves book2834 ![0,1,2,42,15,5,6,7,14,10,11] :=
  by_pair 0 8 pair2834_3 node2834A_259 node2834A_260 (by decide +kernel)

theorem node2834A_262 : Proves book2834 ![0,1,2,42,15,5,6,7,12,10,11] :=
  by_pair 7 8 pair2834_2 node2834A_258 node2834A_261 (by decide +kernel)

theorem node2834A_263 : Proves book2834 ![0,1,2,42,4,5,6,7,15,10,11] :=
  thin safe2834_2 ![0,1,2,12,3,4,5,6,10,8,9] (by decide +kernel)

theorem node2834A_264 : Proves book2834 ![0,1,2,42,4,5,6,7,12,10,11] :=
  by_pair 4 8 pair2834_1 node2834A_262 node2834A_263 (by decide +kernel)

theorem node2834A_265 : Proves book2834 ![0,1,2,33,4,5,6,7,12,10,11] :=
  by_pair 1 3 pair2834_10 node2834A_253 node2834A_264 (by decide +kernel)

theorem node2834A_266 : Proves book2834 ![0,1,2,27,4,5,6,7,12,10,11] :=
  by_pair 2 3 pair2834_9 node2834A_186 node2834A_265 (by decide +kernel)

theorem node2834A_267 : Proves book2834 ![0,1,2,21,4,5,6,7,12,10,11] :=
  by_pair 0 3 pair2834_8 node2834A_185 node2834A_266 (by decide +kernel)

theorem node2834A_268 : Proves book2834 ![0,1,2,20,4,5,6,7,12,10,11] :=
  by_pair 7 3 pair2834_7 node2834A_184 node2834A_267 (by decide +kernel)

theorem node2834A_269 : Proves book2834 ![0,1,2,17,4,5,6,7,12,10,11] :=
  by_pair 4 3 pair2834_6 node2834A_169 node2834A_268 (by decide +kernel)

theorem node2834A_270 : Proves book2834 ![27,1,2,3,20,5,6,21,17,10,11] :=
  thin safe2834_80 ![14,0,1,2,11,3,4,12,9,6,7] (by decide +kernel)

theorem node2834A_271 : Proves book2834 ![0,1,33,3,20,5,6,27,17,10,11] :=
  thin safe2834_93 ![0,1,14,2,9,3,4,11,8,5,6] (by decide +kernel)

theorem node2834A_272 : Proves book2834 ![0,1,2,3,20,5,6,33,17,10,11] :=
  thin safe2834_11 ![0,1,2,3,9,4,5,10,8,6,7] (by decide +kernel)

theorem node2834A_273 : Proves book2834 ![0,1,2,3,20,5,6,27,17,10,11] :=
  by_pair 2 7 pair2834_9 node2834A_271 node2834A_272 (by decide +kernel)

theorem node2834A_274 : Proves book2834 ![0,1,2,3,20,5,6,21,17,10,11] :=
  by_pair 0 7 pair2834_8 node2834A_270 node2834A_273 (by decide +kernel)

theorem node2834A_275 : Proves book2834 ![27,1,2,3,21,5,6,7,17,10,11] :=
  thin safe2834_80 ![14,0,1,2,12,3,4,5,9,6,7] (by decide +kernel)

theorem node2834A_276 : Proves book2834 ![25,1,2,3,27,5,6,19,17,10,11] :=
  thin safe2834_80 ![13,0,1,2,14,3,4,10,9,6,7] (by decide +kernel)

theorem node2834A_277 : Proves book2834 ![0,1,33,3,27,5,6,25,17,10,11] :=
  thin safe2834_93 ![0,1,14,2,11,3,4,10,8,5,6] (by decide +kernel)

theorem node2834A_278 : Proves book2834 ![0,42,2,3,33,5,6,25,17,10,11] :=
  thin safe2834_17 ![0,10,1,2,9,3,4,8,7,5,6] (by decide +kernel)

theorem node2834A_279 : Proves book2834 ![0,1,2,3,42,5,6,25,17,10,11] :=
  thin safe2834_18 ![0,1,2,3,11,4,5,10,9,7,8] (by decide +kernel)

theorem node2834A_280 : Proves book2834 ![0,1,2,3,33,5,6,25,17,10,11] :=
  by_pair 1 4 pair2834_10 node2834A_278 node2834A_279 (by decide +kernel)

theorem node2834A_281 : Proves book2834 ![0,1,2,3,27,5,6,25,17,10,11] :=
  by_pair 2 4 pair2834_9 node2834A_277 node2834A_280 (by decide +kernel)

theorem node2834A_282 : Proves book2834 ![0,1,2,3,27,5,6,19,17,10,11] :=
  by_pair 0 7 pair2834_16 node2834A_276 node2834A_281 (by decide +kernel)

theorem node2834A_283 : Proves book2834 ![25,1,2,3,27,5,6,7,19,10,11] :=
  thin safe2834_80 ![13,0,1,2,14,3,4,5,10,6,7] (by decide +kernel)

theorem node2834A_284 : Proves book2834 ![0,1,2,3,27,5,6,7,25,10,11] :=
  thin safe2834_14 ![0,1,2,3,10,4,5,6,9,7,8] (by decide +kernel)

theorem node2834A_285 : Proves book2834 ![0,1,2,3,27,5,6,7,19,10,11] :=
  by_pair 0 8 pair2834_16 node2834A_283 node2834A_284 (by decide +kernel)

theorem node2834A_286 : Proves book2834 ![0,1,2,3,27,5,6,7,17,10,11] :=
  by_pair 7 8 pair2834_15 node2834A_282 node2834A_285 (by decide +kernel)

theorem node2834A_287 : Proves book2834 ![0,1,2,3,21,5,6,7,17,10,11] :=
  by_pair 0 4 pair2834_8 node2834A_275 node2834A_286 (by decide +kernel)

theorem node2834A_288 : Proves book2834 ![0,1,2,3,20,5,6,7,17,10,11] :=
  by_pair 7 4 pair2834_7 node2834A_274 node2834A_287 (by decide +kernel)

theorem node2834A_289 : Proves book2834 ![27,1,2,3,4,5,6,21,20,10,11] :=
  thin safe2834_27 ![12,0,1,2,3,4,5,11,10,7,8] (by decide +kernel)

theorem node2834A_290 : Proves book2834 ![0,1,2,3,4,5,6,27,20,10,11] :=
  thin safe2834_8 ![0,1,2,3,4,5,6,10,9,7,8] (by decide +kernel)

theorem node2834A_291 : Proves book2834 ![0,1,2,3,4,5,6,21,20,10,11] :=
  by_pair 0 7 pair2834_8 node2834A_289 node2834A_290 (by decide +kernel)

theorem node2834A_292 : Proves book2834 ![0,1,2,3,4,5,6,7,21,10,11] :=
  thin safe2834_6 ![0,1,2,3,4,5,6,7,10,8,9] (by decide +kernel)

theorem node2834A_293 : Proves book2834 ![0,1,2,3,4,5,6,7,20,10,11] :=
  by_pair 7 8 pair2834_7 node2834A_291 node2834A_292 (by decide +kernel)

theorem node2834A_294 : Proves book2834 ![0,1,2,3,4,5,6,7,17,10,11] :=
  by_pair 4 8 pair2834_6 node2834A_288 node2834A_293 (by decide +kernel)

theorem node2834A_295 : Proves book2834 ![0,1,2,3,4,5,6,7,12,10,11] :=
  by_pair 3 8 pair2834_5 node2834A_269 node2834A_294 (by decide +kernel)

theorem node2834A_296 : Proves book2834 ![0,1,2,3,4,5,6,7,9,10,11] :=
  by_pair 3 8 pair2834_0 node2834A_10 node2834A_295 (by decide +kernel)

theorem face2834A : Bounded source2834 ((Finset.univ : Finset (Fin 12)).erase 8) :=
  from_selector (![0,1,2,3,4,5,6,7,0,8,9,10] : Fin 12 → Fin 11)
    (by decide +kernel) (by decide +kernel) payable2834 node2834A_296

theorem node2834B_298 : Proves book2834 ![24,1,2,12,5,6,14,8,9,10,11] :=
  thin safe2834_151 ![13,0,1,9,2,3,11,5,6,7,8] (by decide +kernel)

theorem node2834B_299 : Proves book2834 ![0,1,28,12,5,6,24,8,9,10,11] :=
  thin safe2834_152 ![0,1,10,8,2,3,9,4,5,6,7] (by decide +kernel)

theorem node2834B_300 : Proves book2834 ![0,1,2,12,5,6,28,8,9,10,11] :=
  thin safe2834_174 ![0,1,2,9,3,4,10,5,6,7,8] (by decide +kernel)

theorem node2834B_301 : Proves book2834 ![0,1,2,12,5,6,24,8,9,10,11] :=
  by_pair 2 6 pair2834_4 node2834B_299 node2834B_300 (by decide +kernel)

theorem node2834B_302 : Proves book2834 ![0,1,2,12,5,6,14,8,9,10,11] :=
  by_pair 0 6 pair2834_3 node2834B_298 node2834B_301 (by decide +kernel)

theorem node2834B_303 : Proves book2834 ![24,1,2,14,5,6,7,8,9,10,11] :=
  thin safe2834_151 ![13,0,1,11,2,3,4,5,6,7,8] (by decide +kernel)

theorem node2834B_304 : Proves book2834 ![0,1,2,24,5,6,7,8,9,10,11] :=
  thin safe2834_150 ![0,1,2,10,3,4,5,6,7,8,9] (by decide +kernel)

theorem node2834B_305 : Proves book2834 ![0,1,2,14,5,6,7,8,9,10,11] :=
  by_pair 0 3 pair2834_3 node2834B_303 node2834B_304 (by decide +kernel)

theorem node2834B_306 : Proves book2834 ![0,1,2,12,5,6,7,8,9,10,11] :=
  by_pair 6 3 pair2834_2 node2834B_302 node2834B_305 (by decide +kernel)

theorem node2834B_307 : Proves book2834 ![25,1,2,17,5,6,19,8,12,10,11] :=
  thin safe2834_79 ![12,0,1,10,3,4,11,6,9,7,8] (by decide +kernel)

theorem node2834B_308 : Proves book2834 ![0,1,29,17,5,6,25,8,12,10,11] :=
  thin safe2834_168 ![0,1,11,8,2,3,9,4,7,5,6] (by decide +kernel)

theorem node2834B_309 : Proves book2834 ![0,40,2,17,31,6,29,8,12,10,11] :=
  thin safe2834_88 ![0,11,1,7,9,2,8,3,6,4,5] (by decide +kernel)

theorem node2834B_310 : Proves book2834 ![0,40,2,17,5,6,31,8,12,32,11] :=
  thin safe2834_163 ![0,10,1,7,2,3,8,4,6,9,5] (by decide +kernel)

theorem node2834B_311 : Proves book2834 ![0,40,2,17,5,6,32,18,22,10,11] :=
  thin safe2834_160 ![0,11,2,7,3,4,10,8,9,5,6] (by decide +kernel)

theorem node2834B_312 : Proves book2834 ![0,40,2,22,5,6,32,18,12,10,11] :=
  thin safe2834_161 ![0,12,2,9,3,4,10,8,7,5,6] (by decide +kernel)

theorem node2834B_313 : Proves book2834 ![0,40,2,17,5,6,32,18,12,10,11] :=
  by_pair 8 3 pair2834_14 node2834B_311 node2834B_312 (by decide +kernel)

theorem node2834B_314 : Proves book2834 ![0,40,2,18,5,6,32,8,12,10,11] :=
  thin safe2834_159 ![0,11,2,9,3,4,10,5,8,6,7] (by decide +kernel)

theorem node2834B_315 : Proves book2834 ![0,40,2,17,5,6,32,8,12,10,11] :=
  by_pair 7 3 pair2834_39 node2834B_313 node2834B_314 (by decide +kernel)

theorem node2834B_316 : Proves book2834 ![0,40,2,17,5,6,31,8,12,10,11] :=
  by_pair 9 6 pair2834_20 node2834B_310 node2834B_315 (by decide +kernel)

theorem node2834B_317 : Proves book2834 ![0,40,2,17,5,6,29,8,12,10,11] :=
  by_pair 4 6 pair2834_19 node2834B_309 node2834B_316 (by decide +kernel)

theorem node2834B_318 : Proves book2834 ![0,1,2,17,5,6,40,18,22,10,11] :=
  thin safe2834_160 ![0,1,2,7,3,4,11,8,9,5,6] (by decide +kernel)

theorem node2834B_319 : Proves book2834 ![0,1,2,22,5,6,40,18,12,10,11] :=
  thin safe2834_161 ![0,1,2,9,3,4,12,8,7,5,6] (by decide +kernel)

theorem node2834B_320 : Proves book2834 ![0,1,2,17,5,6,40,18,12,10,11] :=
  by_pair 8 3 pair2834_14 node2834B_318 node2834B_319 (by decide +kernel)

theorem node2834B_321 : Proves book2834 ![0,1,2,18,5,6,40,8,12,10,11] :=
  thin safe2834_159 ![0,1,2,9,3,4,11,5,8,6,7] (by decide +kernel)

theorem node2834B_322 : Proves book2834 ![0,1,2,17,5,6,40,8,12,10,11] :=
  by_pair 7 3 pair2834_39 node2834B_320 node2834B_321 (by decide +kernel)

theorem node2834B_323 : Proves book2834 ![0,1,2,17,5,6,29,8,12,10,11] :=
  by_pair 1 6 pair2834_21 node2834B_317 node2834B_322 (by decide +kernel)

theorem node2834B_324 : Proves book2834 ![0,1,2,17,5,6,25,8,12,10,11] :=
  by_pair 2 6 pair2834_18 node2834B_308 node2834B_323 (by decide +kernel)

theorem node2834B_325 : Proves book2834 ![0,1,2,17,5,6,19,8,12,10,11] :=
  by_pair 0 6 pair2834_16 node2834B_307 node2834B_324 (by decide +kernel)

theorem node2834B_326 : Proves book2834 ![25,1,2,19,5,6,7,8,12,10,11] :=
  thin safe2834_79 ![12,0,1,11,3,4,5,6,9,7,8] (by decide +kernel)

theorem node2834B_327 : Proves book2834 ![0,1,30,25,5,6,26,8,12,10,11] :=
  thin safe2834_168 ![0,1,12,9,2,3,10,4,7,5,6] (by decide +kernel)

theorem node2834B_328 : Proves book2834 ![0,41,29,25,5,6,30,8,12,10,11] :=
  thin safe2834_168 ![0,13,11,9,2,3,12,4,7,5,6] (by decide +kernel)

theorem node2834B_329 : Proves book2834 ![0,41,2,29,31,6,30,8,12,10,11] :=
  thin safe2834_124 ![0,14,1,9,11,2,10,4,7,5,6] (by decide +kernel)

theorem node2834B_330 : Proves book2834 ![0,41,2,31,5,6,30,8,37,10,11] :=
  thin safe2834_179 ![0,14,1,12,2,3,11,5,13,6,7] (by decide +kernel)

theorem node2834B_331 : Proves book2834 ![0,41,2,31,5,6,37,8,12,10,11] :=
  thin safe2834_172 ![0,13,1,10,2,3,11,4,7,5,6] (by decide +kernel)

theorem node2834B_332 : Proves book2834 ![0,41,2,31,5,6,30,8,12,10,11] :=
  by_pair 8 6 pair2834_32 node2834B_330 node2834B_331 (by decide +kernel)

theorem node2834B_333 : Proves book2834 ![0,41,2,29,5,6,30,8,12,10,11] :=
  by_pair 4 3 pair2834_19 node2834B_329 node2834B_332 (by decide +kernel)

theorem node2834B_334 : Proves book2834 ![0,41,2,25,5,6,30,8,12,10,11] :=
  by_pair 2 3 pair2834_18 node2834B_328 node2834B_333 (by decide +kernel)

theorem node2834B_335 : Proves book2834 ![0,1,29,25,5,6,41,8,12,10,11] :=
  thin safe2834_168 ![0,1,11,9,2,3,13,4,7,5,6] (by decide +kernel)

theorem node2834B_336 : Proves book2834 ![0,40,2,29,31,6,41,8,12,10,11] :=
  thin safe2834_105 ![0,9,1,7,8,2,10,3,6,4,5] (by decide +kernel)

theorem node2834B_337 : Proves book2834 ![0,40,2,31,5,6,41,8,12,10,11] :=
  thin safe2834_172 ![0,12,1,10,2,3,13,4,7,5,6] (by decide +kernel)

theorem node2834B_338 : Proves book2834 ![0,40,2,29,5,6,41,8,12,10,11] :=
  by_pair 4 3 pair2834_19 node2834B_336 node2834B_337 (by decide +kernel)

theorem node2834B_339 : Proves book2834 ![0,1,2,40,5,6,41,8,12,10,11] :=
  thin safe2834_174 ![0,1,2,11,3,4,12,5,9,7,8] (by decide +kernel)

theorem node2834B_340 : Proves book2834 ![0,1,2,29,5,6,41,8,12,10,11] :=
  by_pair 1 3 pair2834_21 node2834B_338 node2834B_339 (by decide +kernel)

theorem node2834B_341 : Proves book2834 ![0,1,2,25,5,6,41,8,12,10,11] :=
  by_pair 2 3 pair2834_18 node2834B_335 node2834B_340 (by decide +kernel)

theorem node2834B_342 : Proves book2834 ![0,1,2,25,5,6,30,8,12,10,11] :=
  by_pair 1 6 pair2834_31 node2834B_334 node2834B_341 (by decide +kernel)

theorem node2834B_343 : Proves book2834 ![0,1,2,25,5,6,26,8,12,10,11] :=
  by_pair 2 6 pair2834_30 node2834B_327 node2834B_342 (by decide +kernel)

theorem node2834B_344 : Proves book2834 ![0,1,30,26,5,6,7,8,12,10,11] :=
  thin safe2834_177 ![0,1,10,9,2,3,4,5,8,6,7] (by decide +kernel)

theorem node2834B_345 : Proves book2834 ![24,41,2,30,5,6,14,13,12,10,11] :=
  thin safe2834_151 ![13,17,1,14,2,3,11,10,9,7,8] (by decide +kernel)

theorem node2834B_346 : Proves book2834 ![0,41,2,30,5,6,24,13,37,10,11] :=
  thin safe2834_179 ![0,14,1,11,2,3,10,8,13,6,7] (by decide +kernel)

theorem node2834B_347 : Proves book2834 ![0,41,2,37,5,6,24,13,12,10,11] :=
  thin safe2834_172 ![0,13,1,11,2,3,9,8,7,5,6] (by decide +kernel)

theorem node2834B_348 : Proves book2834 ![0,41,2,30,5,6,24,13,12,10,11] :=
  by_pair 8 3 pair2834_32 node2834B_346 node2834B_347 (by decide +kernel)

theorem node2834B_349 : Proves book2834 ![0,41,2,30,5,6,14,13,12,10,11] :=
  by_pair 0 6 pair2834_3 node2834B_345 node2834B_348 (by decide +kernel)

theorem node2834B_350 : Proves book2834 ![0,41,2,30,5,6,7,13,14,10,11] :=
  thin safe2834_179 ![0,14,1,11,2,3,4,8,9,6,7] (by decide +kernel)

theorem node2834B_351 : Proves book2834 ![0,41,2,30,5,6,7,13,12,10,11] :=
  by_pair 6 8 pair2834_2 node2834B_349 node2834B_350 (by decide +kernel)

theorem node2834B_352 : Proves book2834 ![0,41,2,30,5,6,7,8,13,10,11] :=
  thin safe2834_179 ![0,14,1,11,2,3,4,5,8,6,7] (by decide +kernel)

theorem node2834B_353 : Proves book2834 ![0,41,2,30,5,6,7,8,12,10,11] :=
  by_pair 7 8 pair2834_40 node2834B_351 node2834B_352 (by decide +kernel)

theorem node2834B_354 : Proves book2834 ![24,1,2,41,5,6,14,8,12,10,11] :=
  thin safe2834_151 ![13,0,1,17,2,3,11,5,9,7,8] (by decide +kernel)

theorem node2834B_355 : Proves book2834 ![0,1,28,41,5,6,24,8,12,10,11] :=
  thin safe2834_152 ![0,1,10,11,2,3,9,4,8,6,7] (by decide +kernel)

theorem node2834B_356 : Proves book2834 ![0,1,2,41,5,6,28,8,12,10,11] :=
  thin safe2834_174 ![0,1,2,12,3,4,10,5,9,7,8] (by decide +kernel)

theorem node2834B_357 : Proves book2834 ![0,1,2,41,5,6,24,8,12,10,11] :=
  by_pair 2 6 pair2834_4 node2834B_355 node2834B_356 (by decide +kernel)

theorem node2834B_358 : Proves book2834 ![0,1,2,41,5,6,14,8,12,10,11] :=
  by_pair 0 6 pair2834_3 node2834B_354 node2834B_357 (by decide +kernel)

theorem node2834B_359 : Proves book2834 ![24,1,2,41,5,6,7,8,14,10,11] :=
  thin safe2834_151 ![13,0,1,17,2,3,4,5,11,7,8] (by decide +kernel)

theorem node2834B_360 : Proves book2834 ![0,1,2,41,5,6,7,8,24,10,11] :=
  thin safe2834_150 ![0,1,2,11,3,4,5,6,10,8,9] (by decide +kernel)

theorem node2834B_361 : Proves book2834 ![0,1,2,41,5,6,7,8,14,10,11] :=
  by_pair 0 8 pair2834_3 node2834B_359 node2834B_360 (by decide +kernel)

theorem node2834B_362 : Proves book2834 ![0,1,2,41,5,6,7,8,12,10,11] :=
  by_pair 6 8 pair2834_2 node2834B_358 node2834B_361 (by decide +kernel)

theorem node2834B_363 : Proves book2834 ![0,1,2,30,5,6,7,8,12,10,11] :=
  by_pair 1 3 pair2834_31 node2834B_353 node2834B_362 (by decide +kernel)

theorem node2834B_364 : Proves book2834 ![0,1,2,26,5,6,7,8,12,10,11] :=
  by_pair 2 3 pair2834_30 node2834B_344 node2834B_363 (by decide +kernel)

theorem node2834B_365 : Proves book2834 ![0,1,2,25,5,6,7,8,12,10,11] :=
  by_pair 6 3 pair2834_29 node2834B_343 node2834B_364 (by decide +kernel)

theorem node2834B_366 : Proves book2834 ![0,1,2,19,5,6,7,8,12,10,11] :=
  by_pair 0 3 pair2834_16 node2834B_326 node2834B_365 (by decide +kernel)

theorem node2834B_367 : Proves book2834 ![0,1,2,17,5,6,7,8,12,10,11] :=
  by_pair 6 3 pair2834_15 node2834B_325 node2834B_366 (by decide +kernel)

theorem node2834B_368 : Proves book2834 ![25,1,2,3,5,6,19,8,17,10,11] :=
  thin safe2834_79 ![12,0,1,2,3,4,11,6,10,7,8] (by decide +kernel)

theorem node2834B_369 : Proves book2834 ![0,1,2,3,5,6,25,8,17,10,11] :=
  thin safe2834_18 ![0,1,2,3,4,5,10,6,9,7,8] (by decide +kernel)

theorem node2834B_370 : Proves book2834 ![0,1,2,3,5,6,19,8,17,10,11] :=
  by_pair 0 6 pair2834_16 node2834B_368 node2834B_369 (by decide +kernel)

theorem node2834B_371 : Proves book2834 ![0,1,2,3,5,6,7,8,19,10,11] :=
  thin safe2834_154 ![0,1,2,3,4,5,6,7,10,8,9] (by decide +kernel)

theorem node2834B_372 : Proves book2834 ![0,1,2,3,5,6,7,8,17,10,11] :=
  by_pair 6 8 pair2834_15 node2834B_370 node2834B_371 (by decide +kernel)

theorem node2834B_373 : Proves book2834 ![0,1,2,3,5,6,7,8,12,10,11] :=
  by_pair 3 8 pair2834_5 node2834B_367 node2834B_372 (by decide +kernel)

theorem node2834B_374 : Proves book2834 ![0,1,2,3,5,6,7,8,9,10,11] :=
  by_pair 3 8 pair2834_0 node2834B_306 node2834B_373 (by decide +kernel)

end

end QubitSettings.Seven.Census.Deletion.Ten.A10Plain
