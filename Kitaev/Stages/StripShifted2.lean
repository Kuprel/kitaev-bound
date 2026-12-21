import Kitaev.Stages.WordsShifted
import Kitaev.Stages.RotorShiftedData

/-! Check literal row numbers before grouping the eight equalities. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Theory.KitaevStrict.JW.Stages.Rotor.Formula
open KitaevPacking KitaevCheck Words Words.Series
open scoped MatrixOrder

private theorem testShiftedRow256 : validRow termsShifted tableShifted 256 = true := by decide +kernel
private theorem testShiftedRow257 : validRow termsShifted tableShifted 257 = true := by decide +kernel
private theorem testShiftedRow258 : validRow termsShifted tableShifted 258 = true := by decide +kernel
private theorem testShiftedRow259 : validRow termsShifted tableShifted 259 = true := by decide +kernel
private theorem testShiftedRow260 : validRow termsShifted tableShifted 260 = true := by decide +kernel
private theorem testShiftedRow261 : validRow termsShifted tableShifted 261 = true := by decide +kernel
private theorem testShiftedRow262 : validRow termsShifted tableShifted 262 = true := by decide +kernel
private theorem testShiftedRow263 : validRow termsShifted tableShifted 263 = true := by decide +kernel

theorem readShifted32 :
    every (fun i => validRow termsShifted tableShifted (8*32+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow256
  · exact testShiftedRow257
  · exact testShiftedRow258
  · exact testShiftedRow259
  · exact testShiftedRow260
  · exact testShiftedRow261
  · exact testShiftedRow262
  · exact testShiftedRow263

private theorem testShiftedRow264 : validRow termsShifted tableShifted 264 = true := by decide +kernel
private theorem testShiftedRow265 : validRow termsShifted tableShifted 265 = true := by decide +kernel
private theorem testShiftedRow266 : validRow termsShifted tableShifted 266 = true := by decide +kernel
private theorem testShiftedRow267 : validRow termsShifted tableShifted 267 = true := by decide +kernel
private theorem testShiftedRow268 : validRow termsShifted tableShifted 268 = true := by decide +kernel
private theorem testShiftedRow269 : validRow termsShifted tableShifted 269 = true := by decide +kernel
private theorem testShiftedRow270 : validRow termsShifted tableShifted 270 = true := by decide +kernel
private theorem testShiftedRow271 : validRow termsShifted tableShifted 271 = true := by decide +kernel

theorem readShifted33 :
    every (fun i => validRow termsShifted tableShifted (8*33+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow264
  · exact testShiftedRow265
  · exact testShiftedRow266
  · exact testShiftedRow267
  · exact testShiftedRow268
  · exact testShiftedRow269
  · exact testShiftedRow270
  · exact testShiftedRow271

private theorem testShiftedRow272 : validRow termsShifted tableShifted 272 = true := by decide +kernel
private theorem testShiftedRow273 : validRow termsShifted tableShifted 273 = true := by decide +kernel
private theorem testShiftedRow274 : validRow termsShifted tableShifted 274 = true := by decide +kernel
private theorem testShiftedRow275 : validRow termsShifted tableShifted 275 = true := by decide +kernel
private theorem testShiftedRow276 : validRow termsShifted tableShifted 276 = true := by decide +kernel
private theorem testShiftedRow277 : validRow termsShifted tableShifted 277 = true := by decide +kernel
private theorem testShiftedRow278 : validRow termsShifted tableShifted 278 = true := by decide +kernel
private theorem testShiftedRow279 : validRow termsShifted tableShifted 279 = true := by decide +kernel

theorem readShifted34 :
    every (fun i => validRow termsShifted tableShifted (8*34+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow272
  · exact testShiftedRow273
  · exact testShiftedRow274
  · exact testShiftedRow275
  · exact testShiftedRow276
  · exact testShiftedRow277
  · exact testShiftedRow278
  · exact testShiftedRow279

private theorem testShiftedRow280 : validRow termsShifted tableShifted 280 = true := by decide +kernel
private theorem testShiftedRow281 : validRow termsShifted tableShifted 281 = true := by decide +kernel
private theorem testShiftedRow282 : validRow termsShifted tableShifted 282 = true := by decide +kernel
private theorem testShiftedRow283 : validRow termsShifted tableShifted 283 = true := by decide +kernel
private theorem testShiftedRow284 : validRow termsShifted tableShifted 284 = true := by decide +kernel
private theorem testShiftedRow285 : validRow termsShifted tableShifted 285 = true := by decide +kernel
private theorem testShiftedRow286 : validRow termsShifted tableShifted 286 = true := by decide +kernel
private theorem testShiftedRow287 : validRow termsShifted tableShifted 287 = true := by decide +kernel

theorem readShifted35 :
    every (fun i => validRow termsShifted tableShifted (8*35+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow280
  · exact testShiftedRow281
  · exact testShiftedRow282
  · exact testShiftedRow283
  · exact testShiftedRow284
  · exact testShiftedRow285
  · exact testShiftedRow286
  · exact testShiftedRow287

private theorem testShiftedRow288 : validRow termsShifted tableShifted 288 = true := by decide +kernel
private theorem testShiftedRow289 : validRow termsShifted tableShifted 289 = true := by decide +kernel
private theorem testShiftedRow290 : validRow termsShifted tableShifted 290 = true := by decide +kernel
private theorem testShiftedRow291 : validRow termsShifted tableShifted 291 = true := by decide +kernel
private theorem testShiftedRow292 : validRow termsShifted tableShifted 292 = true := by decide +kernel
private theorem testShiftedRow293 : validRow termsShifted tableShifted 293 = true := by decide +kernel
private theorem testShiftedRow294 : validRow termsShifted tableShifted 294 = true := by decide +kernel
private theorem testShiftedRow295 : validRow termsShifted tableShifted 295 = true := by decide +kernel

theorem readShifted36 :
    every (fun i => validRow termsShifted tableShifted (8*36+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow288
  · exact testShiftedRow289
  · exact testShiftedRow290
  · exact testShiftedRow291
  · exact testShiftedRow292
  · exact testShiftedRow293
  · exact testShiftedRow294
  · exact testShiftedRow295

private theorem testShiftedRow296 : validRow termsShifted tableShifted 296 = true := by decide +kernel
private theorem testShiftedRow297 : validRow termsShifted tableShifted 297 = true := by decide +kernel
private theorem testShiftedRow298 : validRow termsShifted tableShifted 298 = true := by decide +kernel
private theorem testShiftedRow299 : validRow termsShifted tableShifted 299 = true := by decide +kernel
private theorem testShiftedRow300 : validRow termsShifted tableShifted 300 = true := by decide +kernel
private theorem testShiftedRow301 : validRow termsShifted tableShifted 301 = true := by decide +kernel
private theorem testShiftedRow302 : validRow termsShifted tableShifted 302 = true := by decide +kernel
private theorem testShiftedRow303 : validRow termsShifted tableShifted 303 = true := by decide +kernel

theorem readShifted37 :
    every (fun i => validRow termsShifted tableShifted (8*37+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow296
  · exact testShiftedRow297
  · exact testShiftedRow298
  · exact testShiftedRow299
  · exact testShiftedRow300
  · exact testShiftedRow301
  · exact testShiftedRow302
  · exact testShiftedRow303

private theorem testShiftedRow304 : validRow termsShifted tableShifted 304 = true := by decide +kernel
private theorem testShiftedRow305 : validRow termsShifted tableShifted 305 = true := by decide +kernel
private theorem testShiftedRow306 : validRow termsShifted tableShifted 306 = true := by decide +kernel
private theorem testShiftedRow307 : validRow termsShifted tableShifted 307 = true := by decide +kernel
private theorem testShiftedRow308 : validRow termsShifted tableShifted 308 = true := by decide +kernel
private theorem testShiftedRow309 : validRow termsShifted tableShifted 309 = true := by decide +kernel
private theorem testShiftedRow310 : validRow termsShifted tableShifted 310 = true := by decide +kernel
private theorem testShiftedRow311 : validRow termsShifted tableShifted 311 = true := by decide +kernel

theorem readShifted38 :
    every (fun i => validRow termsShifted tableShifted (8*38+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow304
  · exact testShiftedRow305
  · exact testShiftedRow306
  · exact testShiftedRow307
  · exact testShiftedRow308
  · exact testShiftedRow309
  · exact testShiftedRow310
  · exact testShiftedRow311

private theorem testShiftedRow312 : validRow termsShifted tableShifted 312 = true := by decide +kernel
private theorem testShiftedRow313 : validRow termsShifted tableShifted 313 = true := by decide +kernel
private theorem testShiftedRow314 : validRow termsShifted tableShifted 314 = true := by decide +kernel
private theorem testShiftedRow315 : validRow termsShifted tableShifted 315 = true := by decide +kernel
private theorem testShiftedRow316 : validRow termsShifted tableShifted 316 = true := by decide +kernel
private theorem testShiftedRow317 : validRow termsShifted tableShifted 317 = true := by decide +kernel
private theorem testShiftedRow318 : validRow termsShifted tableShifted 318 = true := by decide +kernel
private theorem testShiftedRow319 : validRow termsShifted tableShifted 319 = true := by decide +kernel

theorem readShifted39 :
    every (fun i => validRow termsShifted tableShifted (8*39+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow312
  · exact testShiftedRow313
  · exact testShiftedRow314
  · exact testShiftedRow315
  · exact testShiftedRow316
  · exact testShiftedRow317
  · exact testShiftedRow318
  · exact testShiftedRow319

private theorem testShiftedRow320 : validRow termsShifted tableShifted 320 = true := by decide +kernel
private theorem testShiftedRow321 : validRow termsShifted tableShifted 321 = true := by decide +kernel
private theorem testShiftedRow322 : validRow termsShifted tableShifted 322 = true := by decide +kernel
private theorem testShiftedRow323 : validRow termsShifted tableShifted 323 = true := by decide +kernel
private theorem testShiftedRow324 : validRow termsShifted tableShifted 324 = true := by decide +kernel
private theorem testShiftedRow325 : validRow termsShifted tableShifted 325 = true := by decide +kernel
private theorem testShiftedRow326 : validRow termsShifted tableShifted 326 = true := by decide +kernel
private theorem testShiftedRow327 : validRow termsShifted tableShifted 327 = true := by decide +kernel

theorem readShifted40 :
    every (fun i => validRow termsShifted tableShifted (8*40+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow320
  · exact testShiftedRow321
  · exact testShiftedRow322
  · exact testShiftedRow323
  · exact testShiftedRow324
  · exact testShiftedRow325
  · exact testShiftedRow326
  · exact testShiftedRow327

private theorem testShiftedRow328 : validRow termsShifted tableShifted 328 = true := by decide +kernel
private theorem testShiftedRow329 : validRow termsShifted tableShifted 329 = true := by decide +kernel
private theorem testShiftedRow330 : validRow termsShifted tableShifted 330 = true := by decide +kernel
private theorem testShiftedRow331 : validRow termsShifted tableShifted 331 = true := by decide +kernel
private theorem testShiftedRow332 : validRow termsShifted tableShifted 332 = true := by decide +kernel
private theorem testShiftedRow333 : validRow termsShifted tableShifted 333 = true := by decide +kernel
private theorem testShiftedRow334 : validRow termsShifted tableShifted 334 = true := by decide +kernel
private theorem testShiftedRow335 : validRow termsShifted tableShifted 335 = true := by decide +kernel

theorem readShifted41 :
    every (fun i => validRow termsShifted tableShifted (8*41+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow328
  · exact testShiftedRow329
  · exact testShiftedRow330
  · exact testShiftedRow331
  · exact testShiftedRow332
  · exact testShiftedRow333
  · exact testShiftedRow334
  · exact testShiftedRow335

private theorem testShiftedRow336 : validRow termsShifted tableShifted 336 = true := by decide +kernel
private theorem testShiftedRow337 : validRow termsShifted tableShifted 337 = true := by decide +kernel
private theorem testShiftedRow338 : validRow termsShifted tableShifted 338 = true := by decide +kernel
private theorem testShiftedRow339 : validRow termsShifted tableShifted 339 = true := by decide +kernel
private theorem testShiftedRow340 : validRow termsShifted tableShifted 340 = true := by decide +kernel
private theorem testShiftedRow341 : validRow termsShifted tableShifted 341 = true := by decide +kernel
private theorem testShiftedRow342 : validRow termsShifted tableShifted 342 = true := by decide +kernel
private theorem testShiftedRow343 : validRow termsShifted tableShifted 343 = true := by decide +kernel

theorem readShifted42 :
    every (fun i => validRow termsShifted tableShifted (8*42+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow336
  · exact testShiftedRow337
  · exact testShiftedRow338
  · exact testShiftedRow339
  · exact testShiftedRow340
  · exact testShiftedRow341
  · exact testShiftedRow342
  · exact testShiftedRow343

private theorem testShiftedRow344 : validRow termsShifted tableShifted 344 = true := by decide +kernel
private theorem testShiftedRow345 : validRow termsShifted tableShifted 345 = true := by decide +kernel
private theorem testShiftedRow346 : validRow termsShifted tableShifted 346 = true := by decide +kernel
private theorem testShiftedRow347 : validRow termsShifted tableShifted 347 = true := by decide +kernel
private theorem testShiftedRow348 : validRow termsShifted tableShifted 348 = true := by decide +kernel
private theorem testShiftedRow349 : validRow termsShifted tableShifted 349 = true := by decide +kernel
private theorem testShiftedRow350 : validRow termsShifted tableShifted 350 = true := by decide +kernel
private theorem testShiftedRow351 : validRow termsShifted tableShifted 351 = true := by decide +kernel

theorem readShifted43 :
    every (fun i => validRow termsShifted tableShifted (8*43+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow344
  · exact testShiftedRow345
  · exact testShiftedRow346
  · exact testShiftedRow347
  · exact testShiftedRow348
  · exact testShiftedRow349
  · exact testShiftedRow350
  · exact testShiftedRow351

private theorem testShiftedRow352 : validRow termsShifted tableShifted 352 = true := by decide +kernel
private theorem testShiftedRow353 : validRow termsShifted tableShifted 353 = true := by decide +kernel
private theorem testShiftedRow354 : validRow termsShifted tableShifted 354 = true := by decide +kernel
private theorem testShiftedRow355 : validRow termsShifted tableShifted 355 = true := by decide +kernel
private theorem testShiftedRow356 : validRow termsShifted tableShifted 356 = true := by decide +kernel
private theorem testShiftedRow357 : validRow termsShifted tableShifted 357 = true := by decide +kernel
private theorem testShiftedRow358 : validRow termsShifted tableShifted 358 = true := by decide +kernel
private theorem testShiftedRow359 : validRow termsShifted tableShifted 359 = true := by decide +kernel

theorem readShifted44 :
    every (fun i => validRow termsShifted tableShifted (8*44+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow352
  · exact testShiftedRow353
  · exact testShiftedRow354
  · exact testShiftedRow355
  · exact testShiftedRow356
  · exact testShiftedRow357
  · exact testShiftedRow358
  · exact testShiftedRow359

private theorem testShiftedRow360 : validRow termsShifted tableShifted 360 = true := by decide +kernel
private theorem testShiftedRow361 : validRow termsShifted tableShifted 361 = true := by decide +kernel
private theorem testShiftedRow362 : validRow termsShifted tableShifted 362 = true := by decide +kernel
private theorem testShiftedRow363 : validRow termsShifted tableShifted 363 = true := by decide +kernel
private theorem testShiftedRow364 : validRow termsShifted tableShifted 364 = true := by decide +kernel
private theorem testShiftedRow365 : validRow termsShifted tableShifted 365 = true := by decide +kernel
private theorem testShiftedRow366 : validRow termsShifted tableShifted 366 = true := by decide +kernel
private theorem testShiftedRow367 : validRow termsShifted tableShifted 367 = true := by decide +kernel

theorem readShifted45 :
    every (fun i => validRow termsShifted tableShifted (8*45+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow360
  · exact testShiftedRow361
  · exact testShiftedRow362
  · exact testShiftedRow363
  · exact testShiftedRow364
  · exact testShiftedRow365
  · exact testShiftedRow366
  · exact testShiftedRow367

private theorem testShiftedRow368 : validRow termsShifted tableShifted 368 = true := by decide +kernel
private theorem testShiftedRow369 : validRow termsShifted tableShifted 369 = true := by decide +kernel
private theorem testShiftedRow370 : validRow termsShifted tableShifted 370 = true := by decide +kernel
private theorem testShiftedRow371 : validRow termsShifted tableShifted 371 = true := by decide +kernel
private theorem testShiftedRow372 : validRow termsShifted tableShifted 372 = true := by decide +kernel
private theorem testShiftedRow373 : validRow termsShifted tableShifted 373 = true := by decide +kernel
private theorem testShiftedRow374 : validRow termsShifted tableShifted 374 = true := by decide +kernel
private theorem testShiftedRow375 : validRow termsShifted tableShifted 375 = true := by decide +kernel

theorem readShifted46 :
    every (fun i => validRow termsShifted tableShifted (8*46+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow368
  · exact testShiftedRow369
  · exact testShiftedRow370
  · exact testShiftedRow371
  · exact testShiftedRow372
  · exact testShiftedRow373
  · exact testShiftedRow374
  · exact testShiftedRow375

private theorem testShiftedRow376 : validRow termsShifted tableShifted 376 = true := by decide +kernel
private theorem testShiftedRow377 : validRow termsShifted tableShifted 377 = true := by decide +kernel
private theorem testShiftedRow378 : validRow termsShifted tableShifted 378 = true := by decide +kernel
private theorem testShiftedRow379 : validRow termsShifted tableShifted 379 = true := by decide +kernel
private theorem testShiftedRow380 : validRow termsShifted tableShifted 380 = true := by decide +kernel
private theorem testShiftedRow381 : validRow termsShifted tableShifted 381 = true := by decide +kernel
private theorem testShiftedRow382 : validRow termsShifted tableShifted 382 = true := by decide +kernel
private theorem testShiftedRow383 : validRow termsShifted tableShifted 383 = true := by decide +kernel

theorem readShifted47 :
    every (fun i => validRow termsShifted tableShifted (8*47+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow376
  · exact testShiftedRow377
  · exact testShiftedRow378
  · exact testShiftedRow379
  · exact testShiftedRow380
  · exact testShiftedRow381
  · exact testShiftedRow382
  · exact testShiftedRow383

end Theory.KitaevStrict.JW.Stages.Rotor.Formula
