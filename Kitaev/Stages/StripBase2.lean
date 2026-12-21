import Kitaev.Stages.WordsBase
import Kitaev.Stages.RotorBaseData

/-! Check literal row numbers before grouping the eight equalities. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Theory.KitaevStrict.JW.Stages.Rotor.Formula
open KitaevPacking KitaevCheck Words Words.Series
open scoped MatrixOrder

private theorem testBaseRow256 : validRow termsBase tableBase 256 = true := by decide +kernel
private theorem testBaseRow257 : validRow termsBase tableBase 257 = true := by decide +kernel
private theorem testBaseRow258 : validRow termsBase tableBase 258 = true := by decide +kernel
private theorem testBaseRow259 : validRow termsBase tableBase 259 = true := by decide +kernel
private theorem testBaseRow260 : validRow termsBase tableBase 260 = true := by decide +kernel
private theorem testBaseRow261 : validRow termsBase tableBase 261 = true := by decide +kernel
private theorem testBaseRow262 : validRow termsBase tableBase 262 = true := by decide +kernel
private theorem testBaseRow263 : validRow termsBase tableBase 263 = true := by decide +kernel

theorem readBase32 :
    every (fun i => validRow termsBase tableBase (8*32+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow256
  · exact testBaseRow257
  · exact testBaseRow258
  · exact testBaseRow259
  · exact testBaseRow260
  · exact testBaseRow261
  · exact testBaseRow262
  · exact testBaseRow263

private theorem testBaseRow264 : validRow termsBase tableBase 264 = true := by decide +kernel
private theorem testBaseRow265 : validRow termsBase tableBase 265 = true := by decide +kernel
private theorem testBaseRow266 : validRow termsBase tableBase 266 = true := by decide +kernel
private theorem testBaseRow267 : validRow termsBase tableBase 267 = true := by decide +kernel
private theorem testBaseRow268 : validRow termsBase tableBase 268 = true := by decide +kernel
private theorem testBaseRow269 : validRow termsBase tableBase 269 = true := by decide +kernel
private theorem testBaseRow270 : validRow termsBase tableBase 270 = true := by decide +kernel
private theorem testBaseRow271 : validRow termsBase tableBase 271 = true := by decide +kernel

theorem readBase33 :
    every (fun i => validRow termsBase tableBase (8*33+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow264
  · exact testBaseRow265
  · exact testBaseRow266
  · exact testBaseRow267
  · exact testBaseRow268
  · exact testBaseRow269
  · exact testBaseRow270
  · exact testBaseRow271

private theorem testBaseRow272 : validRow termsBase tableBase 272 = true := by decide +kernel
private theorem testBaseRow273 : validRow termsBase tableBase 273 = true := by decide +kernel
private theorem testBaseRow274 : validRow termsBase tableBase 274 = true := by decide +kernel
private theorem testBaseRow275 : validRow termsBase tableBase 275 = true := by decide +kernel
private theorem testBaseRow276 : validRow termsBase tableBase 276 = true := by decide +kernel
private theorem testBaseRow277 : validRow termsBase tableBase 277 = true := by decide +kernel
private theorem testBaseRow278 : validRow termsBase tableBase 278 = true := by decide +kernel
private theorem testBaseRow279 : validRow termsBase tableBase 279 = true := by decide +kernel

theorem readBase34 :
    every (fun i => validRow termsBase tableBase (8*34+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow272
  · exact testBaseRow273
  · exact testBaseRow274
  · exact testBaseRow275
  · exact testBaseRow276
  · exact testBaseRow277
  · exact testBaseRow278
  · exact testBaseRow279

private theorem testBaseRow280 : validRow termsBase tableBase 280 = true := by decide +kernel
private theorem testBaseRow281 : validRow termsBase tableBase 281 = true := by decide +kernel
private theorem testBaseRow282 : validRow termsBase tableBase 282 = true := by decide +kernel
private theorem testBaseRow283 : validRow termsBase tableBase 283 = true := by decide +kernel
private theorem testBaseRow284 : validRow termsBase tableBase 284 = true := by decide +kernel
private theorem testBaseRow285 : validRow termsBase tableBase 285 = true := by decide +kernel
private theorem testBaseRow286 : validRow termsBase tableBase 286 = true := by decide +kernel
private theorem testBaseRow287 : validRow termsBase tableBase 287 = true := by decide +kernel

theorem readBase35 :
    every (fun i => validRow termsBase tableBase (8*35+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow280
  · exact testBaseRow281
  · exact testBaseRow282
  · exact testBaseRow283
  · exact testBaseRow284
  · exact testBaseRow285
  · exact testBaseRow286
  · exact testBaseRow287

private theorem testBaseRow288 : validRow termsBase tableBase 288 = true := by decide +kernel
private theorem testBaseRow289 : validRow termsBase tableBase 289 = true := by decide +kernel
private theorem testBaseRow290 : validRow termsBase tableBase 290 = true := by decide +kernel
private theorem testBaseRow291 : validRow termsBase tableBase 291 = true := by decide +kernel
private theorem testBaseRow292 : validRow termsBase tableBase 292 = true := by decide +kernel
private theorem testBaseRow293 : validRow termsBase tableBase 293 = true := by decide +kernel
private theorem testBaseRow294 : validRow termsBase tableBase 294 = true := by decide +kernel
private theorem testBaseRow295 : validRow termsBase tableBase 295 = true := by decide +kernel

theorem readBase36 :
    every (fun i => validRow termsBase tableBase (8*36+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow288
  · exact testBaseRow289
  · exact testBaseRow290
  · exact testBaseRow291
  · exact testBaseRow292
  · exact testBaseRow293
  · exact testBaseRow294
  · exact testBaseRow295

private theorem testBaseRow296 : validRow termsBase tableBase 296 = true := by decide +kernel
private theorem testBaseRow297 : validRow termsBase tableBase 297 = true := by decide +kernel
private theorem testBaseRow298 : validRow termsBase tableBase 298 = true := by decide +kernel
private theorem testBaseRow299 : validRow termsBase tableBase 299 = true := by decide +kernel
private theorem testBaseRow300 : validRow termsBase tableBase 300 = true := by decide +kernel
private theorem testBaseRow301 : validRow termsBase tableBase 301 = true := by decide +kernel
private theorem testBaseRow302 : validRow termsBase tableBase 302 = true := by decide +kernel
private theorem testBaseRow303 : validRow termsBase tableBase 303 = true := by decide +kernel

theorem readBase37 :
    every (fun i => validRow termsBase tableBase (8*37+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow296
  · exact testBaseRow297
  · exact testBaseRow298
  · exact testBaseRow299
  · exact testBaseRow300
  · exact testBaseRow301
  · exact testBaseRow302
  · exact testBaseRow303

private theorem testBaseRow304 : validRow termsBase tableBase 304 = true := by decide +kernel
private theorem testBaseRow305 : validRow termsBase tableBase 305 = true := by decide +kernel
private theorem testBaseRow306 : validRow termsBase tableBase 306 = true := by decide +kernel
private theorem testBaseRow307 : validRow termsBase tableBase 307 = true := by decide +kernel
private theorem testBaseRow308 : validRow termsBase tableBase 308 = true := by decide +kernel
private theorem testBaseRow309 : validRow termsBase tableBase 309 = true := by decide +kernel
private theorem testBaseRow310 : validRow termsBase tableBase 310 = true := by decide +kernel
private theorem testBaseRow311 : validRow termsBase tableBase 311 = true := by decide +kernel

theorem readBase38 :
    every (fun i => validRow termsBase tableBase (8*38+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow304
  · exact testBaseRow305
  · exact testBaseRow306
  · exact testBaseRow307
  · exact testBaseRow308
  · exact testBaseRow309
  · exact testBaseRow310
  · exact testBaseRow311

private theorem testBaseRow312 : validRow termsBase tableBase 312 = true := by decide +kernel
private theorem testBaseRow313 : validRow termsBase tableBase 313 = true := by decide +kernel
private theorem testBaseRow314 : validRow termsBase tableBase 314 = true := by decide +kernel
private theorem testBaseRow315 : validRow termsBase tableBase 315 = true := by decide +kernel
private theorem testBaseRow316 : validRow termsBase tableBase 316 = true := by decide +kernel
private theorem testBaseRow317 : validRow termsBase tableBase 317 = true := by decide +kernel
private theorem testBaseRow318 : validRow termsBase tableBase 318 = true := by decide +kernel
private theorem testBaseRow319 : validRow termsBase tableBase 319 = true := by decide +kernel

theorem readBase39 :
    every (fun i => validRow termsBase tableBase (8*39+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow312
  · exact testBaseRow313
  · exact testBaseRow314
  · exact testBaseRow315
  · exact testBaseRow316
  · exact testBaseRow317
  · exact testBaseRow318
  · exact testBaseRow319

private theorem testBaseRow320 : validRow termsBase tableBase 320 = true := by decide +kernel
private theorem testBaseRow321 : validRow termsBase tableBase 321 = true := by decide +kernel
private theorem testBaseRow322 : validRow termsBase tableBase 322 = true := by decide +kernel
private theorem testBaseRow323 : validRow termsBase tableBase 323 = true := by decide +kernel
private theorem testBaseRow324 : validRow termsBase tableBase 324 = true := by decide +kernel
private theorem testBaseRow325 : validRow termsBase tableBase 325 = true := by decide +kernel
private theorem testBaseRow326 : validRow termsBase tableBase 326 = true := by decide +kernel
private theorem testBaseRow327 : validRow termsBase tableBase 327 = true := by decide +kernel

theorem readBase40 :
    every (fun i => validRow termsBase tableBase (8*40+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow320
  · exact testBaseRow321
  · exact testBaseRow322
  · exact testBaseRow323
  · exact testBaseRow324
  · exact testBaseRow325
  · exact testBaseRow326
  · exact testBaseRow327

private theorem testBaseRow328 : validRow termsBase tableBase 328 = true := by decide +kernel
private theorem testBaseRow329 : validRow termsBase tableBase 329 = true := by decide +kernel
private theorem testBaseRow330 : validRow termsBase tableBase 330 = true := by decide +kernel
private theorem testBaseRow331 : validRow termsBase tableBase 331 = true := by decide +kernel
private theorem testBaseRow332 : validRow termsBase tableBase 332 = true := by decide +kernel
private theorem testBaseRow333 : validRow termsBase tableBase 333 = true := by decide +kernel
private theorem testBaseRow334 : validRow termsBase tableBase 334 = true := by decide +kernel
private theorem testBaseRow335 : validRow termsBase tableBase 335 = true := by decide +kernel

theorem readBase41 :
    every (fun i => validRow termsBase tableBase (8*41+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow328
  · exact testBaseRow329
  · exact testBaseRow330
  · exact testBaseRow331
  · exact testBaseRow332
  · exact testBaseRow333
  · exact testBaseRow334
  · exact testBaseRow335

private theorem testBaseRow336 : validRow termsBase tableBase 336 = true := by decide +kernel
private theorem testBaseRow337 : validRow termsBase tableBase 337 = true := by decide +kernel
private theorem testBaseRow338 : validRow termsBase tableBase 338 = true := by decide +kernel
private theorem testBaseRow339 : validRow termsBase tableBase 339 = true := by decide +kernel
private theorem testBaseRow340 : validRow termsBase tableBase 340 = true := by decide +kernel
private theorem testBaseRow341 : validRow termsBase tableBase 341 = true := by decide +kernel
private theorem testBaseRow342 : validRow termsBase tableBase 342 = true := by decide +kernel
private theorem testBaseRow343 : validRow termsBase tableBase 343 = true := by decide +kernel

theorem readBase42 :
    every (fun i => validRow termsBase tableBase (8*42+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow336
  · exact testBaseRow337
  · exact testBaseRow338
  · exact testBaseRow339
  · exact testBaseRow340
  · exact testBaseRow341
  · exact testBaseRow342
  · exact testBaseRow343

private theorem testBaseRow344 : validRow termsBase tableBase 344 = true := by decide +kernel
private theorem testBaseRow345 : validRow termsBase tableBase 345 = true := by decide +kernel
private theorem testBaseRow346 : validRow termsBase tableBase 346 = true := by decide +kernel
private theorem testBaseRow347 : validRow termsBase tableBase 347 = true := by decide +kernel
private theorem testBaseRow348 : validRow termsBase tableBase 348 = true := by decide +kernel
private theorem testBaseRow349 : validRow termsBase tableBase 349 = true := by decide +kernel
private theorem testBaseRow350 : validRow termsBase tableBase 350 = true := by decide +kernel
private theorem testBaseRow351 : validRow termsBase tableBase 351 = true := by decide +kernel

theorem readBase43 :
    every (fun i => validRow termsBase tableBase (8*43+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow344
  · exact testBaseRow345
  · exact testBaseRow346
  · exact testBaseRow347
  · exact testBaseRow348
  · exact testBaseRow349
  · exact testBaseRow350
  · exact testBaseRow351

private theorem testBaseRow352 : validRow termsBase tableBase 352 = true := by decide +kernel
private theorem testBaseRow353 : validRow termsBase tableBase 353 = true := by decide +kernel
private theorem testBaseRow354 : validRow termsBase tableBase 354 = true := by decide +kernel
private theorem testBaseRow355 : validRow termsBase tableBase 355 = true := by decide +kernel
private theorem testBaseRow356 : validRow termsBase tableBase 356 = true := by decide +kernel
private theorem testBaseRow357 : validRow termsBase tableBase 357 = true := by decide +kernel
private theorem testBaseRow358 : validRow termsBase tableBase 358 = true := by decide +kernel
private theorem testBaseRow359 : validRow termsBase tableBase 359 = true := by decide +kernel

theorem readBase44 :
    every (fun i => validRow termsBase tableBase (8*44+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow352
  · exact testBaseRow353
  · exact testBaseRow354
  · exact testBaseRow355
  · exact testBaseRow356
  · exact testBaseRow357
  · exact testBaseRow358
  · exact testBaseRow359

private theorem testBaseRow360 : validRow termsBase tableBase 360 = true := by decide +kernel
private theorem testBaseRow361 : validRow termsBase tableBase 361 = true := by decide +kernel
private theorem testBaseRow362 : validRow termsBase tableBase 362 = true := by decide +kernel
private theorem testBaseRow363 : validRow termsBase tableBase 363 = true := by decide +kernel
private theorem testBaseRow364 : validRow termsBase tableBase 364 = true := by decide +kernel
private theorem testBaseRow365 : validRow termsBase tableBase 365 = true := by decide +kernel
private theorem testBaseRow366 : validRow termsBase tableBase 366 = true := by decide +kernel
private theorem testBaseRow367 : validRow termsBase tableBase 367 = true := by decide +kernel

theorem readBase45 :
    every (fun i => validRow termsBase tableBase (8*45+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow360
  · exact testBaseRow361
  · exact testBaseRow362
  · exact testBaseRow363
  · exact testBaseRow364
  · exact testBaseRow365
  · exact testBaseRow366
  · exact testBaseRow367

private theorem testBaseRow368 : validRow termsBase tableBase 368 = true := by decide +kernel
private theorem testBaseRow369 : validRow termsBase tableBase 369 = true := by decide +kernel
private theorem testBaseRow370 : validRow termsBase tableBase 370 = true := by decide +kernel
private theorem testBaseRow371 : validRow termsBase tableBase 371 = true := by decide +kernel
private theorem testBaseRow372 : validRow termsBase tableBase 372 = true := by decide +kernel
private theorem testBaseRow373 : validRow termsBase tableBase 373 = true := by decide +kernel
private theorem testBaseRow374 : validRow termsBase tableBase 374 = true := by decide +kernel
private theorem testBaseRow375 : validRow termsBase tableBase 375 = true := by decide +kernel

theorem readBase46 :
    every (fun i => validRow termsBase tableBase (8*46+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow368
  · exact testBaseRow369
  · exact testBaseRow370
  · exact testBaseRow371
  · exact testBaseRow372
  · exact testBaseRow373
  · exact testBaseRow374
  · exact testBaseRow375

private theorem testBaseRow376 : validRow termsBase tableBase 376 = true := by decide +kernel
private theorem testBaseRow377 : validRow termsBase tableBase 377 = true := by decide +kernel
private theorem testBaseRow378 : validRow termsBase tableBase 378 = true := by decide +kernel
private theorem testBaseRow379 : validRow termsBase tableBase 379 = true := by decide +kernel
private theorem testBaseRow380 : validRow termsBase tableBase 380 = true := by decide +kernel
private theorem testBaseRow381 : validRow termsBase tableBase 381 = true := by decide +kernel
private theorem testBaseRow382 : validRow termsBase tableBase 382 = true := by decide +kernel
private theorem testBaseRow383 : validRow termsBase tableBase 383 = true := by decide +kernel

theorem readBase47 :
    every (fun i => validRow termsBase tableBase (8*47+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow376
  · exact testBaseRow377
  · exact testBaseRow378
  · exact testBaseRow379
  · exact testBaseRow380
  · exact testBaseRow381
  · exact testBaseRow382
  · exact testBaseRow383

end Theory.KitaevStrict.JW.Stages.Rotor.Formula
