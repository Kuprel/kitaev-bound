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

private theorem testBaseRow384 : validRow termsBase tableBase 384 = true := by decide +kernel
private theorem testBaseRow385 : validRow termsBase tableBase 385 = true := by decide +kernel
private theorem testBaseRow386 : validRow termsBase tableBase 386 = true := by decide +kernel
private theorem testBaseRow387 : validRow termsBase tableBase 387 = true := by decide +kernel
private theorem testBaseRow388 : validRow termsBase tableBase 388 = true := by decide +kernel
private theorem testBaseRow389 : validRow termsBase tableBase 389 = true := by decide +kernel
private theorem testBaseRow390 : validRow termsBase tableBase 390 = true := by decide +kernel
private theorem testBaseRow391 : validRow termsBase tableBase 391 = true := by decide +kernel

theorem readBase48 :
    every (fun i => validRow termsBase tableBase (8*48+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow384
  · exact testBaseRow385
  · exact testBaseRow386
  · exact testBaseRow387
  · exact testBaseRow388
  · exact testBaseRow389
  · exact testBaseRow390
  · exact testBaseRow391

private theorem testBaseRow392 : validRow termsBase tableBase 392 = true := by decide +kernel
private theorem testBaseRow393 : validRow termsBase tableBase 393 = true := by decide +kernel
private theorem testBaseRow394 : validRow termsBase tableBase 394 = true := by decide +kernel
private theorem testBaseRow395 : validRow termsBase tableBase 395 = true := by decide +kernel
private theorem testBaseRow396 : validRow termsBase tableBase 396 = true := by decide +kernel
private theorem testBaseRow397 : validRow termsBase tableBase 397 = true := by decide +kernel
private theorem testBaseRow398 : validRow termsBase tableBase 398 = true := by decide +kernel
private theorem testBaseRow399 : validRow termsBase tableBase 399 = true := by decide +kernel

theorem readBase49 :
    every (fun i => validRow termsBase tableBase (8*49+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow392
  · exact testBaseRow393
  · exact testBaseRow394
  · exact testBaseRow395
  · exact testBaseRow396
  · exact testBaseRow397
  · exact testBaseRow398
  · exact testBaseRow399

private theorem testBaseRow400 : validRow termsBase tableBase 400 = true := by decide +kernel
private theorem testBaseRow401 : validRow termsBase tableBase 401 = true := by decide +kernel
private theorem testBaseRow402 : validRow termsBase tableBase 402 = true := by decide +kernel
private theorem testBaseRow403 : validRow termsBase tableBase 403 = true := by decide +kernel
private theorem testBaseRow404 : validRow termsBase tableBase 404 = true := by decide +kernel
private theorem testBaseRow405 : validRow termsBase tableBase 405 = true := by decide +kernel
private theorem testBaseRow406 : validRow termsBase tableBase 406 = true := by decide +kernel
private theorem testBaseRow407 : validRow termsBase tableBase 407 = true := by decide +kernel

theorem readBase50 :
    every (fun i => validRow termsBase tableBase (8*50+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow400
  · exact testBaseRow401
  · exact testBaseRow402
  · exact testBaseRow403
  · exact testBaseRow404
  · exact testBaseRow405
  · exact testBaseRow406
  · exact testBaseRow407

private theorem testBaseRow408 : validRow termsBase tableBase 408 = true := by decide +kernel
private theorem testBaseRow409 : validRow termsBase tableBase 409 = true := by decide +kernel
private theorem testBaseRow410 : validRow termsBase tableBase 410 = true := by decide +kernel
private theorem testBaseRow411 : validRow termsBase tableBase 411 = true := by decide +kernel
private theorem testBaseRow412 : validRow termsBase tableBase 412 = true := by decide +kernel
private theorem testBaseRow413 : validRow termsBase tableBase 413 = true := by decide +kernel
private theorem testBaseRow414 : validRow termsBase tableBase 414 = true := by decide +kernel
private theorem testBaseRow415 : validRow termsBase tableBase 415 = true := by decide +kernel

theorem readBase51 :
    every (fun i => validRow termsBase tableBase (8*51+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow408
  · exact testBaseRow409
  · exact testBaseRow410
  · exact testBaseRow411
  · exact testBaseRow412
  · exact testBaseRow413
  · exact testBaseRow414
  · exact testBaseRow415

private theorem testBaseRow416 : validRow termsBase tableBase 416 = true := by decide +kernel
private theorem testBaseRow417 : validRow termsBase tableBase 417 = true := by decide +kernel
private theorem testBaseRow418 : validRow termsBase tableBase 418 = true := by decide +kernel
private theorem testBaseRow419 : validRow termsBase tableBase 419 = true := by decide +kernel
private theorem testBaseRow420 : validRow termsBase tableBase 420 = true := by decide +kernel
private theorem testBaseRow421 : validRow termsBase tableBase 421 = true := by decide +kernel
private theorem testBaseRow422 : validRow termsBase tableBase 422 = true := by decide +kernel
private theorem testBaseRow423 : validRow termsBase tableBase 423 = true := by decide +kernel

theorem readBase52 :
    every (fun i => validRow termsBase tableBase (8*52+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow416
  · exact testBaseRow417
  · exact testBaseRow418
  · exact testBaseRow419
  · exact testBaseRow420
  · exact testBaseRow421
  · exact testBaseRow422
  · exact testBaseRow423

private theorem testBaseRow424 : validRow termsBase tableBase 424 = true := by decide +kernel
private theorem testBaseRow425 : validRow termsBase tableBase 425 = true := by decide +kernel
private theorem testBaseRow426 : validRow termsBase tableBase 426 = true := by decide +kernel
private theorem testBaseRow427 : validRow termsBase tableBase 427 = true := by decide +kernel
private theorem testBaseRow428 : validRow termsBase tableBase 428 = true := by decide +kernel
private theorem testBaseRow429 : validRow termsBase tableBase 429 = true := by decide +kernel
private theorem testBaseRow430 : validRow termsBase tableBase 430 = true := by decide +kernel
private theorem testBaseRow431 : validRow termsBase tableBase 431 = true := by decide +kernel

theorem readBase53 :
    every (fun i => validRow termsBase tableBase (8*53+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow424
  · exact testBaseRow425
  · exact testBaseRow426
  · exact testBaseRow427
  · exact testBaseRow428
  · exact testBaseRow429
  · exact testBaseRow430
  · exact testBaseRow431

private theorem testBaseRow432 : validRow termsBase tableBase 432 = true := by decide +kernel
private theorem testBaseRow433 : validRow termsBase tableBase 433 = true := by decide +kernel
private theorem testBaseRow434 : validRow termsBase tableBase 434 = true := by decide +kernel
private theorem testBaseRow435 : validRow termsBase tableBase 435 = true := by decide +kernel
private theorem testBaseRow436 : validRow termsBase tableBase 436 = true := by decide +kernel
private theorem testBaseRow437 : validRow termsBase tableBase 437 = true := by decide +kernel
private theorem testBaseRow438 : validRow termsBase tableBase 438 = true := by decide +kernel
private theorem testBaseRow439 : validRow termsBase tableBase 439 = true := by decide +kernel

theorem readBase54 :
    every (fun i => validRow termsBase tableBase (8*54+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow432
  · exact testBaseRow433
  · exact testBaseRow434
  · exact testBaseRow435
  · exact testBaseRow436
  · exact testBaseRow437
  · exact testBaseRow438
  · exact testBaseRow439

private theorem testBaseRow440 : validRow termsBase tableBase 440 = true := by decide +kernel
private theorem testBaseRow441 : validRow termsBase tableBase 441 = true := by decide +kernel
private theorem testBaseRow442 : validRow termsBase tableBase 442 = true := by decide +kernel
private theorem testBaseRow443 : validRow termsBase tableBase 443 = true := by decide +kernel
private theorem testBaseRow444 : validRow termsBase tableBase 444 = true := by decide +kernel
private theorem testBaseRow445 : validRow termsBase tableBase 445 = true := by decide +kernel
private theorem testBaseRow446 : validRow termsBase tableBase 446 = true := by decide +kernel
private theorem testBaseRow447 : validRow termsBase tableBase 447 = true := by decide +kernel

theorem readBase55 :
    every (fun i => validRow termsBase tableBase (8*55+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow440
  · exact testBaseRow441
  · exact testBaseRow442
  · exact testBaseRow443
  · exact testBaseRow444
  · exact testBaseRow445
  · exact testBaseRow446
  · exact testBaseRow447

private theorem testBaseRow448 : validRow termsBase tableBase 448 = true := by decide +kernel
private theorem testBaseRow449 : validRow termsBase tableBase 449 = true := by decide +kernel
private theorem testBaseRow450 : validRow termsBase tableBase 450 = true := by decide +kernel
private theorem testBaseRow451 : validRow termsBase tableBase 451 = true := by decide +kernel
private theorem testBaseRow452 : validRow termsBase tableBase 452 = true := by decide +kernel
private theorem testBaseRow453 : validRow termsBase tableBase 453 = true := by decide +kernel
private theorem testBaseRow454 : validRow termsBase tableBase 454 = true := by decide +kernel
private theorem testBaseRow455 : validRow termsBase tableBase 455 = true := by decide +kernel

theorem readBase56 :
    every (fun i => validRow termsBase tableBase (8*56+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow448
  · exact testBaseRow449
  · exact testBaseRow450
  · exact testBaseRow451
  · exact testBaseRow452
  · exact testBaseRow453
  · exact testBaseRow454
  · exact testBaseRow455

private theorem testBaseRow456 : validRow termsBase tableBase 456 = true := by decide +kernel
private theorem testBaseRow457 : validRow termsBase tableBase 457 = true := by decide +kernel
private theorem testBaseRow458 : validRow termsBase tableBase 458 = true := by decide +kernel
private theorem testBaseRow459 : validRow termsBase tableBase 459 = true := by decide +kernel
private theorem testBaseRow460 : validRow termsBase tableBase 460 = true := by decide +kernel
private theorem testBaseRow461 : validRow termsBase tableBase 461 = true := by decide +kernel
private theorem testBaseRow462 : validRow termsBase tableBase 462 = true := by decide +kernel
private theorem testBaseRow463 : validRow termsBase tableBase 463 = true := by decide +kernel

theorem readBase57 :
    every (fun i => validRow termsBase tableBase (8*57+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow456
  · exact testBaseRow457
  · exact testBaseRow458
  · exact testBaseRow459
  · exact testBaseRow460
  · exact testBaseRow461
  · exact testBaseRow462
  · exact testBaseRow463

private theorem testBaseRow464 : validRow termsBase tableBase 464 = true := by decide +kernel
private theorem testBaseRow465 : validRow termsBase tableBase 465 = true := by decide +kernel
private theorem testBaseRow466 : validRow termsBase tableBase 466 = true := by decide +kernel
private theorem testBaseRow467 : validRow termsBase tableBase 467 = true := by decide +kernel
private theorem testBaseRow468 : validRow termsBase tableBase 468 = true := by decide +kernel
private theorem testBaseRow469 : validRow termsBase tableBase 469 = true := by decide +kernel
private theorem testBaseRow470 : validRow termsBase tableBase 470 = true := by decide +kernel
private theorem testBaseRow471 : validRow termsBase tableBase 471 = true := by decide +kernel

theorem readBase58 :
    every (fun i => validRow termsBase tableBase (8*58+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow464
  · exact testBaseRow465
  · exact testBaseRow466
  · exact testBaseRow467
  · exact testBaseRow468
  · exact testBaseRow469
  · exact testBaseRow470
  · exact testBaseRow471

private theorem testBaseRow472 : validRow termsBase tableBase 472 = true := by decide +kernel
private theorem testBaseRow473 : validRow termsBase tableBase 473 = true := by decide +kernel
private theorem testBaseRow474 : validRow termsBase tableBase 474 = true := by decide +kernel
private theorem testBaseRow475 : validRow termsBase tableBase 475 = true := by decide +kernel
private theorem testBaseRow476 : validRow termsBase tableBase 476 = true := by decide +kernel
private theorem testBaseRow477 : validRow termsBase tableBase 477 = true := by decide +kernel
private theorem testBaseRow478 : validRow termsBase tableBase 478 = true := by decide +kernel
private theorem testBaseRow479 : validRow termsBase tableBase 479 = true := by decide +kernel

theorem readBase59 :
    every (fun i => validRow termsBase tableBase (8*59+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow472
  · exact testBaseRow473
  · exact testBaseRow474
  · exact testBaseRow475
  · exact testBaseRow476
  · exact testBaseRow477
  · exact testBaseRow478
  · exact testBaseRow479

private theorem testBaseRow480 : validRow termsBase tableBase 480 = true := by decide +kernel
private theorem testBaseRow481 : validRow termsBase tableBase 481 = true := by decide +kernel
private theorem testBaseRow482 : validRow termsBase tableBase 482 = true := by decide +kernel
private theorem testBaseRow483 : validRow termsBase tableBase 483 = true := by decide +kernel
private theorem testBaseRow484 : validRow termsBase tableBase 484 = true := by decide +kernel
private theorem testBaseRow485 : validRow termsBase tableBase 485 = true := by decide +kernel
private theorem testBaseRow486 : validRow termsBase tableBase 486 = true := by decide +kernel
private theorem testBaseRow487 : validRow termsBase tableBase 487 = true := by decide +kernel

theorem readBase60 :
    every (fun i => validRow termsBase tableBase (8*60+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow480
  · exact testBaseRow481
  · exact testBaseRow482
  · exact testBaseRow483
  · exact testBaseRow484
  · exact testBaseRow485
  · exact testBaseRow486
  · exact testBaseRow487

private theorem testBaseRow488 : validRow termsBase tableBase 488 = true := by decide +kernel
private theorem testBaseRow489 : validRow termsBase tableBase 489 = true := by decide +kernel
private theorem testBaseRow490 : validRow termsBase tableBase 490 = true := by decide +kernel
private theorem testBaseRow491 : validRow termsBase tableBase 491 = true := by decide +kernel
private theorem testBaseRow492 : validRow termsBase tableBase 492 = true := by decide +kernel
private theorem testBaseRow493 : validRow termsBase tableBase 493 = true := by decide +kernel
private theorem testBaseRow494 : validRow termsBase tableBase 494 = true := by decide +kernel
private theorem testBaseRow495 : validRow termsBase tableBase 495 = true := by decide +kernel

theorem readBase61 :
    every (fun i => validRow termsBase tableBase (8*61+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow488
  · exact testBaseRow489
  · exact testBaseRow490
  · exact testBaseRow491
  · exact testBaseRow492
  · exact testBaseRow493
  · exact testBaseRow494
  · exact testBaseRow495

private theorem testBaseRow496 : validRow termsBase tableBase 496 = true := by decide +kernel
private theorem testBaseRow497 : validRow termsBase tableBase 497 = true := by decide +kernel
private theorem testBaseRow498 : validRow termsBase tableBase 498 = true := by decide +kernel
private theorem testBaseRow499 : validRow termsBase tableBase 499 = true := by decide +kernel
private theorem testBaseRow500 : validRow termsBase tableBase 500 = true := by decide +kernel
private theorem testBaseRow501 : validRow termsBase tableBase 501 = true := by decide +kernel
private theorem testBaseRow502 : validRow termsBase tableBase 502 = true := by decide +kernel
private theorem testBaseRow503 : validRow termsBase tableBase 503 = true := by decide +kernel

theorem readBase62 :
    every (fun i => validRow termsBase tableBase (8*62+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow496
  · exact testBaseRow497
  · exact testBaseRow498
  · exact testBaseRow499
  · exact testBaseRow500
  · exact testBaseRow501
  · exact testBaseRow502
  · exact testBaseRow503

private theorem testBaseRow504 : validRow termsBase tableBase 504 = true := by decide +kernel
private theorem testBaseRow505 : validRow termsBase tableBase 505 = true := by decide +kernel
private theorem testBaseRow506 : validRow termsBase tableBase 506 = true := by decide +kernel
private theorem testBaseRow507 : validRow termsBase tableBase 507 = true := by decide +kernel
private theorem testBaseRow508 : validRow termsBase tableBase 508 = true := by decide +kernel
private theorem testBaseRow509 : validRow termsBase tableBase 509 = true := by decide +kernel
private theorem testBaseRow510 : validRow termsBase tableBase 510 = true := by decide +kernel
private theorem testBaseRow511 : validRow termsBase tableBase 511 = true := by decide +kernel

theorem readBase63 :
    every (fun i => validRow termsBase tableBase (8*63+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow504
  · exact testBaseRow505
  · exact testBaseRow506
  · exact testBaseRow507
  · exact testBaseRow508
  · exact testBaseRow509
  · exact testBaseRow510
  · exact testBaseRow511

end Theory.KitaevStrict.JW.Stages.Rotor.Formula
