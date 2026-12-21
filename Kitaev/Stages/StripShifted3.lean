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

private theorem testShiftedRow384 : validRow termsShifted tableShifted 384 = true := by decide +kernel
private theorem testShiftedRow385 : validRow termsShifted tableShifted 385 = true := by decide +kernel
private theorem testShiftedRow386 : validRow termsShifted tableShifted 386 = true := by decide +kernel
private theorem testShiftedRow387 : validRow termsShifted tableShifted 387 = true := by decide +kernel
private theorem testShiftedRow388 : validRow termsShifted tableShifted 388 = true := by decide +kernel
private theorem testShiftedRow389 : validRow termsShifted tableShifted 389 = true := by decide +kernel
private theorem testShiftedRow390 : validRow termsShifted tableShifted 390 = true := by decide +kernel
private theorem testShiftedRow391 : validRow termsShifted tableShifted 391 = true := by decide +kernel

theorem readShifted48 :
    every (fun i => validRow termsShifted tableShifted (8*48+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow384
  · exact testShiftedRow385
  · exact testShiftedRow386
  · exact testShiftedRow387
  · exact testShiftedRow388
  · exact testShiftedRow389
  · exact testShiftedRow390
  · exact testShiftedRow391

private theorem testShiftedRow392 : validRow termsShifted tableShifted 392 = true := by decide +kernel
private theorem testShiftedRow393 : validRow termsShifted tableShifted 393 = true := by decide +kernel
private theorem testShiftedRow394 : validRow termsShifted tableShifted 394 = true := by decide +kernel
private theorem testShiftedRow395 : validRow termsShifted tableShifted 395 = true := by decide +kernel
private theorem testShiftedRow396 : validRow termsShifted tableShifted 396 = true := by decide +kernel
private theorem testShiftedRow397 : validRow termsShifted tableShifted 397 = true := by decide +kernel
private theorem testShiftedRow398 : validRow termsShifted tableShifted 398 = true := by decide +kernel
private theorem testShiftedRow399 : validRow termsShifted tableShifted 399 = true := by decide +kernel

theorem readShifted49 :
    every (fun i => validRow termsShifted tableShifted (8*49+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow392
  · exact testShiftedRow393
  · exact testShiftedRow394
  · exact testShiftedRow395
  · exact testShiftedRow396
  · exact testShiftedRow397
  · exact testShiftedRow398
  · exact testShiftedRow399

private theorem testShiftedRow400 : validRow termsShifted tableShifted 400 = true := by decide +kernel
private theorem testShiftedRow401 : validRow termsShifted tableShifted 401 = true := by decide +kernel
private theorem testShiftedRow402 : validRow termsShifted tableShifted 402 = true := by decide +kernel
private theorem testShiftedRow403 : validRow termsShifted tableShifted 403 = true := by decide +kernel
private theorem testShiftedRow404 : validRow termsShifted tableShifted 404 = true := by decide +kernel
private theorem testShiftedRow405 : validRow termsShifted tableShifted 405 = true := by decide +kernel
private theorem testShiftedRow406 : validRow termsShifted tableShifted 406 = true := by decide +kernel
private theorem testShiftedRow407 : validRow termsShifted tableShifted 407 = true := by decide +kernel

theorem readShifted50 :
    every (fun i => validRow termsShifted tableShifted (8*50+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow400
  · exact testShiftedRow401
  · exact testShiftedRow402
  · exact testShiftedRow403
  · exact testShiftedRow404
  · exact testShiftedRow405
  · exact testShiftedRow406
  · exact testShiftedRow407

private theorem testShiftedRow408 : validRow termsShifted tableShifted 408 = true := by decide +kernel
private theorem testShiftedRow409 : validRow termsShifted tableShifted 409 = true := by decide +kernel
private theorem testShiftedRow410 : validRow termsShifted tableShifted 410 = true := by decide +kernel
private theorem testShiftedRow411 : validRow termsShifted tableShifted 411 = true := by decide +kernel
private theorem testShiftedRow412 : validRow termsShifted tableShifted 412 = true := by decide +kernel
private theorem testShiftedRow413 : validRow termsShifted tableShifted 413 = true := by decide +kernel
private theorem testShiftedRow414 : validRow termsShifted tableShifted 414 = true := by decide +kernel
private theorem testShiftedRow415 : validRow termsShifted tableShifted 415 = true := by decide +kernel

theorem readShifted51 :
    every (fun i => validRow termsShifted tableShifted (8*51+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow408
  · exact testShiftedRow409
  · exact testShiftedRow410
  · exact testShiftedRow411
  · exact testShiftedRow412
  · exact testShiftedRow413
  · exact testShiftedRow414
  · exact testShiftedRow415

private theorem testShiftedRow416 : validRow termsShifted tableShifted 416 = true := by decide +kernel
private theorem testShiftedRow417 : validRow termsShifted tableShifted 417 = true := by decide +kernel
private theorem testShiftedRow418 : validRow termsShifted tableShifted 418 = true := by decide +kernel
private theorem testShiftedRow419 : validRow termsShifted tableShifted 419 = true := by decide +kernel
private theorem testShiftedRow420 : validRow termsShifted tableShifted 420 = true := by decide +kernel
private theorem testShiftedRow421 : validRow termsShifted tableShifted 421 = true := by decide +kernel
private theorem testShiftedRow422 : validRow termsShifted tableShifted 422 = true := by decide +kernel
private theorem testShiftedRow423 : validRow termsShifted tableShifted 423 = true := by decide +kernel

theorem readShifted52 :
    every (fun i => validRow termsShifted tableShifted (8*52+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow416
  · exact testShiftedRow417
  · exact testShiftedRow418
  · exact testShiftedRow419
  · exact testShiftedRow420
  · exact testShiftedRow421
  · exact testShiftedRow422
  · exact testShiftedRow423

private theorem testShiftedRow424 : validRow termsShifted tableShifted 424 = true := by decide +kernel
private theorem testShiftedRow425 : validRow termsShifted tableShifted 425 = true := by decide +kernel
private theorem testShiftedRow426 : validRow termsShifted tableShifted 426 = true := by decide +kernel
private theorem testShiftedRow427 : validRow termsShifted tableShifted 427 = true := by decide +kernel
private theorem testShiftedRow428 : validRow termsShifted tableShifted 428 = true := by decide +kernel
private theorem testShiftedRow429 : validRow termsShifted tableShifted 429 = true := by decide +kernel
private theorem testShiftedRow430 : validRow termsShifted tableShifted 430 = true := by decide +kernel
private theorem testShiftedRow431 : validRow termsShifted tableShifted 431 = true := by decide +kernel

theorem readShifted53 :
    every (fun i => validRow termsShifted tableShifted (8*53+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow424
  · exact testShiftedRow425
  · exact testShiftedRow426
  · exact testShiftedRow427
  · exact testShiftedRow428
  · exact testShiftedRow429
  · exact testShiftedRow430
  · exact testShiftedRow431

private theorem testShiftedRow432 : validRow termsShifted tableShifted 432 = true := by decide +kernel
private theorem testShiftedRow433 : validRow termsShifted tableShifted 433 = true := by decide +kernel
private theorem testShiftedRow434 : validRow termsShifted tableShifted 434 = true := by decide +kernel
private theorem testShiftedRow435 : validRow termsShifted tableShifted 435 = true := by decide +kernel
private theorem testShiftedRow436 : validRow termsShifted tableShifted 436 = true := by decide +kernel
private theorem testShiftedRow437 : validRow termsShifted tableShifted 437 = true := by decide +kernel
private theorem testShiftedRow438 : validRow termsShifted tableShifted 438 = true := by decide +kernel
private theorem testShiftedRow439 : validRow termsShifted tableShifted 439 = true := by decide +kernel

theorem readShifted54 :
    every (fun i => validRow termsShifted tableShifted (8*54+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow432
  · exact testShiftedRow433
  · exact testShiftedRow434
  · exact testShiftedRow435
  · exact testShiftedRow436
  · exact testShiftedRow437
  · exact testShiftedRow438
  · exact testShiftedRow439

private theorem testShiftedRow440 : validRow termsShifted tableShifted 440 = true := by decide +kernel
private theorem testShiftedRow441 : validRow termsShifted tableShifted 441 = true := by decide +kernel
private theorem testShiftedRow442 : validRow termsShifted tableShifted 442 = true := by decide +kernel
private theorem testShiftedRow443 : validRow termsShifted tableShifted 443 = true := by decide +kernel
private theorem testShiftedRow444 : validRow termsShifted tableShifted 444 = true := by decide +kernel
private theorem testShiftedRow445 : validRow termsShifted tableShifted 445 = true := by decide +kernel
private theorem testShiftedRow446 : validRow termsShifted tableShifted 446 = true := by decide +kernel
private theorem testShiftedRow447 : validRow termsShifted tableShifted 447 = true := by decide +kernel

theorem readShifted55 :
    every (fun i => validRow termsShifted tableShifted (8*55+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow440
  · exact testShiftedRow441
  · exact testShiftedRow442
  · exact testShiftedRow443
  · exact testShiftedRow444
  · exact testShiftedRow445
  · exact testShiftedRow446
  · exact testShiftedRow447

private theorem testShiftedRow448 : validRow termsShifted tableShifted 448 = true := by decide +kernel
private theorem testShiftedRow449 : validRow termsShifted tableShifted 449 = true := by decide +kernel
private theorem testShiftedRow450 : validRow termsShifted tableShifted 450 = true := by decide +kernel
private theorem testShiftedRow451 : validRow termsShifted tableShifted 451 = true := by decide +kernel
private theorem testShiftedRow452 : validRow termsShifted tableShifted 452 = true := by decide +kernel
private theorem testShiftedRow453 : validRow termsShifted tableShifted 453 = true := by decide +kernel
private theorem testShiftedRow454 : validRow termsShifted tableShifted 454 = true := by decide +kernel
private theorem testShiftedRow455 : validRow termsShifted tableShifted 455 = true := by decide +kernel

theorem readShifted56 :
    every (fun i => validRow termsShifted tableShifted (8*56+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow448
  · exact testShiftedRow449
  · exact testShiftedRow450
  · exact testShiftedRow451
  · exact testShiftedRow452
  · exact testShiftedRow453
  · exact testShiftedRow454
  · exact testShiftedRow455

private theorem testShiftedRow456 : validRow termsShifted tableShifted 456 = true := by decide +kernel
private theorem testShiftedRow457 : validRow termsShifted tableShifted 457 = true := by decide +kernel
private theorem testShiftedRow458 : validRow termsShifted tableShifted 458 = true := by decide +kernel
private theorem testShiftedRow459 : validRow termsShifted tableShifted 459 = true := by decide +kernel
private theorem testShiftedRow460 : validRow termsShifted tableShifted 460 = true := by decide +kernel
private theorem testShiftedRow461 : validRow termsShifted tableShifted 461 = true := by decide +kernel
private theorem testShiftedRow462 : validRow termsShifted tableShifted 462 = true := by decide +kernel
private theorem testShiftedRow463 : validRow termsShifted tableShifted 463 = true := by decide +kernel

theorem readShifted57 :
    every (fun i => validRow termsShifted tableShifted (8*57+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow456
  · exact testShiftedRow457
  · exact testShiftedRow458
  · exact testShiftedRow459
  · exact testShiftedRow460
  · exact testShiftedRow461
  · exact testShiftedRow462
  · exact testShiftedRow463

private theorem testShiftedRow464 : validRow termsShifted tableShifted 464 = true := by decide +kernel
private theorem testShiftedRow465 : validRow termsShifted tableShifted 465 = true := by decide +kernel
private theorem testShiftedRow466 : validRow termsShifted tableShifted 466 = true := by decide +kernel
private theorem testShiftedRow467 : validRow termsShifted tableShifted 467 = true := by decide +kernel
private theorem testShiftedRow468 : validRow termsShifted tableShifted 468 = true := by decide +kernel
private theorem testShiftedRow469 : validRow termsShifted tableShifted 469 = true := by decide +kernel
private theorem testShiftedRow470 : validRow termsShifted tableShifted 470 = true := by decide +kernel
private theorem testShiftedRow471 : validRow termsShifted tableShifted 471 = true := by decide +kernel

theorem readShifted58 :
    every (fun i => validRow termsShifted tableShifted (8*58+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow464
  · exact testShiftedRow465
  · exact testShiftedRow466
  · exact testShiftedRow467
  · exact testShiftedRow468
  · exact testShiftedRow469
  · exact testShiftedRow470
  · exact testShiftedRow471

private theorem testShiftedRow472 : validRow termsShifted tableShifted 472 = true := by decide +kernel
private theorem testShiftedRow473 : validRow termsShifted tableShifted 473 = true := by decide +kernel
private theorem testShiftedRow474 : validRow termsShifted tableShifted 474 = true := by decide +kernel
private theorem testShiftedRow475 : validRow termsShifted tableShifted 475 = true := by decide +kernel
private theorem testShiftedRow476 : validRow termsShifted tableShifted 476 = true := by decide +kernel
private theorem testShiftedRow477 : validRow termsShifted tableShifted 477 = true := by decide +kernel
private theorem testShiftedRow478 : validRow termsShifted tableShifted 478 = true := by decide +kernel
private theorem testShiftedRow479 : validRow termsShifted tableShifted 479 = true := by decide +kernel

theorem readShifted59 :
    every (fun i => validRow termsShifted tableShifted (8*59+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow472
  · exact testShiftedRow473
  · exact testShiftedRow474
  · exact testShiftedRow475
  · exact testShiftedRow476
  · exact testShiftedRow477
  · exact testShiftedRow478
  · exact testShiftedRow479

private theorem testShiftedRow480 : validRow termsShifted tableShifted 480 = true := by decide +kernel
private theorem testShiftedRow481 : validRow termsShifted tableShifted 481 = true := by decide +kernel
private theorem testShiftedRow482 : validRow termsShifted tableShifted 482 = true := by decide +kernel
private theorem testShiftedRow483 : validRow termsShifted tableShifted 483 = true := by decide +kernel
private theorem testShiftedRow484 : validRow termsShifted tableShifted 484 = true := by decide +kernel
private theorem testShiftedRow485 : validRow termsShifted tableShifted 485 = true := by decide +kernel
private theorem testShiftedRow486 : validRow termsShifted tableShifted 486 = true := by decide +kernel
private theorem testShiftedRow487 : validRow termsShifted tableShifted 487 = true := by decide +kernel

theorem readShifted60 :
    every (fun i => validRow termsShifted tableShifted (8*60+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow480
  · exact testShiftedRow481
  · exact testShiftedRow482
  · exact testShiftedRow483
  · exact testShiftedRow484
  · exact testShiftedRow485
  · exact testShiftedRow486
  · exact testShiftedRow487

private theorem testShiftedRow488 : validRow termsShifted tableShifted 488 = true := by decide +kernel
private theorem testShiftedRow489 : validRow termsShifted tableShifted 489 = true := by decide +kernel
private theorem testShiftedRow490 : validRow termsShifted tableShifted 490 = true := by decide +kernel
private theorem testShiftedRow491 : validRow termsShifted tableShifted 491 = true := by decide +kernel
private theorem testShiftedRow492 : validRow termsShifted tableShifted 492 = true := by decide +kernel
private theorem testShiftedRow493 : validRow termsShifted tableShifted 493 = true := by decide +kernel
private theorem testShiftedRow494 : validRow termsShifted tableShifted 494 = true := by decide +kernel
private theorem testShiftedRow495 : validRow termsShifted tableShifted 495 = true := by decide +kernel

theorem readShifted61 :
    every (fun i => validRow termsShifted tableShifted (8*61+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow488
  · exact testShiftedRow489
  · exact testShiftedRow490
  · exact testShiftedRow491
  · exact testShiftedRow492
  · exact testShiftedRow493
  · exact testShiftedRow494
  · exact testShiftedRow495

private theorem testShiftedRow496 : validRow termsShifted tableShifted 496 = true := by decide +kernel
private theorem testShiftedRow497 : validRow termsShifted tableShifted 497 = true := by decide +kernel
private theorem testShiftedRow498 : validRow termsShifted tableShifted 498 = true := by decide +kernel
private theorem testShiftedRow499 : validRow termsShifted tableShifted 499 = true := by decide +kernel
private theorem testShiftedRow500 : validRow termsShifted tableShifted 500 = true := by decide +kernel
private theorem testShiftedRow501 : validRow termsShifted tableShifted 501 = true := by decide +kernel
private theorem testShiftedRow502 : validRow termsShifted tableShifted 502 = true := by decide +kernel
private theorem testShiftedRow503 : validRow termsShifted tableShifted 503 = true := by decide +kernel

theorem readShifted62 :
    every (fun i => validRow termsShifted tableShifted (8*62+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow496
  · exact testShiftedRow497
  · exact testShiftedRow498
  · exact testShiftedRow499
  · exact testShiftedRow500
  · exact testShiftedRow501
  · exact testShiftedRow502
  · exact testShiftedRow503

private theorem testShiftedRow504 : validRow termsShifted tableShifted 504 = true := by decide +kernel
private theorem testShiftedRow505 : validRow termsShifted tableShifted 505 = true := by decide +kernel
private theorem testShiftedRow506 : validRow termsShifted tableShifted 506 = true := by decide +kernel
private theorem testShiftedRow507 : validRow termsShifted tableShifted 507 = true := by decide +kernel
private theorem testShiftedRow508 : validRow termsShifted tableShifted 508 = true := by decide +kernel
private theorem testShiftedRow509 : validRow termsShifted tableShifted 509 = true := by decide +kernel
private theorem testShiftedRow510 : validRow termsShifted tableShifted 510 = true := by decide +kernel
private theorem testShiftedRow511 : validRow termsShifted tableShifted 511 = true := by decide +kernel

theorem readShifted63 :
    every (fun i => validRow termsShifted tableShifted (8*63+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow504
  · exact testShiftedRow505
  · exact testShiftedRow506
  · exact testShiftedRow507
  · exact testShiftedRow508
  · exact testShiftedRow509
  · exact testShiftedRow510
  · exact testShiftedRow511

end Theory.KitaevStrict.JW.Stages.Rotor.Formula
