import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128Eps

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private abbrev EI := @SwNatBst.empty Int
private abbrev NI := @SwNatBst.node Int

private theorem seg_1537_0 : evalQuadMassHi28Seg 16 81377 639 = 6487141708463594634452674 := by decide +kernel
private theorem bin_1537_ok : certInv128FromL 1537 ((eps128Val (1537 - 1) + 1) / 2) ((eps128Val 1537 + 1) / 2) = 648714170846360 := by
  have hL0 : (eps128Val (1537 - 1) + 1) / 2 = 81377 := by decide +kernel
  have hL1 : (eps128Val 1537 + 1) / 2 = 82016 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6487141708463594634452674) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 639) (by decide +kernel) (by decide +kernel) seg_1537_0 ?_
  change runQuadMassHi28 16 131072 1 82016 82016 6487141708463594634452674 = 6487141708463594634452674
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1538_0 : evalQuadMassHi28Seg 16 82016 643 = 6012993912955071338383927 := by decide +kernel
private theorem bin_1538_ok : certInv128FromL 1538 ((eps128Val (1538 - 1) + 1) / 2) ((eps128Val 1538 + 1) / 2) = 601299391295508 := by
  have hL0 : (eps128Val (1538 - 1) + 1) / 2 = 82016 := by decide +kernel
  have hL1 : (eps128Val 1538 + 1) / 2 = 82659 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6012993912955071338383927) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 643) (by decide +kernel) (by decide +kernel) seg_1538_0 ?_
  change runQuadMassHi28 16 131072 1 82659 82659 6012993912955071338383927 = 6012993912955071338383927
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1539_0 : evalQuadMassHi28Seg 16 82659 648 = 6206838282783766906964748 := by decide +kernel
private theorem bin_1539_ok : certInv128FromL 1539 ((eps128Val (1539 - 1) + 1) / 2) ((eps128Val 1539 + 1) / 2) = 620683828278377 := by
  have hL0 : (eps128Val (1539 - 1) + 1) / 2 = 82659 := by decide +kernel
  have hL1 : (eps128Val 1539 + 1) / 2 = 83307 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6206838282783766906964748) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 648) (by decide +kernel) (by decide +kernel) seg_1539_0 ?_
  change runQuadMassHi28 16 131072 1 83307 83307 6206838282783766906964748 = 6206838282783766906964748
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1540_0 : evalQuadMassHi28Seg 16 83307 654 = 6816430819800126423333358 := by decide +kernel
private theorem bin_1540_ok : certInv128FromL 1540 ((eps128Val (1540 - 1) + 1) / 2) ((eps128Val 1540 + 1) / 2) = 681643081980013 := by
  have hL0 : (eps128Val (1540 - 1) + 1) / 2 = 83307 := by decide +kernel
  have hL1 : (eps128Val 1540 + 1) / 2 = 83961 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6816430819800126423333358) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 654) (by decide +kernel) (by decide +kernel) seg_1540_0 ?_
  change runQuadMassHi28 16 131072 1 83961 83961 6816430819800126423333358 = 6816430819800126423333358
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1541_0 : evalQuadMassHi28Seg 16 83961 658 = 5693971613109802144548812 := by decide +kernel
private theorem bin_1541_ok : certInv128FromL 1541 ((eps128Val (1541 - 1) + 1) / 2) ((eps128Val 1541 + 1) / 2) = 569397161310981 := by
  have hL0 : (eps128Val (1541 - 1) + 1) / 2 = 83961 := by decide +kernel
  have hL1 : (eps128Val 1541 + 1) / 2 = 84619 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5693971613109802144548812) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 658) (by decide +kernel) (by decide +kernel) seg_1541_0 ?_
  change runQuadMassHi28 16 131072 1 84619 84619 5693971613109802144548812 = 5693971613109802144548812
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1542_0 : evalQuadMassHi28Seg 16 84619 664 = 6944999545469654847886744 := by decide +kernel
private theorem bin_1542_ok : certInv128FromL 1542 ((eps128Val (1542 - 1) + 1) / 2) ((eps128Val 1542 + 1) / 2) = 694499954546966 := by
  have hL0 : (eps128Val (1542 - 1) + 1) / 2 = 84619 := by decide +kernel
  have hL1 : (eps128Val 1542 + 1) / 2 = 85283 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6944999545469654847886744) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 664) (by decide +kernel) (by decide +kernel) seg_1542_0 ?_
  change runQuadMassHi28 16 131072 1 85283 85283 6944999545469654847886744 = 6944999545469654847886744
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1543_0 : evalQuadMassHi28Seg 16 85283 669 = 6540306448748847767320362 := by decide +kernel
private theorem bin_1543_ok : certInv128FromL 1543 ((eps128Val (1543 - 1) + 1) / 2) ((eps128Val 1543 + 1) / 2) = 654030644874885 := by
  have hL0 : (eps128Val (1543 - 1) + 1) / 2 = 85283 := by decide +kernel
  have hL1 : (eps128Val 1543 + 1) / 2 = 85952 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6540306448748847767320362) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 669) (by decide +kernel) (by decide +kernel) seg_1543_0 ?_
  change runQuadMassHi28 16 131072 1 85952 85952 6540306448748847767320362 = 6540306448748847767320362
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1544_0 : evalQuadMassHi28Seg 16 85952 674 = 6547962271826286091477180 := by decide +kernel
private theorem bin_1544_ok : certInv128FromL 1544 ((eps128Val (1544 - 1) + 1) / 2) ((eps128Val 1544 + 1) / 2) = 654796227182629 := by
  have hL0 : (eps128Val (1544 - 1) + 1) / 2 = 85952 := by decide +kernel
  have hL1 : (eps128Val 1544 + 1) / 2 = 86626 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6547962271826286091477180) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 674) (by decide +kernel) (by decide +kernel) seg_1544_0 ?_
  change runQuadMassHi28 16 131072 1 86626 86626 6547962271826286091477180 = 6547962271826286091477180
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1545_0 : evalQuadMassHi28Seg 16 86626 679 = 6324190310245242806845529 := by decide +kernel
private theorem bin_1545_ok : certInv128FromL 1545 ((eps128Val (1545 - 1) + 1) / 2) ((eps128Val 1545 + 1) / 2) = 632419031024525 := by
  have hL0 : (eps128Val (1545 - 1) + 1) / 2 = 86626 := by decide +kernel
  have hL1 : (eps128Val 1545 + 1) / 2 = 87305 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6324190310245242806845529) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 679) (by decide +kernel) (by decide +kernel) seg_1545_0 ?_
  change runQuadMassHi28 16 131072 1 87305 87305 6324190310245242806845529 = 6324190310245242806845529
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1546_0 : evalQuadMassHi28Seg 16 87305 685 = 6046684665032578728705341 := by decide +kernel
private theorem bin_1546_ok : certInv128FromL 1546 ((eps128Val (1546 - 1) + 1) / 2) ((eps128Val 1546 + 1) / 2) = 604668466503258 := by
  have hL0 : (eps128Val (1546 - 1) + 1) / 2 = 87305 := by decide +kernel
  have hL1 : (eps128Val 1546 + 1) / 2 = 87990 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6046684665032578728705341) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 685) (by decide +kernel) (by decide +kernel) seg_1546_0 ?_
  change runQuadMassHi28 16 131072 1 87990 87990 6046684665032578728705341 = 6046684665032578728705341
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1547_0 : evalQuadMassHi28Seg 16 87990 690 = 6964049394684256619601851 := by decide +kernel
private theorem bin_1547_ok : certInv128FromL 1547 ((eps128Val (1547 - 1) + 1) / 2) ((eps128Val 1547 + 1) / 2) = 696404939468426 := by
  have hL0 : (eps128Val (1547 - 1) + 1) / 2 = 87990 := by decide +kernel
  have hL1 : (eps128Val 1547 + 1) / 2 = 88680 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6964049394684256619601851) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 690) (by decide +kernel) (by decide +kernel) seg_1547_0 ?_
  change runQuadMassHi28 16 131072 1 88680 88680 6964049394684256619601851 = 6964049394684256619601851
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1548_0 : evalQuadMassHi28Seg 16 88680 696 = 6176987720739513443400513 := by decide +kernel
private theorem bin_1548_ok : certInv128FromL 1548 ((eps128Val (1548 - 1) + 1) / 2) ((eps128Val 1548 + 1) / 2) = 617698772073952 := by
  have hL0 : (eps128Val (1548 - 1) + 1) / 2 = 88680 := by decide +kernel
  have hL1 : (eps128Val 1548 + 1) / 2 = 89376 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6176987720739513443400513) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 696) (by decide +kernel) (by decide +kernel) seg_1548_0 ?_
  change runQuadMassHi28 16 131072 1 89376 89376 6176987720739513443400513 = 6176987720739513443400513
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1549_0 : evalQuadMassHi28Seg 16 89376 701 = 7245109635948153780695288 := by decide +kernel
private theorem bin_1549_ok : certInv128FromL 1549 ((eps128Val (1549 - 1) + 1) / 2) ((eps128Val 1549 + 1) / 2) = 724510963594816 := by
  have hL0 : (eps128Val (1549 - 1) + 1) / 2 = 89376 := by decide +kernel
  have hL1 : (eps128Val 1549 + 1) / 2 = 90077 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 7245109635948153780695288) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 701) (by decide +kernel) (by decide +kernel) seg_1549_0 ?_
  change runQuadMassHi28 16 131072 1 90077 90077 7245109635948153780695288 = 7245109635948153780695288
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1550_0 : evalQuadMassHi28Seg 16 90077 706 = 5751400417276898818241436 := by decide +kernel
private theorem bin_1550_ok : certInv128FromL 1550 ((eps128Val (1550 - 1) + 1) / 2) ((eps128Val 1550 + 1) / 2) = 575140041727690 := by
  have hL0 : (eps128Val (1550 - 1) + 1) / 2 = 90077 := by decide +kernel
  have hL1 : (eps128Val 1550 + 1) / 2 = 90783 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5751400417276898818241436) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 706) (by decide +kernel) (by decide +kernel) seg_1550_0 ?_
  change runQuadMassHi28 16 131072 1 90783 90783 5751400417276898818241436 = 5751400417276898818241436
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1551_0 : evalQuadMassHi28Seg 16 90783 712 = 6912145697783866616472938 := by decide +kernel
private theorem bin_1551_ok : certInv128FromL 1551 ((eps128Val (1551 - 1) + 1) / 2) ((eps128Val 1551 + 1) / 2) = 691214569778387 := by
  have hL0 : (eps128Val (1551 - 1) + 1) / 2 = 90783 := by decide +kernel
  have hL1 : (eps128Val 1551 + 1) / 2 = 91495 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6912145697783866616472938) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 712) (by decide +kernel) (by decide +kernel) seg_1551_0 ?_
  change runQuadMassHi28 16 131072 1 91495 91495 6912145697783866616472938 = 6912145697783866616472938
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1552_0 : evalQuadMassHi28Seg 16 91495 718 = 6259961580239427245027556 := by decide +kernel
private theorem bin_1552_ok : certInv128FromL 1552 ((eps128Val (1552 - 1) + 1) / 2) ((eps128Val 1552 + 1) / 2) = 625996158023943 := by
  have hL0 : (eps128Val (1552 - 1) + 1) / 2 = 91495 := by decide +kernel
  have hL1 : (eps128Val 1552 + 1) / 2 = 92213 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6259961580239427245027556) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 718) (by decide +kernel) (by decide +kernel) seg_1552_0 ?_
  change runQuadMassHi28 16 131072 1 92213 92213 6259961580239427245027556 = 6259961580239427245027556
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1553_0 : evalQuadMassHi28Seg 16 92213 723 = 6804705544428927495779495 := by decide +kernel
private theorem bin_1553_ok : certInv128FromL 1553 ((eps128Val (1553 - 1) + 1) / 2) ((eps128Val 1553 + 1) / 2) = 680470554442893 := by
  have hL0 : (eps128Val (1553 - 1) + 1) / 2 = 92213 := by decide +kernel
  have hL1 : (eps128Val 1553 + 1) / 2 = 92936 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6804705544428927495779495) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 723) (by decide +kernel) (by decide +kernel) seg_1553_0 ?_
  change runQuadMassHi28 16 131072 1 92936 92936 6804705544428927495779495 = 6804705544428927495779495
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1554_0 : evalQuadMassHi28Seg 16 92936 729 = 6592490960871984828066917 := by decide +kernel
private theorem bin_1554_ok : certInv128FromL 1554 ((eps128Val (1554 - 1) + 1) / 2) ((eps128Val 1554 + 1) / 2) = 659249096087199 := by
  have hL0 : (eps128Val (1554 - 1) + 1) / 2 = 92936 := by decide +kernel
  have hL1 : (eps128Val 1554 + 1) / 2 = 93665 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6592490960871984828066917) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 729) (by decide +kernel) (by decide +kernel) seg_1554_0 ?_
  change runQuadMassHi28 16 131072 1 93665 93665 6592490960871984828066917 = 6592490960871984828066917
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1555_0 : evalQuadMassHi28Seg 16 93665 734 = 6221784859944747799791682 := by decide +kernel
private theorem bin_1555_ok : certInv128FromL 1555 ((eps128Val (1555 - 1) + 1) / 2) ((eps128Val 1555 + 1) / 2) = 622178485994475 := by
  have hL0 : (eps128Val (1555 - 1) + 1) / 2 = 93665 := by decide +kernel
  have hL1 : (eps128Val 1555 + 1) / 2 = 94399 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6221784859944747799791682) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 734) (by decide +kernel) (by decide +kernel) seg_1555_0 ?_
  change runQuadMassHi28 16 131072 1 94399 94399 6221784859944747799791682 = 6221784859944747799791682
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1556_0 : evalQuadMassHi28Seg 16 94399 741 = 6490531301188654598048408 := by decide +kernel
private theorem bin_1556_ok : certInv128FromL 1556 ((eps128Val (1556 - 1) + 1) / 2) ((eps128Val 1556 + 1) / 2) = 649053130118866 := by
  have hL0 : (eps128Val (1556 - 1) + 1) / 2 = 94399 := by decide +kernel
  have hL1 : (eps128Val 1556 + 1) / 2 = 95140 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6490531301188654598048408) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 741) (by decide +kernel) (by decide +kernel) seg_1556_0 ?_
  change runQuadMassHi28 16 131072 1 95140 95140 6490531301188654598048408 = 6490531301188654598048408
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1557_0 : evalQuadMassHi28Seg 16 95140 746 = 6386619562327931044287628 := by decide +kernel
private theorem bin_1557_ok : certInv128FromL 1557 ((eps128Val (1557 - 1) + 1) / 2) ((eps128Val 1557 + 1) / 2) = 638661956232794 := by
  have hL0 : (eps128Val (1557 - 1) + 1) / 2 = 95140 := by decide +kernel
  have hL1 : (eps128Val 1557 + 1) / 2 = 95886 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6386619562327931044287628) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 746) (by decide +kernel) (by decide +kernel) seg_1557_0 ?_
  change runQuadMassHi28 16 131072 1 95886 95886 6386619562327931044287628 = 6386619562327931044287628
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1558_0 : evalQuadMassHi28Seg 16 95886 752 = 6648806858341367013373073 := by decide +kernel
private theorem bin_1558_ok : certInv128FromL 1558 ((eps128Val (1558 - 1) + 1) / 2) ((eps128Val 1558 + 1) / 2) = 664880685834137 := by
  have hL0 : (eps128Val (1558 - 1) + 1) / 2 = 95886 := by decide +kernel
  have hL1 : (eps128Val 1558 + 1) / 2 = 96638 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6648806858341367013373073) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 752) (by decide +kernel) (by decide +kernel) seg_1558_0 ?_
  change runQuadMassHi28 16 131072 1 96638 96638 6648806858341367013373073 = 6648806858341367013373073
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1559_0 : evalQuadMassHi28Seg 16 96638 758 = 6134041734898363390441614 := by decide +kernel
private theorem bin_1559_ok : certInv128FromL 1559 ((eps128Val (1559 - 1) + 1) / 2) ((eps128Val 1559 + 1) / 2) = 613404173489837 := by
  have hL0 : (eps128Val (1559 - 1) + 1) / 2 = 96638 := by decide +kernel
  have hL1 : (eps128Val 1559 + 1) / 2 = 97396 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6134041734898363390441614) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 758) (by decide +kernel) (by decide +kernel) seg_1559_0 ?_
  change runQuadMassHi28 16 131072 1 97396 97396 6134041734898363390441614 = 6134041734898363390441614
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1560_0 : evalQuadMassHi28Seg 16 97396 764 = 6596883998822639307396655 := by decide +kernel
private theorem bin_1560_ok : certInv128FromL 1560 ((eps128Val (1560 - 1) + 1) / 2) ((eps128Val 1560 + 1) / 2) = 659688399882264 := by
  have hL0 : (eps128Val (1560 - 1) + 1) / 2 = 97396 := by decide +kernel
  have hL1 : (eps128Val 1560 + 1) / 2 = 98160 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6596883998822639307396655) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 764) (by decide +kernel) (by decide +kernel) seg_1560_0 ?_
  change runQuadMassHi28 16 131072 1 98160 98160 6596883998822639307396655 = 6596883998822639307396655
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1561_0 : evalQuadMassHi28Seg 16 98160 770 = 6290802863557388535249032 := by decide +kernel
private theorem bin_1561_ok : certInv128FromL 1561 ((eps128Val (1561 - 1) + 1) / 2) ((eps128Val 1561 + 1) / 2) = 629080286355739 := by
  have hL0 : (eps128Val (1561 - 1) + 1) / 2 = 98160 := by decide +kernel
  have hL1 : (eps128Val 1561 + 1) / 2 = 98930 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6290802863557388535249032) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 770) (by decide +kernel) (by decide +kernel) seg_1561_0 ?_
  change runQuadMassHi28 16 131072 1 98930 98930 6290802863557388535249032 = 6290802863557388535249032
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1562_0 : evalQuadMassHi28Seg 16 98930 776 = 6394452632997289443786899 := by decide +kernel
private theorem bin_1562_ok : certInv128FromL 1562 ((eps128Val (1562 - 1) + 1) / 2) ((eps128Val 1562 + 1) / 2) = 639445263299729 := by
  have hL0 : (eps128Val (1562 - 1) + 1) / 2 = 98930 := by decide +kernel
  have hL1 : (eps128Val 1562 + 1) / 2 = 99706 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6394452632997289443786899) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 776) (by decide +kernel) (by decide +kernel) seg_1562_0 ?_
  change runQuadMassHi28 16 131072 1 99706 99706 6394452632997289443786899 = 6394452632997289443786899
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1563_0 : evalQuadMassHi28Seg 16 99706 782 = 6145031079315414038426163 := by decide +kernel
private theorem bin_1563_ok : certInv128FromL 1563 ((eps128Val (1563 - 1) + 1) / 2) ((eps128Val 1563 + 1) / 2) = 614503107931542 := by
  have hL0 : (eps128Val (1563 - 1) + 1) / 2 = 99706 := by decide +kernel
  have hL1 : (eps128Val 1563 + 1) / 2 = 100488 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6145031079315414038426163) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 782) (by decide +kernel) (by decide +kernel) seg_1563_0 ?_
  change runQuadMassHi28 16 131072 1 100488 100488 6145031079315414038426163 = 6145031079315414038426163
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1564_0 : evalQuadMassHi28Seg 16 100488 788 = 6443673843559556425713918 := by decide +kernel
private theorem bin_1564_ok : certInv128FromL 1564 ((eps128Val (1564 - 1) + 1) / 2) ((eps128Val 1564 + 1) / 2) = 644367384355956 := by
  have hL0 : (eps128Val (1564 - 1) + 1) / 2 = 100488 := by decide +kernel
  have hL1 : (eps128Val 1564 + 1) / 2 = 101276 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6443673843559556425713918) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 788) (by decide +kernel) (by decide +kernel) seg_1564_0 ?_
  change runQuadMassHi28 16 131072 1 101276 101276 6443673843559556425713918 = 6443673843559556425713918
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1565_0 : evalQuadMassHi28Seg 16 101276 794 = 6245579507440216816015083 := by decide +kernel
private theorem bin_1565_ok : certInv128FromL 1565 ((eps128Val (1565 - 1) + 1) / 2) ((eps128Val 1565 + 1) / 2) = 624557950744022 := by
  have hL0 : (eps128Val (1565 - 1) + 1) / 2 = 101276 := by decide +kernel
  have hL1 : (eps128Val 1565 + 1) / 2 = 102070 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6245579507440216816015083) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 794) (by decide +kernel) (by decide +kernel) seg_1565_0 ?_
  change runQuadMassHi28 16 131072 1 102070 102070 6245579507440216816015083 = 6245579507440216816015083
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1566_0 : evalQuadMassHi28Seg 16 102070 801 = 6342721926107956837974492 := by decide +kernel
private theorem bin_1566_ok : certInv128FromL 1566 ((eps128Val (1566 - 1) + 1) / 2) ((eps128Val 1566 + 1) / 2) = 634272192610796 := by
  have hL0 : (eps128Val (1566 - 1) + 1) / 2 = 102070 := by decide +kernel
  have hL1 : (eps128Val 1566 + 1) / 2 = 102871 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6342721926107956837974492) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 801) (by decide +kernel) (by decide +kernel) seg_1566_0 ?_
  change runQuadMassHi28 16 131072 1 102871 102871 6342721926107956837974492 = 6342721926107956837974492
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1567_0 : evalQuadMassHi28Seg 16 102871 806 = 6390872107726192270497031 := by decide +kernel
private theorem bin_1567_ok : certInv128FromL 1567 ((eps128Val (1567 - 1) + 1) / 2) ((eps128Val 1567 + 1) / 2) = 639087210772620 := by
  have hL0 : (eps128Val (1567 - 1) + 1) / 2 = 102871 := by decide +kernel
  have hL1 : (eps128Val 1567 + 1) / 2 = 103677 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6390872107726192270497031) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 806) (by decide +kernel) (by decide +kernel) seg_1567_0 ?_
  change runQuadMassHi28 16 131072 1 103677 103677 6390872107726192270497031 = 6390872107726192270497031
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1568_0 : evalQuadMassHi28Seg 16 103677 814 = 6678450788176338464312769 := by decide +kernel
private theorem bin_1568_ok : certInv128FromL 1568 ((eps128Val (1568 - 1) + 1) / 2) ((eps128Val 1568 + 1) / 2) = 667845078817634 := by
  have hL0 : (eps128Val (1568 - 1) + 1) / 2 = 103677 := by decide +kernel
  have hL1 : (eps128Val 1568 + 1) / 2 = 104491 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6678450788176338464312769) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 814) (by decide +kernel) (by decide +kernel) seg_1568_0 ?_
  change runQuadMassHi28 16 131072 1 104491 104491 6678450788176338464312769 = 6678450788176338464312769
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1569_0 : evalQuadMassHi28Seg 16 104491 819 = 6959093634708541125381319 := by decide +kernel
private theorem bin_1569_ok : certInv128FromL 1569 ((eps128Val (1569 - 1) + 1) / 2) ((eps128Val 1569 + 1) / 2) = 695909363470855 := by
  have hL0 : (eps128Val (1569 - 1) + 1) / 2 = 104491 := by decide +kernel
  have hL1 : (eps128Val 1569 + 1) / 2 = 105310 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6959093634708541125381319) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 819) (by decide +kernel) (by decide +kernel) seg_1569_0 ?_
  change runQuadMassHi28 16 131072 1 105310 105310 6959093634708541125381319 = 6959093634708541125381319
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1570_0 : evalQuadMassHi28Seg 16 105310 826 = 6290294987466481495345250 := by decide +kernel
private theorem bin_1570_ok : certInv128FromL 1570 ((eps128Val (1570 - 1) + 1) / 2) ((eps128Val 1570 + 1) / 2) = 629029498746649 := by
  have hL0 : (eps128Val (1570 - 1) + 1) / 2 = 105310 := by decide +kernel
  have hL1 : (eps128Val 1570 + 1) / 2 = 106136 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6290294987466481495345250) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 826) (by decide +kernel) (by decide +kernel) seg_1570_0 ?_
  change runQuadMassHi28 16 131072 1 106136 106136 6290294987466481495345250 = 6290294987466481495345250
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1571_0 : evalQuadMassHi28Seg 16 106136 833 = 5865213745265557345870517 := by decide +kernel
private theorem bin_1571_ok : certInv128FromL 1571 ((eps128Val (1571 - 1) + 1) / 2) ((eps128Val 1571 + 1) / 2) = 586521374526556 := by
  have hL0 : (eps128Val (1571 - 1) + 1) / 2 = 106136 := by decide +kernel
  have hL1 : (eps128Val 1571 + 1) / 2 = 106969 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5865213745265557345870517) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 833) (by decide +kernel) (by decide +kernel) seg_1571_0 ?_
  change runQuadMassHi28 16 131072 1 106969 106969 5865213745265557345870517 = 5865213745265557345870517
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1572_0 : evalQuadMassHi28Seg 16 106969 839 = 6380138709182470696712820 := by decide +kernel
private theorem bin_1572_ok : certInv128FromL 1572 ((eps128Val (1572 - 1) + 1) / 2) ((eps128Val 1572 + 1) / 2) = 638013870918248 := by
  have hL0 : (eps128Val (1572 - 1) + 1) / 2 = 106969 := by decide +kernel
  have hL1 : (eps128Val 1572 + 1) / 2 = 107808 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6380138709182470696712820) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 839) (by decide +kernel) (by decide +kernel) seg_1572_0 ?_
  change runQuadMassHi28 16 131072 1 107808 107808 6380138709182470696712820 = 6380138709182470696712820
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1573_0 : evalQuadMassHi28Seg 16 107808 845 = 5913355619688040804215841 := by decide +kernel
private theorem bin_1573_ok : certInv128FromL 1573 ((eps128Val (1573 - 1) + 1) / 2) ((eps128Val 1573 + 1) / 2) = 591335561968805 := by
  have hL0 : (eps128Val (1573 - 1) + 1) / 2 = 107808 := by decide +kernel
  have hL1 : (eps128Val 1573 + 1) / 2 = 108653 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5913355619688040804215841) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 845) (by decide +kernel) (by decide +kernel) seg_1573_0 ?_
  change runQuadMassHi28 16 131072 1 108653 108653 5913355619688040804215841 = 5913355619688040804215841
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1574_0 : evalQuadMassHi28Seg 16 108653 852 = 6555135543565608361573308 := by decide +kernel
private theorem bin_1574_ok : certInv128FromL 1574 ((eps128Val (1574 - 1) + 1) / 2) ((eps128Val 1574 + 1) / 2) = 655513554356561 := by
  have hL0 : (eps128Val (1574 - 1) + 1) / 2 = 108653 := by decide +kernel
  have hL1 : (eps128Val 1574 + 1) / 2 = 109505 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6555135543565608361573308) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 852) (by decide +kernel) (by decide +kernel) seg_1574_0 ?_
  change runQuadMassHi28 16 131072 1 109505 109505 6555135543565608361573308 = 6555135543565608361573308
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1575_0 : evalQuadMassHi28Seg 16 109505 859 = 6549781764983833336333069 := by decide +kernel
private theorem bin_1575_ok : certInv128FromL 1575 ((eps128Val (1575 - 1) + 1) / 2) ((eps128Val 1575 + 1) / 2) = 654978176498384 := by
  have hL0 : (eps128Val (1575 - 1) + 1) / 2 = 109505 := by decide +kernel
  have hL1 : (eps128Val 1575 + 1) / 2 = 110364 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6549781764983833336333069) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 859) (by decide +kernel) (by decide +kernel) seg_1575_0 ?_
  change runQuadMassHi28 16 131072 1 110364 110364 6549781764983833336333069 = 6549781764983833336333069
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1576_0 : evalQuadMassHi28Seg 16 110364 866 = 6453448517441319075138049 := by decide +kernel
private theorem bin_1576_ok : certInv128FromL 1576 ((eps128Val (1576 - 1) + 1) / 2) ((eps128Val 1576 + 1) / 2) = 645344851744132 := by
  have hL0 : (eps128Val (1576 - 1) + 1) / 2 = 110364 := by decide +kernel
  have hL1 : (eps128Val 1576 + 1) / 2 = 111230 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6453448517441319075138049) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 866) (by decide +kernel) (by decide +kernel) seg_1576_0 ?_
  change runQuadMassHi28 16 131072 1 111230 111230 6453448517441319075138049 = 6453448517441319075138049
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1577_0 : evalQuadMassHi28Seg 16 111230 872 = 6268767804775318324900998 := by decide +kernel
private theorem bin_1577_ok : certInv128FromL 1577 ((eps128Val (1577 - 1) + 1) / 2) ((eps128Val 1577 + 1) / 2) = 626876780477532 := by
  have hL0 : (eps128Val (1577 - 1) + 1) / 2 = 111230 := by decide +kernel
  have hL1 : (eps128Val 1577 + 1) / 2 = 112102 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6268767804775318324900998) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 872) (by decide +kernel) (by decide +kernel) seg_1577_0 ?_
  change runQuadMassHi28 16 131072 1 112102 112102 6268767804775318324900998 = 6268767804775318324900998
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1578_0 : evalQuadMassHi28Seg 16 112102 879 = 6486408957059689665259300 := by decide +kernel
private theorem bin_1578_ok : certInv128FromL 1578 ((eps128Val (1578 - 1) + 1) / 2) ((eps128Val 1578 + 1) / 2) = 648640895705969 := by
  have hL0 : (eps128Val (1578 - 1) + 1) / 2 = 112102 := by decide +kernel
  have hL1 : (eps128Val 1578 + 1) / 2 = 112981 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6486408957059689665259300) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 879) (by decide +kernel) (by decide +kernel) seg_1578_0 ?_
  change runQuadMassHi28 16 131072 1 112981 112981 6486408957059689665259300 = 6486408957059689665259300
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1579_0 : evalQuadMassHi28Seg 16 112981 886 = 6434679783521924026260887 := by decide +kernel
private theorem bin_1579_ok : certInv128FromL 1579 ((eps128Val (1579 - 1) + 1) / 2) ((eps128Val 1579 + 1) / 2) = 643467978352193 := by
  have hL0 : (eps128Val (1579 - 1) + 1) / 2 = 112981 := by decide +kernel
  have hL1 : (eps128Val 1579 + 1) / 2 = 113867 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6434679783521924026260887) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 886) (by decide +kernel) (by decide +kernel) seg_1579_0 ?_
  change runQuadMassHi28 16 131072 1 113867 113867 6434679783521924026260887 = 6434679783521924026260887
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1580_0 : evalQuadMassHi28Seg 16 113867 894 = 6296920142281570647329993 := by decide +kernel
private theorem bin_1580_ok : certInv128FromL 1580 ((eps128Val (1580 - 1) + 1) / 2) ((eps128Val 1580 + 1) / 2) = 629692014228158 := by
  have hL0 : (eps128Val (1580 - 1) + 1) / 2 = 113867 := by decide +kernel
  have hL1 : (eps128Val 1580 + 1) / 2 = 114761 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6296920142281570647329993) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 894) (by decide +kernel) (by decide +kernel) seg_1580_0 ?_
  change runQuadMassHi28 16 131072 1 114761 114761 6296920142281570647329993 = 6296920142281570647329993
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1581_0 : evalQuadMassHi28Seg 16 114761 900 = 6598423034191064391612565 := by decide +kernel
private theorem bin_1581_ok : certInv128FromL 1581 ((eps128Val (1581 - 1) + 1) / 2) ((eps128Val 1581 + 1) / 2) = 659842303419107 := by
  have hL0 : (eps128Val (1581 - 1) + 1) / 2 = 114761 := by decide +kernel
  have hL1 : (eps128Val 1581 + 1) / 2 = 115661 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6598423034191064391612565) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 900) (by decide +kernel) (by decide +kernel) seg_1581_0 ?_
  change runQuadMassHi28 16 131072 1 115661 115661 6598423034191064391612565 = 6598423034191064391612565
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1582_0 : evalQuadMassHi28Seg 16 115661 907 = 5943819268952212403744666 := by decide +kernel
private theorem bin_1582_ok : certInv128FromL 1582 ((eps128Val (1582 - 1) + 1) / 2) ((eps128Val 1582 + 1) / 2) = 594381926895222 := by
  have hL0 : (eps128Val (1582 - 1) + 1) / 2 = 115661 := by decide +kernel
  have hL1 : (eps128Val 1582 + 1) / 2 = 116568 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5943819268952212403744666) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 907) (by decide +kernel) (by decide +kernel) seg_1582_0 ?_
  change runQuadMassHi28 16 131072 1 116568 116568 5943819268952212403744666 = 5943819268952212403744666
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1583_0 : evalQuadMassHi28Seg 16 116568 914 = 6322807004698057357372152 := by decide +kernel
private theorem bin_1583_ok : certInv128FromL 1583 ((eps128Val (1583 - 1) + 1) / 2) ((eps128Val 1583 + 1) / 2) = 632280700469806 := by
  have hL0 : (eps128Val (1583 - 1) + 1) / 2 = 116568 := by decide +kernel
  have hL1 : (eps128Val 1583 + 1) / 2 = 117482 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6322807004698057357372152) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 914) (by decide +kernel) (by decide +kernel) seg_1583_0 ?_
  change runQuadMassHi28 16 131072 1 117482 117482 6322807004698057357372152 = 6322807004698057357372152
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1584_0 : evalQuadMassHi28Seg 16 117482 921 = 5850268786458109537339365 := by decide +kernel
private theorem bin_1584_ok : certInv128FromL 1584 ((eps128Val (1584 - 1) + 1) / 2) ((eps128Val 1584 + 1) / 2) = 585026878645811 := by
  have hL0 : (eps128Val (1584 - 1) + 1) / 2 = 117482 := by decide +kernel
  have hL1 : (eps128Val 1584 + 1) / 2 = 118403 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5850268786458109537339365) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 921) (by decide +kernel) (by decide +kernel) seg_1584_0 ?_
  change runQuadMassHi28 16 131072 1 118403 118403 5850268786458109537339365 = 5850268786458109537339365
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1585_0 : evalQuadMassHi28Seg 16 118403 929 = 6140819696383448118064160 := by decide +kernel
private theorem bin_1585_ok : certInv128FromL 1585 ((eps128Val (1585 - 1) + 1) / 2) ((eps128Val 1585 + 1) / 2) = 614081969638345 := by
  have hL0 : (eps128Val (1585 - 1) + 1) / 2 = 118403 := by decide +kernel
  have hL1 : (eps128Val 1585 + 1) / 2 = 119332 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6140819696383448118064160) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 929) (by decide +kernel) (by decide +kernel) seg_1585_0 ?_
  change runQuadMassHi28 16 131072 1 119332 119332 6140819696383448118064160 = 6140819696383448118064160
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1586_0 : evalQuadMassHi28Seg 16 119332 936 = 6302541570853742467503799 := by decide +kernel
private theorem bin_1586_ok : certInv128FromL 1586 ((eps128Val (1586 - 1) + 1) / 2) ((eps128Val 1586 + 1) / 2) = 630254157085375 := by
  have hL0 : (eps128Val (1586 - 1) + 1) / 2 = 119332 := by decide +kernel
  have hL1 : (eps128Val 1586 + 1) / 2 = 120268 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6302541570853742467503799) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 936) (by decide +kernel) (by decide +kernel) seg_1586_0 ?_
  change runQuadMassHi28 16 131072 1 120268 120268 6302541570853742467503799 = 6302541570853742467503799
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1587_0 : evalQuadMassHi28Seg 16 120268 943 = 6543060928315197427754863 := by decide +kernel
private theorem bin_1587_ok : certInv128FromL 1587 ((eps128Val (1587 - 1) + 1) / 2) ((eps128Val 1587 + 1) / 2) = 654306092831520 := by
  have hL0 : (eps128Val (1587 - 1) + 1) / 2 = 120268 := by decide +kernel
  have hL1 : (eps128Val 1587 + 1) / 2 = 121211 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6543060928315197427754863) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 943) (by decide +kernel) (by decide +kernel) seg_1587_0 ?_
  change runQuadMassHi28 16 131072 1 121211 121211 6543060928315197427754863 = 6543060928315197427754863
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1588_0 : evalQuadMassHi28Seg 16 121211 951 = 6163476690649372431608221 := by decide +kernel
private theorem bin_1588_ok : certInv128FromL 1588 ((eps128Val (1588 - 1) + 1) / 2) ((eps128Val 1588 + 1) / 2) = 616347669064938 := by
  have hL0 : (eps128Val (1588 - 1) + 1) / 2 = 121211 := by decide +kernel
  have hL1 : (eps128Val 1588 + 1) / 2 = 122162 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6163476690649372431608221) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 951) (by decide +kernel) (by decide +kernel) seg_1588_0 ?_
  change runQuadMassHi28 16 131072 1 122162 122162 6163476690649372431608221 = 6163476690649372431608221
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1589_0 : evalQuadMassHi28Seg 16 122162 958 = 6483276674740382306950501 := by decide +kernel
private theorem bin_1589_ok : certInv128FromL 1589 ((eps128Val (1589 - 1) + 1) / 2) ((eps128Val 1589 + 1) / 2) = 648327667474039 := by
  have hL0 : (eps128Val (1589 - 1) + 1) / 2 = 122162 := by decide +kernel
  have hL1 : (eps128Val 1589 + 1) / 2 = 123120 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6483276674740382306950501) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 958) (by decide +kernel) (by decide +kernel) seg_1589_0 ?_
  change runQuadMassHi28 16 131072 1 123120 123120 6483276674740382306950501 = 6483276674740382306950501
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1590_0 : evalQuadMassHi28Seg 16 123120 966 = 6512441541948128032186345 := by decide +kernel
private theorem bin_1590_ok : certInv128FromL 1590 ((eps128Val (1590 - 1) + 1) / 2) ((eps128Val 1590 + 1) / 2) = 651244154194813 := by
  have hL0 : (eps128Val (1590 - 1) + 1) / 2 = 123120 := by decide +kernel
  have hL1 : (eps128Val 1590 + 1) / 2 = 124086 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6512441541948128032186345) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 966) (by decide +kernel) (by decide +kernel) seg_1590_0 ?_
  change runQuadMassHi28 16 131072 1 124086 124086 6512441541948128032186345 = 6512441541948128032186345
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1591_0 : evalQuadMassHi28Seg 16 124086 973 = 6582643049531989439252183 := by decide +kernel
private theorem bin_1591_ok : certInv128FromL 1591 ((eps128Val (1591 - 1) + 1) / 2) ((eps128Val 1591 + 1) / 2) = 658264304953199 := by
  have hL0 : (eps128Val (1591 - 1) + 1) / 2 = 124086 := by decide +kernel
  have hL1 : (eps128Val 1591 + 1) / 2 = 125059 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6582643049531989439252183) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 973) (by decide +kernel) (by decide +kernel) seg_1591_0 ?_
  change runQuadMassHi28 16 131072 1 125059 125059 6582643049531989439252183 = 6582643049531989439252183
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1592_0 : evalQuadMassHi28Seg 16 125059 981 = 6091526476137737652304312 := by decide +kernel
private theorem bin_1592_ok : certInv128FromL 1592 ((eps128Val (1592 - 1) + 1) / 2) ((eps128Val 1592 + 1) / 2) = 609152647613774 := by
  have hL0 : (eps128Val (1592 - 1) + 1) / 2 = 125059 := by decide +kernel
  have hL1 : (eps128Val 1592 + 1) / 2 = 126040 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6091526476137737652304312) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 981) (by decide +kernel) (by decide +kernel) seg_1592_0 ?_
  change runQuadMassHi28 16 131072 1 126040 126040 6091526476137737652304312 = 6091526476137737652304312
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1593_0 : evalQuadMassHi28Seg 16 126040 988 = 6321093370451187367868847 := by decide +kernel
private theorem bin_1593_ok : certInv128FromL 1593 ((eps128Val (1593 - 1) + 1) / 2) ((eps128Val 1593 + 1) / 2) = 632109337045119 := by
  have hL0 : (eps128Val (1593 - 1) + 1) / 2 = 126040 := by decide +kernel
  have hL1 : (eps128Val 1593 + 1) / 2 = 127028 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6321093370451187367868847) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 988) (by decide +kernel) (by decide +kernel) seg_1593_0 ?_
  change runQuadMassHi28 16 131072 1 127028 127028 6321093370451187367868847 = 6321093370451187367868847
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1594_0 : evalQuadMassHi28Seg 16 127028 997 = 6310838981156597739307085 := by decide +kernel
private theorem bin_1594_ok : certInv128FromL 1594 ((eps128Val (1594 - 1) + 1) / 2) ((eps128Val 1594 + 1) / 2) = 631083898115660 := by
  have hL0 : (eps128Val (1594 - 1) + 1) / 2 = 127028 := by decide +kernel
  have hL1 : (eps128Val 1594 + 1) / 2 = 128025 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6310838981156597739307085) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 997) (by decide +kernel) (by decide +kernel) seg_1594_0 ?_
  change runQuadMassHi28 16 131072 1 128025 128025 6310838981156597739307085 = 6310838981156597739307085
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1595_0 : evalQuadMassHi28Seg 16 128025 1004 = 5757365615153753238870591 := by decide +kernel
private theorem bin_1595_ok : certInv128FromL 1595 ((eps128Val (1595 - 1) + 1) / 2) ((eps128Val 1595 + 1) / 2) = 575736561515376 := by
  have hL0 : (eps128Val (1595 - 1) + 1) / 2 = 128025 := by decide +kernel
  have hL1 : (eps128Val 1595 + 1) / 2 = 129029 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5757365615153753238870591) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1004) (by decide +kernel) (by decide +kernel) seg_1595_0 ?_
  change runQuadMassHi28 16 131072 1 129029 129029 5757365615153753238870591 = 5757365615153753238870591
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1596_0 : evalQuadMassHi28Seg 16 129029 1012 = 6408364238962465145124145 := by decide +kernel
private theorem bin_1596_ok : certInv128FromL 1596 ((eps128Val (1596 - 1) + 1) / 2) ((eps128Val 1596 + 1) / 2) = 640836423896247 := by
  have hL0 : (eps128Val (1596 - 1) + 1) / 2 = 129029 := by decide +kernel
  have hL1 : (eps128Val 1596 + 1) / 2 = 130041 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6408364238962465145124145) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1012) (by decide +kernel) (by decide +kernel) seg_1596_0 ?_
  change runQuadMassHi28 16 131072 1 130041 130041 6408364238962465145124145 = 6408364238962465145124145
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1597_0 : evalQuadMassHi28Seg 16 130041 1020 = 5859773688503570639159660 := by decide +kernel
private theorem bin_1597_ok : certInv128FromL 1597 ((eps128Val (1597 - 1) + 1) / 2) ((eps128Val 1597 + 1) / 2) = 585977368850358 := by
  have hL0 : (eps128Val (1597 - 1) + 1) / 2 = 130041 := by decide +kernel
  have hL1 : (eps128Val 1597 + 1) / 2 = 131061 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5859773688503570639159660) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1020) (by decide +kernel) (by decide +kernel) seg_1597_0 ?_
  change runQuadMassHi28 16 131072 1 131061 131061 5859773688503570639159660 = 5859773688503570639159660
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1598_0 : evalQuadMassHi28Seg 16 131061 1028 = 6459824177724227952269929 := by decide +kernel
private theorem bin_1598_ok : certInv128FromL 1598 ((eps128Val (1598 - 1) + 1) / 2) ((eps128Val 1598 + 1) / 2) = 645982417772423 := by
  have hL0 : (eps128Val (1598 - 1) + 1) / 2 = 131061 := by decide +kernel
  have hL1 : (eps128Val 1598 + 1) / 2 = 132089 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6459824177724227952269929) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1028) (by decide +kernel) (by decide +kernel) seg_1598_0 ?_
  change runQuadMassHi28 16 131072 1 132089 132089 6459824177724227952269929 = 6459824177724227952269929
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1599_0 : evalQuadMassHi28Seg 16 132089 1036 = 6220682204943296445273377 := by decide +kernel
private theorem bin_1599_ok : certInv128FromL 1599 ((eps128Val (1599 - 1) + 1) / 2) ((eps128Val 1599 + 1) / 2) = 622068220494330 := by
  have hL0 : (eps128Val (1599 - 1) + 1) / 2 = 132089 := by decide +kernel
  have hL1 : (eps128Val 1599 + 1) / 2 = 133125 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6220682204943296445273377) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1036) (by decide +kernel) (by decide +kernel) seg_1599_0 ?_
  change runQuadMassHi28 16 131072 1 133125 133125 6220682204943296445273377 = 6220682204943296445273377
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1600_0 : evalQuadMassHi28Seg 16 133125 1044 = 6696649512464980411105885 := by decide +kernel
private theorem bin_1600_ok : certInv128FromL 1600 ((eps128Val (1600 - 1) + 1) / 2) ((eps128Val 1600 + 1) / 2) = 669664951246499 := by
  have hL0 : (eps128Val (1600 - 1) + 1) / 2 = 133125 := by decide +kernel
  have hL1 : (eps128Val 1600 + 1) / 2 = 134169 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6696649512464980411105885) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1044) (by decide +kernel) (by decide +kernel) seg_1600_0 ?_
  change runQuadMassHi28 16 131072 1 134169 134169 6696649512464980411105885 = 6696649512464980411105885
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1601_0 : evalQuadMassHi28Seg 16 134169 1052 = 6236097727986739751770943 := by decide +kernel
private theorem bin_1601_ok : certInv128FromL 1601 ((eps128Val (1601 - 1) + 1) / 2) ((eps128Val 1601 + 1) / 2) = 623609772798674 := by
  have hL0 : (eps128Val (1601 - 1) + 1) / 2 = 134169 := by decide +kernel
  have hL1 : (eps128Val 1601 + 1) / 2 = 135221 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6236097727986739751770943) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1052) (by decide +kernel) (by decide +kernel) seg_1601_0 ?_
  change runQuadMassHi28 16 131072 1 135221 135221 6236097727986739751770943 = 6236097727986739751770943
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1602_0 : evalQuadMassHi28Seg 16 135221 1060 = 6445565398704795171890487 := by decide +kernel
private theorem bin_1602_ok : certInv128FromL 1602 ((eps128Val (1602 - 1) + 1) / 2) ((eps128Val 1602 + 1) / 2) = 644556539870480 := by
  have hL0 : (eps128Val (1602 - 1) + 1) / 2 = 135221 := by decide +kernel
  have hL1 : (eps128Val 1602 + 1) / 2 = 136281 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6445565398704795171890487) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1060) (by decide +kernel) (by decide +kernel) seg_1602_0 ?_
  change runQuadMassHi28 16 131072 1 136281 136281 6445565398704795171890487 = 6445565398704795171890487
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1603_0 : evalQuadMassHi28Seg 16 136281 1069 = 5701285104187284543594034 := by decide +kernel
private theorem bin_1603_ok : certInv128FromL 1603 ((eps128Val (1603 - 1) + 1) / 2) ((eps128Val 1603 + 1) / 2) = 570128510418729 := by
  have hL0 : (eps128Val (1603 - 1) + 1) / 2 = 136281 := by decide +kernel
  have hL1 : (eps128Val 1603 + 1) / 2 = 137350 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5701285104187284543594034) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1069) (by decide +kernel) (by decide +kernel) seg_1603_0 ?_
  change runQuadMassHi28 16 131072 1 137350 137350 5701285104187284543594034 = 5701285104187284543594034
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1604_0 : evalQuadMassHi28Seg 16 137350 1078 = 6636092649571930894073019 := by decide +kernel
private theorem bin_1604_ok : certInv128FromL 1604 ((eps128Val (1604 - 1) + 1) / 2) ((eps128Val 1604 + 1) / 2) = 663609264957194 := by
  have hL0 : (eps128Val (1604 - 1) + 1) / 2 = 137350 := by decide +kernel
  have hL1 : (eps128Val 1604 + 1) / 2 = 138428 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6636092649571930894073019) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1078) (by decide +kernel) (by decide +kernel) seg_1604_0 ?_
  change runQuadMassHi28 16 131072 1 138428 138428 6636092649571930894073019 = 6636092649571930894073019
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1605_0 : evalQuadMassHi28Seg 16 138428 1085 = 6079864787974138034879220 := by decide +kernel
private theorem bin_1605_ok : certInv128FromL 1605 ((eps128Val (1605 - 1) + 1) / 2) ((eps128Val 1605 + 1) / 2) = 607986478797414 := by
  have hL0 : (eps128Val (1605 - 1) + 1) / 2 = 138428 := by decide +kernel
  have hL1 : (eps128Val 1605 + 1) / 2 = 139513 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6079864787974138034879220) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1085) (by decide +kernel) (by decide +kernel) seg_1605_0 ?_
  change runQuadMassHi28 16 131072 1 139513 139513 6079864787974138034879220 = 6079864787974138034879220
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1606_0 : evalQuadMassHi28Seg 16 139513 1095 = 6103669824038464759460999 := by decide +kernel
private theorem bin_1606_ok : certInv128FromL 1606 ((eps128Val (1606 - 1) + 1) / 2) ((eps128Val 1606 + 1) / 2) = 610366982403847 := by
  have hL0 : (eps128Val (1606 - 1) + 1) / 2 = 139513 := by decide +kernel
  have hL1 : (eps128Val 1606 + 1) / 2 = 140608 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6103669824038464759460999) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1095) (by decide +kernel) (by decide +kernel) seg_1606_0 ?_
  change runQuadMassHi28 16 131072 1 140608 140608 6103669824038464759460999 = 6103669824038464759460999
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1607_0 : evalQuadMassHi28Seg 16 140608 1102 = 6270907411914710313860476 := by decide +kernel
private theorem bin_1607_ok : certInv128FromL 1607 ((eps128Val (1607 - 1) + 1) / 2) ((eps128Val 1607 + 1) / 2) = 627090741191472 := by
  have hL0 : (eps128Val (1607 - 1) + 1) / 2 = 140608 := by decide +kernel
  have hL1 : (eps128Val 1607 + 1) / 2 = 141710 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6270907411914710313860476) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1102) (by decide +kernel) (by decide +kernel) seg_1607_0 ?_
  change runQuadMassHi28 16 131072 1 141710 141710 6270907411914710313860476 = 6270907411914710313860476
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1608_0 : evalQuadMassHi28Seg 16 141710 1112 = 6466483516550999557384572 := by decide +kernel
private theorem bin_1608_ok : certInv128FromL 1608 ((eps128Val (1608 - 1) + 1) / 2) ((eps128Val 1608 + 1) / 2) = 646648351655100 := by
  have hL0 : (eps128Val (1608 - 1) + 1) / 2 = 141710 := by decide +kernel
  have hL1 : (eps128Val 1608 + 1) / 2 = 142822 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6466483516550999557384572) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1112) (by decide +kernel) (by decide +kernel) seg_1608_0 ?_
  change runQuadMassHi28 16 131072 1 142822 142822 6466483516550999557384572 = 6466483516550999557384572
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1609_0 : evalQuadMassHi28Seg 16 142822 1120 = 5684069908159615750514883 := by decide +kernel
private theorem bin_1609_ok : certInv128FromL 1609 ((eps128Val (1609 - 1) + 1) / 2) ((eps128Val 1609 + 1) / 2) = 568406990815962 := by
  have hL0 : (eps128Val (1609 - 1) + 1) / 2 = 142822 := by decide +kernel
  have hL1 : (eps128Val 1609 + 1) / 2 = 143942 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5684069908159615750514883) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1120) (by decide +kernel) (by decide +kernel) seg_1609_0 ?_
  change runQuadMassHi28 16 131072 1 143942 143942 5684069908159615750514883 = 5684069908159615750514883
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1610_0 : evalQuadMassHi28Seg 16 143942 1129 = 6296054261710510750422331 := by decide +kernel
private theorem bin_1610_ok : certInv128FromL 1610 ((eps128Val (1610 - 1) + 1) / 2) ((eps128Val 1610 + 1) / 2) = 629605426171052 := by
  have hL0 : (eps128Val (1610 - 1) + 1) / 2 = 143942 := by decide +kernel
  have hL1 : (eps128Val 1610 + 1) / 2 = 145071 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6296054261710510750422331) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1129) (by decide +kernel) (by decide +kernel) seg_1610_0 ?_
  change runQuadMassHi28 16 131072 1 145071 145071 6296054261710510750422331 = 6296054261710510750422331
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1611_0 : evalQuadMassHi28Seg 16 145071 1138 = 6042855033886163517913585 := by decide +kernel
private theorem bin_1611_ok : certInv128FromL 1611 ((eps128Val (1611 - 1) + 1) / 2) ((eps128Val 1611 + 1) / 2) = 604285503388617 := by
  have hL0 : (eps128Val (1611 - 1) + 1) / 2 = 145071 := by decide +kernel
  have hL1 : (eps128Val 1611 + 1) / 2 = 146209 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6042855033886163517913585) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1138) (by decide +kernel) (by decide +kernel) seg_1611_0 ?_
  change runQuadMassHi28 16 131072 1 146209 146209 6042855033886163517913585 = 6042855033886163517913585
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1612_0 : evalQuadMassHi28Seg 16 146209 1146 = 5927524060916986998260925 := by decide +kernel
private theorem bin_1612_ok : certInv128FromL 1612 ((eps128Val (1612 - 1) + 1) / 2) ((eps128Val 1612 + 1) / 2) = 592752406091699 := by
  have hL0 : (eps128Val (1612 - 1) + 1) / 2 = 146209 := by decide +kernel
  have hL1 : (eps128Val 1612 + 1) / 2 = 147355 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5927524060916986998260925) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1146) (by decide +kernel) (by decide +kernel) seg_1612_0 ?_
  change runQuadMassHi28 16 131072 1 147355 147355 5927524060916986998260925 = 5927524060916986998260925
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1613_0 : evalQuadMassHi28Seg 16 147355 1156 = 6252647900706718858364011 := by decide +kernel
private theorem bin_1613_ok : certInv128FromL 1613 ((eps128Val (1613 - 1) + 1) / 2) ((eps128Val 1613 + 1) / 2) = 625264790070672 := by
  have hL0 : (eps128Val (1613 - 1) + 1) / 2 = 147355 := by decide +kernel
  have hL1 : (eps128Val 1613 + 1) / 2 = 148511 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6252647900706718858364011) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1156) (by decide +kernel) (by decide +kernel) seg_1613_0 ?_
  change runQuadMassHi28 16 131072 1 148511 148511 6252647900706718858364011 = 6252647900706718858364011
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1614_0 : evalQuadMassHi28Seg 16 148511 1165 = 5734773374844076134988964 := by decide +kernel
private theorem bin_1614_ok : certInv128FromL 1614 ((eps128Val (1614 - 1) + 1) / 2) ((eps128Val 1614 + 1) / 2) = 573477337484408 := by
  have hL0 : (eps128Val (1614 - 1) + 1) / 2 = 148511 := by decide +kernel
  have hL1 : (eps128Val 1614 + 1) / 2 = 149676 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5734773374844076134988964) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1165) (by decide +kernel) (by decide +kernel) seg_1614_0 ?_
  change runQuadMassHi28 16 131072 1 149676 149676 5734773374844076134988964 = 5734773374844076134988964
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1615_0 : evalQuadMassHi28Seg 16 149676 1174 = 6421943733666101235795887 := by decide +kernel
private theorem bin_1615_ok : certInv128FromL 1615 ((eps128Val (1615 - 1) + 1) / 2) ((eps128Val 1615 + 1) / 2) = 642194373366611 := by
  have hL0 : (eps128Val (1615 - 1) + 1) / 2 = 149676 := by decide +kernel
  have hL1 : (eps128Val 1615 + 1) / 2 = 150850 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6421943733666101235795887) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1174) (by decide +kernel) (by decide +kernel) seg_1615_0 ?_
  change runQuadMassHi28 16 131072 1 150850 150850 6421943733666101235795887 = 6421943733666101235795887
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1616_0 : evalQuadMassHi28Seg 16 150850 1183 = 6272158005416738957616196 := by decide +kernel
private theorem bin_1616_ok : certInv128FromL 1616 ((eps128Val (1616 - 1) + 1) / 2) ((eps128Val 1616 + 1) / 2) = 627215800541674 := by
  have hL0 : (eps128Val (1616 - 1) + 1) / 2 = 150850 := by decide +kernel
  have hL1 : (eps128Val 1616 + 1) / 2 = 152033 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6272158005416738957616196) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1183) (by decide +kernel) (by decide +kernel) seg_1616_0 ?_
  change runQuadMassHi28 16 131072 1 152033 152033 6272158005416738957616196 = 6272158005416738957616196
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1617_0 : evalQuadMassHi28Seg 16 152033 1192 = 6454060229018568492458441 := by decide +kernel
private theorem bin_1617_ok : certInv128FromL 1617 ((eps128Val (1617 - 1) + 1) / 2) ((eps128Val 1617 + 1) / 2) = 645406022901857 := by
  have hL0 : (eps128Val (1617 - 1) + 1) / 2 = 152033 := by decide +kernel
  have hL1 : (eps128Val 1617 + 1) / 2 = 153225 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6454060229018568492458441) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1192) (by decide +kernel) (by decide +kernel) seg_1617_0 ?_
  change runQuadMassHi28 16 131072 1 153225 153225 6454060229018568492458441 = 6454060229018568492458441
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1618_0 : evalQuadMassHi28Seg 16 153225 1202 = 5981595536419669075715713 := by decide +kernel
private theorem bin_1618_ok : certInv128FromL 1618 ((eps128Val (1618 - 1) + 1) / 2) ((eps128Val 1618 + 1) / 2) = 598159553641967 := by
  have hL0 : (eps128Val (1618 - 1) + 1) / 2 = 153225 := by decide +kernel
  have hL1 : (eps128Val 1618 + 1) / 2 = 154427 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5981595536419669075715713) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1202) (by decide +kernel) (by decide +kernel) seg_1618_0 ?_
  change runQuadMassHi28 16 131072 1 154427 154427 5981595536419669075715713 = 5981595536419669075715713
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1619_0 : evalQuadMassHi28Seg 16 154427 1211 = 6031864573048377087625385 := by decide +kernel
private theorem bin_1619_ok : certInv128FromL 1619 ((eps128Val (1619 - 1) + 1) / 2) ((eps128Val 1619 + 1) / 2) = 603186457304838 := by
  have hL0 : (eps128Val (1619 - 1) + 1) / 2 = 154427 := by decide +kernel
  have hL1 : (eps128Val 1619 + 1) / 2 = 155638 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6031864573048377087625385) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1211) (by decide +kernel) (by decide +kernel) seg_1619_0 ?_
  change runQuadMassHi28 16 131072 1 155638 155638 6031864573048377087625385 = 6031864573048377087625385
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1620_0 : evalQuadMassHi28Seg 16 155638 1221 = 6303656785485416239928757 := by decide +kernel
private theorem bin_1620_ok : certInv128FromL 1620 ((eps128Val (1620 - 1) + 1) / 2) ((eps128Val 1620 + 1) / 2) = 630365678548542 := by
  have hL0 : (eps128Val (1620 - 1) + 1) / 2 = 155638 := by decide +kernel
  have hL1 : (eps128Val 1620 + 1) / 2 = 156859 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6303656785485416239928757) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1221) (by decide +kernel) (by decide +kernel) seg_1620_0 ?_
  change runQuadMassHi28 16 131072 1 156859 156859 6303656785485416239928757 = 6303656785485416239928757
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1621_0 : evalQuadMassHi28Seg 16 156859 1230 = 6160280055607210462316381 := by decide +kernel
private theorem bin_1621_ok : certInv128FromL 1621 ((eps128Val (1621 - 1) + 1) / 2) ((eps128Val 1621 + 1) / 2) = 616028005560722 := by
  have hL0 : (eps128Val (1621 - 1) + 1) / 2 = 156859 := by decide +kernel
  have hL1 : (eps128Val 1621 + 1) / 2 = 158089 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6160280055607210462316381) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1230) (by decide +kernel) (by decide +kernel) seg_1621_0 ?_
  change runQuadMassHi28 16 131072 1 158089 158089 6160280055607210462316381 = 6160280055607210462316381
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1622_0 : evalQuadMassHi28Seg 16 158089 1240 = 6490208963613161854699244 := by decide +kernel
private theorem bin_1622_ok : certInv128FromL 1622 ((eps128Val (1622 - 1) + 1) / 2) ((eps128Val 1622 + 1) / 2) = 649020896361317 := by
  have hL0 : (eps128Val (1622 - 1) + 1) / 2 = 158089 := by decide +kernel
  have hL1 : (eps128Val 1622 + 1) / 2 = 159329 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6490208963613161854699244) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1240) (by decide +kernel) (by decide +kernel) seg_1622_0 ?_
  change runQuadMassHi28 16 131072 1 159329 159329 6490208963613161854699244 = 6490208963613161854699244
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1623_0 : evalQuadMassHi28Seg 16 159329 1250 = 6409286391420480722942681 := by decide +kernel
private theorem bin_1623_ok : certInv128FromL 1623 ((eps128Val (1623 - 1) + 1) / 2) ((eps128Val 1623 + 1) / 2) = 640928639142049 := by
  have hL0 : (eps128Val (1623 - 1) + 1) / 2 = 159329 := by decide +kernel
  have hL1 : (eps128Val 1623 + 1) / 2 = 160579 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6409286391420480722942681) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1250) (by decide +kernel) (by decide +kernel) seg_1623_0 ?_
  change runQuadMassHi28 16 131072 1 160579 160579 6409286391420480722942681 = 6409286391420480722942681
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1624_0 : evalQuadMassHi28Seg 16 160579 1259 = 6203917512071738021041295 := by decide +kernel
private theorem bin_1624_ok : certInv128FromL 1624 ((eps128Val (1624 - 1) + 1) / 2) ((eps128Val 1624 + 1) / 2) = 620391751207174 := by
  have hL0 : (eps128Val (1624 - 1) + 1) / 2 = 160579 := by decide +kernel
  have hL1 : (eps128Val 1624 + 1) / 2 = 161838 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6203917512071738021041295) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1259) (by decide +kernel) (by decide +kernel) seg_1624_0 ?_
  change runQuadMassHi28 16 131072 1 161838 161838 6203917512071738021041295 = 6203917512071738021041295
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1625_0 : evalQuadMassHi28Seg 16 161838 1270 = 6492640884444228156550878 := by decide +kernel
private theorem bin_1625_ok : certInv128FromL 1625 ((eps128Val (1625 - 1) + 1) / 2) ((eps128Val 1625 + 1) / 2) = 649264088444423 := by
  have hL0 : (eps128Val (1625 - 1) + 1) / 2 = 161838 := by decide +kernel
  have hL1 : (eps128Val 1625 + 1) / 2 = 163108 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6492640884444228156550878) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1270) (by decide +kernel) (by decide +kernel) seg_1625_0 ?_
  change runQuadMassHi28 16 131072 1 163108 163108 6492640884444228156550878 = 6492640884444228156550878
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1626_0 : evalQuadMassHi28Seg 16 163108 1279 = 5984620376895970604156507 := by decide +kernel
private theorem bin_1626_ok : certInv128FromL 1626 ((eps128Val (1626 - 1) + 1) / 2) ((eps128Val 1626 + 1) / 2) = 598462037689598 := by
  have hL0 : (eps128Val (1626 - 1) + 1) / 2 = 163108 := by decide +kernel
  have hL1 : (eps128Val 1626 + 1) / 2 = 164387 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5984620376895970604156507) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1279) (by decide +kernel) (by decide +kernel) seg_1626_0 ?_
  change runQuadMassHi28 16 131072 1 164387 164387 5984620376895970604156507 = 5984620376895970604156507
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1627_0 : evalQuadMassHi28Seg 16 164387 1289 = 6332077766351713024169673 := by decide +kernel
private theorem bin_1627_ok : certInv128FromL 1627 ((eps128Val (1627 - 1) + 1) / 2) ((eps128Val 1627 + 1) / 2) = 633207776635172 := by
  have hL0 : (eps128Val (1627 - 1) + 1) / 2 = 164387 := by decide +kernel
  have hL1 : (eps128Val 1627 + 1) / 2 = 165676 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6332077766351713024169673) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1289) (by decide +kernel) (by decide +kernel) seg_1627_0 ?_
  change runQuadMassHi28 16 131072 1 165676 165676 6332077766351713024169673 = 6332077766351713024169673
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1628_0 : evalQuadMassHi28Seg 16 165676 1300 = 6042348891111450467162661 := by decide +kernel
private theorem bin_1628_ok : certInv128FromL 1628 ((eps128Val (1628 - 1) + 1) / 2) ((eps128Val 1628 + 1) / 2) = 604234889111146 := by
  have hL0 : (eps128Val (1628 - 1) + 1) / 2 = 165676 := by decide +kernel
  have hL1 : (eps128Val 1628 + 1) / 2 = 166976 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6042348891111450467162661) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1300) (by decide +kernel) (by decide +kernel) seg_1628_0 ?_
  change runQuadMassHi28 16 131072 1 166976 166976 6042348891111450467162661 = 6042348891111450467162661
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1629_0 : evalQuadMassHi28Seg 16 166976 1309 = 6025363475523307409043760 := by decide +kernel
private theorem bin_1629_ok : certInv128FromL 1629 ((eps128Val (1629 - 1) + 1) / 2) ((eps128Val 1629 + 1) / 2) = 602536347552331 := by
  have hL0 : (eps128Val (1629 - 1) + 1) / 2 = 166976 := by decide +kernel
  have hL1 : (eps128Val 1629 + 1) / 2 = 168285 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6025363475523307409043760) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1309) (by decide +kernel) (by decide +kernel) seg_1629_0 ?_
  change runQuadMassHi28 16 131072 1 168285 168285 6025363475523307409043760 = 6025363475523307409043760
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1630_0 : evalQuadMassHi28Seg 16 168285 1320 = 6275269732775811228796852 := by decide +kernel
private theorem bin_1630_ok : certInv128FromL 1630 ((eps128Val (1630 - 1) + 1) / 2) ((eps128Val 1630 + 1) / 2) = 627526973277582 := by
  have hL0 : (eps128Val (1630 - 1) + 1) / 2 = 168285 := by decide +kernel
  have hL1 : (eps128Val 1630 + 1) / 2 = 169605 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6275269732775811228796852) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1320) (by decide +kernel) (by decide +kernel) seg_1630_0 ?_
  change runQuadMassHi28 16 131072 1 169605 169605 6275269732775811228796852 = 6275269732775811228796852
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1631_0 : evalQuadMassHi28Seg 16 169605 1330 = 5989799217284376820387051 := by decide +kernel
private theorem bin_1631_ok : certInv128FromL 1631 ((eps128Val (1631 - 1) + 1) / 2) ((eps128Val 1631 + 1) / 2) = 598979921728438 := by
  have hL0 : (eps128Val (1631 - 1) + 1) / 2 = 169605 := by decide +kernel
  have hL1 : (eps128Val 1631 + 1) / 2 = 170935 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5989799217284376820387051) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1330) (by decide +kernel) (by decide +kernel) seg_1631_0 ?_
  change runQuadMassHi28 16 131072 1 170935 170935 5989799217284376820387051 = 5989799217284376820387051
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1632_0 : evalQuadMassHi28Seg 16 170935 1341 = 6118829391473844440031226 := by decide +kernel
private theorem bin_1632_ok : certInv128FromL 1632 ((eps128Val (1632 - 1) + 1) / 2) ((eps128Val 1632 + 1) / 2) = 611882939147385 := by
  have hL0 : (eps128Val (1632 - 1) + 1) / 2 = 170935 := by decide +kernel
  have hL1 : (eps128Val 1632 + 1) / 2 = 172276 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6118829391473844440031226) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1341) (by decide +kernel) (by decide +kernel) seg_1632_0 ?_
  change runQuadMassHi28 16 131072 1 172276 172276 6118829391473844440031226 = 6118829391473844440031226
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1633_0 : evalQuadMassHi28Seg 16 172276 1351 = 6330649351650089272228705 := by decide +kernel
private theorem bin_1633_ok : certInv128FromL 1633 ((eps128Val (1633 - 1) + 1) / 2) ((eps128Val 1633 + 1) / 2) = 633064935165009 := by
  have hL0 : (eps128Val (1633 - 1) + 1) / 2 = 172276 := by decide +kernel
  have hL1 : (eps128Val 1633 + 1) / 2 = 173627 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6330649351650089272228705) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1351) (by decide +kernel) (by decide +kernel) seg_1633_0 ?_
  change runQuadMassHi28 16 131072 1 173627 173627 6330649351650089272228705 = 6330649351650089272228705
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1634_0 : evalQuadMassHi28Seg 16 173627 1362 = 6137759931515529918661694 := by decide +kernel
private theorem bin_1634_ok : certInv128FromL 1634 ((eps128Val (1634 - 1) + 1) / 2) ((eps128Val 1634 + 1) / 2) = 613775993151553 := by
  have hL0 : (eps128Val (1634 - 1) + 1) / 2 = 173627 := by decide +kernel
  have hL1 : (eps128Val 1634 + 1) / 2 = 174989 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6137759931515529918661694) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1362) (by decide +kernel) (by decide +kernel) seg_1634_0 ?_
  change runQuadMassHi28 16 131072 1 174989 174989 6137759931515529918661694 = 6137759931515529918661694
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1635_0 : evalQuadMassHi28Seg 16 174989 1372 = 6147053760188663628430522 := by decide +kernel
private theorem bin_1635_ok : certInv128FromL 1635 ((eps128Val (1635 - 1) + 1) / 2) ((eps128Val 1635 + 1) / 2) = 614705376018867 := by
  have hL0 : (eps128Val (1635 - 1) + 1) / 2 = 174989 := by decide +kernel
  have hL1 : (eps128Val 1635 + 1) / 2 = 176361 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6147053760188663628430522) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1372) (by decide +kernel) (by decide +kernel) seg_1635_0 ?_
  change runQuadMassHi28 16 131072 1 176361 176361 6147053760188663628430522 = 6147053760188663628430522
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1636_0 : evalQuadMassHi28Seg 16 176361 1384 = 6241172591620989490252994 := by decide +kernel
private theorem bin_1636_ok : certInv128FromL 1636 ((eps128Val (1636 - 1) + 1) / 2) ((eps128Val 1636 + 1) / 2) = 624117259162099 := by
  have hL0 : (eps128Val (1636 - 1) + 1) / 2 = 176361 := by decide +kernel
  have hL1 : (eps128Val 1636 + 1) / 2 = 177745 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6241172591620989490252994) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1384) (by decide +kernel) (by decide +kernel) seg_1636_0 ?_
  change runQuadMassHi28 16 131072 1 177745 177745 6241172591620989490252994 = 6241172591620989490252994
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1637_0 : evalQuadMassHi28Seg 16 177745 1394 = 5856246850388463983723599 := by decide +kernel
private theorem bin_1637_ok : certInv128FromL 1637 ((eps128Val (1637 - 1) + 1) / 2) ((eps128Val 1637 + 1) / 2) = 585624685038847 := by
  have hL0 : (eps128Val (1637 - 1) + 1) / 2 = 177745 := by decide +kernel
  have hL1 : (eps128Val 1637 + 1) / 2 = 179139 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5856246850388463983723599) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1394) (by decide +kernel) (by decide +kernel) seg_1637_0 ?_
  change runQuadMassHi28 16 131072 1 179139 179139 5856246850388463983723599 = 5856246850388463983723599
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1638_0 : evalQuadMassHi28Seg 16 179139 1405 = 5784436989989365011941959 := by decide +kernel
private theorem bin_1638_ok : certInv128FromL 1638 ((eps128Val (1638 - 1) + 1) / 2) ((eps128Val 1638 + 1) / 2) = 578443698998937 := by
  have hL0 : (eps128Val (1638 - 1) + 1) / 2 = 179139 := by decide +kernel
  have hL1 : (eps128Val 1638 + 1) / 2 = 180544 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5784436989989365011941959) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1405) (by decide +kernel) (by decide +kernel) seg_1638_0 ?_
  change runQuadMassHi28 16 131072 1 180544 180544 5784436989989365011941959 = 5784436989989365011941959
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1639_0 : evalQuadMassHi28Seg 16 180544 1416 = 6261888185577308101279220 := by decide +kernel
private theorem bin_1639_ok : certInv128FromL 1639 ((eps128Val (1639 - 1) + 1) / 2) ((eps128Val 1639 + 1) / 2) = 626188818557731 := by
  have hL0 : (eps128Val (1639 - 1) + 1) / 2 = 180544 := by decide +kernel
  have hL1 : (eps128Val 1639 + 1) / 2 = 181960 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6261888185577308101279220) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1416) (by decide +kernel) (by decide +kernel) seg_1639_0 ?_
  change runQuadMassHi28 16 131072 1 181960 181960 6261888185577308101279220 = 6261888185577308101279220
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1640_0 : evalQuadMassHi28Seg 16 181960 1427 = 6158536835341793825519457 := by decide +kernel
private theorem bin_1640_ok : certInv128FromL 1640 ((eps128Val (1640 - 1) + 1) / 2) ((eps128Val 1640 + 1) / 2) = 615853683534180 := by
  have hL0 : (eps128Val (1640 - 1) + 1) / 2 = 181960 := by decide +kernel
  have hL1 : (eps128Val 1640 + 1) / 2 = 183387 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6158536835341793825519457) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1427) (by decide +kernel) (by decide +kernel) seg_1640_0 ?_
  change runQuadMassHi28 16 131072 1 183387 183387 6158536835341793825519457 = 6158536835341793825519457
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1641_0 : evalQuadMassHi28Seg 16 183387 1438 = 5786501406166876918155013 := by decide +kernel
private theorem bin_1641_ok : certInv128FromL 1641 ((eps128Val (1641 - 1) + 1) / 2) ((eps128Val 1641 + 1) / 2) = 578650140616688 := by
  have hL0 : (eps128Val (1641 - 1) + 1) / 2 = 183387 := by decide +kernel
  have hL1 : (eps128Val 1641 + 1) / 2 = 184825 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5786501406166876918155013) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1438) (by decide +kernel) (by decide +kernel) seg_1641_0 ?_
  change runQuadMassHi28 16 131072 1 184825 184825 5786501406166876918155013 = 5786501406166876918155013
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1642_0 : evalQuadMassHi28Seg 16 184825 1450 = 5820466565230718218080054 := by decide +kernel
private theorem bin_1642_ok : certInv128FromL 1642 ((eps128Val (1642 - 1) + 1) / 2) ((eps128Val 1642 + 1) / 2) = 582046656523072 := by
  have hL0 : (eps128Val (1642 - 1) + 1) / 2 = 184825 := by decide +kernel
  have hL1 : (eps128Val 1642 + 1) / 2 = 186275 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5820466565230718218080054) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1450) (by decide +kernel) (by decide +kernel) seg_1642_0 ?_
  change runQuadMassHi28 16 131072 1 186275 186275 5820466565230718218080054 = 5820466565230718218080054
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1643_0 : evalQuadMassHi28Seg 16 186275 1461 = 6362711285215155100000607 := by decide +kernel
private theorem bin_1643_ok : certInv128FromL 1643 ((eps128Val (1643 - 1) + 1) / 2) ((eps128Val 1643 + 1) / 2) = 636271128521516 := by
  have hL0 : (eps128Val (1643 - 1) + 1) / 2 = 186275 := by decide +kernel
  have hL1 : (eps128Val 1643 + 1) / 2 = 187736 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6362711285215155100000607) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1461) (by decide +kernel) (by decide +kernel) seg_1643_0 ?_
  change runQuadMassHi28 16 131072 1 187736 187736 6362711285215155100000607 = 6362711285215155100000607
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1644_0 : evalQuadMassHi28Seg 16 187736 1472 = 5889818489734510296716436 := by decide +kernel
private theorem bin_1644_ok : certInv128FromL 1644 ((eps128Val (1644 - 1) + 1) / 2) ((eps128Val 1644 + 1) / 2) = 588981848973452 := by
  have hL0 : (eps128Val (1644 - 1) + 1) / 2 = 187736 := by decide +kernel
  have hL1 : (eps128Val 1644 + 1) / 2 = 189208 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5889818489734510296716436) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1472) (by decide +kernel) (by decide +kernel) seg_1644_0 ?_
  change runQuadMassHi28 16 131072 1 189208 189208 5889818489734510296716436 = 5889818489734510296716436
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1645_0 : evalQuadMassHi28Seg 16 189208 1484 = 6080893943643291475904305 := by decide +kernel
private theorem bin_1645_ok : certInv128FromL 1645 ((eps128Val (1645 - 1) + 1) / 2) ((eps128Val 1645 + 1) / 2) = 608089394364330 := by
  have hL0 : (eps128Val (1645 - 1) + 1) / 2 = 189208 := by decide +kernel
  have hL1 : (eps128Val 1645 + 1) / 2 = 190692 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6080893943643291475904305) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1484) (by decide +kernel) (by decide +kernel) seg_1645_0 ?_
  change runQuadMassHi28 16 131072 1 190692 190692 6080893943643291475904305 = 6080893943643291475904305
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1646_0 : evalQuadMassHi28Seg 16 190692 1496 = 6110774773498203643742883 := by decide +kernel
private theorem bin_1646_ok : certInv128FromL 1646 ((eps128Val (1646 - 1) + 1) / 2) ((eps128Val 1646 + 1) / 2) = 611077477349821 := by
  have hL0 : (eps128Val (1646 - 1) + 1) / 2 = 190692 := by decide +kernel
  have hL1 : (eps128Val 1646 + 1) / 2 = 192188 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6110774773498203643742883) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1496) (by decide +kernel) (by decide +kernel) seg_1646_0 ?_
  change runQuadMassHi28 16 131072 1 192188 192188 6110774773498203643742883 = 6110774773498203643742883
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1647_0 : evalQuadMassHi28Seg 16 192188 1507 = 5986586356783478613019863 := by decide +kernel
private theorem bin_1647_ok : certInv128FromL 1647 ((eps128Val (1647 - 1) + 1) / 2) ((eps128Val 1647 + 1) / 2) = 598658635678348 := by
  have hL0 : (eps128Val (1647 - 1) + 1) / 2 = 192188 := by decide +kernel
  have hL1 : (eps128Val 1647 + 1) / 2 = 193695 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5986586356783478613019863) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1507) (by decide +kernel) (by decide +kernel) seg_1647_0 ?_
  change runQuadMassHi28 16 131072 1 193695 193695 5986586356783478613019863 = 5986586356783478613019863
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1648_0 : evalQuadMassHi28Seg 16 193695 1519 = 6092757729073185905678902 := by decide +kernel
private theorem bin_1648_ok : certInv128FromL 1648 ((eps128Val (1648 - 1) + 1) / 2) ((eps128Val 1648 + 1) / 2) = 609275772907319 := by
  have hL0 : (eps128Val (1648 - 1) + 1) / 2 = 193695 := by decide +kernel
  have hL1 : (eps128Val 1648 + 1) / 2 = 195214 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6092757729073185905678902) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1519) (by decide +kernel) (by decide +kernel) seg_1648_0 ?_
  change runQuadMassHi28 16 131072 1 195214 195214 6092757729073185905678902 = 6092757729073185905678902
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1649_0 : evalQuadMassHi28Seg 16 195214 1531 = 6403302548784054421270680 := by decide +kernel
private theorem bin_1649_ok : certInv128FromL 1649 ((eps128Val (1649 - 1) + 1) / 2) ((eps128Val 1649 + 1) / 2) = 640330254878406 := by
  have hL0 : (eps128Val (1649 - 1) + 1) / 2 = 195214 := by decide +kernel
  have hL1 : (eps128Val 1649 + 1) / 2 = 196745 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6403302548784054421270680) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1531) (by decide +kernel) (by decide +kernel) seg_1649_0 ?_
  change runQuadMassHi28 16 131072 1 196745 196745 6403302548784054421270680 = 6403302548784054421270680
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1650_0 : evalQuadMassHi28Seg 16 196745 1543 = 6000152677316365243534019 := by decide +kernel
private theorem bin_1650_ok : certInv128FromL 1650 ((eps128Val (1650 - 1) + 1) / 2) ((eps128Val 1650 + 1) / 2) = 600015267731637 := by
  have hL0 : (eps128Val (1650 - 1) + 1) / 2 = 196745 := by decide +kernel
  have hL1 : (eps128Val 1650 + 1) / 2 = 198288 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6000152677316365243534019) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1543) (by decide +kernel) (by decide +kernel) seg_1650_0 ?_
  change runQuadMassHi28 16 131072 1 198288 198288 6000152677316365243534019 = 6000152677316365243534019
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1651_0 : evalQuadMassHi28Seg 16 198288 1556 = 6103120637429769787625455 := by decide +kernel
private theorem bin_1651_ok : certInv128FromL 1651 ((eps128Val (1651 - 1) + 1) / 2) ((eps128Val 1651 + 1) / 2) = 610312063742977 := by
  have hL0 : (eps128Val (1651 - 1) + 1) / 2 = 198288 := by decide +kernel
  have hL1 : (eps128Val 1651 + 1) / 2 = 199844 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6103120637429769787625455) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1556) (by decide +kernel) (by decide +kernel) seg_1651_0 ?_
  change runQuadMassHi28 16 131072 1 199844 199844 6103120637429769787625455 = 6103120637429769787625455
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1652_0 : evalQuadMassHi28Seg 16 199844 1567 = 5731951820002671056619674 := by decide +kernel
private theorem bin_1652_ok : certInv128FromL 1652 ((eps128Val (1652 - 1) + 1) / 2) ((eps128Val 1652 + 1) / 2) = 573195182000268 := by
  have hL0 : (eps128Val (1652 - 1) + 1) / 2 = 199844 := by decide +kernel
  have hL1 : (eps128Val 1652 + 1) / 2 = 201411 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5731951820002671056619674) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1567) (by decide +kernel) (by decide +kernel) seg_1652_0 ?_
  change runQuadMassHi28 16 131072 1 201411 201411 5731951820002671056619674 = 5731951820002671056619674
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1653_0 : evalQuadMassHi28Seg 16 201411 1580 = 5860202457060651503765711 := by decide +kernel
private theorem bin_1653_ok : certInv128FromL 1653 ((eps128Val (1653 - 1) + 1) / 2) ((eps128Val 1653 + 1) / 2) = 586020245706066 := by
  have hL0 : (eps128Val (1653 - 1) + 1) / 2 = 201411 := by decide +kernel
  have hL1 : (eps128Val 1653 + 1) / 2 = 202991 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5860202457060651503765711) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1580) (by decide +kernel) (by decide +kernel) seg_1653_0 ?_
  change runQuadMassHi28 16 131072 1 202991 202991 5860202457060651503765711 = 5860202457060651503765711
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1654_0 : evalQuadMassHi28Seg 16 202991 1592 = 5936986994748880384183088 := by decide +kernel
private theorem bin_1654_ok : certInv128FromL 1654 ((eps128Val (1654 - 1) + 1) / 2) ((eps128Val 1654 + 1) / 2) = 593698699474889 := by
  have hL0 : (eps128Val (1654 - 1) + 1) / 2 = 202991 := by decide +kernel
  have hL1 : (eps128Val 1654 + 1) / 2 = 204583 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5936986994748880384183088) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1592) (by decide +kernel) (by decide +kernel) seg_1654_0 ?_
  change runQuadMassHi28 16 131072 1 204583 204583 5936986994748880384183088 = 5936986994748880384183088
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1655_0 : evalQuadMassHi28Seg 16 204583 1604 = 6305000108193851052546866 := by decide +kernel
private theorem bin_1655_ok : certInv128FromL 1655 ((eps128Val (1655 - 1) + 1) / 2) ((eps128Val 1655 + 1) / 2) = 630500010819386 := by
  have hL0 : (eps128Val (1655 - 1) + 1) / 2 = 204583 := by decide +kernel
  have hL1 : (eps128Val 1655 + 1) / 2 = 206187 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6305000108193851052546866) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1604) (by decide +kernel) (by decide +kernel) seg_1655_0 ?_
  change runQuadMassHi28 16 131072 1 206187 206187 6305000108193851052546866 = 6305000108193851052546866
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1656_0 : evalQuadMassHi28Seg 16 206187 1617 = 5868710089715938559121602 := by decide +kernel
private theorem bin_1656_ok : certInv128FromL 1656 ((eps128Val (1656 - 1) + 1) / 2) ((eps128Val 1656 + 1) / 2) = 586871008971594 := by
  have hL0 : (eps128Val (1656 - 1) + 1) / 2 = 206187 := by decide +kernel
  have hL1 : (eps128Val 1656 + 1) / 2 = 207804 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5868710089715938559121602) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1617) (by decide +kernel) (by decide +kernel) seg_1656_0 ?_
  change runQuadMassHi28 16 131072 1 207804 207804 5868710089715938559121602 = 5868710089715938559121602
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1657_0 : evalQuadMassHi28Seg 16 207804 1630 = 6135199520351745404750577 := by decide +kernel
private theorem bin_1657_ok : certInv128FromL 1657 ((eps128Val (1657 - 1) + 1) / 2) ((eps128Val 1657 + 1) / 2) = 613519952035175 := by
  have hL0 : (eps128Val (1657 - 1) + 1) / 2 = 207804 := by decide +kernel
  have hL1 : (eps128Val 1657 + 1) / 2 = 209434 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6135199520351745404750577) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1630) (by decide +kernel) (by decide +kernel) seg_1657_0 ?_
  change runQuadMassHi28 16 131072 1 209434 209434 6135199520351745404750577 = 6135199520351745404750577
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1658_0 : evalQuadMassHi28Seg 16 209434 1643 = 5992802600922631247086409 := by decide +kernel
private theorem bin_1658_ok : certInv128FromL 1658 ((eps128Val (1658 - 1) + 1) / 2) ((eps128Val 1658 + 1) / 2) = 599280260092264 := by
  have hL0 : (eps128Val (1658 - 1) + 1) / 2 = 209434 := by decide +kernel
  have hL1 : (eps128Val 1658 + 1) / 2 = 211077 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5992802600922631247086409) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1643) (by decide +kernel) (by decide +kernel) seg_1658_0 ?_
  change runQuadMassHi28 16 131072 1 211077 211077 5992802600922631247086409 = 5992802600922631247086409
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1659_0 : evalQuadMassHi28Seg 16 211077 1655 = 6158257848522550092782449 := by decide +kernel
private theorem bin_1659_ok : certInv128FromL 1659 ((eps128Val (1659 - 1) + 1) / 2) ((eps128Val 1659 + 1) / 2) = 615825784852256 := by
  have hL0 : (eps128Val (1659 - 1) + 1) / 2 = 211077 := by decide +kernel
  have hL1 : (eps128Val 1659 + 1) / 2 = 212732 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6158257848522550092782449) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1655) (by decide +kernel) (by decide +kernel) seg_1659_0 ?_
  change runQuadMassHi28 16 131072 1 212732 212732 6158257848522550092782449 = 6158257848522550092782449
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1660_0 : evalQuadMassHi28Seg 16 212732 1669 = 5782261602772618231640392 := by decide +kernel
private theorem bin_1660_ok : certInv128FromL 1660 ((eps128Val (1660 - 1) + 1) / 2) ((eps128Val 1660 + 1) / 2) = 578226160277262 := by
  have hL0 : (eps128Val (1660 - 1) + 1) / 2 = 212732 := by decide +kernel
  have hL1 : (eps128Val 1660 + 1) / 2 = 214401 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5782261602772618231640392) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1669) (by decide +kernel) (by decide +kernel) seg_1660_0 ?_
  change runQuadMassHi28 16 131072 1 214401 214401 5782261602772618231640392 = 5782261602772618231640392
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1661_0 : evalQuadMassHi28Seg 16 214401 1681 = 6341036870675092905033990 := by decide +kernel
private theorem bin_1661_ok : certInv128FromL 1661 ((eps128Val (1661 - 1) + 1) / 2) ((eps128Val 1661 + 1) / 2) = 634103687067510 := by
  have hL0 : (eps128Val (1661 - 1) + 1) / 2 = 214401 := by decide +kernel
  have hL1 : (eps128Val 1661 + 1) / 2 = 216082 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6341036870675092905033990) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1681) (by decide +kernel) (by decide +kernel) seg_1661_0 ?_
  change runQuadMassHi28 16 131072 1 216082 216082 6341036870675092905033990 = 6341036870675092905033990
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1662_0 : evalQuadMassHi28Seg 16 216082 1695 = 6292371840303815136897799 := by decide +kernel
private theorem bin_1662_ok : certInv128FromL 1662 ((eps128Val (1662 - 1) + 1) / 2) ((eps128Val 1662 + 1) / 2) = 629237184030382 := by
  have hL0 : (eps128Val (1662 - 1) + 1) / 2 = 216082 := by decide +kernel
  have hL1 : (eps128Val 1662 + 1) / 2 = 217777 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6292371840303815136897799) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1695) (by decide +kernel) (by decide +kernel) seg_1662_0 ?_
  change runQuadMassHi28 16 131072 1 217777 217777 6292371840303815136897799 = 6292371840303815136897799
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1663_0 : evalQuadMassHi28Seg 16 217777 1708 = 5832269521821641039204214 := by decide +kernel
private theorem bin_1663_ok : certInv128FromL 1663 ((eps128Val (1663 - 1) + 1) / 2) ((eps128Val 1663 + 1) / 2) = 583226952182165 := by
  have hL0 : (eps128Val (1663 - 1) + 1) / 2 = 217777 := by decide +kernel
  have hL1 : (eps128Val 1663 + 1) / 2 = 219485 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5832269521821641039204214) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1708) (by decide +kernel) (by decide +kernel) seg_1663_0 ?_
  change runQuadMassHi28 16 131072 1 219485 219485 5832269521821641039204214 = 5832269521821641039204214
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1664_0 : evalQuadMassHi28Seg 16 219485 1722 = 6013066592558787745480660 := by decide +kernel
private theorem bin_1664_ok : certInv128FromL 1664 ((eps128Val (1664 - 1) + 1) / 2) ((eps128Val 1664 + 1) / 2) = 601306659255879 := by
  have hL0 : (eps128Val (1664 - 1) + 1) / 2 = 219485 := by decide +kernel
  have hL1 : (eps128Val 1664 + 1) / 2 = 221207 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6013066592558787745480660) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1722) (by decide +kernel) (by decide +kernel) seg_1664_0 ?_
  change runQuadMassHi28 16 131072 1 221207 221207 6013066592558787745480660 = 6013066592558787745480660
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1665_0 : evalQuadMassHi28Seg 16 221207 1735 = 6327677444551719397197325 := by decide +kernel
private theorem bin_1665_ok : certInv128FromL 1665 ((eps128Val (1665 - 1) + 1) / 2) ((eps128Val 1665 + 1) / 2) = 632767744455172 := by
  have hL0 : (eps128Val (1665 - 1) + 1) / 2 = 221207 := by decide +kernel
  have hL1 : (eps128Val 1665 + 1) / 2 = 222942 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6327677444551719397197325) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1735) (by decide +kernel) (by decide +kernel) seg_1665_0 ?_
  change runQuadMassHi28 16 131072 1 222942 222942 6327677444551719397197325 = 6327677444551719397197325
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1666_0 : evalQuadMassHi28Seg 16 222942 1748 = 5584270502056082699800318 := by decide +kernel
private theorem bin_1666_ok : certInv128FromL 1666 ((eps128Val (1666 - 1) + 1) / 2) ((eps128Val 1666 + 1) / 2) = 558427050205609 := by
  have hL0 : (eps128Val (1666 - 1) + 1) / 2 = 222942 := by decide +kernel
  have hL1 : (eps128Val 1666 + 1) / 2 = 224690 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5584270502056082699800318) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1748) (by decide +kernel) (by decide +kernel) seg_1666_0 ?_
  change runQuadMassHi28 16 131072 1 224690 224690 5584270502056082699800318 = 5584270502056082699800318
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1667_0 : evalQuadMassHi28Seg 16 224690 1762 = 6052387436249896954749089 := by decide +kernel
private theorem bin_1667_ok : certInv128FromL 1667 ((eps128Val (1667 - 1) + 1) / 2) ((eps128Val 1667 + 1) / 2) = 605238743624990 := by
  have hL0 : (eps128Val (1667 - 1) + 1) / 2 = 224690 := by decide +kernel
  have hL1 : (eps128Val 1667 + 1) / 2 = 226452 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6052387436249896954749089) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1762) (by decide +kernel) (by decide +kernel) seg_1667_0 ?_
  change runQuadMassHi28 16 131072 1 226452 226452 6052387436249896954749089 = 6052387436249896954749089
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1668_0 : evalQuadMassHi28Seg 16 226452 1777 = 5783933017887233117954756 := by decide +kernel
private theorem bin_1668_ok : certInv128FromL 1668 ((eps128Val (1668 - 1) + 1) / 2) ((eps128Val 1668 + 1) / 2) = 578393301788724 := by
  have hL0 : (eps128Val (1668 - 1) + 1) / 2 = 226452 := by decide +kernel
  have hL1 : (eps128Val 1668 + 1) / 2 = 228229 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5783933017887233117954756) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1777) (by decide +kernel) (by decide +kernel) seg_1668_0 ?_
  change runQuadMassHi28 16 131072 1 228229 228229 5783933017887233117954756 = 5783933017887233117954756
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1669_0 : evalQuadMassHi28Seg 16 228229 1790 = 5762120558722445750453158 := by decide +kernel
private theorem bin_1669_ok : certInv128FromL 1669 ((eps128Val (1669 - 1) + 1) / 2) ((eps128Val 1669 + 1) / 2) = 576212055872245 := by
  have hL0 : (eps128Val (1669 - 1) + 1) / 2 = 228229 := by decide +kernel
  have hL1 : (eps128Val 1669 + 1) / 2 = 230019 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5762120558722445750453158) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1790) (by decide +kernel) (by decide +kernel) seg_1669_0 ?_
  change runQuadMassHi28 16 131072 1 230019 230019 5762120558722445750453158 = 5762120558722445750453158
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1670_0 : evalQuadMassHi28Seg 16 230019 1804 = 5759809863728214458129329 := by decide +kernel
private theorem bin_1670_ok : certInv128FromL 1670 ((eps128Val (1670 - 1) + 1) / 2) ((eps128Val 1670 + 1) / 2) = 575980986372822 := by
  have hL0 : (eps128Val (1670 - 1) + 1) / 2 = 230019 := by decide +kernel
  have hL1 : (eps128Val 1670 + 1) / 2 = 231823 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5759809863728214458129329) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1804) (by decide +kernel) (by decide +kernel) seg_1670_0 ?_
  change runQuadMassHi28 16 131072 1 231823 231823 5759809863728214458129329 = 5759809863728214458129329
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1671_0 : evalQuadMassHi28Seg 16 231823 1818 = 5973863708104445227616198 := by decide +kernel
private theorem bin_1671_ok : certInv128FromL 1671 ((eps128Val (1671 - 1) + 1) / 2) ((eps128Val 1671 + 1) / 2) = 597386370810445 := by
  have hL0 : (eps128Val (1671 - 1) + 1) / 2 = 231823 := by decide +kernel
  have hL1 : (eps128Val 1671 + 1) / 2 = 233641 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5973863708104445227616198) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1818) (by decide +kernel) (by decide +kernel) seg_1671_0 ?_
  change runQuadMassHi28 16 131072 1 233641 233641 5973863708104445227616198 = 5973863708104445227616198
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1672_0 : evalQuadMassHi28Seg 16 233641 1832 = 6437926915518974614515071 := by decide +kernel
private theorem bin_1672_ok : certInv128FromL 1672 ((eps128Val (1672 - 1) + 1) / 2) ((eps128Val 1672 + 1) / 2) = 643792691551898 := by
  have hL0 : (eps128Val (1672 - 1) + 1) / 2 = 233641 := by decide +kernel
  have hL1 : (eps128Val 1672 + 1) / 2 = 235473 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6437926915518974614515071) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1832) (by decide +kernel) (by decide +kernel) seg_1672_0 ?_
  change runQuadMassHi28 16 131072 1 235473 235473 6437926915518974614515071 = 6437926915518974614515071
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1673_0 : evalQuadMassHi28Seg 16 235473 1847 = 6027885899012390960936568 := by decide +kernel
private theorem bin_1673_ok : certInv128FromL 1673 ((eps128Val (1673 - 1) + 1) / 2) ((eps128Val 1673 + 1) / 2) = 602788589901240 := by
  have hL0 : (eps128Val (1673 - 1) + 1) / 2 = 235473 := by decide +kernel
  have hL1 : (eps128Val 1673 + 1) / 2 = 237320 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6027885899012390960936568) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1847) (by decide +kernel) (by decide +kernel) seg_1673_0 ?_
  change runQuadMassHi28 16 131072 1 237320 237320 6027885899012390960936568 = 6027885899012390960936568
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1674_0 : evalQuadMassHi28Seg 16 237320 1861 = 6002882508008621097061502 := by decide +kernel
private theorem bin_1674_ok : certInv128FromL 1674 ((eps128Val (1674 - 1) + 1) / 2) ((eps128Val 1674 + 1) / 2) = 600288250800863 := by
  have hL0 : (eps128Val (1674 - 1) + 1) / 2 = 237320 := by decide +kernel
  have hL1 : (eps128Val 1674 + 1) / 2 = 239181 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6002882508008621097061502) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1861) (by decide +kernel) (by decide +kernel) seg_1674_0 ?_
  change runQuadMassHi28 16 131072 1 239181 239181 6002882508008621097061502 = 6002882508008621097061502
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1675_0 : evalQuadMassHi28Seg 16 239181 1876 = 6122441433575382778939628 := by decide +kernel
private theorem bin_1675_ok : certInv128FromL 1675 ((eps128Val (1675 - 1) + 1) / 2) ((eps128Val 1675 + 1) / 2) = 612244143357539 := by
  have hL0 : (eps128Val (1675 - 1) + 1) / 2 = 239181 := by decide +kernel
  have hL1 : (eps128Val 1675 + 1) / 2 = 241057 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6122441433575382778939628) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1876) (by decide +kernel) (by decide +kernel) seg_1675_0 ?_
  change runQuadMassHi28 16 131072 1 241057 241057 6122441433575382778939628 = 6122441433575382778939628
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1676_0 : evalQuadMassHi28Seg 16 241057 1891 = 5538531086981804829627797 := by decide +kernel
private theorem bin_1676_ok : certInv128FromL 1676 ((eps128Val (1676 - 1) + 1) / 2) ((eps128Val 1676 + 1) / 2) = 553853108698181 := by
  have hL0 : (eps128Val (1676 - 1) + 1) / 2 = 241057 := by decide +kernel
  have hL1 : (eps128Val 1676 + 1) / 2 = 242948 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5538531086981804829627797) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1891) (by decide +kernel) (by decide +kernel) seg_1676_0 ?_
  change runQuadMassHi28 16 131072 1 242948 242948 5538531086981804829627797 = 5538531086981804829627797
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1677_0 : evalQuadMassHi28Seg 16 242948 1905 = 6232203820316579762217140 := by decide +kernel
private theorem bin_1677_ok : certInv128FromL 1677 ((eps128Val (1677 - 1) + 1) / 2) ((eps128Val 1677 + 1) / 2) = 623220382031658 := by
  have hL0 : (eps128Val (1677 - 1) + 1) / 2 = 242948 := by decide +kernel
  have hL1 : (eps128Val 1677 + 1) / 2 = 244853 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6232203820316579762217140) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1905) (by decide +kernel) (by decide +kernel) seg_1677_0 ?_
  change runQuadMassHi28 16 131072 1 244853 244853 6232203820316579762217140 = 6232203820316579762217140
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1678_0 : evalQuadMassHi28Seg 16 244853 1921 = 5939727078265316417114046 := by decide +kernel
private theorem bin_1678_ok : certInv128FromL 1678 ((eps128Val (1678 - 1) + 1) / 2) ((eps128Val 1678 + 1) / 2) = 593972707826532 := by
  have hL0 : (eps128Val (1678 - 1) + 1) / 2 = 244853 := by decide +kernel
  have hL1 : (eps128Val 1678 + 1) / 2 = 246774 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5939727078265316417114046) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1921) (by decide +kernel) (by decide +kernel) seg_1678_0 ?_
  change runQuadMassHi28 16 131072 1 246774 246774 5939727078265316417114046 = 5939727078265316417114046
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1679_0 : evalQuadMassHi28Seg 16 246774 1935 = 6095539090798645642307809 := by decide +kernel
private theorem bin_1679_ok : certInv128FromL 1679 ((eps128Val (1679 - 1) + 1) / 2) ((eps128Val 1679 + 1) / 2) = 609553909079865 := by
  have hL0 : (eps128Val (1679 - 1) + 1) / 2 = 246774 := by decide +kernel
  have hL1 : (eps128Val 1679 + 1) / 2 = 248709 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6095539090798645642307809) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1935) (by decide +kernel) (by decide +kernel) seg_1679_0 ?_
  change runQuadMassHi28 16 131072 1 248709 248709 6095539090798645642307809 = 6095539090798645642307809
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1680_0 : evalQuadMassHi28Seg 16 248709 1951 = 6227461740906043957033765 := by decide +kernel
private theorem bin_1680_ok : certInv128FromL 1680 ((eps128Val (1680 - 1) + 1) / 2) ((eps128Val 1680 + 1) / 2) = 622746174090605 := by
  have hL0 : (eps128Val (1680 - 1) + 1) / 2 = 248709 := by decide +kernel
  have hL1 : (eps128Val 1680 + 1) / 2 = 250660 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6227461740906043957033765) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1951) (by decide +kernel) (by decide +kernel) seg_1680_0 ?_
  change runQuadMassHi28 16 131072 1 250660 250660 6227461740906043957033765 = 6227461740906043957033765
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1681_0 : evalQuadMassHi28Seg 16 250660 1966 = 5681534228296177593912468 := by decide +kernel
private theorem bin_1681_ok : certInv128FromL 1681 ((eps128Val (1681 - 1) + 1) / 2) ((eps128Val 1681 + 1) / 2) = 568153422829618 := by
  have hL0 : (eps128Val (1681 - 1) + 1) / 2 = 250660 := by decide +kernel
  have hL1 : (eps128Val 1681 + 1) / 2 = 252626 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5681534228296177593912468) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1966) (by decide +kernel) (by decide +kernel) seg_1681_0 ?_
  change runQuadMassHi28 16 131072 1 252626 252626 5681534228296177593912468 = 5681534228296177593912468
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1682_0 : evalQuadMassHi28Seg 16 252626 1981 = 5816367880473375805576144 := by decide +kernel
private theorem bin_1682_ok : certInv128FromL 1682 ((eps128Val (1682 - 1) + 1) / 2) ((eps128Val 1682 + 1) / 2) = 581636788047338 := by
  have hL0 : (eps128Val (1682 - 1) + 1) / 2 = 252626 := by decide +kernel
  have hL1 : (eps128Val 1682 + 1) / 2 = 254607 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5816367880473375805576144) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1981) (by decide +kernel) (by decide +kernel) seg_1682_0 ?_
  change runQuadMassHi28 16 131072 1 254607 254607 5816367880473375805576144 = 5816367880473375805576144
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1683_0 : evalQuadMassHi28Seg 16 254607 1997 = 6005452640787999737865684 := by decide +kernel
private theorem bin_1683_ok : certInv128FromL 1683 ((eps128Val (1683 - 1) + 1) / 2) ((eps128Val 1683 + 1) / 2) = 600545264078800 := by
  have hL0 : (eps128Val (1683 - 1) + 1) / 2 = 254607 := by decide +kernel
  have hL1 : (eps128Val 1683 + 1) / 2 = 256604 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6005452640787999737865684) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 1997) (by decide +kernel) (by decide +kernel) seg_1683_0 ?_
  change runQuadMassHi28 16 131072 1 256604 256604 6005452640787999737865684 = 6005452640787999737865684
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1684_0 : evalQuadMassHi28Seg 16 256604 2013 = 5977485301033520813213823 := by decide +kernel
private theorem bin_1684_ok : certInv128FromL 1684 ((eps128Val (1684 - 1) + 1) / 2) ((eps128Val 1684 + 1) / 2) = 597748530103353 := by
  have hL0 : (eps128Val (1684 - 1) + 1) / 2 = 256604 := by decide +kernel
  have hL1 : (eps128Val 1684 + 1) / 2 = 258617 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5977485301033520813213823) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2013) (by decide +kernel) (by decide +kernel) seg_1684_0 ?_
  change runQuadMassHi28 16 131072 1 258617 258617 5977485301033520813213823 = 5977485301033520813213823
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1685_0 : evalQuadMassHi28Seg 16 258617 2028 = 6047573484801170857789541 := by decide +kernel
private theorem bin_1685_ok : certInv128FromL 1685 ((eps128Val (1685 - 1) + 1) / 2) ((eps128Val 1685 + 1) / 2) = 604757348480118 := by
  have hL0 : (eps128Val (1685 - 1) + 1) / 2 = 258617 := by decide +kernel
  have hL1 : (eps128Val 1685 + 1) / 2 = 260645 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6047573484801170857789541) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2028) (by decide +kernel) (by decide +kernel) seg_1685_0 ?_
  change runQuadMassHi28 16 131072 1 260645 260645 6047573484801170857789541 = 6047573484801170857789541
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1686_0 : evalQuadMassHi28Seg 16 260645 2044 = 5981289162303632262700931 := by decide +kernel
private theorem bin_1686_ok : certInv128FromL 1686 ((eps128Val (1686 - 1) + 1) / 2) ((eps128Val 1686 + 1) / 2) = 598128916230364 := by
  have hL0 : (eps128Val (1686 - 1) + 1) / 2 = 260645 := by decide +kernel
  have hL1 : (eps128Val 1686 + 1) / 2 = 262689 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5981289162303632262700931) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2044) (by decide +kernel) (by decide +kernel) seg_1686_0 ?_
  change runQuadMassHi28 16 131072 1 262689 262689 5981289162303632262700931 = 5981289162303632262700931
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1687_0 : evalQuadMassHi28Seg 16 262689 2061 = 5991932905227871357604390 := by decide +kernel
private theorem bin_1687_ok : certInv128FromL 1687 ((eps128Val (1687 - 1) + 1) / 2) ((eps128Val 1687 + 1) / 2) = 599193290522788 := by
  have hL0 : (eps128Val (1687 - 1) + 1) / 2 = 262689 := by decide +kernel
  have hL1 : (eps128Val 1687 + 1) / 2 = 264750 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5991932905227871357604390) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2061) (by decide +kernel) (by decide +kernel) seg_1687_0 ?_
  change runQuadMassHi28 16 131072 1 264750 264750 5991932905227871357604390 = 5991932905227871357604390
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1688_0 : evalQuadMassHi28Seg 16 264750 2076 = 5869734166213203817559011 := by decide +kernel
private theorem bin_1688_ok : certInv128FromL 1688 ((eps128Val (1688 - 1) + 1) / 2) ((eps128Val 1688 + 1) / 2) = 586973416621321 := by
  have hL0 : (eps128Val (1688 - 1) + 1) / 2 = 264750 := by decide +kernel
  have hL1 : (eps128Val 1688 + 1) / 2 = 266826 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5869734166213203817559011) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2076) (by decide +kernel) (by decide +kernel) seg_1688_0 ?_
  change runQuadMassHi28 16 131072 1 266826 266826 5869734166213203817559011 = 5869734166213203817559011
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1689_0 : evalQuadMassHi28Seg 16 266826 2093 = 5879736618699790528451827 := by decide +kernel
private theorem bin_1689_ok : certInv128FromL 1689 ((eps128Val (1689 - 1) + 1) / 2) ((eps128Val 1689 + 1) / 2) = 587973661869980 := by
  have hL0 : (eps128Val (1689 - 1) + 1) / 2 = 266826 := by decide +kernel
  have hL1 : (eps128Val 1689 + 1) / 2 = 268919 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5879736618699790528451827) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2093) (by decide +kernel) (by decide +kernel) seg_1689_0 ?_
  change runQuadMassHi28 16 131072 1 268919 268919 5879736618699790528451827 = 5879736618699790528451827
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1690_0 : evalQuadMassHi28Seg 16 268919 2109 = 5796927374100947643022579 := by decide +kernel
private theorem bin_1690_ok : certInv128FromL 1690 ((eps128Val (1690 - 1) + 1) / 2) ((eps128Val 1690 + 1) / 2) = 579692737410095 := by
  have hL0 : (eps128Val (1690 - 1) + 1) / 2 = 268919 := by decide +kernel
  have hL1 : (eps128Val 1690 + 1) / 2 = 271028 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5796927374100947643022579) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2109) (by decide +kernel) (by decide +kernel) seg_1690_0 ?_
  change runQuadMassHi28 16 131072 1 271028 271028 5796927374100947643022579 = 5796927374100947643022579
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1691_0 : evalQuadMassHi28Seg 16 271028 2126 = 5844121095048138176863901 := by decide +kernel
private theorem bin_1691_ok : certInv128FromL 1691 ((eps128Val (1691 - 1) + 1) / 2) ((eps128Val 1691 + 1) / 2) = 584412109504814 := by
  have hL0 : (eps128Val (1691 - 1) + 1) / 2 = 271028 := by decide +kernel
  have hL1 : (eps128Val 1691 + 1) / 2 = 273154 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5844121095048138176863901) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2126) (by decide +kernel) (by decide +kernel) seg_1691_0 ?_
  change runQuadMassHi28 16 131072 1 273154 273154 5844121095048138176863901 = 5844121095048138176863901
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1692_0 : evalQuadMassHi28Seg 16 273154 2142 = 5852650854675021147949636 := by decide +kernel
private theorem bin_1692_ok : certInv128FromL 1692 ((eps128Val (1692 - 1) + 1) / 2) ((eps128Val 1692 + 1) / 2) = 585265085467503 := by
  have hL0 : (eps128Val (1692 - 1) + 1) / 2 = 273154 := by decide +kernel
  have hL1 : (eps128Val 1692 + 1) / 2 = 275296 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5852650854675021147949636) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2142) (by decide +kernel) (by decide +kernel) seg_1692_0 ?_
  change runQuadMassHi28 16 131072 1 275296 275296 5852650854675021147949636 = 5852650854675021147949636
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1693_0 : evalQuadMassHi28Seg 16 275296 2159 = 6024440543607523734244066 := by decide +kernel
private theorem bin_1693_ok : certInv128FromL 1693 ((eps128Val (1693 - 1) + 1) / 2) ((eps128Val 1693 + 1) / 2) = 602444054360753 := by
  have hL0 : (eps128Val (1693 - 1) + 1) / 2 = 275296 := by decide +kernel
  have hL1 : (eps128Val 1693 + 1) / 2 = 277455 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6024440543607523734244066) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2159) (by decide +kernel) (by decide +kernel) seg_1693_0 ?_
  change runQuadMassHi28 16 131072 1 277455 277455 6024440543607523734244066 = 6024440543607523734244066
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1694_0 : evalQuadMassHi28Seg 16 277455 2176 = 5689934062886104993397153 := by decide +kernel
private theorem bin_1694_ok : certInv128FromL 1694 ((eps128Val (1694 - 1) + 1) / 2) ((eps128Val 1694 + 1) / 2) = 568993406288611 := by
  have hL0 : (eps128Val (1694 - 1) + 1) / 2 = 277455 := by decide +kernel
  have hL1 : (eps128Val 1694 + 1) / 2 = 279631 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5689934062886104993397153) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2176) (by decide +kernel) (by decide +kernel) seg_1694_0 ?_
  change runQuadMassHi28 16 131072 1 279631 279631 5689934062886104993397153 = 5689934062886104993397153
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1695_0 : evalQuadMassHi28Seg 16 279631 2194 = 5913702634058121356289473 := by decide +kernel
private theorem bin_1695_ok : certInv128FromL 1695 ((eps128Val (1695 - 1) + 1) / 2) ((eps128Val 1695 + 1) / 2) = 591370263405813 := by
  have hL0 : (eps128Val (1695 - 1) + 1) / 2 = 279631 := by decide +kernel
  have hL1 : (eps128Val 1695 + 1) / 2 = 281825 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5913702634058121356289473) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2194) (by decide +kernel) (by decide +kernel) seg_1695_0 ?_
  change runQuadMassHi28 16 131072 1 281825 281825 5913702634058121356289473 = 5913702634058121356289473
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1696_0 : evalQuadMassHi28Seg 16 281825 2210 = 5761195084949374920265534 := by decide +kernel
private theorem bin_1696_ok : certInv128FromL 1696 ((eps128Val (1696 - 1) + 1) / 2) ((eps128Val 1696 + 1) / 2) = 576119508494938 := by
  have hL0 : (eps128Val (1696 - 1) + 1) / 2 = 281825 := by decide +kernel
  have hL1 : (eps128Val 1696 + 1) / 2 = 284035 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5761195084949374920265534) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2210) (by decide +kernel) (by decide +kernel) seg_1696_0 ?_
  change runQuadMassHi28 16 131072 1 284035 284035 5761195084949374920265534 = 5761195084949374920265534
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1697_0 : evalQuadMassHi28Seg 16 284035 2228 = 6066839147770647037457492 := by decide +kernel
private theorem bin_1697_ok : certInv128FromL 1697 ((eps128Val (1697 - 1) + 1) / 2) ((eps128Val 1697 + 1) / 2) = 606683914777065 := by
  have hL0 : (eps128Val (1697 - 1) + 1) / 2 = 284035 := by decide +kernel
  have hL1 : (eps128Val 1697 + 1) / 2 = 286263 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6066839147770647037457492) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2228) (by decide +kernel) (by decide +kernel) seg_1697_0 ?_
  change runQuadMassHi28 16 131072 1 286263 286263 6066839147770647037457492 = 6066839147770647037457492
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1698_0 : evalQuadMassHi28Seg 16 286263 2245 = 5932815985222822671045817 := by decide +kernel
private theorem bin_1698_ok : certInv128FromL 1698 ((eps128Val (1698 - 1) + 1) / 2) ((eps128Val 1698 + 1) / 2) = 593281598522283 := by
  have hL0 : (eps128Val (1698 - 1) + 1) / 2 = 286263 := by decide +kernel
  have hL1 : (eps128Val 1698 + 1) / 2 = 288508 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5932815985222822671045817) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2245) (by decide +kernel) (by decide +kernel) seg_1698_0 ?_
  change runQuadMassHi28 16 131072 1 288508 288508 5932815985222822671045817 = 5932815985222822671045817
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1699_0 : evalQuadMassHi28Seg 16 288508 2263 = 5938296516275925550356765 := by decide +kernel
private theorem bin_1699_ok : certInv128FromL 1699 ((eps128Val (1699 - 1) + 1) / 2) ((eps128Val 1699 + 1) / 2) = 593829651627593 := by
  have hL0 : (eps128Val (1699 - 1) + 1) / 2 = 288508 := by decide +kernel
  have hL1 : (eps128Val 1699 + 1) / 2 = 290771 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5938296516275925550356765) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2263) (by decide +kernel) (by decide +kernel) seg_1699_0 ?_
  change runQuadMassHi28 16 131072 1 290771 290771 5938296516275925550356765 = 5938296516275925550356765
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1700_0 : evalQuadMassHi28Seg 16 290771 2280 = 5943377081915466528627403 := by decide +kernel
private theorem bin_1700_ok : certInv128FromL 1700 ((eps128Val (1700 - 1) + 1) / 2) ((eps128Val 1700 + 1) / 2) = 594337708191547 := by
  have hL0 : (eps128Val (1700 - 1) + 1) / 2 = 290771 := by decide +kernel
  have hL1 : (eps128Val 1700 + 1) / 2 = 293051 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5943377081915466528627403) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2280) (by decide +kernel) (by decide +kernel) seg_1700_0 ?_
  change runQuadMassHi28 16 131072 1 293051 293051 5943377081915466528627403 = 5943377081915466528627403
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1701_0 : evalQuadMassHi28Seg 16 293051 2299 = 5949292590158383718025827 := by decide +kernel
private theorem bin_1701_ok : certInv128FromL 1701 ((eps128Val (1701 - 1) + 1) / 2) ((eps128Val 1701 + 1) / 2) = 594929259015839 := by
  have hL0 : (eps128Val (1701 - 1) + 1) / 2 = 293051 := by decide +kernel
  have hL1 : (eps128Val 1701 + 1) / 2 = 295350 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5949292590158383718025827) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2299) (by decide +kernel) (by decide +kernel) seg_1701_0 ?_
  change runQuadMassHi28 16 131072 1 295350 295350 5949292590158383718025827 = 5949292590158383718025827
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1702_0 : evalQuadMassHi28Seg 16 295350 2316 = 6002312835935413035184026 := by decide +kernel
private theorem bin_1702_ok : certInv128FromL 1702 ((eps128Val (1702 - 1) + 1) / 2) ((eps128Val 1702 + 1) / 2) = 600231283593542 := by
  have hL0 : (eps128Val (1702 - 1) + 1) / 2 = 295350 := by decide +kernel
  have hL1 : (eps128Val 1702 + 1) / 2 = 297666 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6002312835935413035184026) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2316) (by decide +kernel) (by decide +kernel) seg_1702_0 ?_
  change runQuadMassHi28 16 131072 1 297666 297666 6002312835935413035184026 = 6002312835935413035184026
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1703_0 : evalQuadMassHi28Seg 16 297666 2335 = 5705360049955831803205374 := by decide +kernel
private theorem bin_1703_ok : certInv128FromL 1703 ((eps128Val (1703 - 1) + 1) / 2) ((eps128Val 1703 + 1) / 2) = 570536004995584 := by
  have hL0 : (eps128Val (1703 - 1) + 1) / 2 = 297666 := by decide +kernel
  have hL1 : (eps128Val 1703 + 1) / 2 = 300001 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5705360049955831803205374) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2335) (by decide +kernel) (by decide +kernel) seg_1703_0 ?_
  change runQuadMassHi28 16 131072 1 300001 300001 5705360049955831803205374 = 5705360049955831803205374
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1704_0 : evalQuadMassHi28Seg 16 300001 2353 = 5910289758804215197621061 := by decide +kernel
private theorem bin_1704_ok : certInv128FromL 1704 ((eps128Val (1704 - 1) + 1) / 2) ((eps128Val 1704 + 1) / 2) = 591028975880422 := by
  have hL0 : (eps128Val (1704 - 1) + 1) / 2 = 300001 := by decide +kernel
  have hL1 : (eps128Val 1704 + 1) / 2 = 302354 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5910289758804215197621061) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2353) (by decide +kernel) (by decide +kernel) seg_1704_0 ?_
  change runQuadMassHi28 16 131072 1 302354 302354 5910289758804215197621061 = 5910289758804215197621061
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1705_0 : evalQuadMassHi28Seg 16 302354 2371 = 6012136324507535526472707 := by decide +kernel
private theorem bin_1705_ok : certInv128FromL 1705 ((eps128Val (1705 - 1) + 1) / 2) ((eps128Val 1705 + 1) / 2) = 601213632450754 := by
  have hL0 : (eps128Val (1705 - 1) + 1) / 2 = 302354 := by decide +kernel
  have hL1 : (eps128Val 1705 + 1) / 2 = 304725 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6012136324507535526472707) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2371) (by decide +kernel) (by decide +kernel) seg_1705_0 ?_
  change runQuadMassHi28 16 131072 1 304725 304725 6012136324507535526472707 = 6012136324507535526472707
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1706_0 : evalQuadMassHi28Seg 16 304725 2390 = 5834592343367279923377929 := by decide +kernel
private theorem bin_1706_ok : certInv128FromL 1706 ((eps128Val (1706 - 1) + 1) / 2) ((eps128Val 1706 + 1) / 2) = 583459234336728 := by
  have hL0 : (eps128Val (1706 - 1) + 1) / 2 = 304725 := by decide +kernel
  have hL1 : (eps128Val 1706 + 1) / 2 = 307115 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5834592343367279923377929) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2390) (by decide +kernel) (by decide +kernel) seg_1706_0 ?_
  change runQuadMassHi28 16 131072 1 307115 307115 5834592343367279923377929 = 5834592343367279923377929
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1707_0 : evalQuadMassHi28Seg 16 307115 2409 = 5967895807080784959670651 := by decide +kernel
private theorem bin_1707_ok : certInv128FromL 1707 ((eps128Val (1707 - 1) + 1) / 2) ((eps128Val 1707 + 1) / 2) = 596789580708079 := by
  have hL0 : (eps128Val (1707 - 1) + 1) / 2 = 307115 := by decide +kernel
  have hL1 : (eps128Val 1707 + 1) / 2 = 309524 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5967895807080784959670651) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2409) (by decide +kernel) (by decide +kernel) seg_1707_0 ?_
  change runQuadMassHi28 16 131072 1 309524 309524 5967895807080784959670651 = 5967895807080784959670651
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1708_0 : evalQuadMassHi28Seg 16 309524 2427 = 5712232791369708797587404 := by decide +kernel
private theorem bin_1708_ok : certInv128FromL 1708 ((eps128Val (1708 - 1) + 1) / 2) ((eps128Val 1708 + 1) / 2) = 571223279136971 := by
  have hL0 : (eps128Val (1708 - 1) + 1) / 2 = 309524 := by decide +kernel
  have hL1 : (eps128Val 1708 + 1) / 2 = 311951 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5712232791369708797587404) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2427) (by decide +kernel) (by decide +kernel) seg_1708_0 ?_
  change runQuadMassHi28 16 131072 1 311951 311951 5712232791369708797587404 = 5712232791369708797587404
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1709_0 : evalQuadMassHi28Seg 16 311951 2447 = 5620381300582427591340031 := by decide +kernel
private theorem bin_1709_ok : certInv128FromL 1709 ((eps128Val (1709 - 1) + 1) / 2) ((eps128Val 1709 + 1) / 2) = 562038130058243 := by
  have hL0 : (eps128Val (1709 - 1) + 1) / 2 = 311951 := by decide +kernel
  have hL1 : (eps128Val 1709 + 1) / 2 = 314398 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5620381300582427591340031) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2447) (by decide +kernel) (by decide +kernel) seg_1709_0 ?_
  change runQuadMassHi28 16 131072 1 314398 314398 5620381300582427591340031 = 5620381300582427591340031
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1710_0 : evalQuadMassHi28Seg 16 314398 2466 = 5750353993189233399422337 := by decide +kernel
private theorem bin_1710_ok : certInv128FromL 1710 ((eps128Val (1710 - 1) + 1) / 2) ((eps128Val 1710 + 1) / 2) = 575035399318924 := by
  have hL0 : (eps128Val (1710 - 1) + 1) / 2 = 314398 := by decide +kernel
  have hL1 : (eps128Val 1710 + 1) / 2 = 316864 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5750353993189233399422337) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2466) (by decide +kernel) (by decide +kernel) seg_1710_0 ?_
  change runQuadMassHi28 16 131072 1 316864 316864 5750353993189233399422337 = 5750353993189233399422337
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1711_0 : evalQuadMassHi28Seg 16 316864 2485 = 5832421559927855552384735 := by decide +kernel
private theorem bin_1711_ok : certInv128FromL 1711 ((eps128Val (1711 - 1) + 1) / 2) ((eps128Val 1711 + 1) / 2) = 583242155992786 := by
  have hL0 : (eps128Val (1711 - 1) + 1) / 2 = 316864 := by decide +kernel
  have hL1 : (eps128Val 1711 + 1) / 2 = 319349 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5832421559927855552384735) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2485) (by decide +kernel) (by decide +kernel) seg_1711_0 ?_
  change runQuadMassHi28 16 131072 1 319349 319349 5832421559927855552384735 = 5832421559927855552384735
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1712_0 : evalQuadMassHi28Seg 16 319349 2505 = 5567505980733148427898294 := by decide +kernel
private theorem bin_1712_ok : certInv128FromL 1712 ((eps128Val (1712 - 1) + 1) / 2) ((eps128Val 1712 + 1) / 2) = 556750598073315 := by
  have hL0 : (eps128Val (1712 - 1) + 1) / 2 = 319349 := by decide +kernel
  have hL1 : (eps128Val 1712 + 1) / 2 = 321854 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5567505980733148427898294) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2505) (by decide +kernel) (by decide +kernel) seg_1712_0 ?_
  change runQuadMassHi28 16 131072 1 321854 321854 5567505980733148427898294 = 5567505980733148427898294
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1713_0 : evalQuadMassHi28Seg 16 321854 2524 = 6004273285551237311753407 := by decide +kernel
private theorem bin_1713_ok : certInv128FromL 1713 ((eps128Val (1713 - 1) + 1) / 2) ((eps128Val 1713 + 1) / 2) = 600427328555124 := by
  have hL0 : (eps128Val (1713 - 1) + 1) / 2 = 321854 := by decide +kernel
  have hL1 : (eps128Val 1713 + 1) / 2 = 324378 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6004273285551237311753407) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2524) (by decide +kernel) (by decide +kernel) seg_1713_0 ?_
  change runQuadMassHi28 16 131072 1 324378 324378 6004273285551237311753407 = 6004273285551237311753407
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1714_0 : evalQuadMassHi28Seg 16 324378 2544 = 5788392732700015044283239 := by decide +kernel
private theorem bin_1714_ok : certInv128FromL 1714 ((eps128Val (1714 - 1) + 1) / 2) ((eps128Val 1714 + 1) / 2) = 578839273270002 := by
  have hL0 : (eps128Val (1714 - 1) + 1) / 2 = 324378 := by decide +kernel
  have hL1 : (eps128Val 1714 + 1) / 2 = 326922 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5788392732700015044283239) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2544) (by decide +kernel) (by decide +kernel) seg_1714_0 ?_
  change runQuadMassHi28 16 131072 1 326922 326922 5788392732700015044283239 = 5788392732700015044283239
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1715_0 : evalQuadMassHi28Seg 16 326922 2564 = 5804605244845768571799283 := by decide +kernel
private theorem bin_1715_ok : certInv128FromL 1715 ((eps128Val (1715 - 1) + 1) / 2) ((eps128Val 1715 + 1) / 2) = 580460524484577 := by
  have hL0 : (eps128Val (1715 - 1) + 1) / 2 = 326922 := by decide +kernel
  have hL1 : (eps128Val 1715 + 1) / 2 = 329486 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5804605244845768571799283) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2564) (by decide +kernel) (by decide +kernel) seg_1715_0 ?_
  change runQuadMassHi28 16 131072 1 329486 329486 5804605244845768571799283 = 5804605244845768571799283
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1716_0 : evalQuadMassHi28Seg 16 329486 2585 = 5940448549980089689480841 := by decide +kernel
private theorem bin_1716_ok : certInv128FromL 1716 ((eps128Val (1716 - 1) + 1) / 2) ((eps128Val 1716 + 1) / 2) = 594044854998009 := by
  have hL0 : (eps128Val (1716 - 1) + 1) / 2 = 329486 := by decide +kernel
  have hL1 : (eps128Val 1716 + 1) / 2 = 332071 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5940448549980089689480841) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2585) (by decide +kernel) (by decide +kernel) seg_1716_0 ?_
  change runQuadMassHi28 16 131072 1 332071 332071 5940448549980089689480841 = 5940448549980089689480841
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1717_0 : evalQuadMassHi28Seg 16 332071 2604 = 5654921318625751710849266 := by decide +kernel
private theorem bin_1717_ok : certInv128FromL 1717 ((eps128Val (1717 - 1) + 1) / 2) ((eps128Val 1717 + 1) / 2) = 565492131862576 := by
  have hL0 : (eps128Val (1717 - 1) + 1) / 2 = 332071 := by decide +kernel
  have hL1 : (eps128Val 1717 + 1) / 2 = 334675 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5654921318625751710849266) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2604) (by decide +kernel) (by decide +kernel) seg_1717_0 ?_
  change runQuadMassHi28 16 131072 1 334675 334675 5654921318625751710849266 = 5654921318625751710849266
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1718_0 : evalQuadMassHi28Seg 16 334675 2625 = 5848951613155873477244839 := by decide +kernel
private theorem bin_1718_ok : certInv128FromL 1718 ((eps128Val (1718 - 1) + 1) / 2) ((eps128Val 1718 + 1) / 2) = 584895161315588 := by
  have hL0 : (eps128Val (1718 - 1) + 1) / 2 = 334675 := by decide +kernel
  have hL1 : (eps128Val 1718 + 1) / 2 = 337300 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5848951613155873477244839) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2625) (by decide +kernel) (by decide +kernel) seg_1718_0 ?_
  change runQuadMassHi28 16 131072 1 337300 337300 5848951613155873477244839 = 5848951613155873477244839
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1719_0 : evalQuadMassHi28Seg 16 337300 2645 = 5891486327403733846242565 := by decide +kernel
private theorem bin_1719_ok : certInv128FromL 1719 ((eps128Val (1719 - 1) + 1) / 2) ((eps128Val 1719 + 1) / 2) = 589148632740374 := by
  have hL0 : (eps128Val (1719 - 1) + 1) / 2 = 337300 := by decide +kernel
  have hL1 : (eps128Val 1719 + 1) / 2 = 339945 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5891486327403733846242565) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2645) (by decide +kernel) (by decide +kernel) seg_1719_0 ?_
  change runQuadMassHi28 16 131072 1 339945 339945 5891486327403733846242565 = 5891486327403733846242565
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1720_0 : evalQuadMassHi28Seg 16 339945 2667 = 5860703337920210987818744 := by decide +kernel
private theorem bin_1720_ok : certInv128FromL 1720 ((eps128Val (1720 - 1) + 1) / 2) ((eps128Val 1720 + 1) / 2) = 586070333792022 := by
  have hL0 : (eps128Val (1720 - 1) + 1) / 2 = 339945 := by decide +kernel
  have hL1 : (eps128Val 1720 + 1) / 2 = 342612 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5860703337920210987818744) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2667) (by decide +kernel) (by decide +kernel) seg_1720_0 ?_
  change runQuadMassHi28 16 131072 1 342612 342612 5860703337920210987818744 = 5860703337920210987818744
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1721_0 : evalQuadMassHi28Seg 16 342612 2687 = 5858554680845072014100672 := by decide +kernel
private theorem bin_1721_ok : certInv128FromL 1721 ((eps128Val (1721 - 1) + 1) / 2) ((eps128Val 1721 + 1) / 2) = 585855468084508 := by
  have hL0 : (eps128Val (1721 - 1) + 1) / 2 = 342612 := by decide +kernel
  have hL1 : (eps128Val 1721 + 1) / 2 = 345299 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5858554680845072014100672) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2687) (by decide +kernel) (by decide +kernel) seg_1721_0 ?_
  change runQuadMassHi28 16 131072 1 345299 345299 5858554680845072014100672 = 5858554680845072014100672
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1722_0 : evalQuadMassHi28Seg 16 345299 2708 = 5826878928097648353600787 := by decide +kernel
private theorem bin_1722_ok : certInv128FromL 1722 ((eps128Val (1722 - 1) + 1) / 2) ((eps128Val 1722 + 1) / 2) = 582687892809765 := by
  have hL0 : (eps128Val (1722 - 1) + 1) / 2 = 345299 := by decide +kernel
  have hL1 : (eps128Val 1722 + 1) / 2 = 348007 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5826878928097648353600787) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2708) (by decide +kernel) (by decide +kernel) seg_1722_0 ?_
  change runQuadMassHi28 16 131072 1 348007 348007 5826878928097648353600787 = 5826878928097648353600787
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1723_0 : evalQuadMassHi28Seg 16 348007 2729 = 5638997700378805674644853 := by decide +kernel
private theorem bin_1723_ok : certInv128FromL 1723 ((eps128Val (1723 - 1) + 1) / 2) ((eps128Val 1723 + 1) / 2) = 563899770037881 := by
  have hL0 : (eps128Val (1723 - 1) + 1) / 2 = 348007 := by decide +kernel
  have hL1 : (eps128Val 1723 + 1) / 2 = 350736 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5638997700378805674644853) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2729) (by decide +kernel) (by decide +kernel) seg_1723_0 ?_
  change runQuadMassHi28 16 131072 1 350736 350736 5638997700378805674644853 = 5638997700378805674644853
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1724_0 : evalQuadMassHi28Seg 16 350736 2751 = 6035031715292212774657019 := by decide +kernel
private theorem bin_1724_ok : certInv128FromL 1724 ((eps128Val (1724 - 1) + 1) / 2) ((eps128Val 1724 + 1) / 2) = 603503171529222 := by
  have hL0 : (eps128Val (1724 - 1) + 1) / 2 = 350736 := by decide +kernel
  have hL1 : (eps128Val 1724 + 1) / 2 = 353487 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 6035031715292212774657019) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2751) (by decide +kernel) (by decide +kernel) seg_1724_0 ?_
  change runQuadMassHi28 16 131072 1 353487 353487 6035031715292212774657019 = 6035031715292212774657019
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1725_0 : evalQuadMassHi28Seg 16 353487 2773 = 5931536183790984967246584 := by decide +kernel
private theorem bin_1725_ok : certInv128FromL 1725 ((eps128Val (1725 - 1) + 1) / 2) ((eps128Val 1725 + 1) / 2) = 593153618379099 := by
  have hL0 : (eps128Val (1725 - 1) + 1) / 2 = 353487 := by decide +kernel
  have hL1 : (eps128Val 1725 + 1) / 2 = 356260 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5931536183790984967246584) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2773) (by decide +kernel) (by decide +kernel) seg_1725_0 ?_
  change runQuadMassHi28 16 131072 1 356260 356260 5931536183790984967246584 = 5931536183790984967246584
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1726_0 : evalQuadMassHi28Seg 16 356260 2794 = 5550264769168394885223498 := by decide +kernel
private theorem bin_1726_ok : certInv128FromL 1726 ((eps128Val (1726 - 1) + 1) / 2) ((eps128Val 1726 + 1) / 2) = 555026476916840 := by
  have hL0 : (eps128Val (1726 - 1) + 1) / 2 = 356260 := by decide +kernel
  have hL1 : (eps128Val 1726 + 1) / 2 = 359054 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5550264769168394885223498) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2794) (by decide +kernel) (by decide +kernel) seg_1726_0 ?_
  change runQuadMassHi28 16 131072 1 359054 359054 5550264769168394885223498 = 5550264769168394885223498
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1727_0 : evalQuadMassHi28Seg 16 359054 2816 = 5908688748237745674283404 := by decide +kernel
private theorem bin_1727_ok : certInv128FromL 1727 ((eps128Val (1727 - 1) + 1) / 2) ((eps128Val 1727 + 1) / 2) = 590868874823775 := by
  have hL0 : (eps128Val (1727 - 1) + 1) / 2 = 359054 := by decide +kernel
  have hL1 : (eps128Val 1727 + 1) / 2 = 361870 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5908688748237745674283404) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2816) (by decide +kernel) (by decide +kernel) seg_1727_0 ?_
  change runQuadMassHi28 16 131072 1 361870 361870 5908688748237745674283404 = 5908688748237745674283404
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1728_0 : evalQuadMassHi28Seg 16 361870 2838 = 5808128048937915445929396 := by decide +kernel
private theorem bin_1728_ok : certInv128FromL 1728 ((eps128Val (1728 - 1) + 1) / 2) ((eps128Val 1728 + 1) / 2) = 580812804893792 := by
  have hL0 : (eps128Val (1728 - 1) + 1) / 2 = 361870 := by decide +kernel
  have hL1 : (eps128Val 1728 + 1) / 2 = 364708 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5808128048937915445929396) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2838) (by decide +kernel) (by decide +kernel) seg_1728_0 ?_
  change runQuadMassHi28 16 131072 1 364708 364708 5808128048937915445929396 = 5808128048937915445929396
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1729_0 : evalQuadMassHi28Seg 16 364708 2861 = 5776409146327242524898718 := by decide +kernel
private theorem bin_1729_ok : certInv128FromL 1729 ((eps128Val (1729 - 1) + 1) / 2) ((eps128Val 1729 + 1) / 2) = 577640914632725 := by
  have hL0 : (eps128Val (1729 - 1) + 1) / 2 = 364708 := by decide +kernel
  have hL1 : (eps128Val 1729 + 1) / 2 = 367569 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5776409146327242524898718) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2861) (by decide +kernel) (by decide +kernel) seg_1729_0 ?_
  change runQuadMassHi28 16 131072 1 367569 367569 5776409146327242524898718 = 5776409146327242524898718
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1730_0 : evalQuadMassHi28Seg 16 367569 2883 = 5799607921008735251384619 := by decide +kernel
private theorem bin_1730_ok : certInv128FromL 1730 ((eps128Val (1730 - 1) + 1) / 2) ((eps128Val 1730 + 1) / 2) = 579960792100874 := by
  have hL0 : (eps128Val (1730 - 1) + 1) / 2 = 367569 := by decide +kernel
  have hL1 : (eps128Val 1730 + 1) / 2 = 370452 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5799607921008735251384619) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2883) (by decide +kernel) (by decide +kernel) seg_1730_0 ?_
  change runQuadMassHi28 16 131072 1 370452 370452 5799607921008735251384619 = 5799607921008735251384619
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1731_0 : evalQuadMassHi28Seg 16 370452 2905 = 5391517061972350434260812 := by decide +kernel
private theorem bin_1731_ok : certInv128FromL 1731 ((eps128Val (1731 - 1) + 1) / 2) ((eps128Val 1731 + 1) / 2) = 539151706197236 := by
  have hL0 : (eps128Val (1731 - 1) + 1) / 2 = 370452 := by decide +kernel
  have hL1 : (eps128Val 1731 + 1) / 2 = 373357 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5391517061972350434260812) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2905) (by decide +kernel) (by decide +kernel) seg_1731_0 ?_
  change runQuadMassHi28 16 131072 1 373357 373357 5391517061972350434260812 = 5391517061972350434260812
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1732_0 : evalQuadMassHi28Seg 16 373357 2928 = 5855956815885322618648390 := by decide +kernel
private theorem bin_1732_ok : certInv128FromL 1732 ((eps128Val (1732 - 1) + 1) / 2) ((eps128Val 1732 + 1) / 2) = 585595681588533 := by
  have hL0 : (eps128Val (1732 - 1) + 1) / 2 = 373357 := by decide +kernel
  have hL1 : (eps128Val 1732 + 1) / 2 = 376285 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5855956815885322618648390) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2928) (by decide +kernel) (by decide +kernel) seg_1732_0 ?_
  change runQuadMassHi28 16 131072 1 376285 376285 5855956815885322618648390 = 5855956815885322618648390
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1733_0 : evalQuadMassHi28Seg 16 376285 2952 = 5638815722236152664842418 := by decide +kernel
private theorem bin_1733_ok : certInv128FromL 1733 ((eps128Val (1733 - 1) + 1) / 2) ((eps128Val 1733 + 1) / 2) = 563881572223616 := by
  have hL0 : (eps128Val (1733 - 1) + 1) / 2 = 376285 := by decide +kernel
  have hL1 : (eps128Val 1733 + 1) / 2 = 379237 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5638815722236152664842418) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2952) (by decide +kernel) (by decide +kernel) seg_1733_0 ?_
  change runQuadMassHi28 16 131072 1 379237 379237 5638815722236152664842418 = 5638815722236152664842418
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1734_0 : evalQuadMassHi28Seg 16 379237 2974 = 5962580106394125418067904 := by decide +kernel
private theorem bin_1734_ok : certInv128FromL 1734 ((eps128Val (1734 - 1) + 1) / 2) ((eps128Val 1734 + 1) / 2) = 596258010639413 := by
  have hL0 : (eps128Val (1734 - 1) + 1) / 2 = 379237 := by decide +kernel
  have hL1 : (eps128Val 1734 + 1) / 2 = 382211 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5962580106394125418067904) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2974) (by decide +kernel) (by decide +kernel) seg_1734_0 ?_
  change runQuadMassHi28 16 131072 1 382211 382211 5962580106394125418067904 = 5962580106394125418067904
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1735_0 : evalQuadMassHi28Seg 16 382211 2998 = 5890112726848518475783750 := by decide +kernel
private theorem bin_1735_ok : certInv128FromL 1735 ((eps128Val (1735 - 1) + 1) / 2) ((eps128Val 1735 + 1) / 2) = 589011272684852 := by
  have hL0 : (eps128Val (1735 - 1) + 1) / 2 = 382211 := by decide +kernel
  have hL1 : (eps128Val 1735 + 1) / 2 = 385209 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5890112726848518475783750) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 2998) (by decide +kernel) (by decide +kernel) seg_1735_0 ?_
  change runQuadMassHi28 16 131072 1 385209 385209 5890112726848518475783750 = 5890112726848518475783750
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1736_0 : evalQuadMassHi28Seg 16 385209 3021 = 5650581776193060319217856 := by decide +kernel
private theorem bin_1736_ok : certInv128FromL 1736 ((eps128Val (1736 - 1) + 1) / 2) ((eps128Val 1736 + 1) / 2) = 565058177619307 := by
  have hL0 : (eps128Val (1736 - 1) + 1) / 2 = 385209 := by decide +kernel
  have hL1 : (eps128Val 1736 + 1) / 2 = 388230 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5650581776193060319217856) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3021) (by decide +kernel) (by decide +kernel) seg_1736_0 ?_
  change runQuadMassHi28 16 131072 1 388230 388230 5650581776193060319217856 = 5650581776193060319217856
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1737_0 : evalQuadMassHi28Seg 16 388230 3045 = 5913840117527150625562020 := by decide +kernel
private theorem bin_1737_ok : certInv128FromL 1737 ((eps128Val (1737 - 1) + 1) / 2) ((eps128Val 1737 + 1) / 2) = 591384011752716 := by
  have hL0 : (eps128Val (1737 - 1) + 1) / 2 = 388230 := by decide +kernel
  have hL1 : (eps128Val 1737 + 1) / 2 = 391275 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5913840117527150625562020) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3045) (by decide +kernel) (by decide +kernel) seg_1737_0 ?_
  change runQuadMassHi28 16 131072 1 391275 391275 5913840117527150625562020 = 5913840117527150625562020
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1738_0 : evalQuadMassHi28Seg 16 391275 3069 = 5753029070120342191712909 := by decide +kernel
private theorem bin_1738_ok : certInv128FromL 1738 ((eps128Val (1738 - 1) + 1) / 2) ((eps128Val 1738 + 1) / 2) = 575302907012035 := by
  have hL0 : (eps128Val (1738 - 1) + 1) / 2 = 391275 := by decide +kernel
  have hL1 : (eps128Val 1738 + 1) / 2 = 394344 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5753029070120342191712909) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3069) (by decide +kernel) (by decide +kernel) seg_1738_0 ?_
  change runQuadMassHi28 16 131072 1 394344 394344 5753029070120342191712909 = 5753029070120342191712909
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1739_0 : evalQuadMassHi28Seg 16 394344 3092 = 5771716700091202383807961 := by decide +kernel
private theorem bin_1739_ok : certInv128FromL 1739 ((eps128Val (1739 - 1) + 1) / 2) ((eps128Val 1739 + 1) / 2) = 577171670009121 := by
  have hL0 : (eps128Val (1739 - 1) + 1) / 2 = 394344 := by decide +kernel
  have hL1 : (eps128Val 1739 + 1) / 2 = 397436 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5771716700091202383807961) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3092) (by decide +kernel) (by decide +kernel) seg_1739_0 ?_
  change runQuadMassHi28 16 131072 1 397436 397436 5771716700091202383807961 = 5771716700091202383807961
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1740_0 : evalQuadMassHi28Seg 16 397436 3118 = 5939732573588616579513786 := by decide +kernel
private theorem bin_1740_ok : certInv128FromL 1740 ((eps128Val (1740 - 1) + 1) / 2) ((eps128Val 1740 + 1) / 2) = 593973257358862 := by
  have hL0 : (eps128Val (1740 - 1) + 1) / 2 = 397436 := by decide +kernel
  have hL1 : (eps128Val 1740 + 1) / 2 = 400554 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5939732573588616579513786) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3118) (by decide +kernel) (by decide +kernel) seg_1740_0 ?_
  change runQuadMassHi28 16 131072 1 400554 400554 5939732573588616579513786 = 5939732573588616579513786
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1741_0 : evalQuadMassHi28Seg 16 400554 3141 = 5557697567954853451219157 := by decide +kernel
private theorem bin_1741_ok : certInv128FromL 1741 ((eps128Val (1741 - 1) + 1) / 2) ((eps128Val 1741 + 1) / 2) = 555769756795486 := by
  have hL0 : (eps128Val (1741 - 1) + 1) / 2 = 400554 := by decide +kernel
  have hL1 : (eps128Val 1741 + 1) / 2 = 403695 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5557697567954853451219157) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3141) (by decide +kernel) (by decide +kernel) seg_1741_0 ?_
  change runQuadMassHi28 16 131072 1 403695 403695 5557697567954853451219157 = 5557697567954853451219157
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1742_0 : evalQuadMassHi28Seg 16 403695 3166 = 5724485511357404524600706 := by decide +kernel
private theorem bin_1742_ok : certInv128FromL 1742 ((eps128Val (1742 - 1) + 1) / 2) ((eps128Val 1742 + 1) / 2) = 572448551135741 := by
  have hL0 : (eps128Val (1742 - 1) + 1) / 2 = 403695 := by decide +kernel
  have hL1 : (eps128Val 1742 + 1) / 2 = 406861 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5724485511357404524600706) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3166) (by decide +kernel) (by decide +kernel) seg_1742_0 ?_
  change runQuadMassHi28 16 131072 1 406861 406861 5724485511357404524600706 = 5724485511357404524600706
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1743_0 : evalQuadMassHi28Seg 16 406861 3191 = 5679913256006508333275488 := by decide +kernel
private theorem bin_1743_ok : certInv128FromL 1743 ((eps128Val (1743 - 1) + 1) / 2) ((eps128Val 1743 + 1) / 2) = 567991325600651 := by
  have hL0 : (eps128Val (1743 - 1) + 1) / 2 = 406861 := by decide +kernel
  have hL1 : (eps128Val 1743 + 1) / 2 = 410052 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5679913256006508333275488) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3191) (by decide +kernel) (by decide +kernel) seg_1743_0 ?_
  change runQuadMassHi28 16 131072 1 410052 410052 5679913256006508333275488 = 5679913256006508333275488
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1744_0 : evalQuadMassHi28Seg 16 410052 3217 = 5988139553601571032039450 := by decide +kernel
private theorem bin_1744_ok : certInv128FromL 1744 ((eps128Val (1744 - 1) + 1) / 2) ((eps128Val 1744 + 1) / 2) = 598813955360158 := by
  have hL0 : (eps128Val (1744 - 1) + 1) / 2 = 410052 := by decide +kernel
  have hL1 : (eps128Val 1744 + 1) / 2 = 413269 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5988139553601571032039450) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3217) (by decide +kernel) (by decide +kernel) seg_1744_0 ?_
  change runQuadMassHi28 16 131072 1 413269 413269 5988139553601571032039450 = 5988139553601571032039450
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1745_0 : evalQuadMassHi28Seg 16 413269 3241 = 5844400017845912738589996 := by decide +kernel
private theorem bin_1745_ok : certInv128FromL 1745 ((eps128Val (1745 - 1) + 1) / 2) ((eps128Val 1745 + 1) / 2) = 584440001784592 := by
  have hL0 : (eps128Val (1745 - 1) + 1) / 2 = 413269 := by decide +kernel
  have hL1 : (eps128Val 1745 + 1) / 2 = 416510 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5844400017845912738589996) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3241) (by decide +kernel) (by decide +kernel) seg_1745_0 ?_
  change runQuadMassHi28 16 131072 1 416510 416510 5844400017845912738589996 = 5844400017845912738589996
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1746_0 : evalQuadMassHi28Seg 16 416510 3267 = 5464385239136384123677119 := by decide +kernel
private theorem bin_1746_ok : certInv128FromL 1746 ((eps128Val (1746 - 1) + 1) / 2) ((eps128Val 1746 + 1) / 2) = 546438523913639 := by
  have hL0 : (eps128Val (1746 - 1) + 1) / 2 = 416510 := by decide +kernel
  have hL1 : (eps128Val 1746 + 1) / 2 = 419777 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5464385239136384123677119) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3267) (by decide +kernel) (by decide +kernel) seg_1746_0 ?_
  change runQuadMassHi28 16 131072 1 419777 419777 5464385239136384123677119 = 5464385239136384123677119
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1747_0 : evalQuadMassHi28Seg 16 419777 3292 = 5671551964947764925561280 := by decide +kernel
private theorem bin_1747_ok : certInv128FromL 1747 ((eps128Val (1747 - 1) + 1) / 2) ((eps128Val 1747 + 1) / 2) = 567155196494777 := by
  have hL0 : (eps128Val (1747 - 1) + 1) / 2 = 419777 := by decide +kernel
  have hL1 : (eps128Val 1747 + 1) / 2 = 423069 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5671551964947764925561280) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3292) (by decide +kernel) (by decide +kernel) seg_1747_0 ?_
  change runQuadMassHi28 16 131072 1 423069 423069 5671551964947764925561280 = 5671551964947764925561280
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1748_0 : evalQuadMassHi28Seg 16 423069 3318 = 5709733174141776886693550 := by decide +kernel
private theorem bin_1748_ok : certInv128FromL 1748 ((eps128Val (1748 - 1) + 1) / 2) ((eps128Val 1748 + 1) / 2) = 570973317414178 := by
  have hL0 : (eps128Val (1748 - 1) + 1) / 2 = 423069 := by decide +kernel
  have hL1 : (eps128Val 1748 + 1) / 2 = 426387 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5709733174141776886693550) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3318) (by decide +kernel) (by decide +kernel) seg_1748_0 ?_
  change runQuadMassHi28 16 131072 1 426387 426387 5709733174141776886693550 = 5709733174141776886693550
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1749_0 : evalQuadMassHi28Seg 16 426387 3344 = 5653352221707805100951589 := by decide +kernel
private theorem bin_1749_ok : certInv128FromL 1749 ((eps128Val (1749 - 1) + 1) / 2) ((eps128Val 1749 + 1) / 2) = 565335222170781 := by
  have hL0 : (eps128Val (1749 - 1) + 1) / 2 = 426387 := by decide +kernel
  have hL1 : (eps128Val 1749 + 1) / 2 = 429731 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5653352221707805100951589) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3344) (by decide +kernel) (by decide +kernel) seg_1749_0 ?_
  change runQuadMassHi28 16 131072 1 429731 429731 5653352221707805100951589 = 5653352221707805100951589
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1750_0 : evalQuadMassHi28Seg 16 429731 3371 = 5910612551289955823148106 := by decide +kernel
private theorem bin_1750_ok : certInv128FromL 1750 ((eps128Val (1750 - 1) + 1) / 2) ((eps128Val 1750 + 1) / 2) = 591061255128996 := by
  have hL0 : (eps128Val (1750 - 1) + 1) / 2 = 429731 := by decide +kernel
  have hL1 : (eps128Val 1750 + 1) / 2 = 433102 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5910612551289955823148106) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3371) (by decide +kernel) (by decide +kernel) seg_1750_0 ?_
  change runQuadMassHi28 16 131072 1 433102 433102 5910612551289955823148106 = 5910612551289955823148106
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1751_0 : evalQuadMassHi28Seg 16 433102 3397 = 5681024647670277458871901 := by decide +kernel
private theorem bin_1751_ok : certInv128FromL 1751 ((eps128Val (1751 - 1) + 1) / 2) ((eps128Val 1751 + 1) / 2) = 568102464767028 := by
  have hL0 : (eps128Val (1751 - 1) + 1) / 2 = 433102 := by decide +kernel
  have hL1 : (eps128Val 1751 + 1) / 2 = 436499 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5681024647670277458871901) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3397) (by decide +kernel) (by decide +kernel) seg_1751_0 ?_
  change runQuadMassHi28 16 131072 1 436499 436499 5681024647670277458871901 = 5681024647670277458871901
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1752_0 : evalQuadMassHi28Seg 16 436499 3423 = 5773259789953215687760198 := by decide +kernel
private theorem bin_1752_ok : certInv128FromL 1752 ((eps128Val (1752 - 1) + 1) / 2) ((eps128Val 1752 + 1) / 2) = 577325978995322 := by
  have hL0 : (eps128Val (1752 - 1) + 1) / 2 = 436499 := by decide +kernel
  have hL1 : (eps128Val 1752 + 1) / 2 = 439922 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5773259789953215687760198) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3423) (by decide +kernel) (by decide +kernel) seg_1752_0 ?_
  change runQuadMassHi28 16 131072 1 439922 439922 5773259789953215687760198 = 5773259789953215687760198
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1753_0 : evalQuadMassHi28Seg 16 439922 3450 = 5717341757085372853765529 := by decide +kernel
private theorem bin_1753_ok : certInv128FromL 1753 ((eps128Val (1753 - 1) + 1) / 2) ((eps128Val 1753 + 1) / 2) = 571734175708538 := by
  have hL0 : (eps128Val (1753 - 1) + 1) / 2 = 439922 := by decide +kernel
  have hL1 : (eps128Val 1753 + 1) / 2 = 443372 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5717341757085372853765529) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3450) (by decide +kernel) (by decide +kernel) seg_1753_0 ?_
  change runQuadMassHi28 16 131072 1 443372 443372 5717341757085372853765529 = 5717341757085372853765529
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1754_0 : evalQuadMassHi28Seg 16 443372 3478 = 5684013360417118136547598 := by decide +kernel
private theorem bin_1754_ok : certInv128FromL 1754 ((eps128Val (1754 - 1) + 1) / 2) ((eps128Val 1754 + 1) / 2) = 568401336041712 := by
  have hL0 : (eps128Val (1754 - 1) + 1) / 2 = 443372 := by decide +kernel
  have hL1 : (eps128Val 1754 + 1) / 2 = 446850 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5684013360417118136547598) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3478) (by decide +kernel) (by decide +kernel) seg_1754_0 ?_
  change runQuadMassHi28 16 131072 1 446850 446850 5684013360417118136547598 = 5684013360417118136547598
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1755_0 : evalQuadMassHi28Seg 16 446850 3504 = 5606696403590850308222935 := by decide +kernel
private theorem bin_1755_ok : certInv128FromL 1755 ((eps128Val (1755 - 1) + 1) / 2) ((eps128Val 1755 + 1) / 2) = 560669640359086 := by
  have hL0 : (eps128Val (1755 - 1) + 1) / 2 = 446850 := by decide +kernel
  have hL1 : (eps128Val 1755 + 1) / 2 = 450354 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5606696403590850308222935) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3504) (by decide +kernel) (by decide +kernel) seg_1755_0 ?_
  change runQuadMassHi28 16 131072 1 450354 450354 5606696403590850308222935 = 5606696403590850308222935
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1756_0 : evalQuadMassHi28Seg 16 450354 3533 = 5761174637181139129590182 := by decide +kernel
private theorem bin_1756_ok : certInv128FromL 1756 ((eps128Val (1756 - 1) + 1) / 2) ((eps128Val 1756 + 1) / 2) = 576117463718114 := by
  have hL0 : (eps128Val (1756 - 1) + 1) / 2 = 450354 := by decide +kernel
  have hL1 : (eps128Val 1756 + 1) / 2 = 453887 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5761174637181139129590182) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3533) (by decide +kernel) (by decide +kernel) seg_1756_0 ?_
  change runQuadMassHi28 16 131072 1 453887 453887 5761174637181139129590182 = 5761174637181139129590182
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1757_0 : evalQuadMassHi28Seg 16 453887 3560 = 5640819152696155817791392 := by decide +kernel
private theorem bin_1757_ok : certInv128FromL 1757 ((eps128Val (1757 - 1) + 1) / 2) ((eps128Val 1757 + 1) / 2) = 564081915269616 := by
  have hL0 : (eps128Val (1757 - 1) + 1) / 2 = 453887 := by decide +kernel
  have hL1 : (eps128Val 1757 + 1) / 2 = 457447 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5640819152696155817791392) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3560) (by decide +kernel) (by decide +kernel) seg_1757_0 ?_
  change runQuadMassHi28 16 131072 1 457447 457447 5640819152696155817791392 = 5640819152696155817791392
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1758_0 : evalQuadMassHi28Seg 16 457447 3587 = 5694089991281183811772853 := by decide +kernel
private theorem bin_1758_ok : certInv128FromL 1758 ((eps128Val (1758 - 1) + 1) / 2) ((eps128Val 1758 + 1) / 2) = 569408999128119 := by
  have hL0 : (eps128Val (1758 - 1) + 1) / 2 = 457447 := by decide +kernel
  have hL1 : (eps128Val 1758 + 1) / 2 = 461034 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5694089991281183811772853) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3587) (by decide +kernel) (by decide +kernel) seg_1758_0 ?_
  change runQuadMassHi28 16 131072 1 461034 461034 5694089991281183811772853 = 5694089991281183811772853
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1759_0 : evalQuadMassHi28Seg 16 461034 3616 = 5790672719097482737910961 := by decide +kernel
private theorem bin_1759_ok : certInv128FromL 1759 ((eps128Val (1759 - 1) + 1) / 2) ((eps128Val 1759 + 1) / 2) = 579067271909749 := by
  have hL0 : (eps128Val (1759 - 1) + 1) / 2 = 461034 := by decide +kernel
  have hL1 : (eps128Val 1759 + 1) / 2 = 464650 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5790672719097482737910961) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3616) (by decide +kernel) (by decide +kernel) seg_1759_0 ?_
  change runQuadMassHi28 16 131072 1 464650 464650 5790672719097482737910961 = 5790672719097482737910961
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1760_0 : evalQuadMassHi28Seg 16 464650 3645 = 5638031958552704590112687 := by decide +kernel
private theorem bin_1760_ok : certInv128FromL 1760 ((eps128Val (1760 - 1) + 1) / 2) ((eps128Val 1760 + 1) / 2) = 563803195855271 := by
  have hL0 : (eps128Val (1760 - 1) + 1) / 2 = 464650 := by decide +kernel
  have hL1 : (eps128Val 1760 + 1) / 2 = 468295 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5638031958552704590112687) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3645) (by decide +kernel) (by decide +kernel) seg_1760_0 ?_
  change runQuadMassHi28 16 131072 1 468295 468295 5638031958552704590112687 = 5638031958552704590112687
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1761_0 : evalQuadMassHi28Seg 16 468295 3672 = 5732054579898228777768454 := by decide +kernel
private theorem bin_1761_ok : certInv128FromL 1761 ((eps128Val (1761 - 1) + 1) / 2) ((eps128Val 1761 + 1) / 2) = 573205457989823 := by
  have hL0 : (eps128Val (1761 - 1) + 1) / 2 = 468295 := by decide +kernel
  have hL1 : (eps128Val 1761 + 1) / 2 = 471967 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5732054579898228777768454) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3672) (by decide +kernel) (by decide +kernel) seg_1761_0 ?_
  change runQuadMassHi28 16 131072 1 471967 471967 5732054579898228777768454 = 5732054579898228777768454
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1762_0 : evalQuadMassHi28Seg 16 471967 3702 = 5507983123764955550852039 := by decide +kernel
private theorem bin_1762_ok : certInv128FromL 1762 ((eps128Val (1762 - 1) + 1) / 2) ((eps128Val 1762 + 1) / 2) = 550798312376496 := by
  have hL0 : (eps128Val (1762 - 1) + 1) / 2 = 471967 := by decide +kernel
  have hL1 : (eps128Val 1762 + 1) / 2 = 475669 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5507983123764955550852039) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3702) (by decide +kernel) (by decide +kernel) seg_1762_0 ?_
  change runQuadMassHi28 16 131072 1 475669 475669 5507983123764955550852039 = 5507983123764955550852039
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1763_0 : evalQuadMassHi28Seg 16 475669 3731 = 5486674285179243821529664 := by decide +kernel
private theorem bin_1763_ok : certInv128FromL 1763 ((eps128Val (1763 - 1) + 1) / 2) ((eps128Val 1763 + 1) / 2) = 548667428517925 := by
  have hL0 : (eps128Val (1763 - 1) + 1) / 2 = 475669 := by decide +kernel
  have hL1 : (eps128Val 1763 + 1) / 2 = 479400 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5486674285179243821529664) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3731) (by decide +kernel) (by decide +kernel) seg_1763_0 ?_
  change runQuadMassHi28 16 131072 1 479400 479400 5486674285179243821529664 = 5486674285179243821529664
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1764_0 : evalQuadMassHi28Seg 16 479400 3760 = 5755586896108818699069607 := by decide +kernel
private theorem bin_1764_ok : certInv128FromL 1764 ((eps128Val (1764 - 1) + 1) / 2) ((eps128Val 1764 + 1) / 2) = 575558689610882 := by
  have hL0 : (eps128Val (1764 - 1) + 1) / 2 = 479400 := by decide +kernel
  have hL1 : (eps128Val 1764 + 1) / 2 = 483160 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5755586896108818699069607) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3760) (by decide +kernel) (by decide +kernel) seg_1764_0 ?_
  change runQuadMassHi28 16 131072 1 483160 483160 5755586896108818699069607 = 5755586896108818699069607
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1765_0 : evalQuadMassHi28Seg 16 483160 3789 = 5690082493437011221524947 := by decide +kernel
private theorem bin_1765_ok : certInv128FromL 1765 ((eps128Val (1765 - 1) + 1) / 2) ((eps128Val 1765 + 1) / 2) = 569008249343702 := by
  have hL0 : (eps128Val (1765 - 1) + 1) / 2 = 483160 := by decide +kernel
  have hL1 : (eps128Val 1765 + 1) / 2 = 486949 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5690082493437011221524947) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3789) (by decide +kernel) (by decide +kernel) seg_1765_0 ?_
  change runQuadMassHi28 16 131072 1 486949 486949 5690082493437011221524947 = 5690082493437011221524947
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1766_0 : evalQuadMassHi28Seg 16 486949 3820 = 5523311724815852412343113 := by decide +kernel
private theorem bin_1766_ok : certInv128FromL 1766 ((eps128Val (1766 - 1) + 1) / 2) ((eps128Val 1766 + 1) / 2) = 552331172481586 := by
  have hL0 : (eps128Val (1766 - 1) + 1) / 2 = 486949 := by decide +kernel
  have hL1 : (eps128Val 1766 + 1) / 2 = 490769 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5523311724815852412343113) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3820) (by decide +kernel) (by decide +kernel) seg_1766_0 ?_
  change runQuadMassHi28 16 131072 1 490769 490769 5523311724815852412343113 = 5523311724815852412343113
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1767_0 : evalQuadMassHi28Seg 16 490769 3849 = 5460028544888072677447472 := by decide +kernel
private theorem bin_1767_ok : certInv128FromL 1767 ((eps128Val (1767 - 1) + 1) / 2) ((eps128Val 1767 + 1) / 2) = 546002854488808 := by
  have hL0 : (eps128Val (1767 - 1) + 1) / 2 = 490769 := by decide +kernel
  have hL1 : (eps128Val 1767 + 1) / 2 = 494618 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5460028544888072677447472) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3849) (by decide +kernel) (by decide +kernel) seg_1767_0 ?_
  change runQuadMassHi28 16 131072 1 494618 494618 5460028544888072677447472 = 5460028544888072677447472
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1768_0 : evalQuadMassHi28Seg 16 494618 3879 = 5639165309543442254714260 := by decide +kernel
private theorem bin_1768_ok : certInv128FromL 1768 ((eps128Val (1768 - 1) + 1) / 2) ((eps128Val 1768 + 1) / 2) = 563916530954345 := by
  have hL0 : (eps128Val (1768 - 1) + 1) / 2 = 494618 := by decide +kernel
  have hL1 : (eps128Val 1768 + 1) / 2 = 498497 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5639165309543442254714260) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3879) (by decide +kernel) (by decide +kernel) seg_1768_0 ?_
  change runQuadMassHi28 16 131072 1 498497 498497 5639165309543442254714260 = 5639165309543442254714260
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1769_0 : evalQuadMassHi28Seg 16 498497 3910 = 5815091554567903692206542 := by decide +kernel
private theorem bin_1769_ok : certInv128FromL 1769 ((eps128Val (1769 - 1) + 1) / 2) ((eps128Val 1769 + 1) / 2) = 581509155456791 := by
  have hL0 : (eps128Val (1769 - 1) + 1) / 2 = 498497 := by decide +kernel
  have hL1 : (eps128Val 1769 + 1) / 2 = 502407 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5815091554567903692206542) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3910) (by decide +kernel) (by decide +kernel) seg_1769_0 ?_
  change runQuadMassHi28 16 131072 1 502407 502407 5815091554567903692206542 = 5815091554567903692206542
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1770_0 : evalQuadMassHi28Seg 16 502407 3940 = 5858580978628338829725974 := by decide +kernel
private theorem bin_1770_ok : certInv128FromL 1770 ((eps128Val (1770 - 1) + 1) / 2) ((eps128Val 1770 + 1) / 2) = 585858097862834 := by
  have hL0 : (eps128Val (1770 - 1) + 1) / 2 = 502407 := by decide +kernel
  have hL1 : (eps128Val 1770 + 1) / 2 = 506347 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5858580978628338829725974) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3940) (by decide +kernel) (by decide +kernel) seg_1770_0 ?_
  change runQuadMassHi28 16 131072 1 506347 506347 5858580978628338829725974 = 5858580978628338829725974
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1771_0 : evalQuadMassHi28Seg 16 506347 3971 = 5596478847462818601578386 := by decide +kernel
private theorem bin_1771_ok : certInv128FromL 1771 ((eps128Val (1771 - 1) + 1) / 2) ((eps128Val 1771 + 1) / 2) = 559647884746282 := by
  have hL0 : (eps128Val (1771 - 1) + 1) / 2 = 506347 := by decide +kernel
  have hL1 : (eps128Val 1771 + 1) / 2 = 510318 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5596478847462818601578386) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 3971) (by decide +kernel) (by decide +kernel) seg_1771_0 ?_
  change runQuadMassHi28 16 131072 1 510318 510318 5596478847462818601578386 = 5596478847462818601578386
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1772_0 : evalQuadMassHi28Seg 16 510318 4003 = 5699879266140208193231265 := by decide +kernel
private theorem bin_1772_ok : certInv128FromL 1772 ((eps128Val (1772 - 1) + 1) / 2) ((eps128Val 1772 + 1) / 2) = 569987926614021 := by
  have hL0 : (eps128Val (1772 - 1) + 1) / 2 = 510318 := by decide +kernel
  have hL1 : (eps128Val 1772 + 1) / 2 = 514321 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5699879266140208193231265) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 4003) (by decide +kernel) (by decide +kernel) seg_1772_0 ?_
  change runQuadMassHi28 16 131072 1 514321 514321 5699879266140208193231265 = 5699879266140208193231265
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1773_0 : evalQuadMassHi28Seg 16 514321 4034 = 5606690580909982370704275 := by decide +kernel
private theorem bin_1773_ok : certInv128FromL 1773 ((eps128Val (1773 - 1) + 1) / 2) ((eps128Val 1773 + 1) / 2) = 560669058090999 := by
  have hL0 : (eps128Val (1773 - 1) + 1) / 2 = 514321 := by decide +kernel
  have hL1 : (eps128Val 1773 + 1) / 2 = 518355 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5606690580909982370704275) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 4034) (by decide +kernel) (by decide +kernel) seg_1773_0 ?_
  change runQuadMassHi28 16 131072 1 518355 518355 5606690580909982370704275 = 5606690580909982370704275
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1774_0 : evalQuadMassHi28Seg 16 518355 4065 = 5601174838264421381921236 := by decide +kernel
private theorem bin_1774_ok : certInv128FromL 1774 ((eps128Val (1774 - 1) + 1) / 2) ((eps128Val 1774 + 1) / 2) = 560117483826443 := by
  have hL0 : (eps128Val (1774 - 1) + 1) / 2 = 518355 := by decide +kernel
  have hL1 : (eps128Val 1774 + 1) / 2 = 522420 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5601174838264421381921236) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 4065) (by decide +kernel) (by decide +kernel) seg_1774_0 ?_
  change runQuadMassHi28 16 131072 1 522420 522420 5601174838264421381921236 = 5601174838264421381921236
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1775_0 : evalQuadMassHi28Seg 16 522420 4098 = 5472375893605360967155218 := by decide +kernel
private theorem bin_1775_ok : certInv128FromL 1775 ((eps128Val (1775 - 1) + 1) / 2) ((eps128Val 1775 + 1) / 2) = 547237589360537 := by
  have hL0 : (eps128Val (1775 - 1) + 1) / 2 = 522420 := by decide +kernel
  have hL1 : (eps128Val 1775 + 1) / 2 = 526518 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5472375893605360967155218) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 4098) (by decide +kernel) (by decide +kernel) seg_1775_0 ?_
  change runQuadMassHi28 16 131072 1 526518 526518 5472375893605360967155218 = 5472375893605360967155218
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1776_0 : evalQuadMassHi28Seg 16 526518 4129 = 5514874751059155124079201 := by decide +kernel
private theorem bin_1776_ok : certInv128FromL 1776 ((eps128Val (1776 - 1) + 1) / 2) ((eps128Val 1776 + 1) / 2) = 551487475105916 := by
  have hL0 : (eps128Val (1776 - 1) + 1) / 2 = 526518 := by decide +kernel
  have hL1 : (eps128Val 1776 + 1) / 2 = 530647 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5514874751059155124079201) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 4129) (by decide +kernel) (by decide +kernel) seg_1776_0 ?_
  change runQuadMassHi28 16 131072 1 530647 530647 5514874751059155124079201 = 5514874751059155124079201
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1777_0 : evalQuadMassHi28Seg 16 530647 4162 = 5640438064208685466738570 := by decide +kernel
private theorem bin_1777_ok : certInv128FromL 1777 ((eps128Val (1777 - 1) + 1) / 2) ((eps128Val 1777 + 1) / 2) = 564043806420869 := by
  have hL0 : (eps128Val (1777 - 1) + 1) / 2 = 530647 := by decide +kernel
  have hL1 : (eps128Val 1777 + 1) / 2 = 534809 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5640438064208685466738570) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 4162) (by decide +kernel) (by decide +kernel) seg_1777_0 ?_
  change runQuadMassHi28 16 131072 1 534809 534809 5640438064208685466738570 = 5640438064208685466738570
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1778_0 : evalQuadMassHi28Seg 16 534809 4195 = 5606236550161855212918102 := by decide +kernel
private theorem bin_1778_ok : certInv128FromL 1778 ((eps128Val (1778 - 1) + 1) / 2) ((eps128Val 1778 + 1) / 2) = 560623655016186 := by
  have hL0 : (eps128Val (1778 - 1) + 1) / 2 = 534809 := by decide +kernel
  have hL1 : (eps128Val 1778 + 1) / 2 = 539004 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5606236550161855212918102) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 4195) (by decide +kernel) (by decide +kernel) seg_1778_0 ?_
  change runQuadMassHi28 16 131072 1 539004 539004 5606236550161855212918102 = 5606236550161855212918102
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1779_0 : evalQuadMassHi28Seg 16 539004 4227 = 5682901504889236289750081 := by decide +kernel
private theorem bin_1779_ok : certInv128FromL 1779 ((eps128Val (1779 - 1) + 1) / 2) ((eps128Val 1779 + 1) / 2) = 568290150488924 := by
  have hL0 : (eps128Val (1779 - 1) + 1) / 2 = 539004 := by decide +kernel
  have hL1 : (eps128Val 1779 + 1) / 2 = 543231 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5682901504889236289750081) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 4227) (by decide +kernel) (by decide +kernel) seg_1779_0 ?_
  change runQuadMassHi28 16 131072 1 543231 543231 5682901504889236289750081 = 5682901504889236289750081
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1780_0 : evalQuadMassHi28Seg 16 543231 4261 = 5729358653515028080780815 := by decide +kernel
private theorem bin_1780_ok : certInv128FromL 1780 ((eps128Val (1780 - 1) + 1) / 2) ((eps128Val 1780 + 1) / 2) = 572935865351503 := by
  have hL0 : (eps128Val (1780 - 1) + 1) / 2 = 543231 := by decide +kernel
  have hL1 : (eps128Val 1780 + 1) / 2 = 547492 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5729358653515028080780815) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 4261) (by decide +kernel) (by decide +kernel) seg_1780_0 ?_
  change runQuadMassHi28 16 131072 1 547492 547492 5729358653515028080780815 = 5729358653515028080780815
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1781_0 : evalQuadMassHi28Seg 16 547492 4294 = 5548884155030779428044918 := by decide +kernel
private theorem bin_1781_ok : certInv128FromL 1781 ((eps128Val (1781 - 1) + 1) / 2) ((eps128Val 1781 + 1) / 2) = 554888415503078 := by
  have hL0 : (eps128Val (1781 - 1) + 1) / 2 = 547492 := by decide +kernel
  have hL1 : (eps128Val 1781 + 1) / 2 = 551786 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5548884155030779428044918) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 4294) (by decide +kernel) (by decide +kernel) seg_1781_0 ?_
  change runQuadMassHi28 16 131072 1 551786 551786 5548884155030779428044918 = 5548884155030779428044918
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1782_0 : evalQuadMassHi28Seg 16 551786 4328 = 5830772355162799681264383 := by decide +kernel
private theorem bin_1782_ok : certInv128FromL 1782 ((eps128Val (1782 - 1) + 1) / 2) ((eps128Val 1782 + 1) / 2) = 583077235516280 := by
  have hL0 : (eps128Val (1782 - 1) + 1) / 2 = 551786 := by decide +kernel
  have hL1 : (eps128Val 1782 + 1) / 2 = 556114 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5830772355162799681264383) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 4328) (by decide +kernel) (by decide +kernel) seg_1782_0 ?_
  change runQuadMassHi28 16 131072 1 556114 556114 5830772355162799681264383 = 5830772355162799681264383
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1783_0 : evalQuadMassHi28Seg 16 556114 4361 = 5588462413919444408307262 := by decide +kernel
private theorem bin_1783_ok : certInv128FromL 1783 ((eps128Val (1783 - 1) + 1) / 2) ((eps128Val 1783 + 1) / 2) = 558846241391945 := by
  have hL0 : (eps128Val (1783 - 1) + 1) / 2 = 556114 := by decide +kernel
  have hL1 : (eps128Val 1783 + 1) / 2 = 560475 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5588462413919444408307262) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 4361) (by decide +kernel) (by decide +kernel) seg_1783_0 ?_
  change runQuadMassHi28 16 131072 1 560475 560475 5588462413919444408307262 = 5588462413919444408307262
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1784_0 : evalQuadMassHi28Seg 16 560475 4396 = 5526680053447048864954189 := by decide +kernel
private theorem bin_1784_ok : certInv128FromL 1784 ((eps128Val (1784 - 1) + 1) / 2) ((eps128Val 1784 + 1) / 2) = 552668005344705 := by
  have hL0 : (eps128Val (1784 - 1) + 1) / 2 = 560475 := by decide +kernel
  have hL1 : (eps128Val 1784 + 1) / 2 = 564871 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5526680053447048864954189) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 4396) (by decide +kernel) (by decide +kernel) seg_1784_0 ?_
  change runQuadMassHi28 16 131072 1 564871 564871 5526680053447048864954189 = 5526680053447048864954189
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1785_0 : evalQuadMassHi28Seg 16 564871 4430 = 5590334937214455649712157 := by decide +kernel
private theorem bin_1785_ok : certInv128FromL 1785 ((eps128Val (1785 - 1) + 1) / 2) ((eps128Val 1785 + 1) / 2) = 559033493721446 := by
  have hL0 : (eps128Val (1785 - 1) + 1) / 2 = 564871 := by decide +kernel
  have hL1 : (eps128Val 1785 + 1) / 2 = 569301 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5590334937214455649712157) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 4430) (by decide +kernel) (by decide +kernel) seg_1785_0 ?_
  change runQuadMassHi28 16 131072 1 569301 569301 5590334937214455649712157 = 5590334937214455649712157
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1786_0 : evalQuadMassHi28Seg 16 569301 4466 = 5555142978550215837647997 := by decide +kernel
private theorem bin_1786_ok : certInv128FromL 1786 ((eps128Val (1786 - 1) + 1) / 2) ((eps128Val 1786 + 1) / 2) = 555514297855022 := by
  have hL0 : (eps128Val (1786 - 1) + 1) / 2 = 569301 := by decide +kernel
  have hL1 : (eps128Val 1786 + 1) / 2 = 573767 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5555142978550215837647997) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 4466) (by decide +kernel) (by decide +kernel) seg_1786_0 ?_
  change runQuadMassHi28 16 131072 1 573767 573767 5555142978550215837647997 = 5555142978550215837647997
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1787_0 : evalQuadMassHi28Seg 16 573767 4500 = 5581093800293397751084303 := by decide +kernel
private theorem bin_1787_ok : certInv128FromL 1787 ((eps128Val (1787 - 1) + 1) / 2) ((eps128Val 1787 + 1) / 2) = 558109380029340 := by
  have hL0 : (eps128Val (1787 - 1) + 1) / 2 = 573767 := by decide +kernel
  have hL1 : (eps128Val 1787 + 1) / 2 = 578267 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5581093800293397751084303) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 4500) (by decide +kernel) (by decide +kernel) seg_1787_0 ?_
  change runQuadMassHi28 16 131072 1 578267 578267 5581093800293397751084303 = 5581093800293397751084303
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1788_0 : evalQuadMassHi28Seg 16 578267 4535 = 5813594128332811785715034 := by decide +kernel
private theorem bin_1788_ok : certInv128FromL 1788 ((eps128Val (1788 - 1) + 1) / 2) ((eps128Val 1788 + 1) / 2) = 581359412833282 := by
  have hL0 : (eps128Val (1788 - 1) + 1) / 2 = 578267 := by decide +kernel
  have hL1 : (eps128Val 1788 + 1) / 2 = 582802 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5813594128332811785715034) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 4535) (by decide +kernel) (by decide +kernel) seg_1788_0 ?_
  change runQuadMassHi28 16 131072 1 582802 582802 5813594128332811785715034 = 5813594128332811785715034
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1789_0 : evalQuadMassHi28Seg 16 582802 4571 = 5537766989696627584711802 := by decide +kernel
private theorem bin_1789_ok : certInv128FromL 1789 ((eps128Val (1789 - 1) + 1) / 2) ((eps128Val 1789 + 1) / 2) = 553776698969663 := by
  have hL0 : (eps128Val (1789 - 1) + 1) / 2 = 582802 := by decide +kernel
  have hL1 : (eps128Val 1789 + 1) / 2 = 587373 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5537766989696627584711802) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 4571) (by decide +kernel) (by decide +kernel) seg_1789_0 ?_
  change runQuadMassHi28 16 131072 1 587373 587373 5537766989696627584711802 = 5537766989696627584711802
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1790_0 : evalQuadMassHi28Seg 16 587373 4607 = 5782842265746925738125235 := by decide +kernel
private theorem bin_1790_ok : certInv128FromL 1790 ((eps128Val (1790 - 1) + 1) / 2) ((eps128Val 1790 + 1) / 2) = 578284226574693 := by
  have hL0 : (eps128Val (1790 - 1) + 1) / 2 = 587373 := by decide +kernel
  have hL1 : (eps128Val 1790 + 1) / 2 = 591980 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5782842265746925738125235) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 4607) (by decide +kernel) (by decide +kernel) seg_1790_0 ?_
  change runQuadMassHi28 16 131072 1 591980 591980 5782842265746925738125235 = 5782842265746925738125235
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1791_0 : evalQuadMassHi28Seg 16 591980 4643 = 5687439620884417970055014 := by decide +kernel
private theorem bin_1791_ok : certInv128FromL 1791 ((eps128Val (1791 - 1) + 1) / 2) ((eps128Val 1791 + 1) / 2) = 568743962088442 := by
  have hL0 : (eps128Val (1791 - 1) + 1) / 2 = 591980 := by decide +kernel
  have hL1 : (eps128Val 1791 + 1) / 2 = 596623 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5687439620884417970055014) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 4643) (by decide +kernel) (by decide +kernel) seg_1791_0 ?_
  change runQuadMassHi28 16 131072 1 596623 596623 5687439620884417970055014 = 5687439620884417970055014
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1792_0 : evalQuadMassHi28Seg 16 596623 4679 = 5492883033725034776416470 := by decide +kernel
private theorem bin_1792_ok : certInv128FromL 1792 ((eps128Val (1792 - 1) + 1) / 2) ((eps128Val 1792 + 1) / 2) = 549288303372504 := by
  have hL0 : (eps128Val (1792 - 1) + 1) / 2 = 596623 := by decide +kernel
  have hL1 : (eps128Val 1792 + 1) / 2 = 601302 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5492883033725034776416470) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 4679) (by decide +kernel) (by decide +kernel) seg_1792_0 ?_
  change runQuadMassHi28 16 131072 1 601302 601302 5492883033725034776416470 = 5492883033725034776416470
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1793_0 : evalQuadMassHi28Seg 16 601302 4716 = 5391688126355502764368999 := by decide +kernel
private theorem bin_1793_ok : certInv128FromL 1793 ((eps128Val (1793 - 1) + 1) / 2) ((eps128Val 1793 + 1) / 2) = 539168812635551 := by
  have hL0 : (eps128Val (1793 - 1) + 1) / 2 = 601302 := by decide +kernel
  have hL1 : (eps128Val 1793 + 1) / 2 = 606018 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5391688126355502764368999) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 4716) (by decide +kernel) (by decide +kernel) seg_1793_0 ?_
  change runQuadMassHi28 16 131072 1 606018 606018 5391688126355502764368999 = 5391688126355502764368999
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1794_0 : evalQuadMassHi28Seg 16 606018 4753 = 5662742427438786078389878 := by decide +kernel
private theorem bin_1794_ok : certInv128FromL 1794 ((eps128Val (1794 - 1) + 1) / 2) ((eps128Val 1794 + 1) / 2) = 566274242743879 := by
  have hL0 : (eps128Val (1794 - 1) + 1) / 2 = 606018 := by decide +kernel
  have hL1 : (eps128Val 1794 + 1) / 2 = 610771 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5662742427438786078389878) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 4753) (by decide +kernel) (by decide +kernel) seg_1794_0 ?_
  change runQuadMassHi28 16 131072 1 610771 610771 5662742427438786078389878 = 5662742427438786078389878
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1795_0 : evalQuadMassHi28Seg 16 610771 4791 = 5455287902395544823528615 := by decide +kernel
private theorem bin_1795_ok : certInv128FromL 1795 ((eps128Val (1795 - 1) + 1) / 2) ((eps128Val 1795 + 1) / 2) = 545528790239555 := by
  have hL0 : (eps128Val (1795 - 1) + 1) / 2 = 610771 := by decide +kernel
  have hL1 : (eps128Val 1795 + 1) / 2 = 615562 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5455287902395544823528615) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 4791) (by decide +kernel) (by decide +kernel) seg_1795_0 ?_
  change runQuadMassHi28 16 131072 1 615562 615562 5455287902395544823528615 = 5455287902395544823528615
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1796_0 : evalQuadMassHi28Seg 16 615562 4828 = 5461207512350228818972057 := by decide +kernel
private theorem bin_1796_ok : certInv128FromL 1796 ((eps128Val (1796 - 1) + 1) / 2) ((eps128Val 1796 + 1) / 2) = 546120751235023 := by
  have hL0 : (eps128Val (1796 - 1) + 1) / 2 = 615562 := by decide +kernel
  have hL1 : (eps128Val 1796 + 1) / 2 = 620390 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5461207512350228818972057) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 4828) (by decide +kernel) (by decide +kernel) seg_1796_0 ?_
  change runQuadMassHi28 16 131072 1 620390 620390 5461207512350228818972057 = 5461207512350228818972057
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1797_0 : evalQuadMassHi28Seg 16 620390 4865 = 5659333305976984007268796 := by decide +kernel
private theorem bin_1797_ok : certInv128FromL 1797 ((eps128Val (1797 - 1) + 1) / 2) ((eps128Val 1797 + 1) / 2) = 565933330597699 := by
  have hL0 : (eps128Val (1797 - 1) + 1) / 2 = 620390 := by decide +kernel
  have hL1 : (eps128Val 1797 + 1) / 2 = 625255 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5659333305976984007268796) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 4865) (by decide +kernel) (by decide +kernel) seg_1797_0 ?_
  change runQuadMassHi28 16 131072 1 625255 625255 5659333305976984007268796 = 5659333305976984007268796
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1798_0 : evalQuadMassHi28Seg 16 625255 4904 = 5551552197352907905651562 := by decide +kernel
private theorem bin_1798_ok : certInv128FromL 1798 ((eps128Val (1798 - 1) + 1) / 2) ((eps128Val 1798 + 1) / 2) = 555155219735291 := by
  have hL0 : (eps128Val (1798 - 1) + 1) / 2 = 625255 := by decide +kernel
  have hL1 : (eps128Val 1798 + 1) / 2 = 630159 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5551552197352907905651562) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 4904) (by decide +kernel) (by decide +kernel) seg_1798_0 ?_
  change runQuadMassHi28 16 131072 1 630159 630159 5551552197352907905651562 = 5551552197352907905651562
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1799_0 : evalQuadMassHi28Seg 16 630159 4943 = 5643097606770592870448070 := by decide +kernel
private theorem bin_1799_ok : certInv128FromL 1799 ((eps128Val (1799 - 1) + 1) / 2) ((eps128Val 1799 + 1) / 2) = 564309760677060 := by
  have hL0 : (eps128Val (1799 - 1) + 1) / 2 = 630159 := by decide +kernel
  have hL1 : (eps128Val 1799 + 1) / 2 = 635102 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5643097606770592870448070) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 4943) (by decide +kernel) (by decide +kernel) seg_1799_0 ?_
  change runQuadMassHi28 16 131072 1 635102 635102 5643097606770592870448070 = 5643097606770592870448070
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1800_0 : evalQuadMassHi28Seg 16 635102 4981 = 5513119440358368765646655 := by decide +kernel
private theorem bin_1800_ok : certInv128FromL 1800 ((eps128Val (1800 - 1) + 1) / 2) ((eps128Val 1800 + 1) / 2) = 551311944035837 := by
  have hL0 : (eps128Val (1800 - 1) + 1) / 2 = 635102 := by decide +kernel
  have hL1 : (eps128Val 1800 + 1) / 2 = 640083 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5513119440358368765646655) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 4981) (by decide +kernel) (by decide +kernel) seg_1800_0 ?_
  change runQuadMassHi28 16 131072 1 640083 640083 5513119440358368765646655 = 5513119440358368765646655
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1801_0 : evalQuadMassHi28Seg 16 640083 5020 = 5664287875663159392985751 := by decide +kernel
private theorem bin_1801_ok : certInv128FromL 1801 ((eps128Val (1801 - 1) + 1) / 2) ((eps128Val 1801 + 1) / 2) = 566428787566316 := by
  have hL0 : (eps128Val (1801 - 1) + 1) / 2 = 640083 := by decide +kernel
  have hL1 : (eps128Val 1801 + 1) / 2 = 645103 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5664287875663159392985751) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 5020) (by decide +kernel) (by decide +kernel) seg_1801_0 ?_
  change runQuadMassHi28 16 131072 1 645103 645103 5664287875663159392985751 = 5664287875663159392985751
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1802_0 : evalQuadMassHi28Seg 16 645103 5060 = 5388609752647221004407825 := by decide +kernel
private theorem bin_1802_ok : certInv128FromL 1802 ((eps128Val (1802 - 1) + 1) / 2) ((eps128Val 1802 + 1) / 2) = 538860975264723 := by
  have hL0 : (eps128Val (1802 - 1) + 1) / 2 = 645103 := by decide +kernel
  have hL1 : (eps128Val 1802 + 1) / 2 = 650163 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5388609752647221004407825) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 5060) (by decide +kernel) (by decide +kernel) seg_1802_0 ?_
  change runQuadMassHi28 16 131072 1 650163 650163 5388609752647221004407825 = 5388609752647221004407825
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1803_0 : evalQuadMassHi28Seg 16 650163 5099 = 5553730699051537892508306 := by decide +kernel
private theorem bin_1803_ok : certInv128FromL 1803 ((eps128Val (1803 - 1) + 1) / 2) ((eps128Val 1803 + 1) / 2) = 555373069905154 := by
  have hL0 : (eps128Val (1803 - 1) + 1) / 2 = 650163 := by decide +kernel
  have hL1 : (eps128Val 1803 + 1) / 2 = 655262 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5553730699051537892508306) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 5099) (by decide +kernel) (by decide +kernel) seg_1803_0 ?_
  change runQuadMassHi28 16 131072 1 655262 655262 5553730699051537892508306 = 5553730699051537892508306
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1804_0 : evalQuadMassHi28Seg 16 655262 5139 = 5411929848237772733095633 := by decide +kernel
private theorem bin_1804_ok : certInv128FromL 1804 ((eps128Val (1804 - 1) + 1) / 2) ((eps128Val 1804 + 1) / 2) = 541192984823778 := by
  have hL0 : (eps128Val (1804 - 1) + 1) / 2 = 655262 := by decide +kernel
  have hL1 : (eps128Val 1804 + 1) / 2 = 660401 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5411929848237772733095633) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 5139) (by decide +kernel) (by decide +kernel) seg_1804_0 ?_
  change runQuadMassHi28 16 131072 1 660401 660401 5411929848237772733095633 = 5411929848237772733095633
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1805_0 : evalQuadMassHi28Seg 16 660401 5180 = 5574052377799362292000335 := by decide +kernel
private theorem bin_1805_ok : certInv128FromL 1805 ((eps128Val (1805 - 1) + 1) / 2) ((eps128Val 1805 + 1) / 2) = 557405237779937 := by
  have hL0 : (eps128Val (1805 - 1) + 1) / 2 = 660401 := by decide +kernel
  have hL1 : (eps128Val 1805 + 1) / 2 = 665581 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5574052377799362292000335) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 5180) (by decide +kernel) (by decide +kernel) seg_1805_0 ?_
  change runQuadMassHi28 16 131072 1 665581 665581 5574052377799362292000335 = 5574052377799362292000335
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1806_0 : evalQuadMassHi28Seg 16 665581 5220 = 5597151272168630591132758 := by decide +kernel
private theorem bin_1806_ok : certInv128FromL 1806 ((eps128Val (1806 - 1) + 1) / 2) ((eps128Val 1806 + 1) / 2) = 559715127216864 := by
  have hL0 : (eps128Val (1806 - 1) + 1) / 2 = 665581 := by decide +kernel
  have hL1 : (eps128Val 1806 + 1) / 2 = 670801 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5597151272168630591132758) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 5220) (by decide +kernel) (by decide +kernel) seg_1806_0 ?_
  change runQuadMassHi28 16 131072 1 670801 670801 5597151272168630591132758 = 5597151272168630591132758
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1807_0 : evalQuadMassHi28Seg 16 670801 5261 = 5435005375427996562412298 := by decide +kernel
private theorem bin_1807_ok : certInv128FromL 1807 ((eps128Val (1807 - 1) + 1) / 2) ((eps128Val 1807 + 1) / 2) = 543500537542800 := by
  have hL0 : (eps128Val (1807 - 1) + 1) / 2 = 670801 := by decide +kernel
  have hL1 : (eps128Val 1807 + 1) / 2 = 676062 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5435005375427996562412298) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 5261) (by decide +kernel) (by decide +kernel) seg_1807_0 ?_
  change runQuadMassHi28 16 131072 1 676062 676062 5435005375427996562412298 = 5435005375427996562412298
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1808_0 : evalQuadMassHi28Seg 16 676062 5303 = 5547247014320713569595452 := by decide +kernel
private theorem bin_1808_ok : certInv128FromL 1808 ((eps128Val (1808 - 1) + 1) / 2) ((eps128Val 1808 + 1) / 2) = 554724701432072 := by
  have hL0 : (eps128Val (1808 - 1) + 1) / 2 = 676062 := by decide +kernel
  have hL1 : (eps128Val 1808 + 1) / 2 = 681365 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5547247014320713569595452) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 5303) (by decide +kernel) (by decide +kernel) seg_1808_0 ?_
  change runQuadMassHi28 16 131072 1 681365 681365 5547247014320713569595452 = 5547247014320713569595452
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1809_0 : evalQuadMassHi28Seg 16 681365 5344 = 5482254538672236711743868 := by decide +kernel
private theorem bin_1809_ok : certInv128FromL 1809 ((eps128Val (1809 - 1) + 1) / 2) ((eps128Val 1809 + 1) / 2) = 548225453867224 := by
  have hL0 : (eps128Val (1809 - 1) + 1) / 2 = 681365 := by decide +kernel
  have hL1 : (eps128Val 1809 + 1) / 2 = 686709 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5482254538672236711743868) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 5344) (by decide +kernel) (by decide +kernel) seg_1809_0 ?_
  change runQuadMassHi28 16 131072 1 686709 686709 5482254538672236711743868 = 5482254538672236711743868
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1810_0 : evalQuadMassHi28Seg 16 686709 5386 = 5577647822085697266000114 := by decide +kernel
private theorem bin_1810_ok : certInv128FromL 1810 ((eps128Val (1810 - 1) + 1) / 2) ((eps128Val 1810 + 1) / 2) = 557764782208570 := by
  have hL0 : (eps128Val (1810 - 1) + 1) / 2 = 686709 := by decide +kernel
  have hL1 : (eps128Val 1810 + 1) / 2 = 692095 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5577647822085697266000114) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 5386) (by decide +kernel) (by decide +kernel) seg_1810_0 ?_
  change runQuadMassHi28 16 131072 1 692095 692095 5577647822085697266000114 = 5577647822085697266000114
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1811_0 : evalQuadMassHi28Seg 16 692095 5428 = 5505247013847507946523140 := by decide +kernel
private theorem bin_1811_ok : certInv128FromL 1811 ((eps128Val (1811 - 1) + 1) / 2) ((eps128Val 1811 + 1) / 2) = 550524701384751 := by
  have hL0 : (eps128Val (1811 - 1) + 1) / 2 = 692095 := by decide +kernel
  have hL1 : (eps128Val 1811 + 1) / 2 = 697523 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5505247013847507946523140) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 5428) (by decide +kernel) (by decide +kernel) seg_1811_0 ?_
  change runQuadMassHi28 16 131072 1 697523 697523 5505247013847507946523140 = 5505247013847507946523140
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1812_0 : evalQuadMassHi28Seg 16 697523 5470 = 5613032019027518686365995 := by decide +kernel
private theorem bin_1812_ok : certInv128FromL 1812 ((eps128Val (1812 - 1) + 1) / 2) ((eps128Val 1812 + 1) / 2) = 561303201902752 := by
  have hL0 : (eps128Val (1812 - 1) + 1) / 2 = 697523 := by decide +kernel
  have hL1 : (eps128Val 1812 + 1) / 2 = 702993 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5613032019027518686365995) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 5470) (by decide +kernel) (by decide +kernel) seg_1812_0 ?_
  change runQuadMassHi28 16 131072 1 702993 702993 5613032019027518686365995 = 5613032019027518686365995
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1813_0 : evalQuadMassHi28Seg 16 702993 5514 = 5370637537264795873298768 := by decide +kernel
private theorem bin_1813_ok : certInv128FromL 1813 ((eps128Val (1813 - 1) + 1) / 2) ((eps128Val 1813 + 1) / 2) = 537063753726480 := by
  have hL0 : (eps128Val (1813 - 1) + 1) / 2 = 702993 := by decide +kernel
  have hL1 : (eps128Val 1813 + 1) / 2 = 708507 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5370637537264795873298768) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 5514) (by decide +kernel) (by decide +kernel) seg_1813_0 ?_
  change runQuadMassHi28 16 131072 1 708507 708507 5370637537264795873298768 = 5370637537264795873298768
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1814_0 : evalQuadMassHi28Seg 16 708507 5557 = 5545987699966156852775114 := by decide +kernel
private theorem bin_1814_ok : certInv128FromL 1814 ((eps128Val (1814 - 1) + 1) / 2) ((eps128Val 1814 + 1) / 2) = 554598769996616 := by
  have hL0 : (eps128Val (1814 - 1) + 1) / 2 = 708507 := by decide +kernel
  have hL1 : (eps128Val 1814 + 1) / 2 = 714064 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5545987699966156852775114) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 5557) (by decide +kernel) (by decide +kernel) seg_1814_0 ?_
  change runQuadMassHi28 16 131072 1 714064 714064 5545987699966156852775114 = 5545987699966156852775114
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1815_0 : evalQuadMassHi28Seg 16 714064 5600 = 5663405031313803670300874 := by decide +kernel
private theorem bin_1815_ok : certInv128FromL 1815 ((eps128Val (1815 - 1) + 1) / 2) ((eps128Val 1815 + 1) / 2) = 566340503131381 := by
  have hL0 : (eps128Val (1815 - 1) + 1) / 2 = 714064 := by decide +kernel
  have hL1 : (eps128Val 1815 + 1) / 2 = 719664 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5663405031313803670300874) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 5600) (by decide +kernel) (by decide +kernel) seg_1815_0 ?_
  change runQuadMassHi28 16 131072 1 719664 719664 5663405031313803670300874 = 5663405031313803670300874
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1816_0 : evalQuadMassHi28Seg 16 719664 5645 = 5473948389490813786120096 := by decide +kernel
private theorem bin_1816_ok : certInv128FromL 1816 ((eps128Val (1816 - 1) + 1) / 2) ((eps128Val 1816 + 1) / 2) = 547394838949082 := by
  have hL0 : (eps128Val (1816 - 1) + 1) / 2 = 719664 := by decide +kernel
  have hL1 : (eps128Val 1816 + 1) / 2 = 725309 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5473948389490813786120096) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 5645) (by decide +kernel) (by decide +kernel) seg_1816_0 ?_
  change runQuadMassHi28 16 131072 1 725309 725309 5473948389490813786120096 = 5473948389490813786120096
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1817_0 : evalQuadMassHi28Seg 16 725309 5689 = 5548240853437282997078107 := by decide +kernel
private theorem bin_1817_ok : certInv128FromL 1817 ((eps128Val (1817 - 1) + 1) / 2) ((eps128Val 1817 + 1) / 2) = 554824085343729 := by
  have hL0 : (eps128Val (1817 - 1) + 1) / 2 = 725309 := by decide +kernel
  have hL1 : (eps128Val 1817 + 1) / 2 = 730998 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5548240853437282997078107) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 5689) (by decide +kernel) (by decide +kernel) seg_1817_0 ?_
  change runQuadMassHi28 16 131072 1 730998 730998 5548240853437282997078107 = 5548240853437282997078107
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1818_0 : evalQuadMassHi28Seg 16 730998 5733 = 5471180819265024406696343 := by decide +kernel
private theorem bin_1818_ok : certInv128FromL 1818 ((eps128Val (1818 - 1) + 1) / 2) ((eps128Val 1818 + 1) / 2) = 547118081926503 := by
  have hL0 : (eps128Val (1818 - 1) + 1) / 2 = 730998 := by decide +kernel
  have hL1 : (eps128Val 1818 + 1) / 2 = 736731 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5471180819265024406696343) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 5733) (by decide +kernel) (by decide +kernel) seg_1818_0 ?_
  change runQuadMassHi28 16 131072 1 736731 736731 5471180819265024406696343 = 5471180819265024406696343
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1819_0 : evalQuadMassHi28Seg 16 736731 5778 = 5543243064925348487326007 := by decide +kernel
private theorem bin_1819_ok : certInv128FromL 1819 ((eps128Val (1819 - 1) + 1) / 2) ((eps128Val 1819 + 1) / 2) = 554324306492535 := by
  have hL0 : (eps128Val (1819 - 1) + 1) / 2 = 736731 := by decide +kernel
  have hL1 : (eps128Val 1819 + 1) / 2 = 742509 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5543243064925348487326007) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 5778) (by decide +kernel) (by decide +kernel) seg_1819_0 ?_
  change runQuadMassHi28 16 131072 1 742509 742509 5543243064925348487326007 = 5543243064925348487326007
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1820_0 : evalQuadMassHi28Seg 16 742509 5824 = 5607330926977458336704417 := by decide +kernel
private theorem bin_1820_ok : certInv128FromL 1820 ((eps128Val (1820 - 1) + 1) / 2) ((eps128Val 1820 + 1) / 2) = 560733092697746 := by
  have hL0 : (eps128Val (1820 - 1) + 1) / 2 = 742509 := by decide +kernel
  have hL1 : (eps128Val 1820 + 1) / 2 = 748333 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5607330926977458336704417) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 5824) (by decide +kernel) (by decide +kernel) seg_1820_0 ?_
  change runQuadMassHi28 16 131072 1 748333 748333 5607330926977458336704417 = 5607330926977458336704417
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1821_0 : evalQuadMassHi28Seg 16 748333 5869 = 5497093693555738866095368 := by decide +kernel
private theorem bin_1821_ok : certInv128FromL 1821 ((eps128Val (1821 - 1) + 1) / 2) ((eps128Val 1821 + 1) / 2) = 549709369355574 := by
  have hL0 : (eps128Val (1821 - 1) + 1) / 2 = 748333 := by decide +kernel
  have hL1 : (eps128Val 1821 + 1) / 2 = 754202 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5497093693555738866095368) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 5869) (by decide +kernel) (by decide +kernel) seg_1821_0 ?_
  change runQuadMassHi28 16 131072 1 754202 754202 5497093693555738866095368 = 5497093693555738866095368
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1822_0 : evalQuadMassHi28Seg 16 754202 5915 = 5514452082032885863508733 := by decide +kernel
private theorem bin_1822_ok : certInv128FromL 1822 ((eps128Val (1822 - 1) + 1) / 2) ((eps128Val 1822 + 1) / 2) = 551445208203289 := by
  have hL0 : (eps128Val (1822 - 1) + 1) / 2 = 754202 := by decide +kernel
  have hL1 : (eps128Val 1822 + 1) / 2 = 760117 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5514452082032885863508733) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 5915) (by decide +kernel) (by decide +kernel) seg_1822_0 ?_
  change runQuadMassHi28 16 131072 1 760117 760117 5514452082032885863508733 = 5514452082032885863508733
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1823_0 : evalQuadMassHi28Seg 16 760117 5962 = 5340257063226072004015926 := by decide +kernel
private theorem bin_1823_ok : certInv128FromL 1823 ((eps128Val (1823 - 1) + 1) / 2) ((eps128Val 1823 + 1) / 2) = 534025706322608 := by
  have hL0 : (eps128Val (1823 - 1) + 1) / 2 = 760117 := by decide +kernel
  have hL1 : (eps128Val 1823 + 1) / 2 = 766079 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5340257063226072004015926) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 5962) (by decide +kernel) (by decide +kernel) seg_1823_0 ?_
  change runQuadMassHi28 16 131072 1 766079 766079 5340257063226072004015926 = 5340257063226072004015926
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1824_0 : evalQuadMassHi28Seg 16 766079 6008 = 5409115294878827047752791 := by decide +kernel
private theorem bin_1824_ok : certInv128FromL 1824 ((eps128Val (1824 - 1) + 1) / 2) ((eps128Val 1824 + 1) / 2) = 540911529487883 := by
  have hL0 : (eps128Val (1824 - 1) + 1) / 2 = 766079 := by decide +kernel
  have hL1 : (eps128Val 1824 + 1) / 2 = 772087 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5409115294878827047752791) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 6008) (by decide +kernel) (by decide +kernel) seg_1824_0 ?_
  change runQuadMassHi28 16 131072 1 772087 772087 5409115294878827047752791 = 5409115294878827047752791
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1825_0 : evalQuadMassHi28Seg 16 772087 6056 = 5508843633826305103274536 := by decide +kernel
private theorem bin_1825_ok : certInv128FromL 1825 ((eps128Val (1825 - 1) + 1) / 2) ((eps128Val 1825 + 1) / 2) = 550884363382631 := by
  have hL0 : (eps128Val (1825 - 1) + 1) / 2 = 772087 := by decide +kernel
  have hL1 : (eps128Val 1825 + 1) / 2 = 778143 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5508843633826305103274536) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 6056) (by decide +kernel) (by decide +kernel) seg_1825_0 ?_
  change runQuadMassHi28 16 131072 1 778143 778143 5508843633826305103274536 = 5508843633826305103274536
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1826_0 : evalQuadMassHi28Seg 16 778143 6103 = 5459849515601235125045323 := by decide +kernel
private theorem bin_1826_ok : certInv128FromL 1826 ((eps128Val (1826 - 1) + 1) / 2) ((eps128Val 1826 + 1) / 2) = 545984951560124 := by
  have hL0 : (eps128Val (1826 - 1) + 1) / 2 = 778143 := by decide +kernel
  have hL1 : (eps128Val 1826 + 1) / 2 = 784246 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5459849515601235125045323) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 6103) (by decide +kernel) (by decide +kernel) seg_1826_0 ?_
  change runQuadMassHi28 16 131072 1 784246 784246 5459849515601235125045323 = 5459849515601235125045323
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1827_0 : evalQuadMassHi28Seg 16 784246 6151 = 5461584257476799590846089 := by decide +kernel
private theorem bin_1827_ok : certInv128FromL 1827 ((eps128Val (1827 - 1) + 1) / 2) ((eps128Val 1827 + 1) / 2) = 546158425747680 := by
  have hL0 : (eps128Val (1827 - 1) + 1) / 2 = 784246 := by decide +kernel
  have hL1 : (eps128Val 1827 + 1) / 2 = 790397 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5461584257476799590846089) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 6151) (by decide +kernel) (by decide +kernel) seg_1827_0 ?_
  change runQuadMassHi28 16 131072 1 790397 790397 5461584257476799590846089 = 5461584257476799590846089
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1828_0 : evalQuadMassHi28Seg 16 790397 6199 = 5286790911247453731383597 := by decide +kernel
private theorem bin_1828_ok : certInv128FromL 1828 ((eps128Val (1828 - 1) + 1) / 2) ((eps128Val 1828 + 1) / 2) = 528679091124746 := by
  have hL0 : (eps128Val (1828 - 1) + 1) / 2 = 790397 := by decide +kernel
  have hL1 : (eps128Val 1828 + 1) / 2 = 796596 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5286790911247453731383597) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 6199) (by decide +kernel) (by decide +kernel) seg_1828_0 ?_
  change runQuadMassHi28 16 131072 1 796596 796596 5286790911247453731383597 = 5286790911247453731383597
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1829_0 : evalQuadMassHi28Seg 16 796596 6248 = 5595570526925309269611309 := by decide +kernel
private theorem bin_1829_ok : certInv128FromL 1829 ((eps128Val (1829 - 1) + 1) / 2) ((eps128Val 1829 + 1) / 2) = 559557052692531 := by
  have hL0 : (eps128Val (1829 - 1) + 1) / 2 = 796596 := by decide +kernel
  have hL1 : (eps128Val 1829 + 1) / 2 = 802844 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5595570526925309269611309) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 6248) (by decide +kernel) (by decide +kernel) seg_1829_0 ?_
  change runQuadMassHi28 16 131072 1 802844 802844 5595570526925309269611309 = 5595570526925309269611309
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1830_0 : evalQuadMassHi28Seg 16 802844 6296 = 5378500121364821807665373 := by decide +kernel
private theorem bin_1830_ok : certInv128FromL 1830 ((eps128Val (1830 - 1) + 1) / 2) ((eps128Val 1830 + 1) / 2) = 537850012136483 := by
  have hL0 : (eps128Val (1830 - 1) + 1) / 2 = 802844 := by decide +kernel
  have hL1 : (eps128Val 1830 + 1) / 2 = 809140 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5378500121364821807665373) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 6296) (by decide +kernel) (by decide +kernel) seg_1830_0 ?_
  change runQuadMassHi28 16 131072 1 809140 809140 5378500121364821807665373 = 5378500121364821807665373
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1831_0 : evalQuadMassHi28Seg 16 809140 6347 = 5539712278921386595544378 := by decide +kernel
private theorem bin_1831_ok : certInv128FromL 1831 ((eps128Val (1831 - 1) + 1) / 2) ((eps128Val 1831 + 1) / 2) = 553971227892139 := by
  have hL0 : (eps128Val (1831 - 1) + 1) / 2 = 809140 := by decide +kernel
  have hL1 : (eps128Val 1831 + 1) / 2 = 815487 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5539712278921386595544378) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 6347) (by decide +kernel) (by decide +kernel) seg_1831_0 ?_
  change runQuadMassHi28 16 131072 1 815487 815487 5539712278921386595544378 = 5539712278921386595544378
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1832_0 : evalQuadMassHi28Seg 16 815487 6396 = 5374870891512897320120444 := by decide +kernel
private theorem bin_1832_ok : certInv128FromL 1832 ((eps128Val (1832 - 1) + 1) / 2) ((eps128Val 1832 + 1) / 2) = 537487089151290 := by
  have hL0 : (eps128Val (1832 - 1) + 1) / 2 = 815487 := by decide +kernel
  have hL1 : (eps128Val 1832 + 1) / 2 = 821883 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5374870891512897320120444) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 6396) (by decide +kernel) (by decide +kernel) seg_1832_0 ?_
  change runQuadMassHi28 16 131072 1 821883 821883 5374870891512897320120444 = 5374870891512897320120444
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1833_0 : evalQuadMassHi28Seg 16 821883 6446 = 5544640302877742625338017 := by decide +kernel
private theorem bin_1833_ok : certInv128FromL 1833 ((eps128Val (1833 - 1) + 1) / 2) ((eps128Val 1833 + 1) / 2) = 554464030287775 := by
  have hL0 : (eps128Val (1833 - 1) + 1) / 2 = 821883 := by decide +kernel
  have hL1 : (eps128Val 1833 + 1) / 2 = 828329 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5544640302877742625338017) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 6446) (by decide +kernel) (by decide +kernel) seg_1833_0 ?_
  change runQuadMassHi28 16 131072 1 828329 828329 5544640302877742625338017 = 5544640302877742625338017
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1834_0 : evalQuadMassHi28Seg 16 828329 6496 = 5482978858528070272621723 := by decide +kernel
private theorem bin_1834_ok : certInv128FromL 1834 ((eps128Val (1834 - 1) + 1) / 2) ((eps128Val 1834 + 1) / 2) = 548297885852808 := by
  have hL0 : (eps128Val (1834 - 1) + 1) / 2 = 828329 := by decide +kernel
  have hL1 : (eps128Val 1834 + 1) / 2 = 834825 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5482978858528070272621723) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 6496) (by decide +kernel) (by decide +kernel) seg_1834_0 ?_
  change runQuadMassHi28 16 131072 1 834825 834825 5482978858528070272621723 = 5482978858528070272621723
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1835_0 : evalQuadMassHi28Seg 16 834825 6548 = 5482441266677278852883783 := by decide +kernel
private theorem bin_1835_ok : certInv128FromL 1835 ((eps128Val (1835 - 1) + 1) / 2) ((eps128Val 1835 + 1) / 2) = 548244126667728 := by
  have hL0 : (eps128Val (1835 - 1) + 1) / 2 = 834825 := by decide +kernel
  have hL1 : (eps128Val 1835 + 1) / 2 = 841373 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5482441266677278852883783) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 6548) (by decide +kernel) (by decide +kernel) seg_1835_0 ?_
  change runQuadMassHi28 16 131072 1 841373 841373 5482441266677278852883783 = 5482441266677278852883783
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1836_0 : evalQuadMassHi28Seg 16 841373 6599 = 5339081556798617578710268 := by decide +kernel
private theorem bin_1836_ok : certInv128FromL 1836 ((eps128Val (1836 - 1) + 1) / 2) ((eps128Val 1836 + 1) / 2) = 533908155679862 := by
  have hL0 : (eps128Val (1836 - 1) + 1) / 2 = 841373 := by decide +kernel
  have hL1 : (eps128Val 1836 + 1) / 2 = 847972 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5339081556798617578710268) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 6599) (by decide +kernel) (by decide +kernel) seg_1836_0 ?_
  change runQuadMassHi28 16 131072 1 847972 847972 5339081556798617578710268 = 5339081556798617578710268
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1837_0 : evalQuadMassHi28Seg 16 847972 6651 = 5497733693146519152525793 := by decide +kernel
private theorem bin_1837_ok : certInv128FromL 1837 ((eps128Val (1837 - 1) + 1) / 2) ((eps128Val 1837 + 1) / 2) = 549773369314652 := by
  have hL0 : (eps128Val (1837 - 1) + 1) / 2 = 847972 := by decide +kernel
  have hL1 : (eps128Val 1837 + 1) / 2 = 854623 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5497733693146519152525793) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 6651) (by decide +kernel) (by decide +kernel) seg_1837_0 ?_
  change runQuadMassHi28 16 131072 1 854623 854623 5497733693146519152525793 = 5497733693146519152525793
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1838_0 : evalQuadMassHi28Seg 16 854623 6703 = 5396428468093401131675912 := by decide +kernel
private theorem bin_1838_ok : certInv128FromL 1838 ((eps128Val (1838 - 1) + 1) / 2) ((eps128Val 1838 + 1) / 2) = 539642846809341 := by
  have hL0 : (eps128Val (1838 - 1) + 1) / 2 = 854623 := by decide +kernel
  have hL1 : (eps128Val 1838 + 1) / 2 = 861326 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5396428468093401131675912) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 6703) (by decide +kernel) (by decide +kernel) seg_1838_0 ?_
  change runQuadMassHi28 16 131072 1 861326 861326 5396428468093401131675912 = 5396428468093401131675912
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1839_0 : evalQuadMassHi28Seg 16 861326 6755 = 5308186858673970117322929 := by decide +kernel
private theorem bin_1839_ok : certInv128FromL 1839 ((eps128Val (1839 - 1) + 1) / 2) ((eps128Val 1839 + 1) / 2) = 530818685867398 := by
  have hL0 : (eps128Val (1839 - 1) + 1) / 2 = 861326 := by decide +kernel
  have hL1 : (eps128Val 1839 + 1) / 2 = 868081 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5308186858673970117322929) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 6755) (by decide +kernel) (by decide +kernel) seg_1839_0 ?_
  change runQuadMassHi28 16 131072 1 868081 868081 5308186858673970117322929 = 5308186858673970117322929
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1840_0 : evalQuadMassHi28Seg 16 868081 6808 = 5553480973943388613029765 := by decide +kernel
private theorem bin_1840_ok : certInv128FromL 1840 ((eps128Val (1840 - 1) + 1) / 2) ((eps128Val 1840 + 1) / 2) = 555348097394339 := by
  have hL0 : (eps128Val (1840 - 1) + 1) / 2 = 868081 := by decide +kernel
  have hL1 : (eps128Val 1840 + 1) / 2 = 874889 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5553480973943388613029765) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 6808) (by decide +kernel) (by decide +kernel) seg_1840_0 ?_
  change runQuadMassHi28 16 131072 1 874889 874889 5553480973943388613029765 = 5553480973943388613029765
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1841_0 : evalQuadMassHi28Seg 16 874889 6862 = 5243517005548979295388886 := by decide +kernel
private theorem bin_1841_ok : certInv128FromL 1841 ((eps128Val (1841 - 1) + 1) / 2) ((eps128Val 1841 + 1) / 2) = 524351700554898 := by
  have hL0 : (eps128Val (1841 - 1) + 1) / 2 = 874889 := by decide +kernel
  have hL1 : (eps128Val 1841 + 1) / 2 = 881751 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5243517005548979295388886) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 6862) (by decide +kernel) (by decide +kernel) seg_1841_0 ?_
  change runQuadMassHi28 16 131072 1 881751 881751 5243517005548979295388886 = 5243517005548979295388886
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1842_0 : evalQuadMassHi28Seg 16 881751 6916 = 5450827529168815317162558 := by decide +kernel
private theorem bin_1842_ok : certInv128FromL 1842 ((eps128Val (1842 - 1) + 1) / 2) ((eps128Val 1842 + 1) / 2) = 545082752916882 := by
  have hL0 : (eps128Val (1842 - 1) + 1) / 2 = 881751 := by decide +kernel
  have hL1 : (eps128Val 1842 + 1) / 2 = 888667 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5450827529168815317162558) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 6916) (by decide +kernel) (by decide +kernel) seg_1842_0 ?_
  change runQuadMassHi28 16 131072 1 888667 888667 5450827529168815317162558 = 5450827529168815317162558
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1843_0 : evalQuadMassHi28Seg 16 888667 6970 = 5447854973341082723419785 := by decide +kernel
private theorem bin_1843_ok : certInv128FromL 1843 ((eps128Val (1843 - 1) + 1) / 2) ((eps128Val 1843 + 1) / 2) = 544785497334109 := by
  have hL0 : (eps128Val (1843 - 1) + 1) / 2 = 888667 := by decide +kernel
  have hL1 : (eps128Val 1843 + 1) / 2 = 895637 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5447854973341082723419785) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 6970) (by decide +kernel) (by decide +kernel) seg_1843_0 ?_
  change runQuadMassHi28 16 131072 1 895637 895637 5447854973341082723419785 = 5447854973341082723419785
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1844_0 : evalQuadMassHi28Seg 16 895637 7024 = 5449890453216347288649724 := by decide +kernel
private theorem bin_1844_ok : certInv128FromL 1844 ((eps128Val (1844 - 1) + 1) / 2) ((eps128Val 1844 + 1) / 2) = 544989045321635 := by
  have hL0 : (eps128Val (1844 - 1) + 1) / 2 = 895637 := by decide +kernel
  have hL1 : (eps128Val 1844 + 1) / 2 = 902661 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5449890453216347288649724) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 7024) (by decide +kernel) (by decide +kernel) seg_1844_0 ?_
  change runQuadMassHi28 16 131072 1 902661 902661 5449890453216347288649724 = 5449890453216347288649724
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1845_0 : evalQuadMassHi28Seg 16 902661 7080 = 5407781416197981267529588 := by decide +kernel
private theorem bin_1845_ok : certInv128FromL 1845 ((eps128Val (1845 - 1) + 1) / 2) ((eps128Val 1845 + 1) / 2) = 540778141619799 := by
  have hL0 : (eps128Val (1845 - 1) + 1) / 2 = 902661 := by decide +kernel
  have hL1 : (eps128Val 1845 + 1) / 2 = 909741 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5407781416197981267529588) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 7080) (by decide +kernel) (by decide +kernel) seg_1845_0 ?_
  change runQuadMassHi28 16 131072 1 909741 909741 5407781416197981267529588 = 5407781416197981267529588
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1846_0 : evalQuadMassHi28Seg 16 909741 7135 = 5600578016624783291486589 := by decide +kernel
private theorem bin_1846_ok : certInv128FromL 1846 ((eps128Val (1846 - 1) + 1) / 2) ((eps128Val 1846 + 1) / 2) = 560057801662479 := by
  have hL0 : (eps128Val (1846 - 1) + 1) / 2 = 909741 := by decide +kernel
  have hL1 : (eps128Val 1846 + 1) / 2 = 916876 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5600578016624783291486589) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 7135) (by decide +kernel) (by decide +kernel) seg_1846_0 ?_
  change runQuadMassHi28 16 131072 1 916876 916876 5600578016624783291486589 = 5600578016624783291486589
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1847_0 : evalQuadMassHi28Seg 16 916876 7191 = 5312074264674036942166096 := by decide +kernel
private theorem bin_1847_ok : certInv128FromL 1847 ((eps128Val (1847 - 1) + 1) / 2) ((eps128Val 1847 + 1) / 2) = 531207426467404 := by
  have hL0 : (eps128Val (1847 - 1) + 1) / 2 = 916876 := by decide +kernel
  have hL1 : (eps128Val 1847 + 1) / 2 = 924067 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5312074264674036942166096) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 7191) (by decide +kernel) (by decide +kernel) seg_1847_0 ?_
  change runQuadMassHi28 16 131072 1 924067 924067 5312074264674036942166096 = 5312074264674036942166096
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1848_0 : evalQuadMassHi28Seg 16 924067 7248 = 5481388318588406033736049 := by decide +kernel
private theorem bin_1848_ok : certInv128FromL 1848 ((eps128Val (1848 - 1) + 1) / 2) ((eps128Val 1848 + 1) / 2) = 548138831858841 := by
  have hL0 : (eps128Val (1848 - 1) + 1) / 2 = 924067 := by decide +kernel
  have hL1 : (eps128Val 1848 + 1) / 2 = 931315 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5481388318588406033736049) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 7248) (by decide +kernel) (by decide +kernel) seg_1848_0 ?_
  change runQuadMassHi28 16 131072 1 931315 931315 5481388318588406033736049 = 5481388318588406033736049
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1849_0 : evalQuadMassHi28Seg 16 931315 7304 = 5487009557488969777666799 := by decide +kernel
private theorem bin_1849_ok : certInv128FromL 1849 ((eps128Val (1849 - 1) + 1) / 2) ((eps128Val 1849 + 1) / 2) = 548700955748897 := by
  have hL0 : (eps128Val (1849 - 1) + 1) / 2 = 931315 := by decide +kernel
  have hL1 : (eps128Val 1849 + 1) / 2 = 938619 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5487009557488969777666799) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 7304) (by decide +kernel) (by decide +kernel) seg_1849_0 ?_
  change runQuadMassHi28 16 131072 1 938619 938619 5487009557488969777666799 = 5487009557488969777666799
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1850_0 : evalQuadMassHi28Seg 16 938619 7362 = 5428104633918168631722481 := by decide +kernel
private theorem bin_1850_ok : certInv128FromL 1850 ((eps128Val (1850 - 1) + 1) / 2) ((eps128Val 1850 + 1) / 2) = 542810463391817 := by
  have hL0 : (eps128Val (1850 - 1) + 1) / 2 = 938619 := by decide +kernel
  have hL1 : (eps128Val 1850 + 1) / 2 = 945981 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5428104633918168631722481) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 7362) (by decide +kernel) (by decide +kernel) seg_1850_0 ?_
  change runQuadMassHi28 16 131072 1 945981 945981 5428104633918168631722481 = 5428104633918168631722481
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1851_0 : evalQuadMassHi28Seg 16 945981 7419 = 5307197805677003518599802 := by decide +kernel
private theorem bin_1851_ok : certInv128FromL 1851 ((eps128Val (1851 - 1) + 1) / 2) ((eps128Val 1851 + 1) / 2) = 530719780567701 := by
  have hL0 : (eps128Val (1851 - 1) + 1) / 2 = 945981 := by decide +kernel
  have hL1 : (eps128Val 1851 + 1) / 2 = 953400 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5307197805677003518599802) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 7419) (by decide +kernel) (by decide +kernel) seg_1851_0 ?_
  change runQuadMassHi28 16 131072 1 953400 953400 5307197805677003518599802 = 5307197805677003518599802
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1852_0 : evalQuadMassHi28Seg 16 953400 7478 = 5490614595957046444888383 := by decide +kernel
private theorem bin_1852_ok : certInv128FromL 1852 ((eps128Val (1852 - 1) + 1) / 2) ((eps128Val 1852 + 1) / 2) = 549061459595705 := by
  have hL0 : (eps128Val (1852 - 1) + 1) / 2 = 953400 := by decide +kernel
  have hL1 : (eps128Val 1852 + 1) / 2 = 960878 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5490614595957046444888383) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 7478) (by decide +kernel) (by decide +kernel) seg_1852_0 ?_
  change runQuadMassHi28 16 131072 1 960878 960878 5490614595957046444888383 = 5490614595957046444888383
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1853_0 : evalQuadMassHi28Seg 16 960878 7536 = 5442525515551031345346514 := by decide +kernel
private theorem bin_1853_ok : certInv128FromL 1853 ((eps128Val (1853 - 1) + 1) / 2) ((eps128Val 1853 + 1) / 2) = 544252551555104 := by
  have hL0 : (eps128Val (1853 - 1) + 1) / 2 = 960878 := by decide +kernel
  have hL1 : (eps128Val 1853 + 1) / 2 = 968414 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5442525515551031345346514) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 7536) (by decide +kernel) (by decide +kernel) seg_1853_0 ?_
  change runQuadMassHi28 16 131072 1 968414 968414 5442525515551031345346514 = 5442525515551031345346514
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1854_0 : evalQuadMassHi28Seg 16 968414 7596 = 5395137186898649404766324 := by decide +kernel
private theorem bin_1854_ok : certInv128FromL 1854 ((eps128Val (1854 - 1) + 1) / 2) ((eps128Val 1854 + 1) / 2) = 539513718689865 := by
  have hL0 : (eps128Val (1854 - 1) + 1) / 2 = 968414 := by decide +kernel
  have hL1 : (eps128Val 1854 + 1) / 2 = 976010 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5395137186898649404766324) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 7596) (by decide +kernel) (by decide +kernel) seg_1854_0 ?_
  change runQuadMassHi28 16 131072 1 976010 976010 5395137186898649404766324 = 5395137186898649404766324
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1855_0 : evalQuadMassHi28Seg 16 976010 7655 = 5363331374040024144600493 := by decide +kernel
private theorem bin_1855_ok : certInv128FromL 1855 ((eps128Val (1855 - 1) + 1) / 2) ((eps128Val 1855 + 1) / 2) = 536333137404003 := by
  have hL0 : (eps128Val (1855 - 1) + 1) / 2 = 976010 := by decide +kernel
  have hL1 : (eps128Val 1855 + 1) / 2 = 983665 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5363331374040024144600493) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 7655) (by decide +kernel) (by decide +kernel) seg_1855_0 ?_
  change runQuadMassHi28 16 131072 1 983665 983665 5363331374040024144600493 = 5363331374040024144600493
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1856_0 : evalQuadMassHi28Seg 16 983665 7715 = 5265263755070225794804251 := by decide +kernel
private theorem bin_1856_ok : certInv128FromL 1856 ((eps128Val (1856 - 1) + 1) / 2) ((eps128Val 1856 + 1) / 2) = 526526375507023 := by
  have hL0 : (eps128Val (1856 - 1) + 1) / 2 = 983665 := by decide +kernel
  have hL1 : (eps128Val 1856 + 1) / 2 = 991380 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5265263755070225794804251) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 7715) (by decide +kernel) (by decide +kernel) seg_1856_0 ?_
  change runQuadMassHi28 16 131072 1 991380 991380 5265263755070225794804251 = 5265263755070225794804251
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1857_0 : evalQuadMassHi28Seg 16 991380 7775 = 5470681406785688739661496 := by decide +kernel
private theorem bin_1857_ok : certInv128FromL 1857 ((eps128Val (1857 - 1) + 1) / 2) ((eps128Val 1857 + 1) / 2) = 547068140678569 := by
  have hL0 : (eps128Val (1857 - 1) + 1) / 2 = 991380 := by decide +kernel
  have hL1 : (eps128Val 1857 + 1) / 2 = 999155 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5470681406785688739661496) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 7775) (by decide +kernel) (by decide +kernel) seg_1857_0 ?_
  change runQuadMassHi28 16 131072 1 999155 999155 5470681406785688739661496 = 5470681406785688739661496
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1858_0 : evalQuadMassHi28Seg 16 999155 7837 = 5438264283061539914303362 := by decide +kernel
private theorem bin_1858_ok : certInv128FromL 1858 ((eps128Val (1858 - 1) + 1) / 2) ((eps128Val 1858 + 1) / 2) = 543826428306154 := by
  have hL0 : (eps128Val (1858 - 1) + 1) / 2 = 999155 := by decide +kernel
  have hL1 : (eps128Val 1858 + 1) / 2 = 1006992 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5438264283061539914303362) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 7837) (by decide +kernel) (by decide +kernel) seg_1858_0 ?_
  change runQuadMassHi28 16 131072 1 1006992 1006992 5438264283061539914303362 = 5438264283061539914303362
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1859_0 : evalQuadMassHi28Seg 16 1006992 7898 = 5415917981284339276008419 := by decide +kernel
private theorem bin_1859_ok : certInv128FromL 1859 ((eps128Val (1859 - 1) + 1) / 2) ((eps128Val 1859 + 1) / 2) = 541591798128434 := by
  have hL0 : (eps128Val (1859 - 1) + 1) / 2 = 1006992 := by decide +kernel
  have hL1 : (eps128Val 1859 + 1) / 2 = 1014890 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5415917981284339276008419) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 7898) (by decide +kernel) (by decide +kernel) seg_1859_0 ?_
  change runQuadMassHi28 16 131072 1 1014890 1014890 5415917981284339276008419 = 5415917981284339276008419
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1860_0 : evalQuadMassHi28Seg 16 1014890 7959 = 5368934546997166841972862 := by decide +kernel
private theorem bin_1860_ok : certInv128FromL 1860 ((eps128Val (1860 - 1) + 1) / 2) ((eps128Val 1860 + 1) / 2) = 536893454699717 := by
  have hL0 : (eps128Val (1860 - 1) + 1) / 2 = 1014890 := by decide +kernel
  have hL1 : (eps128Val 1860 + 1) / 2 = 1022849 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5368934546997166841972862) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 7959) (by decide +kernel) (by decide +kernel) seg_1860_0 ?_
  change runQuadMassHi28 16 131072 1 1022849 1022849 5368934546997166841972862 = 5368934546997166841972862
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1861_0 : evalQuadMassHi28Seg 16 1022849 8023 = 5336516061893910126793532 := by decide +kernel
private theorem bin_1861_ok : certInv128FromL 1861 ((eps128Val (1861 - 1) + 1) / 2) ((eps128Val 1861 + 1) / 2) = 533651606189392 := by
  have hL0 : (eps128Val (1861 - 1) + 1) / 2 = 1022849 := by decide +kernel
  have hL1 : (eps128Val 1861 + 1) / 2 = 1030872 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5336516061893910126793532) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 8023) (by decide +kernel) (by decide +kernel) seg_1861_0 ?_
  change runQuadMassHi28 16 131072 1 1030872 1030872 5336516061893910126793532 = 5336516061893910126793532
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1862_0 : evalQuadMassHi28Seg 16 1030872 8085 = 5314822455037470290587506 := by decide +kernel
private theorem bin_1862_ok : certInv128FromL 1862 ((eps128Val (1862 - 1) + 1) / 2) ((eps128Val 1862 + 1) / 2) = 531482245503748 := by
  have hL0 : (eps128Val (1862 - 1) + 1) / 2 = 1030872 := by decide +kernel
  have hL1 : (eps128Val 1862 + 1) / 2 = 1038957 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5314822455037470290587506) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 8085) (by decide +kernel) (by decide +kernel) seg_1862_0 ?_
  change runQuadMassHi28 16 131072 1 1038957 1038957 5314822455037470290587506 = 5314822455037470290587506
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1863_0 : evalQuadMassHi28Seg 16 1038957 8149 = 5397811308856518278714904 := by decide +kernel
private theorem bin_1863_ok : certInv128FromL 1863 ((eps128Val (1863 - 1) + 1) / 2) ((eps128Val 1863 + 1) / 2) = 539781130885652 := by
  have hL0 : (eps128Val (1863 - 1) + 1) / 2 = 1038957 := by decide +kernel
  have hL1 : (eps128Val 1863 + 1) / 2 = 1047106 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5397811308856518278714904) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 8149) (by decide +kernel) (by decide +kernel) seg_1863_0 ?_
  change runQuadMassHi28 16 131072 1 1047106 1047106 5397811308856518278714904 = 5397811308856518278714904
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1864_0 : evalQuadMassHi28Seg 16 1047106 8212 = 5374591357262186486161246 := by decide +kernel
private theorem bin_1864_ok : certInv128FromL 1864 ((eps128Val (1864 - 1) + 1) / 2) ((eps128Val 1864 + 1) / 2) = 537459135726219 := by
  have hL0 : (eps128Val (1864 - 1) + 1) / 2 = 1047106 := by decide +kernel
  have hL1 : (eps128Val 1864 + 1) / 2 = 1055318 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5374591357262186486161246) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 8212) (by decide +kernel) (by decide +kernel) seg_1864_0 ?_
  change runQuadMassHi28 16 131072 1 1055318 1055318 5374591357262186486161246 = 5374591357262186486161246
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1865_0 : evalQuadMassHi28Seg 16 1055318 8277 = 5337602521485108280013934 := by decide +kernel
private theorem bin_1865_ok : certInv128FromL 1865 ((eps128Val (1865 - 1) + 1) / 2) ((eps128Val 1865 + 1) / 2) = 533760252148511 := by
  have hL0 : (eps128Val (1865 - 1) + 1) / 2 = 1055318 := by decide +kernel
  have hL1 : (eps128Val 1865 + 1) / 2 = 1063595 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5337602521485108280013934) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 8277) (by decide +kernel) (by decide +kernel) seg_1865_0 ?_
  change runQuadMassHi28 16 131072 1 1063595 1063595 5337602521485108280013934 = 5337602521485108280013934
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1866_0 : evalQuadMassHi28Seg 16 1063595 8342 = 5380415025939772903308156 := by decide +kernel
private theorem bin_1866_ok : certInv128FromL 1866 ((eps128Val (1866 - 1) + 1) / 2) ((eps128Val 1866 + 1) / 2) = 538041502593978 := by
  have hL0 : (eps128Val (1866 - 1) + 1) / 2 = 1063595 := by decide +kernel
  have hL1 : (eps128Val 1866 + 1) / 2 = 1071937 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5380415025939772903308156) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 8342) (by decide +kernel) (by decide +kernel) seg_1866_0 ?_
  change runQuadMassHi28 16 131072 1 1071937 1071937 5380415025939772903308156 = 5380415025939772903308156
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1867_0 : evalQuadMassHi28Seg 16 1071937 8407 = 5473135982017232722960254 := by decide +kernel
private theorem bin_1867_ok : certInv128FromL 1867 ((eps128Val (1867 - 1) + 1) / 2) ((eps128Val 1867 + 1) / 2) = 547313598201724 := by
  have hL0 : (eps128Val (1867 - 1) + 1) / 2 = 1071937 := by decide +kernel
  have hL1 : (eps128Val 1867 + 1) / 2 = 1080344 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5473135982017232722960254) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 8407) (by decide +kernel) (by decide +kernel) seg_1867_0 ?_
  change runQuadMassHi28 16 131072 1 1080344 1080344 5473135982017232722960254 = 5473135982017232722960254
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1868_0 : evalQuadMassHi28Seg 16 1080344 8474 = 5333577769472420105171812 := by decide +kernel
private theorem bin_1868_ok : certInv128FromL 1868 ((eps128Val (1868 - 1) + 1) / 2) ((eps128Val 1868 + 1) / 2) = 533357776947243 := by
  have hL0 : (eps128Val (1868 - 1) + 1) / 2 = 1080344 := by decide +kernel
  have hL1 : (eps128Val 1868 + 1) / 2 = 1088818 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5333577769472420105171812) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 8474) (by decide +kernel) (by decide +kernel) seg_1868_0 ?_
  change runQuadMassHi28 16 131072 1 1088818 1088818 5333577769472420105171812 = 5333577769472420105171812
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1869_0 : evalQuadMassHi28Seg 16 1088818 8539 = 5315003029286123372534189 := by decide +kernel
private theorem bin_1869_ok : certInv128FromL 1869 ((eps128Val (1869 - 1) + 1) / 2) ((eps128Val 1869 + 1) / 2) = 531500302928613 := by
  have hL0 : (eps128Val (1869 - 1) + 1) / 2 = 1088818 := by decide +kernel
  have hL1 : (eps128Val 1869 + 1) / 2 = 1097357 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5315003029286123372534189) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 8539) (by decide +kernel) (by decide +kernel) seg_1869_0 ?_
  change runQuadMassHi28 16 131072 1 1097357 1097357 5315003029286123372534189 = 5315003029286123372534189
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1870_0 : evalQuadMassHi28Seg 16 1097357 8607 = 5291724481552693874968723 := by decide +kernel
private theorem bin_1870_ok : certInv128FromL 1870 ((eps128Val (1870 - 1) + 1) / 2) ((eps128Val 1870 + 1) / 2) = 529172448155270 := by
  have hL0 : (eps128Val (1870 - 1) + 1) / 2 = 1097357 := by decide +kernel
  have hL1 : (eps128Val 1870 + 1) / 2 = 1105964 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5291724481552693874968723) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 8607) (by decide +kernel) (by decide +kernel) seg_1870_0 ?_
  change runQuadMassHi28 16 131072 1 1105964 1105964 5291724481552693874968723 = 5291724481552693874968723
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1871_0 : evalQuadMassHi28Seg 16 1105964 8674 = 5286549912238233438522494 := by decide +kernel
private theorem bin_1871_ok : certInv128FromL 1871 ((eps128Val (1871 - 1) + 1) / 2) ((eps128Val 1871 + 1) / 2) = 528654991223824 := by
  have hL0 : (eps128Val (1871 - 1) + 1) / 2 = 1105964 := by decide +kernel
  have hL1 : (eps128Val 1871 + 1) / 2 = 1114638 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5286549912238233438522494) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 8674) (by decide +kernel) (by decide +kernel) seg_1871_0 ?_
  change runQuadMassHi28 16 131072 1 1114638 1114638 5286549912238233438522494 = 5286549912238233438522494
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1872_0 : evalQuadMassHi28Seg 16 1114638 8742 = 5330692265523665670376559 := by decide +kernel
private theorem bin_1872_ok : certInv128FromL 1872 ((eps128Val (1872 - 1) + 1) / 2) ((eps128Val 1872 + 1) / 2) = 533069226552367 := by
  have hL0 : (eps128Val (1872 - 1) + 1) / 2 = 1114638 := by decide +kernel
  have hL1 : (eps128Val 1872 + 1) / 2 = 1123380 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5330692265523665670376559) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 8742) (by decide +kernel) (by decide +kernel) seg_1872_0 ?_
  change runQuadMassHi28 16 131072 1 1123380 1123380 5330692265523665670376559 = 5330692265523665670376559
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1873_0 : evalQuadMassHi28Seg 16 1123380 8811 = 5395352092866643484120389 := by decide +kernel
private theorem bin_1873_ok : certInv128FromL 1873 ((eps128Val (1873 - 1) + 1) / 2) ((eps128Val 1873 + 1) / 2) = 539535209286665 := by
  have hL0 : (eps128Val (1873 - 1) + 1) / 2 = 1123380 := by decide +kernel
  have hL1 : (eps128Val 1873 + 1) / 2 = 1132191 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5395352092866643484120389) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 8811) (by decide +kernel) (by decide +kernel) seg_1873_0 ?_
  change runQuadMassHi28 16 131072 1 1132191 1132191 5395352092866643484120389 = 5395352092866643484120389
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1874_0 : evalQuadMassHi28Seg 16 1132191 8880 = 5406719150159156031367287 := by decide +kernel
private theorem bin_1874_ok : certInv128FromL 1874 ((eps128Val (1874 - 1) + 1) / 2) ((eps128Val 1874 + 1) / 2) = 540671915015916 := by
  have hL0 : (eps128Val (1874 - 1) + 1) / 2 = 1132191 := by decide +kernel
  have hL1 : (eps128Val 1874 + 1) / 2 = 1141071 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5406719150159156031367287) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 8880) (by decide +kernel) (by decide +kernel) seg_1874_0 ?_
  change runQuadMassHi28 16 131072 1 1141071 1141071 5406719150159156031367287 = 5406719150159156031367287
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1875_0 : evalQuadMassHi28Seg 16 1141071 8949 = 5281039592957525959102488 := by decide +kernel
private theorem bin_1875_ok : certInv128FromL 1875 ((eps128Val (1875 - 1) + 1) / 2) ((eps128Val 1875 + 1) / 2) = 528103959295753 := by
  have hL0 : (eps128Val (1875 - 1) + 1) / 2 = 1141071 := by decide +kernel
  have hL1 : (eps128Val 1875 + 1) / 2 = 1150020 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5281039592957525959102488) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 8949) (by decide +kernel) (by decide +kernel) seg_1875_0 ?_
  change runQuadMassHi28 16 131072 1 1150020 1150020 5281039592957525959102488 = 5281039592957525959102488
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1876_0 : evalQuadMassHi28Seg 16 1150020 9020 = 5257843462852045336484374 := by decide +kernel
private theorem bin_1876_ok : certInv128FromL 1876 ((eps128Val (1876 - 1) + 1) / 2) ((eps128Val 1876 + 1) / 2) = 525784346285205 := by
  have hL0 : (eps128Val (1876 - 1) + 1) / 2 = 1150020 := by decide +kernel
  have hL1 : (eps128Val 1876 + 1) / 2 = 1159040 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5257843462852045336484374) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 9020) (by decide +kernel) (by decide +kernel) seg_1876_0 ?_
  change runQuadMassHi28 16 131072 1 1159040 1159040 5257843462852045336484374 = 5257843462852045336484374
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1877_0 : evalQuadMassHi28Seg 16 1159040 9091 = 5289568399510065375911852 := by decide +kernel
private theorem bin_1877_ok : certInv128FromL 1877 ((eps128Val (1877 - 1) + 1) / 2) ((eps128Val 1877 + 1) / 2) = 528956839951007 := by
  have hL0 : (eps128Val (1877 - 1) + 1) / 2 = 1159040 := by decide +kernel
  have hL1 : (eps128Val 1877 + 1) / 2 = 1168131 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5289568399510065375911852) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 9091) (by decide +kernel) (by decide +kernel) seg_1877_0 ?_
  change runQuadMassHi28 16 131072 1 1168131 1168131 5289568399510065375911852 = 5289568399510065375911852
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1878_0 : evalQuadMassHi28Seg 16 1168131 9161 = 5227259214702839874874933 := by decide +kernel
private theorem bin_1878_ok : certInv128FromL 1878 ((eps128Val (1878 - 1) + 1) / 2) ((eps128Val 1878 + 1) / 2) = 522725921470284 := by
  have hL0 : (eps128Val (1878 - 1) + 1) / 2 = 1168131 := by decide +kernel
  have hL1 : (eps128Val 1878 + 1) / 2 = 1177292 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5227259214702839874874933) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 9161) (by decide +kernel) (by decide +kernel) seg_1878_0 ?_
  change runQuadMassHi28 16 131072 1 1177292 1177292 5227259214702839874874933 = 5227259214702839874874933
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1879_0 : evalQuadMassHi28Seg 16 1177292 9234 = 5389652198036053509537254 := by decide +kernel
private theorem bin_1879_ok : certInv128FromL 1879 ((eps128Val (1879 - 1) + 1) / 2) ((eps128Val 1879 + 1) / 2) = 538965219803606 := by
  have hL0 : (eps128Val (1879 - 1) + 1) / 2 = 1177292 := by decide +kernel
  have hL1 : (eps128Val 1879 + 1) / 2 = 1186526 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5389652198036053509537254) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 9234) (by decide +kernel) (by decide +kernel) seg_1879_0 ?_
  change runQuadMassHi28 16 131072 1 1186526 1186526 5389652198036053509537254 = 5389652198036053509537254
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1880_0 : evalQuadMassHi28Seg 16 1186526 9306 = 5351527752738846524396966 := by decide +kernel
private theorem bin_1880_ok : certInv128FromL 1880 ((eps128Val (1880 - 1) + 1) / 2) ((eps128Val 1880 + 1) / 2) = 535152775273885 := by
  have hL0 : (eps128Val (1880 - 1) + 1) / 2 = 1186526 := by decide +kernel
  have hL1 : (eps128Val 1880 + 1) / 2 = 1195832 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5351527752738846524396966) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 9306) (by decide +kernel) (by decide +kernel) seg_1880_0 ?_
  change runQuadMassHi28 16 131072 1 1195832 1195832 5351527752738846524396966 = 5351527752738846524396966
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1881_0 : evalQuadMassHi28Seg 16 1195832 9379 = 5210357523222791262468420 := by decide +kernel
private theorem bin_1881_ok : certInv128FromL 1881 ((eps128Val (1881 - 1) + 1) / 2) ((eps128Val 1881 + 1) / 2) = 521035752322280 := by
  have hL0 : (eps128Val (1881 - 1) + 1) / 2 = 1195832 := by decide +kernel
  have hL1 : (eps128Val 1881 + 1) / 2 = 1205211 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5210357523222791262468420) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 9379) (by decide +kernel) (by decide +kernel) seg_1881_0 ?_
  change runQuadMassHi28 16 131072 1 1205211 1205211 5210357523222791262468420 = 5210357523222791262468420
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1882_0 : evalQuadMassHi28Seg 16 1205211 9453 = 5372337356384347967407844 := by decide +kernel
private theorem bin_1882_ok : certInv128FromL 1882 ((eps128Val (1882 - 1) + 1) / 2) ((eps128Val 1882 + 1) / 2) = 537233735638435 := by
  have hL0 : (eps128Val (1882 - 1) + 1) / 2 = 1205211 := by decide +kernel
  have hL1 : (eps128Val 1882 + 1) / 2 = 1214664 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5372337356384347967407844) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 9453) (by decide +kernel) (by decide +kernel) seg_1882_0 ?_
  change runQuadMassHi28 16 131072 1 1214664 1214664 5372337356384347967407844 = 5372337356384347967407844
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1883_0 : evalQuadMassHi28Seg 16 1214664 9526 = 5240012102390308519639212 := by decide +kernel
private theorem bin_1883_ok : certInv128FromL 1883 ((eps128Val (1883 - 1) + 1) / 2) ((eps128Val 1883 + 1) / 2) = 524001210239031 := by
  have hL0 : (eps128Val (1883 - 1) + 1) / 2 = 1214664 := by decide +kernel
  have hL1 : (eps128Val 1883 + 1) / 2 = 1224190 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5240012102390308519639212) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 9526) (by decide +kernel) (by decide +kernel) seg_1883_0 ?_
  change runQuadMassHi28 16 131072 1 1224190 1224190 5240012102390308519639212 = 5240012102390308519639212
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1884_0 : evalQuadMassHi28Seg 16 1224190 9602 = 5374493313793329048806479 := by decide +kernel
private theorem bin_1884_ok : certInv128FromL 1884 ((eps128Val (1884 - 1) + 1) / 2) ((eps128Val 1884 + 1) / 2) = 537449331379333 := by
  have hL0 : (eps128Val (1884 - 1) + 1) / 2 = 1224190 := by decide +kernel
  have hL1 : (eps128Val 1884 + 1) / 2 = 1233792 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5374493313793329048806479) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 9602) (by decide +kernel) (by decide +kernel) seg_1884_0 ?_
  change runQuadMassHi28 16 131072 1 1233792 1233792 5374493313793329048806479 = 5374493313793329048806479
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1885_0 : evalQuadMassHi28Seg 16 1233792 9677 = 5247551875500255154697119 := by decide +kernel
private theorem bin_1885_ok : certInv128FromL 1885 ((eps128Val (1885 - 1) + 1) / 2) ((eps128Val 1885 + 1) / 2) = 524755187550026 := by
  have hL0 : (eps128Val (1885 - 1) + 1) / 2 = 1233792 := by decide +kernel
  have hL1 : (eps128Val 1885 + 1) / 2 = 1243469 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5247551875500255154697119) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 9677) (by decide +kernel) (by decide +kernel) seg_1885_0 ?_
  change runQuadMassHi28 16 131072 1 1243469 1243469 5247551875500255154697119 = 5247551875500255154697119
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1886_0 : evalQuadMassHi28Seg 16 1243469 9752 = 5311008669335528444774124 := by decide +kernel
private theorem bin_1886_ok : certInv128FromL 1886 ((eps128Val (1886 - 1) + 1) / 2) ((eps128Val 1886 + 1) / 2) = 531100866933553 := by
  have hL0 : (eps128Val (1886 - 1) + 1) / 2 = 1243469 := by decide +kernel
  have hL1 : (eps128Val 1886 + 1) / 2 = 1253221 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5311008669335528444774124) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 9752) (by decide +kernel) (by decide +kernel) seg_1886_0 ?_
  change runQuadMassHi28 16 131072 1 1253221 1253221 5311008669335528444774124 = 5311008669335528444774124
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1887_0 : evalQuadMassHi28Seg 16 1253221 9829 = 5333134228740003068149080 := by decide +kernel
private theorem bin_1887_ok : certInv128FromL 1887 ((eps128Val (1887 - 1) + 1) / 2) ((eps128Val 1887 + 1) / 2) = 533313422874001 := by
  have hL0 : (eps128Val (1887 - 1) + 1) / 2 = 1253221 := by decide +kernel
  have hL1 : (eps128Val 1887 + 1) / 2 = 1263050 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5333134228740003068149080) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 9829) (by decide +kernel) (by decide +kernel) seg_1887_0 ?_
  change runQuadMassHi28 16 131072 1 1263050 1263050 5333134228740003068149080 = 5333134228740003068149080
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1888_0 : evalQuadMassHi28Seg 16 1263050 9907 = 5268243696702306357578454 := by decide +kernel
private theorem bin_1888_ok : certInv128FromL 1888 ((eps128Val (1888 - 1) + 1) / 2) ((eps128Val 1888 + 1) / 2) = 526824369670231 := by
  have hL0 : (eps128Val (1888 - 1) + 1) / 2 = 1263050 := by decide +kernel
  have hL1 : (eps128Val 1888 + 1) / 2 = 1272957 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5268243696702306357578454) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 9907) (by decide +kernel) (by decide +kernel) seg_1888_0 ?_
  change runQuadMassHi28 16 131072 1 1272957 1272957 5268243696702306357578454 = 5268243696702306357578454
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1889_0 : evalQuadMassHi28Seg 16 1272957 9984 = 5242818495769704957550606 := by decide +kernel
private theorem bin_1889_ok : certInv128FromL 1889 ((eps128Val (1889 - 1) + 1) / 2) ((eps128Val 1889 + 1) / 2) = 524281849576971 := by
  have hL0 : (eps128Val (1889 - 1) + 1) / 2 = 1272957 := by decide +kernel
  have hL1 : (eps128Val 1889 + 1) / 2 = 1282941 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5242818495769704957550606) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 9984) (by decide +kernel) (by decide +kernel) seg_1889_0 ?_
  change runQuadMassHi28 16 131072 1 1282941 1282941 5242818495769704957550606 = 5242818495769704957550606
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1890_0 : evalQuadMassHi28Seg 16 1282941 10062 = 5442720834488636139736081 := by decide +kernel
private theorem bin_1890_ok : certInv128FromL 1890 ((eps128Val (1890 - 1) + 1) / 2) ((eps128Val 1890 + 1) / 2) = 544272083448864 := by
  have hL0 : (eps128Val (1890 - 1) + 1) / 2 = 1282941 := by decide +kernel
  have hL1 : (eps128Val 1890 + 1) / 2 = 1293003 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5442720834488636139736081) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 10062) (by decide +kernel) (by decide +kernel) seg_1890_0 ?_
  change runQuadMassHi28 16 131072 1 1293003 1293003 5442720834488636139736081 = 5442720834488636139736081
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1891_0 : evalQuadMassHi28Seg 16 1293003 10141 = 5234815106515400679803083 := by decide +kernel
private theorem bin_1891_ok : certInv128FromL 1891 ((eps128Val (1891 - 1) + 1) / 2) ((eps128Val 1891 + 1) / 2) = 523481510651541 := by
  have hL0 : (eps128Val (1891 - 1) + 1) / 2 = 1293003 := by decide +kernel
  have hL1 : (eps128Val 1891 + 1) / 2 = 1303144 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5234815106515400679803083) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 10141) (by decide +kernel) (by decide +kernel) seg_1891_0 ?_
  change runQuadMassHi28 16 131072 1 1303144 1303144 5234815106515400679803083 = 5234815106515400679803083
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1892_0 : evalQuadMassHi28Seg 16 1303144 10221 = 5251358202867721403296985 := by decide +kernel
private theorem bin_1892_ok : certInv128FromL 1892 ((eps128Val (1892 - 1) + 1) / 2) ((eps128Val 1892 + 1) / 2) = 525135820286773 := by
  have hL0 : (eps128Val (1892 - 1) + 1) / 2 = 1303144 := by decide +kernel
  have hL1 : (eps128Val 1892 + 1) / 2 = 1313365 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5251358202867721403296985) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 10221) (by decide +kernel) (by decide +kernel) seg_1892_0 ?_
  change runQuadMassHi28 16 131072 1 1313365 1313365 5251358202867721403296985 = 5251358202867721403296985
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1893_0 : evalQuadMassHi28Seg 16 1313365 10300 = 5339406159539119602805725 := by decide +kernel
private theorem bin_1893_ok : certInv128FromL 1893 ((eps128Val (1893 - 1) + 1) / 2) ((eps128Val 1893 + 1) / 2) = 533940615953912 := by
  have hL0 : (eps128Val (1893 - 1) + 1) / 2 = 1313365 := by decide +kernel
  have hL1 : (eps128Val 1893 + 1) / 2 = 1323665 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5339406159539119602805725) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 10300) (by decide +kernel) (by decide +kernel) seg_1893_0 ?_
  change runQuadMassHi28 16 131072 1 1323665 1323665 5339406159539119602805725 = 5339406159539119602805725
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1894_0 : evalQuadMassHi28Seg 16 1323665 10382 = 5324367105455642981451114 := by decide +kernel
private theorem bin_1894_ok : certInv128FromL 1894 ((eps128Val (1894 - 1) + 1) / 2) ((eps128Val 1894 + 1) / 2) = 532436710545565 := by
  have hL0 : (eps128Val (1894 - 1) + 1) / 2 = 1323665 := by decide +kernel
  have hL1 : (eps128Val 1894 + 1) / 2 = 1334047 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5324367105455642981451114) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 10382) (by decide +kernel) (by decide +kernel) seg_1894_0 ?_
  change runQuadMassHi28 16 131072 1 1334047 1334047 5324367105455642981451114 = 5324367105455642981451114
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1895_0 : evalQuadMassHi28Seg 16 1334047 10463 = 5233950033064913057348276 := by decide +kernel
private theorem bin_1895_ok : certInv128FromL 1895 ((eps128Val (1895 - 1) + 1) / 2) ((eps128Val 1895 + 1) / 2) = 523395003306492 := by
  have hL0 : (eps128Val (1895 - 1) + 1) / 2 = 1334047 := by decide +kernel
  have hL1 : (eps128Val 1895 + 1) / 2 = 1344510 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5233950033064913057348276) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 10463) (by decide +kernel) (by decide +kernel) seg_1895_0 ?_
  change runQuadMassHi28 16 131072 1 1344510 1344510 5233950033064913057348276 = 5233950033064913057348276
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1896_0 : evalQuadMassHi28Seg 16 1344510 10545 = 5345385175656075896922933 := by decide +kernel
private theorem bin_1896_ok : certInv128FromL 1896 ((eps128Val (1896 - 1) + 1) / 2) ((eps128Val 1896 + 1) / 2) = 534538517565608 := by
  have hL0 : (eps128Val (1896 - 1) + 1) / 2 = 1344510 := by decide +kernel
  have hL1 : (eps128Val 1896 + 1) / 2 = 1355055 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5345385175656075896922933) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 10545) (by decide +kernel) (by decide +kernel) seg_1896_0 ?_
  change runQuadMassHi28 16 131072 1 1355055 1355055 5345385175656075896922933 = 5345385175656075896922933
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1897_0 : evalQuadMassHi28Seg 16 1355055 10628 = 5230418715192118288113444 := by decide +kernel
private theorem bin_1897_ok : certInv128FromL 1897 ((eps128Val (1897 - 1) + 1) / 2) ((eps128Val 1897 + 1) / 2) = 523041871519212 := by
  have hL0 : (eps128Val (1897 - 1) + 1) / 2 = 1355055 := by decide +kernel
  have hL1 : (eps128Val 1897 + 1) / 2 = 1365683 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5230418715192118288113444) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 10628) (by decide +kernel) (by decide +kernel) seg_1897_0 ?_
  change runQuadMassHi28 16 131072 1 1365683 1365683 5230418715192118288113444 = 5230418715192118288113444
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1898_0 : evalQuadMassHi28Seg 16 1365683 10711 = 5222236725800475946193254 := by decide +kernel
private theorem bin_1898_ok : certInv128FromL 1898 ((eps128Val (1898 - 1) + 1) / 2) ((eps128Val 1898 + 1) / 2) = 522223672580048 := by
  have hL0 : (eps128Val (1898 - 1) + 1) / 2 = 1365683 := by decide +kernel
  have hL1 : (eps128Val 1898 + 1) / 2 = 1376394 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5222236725800475946193254) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 10711) (by decide +kernel) (by decide +kernel) seg_1898_0 ?_
  change runQuadMassHi28 16 131072 1 1376394 1376394 5222236725800475946193254 = 5222236725800475946193254
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1899_0 : evalQuadMassHi28Seg 16 1376394 10796 = 5268450453906914217339504 := by decide +kernel
private theorem bin_1899_ok : certInv128FromL 1899 ((eps128Val (1899 - 1) + 1) / 2) ((eps128Val 1899 + 1) / 2) = 526845045390692 := by
  have hL0 : (eps128Val (1899 - 1) + 1) / 2 = 1376394 := by decide +kernel
  have hL1 : (eps128Val 1899 + 1) / 2 = 1387190 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5268450453906914217339504) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 10796) (by decide +kernel) (by decide +kernel) seg_1899_0 ?_
  change runQuadMassHi28 16 131072 1 1387190 1387190 5268450453906914217339504 = 5268450453906914217339504
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1900_0 : evalQuadMassHi28Seg 16 1387190 10879 = 5198852374437052531789467 := by decide +kernel
private theorem bin_1900_ok : certInv128FromL 1900 ((eps128Val (1900 - 1) + 1) / 2) ((eps128Val 1900 + 1) / 2) = 519885237443706 := by
  have hL0 : (eps128Val (1900 - 1) + 1) / 2 = 1387190 := by decide +kernel
  have hL1 : (eps128Val 1900 + 1) / 2 = 1398069 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5198852374437052531789467) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 10879) (by decide +kernel) (by decide +kernel) seg_1900_0 ?_
  change runQuadMassHi28 16 131072 1 1398069 1398069 5198852374437052531789467 = 5198852374437052531789467
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1901_0 : evalQuadMassHi28Seg 16 1398069 10966 = 5421957671375176759348248 := by decide +kernel
private theorem bin_1901_ok : certInv128FromL 1901 ((eps128Val (1901 - 1) + 1) / 2) ((eps128Val 1901 + 1) / 2) = 542195767137518 := by
  have hL0 : (eps128Val (1901 - 1) + 1) / 2 = 1398069 := by decide +kernel
  have hL1 : (eps128Val 1901 + 1) / 2 = 1409035 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5421957671375176759348248) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 10966) (by decide +kernel) (by decide +kernel) seg_1901_0 ?_
  change runQuadMassHi28 16 131072 1 1409035 1409035 5421957671375176759348248 = 5421957671375176759348248
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1902_0 : evalQuadMassHi28Seg 16 1409035 11051 = 5362003157411668324377205 := by decide +kernel
private theorem bin_1902_ok : certInv128FromL 1902 ((eps128Val (1902 - 1) + 1) / 2) ((eps128Val 1902 + 1) / 2) = 536200315741167 := by
  have hL0 : (eps128Val (1902 - 1) + 1) / 2 = 1409035 := by decide +kernel
  have hL1 : (eps128Val 1902 + 1) / 2 = 1420086 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5362003157411668324377205) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 11051) (by decide +kernel) (by decide +kernel) seg_1902_0 ?_
  change runQuadMassHi28 16 131072 1 1420086 1420086 5362003157411668324377205 = 5362003157411668324377205
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1903_0 : evalQuadMassHi28Seg 16 1420086 11138 = 5183655789934243595453640 := by decide +kernel
private theorem bin_1903_ok : certInv128FromL 1903 ((eps128Val (1903 - 1) + 1) / 2) ((eps128Val 1903 + 1) / 2) = 518365578993425 := by
  have hL0 : (eps128Val (1903 - 1) + 1) / 2 = 1420086 := by decide +kernel
  have hL1 : (eps128Val 1903 + 1) / 2 = 1431224 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5183655789934243595453640) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 11138) (by decide +kernel) (by decide +kernel) seg_1903_0 ?_
  change runQuadMassHi28 16 131072 1 1431224 1431224 5183655789934243595453640 = 5183655789934243595453640
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1904_0 : evalQuadMassHi28Seg 16 1431224 11225 = 5202506415013071038551686 := by decide +kernel
private theorem bin_1904_ok : certInv128FromL 1904 ((eps128Val (1904 - 1) + 1) / 2) ((eps128Val 1904 + 1) / 2) = 520250641501308 := by
  have hL0 : (eps128Val (1904 - 1) + 1) / 2 = 1431224 := by decide +kernel
  have hL1 : (eps128Val 1904 + 1) / 2 = 1442449 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5202506415013071038551686) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 11225) (by decide +kernel) (by decide +kernel) seg_1904_0 ?_
  change runQuadMassHi28 16 131072 1 1442449 1442449 5202506415013071038551686 = 5202506415013071038551686
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1905_0 : evalQuadMassHi28Seg 16 1442449 11313 = 5224058190019315987141773 := by decide +kernel
private theorem bin_1905_ok : certInv128FromL 1905 ((eps128Val (1905 - 1) + 1) / 2) ((eps128Val 1905 + 1) / 2) = 522405819001932 := by
  have hL0 : (eps128Val (1905 - 1) + 1) / 2 = 1442449 := by decide +kernel
  have hL1 : (eps128Val 1905 + 1) / 2 = 1453762 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5224058190019315987141773) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 11313) (by decide +kernel) (by decide +kernel) seg_1905_0 ?_
  change runQuadMassHi28 16 131072 1 1453762 1453762 5224058190019315987141773 = 5224058190019315987141773
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1906_0 : evalQuadMassHi28Seg 16 1453762 11402 = 5241723391340336431426992 := by decide +kernel
private theorem bin_1906_ok : certInv128FromL 1906 ((eps128Val (1906 - 1) + 1) / 2) ((eps128Val 1906 + 1) / 2) = 524172339134034 := by
  have hL0 : (eps128Val (1906 - 1) + 1) / 2 = 1453762 := by decide +kernel
  have hL1 : (eps128Val 1906 + 1) / 2 = 1465164 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5241723391340336431426992) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 11402) (by decide +kernel) (by decide +kernel) seg_1906_0 ?_
  change runQuadMassHi28 16 131072 1 1465164 1465164 5241723391340336431426992 = 5241723391340336431426992
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1907_0 : evalQuadMassHi28Seg 16 1465164 11492 = 5221208825347089839696423 := by decide +kernel
private theorem bin_1907_ok : certInv128FromL 1907 ((eps128Val (1907 - 1) + 1) / 2) ((eps128Val 1907 + 1) / 2) = 522120882534709 := by
  have hL0 : (eps128Val (1907 - 1) + 1) / 2 = 1465164 := by decide +kernel
  have hL1 : (eps128Val 1907 + 1) / 2 = 1476656 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5221208825347089839696423) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 11492) (by decide +kernel) (by decide +kernel) seg_1907_0 ?_
  change runQuadMassHi28 16 131072 1 1476656 1476656 5221208825347089839696423 = 5221208825347089839696423
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1908_0 : evalQuadMassHi28Seg 16 1476656 11581 = 5197384174284221691528697 := by decide +kernel
private theorem bin_1908_ok : certInv128FromL 1908 ((eps128Val (1908 - 1) + 1) / 2) ((eps128Val 1908 + 1) / 2) = 519738417428423 := by
  have hL0 : (eps128Val (1908 - 1) + 1) / 2 = 1476656 := by decide +kernel
  have hL1 : (eps128Val 1908 + 1) / 2 = 1488237 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5197384174284221691528697) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 11581) (by decide +kernel) (by decide +kernel) seg_1908_0 ?_
  change runQuadMassHi28 16 131072 1 1488237 1488237 5197384174284221691528697 = 5197384174284221691528697
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1909_0 : evalQuadMassHi28Seg 16 1488237 11672 = 5277588406477029405743285 := by decide +kernel
private theorem bin_1909_ok : certInv128FromL 1909 ((eps128Val (1909 - 1) + 1) / 2) ((eps128Val 1909 + 1) / 2) = 527758840647703 := by
  have hL0 : (eps128Val (1909 - 1) + 1) / 2 = 1488237 := by decide +kernel
  have hL1 : (eps128Val 1909 + 1) / 2 = 1499909 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5277588406477029405743285) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 11672) (by decide +kernel) (by decide +kernel) seg_1909_0 ?_
  change runQuadMassHi28 16 131072 1 1499909 1499909 5277588406477029405743285 = 5277588406477029405743285
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1910_0 : evalQuadMassHi28Seg 16 1499909 11764 = 5190263751467081043595558 := by decide +kernel
private theorem bin_1910_ok : certInv128FromL 1910 ((eps128Val (1910 - 1) + 1) / 2) ((eps128Val 1910 + 1) / 2) = 519026375146709 := by
  have hL0 : (eps128Val (1910 - 1) + 1) / 2 = 1499909 := by decide +kernel
  have hL1 : (eps128Val 1910 + 1) / 2 = 1511673 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5190263751467081043595558) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 11764) (by decide +kernel) (by decide +kernel) seg_1910_0 ?_
  change runQuadMassHi28 16 131072 1 1511673 1511673 5190263751467081043595558 = 5190263751467081043595558
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1911_0 : evalQuadMassHi28Seg 16 1511673 11857 = 5205677464634250457371460 := by decide +kernel
private theorem bin_1911_ok : certInv128FromL 1911 ((eps128Val (1911 - 1) + 1) / 2) ((eps128Val 1911 + 1) / 2) = 520567746463426 := by
  have hL0 : (eps128Val (1911 - 1) + 1) / 2 = 1511673 := by decide +kernel
  have hL1 : (eps128Val 1911 + 1) / 2 = 1523530 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5205677464634250457371460) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 11857) (by decide +kernel) (by decide +kernel) seg_1911_0 ?_
  change runQuadMassHi28 16 131072 1 1523530 1523530 5205677464634250457371460 = 5205677464634250457371460
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1912_0 : evalQuadMassHi28Seg 16 1523530 11949 = 5171537490407856661707646 := by decide +kernel
private theorem bin_1912_ok : certInv128FromL 1912 ((eps128Val (1912 - 1) + 1) / 2) ((eps128Val 1912 + 1) / 2) = 517153749040786 := by
  have hL0 : (eps128Val (1912 - 1) + 1) / 2 = 1523530 := by decide +kernel
  have hL1 : (eps128Val 1912 + 1) / 2 = 1535479 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5171537490407856661707646) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 11949) (by decide +kernel) (by decide +kernel) seg_1912_0 ?_
  change runQuadMassHi28 16 131072 1 1535479 1535479 5171537490407856661707646 = 5171537490407856661707646
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1913_0 : evalQuadMassHi28Seg 16 1535479 12043 = 5335950307487097403613439 := by decide +kernel
private theorem bin_1913_ok : certInv128FromL 1913 ((eps128Val (1913 - 1) + 1) / 2) ((eps128Val 1913 + 1) / 2) = 533595030748710 := by
  have hL0 : (eps128Val (1913 - 1) + 1) / 2 = 1535479 := by decide +kernel
  have hL1 : (eps128Val 1913 + 1) / 2 = 1547522 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5335950307487097403613439) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 12043) (by decide +kernel) (by decide +kernel) seg_1913_0 ?_
  change runQuadMassHi28 16 131072 1 1547522 1547522 5335950307487097403613439 = 5335950307487097403613439
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1914_0 : evalQuadMassHi28Seg 16 1547522 12137 = 5261734591170742265537221 := by decide +kernel
private theorem bin_1914_ok : certInv128FromL 1914 ((eps128Val (1914 - 1) + 1) / 2) ((eps128Val 1914 + 1) / 2) = 526173459117075 := by
  have hL0 : (eps128Val (1914 - 1) + 1) / 2 = 1547522 := by decide +kernel
  have hL1 : (eps128Val 1914 + 1) / 2 = 1559659 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5261734591170742265537221) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 12137) (by decide +kernel) (by decide +kernel) seg_1914_0 ?_
  change runQuadMassHi28 16 131072 1 1559659 1559659 5261734591170742265537221 = 5261734591170742265537221
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1915_0 : evalQuadMassHi28Seg 16 1559659 12233 = 5154021618627454902770101 := by decide +kernel
private theorem bin_1915_ok : certInv128FromL 1915 ((eps128Val (1915 - 1) + 1) / 2) ((eps128Val 1915 + 1) / 2) = 515402161862746 := by
  have hL0 : (eps128Val (1915 - 1) + 1) / 2 = 1559659 := by decide +kernel
  have hL1 : (eps128Val 1915 + 1) / 2 = 1571892 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5154021618627454902770101) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 12233) (by decide +kernel) (by decide +kernel) seg_1915_0 ?_
  change runQuadMassHi28 16 131072 1 1571892 1571892 5154021618627454902770101 = 5154021618627454902770101
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1916_0 : evalQuadMassHi28Seg 16 1571892 12328 = 5259661876633331728110989 := by decide +kernel
private theorem bin_1916_ok : certInv128FromL 1916 ((eps128Val (1916 - 1) + 1) / 2) ((eps128Val 1916 + 1) / 2) = 525966187663334 := by
  have hL0 : (eps128Val (1916 - 1) + 1) / 2 = 1571892 := by decide +kernel
  have hL1 : (eps128Val 1916 + 1) / 2 = 1584220 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5259661876633331728110989) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 12328) (by decide +kernel) (by decide +kernel) seg_1916_0 ?_
  change runQuadMassHi28 16 131072 1 1584220 1584220 5259661876633331728110989 = 5259661876633331728110989
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1917_0 : evalQuadMassHi28Seg 16 1584220 12425 = 5262657598657308645289159 := by decide +kernel
private theorem bin_1917_ok : certInv128FromL 1917 ((eps128Val (1917 - 1) + 1) / 2) ((eps128Val 1917 + 1) / 2) = 526265759865731 := by
  have hL0 : (eps128Val (1917 - 1) + 1) / 2 = 1584220 := by decide +kernel
  have hL1 : (eps128Val 1917 + 1) / 2 = 1596645 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5262657598657308645289159) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 12425) (by decide +kernel) (by decide +kernel) seg_1917_0 ?_
  change runQuadMassHi28 16 131072 1 1596645 1596645 5262657598657308645289159 = 5262657598657308645289159
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1918_0 : evalQuadMassHi28Seg 16 1596645 12523 = 5349674457564289728930428 := by decide +kernel
private theorem bin_1918_ok : certInv128FromL 1918 ((eps128Val (1918 - 1) + 1) / 2) ((eps128Val 1918 + 1) / 2) = 534967445756429 := by
  have hL0 : (eps128Val (1918 - 1) + 1) / 2 = 1596645 := by decide +kernel
  have hL1 : (eps128Val 1918 + 1) / 2 = 1609168 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5349674457564289728930428) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 12523) (by decide +kernel) (by decide +kernel) seg_1918_0 ?_
  change runQuadMassHi28 16 131072 1 1609168 1609168 5349674457564289728930428 = 5349674457564289728930428
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1919_0 : evalQuadMassHi28Seg 16 1609168 12621 = 5202826044671532104640778 := by decide +kernel
private theorem bin_1919_ok : certInv128FromL 1919 ((eps128Val (1919 - 1) + 1) / 2) ((eps128Val 1919 + 1) / 2) = 520282604467154 := by
  have hL0 : (eps128Val (1919 - 1) + 1) / 2 = 1609168 := by decide +kernel
  have hL1 : (eps128Val 1919 + 1) / 2 = 1621789 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5202826044671532104640778) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 12621) (by decide +kernel) (by decide +kernel) seg_1919_0 ?_
  change runQuadMassHi28 16 131072 1 1621789 1621789 5202826044671532104640778 = 5202826044671532104640778
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1920_0 : evalQuadMassHi28Seg 16 1621789 12720 = 5239011580590895224347457 := by decide +kernel
private theorem bin_1920_ok : certInv128FromL 1920 ((eps128Val (1920 - 1) + 1) / 2) ((eps128Val 1920 + 1) / 2) = 523901158059090 := by
  have hL0 : (eps128Val (1920 - 1) + 1) / 2 = 1621789 := by decide +kernel
  have hL1 : (eps128Val 1920 + 1) / 2 = 1634509 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 16) (sw := 131072) (fuel := 2) (m28 := 5239011580590895224347457) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 12720) (by decide +kernel) (by decide +kernel) seg_1920_0 ?_
  change runQuadMassHi28 16 131072 1 1634509 1634509 5239011580590895224347457 = 5239011580590895224347457
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1921_0 : evalQuadMassHi28Seg 64 1634509 12819 = 5177031098520299562261216 := by decide +kernel
private theorem bin_1921_ok : certInv128FromL 1921 ((eps128Val (1921 - 1) + 1) / 2) ((eps128Val 1921 + 1) / 2) = 517703109852030 := by
  have hL0 : (eps128Val (1921 - 1) + 1) / 2 = 1634509 := by decide +kernel
  have hL1 : (eps128Val 1921 + 1) / 2 = 1647328 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5177031098520299562261216) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 12819) (by decide +kernel) (by decide +kernel) seg_1921_0 ?_
  change runQuadMassHi28 64 262144 1 1647328 1647328 5177031098520299562261216 = 5177031098520299562261216
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1922_0 : evalQuadMassHi28Seg 64 1647328 12920 = 5160920107328605137867207 := by decide +kernel
private theorem bin_1922_ok : certInv128FromL 1922 ((eps128Val (1922 - 1) + 1) / 2) ((eps128Val 1922 + 1) / 2) = 516092010732861 := by
  have hL0 : (eps128Val (1922 - 1) + 1) / 2 = 1647328 := by decide +kernel
  have hL1 : (eps128Val 1922 + 1) / 2 = 1660248 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5160920107328605137867207) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 12920) (by decide +kernel) (by decide +kernel) seg_1922_0 ?_
  change runQuadMassHi28 64 262144 1 1660248 1660248 5160920107328605137867207 = 5160920107328605137867207
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1923_0 : evalQuadMassHi28Seg 64 1660248 13022 = 5198833566485807316265198 := by decide +kernel
private theorem bin_1923_ok : certInv128FromL 1923 ((eps128Val (1923 - 1) + 1) / 2) ((eps128Val 1923 + 1) / 2) = 519883356648581 := by
  have hL0 : (eps128Val (1923 - 1) + 1) / 2 = 1660248 := by decide +kernel
  have hL1 : (eps128Val 1923 + 1) / 2 = 1673270 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5198833566485807316265198) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 13022) (by decide +kernel) (by decide +kernel) seg_1923_0 ?_
  change runQuadMassHi28 64 262144 1 1673270 1673270 5198833566485807316265198 = 5198833566485807316265198
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1924_0 : evalQuadMassHi28Seg 64 1673270 13124 = 5155075849533309068729974 := by decide +kernel
private theorem bin_1924_ok : certInv128FromL 1924 ((eps128Val (1924 - 1) + 1) / 2) ((eps128Val 1924 + 1) / 2) = 515507584953331 := by
  have hL0 : (eps128Val (1924 - 1) + 1) / 2 = 1673270 := by decide +kernel
  have hL1 : (eps128Val 1924 + 1) / 2 = 1686394 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5155075849533309068729974) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 13124) (by decide +kernel) (by decide +kernel) seg_1924_0 ?_
  change runQuadMassHi28 64 262144 1 1686394 1686394 5155075849533309068729974 = 5155075849533309068729974
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1925_0 : evalQuadMassHi28Seg 64 1686394 13226 = 5197905278112403476334893 := by decide +kernel
private theorem bin_1925_ok : certInv128FromL 1925 ((eps128Val (1925 - 1) + 1) / 2) ((eps128Val 1925 + 1) / 2) = 519790527811241 := by
  have hL0 : (eps128Val (1925 - 1) + 1) / 2 = 1686394 := by decide +kernel
  have hL1 : (eps128Val 1925 + 1) / 2 = 1699620 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5197905278112403476334893) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 13226) (by decide +kernel) (by decide +kernel) seg_1925_0 ?_
  change runQuadMassHi28 64 262144 1 1699620 1699620 5197905278112403476334893 = 5197905278112403476334893
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1926_0 : evalQuadMassHi28Seg 64 1699620 13330 = 5254302340693813800477621 := by decide +kernel
private theorem bin_1926_ok : certInv128FromL 1926 ((eps128Val (1926 - 1) + 1) / 2) ((eps128Val 1926 + 1) / 2) = 525430234069382 := by
  have hL0 : (eps128Val (1926 - 1) + 1) / 2 = 1699620 := by decide +kernel
  have hL1 : (eps128Val 1926 + 1) / 2 = 1712950 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5254302340693813800477621) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 13330) (by decide +kernel) (by decide +kernel) seg_1926_0 ?_
  change runQuadMassHi28 64 262144 1 1712950 1712950 5254302340693813800477621 = 5254302340693813800477621
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1927_0 : evalQuadMassHi28Seg 64 1712950 13435 = 5245386036303111144992819 := by decide +kernel
private theorem bin_1927_ok : certInv128FromL 1927 ((eps128Val (1927 - 1) + 1) / 2) ((eps128Val 1927 + 1) / 2) = 524538603630312 := by
  have hL0 : (eps128Val (1927 - 1) + 1) / 2 = 1712950 := by decide +kernel
  have hL1 : (eps128Val 1927 + 1) / 2 = 1726385 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5245386036303111144992819) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 13435) (by decide +kernel) (by decide +kernel) seg_1927_0 ?_
  change runQuadMassHi28 64 262144 1 1726385 1726385 5245386036303111144992819 = 5245386036303111144992819
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1928_0 : evalQuadMassHi28Seg 64 1726385 13540 = 5051653382366666427432420 := by decide +kernel
private theorem bin_1928_ok : certInv128FromL 1928 ((eps128Val (1928 - 1) + 1) / 2) ((eps128Val 1928 + 1) / 2) = 505165338236667 := by
  have hL0 : (eps128Val (1928 - 1) + 1) / 2 = 1726385 := by decide +kernel
  have hL1 : (eps128Val 1928 + 1) / 2 = 1739925 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5051653382366666427432420) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 13540) (by decide +kernel) (by decide +kernel) seg_1928_0 ?_
  change runQuadMassHi28 64 262144 1 1739925 1739925 5051653382366666427432420 = 5051653382366666427432420
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1929_0 : evalQuadMassHi28Seg 64 1739925 13647 = 5086565341276644516521157 := by decide +kernel
private theorem bin_1929_ok : certInv128FromL 1929 ((eps128Val (1929 - 1) + 1) / 2) ((eps128Val 1929 + 1) / 2) = 508656534127665 := by
  have hL0 : (eps128Val (1929 - 1) + 1) / 2 = 1739925 := by decide +kernel
  have hL1 : (eps128Val 1929 + 1) / 2 = 1753572 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5086565341276644516521157) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 13647) (by decide +kernel) (by decide +kernel) seg_1929_0 ?_
  change runQuadMassHi28 64 262144 1 1753572 1753572 5086565341276644516521157 = 5086565341276644516521157
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1930_0 : evalQuadMassHi28Seg 64 1753572 13753 = 5106764575590558492701290 := by decide +kernel
private theorem bin_1930_ok : certInv128FromL 1930 ((eps128Val (1930 - 1) + 1) / 2) ((eps128Val 1930 + 1) / 2) = 510676457559056 := by
  have hL0 : (eps128Val (1930 - 1) + 1) / 2 = 1753572 := by decide +kernel
  have hL1 : (eps128Val 1930 + 1) / 2 = 1767325 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5106764575590558492701290) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 13753) (by decide +kernel) (by decide +kernel) seg_1930_0 ?_
  change runQuadMassHi28 64 262144 1 1767325 1767325 5106764575590558492701290 = 5106764575590558492701290
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1931_0 : evalQuadMassHi28Seg 64 1767325 13862 = 5109231409169729257967332 := by decide +kernel
private theorem bin_1931_ok : certInv128FromL 1931 ((eps128Val (1931 - 1) + 1) / 2) ((eps128Val 1931 + 1) / 2) = 510923140916973 := by
  have hL0 : (eps128Val (1931 - 1) + 1) / 2 = 1767325 := by decide +kernel
  have hL1 : (eps128Val 1931 + 1) / 2 = 1781187 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5109231409169729257967332) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 13862) (by decide +kernel) (by decide +kernel) seg_1931_0 ?_
  change runQuadMassHi28 64 262144 1 1781187 1781187 5109231409169729257967332 = 5109231409169729257967332
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1932_0 : evalQuadMassHi28Seg 64 1781187 13970 = 5212153978333422875038543 := by decide +kernel
private theorem bin_1932_ok : certInv128FromL 1932 ((eps128Val (1932 - 1) + 1) / 2) ((eps128Val 1932 + 1) / 2) = 521215397833343 := by
  have hL0 : (eps128Val (1932 - 1) + 1) / 2 = 1781187 := by decide +kernel
  have hL1 : (eps128Val 1932 + 1) / 2 = 1795157 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5212153978333422875038543) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 13970) (by decide +kernel) (by decide +kernel) seg_1932_0 ?_
  change runQuadMassHi28 64 262144 1 1795157 1795157 5212153978333422875038543 = 5212153978333422875038543
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1933_0 : evalQuadMassHi28Seg 64 1795157 14079 = 5304390418913239633903751 := by decide +kernel
private theorem bin_1933_ok : certInv128FromL 1933 ((eps128Val (1933 - 1) + 1) / 2) ((eps128Val 1933 + 1) / 2) = 530439041891324 := by
  have hL0 : (eps128Val (1933 - 1) + 1) / 2 = 1795157 := by decide +kernel
  have hL1 : (eps128Val 1933 + 1) / 2 = 1809236 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5304390418913239633903751) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 14079) (by decide +kernel) (by decide +kernel) seg_1933_0 ?_
  change runQuadMassHi28 64 262144 1 1809236 1809236 5304390418913239633903751 = 5304390418913239633903751
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1934_0 : evalQuadMassHi28Seg 64 1809236 14190 = 5161643064251997242228874 := by decide +kernel
private theorem bin_1934_ok : certInv128FromL 1934 ((eps128Val (1934 - 1) + 1) / 2) ((eps128Val 1934 + 1) / 2) = 516164306425200 := by
  have hL0 : (eps128Val (1934 - 1) + 1) / 2 = 1809236 := by decide +kernel
  have hL1 : (eps128Val 1934 + 1) / 2 = 1823426 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5161643064251997242228874) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 14190) (by decide +kernel) (by decide +kernel) seg_1934_0 ?_
  change runQuadMassHi28 64 262144 1 1823426 1823426 5161643064251997242228874 = 5161643064251997242228874
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1935_0 : evalQuadMassHi28Seg 64 1823426 14302 = 5099206427415757710317791 := by decide +kernel
private theorem bin_1935_ok : certInv128FromL 1935 ((eps128Val (1935 - 1) + 1) / 2) ((eps128Val 1935 + 1) / 2) = 509920642741576 := by
  have hL0 : (eps128Val (1935 - 1) + 1) / 2 = 1823426 := by decide +kernel
  have hL1 : (eps128Val 1935 + 1) / 2 = 1837728 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5099206427415757710317791) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 14302) (by decide +kernel) (by decide +kernel) seg_1935_0 ?_
  change runQuadMassHi28 64 262144 1 1837728 1837728 5099206427415757710317791 = 5099206427415757710317791
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1936_0 : evalQuadMassHi28Seg 64 1837728 14413 = 5274007864589426034578678 := by decide +kernel
private theorem bin_1936_ok : certInv128FromL 1936 ((eps128Val (1936 - 1) + 1) / 2) ((eps128Val 1936 + 1) / 2) = 527400786458943 := by
  have hL0 : (eps128Val (1936 - 1) + 1) / 2 = 1837728 := by decide +kernel
  have hL1 : (eps128Val 1936 + 1) / 2 = 1852141 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5274007864589426034578678) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 14413) (by decide +kernel) (by decide +kernel) seg_1936_0 ?_
  change runQuadMassHi28 64 262144 1 1852141 1852141 5274007864589426034578678 = 5274007864589426034578678
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1937_0 : evalQuadMassHi28Seg 64 1852141 14527 = 5243291427494114671627367 := by decide +kernel
private theorem bin_1937_ok : certInv128FromL 1937 ((eps128Val (1937 - 1) + 1) / 2) ((eps128Val 1937 + 1) / 2) = 524329142749412 := by
  have hL0 : (eps128Val (1937 - 1) + 1) / 2 = 1852141 := by decide +kernel
  have hL1 : (eps128Val 1937 + 1) / 2 = 1866668 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5243291427494114671627367) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 14527) (by decide +kernel) (by decide +kernel) seg_1937_0 ?_
  change runQuadMassHi28 64 262144 1 1866668 1866668 5243291427494114671627367 = 5243291427494114671627367
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1938_0 : evalQuadMassHi28Seg 64 1866668 14640 = 5058858490850394646824863 := by decide +kernel
private theorem bin_1938_ok : certInv128FromL 1938 ((eps128Val (1938 - 1) + 1) / 2) ((eps128Val 1938 + 1) / 2) = 505885849085040 := by
  have hL0 : (eps128Val (1938 - 1) + 1) / 2 = 1866668 := by decide +kernel
  have hL1 : (eps128Val 1938 + 1) / 2 = 1881308 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5058858490850394646824863) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 14640) (by decide +kernel) (by decide +kernel) seg_1938_0 ?_
  change runQuadMassHi28 64 262144 1 1881308 1881308 5058858490850394646824863 = 5058858490850394646824863
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1939_0 : evalQuadMassHi28Seg 64 1881308 14755 = 5117328150150993325188169 := by decide +kernel
private theorem bin_1939_ok : certInv128FromL 1939 ((eps128Val (1939 - 1) + 1) / 2) ((eps128Val 1939 + 1) / 2) = 511732815015100 := by
  have hL0 : (eps128Val (1939 - 1) + 1) / 2 = 1881308 := by decide +kernel
  have hL1 : (eps128Val 1939 + 1) / 2 = 1896063 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5117328150150993325188169) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 14755) (by decide +kernel) (by decide +kernel) seg_1939_0 ?_
  change runQuadMassHi28 64 262144 1 1896063 1896063 5117328150150993325188169 = 5117328150150993325188169
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1940_0 : evalQuadMassHi28Seg 64 1896063 14871 = 5234926631927812741937643 := by decide +kernel
private theorem bin_1940_ok : certInv128FromL 1940 ((eps128Val (1940 - 1) + 1) / 2) ((eps128Val 1940 + 1) / 2) = 523492663192782 := by
  have hL0 : (eps128Val (1940 - 1) + 1) / 2 = 1896063 := by decide +kernel
  have hL1 : (eps128Val 1940 + 1) / 2 = 1910934 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5234926631927812741937643) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 14871) (by decide +kernel) (by decide +kernel) seg_1940_0 ?_
  change runQuadMassHi28 64 262144 1 1910934 1910934 5234926631927812741937643 = 5234926631927812741937643
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1941_0 : evalQuadMassHi28Seg 64 1910934 14988 = 5150082132727366696982694 := by decide +kernel
private theorem bin_1941_ok : certInv128FromL 1941 ((eps128Val (1941 - 1) + 1) / 2) ((eps128Val 1941 + 1) / 2) = 515008213272737 := by
  have hL0 : (eps128Val (1941 - 1) + 1) / 2 = 1910934 := by decide +kernel
  have hL1 : (eps128Val 1941 + 1) / 2 = 1925922 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5150082132727366696982694) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 14988) (by decide +kernel) (by decide +kernel) seg_1941_0 ?_
  change runQuadMassHi28 64 262144 1 1925922 1925922 5150082132727366696982694 = 5150082132727366696982694
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1942_0 : evalQuadMassHi28Seg 64 1925922 15105 = 5099669507128883961904030 := by decide +kernel
private theorem bin_1942_ok : certInv128FromL 1942 ((eps128Val (1942 - 1) + 1) / 2) ((eps128Val 1942 + 1) / 2) = 509966950712889 := by
  have hL0 : (eps128Val (1942 - 1) + 1) / 2 = 1925922 := by decide +kernel
  have hL1 : (eps128Val 1942 + 1) / 2 = 1941027 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5099669507128883961904030) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 15105) (by decide +kernel) (by decide +kernel) seg_1942_0 ?_
  change runQuadMassHi28 64 262144 1 1941027 1941027 5099669507128883961904030 = 5099669507128883961904030
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1943_0 : evalQuadMassHi28Seg 64 1941027 15224 = 5190867175942840692118360 := by decide +kernel
private theorem bin_1943_ok : certInv128FromL 1943 ((eps128Val (1943 - 1) + 1) / 2) ((eps128Val 1943 + 1) / 2) = 519086717594285 := by
  have hL0 : (eps128Val (1943 - 1) + 1) / 2 = 1941027 := by decide +kernel
  have hL1 : (eps128Val 1943 + 1) / 2 = 1956251 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5190867175942840692118360) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 15224) (by decide +kernel) (by decide +kernel) seg_1943_0 ?_
  change runQuadMassHi28 64 262144 1 1956251 1956251 5190867175942840692118360 = 5190867175942840692118360
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1944_0 : evalQuadMassHi28Seg 64 1956251 15343 = 5170722410941824593465973 := by decide +kernel
private theorem bin_1944_ok : certInv128FromL 1944 ((eps128Val (1944 - 1) + 1) / 2) ((eps128Val 1944 + 1) / 2) = 517072241094183 := by
  have hL0 : (eps128Val (1944 - 1) + 1) / 2 = 1956251 := by decide +kernel
  have hL1 : (eps128Val 1944 + 1) / 2 = 1971594 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5170722410941824593465973) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 15343) (by decide +kernel) (by decide +kernel) seg_1944_0 ?_
  change runQuadMassHi28 64 262144 1 1971594 1971594 5170722410941824593465973 = 5170722410941824593465973
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1945_0 : evalQuadMassHi28Seg 64 1971594 15463 = 5090236812237986649570581 := by decide +kernel
private theorem bin_1945_ok : certInv128FromL 1945 ((eps128Val (1945 - 1) + 1) / 2) ((eps128Val 1945 + 1) / 2) = 509023681223799 := by
  have hL0 : (eps128Val (1945 - 1) + 1) / 2 = 1971594 := by decide +kernel
  have hL1 : (eps128Val 1945 + 1) / 2 = 1987057 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5090236812237986649570581) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 15463) (by decide +kernel) (by decide +kernel) seg_1945_0 ?_
  change runQuadMassHi28 64 262144 1 1987057 1987057 5090236812237986649570581 = 5090236812237986649570581
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1946_0 : evalQuadMassHi28Seg 64 1987057 15585 = 5050656673182601791369492 := by decide +kernel
private theorem bin_1946_ok : certInv128FromL 1946 ((eps128Val (1946 - 1) + 1) / 2) ((eps128Val 1946 + 1) / 2) = 505065667318261 := by
  have hL0 : (eps128Val (1946 - 1) + 1) / 2 = 1987057 := by decide +kernel
  have hL1 : (eps128Val 1946 + 1) / 2 = 2002642 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5050656673182601791369492) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 15585) (by decide +kernel) (by decide +kernel) seg_1946_0 ?_
  change runQuadMassHi28 64 262144 1 2002642 2002642 5050656673182601791369492 = 5050656673182601791369492
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1947_0 : evalQuadMassHi28Seg 64 2002642 15707 = 5217582329958103378994548 := by decide +kernel
private theorem bin_1947_ok : certInv128FromL 1947 ((eps128Val (1947 - 1) + 1) / 2) ((eps128Val 1947 + 1) / 2) = 521758232995811 := by
  have hL0 : (eps128Val (1947 - 1) + 1) / 2 = 2002642 := by decide +kernel
  have hL1 : (eps128Val 1947 + 1) / 2 = 2018349 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5217582329958103378994548) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 15707) (by decide +kernel) (by decide +kernel) seg_1947_0 ?_
  change runQuadMassHi28 64 262144 1 2018349 2018349 5217582329958103378994548 = 5217582329958103378994548
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1948_0 : evalQuadMassHi28Seg 64 2018349 15830 = 5159966768526060664249612 := by decide +kernel
private theorem bin_1948_ok : certInv128FromL 1948 ((eps128Val (1948 - 1) + 1) / 2) ((eps128Val 1948 + 1) / 2) = 515996676852607 := by
  have hL0 : (eps128Val (1948 - 1) + 1) / 2 = 2018349 := by decide +kernel
  have hL1 : (eps128Val 1948 + 1) / 2 = 2034179 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5159966768526060664249612) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 15830) (by decide +kernel) (by decide +kernel) seg_1948_0 ?_
  change runQuadMassHi28 64 262144 1 2034179 2034179 5159966768526060664249612 = 5159966768526060664249612
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1949_0 : evalQuadMassHi28Seg 64 2034179 15954 = 5168611182495359100541804 := by decide +kernel
private theorem bin_1949_ok : certInv128FromL 1949 ((eps128Val (1949 - 1) + 1) / 2) ((eps128Val 1949 + 1) / 2) = 516861118249536 := by
  have hL0 : (eps128Val (1949 - 1) + 1) / 2 = 2034179 := by decide +kernel
  have hL1 : (eps128Val 1949 + 1) / 2 = 2050133 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5168611182495359100541804) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 15954) (by decide +kernel) (by decide +kernel) seg_1949_0 ?_
  change runQuadMassHi28 64 262144 1 2050133 2050133 5168611182495359100541804 = 5168611182495359100541804
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1950_0 : evalQuadMassHi28Seg 64 2050133 16080 = 5045856715034082274416193 := by decide +kernel
private theorem bin_1950_ok : certInv128FromL 1950 ((eps128Val (1950 - 1) + 1) / 2) ((eps128Val 1950 + 1) / 2) = 504585671503409 := by
  have hL0 : (eps128Val (1950 - 1) + 1) / 2 = 2050133 := by decide +kernel
  have hL1 : (eps128Val 1950 + 1) / 2 = 2066213 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5045856715034082274416193) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 16080) (by decide +kernel) (by decide +kernel) seg_1950_0 ?_
  change runQuadMassHi28 64 262144 1 2066213 2066213 5045856715034082274416193 = 5045856715034082274416193
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1951_0 : evalQuadMassHi28Seg 64 2066213 16205 = 5170069353026385752157587 := by decide +kernel
private theorem bin_1951_ok : certInv128FromL 1951 ((eps128Val (1951 - 1) + 1) / 2) ((eps128Val 1951 + 1) / 2) = 517006935302639 := by
  have hL0 : (eps128Val (1951 - 1) + 1) / 2 = 2066213 := by decide +kernel
  have hL1 : (eps128Val 1951 + 1) / 2 = 2082418 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5170069353026385752157587) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 16205) (by decide +kernel) (by decide +kernel) seg_1951_0 ?_
  change runQuadMassHi28 64 262144 1 2082418 2082418 5170069353026385752157587 = 5170069353026385752157587
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1952_0 : evalQuadMassHi28Seg 64 2082418 16333 = 5130054574676575054696080 := by decide +kernel
private theorem bin_1952_ok : certInv128FromL 1952 ((eps128Val (1952 - 1) + 1) / 2) ((eps128Val 1952 + 1) / 2) = 513005457467658 := by
  have hL0 : (eps128Val (1952 - 1) + 1) / 2 = 2082418 := by decide +kernel
  have hL1 : (eps128Val 1952 + 1) / 2 = 2098751 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5130054574676575054696080) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 16333) (by decide +kernel) (by decide +kernel) seg_1952_0 ?_
  change runQuadMassHi28 64 262144 1 2098751 2098751 5130054574676575054696080 = 5130054574676575054696080
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1953_0 : evalQuadMassHi28Seg 64 2098751 16460 = 5121167082103385552016169 := by decide +kernel
private theorem bin_1953_ok : certInv128FromL 1953 ((eps128Val (1953 - 1) + 1) / 2) ((eps128Val 1953 + 1) / 2) = 512116708210339 := by
  have hL0 : (eps128Val (1953 - 1) + 1) / 2 = 2098751 := by decide +kernel
  have hL1 : (eps128Val 1953 + 1) / 2 = 2115211 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5121167082103385552016169) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 16460) (by decide +kernel) (by decide +kernel) seg_1953_0 ?_
  change runQuadMassHi28 64 262144 1 2115211 2115211 5121167082103385552016169 = 5121167082103385552016169
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1954_0 : evalQuadMassHi28Seg 64 2115211 16590 = 5102316814721447878097459 := by decide +kernel
private theorem bin_1954_ok : certInv128FromL 1954 ((eps128Val (1954 - 1) + 1) / 2) ((eps128Val 1954 + 1) / 2) = 510231681472145 := by
  have hL0 : (eps128Val (1954 - 1) + 1) / 2 = 2115211 := by decide +kernel
  have hL1 : (eps128Val 1954 + 1) / 2 = 2131801 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5102316814721447878097459) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 16590) (by decide +kernel) (by decide +kernel) seg_1954_0 ?_
  change runQuadMassHi28 64 262144 1 2131801 2131801 5102316814721447878097459 = 5102316814721447878097459
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1955_0 : evalQuadMassHi28Seg 64 2131801 16720 = 5023031539384516677215615 := by decide +kernel
private theorem bin_1955_ok : certInv128FromL 1955 ((eps128Val (1955 - 1) + 1) / 2) ((eps128Val 1955 + 1) / 2) = 502303153938452 := by
  have hL0 : (eps128Val (1955 - 1) + 1) / 2 = 2131801 := by decide +kernel
  have hL1 : (eps128Val 1955 + 1) / 2 = 2148521 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5023031539384516677215615) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 16720) (by decide +kernel) (by decide +kernel) seg_1955_0 ?_
  change runQuadMassHi28 64 262144 1 2148521 2148521 5023031539384516677215615 = 5023031539384516677215615
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1956_0 : evalQuadMassHi28Seg 64 2148521 16851 = 5118405924079280699222036 := by decide +kernel
private theorem bin_1956_ok : certInv128FromL 1956 ((eps128Val (1956 - 1) + 1) / 2) ((eps128Val 1956 + 1) / 2) = 511840592407929 := by
  have hL0 : (eps128Val (1956 - 1) + 1) / 2 = 2148521 := by decide +kernel
  have hL1 : (eps128Val 1956 + 1) / 2 = 2165372 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5118405924079280699222036) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 16851) (by decide +kernel) (by decide +kernel) seg_1956_0 ?_
  change runQuadMassHi28 64 262144 1 2165372 2165372 5118405924079280699222036 = 5118405924079280699222036
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1957_0 : evalQuadMassHi28Seg 64 2165372 16983 = 5039495886929519372296043 := by decide +kernel
private theorem bin_1957_ok : certInv128FromL 1957 ((eps128Val (1957 - 1) + 1) / 2) ((eps128Val 1957 + 1) / 2) = 503949588692952 := by
  have hL0 : (eps128Val (1957 - 1) + 1) / 2 = 2165372 := by decide +kernel
  have hL1 : (eps128Val 1957 + 1) / 2 = 2182355 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5039495886929519372296043) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 16983) (by decide +kernel) (by decide +kernel) seg_1957_0 ?_
  change runQuadMassHi28 64 262144 1 2182355 2182355 5039495886929519372296043 = 5039495886929519372296043
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1958_0 : evalQuadMassHi28Seg 64 2182355 17117 = 5096291329252329868596912 := by decide +kernel
private theorem bin_1958_ok : certInv128FromL 1958 ((eps128Val (1958 - 1) + 1) / 2) ((eps128Val 1958 + 1) / 2) = 509629132925233 := by
  have hL0 : (eps128Val (1958 - 1) + 1) / 2 = 2182355 := by decide +kernel
  have hL1 : (eps128Val 1958 + 1) / 2 = 2199472 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5096291329252329868596912) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 17117) (by decide +kernel) (by decide +kernel) seg_1958_0 ?_
  change runQuadMassHi28 64 262144 1 2199472 2199472 5096291329252329868596912 = 5096291329252329868596912
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1959_0 : evalQuadMassHi28Seg 64 2199472 17251 = 5183129136147607769114558 := by decide +kernel
private theorem bin_1959_ok : certInv128FromL 1959 ((eps128Val (1959 - 1) + 1) / 2) ((eps128Val 1959 + 1) / 2) = 518312913614761 := by
  have hL0 : (eps128Val (1959 - 1) + 1) / 2 = 2199472 := by decide +kernel
  have hL1 : (eps128Val 1959 + 1) / 2 = 2216723 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5183129136147607769114558) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 17251) (by decide +kernel) (by decide +kernel) seg_1959_0 ?_
  change runQuadMassHi28 64 262144 1 2216723 2216723 5183129136147607769114558 = 5183129136147607769114558
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1960_0 : evalQuadMassHi28Seg 64 2216723 17385 = 5187938321005344495378150 := by decide +kernel
private theorem bin_1960_ok : certInv128FromL 1960 ((eps128Val (1960 - 1) + 1) / 2) ((eps128Val 1960 + 1) / 2) = 518793832100535 := by
  have hL0 : (eps128Val (1960 - 1) + 1) / 2 = 2216723 := by decide +kernel
  have hL1 : (eps128Val 1960 + 1) / 2 = 2234108 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5187938321005344495378150) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 17385) (by decide +kernel) (by decide +kernel) seg_1960_0 ?_
  change runQuadMassHi28 64 262144 1 2234108 2234108 5187938321005344495378150 = 5187938321005344495378150
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1961_0 : evalQuadMassHi28Seg 64 2234108 17523 = 5131875499815184312331484 := by decide +kernel
private theorem bin_1961_ok : certInv128FromL 1961 ((eps128Val (1961 - 1) + 1) / 2) ((eps128Val 1961 + 1) / 2) = 513187549981519 := by
  have hL0 : (eps128Val (1961 - 1) + 1) / 2 = 2234108 := by decide +kernel
  have hL1 : (eps128Val 1961 + 1) / 2 = 2251631 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5131875499815184312331484) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 17523) (by decide +kernel) (by decide +kernel) seg_1961_0 ?_
  change runQuadMassHi28 64 262144 1 2251631 2251631 5131875499815184312331484 = 5131875499815184312331484
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1962_0 : evalQuadMassHi28Seg 64 2251631 17660 = 4996874344544555460496131 := by decide +kernel
private theorem bin_1962_ok : certInv128FromL 1962 ((eps128Val (1962 - 1) + 1) / 2) ((eps128Val 1962 + 1) / 2) = 499687434454456 := by
  have hL0 : (eps128Val (1962 - 1) + 1) / 2 = 2251631 := by decide +kernel
  have hL1 : (eps128Val 1962 + 1) / 2 = 2269291 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4996874344544555460496131) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 17660) (by decide +kernel) (by decide +kernel) seg_1962_0 ?_
  change runQuadMassHi28 64 262144 1 2269291 2269291 4996874344544555460496131 = 4996874344544555460496131
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1963_0 : evalQuadMassHi28Seg 64 2269291 17798 = 5115997548079712867588413 := by decide +kernel
private theorem bin_1963_ok : certInv128FromL 1963 ((eps128Val (1963 - 1) + 1) / 2) ((eps128Val 1963 + 1) / 2) = 511599754807972 := by
  have hL0 : (eps128Val (1963 - 1) + 1) / 2 = 2269291 := by decide +kernel
  have hL1 : (eps128Val 1963 + 1) / 2 = 2287089 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5115997548079712867588413) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 17798) (by decide +kernel) (by decide +kernel) seg_1963_0 ?_
  change runQuadMassHi28 64 262144 1 2287089 2287089 5115997548079712867588413 = 5115997548079712867588413
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1964_0 : evalQuadMassHi28Seg 64 2287089 17938 = 5124025256706129633752447 := by decide +kernel
private theorem bin_1964_ok : certInv128FromL 1964 ((eps128Val (1964 - 1) + 1) / 2) ((eps128Val 1964 + 1) / 2) = 512402525670613 := by
  have hL0 : (eps128Val (1964 - 1) + 1) / 2 = 2287089 := by decide +kernel
  have hL1 : (eps128Val 1964 + 1) / 2 = 2305027 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5124025256706129633752447) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 17938) (by decide +kernel) (by decide +kernel) seg_1964_0 ?_
  change runQuadMassHi28 64 262144 1 2305027 2305027 5124025256706129633752447 = 5124025256706129633752447
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1965_0 : evalQuadMassHi28Seg 64 2305027 18078 = 5056130908284695252789106 := by decide +kernel
private theorem bin_1965_ok : certInv128FromL 1965 ((eps128Val (1965 - 1) + 1) / 2) ((eps128Val 1965 + 1) / 2) = 505613090828470 := by
  have hL0 : (eps128Val (1965 - 1) + 1) / 2 = 2305027 := by decide +kernel
  have hL1 : (eps128Val 1965 + 1) / 2 = 2323105 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5056130908284695252789106) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 18078) (by decide +kernel) (by decide +kernel) seg_1965_0 ?_
  change runQuadMassHi28 64 262144 1 2323105 2323105 5056130908284695252789106 = 5056130908284695252789106
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1966_0 : evalQuadMassHi28Seg 64 2323105 18221 = 5104435480639207510354510 := by decide +kernel
private theorem bin_1966_ok : certInv128FromL 1966 ((eps128Val (1966 - 1) + 1) / 2) ((eps128Val 1966 + 1) / 2) = 510443548063921 := by
  have hL0 : (eps128Val (1966 - 1) + 1) / 2 = 2323105 := by decide +kernel
  have hL1 : (eps128Val 1966 + 1) / 2 = 2341326 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5104435480639207510354510) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 18221) (by decide +kernel) (by decide +kernel) seg_1966_0 ?_
  change runQuadMassHi28 64 262144 1 2341326 2341326 5104435480639207510354510 = 5104435480639207510354510
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1967_0 : evalQuadMassHi28Seg 64 2341326 18363 = 5115966617530353097479869 := by decide +kernel
private theorem bin_1967_ok : certInv128FromL 1967 ((eps128Val (1967 - 1) + 1) / 2) ((eps128Val 1967 + 1) / 2) = 511596661753036 := by
  have hL0 : (eps128Val (1967 - 1) + 1) / 2 = 2341326 := by decide +kernel
  have hL1 : (eps128Val 1967 + 1) / 2 = 2359689 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5115966617530353097479869) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 18363) (by decide +kernel) (by decide +kernel) seg_1967_0 ?_
  change runQuadMassHi28 64 262144 1 2359689 2359689 5115966617530353097479869 = 5115966617530353097479869
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1968_0 : evalQuadMassHi28Seg 64 2359689 18507 = 5040370455448043805411458 := by decide +kernel
private theorem bin_1968_ok : certInv128FromL 1968 ((eps128Val (1968 - 1) + 1) / 2) ((eps128Val 1968 + 1) / 2) = 504037045544805 := by
  have hL0 : (eps128Val (1968 - 1) + 1) / 2 = 2359689 := by decide +kernel
  have hL1 : (eps128Val 1968 + 1) / 2 = 2378196 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5040370455448043805411458) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 18507) (by decide +kernel) (by decide +kernel) seg_1968_0 ?_
  change runQuadMassHi28 64 262144 1 2378196 2378196 5040370455448043805411458 = 5040370455448043805411458
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1969_0 : evalQuadMassHi28Seg 64 2378196 18653 = 5032597743498260622632711 := by decide +kernel
private theorem bin_1969_ok : certInv128FromL 1969 ((eps128Val (1969 - 1) + 1) / 2) ((eps128Val 1969 + 1) / 2) = 503259774349827 := by
  have hL0 : (eps128Val (1969 - 1) + 1) / 2 = 2378196 := by decide +kernel
  have hL1 : (eps128Val 1969 + 1) / 2 = 2396849 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5032597743498260622632711) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 18653) (by decide +kernel) (by decide +kernel) seg_1969_0 ?_
  change runQuadMassHi28 64 262144 1 2396849 2396849 5032597743498260622632711 = 5032597743498260622632711
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1970_0 : evalQuadMassHi28Seg 64 2396849 18798 = 5064138201958129907518792 := by decide +kernel
private theorem bin_1970_ok : certInv128FromL 1970 ((eps128Val (1970 - 1) + 1) / 2) ((eps128Val 1970 + 1) / 2) = 506413820195813 := by
  have hL0 : (eps128Val (1970 - 1) + 1) / 2 = 2396849 := by decide +kernel
  have hL1 : (eps128Val 1970 + 1) / 2 = 2415647 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5064138201958129907518792) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 18798) (by decide +kernel) (by decide +kernel) seg_1970_0 ?_
  change runQuadMassHi28 64 262144 1 2415647 2415647 5064138201958129907518792 = 5064138201958129907518792
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1971_0 : evalQuadMassHi28Seg 64 2415647 18946 = 5148262208706049266566352 := by decide +kernel
private theorem bin_1971_ok : certInv128FromL 1971 ((eps128Val (1971 - 1) + 1) / 2) ((eps128Val 1971 + 1) / 2) = 514826220870605 := by
  have hL0 : (eps128Val (1971 - 1) + 1) / 2 = 2415647 := by decide +kernel
  have hL1 : (eps128Val 1971 + 1) / 2 = 2434593 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5148262208706049266566352) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 18946) (by decide +kernel) (by decide +kernel) seg_1971_0 ?_
  change runQuadMassHi28 64 262144 1 2434593 2434593 5148262208706049266566352 = 5148262208706049266566352
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1972_0 : evalQuadMassHi28Seg 64 2434593 19095 = 5146889173390384941575553 := by decide +kernel
private theorem bin_1972_ok : certInv128FromL 1972 ((eps128Val (1972 - 1) + 1) / 2) ((eps128Val 1972 + 1) / 2) = 514688917339039 := by
  have hL0 : (eps128Val (1972 - 1) + 1) / 2 = 2434593 := by decide +kernel
  have hL1 : (eps128Val 1972 + 1) / 2 = 2453688 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5146889173390384941575553) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 19095) (by decide +kernel) (by decide +kernel) seg_1972_0 ?_
  change runQuadMassHi28 64 262144 1 2453688 2453688 5146889173390384941575553 = 5146889173390384941575553
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1973_0 : evalQuadMassHi28Seg 64 2453688 19245 = 5066264792195611443534202 := by decide +kernel
private theorem bin_1973_ok : certInv128FromL 1973 ((eps128Val (1973 - 1) + 1) / 2) ((eps128Val 1973 + 1) / 2) = 506626479219562 := by
  have hL0 : (eps128Val (1973 - 1) + 1) / 2 = 2453688 := by decide +kernel
  have hL1 : (eps128Val 1973 + 1) / 2 = 2472933 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5066264792195611443534202) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 19245) (by decide +kernel) (by decide +kernel) seg_1973_0 ?_
  change runQuadMassHi28 64 262144 1 2472933 2472933 5066264792195611443534202 = 5066264792195611443534202
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1974_0 : evalQuadMassHi28Seg 64 2472933 19395 = 5107510483196045676391008 := by decide +kernel
private theorem bin_1974_ok : certInv128FromL 1974 ((eps128Val (1974 - 1) + 1) / 2) ((eps128Val 1974 + 1) / 2) = 510751048319605 := by
  have hL0 : (eps128Val (1974 - 1) + 1) / 2 = 2472933 := by decide +kernel
  have hL1 : (eps128Val 1974 + 1) / 2 = 2492328 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5107510483196045676391008) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 19395) (by decide +kernel) (by decide +kernel) seg_1974_0 ?_
  change runQuadMassHi28 64 262144 1 2492328 2492328 5107510483196045676391008 = 5107510483196045676391008
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1975_0 : evalQuadMassHi28Seg 64 2492328 19548 = 5041966572625020166956795 := by decide +kernel
private theorem bin_1975_ok : certInv128FromL 1975 ((eps128Val (1975 - 1) + 1) / 2) ((eps128Val 1975 + 1) / 2) = 504196657262503 := by
  have hL0 : (eps128Val (1975 - 1) + 1) / 2 = 2492328 := by decide +kernel
  have hL1 : (eps128Val 1975 + 1) / 2 = 2511876 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5041966572625020166956795) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 19548) (by decide +kernel) (by decide +kernel) seg_1975_0 ?_
  change runQuadMassHi28 64 262144 1 2511876 2511876 5041966572625020166956795 = 5041966572625020166956795
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1976_0 : evalQuadMassHi28Seg 64 2511876 19701 = 5073937013131931763238403 := by decide +kernel
private theorem bin_1976_ok : certInv128FromL 1976 ((eps128Val (1976 - 1) + 1) / 2) ((eps128Val 1976 + 1) / 2) = 507393701313194 := by
  have hL0 : (eps128Val (1976 - 1) + 1) / 2 = 2511876 := by decide +kernel
  have hL1 : (eps128Val 1976 + 1) / 2 = 2531577 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5073937013131931763238403) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 19701) (by decide +kernel) (by decide +kernel) seg_1976_0 ?_
  change runQuadMassHi28 64 262144 1 2531577 2531577 5073937013131931763238403 = 5073937013131931763238403
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1977_0 : evalQuadMassHi28Seg 64 2531577 19855 = 5048177213909887886879255 := by decide +kernel
private theorem bin_1977_ok : certInv128FromL 1977 ((eps128Val (1977 - 1) + 1) / 2) ((eps128Val 1977 + 1) / 2) = 504817721390989 := by
  have hL0 : (eps128Val (1977 - 1) + 1) / 2 = 2531577 := by decide +kernel
  have hL1 : (eps128Val 1977 + 1) / 2 = 2551432 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5048177213909887886879255) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 19855) (by decide +kernel) (by decide +kernel) seg_1977_0 ?_
  change runQuadMassHi28 64 262144 1 2551432 2551432 5048177213909887886879255 = 5048177213909887886879255
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1978_0 : evalQuadMassHi28Seg 64 2551432 20011 = 5059552152019194027691344 := by decide +kernel
private theorem bin_1978_ok : certInv128FromL 1978 ((eps128Val (1978 - 1) + 1) / 2) ((eps128Val 1978 + 1) / 2) = 505955215201920 := by
  have hL0 : (eps128Val (1978 - 1) + 1) / 2 = 2551432 := by decide +kernel
  have hL1 : (eps128Val 1978 + 1) / 2 = 2571443 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5059552152019194027691344) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 20011) (by decide +kernel) (by decide +kernel) seg_1978_0 ?_
  change runQuadMassHi28 64 262144 1 2571443 2571443 5059552152019194027691344 = 5059552152019194027691344
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1979_0 : evalQuadMassHi28Seg 64 2571443 20168 = 4991324122611110122460356 := by decide +kernel
private theorem bin_1979_ok : certInv128FromL 1979 ((eps128Val (1979 - 1) + 1) / 2) ((eps128Val 1979 + 1) / 2) = 499132412261112 := by
  have hL0 : (eps128Val (1979 - 1) + 1) / 2 = 2571443 := by decide +kernel
  have hL1 : (eps128Val 1979 + 1) / 2 = 2591611 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4991324122611110122460356) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 20168) (by decide +kernel) (by decide +kernel) seg_1979_0 ?_
  change runQuadMassHi28 64 262144 1 2591611 2591611 4991324122611110122460356 = 4991324122611110122460356
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1980_0 : evalQuadMassHi28Seg 64 2591611 20326 = 5077338948881562566650120 := by decide +kernel
private theorem bin_1980_ok : certInv128FromL 1980 ((eps128Val (1980 - 1) + 1) / 2) ((eps128Val 1980 + 1) / 2) = 507733894888157 := by
  have hL0 : (eps128Val (1980 - 1) + 1) / 2 = 2591611 := by decide +kernel
  have hL1 : (eps128Val 1980 + 1) / 2 = 2611937 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5077338948881562566650120) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 20326) (by decide +kernel) (by decide +kernel) seg_1980_0 ?_
  change runQuadMassHi28 64 262144 1 2611937 2611937 5077338948881562566650120 = 5077338948881562566650120
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1981_0 : evalQuadMassHi28Seg 64 2611937 20486 = 5102640314094803890113170 := by decide +kernel
private theorem bin_1981_ok : certInv128FromL 1981 ((eps128Val (1981 - 1) + 1) / 2) ((eps128Val 1981 + 1) / 2) = 510264031409481 := by
  have hL0 : (eps128Val (1981 - 1) + 1) / 2 = 2611937 := by decide +kernel
  have hL1 : (eps128Val 1981 + 1) / 2 = 2632423 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5102640314094803890113170) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 20486) (by decide +kernel) (by decide +kernel) seg_1981_0 ?_
  change runQuadMassHi28 64 262144 1 2632423 2632423 5102640314094803890113170 = 5102640314094803890113170
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1982_0 : evalQuadMassHi28Seg 64 2632423 20646 = 5053344510298267894698217 := by decide +kernel
private theorem bin_1982_ok : certInv128FromL 1982 ((eps128Val (1982 - 1) + 1) / 2) ((eps128Val 1982 + 1) / 2) = 505334451029827 := by
  have hL0 : (eps128Val (1982 - 1) + 1) / 2 = 2632423 := by decide +kernel
  have hL1 : (eps128Val 1982 + 1) / 2 = 2653069 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5053344510298267894698217) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 20646) (by decide +kernel) (by decide +kernel) seg_1982_0 ?_
  change runQuadMassHi28 64 262144 1 2653069 2653069 5053344510298267894698217 = 5053344510298267894698217
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1983_0 : evalQuadMassHi28Seg 64 2653069 20809 = 5040253921840294462732442 := by decide +kernel
private theorem bin_1983_ok : certInv128FromL 1983 ((eps128Val (1983 - 1) + 1) / 2) ((eps128Val 1983 + 1) / 2) = 504025392184030 := by
  have hL0 : (eps128Val (1983 - 1) + 1) / 2 = 2653069 := by decide +kernel
  have hL1 : (eps128Val 1983 + 1) / 2 = 2673878 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5040253921840294462732442) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 20809) (by decide +kernel) (by decide +kernel) seg_1983_0 ?_
  change runQuadMassHi28 64 262144 1 2673878 2673878 5040253921840294462732442 = 5040253921840294462732442
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1984_0 : evalQuadMassHi28Seg 64 2673878 20971 = 5045737027685231420896277 := by decide +kernel
private theorem bin_1984_ok : certInv128FromL 1984 ((eps128Val (1984 - 1) + 1) / 2) ((eps128Val 1984 + 1) / 2) = 504573702768524 := by
  have hL0 : (eps128Val (1984 - 1) + 1) / 2 = 2673878 := by decide +kernel
  have hL1 : (eps128Val 1984 + 1) / 2 = 2694849 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5045737027685231420896277) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 20971) (by decide +kernel) (by decide +kernel) seg_1984_0 ?_
  change runQuadMassHi28 64 262144 1 2694849 2694849 5045737027685231420896277 = 5045737027685231420896277
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1985_0 : evalQuadMassHi28Seg 64 2694849 21136 = 5013909032823224408635182 := by decide +kernel
private theorem bin_1985_ok : certInv128FromL 1985 ((eps128Val (1985 - 1) + 1) / 2) ((eps128Val 1985 + 1) / 2) = 501390903282323 := by
  have hL0 : (eps128Val (1985 - 1) + 1) / 2 = 2694849 := by decide +kernel
  have hL1 : (eps128Val 1985 + 1) / 2 = 2715985 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5013909032823224408635182) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 21136) (by decide +kernel) (by decide +kernel) seg_1985_0 ?_
  change runQuadMassHi28 64 262144 1 2715985 2715985 5013909032823224408635182 = 5013909032823224408635182
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1986_0 : evalQuadMassHi28Seg 64 2715985 21302 = 5039204173021848349233068 := by decide +kernel
private theorem bin_1986_ok : certInv128FromL 1986 ((eps128Val (1986 - 1) + 1) / 2) ((eps128Val 1986 + 1) / 2) = 503920417302185 := by
  have hL0 : (eps128Val (1986 - 1) + 1) / 2 = 2715985 := by decide +kernel
  have hL1 : (eps128Val 1986 + 1) / 2 = 2737287 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5039204173021848349233068) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 21302) (by decide +kernel) (by decide +kernel) seg_1986_0 ?_
  change runQuadMassHi28 64 262144 1 2737287 2737287 5039204173021848349233068 = 5039204173021848349233068
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1987_0 : evalQuadMassHi28Seg 64 2737287 21469 = 5005396311690957707072128 := by decide +kernel
private theorem bin_1987_ok : certInv128FromL 1987 ((eps128Val (1987 - 1) + 1) / 2) ((eps128Val 1987 + 1) / 2) = 500539631169096 := by
  have hL0 : (eps128Val (1987 - 1) + 1) / 2 = 2737287 := by decide +kernel
  have hL1 : (eps128Val 1987 + 1) / 2 = 2758756 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5005396311690957707072128) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 21469) (by decide +kernel) (by decide +kernel) seg_1987_0 ?_
  change runQuadMassHi28 64 262144 1 2758756 2758756 5005396311690957707072128 = 5005396311690957707072128
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1988_0 : evalQuadMassHi28Seg 64 2758756 21637 = 4968216712165407065376229 := by decide +kernel
private theorem bin_1988_ok : certInv128FromL 1988 ((eps128Val (1988 - 1) + 1) / 2) ((eps128Val 1988 + 1) / 2) = 496821671216541 := by
  have hL0 : (eps128Val (1988 - 1) + 1) / 2 = 2758756 := by decide +kernel
  have hL1 : (eps128Val 1988 + 1) / 2 = 2780393 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4968216712165407065376229) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 21637) (by decide +kernel) (by decide +kernel) seg_1988_0 ?_
  change runQuadMassHi28 64 262144 1 2780393 2780393 4968216712165407065376229 = 4968216712165407065376229
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1989_0 : evalQuadMassHi28Seg 64 2780393 21807 = 5022845948596403532965200 := by decide +kernel
private theorem bin_1989_ok : certInv128FromL 1989 ((eps128Val (1989 - 1) + 1) / 2) ((eps128Val 1989 + 1) / 2) = 502284594859641 := by
  have hL0 : (eps128Val (1989 - 1) + 1) / 2 = 2780393 := by decide +kernel
  have hL1 : (eps128Val 1989 + 1) / 2 = 2802200 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5022845948596403532965200) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 21807) (by decide +kernel) (by decide +kernel) seg_1989_0 ?_
  change runQuadMassHi28 64 262144 1 2802200 2802200 5022845948596403532965200 = 5022845948596403532965200
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1990_0 : evalQuadMassHi28Seg 64 2802200 21978 = 4989060537223139959664747 := by decide +kernel
private theorem bin_1990_ok : certInv128FromL 1990 ((eps128Val (1990 - 1) + 1) / 2) ((eps128Val 1990 + 1) / 2) = 498906053722314 := by
  have hL0 : (eps128Val (1990 - 1) + 1) / 2 = 2802200 := by decide +kernel
  have hL1 : (eps128Val 1990 + 1) / 2 = 2824178 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4989060537223139959664747) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 21978) (by decide +kernel) (by decide +kernel) seg_1990_0 ?_
  change runQuadMassHi28 64 262144 1 2824178 2824178 4989060537223139959664747 = 4989060537223139959664747
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1991_0 : evalQuadMassHi28Seg 64 2824178 22150 = 4995933872867722541749374 := by decide +kernel
private theorem bin_1991_ok : certInv128FromL 1991 ((eps128Val (1991 - 1) + 1) / 2) ((eps128Val 1991 + 1) / 2) = 499593387286773 := by
  have hL0 : (eps128Val (1991 - 1) + 1) / 2 = 2824178 := by decide +kernel
  have hL1 : (eps128Val 1991 + 1) / 2 = 2846328 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4995933872867722541749374) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 22150) (by decide +kernel) (by decide +kernel) seg_1991_0 ?_
  change runQuadMassHi28 64 262144 1 2846328 2846328 4995933872867722541749374 = 4995933872867722541749374
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1992_0 : evalQuadMassHi28Seg 64 2846328 22324 = 5037905320246061034405247 := by decide +kernel
private theorem bin_1992_ok : certInv128FromL 1992 ((eps128Val (1992 - 1) + 1) / 2) ((eps128Val 1992 + 1) / 2) = 503790532024607 := by
  have hL0 : (eps128Val (1992 - 1) + 1) / 2 = 2846328 := by decide +kernel
  have hL1 : (eps128Val 1992 + 1) / 2 = 2868652 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5037905320246061034405247) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 22324) (by decide +kernel) (by decide +kernel) seg_1992_0 ?_
  change runQuadMassHi28 64 262144 1 2868652 2868652 5037905320246061034405247 = 5037905320246061034405247
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1993_0 : evalQuadMassHi28Seg 64 2868652 22499 = 4986480285224245482015235 := by decide +kernel
private theorem bin_1993_ok : certInv128FromL 1993 ((eps128Val (1993 - 1) + 1) / 2) ((eps128Val 1993 + 1) / 2) = 498648028522425 := by
  have hL0 : (eps128Val (1993 - 1) + 1) / 2 = 2868652 := by decide +kernel
  have hL1 : (eps128Val 1993 + 1) / 2 = 2891151 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4986480285224245482015235) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 22499) (by decide +kernel) (by decide +kernel) seg_1993_0 ?_
  change runQuadMassHi28 64 262144 1 2891151 2891151 4986480285224245482015235 = 4986480285224245482015235
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1994_0 : evalQuadMassHi28Seg 64 2891151 22676 = 4982019802913798723387009 := by decide +kernel
private theorem bin_1994_ok : certInv128FromL 1994 ((eps128Val (1994 - 1) + 1) / 2) ((eps128Val 1994 + 1) / 2) = 498201980291380 := by
  have hL0 : (eps128Val (1994 - 1) + 1) / 2 = 2891151 := by decide +kernel
  have hL1 : (eps128Val 1994 + 1) / 2 = 2913827 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4982019802913798723387009) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 22676) (by decide +kernel) (by decide +kernel) seg_1994_0 ?_
  change runQuadMassHi28 64 262144 1 2913827 2913827 4982019802913798723387009 = 4982019802913798723387009
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1995_0 : evalQuadMassHi28Seg 64 2913827 22853 = 5030335888904918470539614 := by decide +kernel
private theorem bin_1995_ok : certInv128FromL 1995 ((eps128Val (1995 - 1) + 1) / 2) ((eps128Val 1995 + 1) / 2) = 503033588890492 := by
  have hL0 : (eps128Val (1995 - 1) + 1) / 2 = 2913827 := by decide +kernel
  have hL1 : (eps128Val 1995 + 1) / 2 = 2936680 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5030335888904918470539614) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 22853) (by decide +kernel) (by decide +kernel) seg_1995_0 ?_
  change runQuadMassHi28 64 262144 1 2936680 2936680 5030335888904918470539614 = 5030335888904918470539614
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1996_0 : evalQuadMassHi28Seg 64 2936680 23033 = 5094573982496201859658415 := by decide +kernel
private theorem bin_1996_ok : certInv128FromL 1996 ((eps128Val (1996 - 1) + 1) / 2) ((eps128Val 1996 + 1) / 2) = 509457398249621 := by
  have hL0 : (eps128Val (1996 - 1) + 1) / 2 = 2936680 := by decide +kernel
  have hL1 : (eps128Val 1996 + 1) / 2 = 2959713 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5094573982496201859658415) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 23033) (by decide +kernel) (by decide +kernel) seg_1996_0 ?_
  change runQuadMassHi28 64 262144 1 2959713 2959713 5094573982496201859658415 = 5094573982496201859658415
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1997_0 : evalQuadMassHi28Seg 64 2959713 23213 = 5023146219324205284542212 := by decide +kernel
private theorem bin_1997_ok : certInv128FromL 1997 ((eps128Val (1997 - 1) + 1) / 2) ((eps128Val 1997 + 1) / 2) = 502314621932421 := by
  have hL0 : (eps128Val (1997 - 1) + 1) / 2 = 2959713 := by decide +kernel
  have hL1 : (eps128Val 1997 + 1) / 2 = 2982926 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5023146219324205284542212) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 23213) (by decide +kernel) (by decide +kernel) seg_1997_0 ?_
  change runQuadMassHi28 64 262144 1 2982926 2982926 5023146219324205284542212 = 5023146219324205284542212
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1998_0 : evalQuadMassHi28Seg 64 2982926 23396 = 4992110281798824575936396 := by decide +kernel
private theorem bin_1998_ok : certInv128FromL 1998 ((eps128Val (1998 - 1) + 1) / 2) ((eps128Val 1998 + 1) / 2) = 499211028179883 := by
  have hL0 : (eps128Val (1998 - 1) + 1) / 2 = 2982926 := by decide +kernel
  have hL1 : (eps128Val 1998 + 1) / 2 = 3006322 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4992110281798824575936396) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 23396) (by decide +kernel) (by decide +kernel) seg_1998_0 ?_
  change runQuadMassHi28 64 262144 1 3006322 3006322 4992110281798824575936396 = 4992110281798824575936396
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_1999_0 : evalQuadMassHi28Seg 64 3006322 23578 = 4994832438333668567682462 := by decide +kernel
private theorem bin_1999_ok : certInv128FromL 1999 ((eps128Val (1999 - 1) + 1) / 2) ((eps128Val 1999 + 1) / 2) = 499483243833367 := by
  have hL0 : (eps128Val (1999 - 1) + 1) / 2 = 3006322 := by decide +kernel
  have hL1 : (eps128Val 1999 + 1) / 2 = 3029900 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4994832438333668567682462) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 23578) (by decide +kernel) (by decide +kernel) seg_1999_0 ?_
  change runQuadMassHi28 64 262144 1 3029900 3029900 4994832438333668567682462 = 4994832438333668567682462
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2000_0 : evalQuadMassHi28Seg 64 3029900 23764 = 4972285857550253000010090 := by decide +kernel
private theorem bin_2000_ok : certInv128FromL 2000 ((eps128Val (2000 - 1) + 1) / 2) ((eps128Val 2000 + 1) / 2) = 497228585755026 := by
  have hL0 : (eps128Val (2000 - 1) + 1) / 2 = 3029900 := by decide +kernel
  have hL1 : (eps128Val 2000 + 1) / 2 = 3053664 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4972285857550253000010090) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 23764) (by decide +kernel) (by decide +kernel) seg_2000_0 ?_
  change runQuadMassHi28 64 262144 1 3053664 3053664 4972285857550253000010090 = 4972285857550253000010090
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2001_0 : evalQuadMassHi28Seg 64 3053664 23950 = 5008749465856979882891943 := by decide +kernel
private theorem bin_2001_ok : certInv128FromL 2001 ((eps128Val (2001 - 1) + 1) / 2) ((eps128Val 2001 + 1) / 2) = 500874946585698 := by
  have hL0 : (eps128Val (2001 - 1) + 1) / 2 = 3053664 := by decide +kernel
  have hL1 : (eps128Val 2001 + 1) / 2 = 3077614 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5008749465856979882891943) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 23950) (by decide +kernel) (by decide +kernel) seg_2001_0 ?_
  change runQuadMassHi28 64 262144 1 3077614 3077614 5008749465856979882891943 = 5008749465856979882891943
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2002_0 : evalQuadMassHi28Seg 64 3077614 24138 = 4997242465690995657170019 := by decide +kernel
private theorem bin_2002_ok : certInv128FromL 2002 ((eps128Val (2002 - 1) + 1) / 2) ((eps128Val 2002 + 1) / 2) = 499724246569100 := by
  have hL0 : (eps128Val (2002 - 1) + 1) / 2 = 3077614 := by decide +kernel
  have hL1 : (eps128Val 2002 + 1) / 2 = 3101752 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4997242465690995657170019) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 24138) (by decide +kernel) (by decide +kernel) seg_2002_0 ?_
  change runQuadMassHi28 64 262144 1 3101752 3101752 4997242465690995657170019 = 4997242465690995657170019
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2003_0 : evalQuadMassHi28Seg 64 3101752 24328 = 4959856743047556264880182 := by decide +kernel
private theorem bin_2003_ok : certInv128FromL 2003 ((eps128Val (2003 - 1) + 1) / 2) ((eps128Val 2003 + 1) / 2) = 495985674304756 := by
  have hL0 : (eps128Val (2003 - 1) + 1) / 2 = 3101752 := by decide +kernel
  have hL1 : (eps128Val 2003 + 1) / 2 = 3126080 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4959856743047556264880182) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 24328) (by decide +kernel) (by decide +kernel) seg_2003_0 ?_
  change runQuadMassHi28 64 262144 1 3126080 3126080 4959856743047556264880182 = 4959856743047556264880182
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2004_0 : evalQuadMassHi28Seg 64 3126080 24518 = 5074213927769628532157290 := by decide +kernel
private theorem bin_2004_ok : certInv128FromL 2004 ((eps128Val (2004 - 1) + 1) / 2) ((eps128Val 2004 + 1) / 2) = 507421392776963 := by
  have hL0 : (eps128Val (2004 - 1) + 1) / 2 = 3126080 := by decide +kernel
  have hL1 : (eps128Val 2004 + 1) / 2 = 3150598 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5074213927769628532157290) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 24518) (by decide +kernel) (by decide +kernel) seg_2004_0 ?_
  change runQuadMassHi28 64 262144 1 3150598 3150598 5074213927769628532157290 = 5074213927769628532157290
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2005_0 : evalQuadMassHi28Seg 64 3150598 24710 = 4987522677091785841781031 := by decide +kernel
private theorem bin_2005_ok : certInv128FromL 2005 ((eps128Val (2005 - 1) + 1) / 2) ((eps128Val 2005 + 1) / 2) = 498752267709179 := by
  have hL0 : (eps128Val (2005 - 1) + 1) / 2 = 3150598 := by decide +kernel
  have hL1 : (eps128Val 2005 + 1) / 2 = 3175308 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4987522677091785841781031) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 24710) (by decide +kernel) (by decide +kernel) seg_2005_0 ?_
  change runQuadMassHi28 64 262144 1 3175308 3175308 4987522677091785841781031 = 4987522677091785841781031
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2006_0 : evalQuadMassHi28Seg 64 3175308 24905 = 4909349354794932836102691 := by decide +kernel
private theorem bin_2006_ok : certInv128FromL 2006 ((eps128Val (2006 - 1) + 1) / 2) ((eps128Val 2006 + 1) / 2) = 490934935479494 := by
  have hL0 : (eps128Val (2006 - 1) + 1) / 2 = 3175308 := by decide +kernel
  have hL1 : (eps128Val 2006 + 1) / 2 = 3200213 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4909349354794932836102691) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 24905) (by decide +kernel) (by decide +kernel) seg_2006_0 ?_
  change runQuadMassHi28 64 262144 1 3200213 3200213 4909349354794932836102691 = 4909349354794932836102691
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2007_0 : evalQuadMassHi28Seg 64 3200213 25099 = 4935056583740880051586543 := by decide +kernel
private theorem bin_2007_ok : certInv128FromL 2007 ((eps128Val (2007 - 1) + 1) / 2) ((eps128Val 2007 + 1) / 2) = 493505658374089 := by
  have hL0 : (eps128Val (2007 - 1) + 1) / 2 = 3200213 := by decide +kernel
  have hL1 : (eps128Val 2007 + 1) / 2 = 3225312 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4935056583740880051586543) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 25099) (by decide +kernel) (by decide +kernel) seg_2007_0 ?_
  change runQuadMassHi28 64 262144 1 3225312 3225312 4935056583740880051586543 = 4935056583740880051586543
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2008_0 : evalQuadMassHi28Seg 64 3225312 25297 = 4993940907867406815315144 := by decide +kernel
private theorem bin_2008_ok : certInv128FromL 2008 ((eps128Val (2008 - 1) + 1) / 2) ((eps128Val 2008 + 1) / 2) = 499394090786741 := by
  have hL0 : (eps128Val (2008 - 1) + 1) / 2 = 3225312 := by decide +kernel
  have hL1 : (eps128Val 2008 + 1) / 2 = 3250609 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4993940907867406815315144) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 25297) (by decide +kernel) (by decide +kernel) seg_2008_0 ?_
  change runQuadMassHi28 64 262144 1 3250609 3250609 4993940907867406815315144 = 4993940907867406815315144
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2009_0 : evalQuadMassHi28Seg 64 3250609 25495 = 4975017172670631734915015 := by decide +kernel
private theorem bin_2009_ok : certInv128FromL 2009 ((eps128Val (2009 - 1) + 1) / 2) ((eps128Val 2009 + 1) / 2) = 497501717267064 := by
  have hL0 : (eps128Val (2009 - 1) + 1) / 2 = 3250609 := by decide +kernel
  have hL1 : (eps128Val 2009 + 1) / 2 = 3276104 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4975017172670631734915015) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 25495) (by decide +kernel) (by decide +kernel) seg_2009_0 ?_
  change runQuadMassHi28 64 262144 1 3276104 3276104 4975017172670631734915015 = 4975017172670631734915015
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2010_0 : evalQuadMassHi28Seg 64 3276104 25694 = 5018370430893090471872849 := by decide +kernel
private theorem bin_2010_ok : certInv128FromL 2010 ((eps128Val (2010 - 1) + 1) / 2) ((eps128Val 2010 + 1) / 2) = 501837043089310 := by
  have hL0 : (eps128Val (2010 - 1) + 1) / 2 = 3276104 := by decide +kernel
  have hL1 : (eps128Val 2010 + 1) / 2 = 3301798 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5018370430893090471872849) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 25694) (by decide +kernel) (by decide +kernel) seg_2010_0 ?_
  change runQuadMassHi28 64 262144 1 3301798 3301798 5018370430893090471872849 = 5018370430893090471872849
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2011_0 : evalQuadMassHi28Seg 64 3301798 25897 = 4958292566136882205747791 := by decide +kernel
private theorem bin_2011_ok : certInv128FromL 2011 ((eps128Val (2011 - 1) + 1) / 2) ((eps128Val 2011 + 1) / 2) = 495829256613689 := by
  have hL0 : (eps128Val (2011 - 1) + 1) / 2 = 3301798 := by decide +kernel
  have hL1 : (eps128Val 2011 + 1) / 2 = 3327695 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4958292566136882205747791) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 25897) (by decide +kernel) (by decide +kernel) seg_2011_0 ?_
  change runQuadMassHi28 64 262144 1 3327695 3327695 4958292566136882205747791 = 4958292566136882205747791
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2012_0 : evalQuadMassHi28Seg 64 3327695 26099 = 4962820402291154414176632 := by decide +kernel
private theorem bin_2012_ok : certInv128FromL 2012 ((eps128Val (2012 - 1) + 1) / 2) ((eps128Val 2012 + 1) / 2) = 496282040229116 := by
  have hL0 : (eps128Val (2012 - 1) + 1) / 2 = 3327695 := by decide +kernel
  have hL1 : (eps128Val 2012 + 1) / 2 = 3353794 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4962820402291154414176632) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 26099) (by decide +kernel) (by decide +kernel) seg_2012_0 ?_
  change runQuadMassHi28 64 262144 1 3353794 3353794 4962820402291154414176632 = 4962820402291154414176632
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2013_0 : evalQuadMassHi28Seg 64 3353794 26304 = 5037141914788038970520654 := by decide +kernel
private theorem bin_2013_ok : certInv128FromL 2013 ((eps128Val (2013 - 1) + 1) / 2) ((eps128Val 2013 + 1) / 2) = 503714191478804 := by
  have hL0 : (eps128Val (2013 - 1) + 1) / 2 = 3353794 := by decide +kernel
  have hL1 : (eps128Val 2013 + 1) / 2 = 3380098 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5037141914788038970520654) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 26304) (by decide +kernel) (by decide +kernel) seg_2013_0 ?_
  change runQuadMassHi28 64 262144 1 3380098 3380098 5037141914788038970520654 = 5037141914788038970520654
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2014_0 : evalQuadMassHi28Seg 64 3380098 26511 = 4916810545022790041675512 := by decide +kernel
private theorem bin_2014_ok : certInv128FromL 2014 ((eps128Val (2014 - 1) + 1) / 2) ((eps128Val 2014 + 1) / 2) = 491681054502280 := by
  have hL0 : (eps128Val (2014 - 1) + 1) / 2 = 3380098 := by decide +kernel
  have hL1 : (eps128Val 2014 + 1) / 2 = 3406609 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4916810545022790041675512) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 26511) (by decide +kernel) (by decide +kernel) seg_2014_0 ?_
  change runQuadMassHi28 64 262144 1 3406609 3406609 4916810545022790041675512 = 4916810545022790041675512
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2015_0 : evalQuadMassHi28Seg 64 3406609 26718 = 5021870091873514594300952 := by decide +kernel
private theorem bin_2015_ok : certInv128FromL 2015 ((eps128Val (2015 - 1) + 1) / 2) ((eps128Val 2015 + 1) / 2) = 502187009187352 := by
  have hL0 : (eps128Val (2015 - 1) + 1) / 2 = 3406609 := by decide +kernel
  have hL1 : (eps128Val 2015 + 1) / 2 = 3433327 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 5021870091873514594300952) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 26718) (by decide +kernel) (by decide +kernel) seg_2015_0 ?_
  change runQuadMassHi28 64 262144 1 3433327 3433327 5021870091873514594300952 = 5021870091873514594300952
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2016_0 : evalQuadMassHi28Seg 64 3433327 26928 = 4985798528548084510201635 := by decide +kernel
private theorem bin_2016_ok : certInv128FromL 2016 ((eps128Val (2016 - 1) + 1) / 2) ((eps128Val 2016 + 1) / 2) = 498579852854809 := by
  have hL0 : (eps128Val (2016 - 1) + 1) / 2 = 3433327 := by decide +kernel
  have hL1 : (eps128Val 2016 + 1) / 2 = 3460255 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4985798528548084510201635) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 26928) (by decide +kernel) (by decide +kernel) seg_2016_0 ?_
  change runQuadMassHi28 64 262144 1 3460255 3460255 4985798528548084510201635 = 4985798528548084510201635
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2017_0 : evalQuadMassHi28Seg 64 3460255 27139 = 4984357582610405840096352 := by decide +kernel
private theorem bin_2017_ok : certInv128FromL 2017 ((eps128Val (2017 - 1) + 1) / 2) ((eps128Val 2017 + 1) / 2) = 498435758261041 := by
  have hL0 : (eps128Val (2017 - 1) + 1) / 2 = 3460255 := by decide +kernel
  have hL1 : (eps128Val 2017 + 1) / 2 = 3487394 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4984357582610405840096352) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 27139) (by decide +kernel) (by decide +kernel) seg_2017_0 ?_
  change runQuadMassHi28 64 262144 1 3487394 3487394 4984357582610405840096352 = 4984357582610405840096352
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2018_0 : evalQuadMassHi28Seg 64 3487394 27352 = 4955499779670029331192662 := by decide +kernel
private theorem bin_2018_ok : certInv128FromL 2018 ((eps128Val (2018 - 1) + 1) / 2) ((eps128Val 2018 + 1) / 2) = 495549977967003 := by
  have hL0 : (eps128Val (2018 - 1) + 1) / 2 = 3487394 := by decide +kernel
  have hL1 : (eps128Val 2018 + 1) / 2 = 3514746 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4955499779670029331192662) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 27352) (by decide +kernel) (by decide +kernel) seg_2018_0 ?_
  change runQuadMassHi28 64 262144 1 3514746 3514746 4955499779670029331192662 = 4955499779670029331192662
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2019_0 : evalQuadMassHi28Seg 64 3514746 27566 = 4975297653964879933241755 := by decide +kernel
private theorem bin_2019_ok : certInv128FromL 2019 ((eps128Val (2019 - 1) + 1) / 2) ((eps128Val 2019 + 1) / 2) = 497529765396488 := by
  have hL0 : (eps128Val (2019 - 1) + 1) / 2 = 3514746 := by decide +kernel
  have hL1 : (eps128Val 2019 + 1) / 2 = 3542312 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4975297653964879933241755) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 27566) (by decide +kernel) (by decide +kernel) seg_2019_0 ?_
  change runQuadMassHi28 64 262144 1 3542312 3542312 4975297653964879933241755 = 4975297653964879933241755
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2020_0 : evalQuadMassHi28Seg 64 3542312 27783 = 4911401931498705411288916 := by decide +kernel
private theorem bin_2020_ok : certInv128FromL 2020 ((eps128Val (2020 - 1) + 1) / 2) ((eps128Val 2020 + 1) / 2) = 491140193149871 := by
  have hL0 : (eps128Val (2020 - 1) + 1) / 2 = 3542312 := by decide +kernel
  have hL1 : (eps128Val 2020 + 1) / 2 = 3570095 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4911401931498705411288916) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 27783) (by decide +kernel) (by decide +kernel) seg_2020_0 ?_
  change runQuadMassHi28 64 262144 1 3570095 3570095 4911401931498705411288916 = 4911401931498705411288916
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2021_0 : evalQuadMassHi28Seg 64 3570095 28001 = 4937246722935436085109132 := by decide +kernel
private theorem bin_2021_ok : certInv128FromL 2021 ((eps128Val (2021 - 1) + 1) / 2) ((eps128Val 2021 + 1) / 2) = 493724672293544 := by
  have hL0 : (eps128Val (2021 - 1) + 1) / 2 = 3570095 := by decide +kernel
  have hL1 : (eps128Val 2021 + 1) / 2 = 3598096 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4937246722935436085109132) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 28001) (by decide +kernel) (by decide +kernel) seg_2021_0 ?_
  change runQuadMassHi28 64 262144 1 3598096 3598096 4937246722935436085109132 = 4937246722935436085109132
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2022_0 : evalQuadMassHi28Seg 64 3598096 28220 = 4965146075772507269907481 := by decide +kernel
private theorem bin_2022_ok : certInv128FromL 2022 ((eps128Val (2022 - 1) + 1) / 2) ((eps128Val 2022 + 1) / 2) = 496514607577251 := by
  have hL0 : (eps128Val (2022 - 1) + 1) / 2 = 3598096 := by decide +kernel
  have hL1 : (eps128Val 2022 + 1) / 2 = 3626316 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4965146075772507269907481) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 28220) (by decide +kernel) (by decide +kernel) seg_2022_0 ?_
  change runQuadMassHi28 64 262144 1 3626316 3626316 4965146075772507269907481 = 4965146075772507269907481
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2023_0 : evalQuadMassHi28Seg 64 3626316 28442 = 4960826402157082692700596 := by decide +kernel
private theorem bin_2023_ok : certInv128FromL 2023 ((eps128Val (2023 - 1) + 1) / 2) ((eps128Val 2023 + 1) / 2) = 496082640215709 := by
  have hL0 : (eps128Val (2023 - 1) + 1) / 2 = 3626316 := by decide +kernel
  have hL1 : (eps128Val 2023 + 1) / 2 = 3654758 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4960826402157082692700596) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 28442) (by decide +kernel) (by decide +kernel) seg_2023_0 ?_
  change runQuadMassHi28 64 262144 1 3654758 3654758 4960826402157082692700596 = 4960826402157082692700596
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2024_0 : evalQuadMassHi28Seg 64 3654758 28664 = 4913978086387492472508674 := by decide +kernel
private theorem bin_2024_ok : certInv128FromL 2024 ((eps128Val (2024 - 1) + 1) / 2) ((eps128Val 2024 + 1) / 2) = 491397808638750 := by
  have hL0 : (eps128Val (2024 - 1) + 1) / 2 = 3654758 := by decide +kernel
  have hL1 : (eps128Val 2024 + 1) / 2 = 3683422 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4913978086387492472508674) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 28664) (by decide +kernel) (by decide +kernel) seg_2024_0 ?_
  change runQuadMassHi28 64 262144 1 3683422 3683422 4913978086387492472508674 = 4913978086387492472508674
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2025_0 : evalQuadMassHi28Seg 64 3683422 28890 = 4919128028924697723645471 := by decide +kernel
private theorem bin_2025_ok : certInv128FromL 2025 ((eps128Val (2025 - 1) + 1) / 2) ((eps128Val 2025 + 1) / 2) = 491912802892470 := by
  have hL0 : (eps128Val (2025 - 1) + 1) / 2 = 3683422 := by decide +kernel
  have hL1 : (eps128Val 2025 + 1) / 2 = 3712312 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4919128028924697723645471) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 28890) (by decide +kernel) (by decide +kernel) seg_2025_0 ?_
  change runQuadMassHi28 64 262144 1 3712312 3712312 4919128028924697723645471 = 4919128028924697723645471
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2026_0 : evalQuadMassHi28Seg 64 3712312 29116 = 4941231576784499884378973 := by decide +kernel
private theorem bin_2026_ok : certInv128FromL 2026 ((eps128Val (2026 - 1) + 1) / 2) ((eps128Val 2026 + 1) / 2) = 494123157678450 := by
  have hL0 : (eps128Val (2026 - 1) + 1) / 2 = 3712312 := by decide +kernel
  have hL1 : (eps128Val 2026 + 1) / 2 = 3741428 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4941231576784499884378973) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 29116) (by decide +kernel) (by decide +kernel) seg_2026_0 ?_
  change runQuadMassHi28 64 262144 1 3741428 3741428 4941231576784499884378973 = 4941231576784499884378973
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2027_0 : evalQuadMassHi28Seg 64 3741428 29344 = 4894629760673357511444314 := by decide +kernel
private theorem bin_2027_ok : certInv128FromL 2027 ((eps128Val (2027 - 1) + 1) / 2) ((eps128Val 2027 + 1) / 2) = 489462976067336 := by
  have hL0 : (eps128Val (2027 - 1) + 1) / 2 = 3741428 := by decide +kernel
  have hL1 : (eps128Val 2027 + 1) / 2 = 3770772 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4894629760673357511444314) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 29344) (by decide +kernel) (by decide +kernel) seg_2027_0 ?_
  change runQuadMassHi28 64 262144 1 3770772 3770772 4894629760673357511444314 = 4894629760673357511444314
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2028_0 : evalQuadMassHi28Seg 64 3770772 29575 = 4939823901411823856056335 := by decide +kernel
private theorem bin_2028_ok : certInv128FromL 2028 ((eps128Val (2028 - 1) + 1) / 2) ((eps128Val 2028 + 1) / 2) = 493982390141183 := by
  have hL0 : (eps128Val (2028 - 1) + 1) / 2 = 3770772 := by decide +kernel
  have hL1 : (eps128Val 2028 + 1) / 2 = 3800347 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4939823901411823856056335) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 29575) (by decide +kernel) (by decide +kernel) seg_2028_0 ?_
  change runQuadMassHi28 64 262144 1 3800347 3800347 4939823901411823856056335 = 4939823901411823856056335
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2029_0 : evalQuadMassHi28Seg 64 3800347 29806 = 4951239865048473516422220 := by decide +kernel
private theorem bin_2029_ok : certInv128FromL 2029 ((eps128Val (2029 - 1) + 1) / 2) ((eps128Val 2029 + 1) / 2) = 495123986504848 := by
  have hL0 : (eps128Val (2029 - 1) + 1) / 2 = 3800347 := by decide +kernel
  have hL1 : (eps128Val 2029 + 1) / 2 = 3830153 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4951239865048473516422220) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 29806) (by decide +kernel) (by decide +kernel) seg_2029_0 ?_
  change runQuadMassHi28 64 262144 1 3830153 3830153 4951239865048473516422220 = 4951239865048473516422220
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2030_0 : evalQuadMassHi28Seg 64 3830153 30040 = 4949028855651140412055537 := by decide +kernel
private theorem bin_2030_ok : certInv128FromL 2030 ((eps128Val (2030 - 1) + 1) / 2) ((eps128Val 2030 + 1) / 2) = 494902885565115 := by
  have hL0 : (eps128Val (2030 - 1) + 1) / 2 = 3830153 := by decide +kernel
  have hL1 : (eps128Val 2030 + 1) / 2 = 3860193 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4949028855651140412055537) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 30040) (by decide +kernel) (by decide +kernel) seg_2030_0 ?_
  change runQuadMassHi28 64 262144 1 3860193 3860193 4949028855651140412055537 = 4949028855651140412055537
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2031_0 : evalQuadMassHi28Seg 64 3860193 30276 = 4879485929908203810581989 := by decide +kernel
private theorem bin_2031_ok : certInv128FromL 2031 ((eps128Val (2031 - 1) + 1) / 2) ((eps128Val 2031 + 1) / 2) = 487948592990821 := by
  have hL0 : (eps128Val (2031 - 1) + 1) / 2 = 3860193 := by decide +kernel
  have hL1 : (eps128Val 2031 + 1) / 2 = 3890469 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4879485929908203810581989) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 30276) (by decide +kernel) (by decide +kernel) seg_2031_0 ?_
  change runQuadMassHi28 64 262144 1 3890469 3890469 4879485929908203810581989 = 4879485929908203810581989
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2032_0 : evalQuadMassHi28Seg 64 3890469 30514 = 4902963148167525940706569 := by decide +kernel
private theorem bin_2032_ok : certInv128FromL 2032 ((eps128Val (2032 - 1) + 1) / 2) ((eps128Val 2032 + 1) / 2) = 490296314816753 := by
  have hL0 : (eps128Val (2032 - 1) + 1) / 2 = 3890469 := by decide +kernel
  have hL1 : (eps128Val 2032 + 1) / 2 = 3920983 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4902963148167525940706569) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 30514) (by decide +kernel) (by decide +kernel) seg_2032_0 ?_
  change runQuadMassHi28 64 262144 1 3920983 3920983 4902963148167525940706569 = 4902963148167525940706569
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2033_0 : evalQuadMassHi28Seg 64 3920983 30752 = 4946421394286009900897586 := by decide +kernel
private theorem bin_2033_ok : certInv128FromL 2033 ((eps128Val (2033 - 1) + 1) / 2) ((eps128Val 2033 + 1) / 2) = 494642139428601 := by
  have hL0 : (eps128Val (2033 - 1) + 1) / 2 = 3920983 := by decide +kernel
  have hL1 : (eps128Val 2033 + 1) / 2 = 3951735 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4946421394286009900897586) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 30752) (by decide +kernel) (by decide +kernel) seg_2033_0 ?_
  change runQuadMassHi28 64 262144 1 3951735 3951735 4946421394286009900897586 = 4946421394286009900897586
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2034_0 : evalQuadMassHi28Seg 64 3951735 30994 = 4925447818879094249048867 := by decide +kernel
private theorem bin_2034_ok : certInv128FromL 2034 ((eps128Val (2034 - 1) + 1) / 2) ((eps128Val 2034 + 1) / 2) = 492544781887910 := by
  have hL0 : (eps128Val (2034 - 1) + 1) / 2 = 3951735 := by decide +kernel
  have hL1 : (eps128Val 2034 + 1) / 2 = 3982729 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4925447818879094249048867) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 30994) (by decide +kernel) (by decide +kernel) seg_2034_0 ?_
  change runQuadMassHi28 64 262144 1 3982729 3982729 4925447818879094249048867 = 4925447818879094249048867
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2035_0 : evalQuadMassHi28Seg 64 3982729 31237 = 4898333083339997716161927 := by decide +kernel
private theorem bin_2035_ok : certInv128FromL 2035 ((eps128Val (2035 - 1) + 1) / 2) ((eps128Val 2035 + 1) / 2) = 489833308334000 := by
  have hL0 : (eps128Val (2035 - 1) + 1) / 2 = 3982729 := by decide +kernel
  have hL1 : (eps128Val 2035 + 1) / 2 = 4013966 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4898333083339997716161927) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 31237) (by decide +kernel) (by decide +kernel) seg_2035_0 ?_
  change runQuadMassHi28 64 262144 1 4013966 4013966 4898333083339997716161927 = 4898333083339997716161927
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2036_0 : evalQuadMassHi28Seg 64 4013966 31482 = 4891216278388598667171660 := by decide +kernel
private theorem bin_2036_ok : certInv128FromL 2036 ((eps128Val (2036 - 1) + 1) / 2) ((eps128Val 2036 + 1) / 2) = 489121627838860 := by
  have hL0 : (eps128Val (2036 - 1) + 1) / 2 = 4013966 := by decide +kernel
  have hL1 : (eps128Val 2036 + 1) / 2 = 4045448 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4891216278388598667171660) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 31482) (by decide +kernel) (by decide +kernel) seg_2036_0 ?_
  change runQuadMassHi28 64 262144 1 4045448 4045448 4891216278388598667171660 = 4891216278388598667171660
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2037_0 : evalQuadMassHi28Seg 64 4045448 31729 = 4883819916578027671789804 := by decide +kernel
private theorem bin_2037_ok : certInv128FromL 2037 ((eps128Val (2037 - 1) + 1) / 2) ((eps128Val 2037 + 1) / 2) = 488381991657803 := by
  have hL0 : (eps128Val (2037 - 1) + 1) / 2 = 4045448 := by decide +kernel
  have hL1 : (eps128Val 2037 + 1) / 2 = 4077177 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4883819916578027671789804) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 31729) (by decide +kernel) (by decide +kernel) seg_2037_0 ?_
  change runQuadMassHi28 64 262144 1 4077177 4077177 4883819916578027671789804 = 4883819916578027671789804
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2038_0 : evalQuadMassHi28Seg 64 4077177 31977 = 4947270877536354931391897 := by decide +kernel
private theorem bin_2038_ok : certInv128FromL 2038 ((eps128Val (2038 - 1) + 1) / 2) ((eps128Val 2038 + 1) / 2) = 494727087753636 := by
  have hL0 : (eps128Val (2038 - 1) + 1) / 2 = 4077177 := by decide +kernel
  have hL1 : (eps128Val 2038 + 1) / 2 = 4109154 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4947270877536354931391897) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 31977) (by decide +kernel) (by decide +kernel) seg_2038_0 ?_
  change runQuadMassHi28 64 262144 1 4109154 4109154 4947270877536354931391897 = 4947270877536354931391897
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2039_0 : evalQuadMassHi28Seg 64 4109154 32229 = 4891814822109711380015687 := by decide +kernel
private theorem bin_2039_ok : certInv128FromL 2039 ((eps128Val (2039 - 1) + 1) / 2) ((eps128Val 2039 + 1) / 2) = 489181482210972 := by
  have hL0 : (eps128Val (2039 - 1) + 1) / 2 = 4109154 := by decide +kernel
  have hL1 : (eps128Val 2039 + 1) / 2 = 4141383 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4891814822109711380015687) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 32229) (by decide +kernel) (by decide +kernel) seg_2039_0 ?_
  change runQuadMassHi28 64 262144 1 4141383 4141383 4891814822109711380015687 = 4891814822109711380015687
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2040_0 : evalQuadMassHi28Seg 64 4141383 32481 = 4921056745552059934408829 := by decide +kernel
private theorem bin_2040_ok : certInv128FromL 2040 ((eps128Val (2040 - 1) + 1) / 2) ((eps128Val 2040 + 1) / 2) = 492105674555206 := by
  have hL0 : (eps128Val (2040 - 1) + 1) / 2 = 4141383 := by decide +kernel
  have hL1 : (eps128Val 2040 + 1) / 2 = 4173864 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4921056745552059934408829) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 32481) (by decide +kernel) (by decide +kernel) seg_2040_0 ?_
  change runQuadMassHi28 64 262144 1 4173864 4173864 4921056745552059934408829 = 4921056745552059934408829
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2041_0 : evalQuadMassHi28Seg 64 4173864 32736 = 4881578587116759213105867 := by decide +kernel
private theorem bin_2041_ok : certInv128FromL 2041 ((eps128Val (2041 - 1) + 1) / 2) ((eps128Val 2041 + 1) / 2) = 488157858711676 := by
  have hL0 : (eps128Val (2041 - 1) + 1) / 2 = 4173864 := by decide +kernel
  have hL1 : (eps128Val 2041 + 1) / 2 = 4206600 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4881578587116759213105867) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 32736) (by decide +kernel) (by decide +kernel) seg_2041_0 ?_
  change runQuadMassHi28 64 262144 1 4206600 4206600 4881578587116759213105867 = 4881578587116759213105867
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2042_0 : evalQuadMassHi28Seg 64 4206600 32993 = 4845939499679607352461078 := by decide +kernel
private theorem bin_2042_ok : certInv128FromL 2042 ((eps128Val (2042 - 1) + 1) / 2) ((eps128Val 2042 + 1) / 2) = 484593949967961 := by
  have hL0 : (eps128Val (2042 - 1) + 1) / 2 = 4206600 := by decide +kernel
  have hL1 : (eps128Val 2042 + 1) / 2 = 4239593 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4845939499679607352461078) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 32993) (by decide +kernel) (by decide +kernel) seg_2042_0 ?_
  change runQuadMassHi28 64 262144 1 4239593 4239593 4845939499679607352461078 = 4845939499679607352461078
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2043_0 : evalQuadMassHi28Seg 64 4239593 33251 = 4956354270870083745869855 := by decide +kernel
private theorem bin_2043_ok : certInv128FromL 2043 ((eps128Val (2043 - 1) + 1) / 2) ((eps128Val 2043 + 1) / 2) = 495635427087009 := by
  have hL0 : (eps128Val (2043 - 1) + 1) / 2 = 4239593 := by decide +kernel
  have hL1 : (eps128Val 2043 + 1) / 2 = 4272844 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4956354270870083745869855) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 33251) (by decide +kernel) (by decide +kernel) seg_2043_0 ?_
  change runQuadMassHi28 64 262144 1 4272844 4272844 4956354270870083745869855 = 4956354270870083745869855
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2044_0 : evalQuadMassHi28Seg 64 4272844 33513 = 4938666769606797377566129 := by decide +kernel
private theorem bin_2044_ok : certInv128FromL 2044 ((eps128Val (2044 - 1) + 1) / 2) ((eps128Val 2044 + 1) / 2) = 493866676960680 := by
  have hL0 : (eps128Val (2044 - 1) + 1) / 2 = 4272844 := by decide +kernel
  have hL1 : (eps128Val 2044 + 1) / 2 = 4306357 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4938666769606797377566129) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 33513) (by decide +kernel) (by decide +kernel) seg_2044_0 ?_
  change runQuadMassHi28 64 262144 1 4306357 4306357 4938666769606797377566129 = 4938666769606797377566129
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2045_0 : evalQuadMassHi28Seg 64 4306357 33775 = 4856411203838266561503380 := by decide +kernel
private theorem bin_2045_ok : certInv128FromL 2045 ((eps128Val (2045 - 1) + 1) / 2) ((eps128Val 2045 + 1) / 2) = 485641120383827 := by
  have hL0 : (eps128Val (2045 - 1) + 1) / 2 = 4306357 := by decide +kernel
  have hL1 : (eps128Val 2045 + 1) / 2 = 4340132 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4856411203838266561503380) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 33775) (by decide +kernel) (by decide +kernel) seg_2045_0 ?_
  change runQuadMassHi28 64 262144 1 4340132 4340132 4856411203838266561503380 = 4856411203838266561503380
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2046_0 : evalQuadMassHi28Seg 64 4340132 34040 = 4929998545868074009184949 := by decide +kernel
private theorem bin_2046_ok : certInv128FromL 2046 ((eps128Val (2046 - 1) + 1) / 2) ((eps128Val 2046 + 1) / 2) = 492999854586808 := by
  have hL0 : (eps128Val (2046 - 1) + 1) / 2 = 4340132 := by decide +kernel
  have hL1 : (eps128Val 2046 + 1) / 2 = 4374172 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4929998545868074009184949) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 34040) (by decide +kernel) (by decide +kernel) seg_2046_0 ?_
  change runQuadMassHi28 64 262144 1 4374172 4374172 4929998545868074009184949 = 4929998545868074009184949
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2047_0 : evalQuadMassHi28Seg 64 4374172 34307 = 4904121334700051819884672 := by decide +kernel
private theorem bin_2047_ok : certInv128FromL 2047 ((eps128Val (2047 - 1) + 1) / 2) ((eps128Val 2047 + 1) / 2) = 490412133470006 := by
  have hL0 : (eps128Val (2047 - 1) + 1) / 2 = 4374172 := by decide +kernel
  have hL1 : (eps128Val 2047 + 1) / 2 = 4408479 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4904121334700051819884672) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 34307) (by decide +kernel) (by decide +kernel) seg_2047_0 ?_
  change runQuadMassHi28 64 262144 1 4408479 4408479 4904121334700051819884672 = 4904121334700051819884672
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2048_0 : evalQuadMassHi28Seg 64 4408479 34576 = 4839873882713896046941256 := by decide +kernel
private theorem bin_2048_ok : certInv128FromL 2048 ((eps128Val (2048 - 1) + 1) / 2) ((eps128Val 2048 + 1) / 2) = 483987388271390 := by
  have hL0 : (eps128Val (2048 - 1) + 1) / 2 = 4408479 := by decide +kernel
  have hL1 : (eps128Val 2048 + 1) / 2 = 4443055 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4839873882713896046941256) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 34576) (by decide +kernel) (by decide +kernel) seg_2048_0 ?_
  change runQuadMassHi28 64 262144 1 4443055 4443055 4839873882713896046941256 = 4839873882713896046941256
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2049_0 : evalQuadMassHi28Seg 64 4443055 34848 = 4917652391951620542160983 := by decide +kernel
private theorem bin_2049_ok : certInv128FromL 2049 ((eps128Val (2049 - 1) + 1) / 2) ((eps128Val 2049 + 1) / 2) = 491765239195163 := by
  have hL0 : (eps128Val (2049 - 1) + 1) / 2 = 4443055 := by decide +kernel
  have hL1 : (eps128Val 2049 + 1) / 2 = 4477903 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4917652391951620542160983) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 34848) (by decide +kernel) (by decide +kernel) seg_2049_0 ?_
  change runQuadMassHi28 64 262144 1 4477903 4477903 4917652391951620542160983 = 4917652391951620542160983
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2050_0 : evalQuadMassHi28Seg 64 4477903 35120 = 4823760188241183781149678 := by decide +kernel
private theorem bin_2050_ok : certInv128FromL 2050 ((eps128Val (2050 - 1) + 1) / 2) ((eps128Val 2050 + 1) / 2) = 482376018824119 := by
  have hL0 : (eps128Val (2050 - 1) + 1) / 2 = 4477903 := by decide +kernel
  have hL1 : (eps128Val 2050 + 1) / 2 = 4513023 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4823760188241183781149678) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 35120) (by decide +kernel) (by decide +kernel) seg_2050_0 ?_
  change runQuadMassHi28 64 262144 1 4513023 4513023 4823760188241183781149678 = 4823760188241183781149678
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2051_0 : evalQuadMassHi28Seg 64 4513023 35396 = 4872205783385193590592784 := by decide +kernel
private theorem bin_2051_ok : certInv128FromL 2051 ((eps128Val (2051 - 1) + 1) / 2) ((eps128Val 2051 + 1) / 2) = 487220578338520 := by
  have hL0 : (eps128Val (2051 - 1) + 1) / 2 = 4513023 := by decide +kernel
  have hL1 : (eps128Val 2051 + 1) / 2 = 4548419 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4872205783385193590592784) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 35396) (by decide +kernel) (by decide +kernel) seg_2051_0 ?_
  change runQuadMassHi28 64 262144 1 4548419 4548419 4872205783385193590592784 = 4872205783385193590592784
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2052_0 : evalQuadMassHi28Seg 64 4548419 35674 = 4850786222558744710762972 := by decide +kernel
private theorem bin_2052_ok : certInv128FromL 2052 ((eps128Val (2052 - 1) + 1) / 2) ((eps128Val 2052 + 1) / 2) = 485078622255875 := by
  have hL0 : (eps128Val (2052 - 1) + 1) / 2 = 4548419 := by decide +kernel
  have hL1 : (eps128Val 2052 + 1) / 2 = 4584093 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4850786222558744710762972) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 35674) (by decide +kernel) (by decide +kernel) seg_2052_0 ?_
  change runQuadMassHi28 64 262144 1 4584093 4584093 4850786222558744710762972 = 4850786222558744710762972
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2053_0 : evalQuadMassHi28Seg 64 4584093 35953 = 4921696735032899503086856 := by decide +kernel
private theorem bin_2053_ok : certInv128FromL 2053 ((eps128Val (2053 - 1) + 1) / 2) ((eps128Val 2053 + 1) / 2) = 492169673503290 := by
  have hL0 : (eps128Val (2053 - 1) + 1) / 2 = 4584093 := by decide +kernel
  have hL1 : (eps128Val 2053 + 1) / 2 = 4620046 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4921696735032899503086856) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 35953) (by decide +kernel) (by decide +kernel) seg_2053_0 ?_
  change runQuadMassHi28 64 262144 1 4620046 4620046 4921696735032899503086856 = 4921696735032899503086856
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2054_0 : evalQuadMassHi28Seg 64 4620046 36236 = 4873698165862406180078521 := by decide +kernel
private theorem bin_2054_ok : certInv128FromL 2054 ((eps128Val (2054 - 1) + 1) / 2) ((eps128Val 2054 + 1) / 2) = 487369816586241 := by
  have hL0 : (eps128Val (2054 - 1) + 1) / 2 = 4620046 := by decide +kernel
  have hL1 : (eps128Val 2054 + 1) / 2 = 4656282 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4873698165862406180078521) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 36236) (by decide +kernel) (by decide +kernel) seg_2054_0 ?_
  change runQuadMassHi28 64 262144 1 4656282 4656282 4873698165862406180078521 = 4873698165862406180078521
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2055_0 : evalQuadMassHi28Seg 64 4656282 36520 = 4861464421949205132069555 := by decide +kernel
private theorem bin_2055_ok : certInv128FromL 2055 ((eps128Val (2055 - 1) + 1) / 2) ((eps128Val 2055 + 1) / 2) = 486146442194921 := by
  have hL0 : (eps128Val (2055 - 1) + 1) / 2 = 4656282 := by decide +kernel
  have hL1 : (eps128Val 2055 + 1) / 2 = 4692802 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4861464421949205132069555) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 36520) (by decide +kernel) (by decide +kernel) seg_2055_0 ?_
  change runQuadMassHi28 64 262144 1 4692802 4692802 4861464421949205132069555 = 4861464421949205132069555
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2056_0 : evalQuadMassHi28Seg 64 4692802 36806 = 4813087474366379630326461 := by decide +kernel
private theorem bin_2056_ok : certInv128FromL 2056 ((eps128Val (2056 - 1) + 1) / 2) ((eps128Val 2056 + 1) / 2) = 481308747436638 := by
  have hL0 : (eps128Val (2056 - 1) + 1) / 2 = 4692802 := by decide +kernel
  have hL1 : (eps128Val 2056 + 1) / 2 = 4729608 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4813087474366379630326461) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 36806) (by decide +kernel) (by decide +kernel) seg_2056_0 ?_
  change runQuadMassHi28 64 262144 1 4729608 4729608 4813087474366379630326461 = 4813087474366379630326461
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2057_0 : evalQuadMassHi28Seg 64 4729608 37094 = 4874563373401274336983051 := by decide +kernel
private theorem bin_2057_ok : certInv128FromL 2057 ((eps128Val (2057 - 1) + 1) / 2) ((eps128Val 2057 + 1) / 2) = 487456337340128 := by
  have hL0 : (eps128Val (2057 - 1) + 1) / 2 = 4729608 := by decide +kernel
  have hL1 : (eps128Val 2057 + 1) / 2 = 4766702 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4874563373401274336983051) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 37094) (by decide +kernel) (by decide +kernel) seg_2057_0 ?_
  change runQuadMassHi28 64 262144 1 4766702 4766702 4874563373401274336983051 = 4874563373401274336983051
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2058_0 : evalQuadMassHi28Seg 64 4766702 37386 = 4882581932270382607713793 := by decide +kernel
private theorem bin_2058_ok : certInv128FromL 2058 ((eps128Val (2058 - 1) + 1) / 2) ((eps128Val 2058 + 1) / 2) = 488258193227039 := by
  have hL0 : (eps128Val (2058 - 1) + 1) / 2 = 4766702 := by decide +kernel
  have hL1 : (eps128Val 2058 + 1) / 2 = 4804088 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4882581932270382607713793) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 37386) (by decide +kernel) (by decide +kernel) seg_2058_0 ?_
  change runQuadMassHi28 64 262144 1 4804088 4804088 4882581932270382607713793 = 4882581932270382607713793
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2059_0 : evalQuadMassHi28Seg 64 4804088 37679 = 4882928369418546576224051 := by decide +kernel
private theorem bin_2059_ok : certInv128FromL 2059 ((eps128Val (2059 - 1) + 1) / 2) ((eps128Val 2059 + 1) / 2) = 488292836941855 := by
  have hL0 : (eps128Val (2059 - 1) + 1) / 2 = 4804088 := by decide +kernel
  have hL1 : (eps128Val 2059 + 1) / 2 = 4841767 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4882928369418546576224051) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 37679) (by decide +kernel) (by decide +kernel) seg_2059_0 ?_
  change runQuadMassHi28 64 262144 1 4841767 4841767 4882928369418546576224051 = 4882928369418546576224051
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2060_0 : evalQuadMassHi28Seg 64 4841767 37975 = 4839724352138580513814403 := by decide +kernel
private theorem bin_2060_ok : certInv128FromL 2060 ((eps128Val (2060 - 1) + 1) / 2) ((eps128Val 2060 + 1) / 2) = 483972435213859 := by
  have hL0 : (eps128Val (2060 - 1) + 1) / 2 = 4841767 := by decide +kernel
  have hL1 : (eps128Val 2060 + 1) / 2 = 4879742 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4839724352138580513814403) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 37975) (by decide +kernel) (by decide +kernel) seg_2060_0 ?_
  change runQuadMassHi28 64 262144 1 4879742 4879742 4839724352138580513814403 = 4839724352138580513814403
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2061_0 : evalQuadMassHi28Seg 64 4879742 38272 = 4851057130830432082214520 := by decide +kernel
private theorem bin_2061_ok : certInv128FromL 2061 ((eps128Val (2061 - 1) + 1) / 2) ((eps128Val 2061 + 1) / 2) = 485105713083044 := by
  have hL0 : (eps128Val (2061 - 1) + 1) / 2 = 4879742 := by decide +kernel
  have hL1 : (eps128Val 2061 + 1) / 2 = 4918014 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4851057130830432082214520) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 38272) (by decide +kernel) (by decide +kernel) seg_2061_0 ?_
  change runQuadMassHi28 64 262144 1 4918014 4918014 4851057130830432082214520 = 4851057130830432082214520
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2062_0 : evalQuadMassHi28Seg 64 4918014 38572 = 4793099773478357212042037 := by decide +kernel
private theorem bin_2062_ok : certInv128FromL 2062 ((eps128Val (2062 - 1) + 1) / 2) ((eps128Val 2062 + 1) / 2) = 479309977347836 := by
  have hL0 : (eps128Val (2062 - 1) + 1) / 2 = 4918014 := by decide +kernel
  have hL1 : (eps128Val 2062 + 1) / 2 = 4956586 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4793099773478357212042037) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 38572) (by decide +kernel) (by decide +kernel) seg_2062_0 ?_
  change runQuadMassHi28 64 262144 1 4956586 4956586 4793099773478357212042037 = 4793099773478357212042037
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2063_0 : evalQuadMassHi28Seg 64 4956586 38875 = 4799155913279063173895838 := by decide +kernel
private theorem bin_2063_ok : certInv128FromL 2063 ((eps128Val (2063 - 1) + 1) / 2) ((eps128Val 2063 + 1) / 2) = 479915591327907 := by
  have hL0 : (eps128Val (2063 - 1) + 1) / 2 = 4956586 := by decide +kernel
  have hL1 : (eps128Val 2063 + 1) / 2 = 4995461 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4799155913279063173895838) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 38875) (by decide +kernel) (by decide +kernel) seg_2063_0 ?_
  change runQuadMassHi28 64 262144 1 4995461 4995461 4799155913279063173895838 = 4799155913279063173895838
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2064_0 : evalQuadMassHi28Seg 64 4995461 39180 = 4869362423741289124021808 := by decide +kernel
private theorem bin_2064_ok : certInv128FromL 2064 ((eps128Val (2064 - 1) + 1) / 2) ((eps128Val 2064 + 1) / 2) = 486936242374129 := by
  have hL0 : (eps128Val (2064 - 1) + 1) / 2 = 4995461 := by decide +kernel
  have hL1 : (eps128Val 2064 + 1) / 2 = 5034641 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4869362423741289124021808) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 39180) (by decide +kernel) (by decide +kernel) seg_2064_0 ?_
  change runQuadMassHi28 64 262144 1 5034641 5034641 4869362423741289124021808 = 4869362423741289124021808
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2065_0 : evalQuadMassHi28Seg 64 5034641 39487 = 4865077605096474044666957 := by decide +kernel
private theorem bin_2065_ok : certInv128FromL 2065 ((eps128Val (2065 - 1) + 1) / 2) ((eps128Val 2065 + 1) / 2) = 486507760509648 := by
  have hL0 : (eps128Val (2065 - 1) + 1) / 2 = 5034641 := by decide +kernel
  have hL1 : (eps128Val 2065 + 1) / 2 = 5074128 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4865077605096474044666957) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 39487) (by decide +kernel) (by decide +kernel) seg_2065_0 ?_
  change runQuadMassHi28 64 262144 1 5074128 5074128 4865077605096474044666957 = 4865077605096474044666957
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2066_0 : evalQuadMassHi28Seg 64 5074128 39797 = 4788910264532802731189129 := by decide +kernel
private theorem bin_2066_ok : certInv128FromL 2066 ((eps128Val (2066 - 1) + 1) / 2) ((eps128Val 2066 + 1) / 2) = 478891026453281 := by
  have hL0 : (eps128Val (2066 - 1) + 1) / 2 = 5074128 := by decide +kernel
  have hL1 : (eps128Val 2066 + 1) / 2 = 5113925 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4788910264532802731189129) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 39797) (by decide +kernel) (by decide +kernel) seg_2066_0 ?_
  change runQuadMassHi28 64 262144 1 5113925 5113925 4788910264532802731189129 = 4788910264532802731189129
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2067_0 : evalQuadMassHi28Seg 64 5113925 40109 = 4850087249934955302683707 := by decide +kernel
private theorem bin_2067_ok : certInv128FromL 2067 ((eps128Val (2067 - 1) + 1) / 2) ((eps128Val 2067 + 1) / 2) = 485008724993496 := by
  have hL0 : (eps128Val (2067 - 1) + 1) / 2 = 5113925 := by decide +kernel
  have hL1 : (eps128Val 2067 + 1) / 2 = 5154034 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4850087249934955302683707) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 40109) (by decide +kernel) (by decide +kernel) seg_2067_0 ?_
  change runQuadMassHi28 64 262144 1 5154034 5154034 4850087249934955302683707 = 4850087249934955302683707
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2068_0 : evalQuadMassHi28Seg 64 5154034 40424 = 4826777098046095185068235 := by decide +kernel
private theorem bin_2068_ok : certInv128FromL 2068 ((eps128Val (2068 - 1) + 1) / 2) ((eps128Val 2068 + 1) / 2) = 482677709804610 := by
  have hL0 : (eps128Val (2068 - 1) + 1) / 2 = 5154034 := by decide +kernel
  have hL1 : (eps128Val 2068 + 1) / 2 = 5194458 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4826777098046095185068235) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 40424) (by decide +kernel) (by decide +kernel) seg_2068_0 ?_
  change runQuadMassHi28 64 262144 1 5194458 5194458 4826777098046095185068235 = 4826777098046095185068235
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2069_0 : evalQuadMassHi28Seg 64 5194458 40741 = 4882280085979933460690732 := by decide +kernel
private theorem bin_2069_ok : certInv128FromL 2069 ((eps128Val (2069 - 1) + 1) / 2) ((eps128Val 2069 + 1) / 2) = 488228008597994 := by
  have hL0 : (eps128Val (2069 - 1) + 1) / 2 = 5194458 := by decide +kernel
  have hL1 : (eps128Val 2069 + 1) / 2 = 5235199 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4882280085979933460690732) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 40741) (by decide +kernel) (by decide +kernel) seg_2069_0 ?_
  change runQuadMassHi28 64 262144 1 5235199 5235199 4882280085979933460690732 = 4882280085979933460690732
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2070_0 : evalQuadMassHi28Seg 64 5235199 41060 = 4834770046618369654125505 := by decide +kernel
private theorem bin_2070_ok : certInv128FromL 2070 ((eps128Val (2070 - 1) + 1) / 2) ((eps128Val 2070 + 1) / 2) = 483477004661837 := by
  have hL0 : (eps128Val (2070 - 1) + 1) / 2 = 5235199 := by decide +kernel
  have hL1 : (eps128Val 2070 + 1) / 2 = 5276259 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4834770046618369654125505) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 41060) (by decide +kernel) (by decide +kernel) seg_2070_0 ?_
  change runQuadMassHi28 64 262144 1 5276259 5276259 4834770046618369654125505 = 4834770046618369654125505
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2071_0 : evalQuadMassHi28Seg 64 5276259 41382 = 4830185025536449833894169 := by decide +kernel
private theorem bin_2071_ok : certInv128FromL 2071 ((eps128Val (2071 - 1) + 1) / 2) ((eps128Val 2071 + 1) / 2) = 483018502553645 := by
  have hL0 : (eps128Val (2071 - 1) + 1) / 2 = 5276259 := by decide +kernel
  have hL1 : (eps128Val 2071 + 1) / 2 = 5317641 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4830185025536449833894169) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 41382) (by decide +kernel) (by decide +kernel) seg_2071_0 ?_
  change runQuadMassHi28 64 262144 1 5317641 5317641 4830185025536449833894169 = 4830185025536449833894169
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2072_0 : evalQuadMassHi28Seg 64 5317641 41707 = 4902999657480350263073294 := by decide +kernel
private theorem bin_2072_ok : certInv128FromL 2072 ((eps128Val (2072 - 1) + 1) / 2) ((eps128Val 2072 + 1) / 2) = 490299965748036 := by
  have hL0 : (eps128Val (2072 - 1) + 1) / 2 = 5317641 := by decide +kernel
  have hL1 : (eps128Val 2072 + 1) / 2 = 5359348 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4902999657480350263073294) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 41707) (by decide +kernel) (by decide +kernel) seg_2072_0 ?_
  change runQuadMassHi28 64 262144 1 5359348 5359348 4902999657480350263073294 = 4902999657480350263073294
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2073_0 : evalQuadMassHi28Seg 64 5359348 42034 = 4761725070790682355107403 := by decide +kernel
private theorem bin_2073_ok : certInv128FromL 2073 ((eps128Val (2073 - 1) + 1) / 2) ((eps128Val 2073 + 1) / 2) = 476172507079069 := by
  have hL0 : (eps128Val (2073 - 1) + 1) / 2 = 5359348 := by decide +kernel
  have hL1 : (eps128Val 2073 + 1) / 2 = 5401382 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4761725070790682355107403) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 42034) (by decide +kernel) (by decide +kernel) seg_2073_0 ?_
  change runQuadMassHi28 64 262144 1 5401382 5401382 4761725070790682355107403 = 4761725070790682355107403
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2074_0 : evalQuadMassHi28Seg 64 5401382 42363 = 4816997428460880124292326 := by decide +kernel
private theorem bin_2074_ok : certInv128FromL 2074 ((eps128Val (2074 - 1) + 1) / 2) ((eps128Val 2074 + 1) / 2) = 481699742846089 := by
  have hL0 : (eps128Val (2074 - 1) + 1) / 2 = 5401382 := by decide +kernel
  have hL1 : (eps128Val 2074 + 1) / 2 = 5443745 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4816997428460880124292326) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 42363) (by decide +kernel) (by decide +kernel) seg_2074_0 ?_
  change runQuadMassHi28 64 262144 1 5443745 5443745 4816997428460880124292326 = 4816997428460880124292326
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2075_0 : evalQuadMassHi28Seg 64 5443745 42696 = 4839937734379400739737376 := by decide +kernel
private theorem bin_2075_ok : certInv128FromL 2075 ((eps128Val (2075 - 1) + 1) / 2) ((eps128Val 2075 + 1) / 2) = 483993773437941 := by
  have hL0 : (eps128Val (2075 - 1) + 1) / 2 = 5443745 := by decide +kernel
  have hL1 : (eps128Val 2075 + 1) / 2 = 5486441 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4839937734379400739737376) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 42696) (by decide +kernel) (by decide +kernel) seg_2075_0 ?_
  change runQuadMassHi28 64 262144 1 5486441 5486441 4839937734379400739737376 = 4839937734379400739737376
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2076_0 : evalQuadMassHi28Seg 64 5486441 43031 = 4823899929131119788112426 := by decide +kernel
private theorem bin_2076_ok : certInv128FromL 2076 ((eps128Val (2076 - 1) + 1) / 2) ((eps128Val 2076 + 1) / 2) = 482389992913112 := by
  have hL0 : (eps128Val (2076 - 1) + 1) / 2 = 5486441 := by decide +kernel
  have hL1 : (eps128Val 2076 + 1) / 2 = 5529472 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4823899929131119788112426) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 43031) (by decide +kernel) (by decide +kernel) seg_2076_0 ?_
  change runQuadMassHi28 64 262144 1 5529472 5529472 4823899929131119788112426 = 4823899929131119788112426
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2077_0 : evalQuadMassHi28Seg 64 5529472 43368 = 4805435112693732563588358 := by decide +kernel
private theorem bin_2077_ok : certInv128FromL 2077 ((eps128Val (2077 - 1) + 1) / 2) ((eps128Val 2077 + 1) / 2) = 480543511269374 := by
  have hL0 : (eps128Val (2077 - 1) + 1) / 2 = 5529472 := by decide +kernel
  have hL1 : (eps128Val 2077 + 1) / 2 = 5572840 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4805435112693732563588358) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 43368) (by decide +kernel) (by decide +kernel) seg_2077_0 ?_
  change runQuadMassHi28 64 262144 1 5572840 5572840 4805435112693732563588358 = 4805435112693732563588358
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2078_0 : evalQuadMassHi28Seg 64 5572840 43708 = 4828846837498270740501086 := by decide +kernel
private theorem bin_2078_ok : certInv128FromL 2078 ((eps128Val (2078 - 1) + 1) / 2) ((eps128Val 2078 + 1) / 2) = 482884683749828 := by
  have hL0 : (eps128Val (2078 - 1) + 1) / 2 = 5572840 := by decide +kernel
  have hL1 : (eps128Val 2078 + 1) / 2 = 5616548 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4828846837498270740501086) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 43708) (by decide +kernel) (by decide +kernel) seg_2078_0 ?_
  change runQuadMassHi28 64 262144 1 5616548 5616548 4828846837498270740501086 = 4828846837498270740501086
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2079_0 : evalQuadMassHi28Seg 64 5616548 44051 = 4800885988121758924204558 := by decide +kernel
private theorem bin_2079_ok : certInv128FromL 2079 ((eps128Val (2079 - 1) + 1) / 2) ((eps128Val 2079 + 1) / 2) = 480088598812176 := by
  have hL0 : (eps128Val (2079 - 1) + 1) / 2 = 5616548 := by decide +kernel
  have hL1 : (eps128Val 2079 + 1) / 2 = 5660599 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4800885988121758924204558) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 44051) (by decide +kernel) (by decide +kernel) seg_2079_0 ?_
  change runQuadMassHi28 64 262144 1 5660599 5660599 4800885988121758924204558 = 4800885988121758924204558
  exact runQuadMassHi28_done (by decide +kernel)

private theorem node_ok {k : Nat} {v : Int} {l r : SwNatBst Int}
    (hk : certInv128FromL k ((eps128Val (k - 1) + 1) / 2) ((eps128Val k + 1) / 2) = v)
    (hl : ∀ x y, l.get x = some y → certInv128FromL x ((eps128Val (x - 1) + 1) / 2) ((eps128Val x + 1) / 2) = y)
    (hr : ∀ x y, r.get x = some y → certInv128FromL x ((eps128Val (x - 1) + 1) / 2) ((eps128Val x + 1) / 2) = y) :
    ∀ x y, (SwNatBst.node k v l r).get x = some y → certInv128FromL x ((eps128Val (x - 1) + 1) / 2) ((eps128Val x + 1) / 2) = y := by
  intro x y h; simp only [SwNatBst.get] at h
  by_cases h1 : (x == k) = true
  · simp only [h1] at h; simp only [beq_iff_eq] at h1; subst h1; injection h with hy; subst hy; exact hk
  · simp only [h1] at h
    by_cases h2 : x < k
    · simp only [h2, ↓reduceIte] at h; exact hl x y h
    · simp only [h2, ↓reduceIte] at h; exact hr x y h

private theorem empty_ok : ∀ x y, (@SwNatBst.empty Int).get x = some y →
    certInv128FromL x ((eps128Val (x - 1) + 1) / 2) ((eps128Val x + 1) / 2) = y := by
  intro _ _ h; simp [SwNatBst.get] at h

private def sub0 : SwNatBst Int := (NI 1604 663609264957194 (NI 1570 629029498746649 (NI 1553 680470554442893 (NI 1545 632419031024525 (NI 1541 569397161310981 (NI 1539 620683828278377 (NI 1538 601299391295508 (NI 1537 648714170846360 EI EI) EI) (NI 1540 681643081980013 EI EI)) (NI 1543 654030644874885 (NI 1542 694499954546966 EI EI) (NI 1544 654796227182629 EI EI))) (NI 1549 724510963594816 (NI 1547 696404939468426 (NI 1546 604668466503258 EI EI) (NI 1548 617698772073952 EI EI)) (NI 1551 691214569778387 (NI 1550 575140041727690 EI EI) (NI 1552 625996158023943 EI EI)))) (NI 1562 639445263299729 (NI 1558 664880685834137 (NI 1556 649053130118866 (NI 1555 622178485994475 (NI 1554 659249096087199 EI EI) EI) (NI 1557 638661956232794 EI EI)) (NI 1560 659688399882264 (NI 1559 613404173489837 EI EI) (NI 1561 629080286355739 EI EI))) (NI 1566 634272192610796 (NI 1564 644367384355956 (NI 1563 614503107931542 EI EI) (NI 1565 624557950744022 EI EI)) (NI 1568 667845078817634 (NI 1567 639087210772620 EI EI) (NI 1569 695909363470855 EI EI))))) (NI 1587 654306092831520 (NI 1579 643467978352193 (NI 1575 654978176498384 (NI 1573 591335561968805 (NI 1572 638013870918248 (NI 1571 586521374526556 EI EI) EI) (NI 1574 655513554356561 EI EI)) (NI 1577 626876780477532 (NI 1576 645344851744132 EI EI) (NI 1578 648640895705969 EI EI))) (NI 1583 632280700469806 (NI 1581 659842303419107 (NI 1580 629692014228158 EI EI) (NI 1582 594381926895222 EI EI)) (NI 1585 614081969638345 (NI 1584 585026878645811 EI EI) (NI 1586 630254157085375 EI EI)))) (NI 1596 640836423896247 (NI 1592 609152647613774 (NI 1590 651244154194813 (NI 1589 648327667474039 (NI 1588 616347669064938 EI EI) EI) (NI 1591 658264304953199 EI EI)) (NI 1594 631083898115660 (NI 1593 632109337045119 EI EI) (NI 1595 575736561515376 EI EI))) (NI 1600 669664951246499 (NI 1598 645982417772423 (NI 1597 585977368850358 EI EI) (NI 1599 622068220494330 EI EI)) (NI 1602 644556539870480 (NI 1601 623609772798674 EI EI) (NI 1603 570128510418729 EI EI)))))) (NI 1638 578443698998937 (NI 1621 616028005560722 (NI 1613 625264790070672 (NI 1609 568406990815962 (NI 1607 627090741191472 (NI 1606 610366982403847 (NI 1605 607986478797414 EI EI) EI) (NI 1608 646648351655100 EI EI)) (NI 1611 604285503388617 (NI 1610 629605426171052 EI EI) (NI 1612 592752406091699 EI EI))) (NI 1617 645406022901857 (NI 1615 642194373366611 (NI 1614 573477337484408 EI EI) (NI 1616 627215800541674 EI EI)) (NI 1619 603186457304838 (NI 1618 598159553641967 EI EI) (NI 1620 630365678548542 EI EI)))) (NI 1630 627526973277582 (NI 1626 598462037689598 (NI 1624 620391751207174 (NI 1623 640928639142049 (NI 1622 649020896361317 EI EI) EI) (NI 1625 649264088444423 EI EI)) (NI 1628 604234889111146 (NI 1627 633207776635172 EI EI) (NI 1629 602536347552331 EI EI))) (NI 1634 613775993151553 (NI 1632 611882939147385 (NI 1631 598979921728438 EI EI) (NI 1633 633064935165009 EI EI)) (NI 1636 624117259162099 (NI 1635 614705376018867 EI EI) (NI 1637 585624685038847 EI EI))))) (NI 1655 630500010819386 (NI 1647 598658635678348 (NI 1643 636271128521516 (NI 1641 578650140616688 (NI 1640 615853683534180 (NI 1639 626188818557731 EI EI) EI) (NI 1642 582046656523072 EI EI)) (NI 1645 608089394364330 (NI 1644 588981848973452 EI EI) (NI 1646 611077477349821 EI EI))) (NI 1651 610312063742977 (NI 1649 640330254878406 (NI 1648 609275772907319 EI EI) (NI 1650 600015267731637 EI EI)) (NI 1653 586020245706066 (NI 1652 573195182000268 EI EI) (NI 1654 593698699474889 EI EI)))) (NI 1664 601306659255879 (NI 1660 578226160277262 (NI 1658 599280260092264 (NI 1657 613519952035175 (NI 1656 586871008971594 EI EI) EI) (NI 1659 615825784852256 EI EI)) (NI 1662 629237184030382 (NI 1661 634103687067510 EI EI) (NI 1663 583226952182165 EI EI))) (NI 1668 578393301788724 (NI 1666 558427050205609 (NI 1665 632767744455172 EI EI) (NI 1667 605238743624990 EI EI)) (NI 1670 575980986372822 (NI 1669 576212055872245 EI EI) (NI 1671 597386370810445 EI EI)))))))
private theorem sub0_ok : ∀ x y, sub0.get x = some y → certInv128FromL x ((eps128Val (x - 1) + 1) / 2) ((eps128Val x + 1) / 2) = y := (node_ok bin_1604_ok (node_ok bin_1570_ok (node_ok bin_1553_ok (node_ok bin_1545_ok (node_ok bin_1541_ok (node_ok bin_1539_ok (node_ok bin_1538_ok (node_ok bin_1537_ok empty_ok empty_ok) empty_ok) (node_ok bin_1540_ok empty_ok empty_ok)) (node_ok bin_1543_ok (node_ok bin_1542_ok empty_ok empty_ok) (node_ok bin_1544_ok empty_ok empty_ok))) (node_ok bin_1549_ok (node_ok bin_1547_ok (node_ok bin_1546_ok empty_ok empty_ok) (node_ok bin_1548_ok empty_ok empty_ok)) (node_ok bin_1551_ok (node_ok bin_1550_ok empty_ok empty_ok) (node_ok bin_1552_ok empty_ok empty_ok)))) (node_ok bin_1562_ok (node_ok bin_1558_ok (node_ok bin_1556_ok (node_ok bin_1555_ok (node_ok bin_1554_ok empty_ok empty_ok) empty_ok) (node_ok bin_1557_ok empty_ok empty_ok)) (node_ok bin_1560_ok (node_ok bin_1559_ok empty_ok empty_ok) (node_ok bin_1561_ok empty_ok empty_ok))) (node_ok bin_1566_ok (node_ok bin_1564_ok (node_ok bin_1563_ok empty_ok empty_ok) (node_ok bin_1565_ok empty_ok empty_ok)) (node_ok bin_1568_ok (node_ok bin_1567_ok empty_ok empty_ok) (node_ok bin_1569_ok empty_ok empty_ok))))) (node_ok bin_1587_ok (node_ok bin_1579_ok (node_ok bin_1575_ok (node_ok bin_1573_ok (node_ok bin_1572_ok (node_ok bin_1571_ok empty_ok empty_ok) empty_ok) (node_ok bin_1574_ok empty_ok empty_ok)) (node_ok bin_1577_ok (node_ok bin_1576_ok empty_ok empty_ok) (node_ok bin_1578_ok empty_ok empty_ok))) (node_ok bin_1583_ok (node_ok bin_1581_ok (node_ok bin_1580_ok empty_ok empty_ok) (node_ok bin_1582_ok empty_ok empty_ok)) (node_ok bin_1585_ok (node_ok bin_1584_ok empty_ok empty_ok) (node_ok bin_1586_ok empty_ok empty_ok)))) (node_ok bin_1596_ok (node_ok bin_1592_ok (node_ok bin_1590_ok (node_ok bin_1589_ok (node_ok bin_1588_ok empty_ok empty_ok) empty_ok) (node_ok bin_1591_ok empty_ok empty_ok)) (node_ok bin_1594_ok (node_ok bin_1593_ok empty_ok empty_ok) (node_ok bin_1595_ok empty_ok empty_ok))) (node_ok bin_1600_ok (node_ok bin_1598_ok (node_ok bin_1597_ok empty_ok empty_ok) (node_ok bin_1599_ok empty_ok empty_ok)) (node_ok bin_1602_ok (node_ok bin_1601_ok empty_ok empty_ok) (node_ok bin_1603_ok empty_ok empty_ok)))))) (node_ok bin_1638_ok (node_ok bin_1621_ok (node_ok bin_1613_ok (node_ok bin_1609_ok (node_ok bin_1607_ok (node_ok bin_1606_ok (node_ok bin_1605_ok empty_ok empty_ok) empty_ok) (node_ok bin_1608_ok empty_ok empty_ok)) (node_ok bin_1611_ok (node_ok bin_1610_ok empty_ok empty_ok) (node_ok bin_1612_ok empty_ok empty_ok))) (node_ok bin_1617_ok (node_ok bin_1615_ok (node_ok bin_1614_ok empty_ok empty_ok) (node_ok bin_1616_ok empty_ok empty_ok)) (node_ok bin_1619_ok (node_ok bin_1618_ok empty_ok empty_ok) (node_ok bin_1620_ok empty_ok empty_ok)))) (node_ok bin_1630_ok (node_ok bin_1626_ok (node_ok bin_1624_ok (node_ok bin_1623_ok (node_ok bin_1622_ok empty_ok empty_ok) empty_ok) (node_ok bin_1625_ok empty_ok empty_ok)) (node_ok bin_1628_ok (node_ok bin_1627_ok empty_ok empty_ok) (node_ok bin_1629_ok empty_ok empty_ok))) (node_ok bin_1634_ok (node_ok bin_1632_ok (node_ok bin_1631_ok empty_ok empty_ok) (node_ok bin_1633_ok empty_ok empty_ok)) (node_ok bin_1636_ok (node_ok bin_1635_ok empty_ok empty_ok) (node_ok bin_1637_ok empty_ok empty_ok))))) (node_ok bin_1655_ok (node_ok bin_1647_ok (node_ok bin_1643_ok (node_ok bin_1641_ok (node_ok bin_1640_ok (node_ok bin_1639_ok empty_ok empty_ok) empty_ok) (node_ok bin_1642_ok empty_ok empty_ok)) (node_ok bin_1645_ok (node_ok bin_1644_ok empty_ok empty_ok) (node_ok bin_1646_ok empty_ok empty_ok))) (node_ok bin_1651_ok (node_ok bin_1649_ok (node_ok bin_1648_ok empty_ok empty_ok) (node_ok bin_1650_ok empty_ok empty_ok)) (node_ok bin_1653_ok (node_ok bin_1652_ok empty_ok empty_ok) (node_ok bin_1654_ok empty_ok empty_ok)))) (node_ok bin_1664_ok (node_ok bin_1660_ok (node_ok bin_1658_ok (node_ok bin_1657_ok (node_ok bin_1656_ok empty_ok empty_ok) empty_ok) (node_ok bin_1659_ok empty_ok empty_ok)) (node_ok bin_1662_ok (node_ok bin_1661_ok empty_ok empty_ok) (node_ok bin_1663_ok empty_ok empty_ok))) (node_ok bin_1668_ok (node_ok bin_1666_ok (node_ok bin_1665_ok empty_ok empty_ok) (node_ok bin_1667_ok empty_ok empty_ok)) (node_ok bin_1670_ok (node_ok bin_1669_ok empty_ok empty_ok) (node_ok bin_1671_ok empty_ok empty_ok)))))))
private def sub1 : SwNatBst Int := (NI 1740 593973257358862 (NI 1706 583459234336728 (NI 1689 587973661869980 (NI 1681 568153422829618 (NI 1677 623220382031658 (NI 1675 612244143357539 (NI 1674 600288250800863 (NI 1673 602788589901240 EI EI) EI) (NI 1676 553853108698181 EI EI)) (NI 1679 609553909079865 (NI 1678 593972707826532 EI EI) (NI 1680 622746174090605 EI EI))) (NI 1685 604757348480118 (NI 1683 600545264078800 (NI 1682 581636788047338 EI EI) (NI 1684 597748530103353 EI EI)) (NI 1687 599193290522788 (NI 1686 598128916230364 EI EI) (NI 1688 586973416621321 EI EI)))) (NI 1698 593281598522283 (NI 1694 568993406288611 (NI 1692 585265085467503 (NI 1691 584412109504814 (NI 1690 579692737410095 EI EI) EI) (NI 1693 602444054360753 EI EI)) (NI 1696 576119508494938 (NI 1695 591370263405813 EI EI) (NI 1697 606683914777065 EI EI))) (NI 1702 600231283593542 (NI 1700 594337708191547 (NI 1699 593829651627593 EI EI) (NI 1701 594929259015839 EI EI)) (NI 1704 591028975880422 (NI 1703 570536004995584 EI EI) (NI 1705 601213632450754 EI EI))))) (NI 1723 563899770037881 (NI 1715 580460524484577 (NI 1711 583242155992786 (NI 1709 562038130058243 (NI 1708 571223279136971 (NI 1707 596789580708079 EI EI) EI) (NI 1710 575035399318924 EI EI)) (NI 1713 600427328555124 (NI 1712 556750598073315 EI EI) (NI 1714 578839273270002 EI EI))) (NI 1719 589148632740374 (NI 1717 565492131862576 (NI 1716 594044854998009 EI EI) (NI 1718 584895161315588 EI EI)) (NI 1721 585855468084508 (NI 1720 586070333792022 EI EI) (NI 1722 582687892809765 EI EI)))) (NI 1732 585595681588533 (NI 1728 580812804893792 (NI 1726 555026476916840 (NI 1725 593153618379099 (NI 1724 603503171529222 EI EI) EI) (NI 1727 590868874823775 EI EI)) (NI 1730 579960792100874 (NI 1729 577640914632725 EI EI) (NI 1731 539151706197236 EI EI))) (NI 1736 565058177619307 (NI 1734 596258010639413 (NI 1733 563881572223616 EI EI) (NI 1735 589011272684852 EI EI)) (NI 1738 575302907012035 (NI 1737 591384011752716 EI EI) (NI 1739 577171670009121 EI EI)))))) (NI 1774 560117483826443 (NI 1757 564081915269616 (NI 1749 565335222170781 (NI 1745 584440001784592 (NI 1743 567991325600651 (NI 1742 572448551135741 (NI 1741 555769756795486 EI EI) EI) (NI 1744 598813955360158 EI EI)) (NI 1747 567155196494777 (NI 1746 546438523913639 EI EI) (NI 1748 570973317414178 EI EI))) (NI 1753 571734175708538 (NI 1751 568102464767028 (NI 1750 591061255128996 EI EI) (NI 1752 577325978995322 EI EI)) (NI 1755 560669640359086 (NI 1754 568401336041712 EI EI) (NI 1756 576117463718114 EI EI)))) (NI 1766 552331172481586 (NI 1762 550798312376496 (NI 1760 563803195855271 (NI 1759 579067271909749 (NI 1758 569408999128119 EI EI) EI) (NI 1761 573205457989823 EI EI)) (NI 1764 575558689610882 (NI 1763 548667428517925 EI EI) (NI 1765 569008249343702 EI EI))) (NI 1770 585858097862834 (NI 1768 563916530954345 (NI 1767 546002854488808 EI EI) (NI 1769 581509155456791 EI EI)) (NI 1772 569987926614021 (NI 1771 559647884746282 EI EI) (NI 1773 560669058090999 EI EI))))) (NI 1791 568743962088442 (NI 1783 558846241391945 (NI 1779 568290150488924 (NI 1777 564043806420869 (NI 1776 551487475105916 (NI 1775 547237589360537 EI EI) EI) (NI 1778 560623655016186 EI EI)) (NI 1781 554888415503078 (NI 1780 572935865351503 EI EI) (NI 1782 583077235516280 EI EI))) (NI 1787 558109380029340 (NI 1785 559033493721446 (NI 1784 552668005344705 EI EI) (NI 1786 555514297855022 EI EI)) (NI 1789 553776698969663 (NI 1788 581359412833282 EI EI) (NI 1790 578284226574693 EI EI)))) (NI 1800 551311944035837 (NI 1796 546120751235023 (NI 1794 566274242743879 (NI 1793 539168812635551 (NI 1792 549288303372504 EI EI) EI) (NI 1795 545528790239555 EI EI)) (NI 1798 555155219735291 (NI 1797 565933330597699 EI EI) (NI 1799 564309760677060 EI EI))) (NI 1804 541192984823778 (NI 1802 538860975264723 (NI 1801 566428787566316 EI EI) (NI 1803 555373069905154 EI EI)) (NI 1806 559715127216864 (NI 1805 557405237779937 EI EI) (NI 1807 543500537542800 EI EI)))))))
private theorem sub1_ok : ∀ x y, sub1.get x = some y → certInv128FromL x ((eps128Val (x - 1) + 1) / 2) ((eps128Val x + 1) / 2) = y := (node_ok bin_1740_ok (node_ok bin_1706_ok (node_ok bin_1689_ok (node_ok bin_1681_ok (node_ok bin_1677_ok (node_ok bin_1675_ok (node_ok bin_1674_ok (node_ok bin_1673_ok empty_ok empty_ok) empty_ok) (node_ok bin_1676_ok empty_ok empty_ok)) (node_ok bin_1679_ok (node_ok bin_1678_ok empty_ok empty_ok) (node_ok bin_1680_ok empty_ok empty_ok))) (node_ok bin_1685_ok (node_ok bin_1683_ok (node_ok bin_1682_ok empty_ok empty_ok) (node_ok bin_1684_ok empty_ok empty_ok)) (node_ok bin_1687_ok (node_ok bin_1686_ok empty_ok empty_ok) (node_ok bin_1688_ok empty_ok empty_ok)))) (node_ok bin_1698_ok (node_ok bin_1694_ok (node_ok bin_1692_ok (node_ok bin_1691_ok (node_ok bin_1690_ok empty_ok empty_ok) empty_ok) (node_ok bin_1693_ok empty_ok empty_ok)) (node_ok bin_1696_ok (node_ok bin_1695_ok empty_ok empty_ok) (node_ok bin_1697_ok empty_ok empty_ok))) (node_ok bin_1702_ok (node_ok bin_1700_ok (node_ok bin_1699_ok empty_ok empty_ok) (node_ok bin_1701_ok empty_ok empty_ok)) (node_ok bin_1704_ok (node_ok bin_1703_ok empty_ok empty_ok) (node_ok bin_1705_ok empty_ok empty_ok))))) (node_ok bin_1723_ok (node_ok bin_1715_ok (node_ok bin_1711_ok (node_ok bin_1709_ok (node_ok bin_1708_ok (node_ok bin_1707_ok empty_ok empty_ok) empty_ok) (node_ok bin_1710_ok empty_ok empty_ok)) (node_ok bin_1713_ok (node_ok bin_1712_ok empty_ok empty_ok) (node_ok bin_1714_ok empty_ok empty_ok))) (node_ok bin_1719_ok (node_ok bin_1717_ok (node_ok bin_1716_ok empty_ok empty_ok) (node_ok bin_1718_ok empty_ok empty_ok)) (node_ok bin_1721_ok (node_ok bin_1720_ok empty_ok empty_ok) (node_ok bin_1722_ok empty_ok empty_ok)))) (node_ok bin_1732_ok (node_ok bin_1728_ok (node_ok bin_1726_ok (node_ok bin_1725_ok (node_ok bin_1724_ok empty_ok empty_ok) empty_ok) (node_ok bin_1727_ok empty_ok empty_ok)) (node_ok bin_1730_ok (node_ok bin_1729_ok empty_ok empty_ok) (node_ok bin_1731_ok empty_ok empty_ok))) (node_ok bin_1736_ok (node_ok bin_1734_ok (node_ok bin_1733_ok empty_ok empty_ok) (node_ok bin_1735_ok empty_ok empty_ok)) (node_ok bin_1738_ok (node_ok bin_1737_ok empty_ok empty_ok) (node_ok bin_1739_ok empty_ok empty_ok)))))) (node_ok bin_1774_ok (node_ok bin_1757_ok (node_ok bin_1749_ok (node_ok bin_1745_ok (node_ok bin_1743_ok (node_ok bin_1742_ok (node_ok bin_1741_ok empty_ok empty_ok) empty_ok) (node_ok bin_1744_ok empty_ok empty_ok)) (node_ok bin_1747_ok (node_ok bin_1746_ok empty_ok empty_ok) (node_ok bin_1748_ok empty_ok empty_ok))) (node_ok bin_1753_ok (node_ok bin_1751_ok (node_ok bin_1750_ok empty_ok empty_ok) (node_ok bin_1752_ok empty_ok empty_ok)) (node_ok bin_1755_ok (node_ok bin_1754_ok empty_ok empty_ok) (node_ok bin_1756_ok empty_ok empty_ok)))) (node_ok bin_1766_ok (node_ok bin_1762_ok (node_ok bin_1760_ok (node_ok bin_1759_ok (node_ok bin_1758_ok empty_ok empty_ok) empty_ok) (node_ok bin_1761_ok empty_ok empty_ok)) (node_ok bin_1764_ok (node_ok bin_1763_ok empty_ok empty_ok) (node_ok bin_1765_ok empty_ok empty_ok))) (node_ok bin_1770_ok (node_ok bin_1768_ok (node_ok bin_1767_ok empty_ok empty_ok) (node_ok bin_1769_ok empty_ok empty_ok)) (node_ok bin_1772_ok (node_ok bin_1771_ok empty_ok empty_ok) (node_ok bin_1773_ok empty_ok empty_ok))))) (node_ok bin_1791_ok (node_ok bin_1783_ok (node_ok bin_1779_ok (node_ok bin_1777_ok (node_ok bin_1776_ok (node_ok bin_1775_ok empty_ok empty_ok) empty_ok) (node_ok bin_1778_ok empty_ok empty_ok)) (node_ok bin_1781_ok (node_ok bin_1780_ok empty_ok empty_ok) (node_ok bin_1782_ok empty_ok empty_ok))) (node_ok bin_1787_ok (node_ok bin_1785_ok (node_ok bin_1784_ok empty_ok empty_ok) (node_ok bin_1786_ok empty_ok empty_ok)) (node_ok bin_1789_ok (node_ok bin_1788_ok empty_ok empty_ok) (node_ok bin_1790_ok empty_ok empty_ok)))) (node_ok bin_1800_ok (node_ok bin_1796_ok (node_ok bin_1794_ok (node_ok bin_1793_ok (node_ok bin_1792_ok empty_ok empty_ok) empty_ok) (node_ok bin_1795_ok empty_ok empty_ok)) (node_ok bin_1798_ok (node_ok bin_1797_ok empty_ok empty_ok) (node_ok bin_1799_ok empty_ok empty_ok))) (node_ok bin_1804_ok (node_ok bin_1802_ok (node_ok bin_1801_ok empty_ok empty_ok) (node_ok bin_1803_ok empty_ok empty_ok)) (node_ok bin_1806_ok (node_ok bin_1805_ok empty_ok empty_ok) (node_ok bin_1807_ok empty_ok empty_ok)))))))
private def sub2 : SwNatBst Int := (NI 1876 525784346285205 (NI 1842 545082752916882 (NI 1825 550884363382631 (NI 1817 554824085343729 (NI 1813 537063753726480 (NI 1811 550524701384751 (NI 1810 557764782208570 (NI 1809 548225453867224 EI EI) EI) (NI 1812 561303201902752 EI EI)) (NI 1815 566340503131381 (NI 1814 554598769996616 EI EI) (NI 1816 547394838949082 EI EI))) (NI 1821 549709369355574 (NI 1819 554324306492535 (NI 1818 547118081926503 EI EI) (NI 1820 560733092697746 EI EI)) (NI 1823 534025706322608 (NI 1822 551445208203289 EI EI) (NI 1824 540911529487883 EI EI)))) (NI 1834 548297885852808 (NI 1830 537850012136483 (NI 1828 528679091124746 (NI 1827 546158425747680 (NI 1826 545984951560124 EI EI) EI) (NI 1829 559557052692531 EI EI)) (NI 1832 537487089151290 (NI 1831 553971227892139 EI EI) (NI 1833 554464030287775 EI EI))) (NI 1838 539642846809341 (NI 1836 533908155679862 (NI 1835 548244126667728 EI EI) (NI 1837 549773369314652 EI EI)) (NI 1840 555348097394339 (NI 1839 530818685867398 EI EI) (NI 1841 524351700554898 EI EI))))) (NI 1859 541591798128434 (NI 1851 530719780567701 (NI 1847 531207426467404 (NI 1845 540778141619799 (NI 1844 544989045321635 (NI 1843 544785497334109 EI EI) EI) (NI 1846 560057801662479 EI EI)) (NI 1849 548700955748897 (NI 1848 548138831858841 EI EI) (NI 1850 542810463391817 EI EI))) (NI 1855 536333137404003 (NI 1853 544252551555104 (NI 1852 549061459595705 EI EI) (NI 1854 539513718689865 EI EI)) (NI 1857 547068140678569 (NI 1856 526526375507023 EI EI) (NI 1858 543826428306154 EI EI)))) (NI 1868 533357776947243 (NI 1864 537459135726219 (NI 1862 531482245503748 (NI 1861 533651606189392 (NI 1860 536893454699717 EI EI) EI) (NI 1863 539781130885652 EI EI)) (NI 1866 538041502593978 (NI 1865 533760252148511 EI EI) (NI 1867 547313598201724 EI EI))) (NI 1872 533069226552367 (NI 1870 529172448155270 (NI 1869 531500302928613 EI EI) (NI 1871 528654991223824 EI EI)) (NI 1874 540671915015916 (NI 1873 539535209286665 EI EI) (NI 1875 528103959295753 EI EI)))))) (NI 1910 519026375146709 (NI 1893 533940615953912 (NI 1885 524755187550026 (NI 1881 521035752322280 (NI 1879 538965219803606 (NI 1878 522725921470284 (NI 1877 528956839951007 EI EI) EI) (NI 1880 535152775273885 EI EI)) (NI 1883 524001210239031 (NI 1882 537233735638435 EI EI) (NI 1884 537449331379333 EI EI))) (NI 1889 524281849576971 (NI 1887 533313422874001 (NI 1886 531100866933553 EI EI) (NI 1888 526824369670231 EI EI)) (NI 1891 523481510651541 (NI 1890 544272083448864 EI EI) (NI 1892 525135820286773 EI EI)))) (NI 1902 536200315741167 (NI 1898 522223672580048 (NI 1896 534538517565608 (NI 1895 523395003306492 (NI 1894 532436710545565 EI EI) EI) (NI 1897 523041871519212 EI EI)) (NI 1900 519885237443706 (NI 1899 526845045390692 EI EI) (NI 1901 542195767137518 EI EI))) (NI 1906 524172339134034 (NI 1904 520250641501308 (NI 1903 518365578993425 EI EI) (NI 1905 522405819001932 EI EI)) (NI 1908 519738417428423 (NI 1907 522120882534709 EI EI) (NI 1909 527758840647703 EI EI))))) (NI 1927 524538603630312 (NI 1919 520282604467154 (NI 1915 515402161862746 (NI 1913 533595030748710 (NI 1912 517153749040786 (NI 1911 520567746463426 EI EI) EI) (NI 1914 526173459117075 EI EI)) (NI 1917 526265759865731 (NI 1916 525966187663334 EI EI) (NI 1918 534967445756429 EI EI))) (NI 1923 519883356648581 (NI 1921 517703109852030 (NI 1920 523901158059090 EI EI) (NI 1922 516092010732861 EI EI)) (NI 1925 519790527811241 (NI 1924 515507584953331 EI EI) (NI 1926 525430234069382 EI EI)))) (NI 1936 527400786458943 (NI 1932 521215397833343 (NI 1930 510676457559056 (NI 1929 508656534127665 (NI 1928 505165338236667 EI EI) EI) (NI 1931 510923140916973 EI EI)) (NI 1934 516164306425200 (NI 1933 530439041891324 EI EI) (NI 1935 509920642741576 EI EI))) (NI 1940 523492663192782 (NI 1938 505885849085040 (NI 1937 524329142749412 EI EI) (NI 1939 511732815015100 EI EI)) (NI 1942 509966950712889 (NI 1941 515008213272737 EI EI) (NI 1943 519086717594285 EI EI)))))))
private theorem sub2_ok : ∀ x y, sub2.get x = some y → certInv128FromL x ((eps128Val (x - 1) + 1) / 2) ((eps128Val x + 1) / 2) = y := (node_ok bin_1876_ok (node_ok bin_1842_ok (node_ok bin_1825_ok (node_ok bin_1817_ok (node_ok bin_1813_ok (node_ok bin_1811_ok (node_ok bin_1810_ok (node_ok bin_1809_ok empty_ok empty_ok) empty_ok) (node_ok bin_1812_ok empty_ok empty_ok)) (node_ok bin_1815_ok (node_ok bin_1814_ok empty_ok empty_ok) (node_ok bin_1816_ok empty_ok empty_ok))) (node_ok bin_1821_ok (node_ok bin_1819_ok (node_ok bin_1818_ok empty_ok empty_ok) (node_ok bin_1820_ok empty_ok empty_ok)) (node_ok bin_1823_ok (node_ok bin_1822_ok empty_ok empty_ok) (node_ok bin_1824_ok empty_ok empty_ok)))) (node_ok bin_1834_ok (node_ok bin_1830_ok (node_ok bin_1828_ok (node_ok bin_1827_ok (node_ok bin_1826_ok empty_ok empty_ok) empty_ok) (node_ok bin_1829_ok empty_ok empty_ok)) (node_ok bin_1832_ok (node_ok bin_1831_ok empty_ok empty_ok) (node_ok bin_1833_ok empty_ok empty_ok))) (node_ok bin_1838_ok (node_ok bin_1836_ok (node_ok bin_1835_ok empty_ok empty_ok) (node_ok bin_1837_ok empty_ok empty_ok)) (node_ok bin_1840_ok (node_ok bin_1839_ok empty_ok empty_ok) (node_ok bin_1841_ok empty_ok empty_ok))))) (node_ok bin_1859_ok (node_ok bin_1851_ok (node_ok bin_1847_ok (node_ok bin_1845_ok (node_ok bin_1844_ok (node_ok bin_1843_ok empty_ok empty_ok) empty_ok) (node_ok bin_1846_ok empty_ok empty_ok)) (node_ok bin_1849_ok (node_ok bin_1848_ok empty_ok empty_ok) (node_ok bin_1850_ok empty_ok empty_ok))) (node_ok bin_1855_ok (node_ok bin_1853_ok (node_ok bin_1852_ok empty_ok empty_ok) (node_ok bin_1854_ok empty_ok empty_ok)) (node_ok bin_1857_ok (node_ok bin_1856_ok empty_ok empty_ok) (node_ok bin_1858_ok empty_ok empty_ok)))) (node_ok bin_1868_ok (node_ok bin_1864_ok (node_ok bin_1862_ok (node_ok bin_1861_ok (node_ok bin_1860_ok empty_ok empty_ok) empty_ok) (node_ok bin_1863_ok empty_ok empty_ok)) (node_ok bin_1866_ok (node_ok bin_1865_ok empty_ok empty_ok) (node_ok bin_1867_ok empty_ok empty_ok))) (node_ok bin_1872_ok (node_ok bin_1870_ok (node_ok bin_1869_ok empty_ok empty_ok) (node_ok bin_1871_ok empty_ok empty_ok)) (node_ok bin_1874_ok (node_ok bin_1873_ok empty_ok empty_ok) (node_ok bin_1875_ok empty_ok empty_ok)))))) (node_ok bin_1910_ok (node_ok bin_1893_ok (node_ok bin_1885_ok (node_ok bin_1881_ok (node_ok bin_1879_ok (node_ok bin_1878_ok (node_ok bin_1877_ok empty_ok empty_ok) empty_ok) (node_ok bin_1880_ok empty_ok empty_ok)) (node_ok bin_1883_ok (node_ok bin_1882_ok empty_ok empty_ok) (node_ok bin_1884_ok empty_ok empty_ok))) (node_ok bin_1889_ok (node_ok bin_1887_ok (node_ok bin_1886_ok empty_ok empty_ok) (node_ok bin_1888_ok empty_ok empty_ok)) (node_ok bin_1891_ok (node_ok bin_1890_ok empty_ok empty_ok) (node_ok bin_1892_ok empty_ok empty_ok)))) (node_ok bin_1902_ok (node_ok bin_1898_ok (node_ok bin_1896_ok (node_ok bin_1895_ok (node_ok bin_1894_ok empty_ok empty_ok) empty_ok) (node_ok bin_1897_ok empty_ok empty_ok)) (node_ok bin_1900_ok (node_ok bin_1899_ok empty_ok empty_ok) (node_ok bin_1901_ok empty_ok empty_ok))) (node_ok bin_1906_ok (node_ok bin_1904_ok (node_ok bin_1903_ok empty_ok empty_ok) (node_ok bin_1905_ok empty_ok empty_ok)) (node_ok bin_1908_ok (node_ok bin_1907_ok empty_ok empty_ok) (node_ok bin_1909_ok empty_ok empty_ok))))) (node_ok bin_1927_ok (node_ok bin_1919_ok (node_ok bin_1915_ok (node_ok bin_1913_ok (node_ok bin_1912_ok (node_ok bin_1911_ok empty_ok empty_ok) empty_ok) (node_ok bin_1914_ok empty_ok empty_ok)) (node_ok bin_1917_ok (node_ok bin_1916_ok empty_ok empty_ok) (node_ok bin_1918_ok empty_ok empty_ok))) (node_ok bin_1923_ok (node_ok bin_1921_ok (node_ok bin_1920_ok empty_ok empty_ok) (node_ok bin_1922_ok empty_ok empty_ok)) (node_ok bin_1925_ok (node_ok bin_1924_ok empty_ok empty_ok) (node_ok bin_1926_ok empty_ok empty_ok)))) (node_ok bin_1936_ok (node_ok bin_1932_ok (node_ok bin_1930_ok (node_ok bin_1929_ok (node_ok bin_1928_ok empty_ok empty_ok) empty_ok) (node_ok bin_1931_ok empty_ok empty_ok)) (node_ok bin_1934_ok (node_ok bin_1933_ok empty_ok empty_ok) (node_ok bin_1935_ok empty_ok empty_ok))) (node_ok bin_1940_ok (node_ok bin_1938_ok (node_ok bin_1937_ok empty_ok empty_ok) (node_ok bin_1939_ok empty_ok empty_ok)) (node_ok bin_1942_ok (node_ok bin_1941_ok empty_ok empty_ok) (node_ok bin_1943_ok empty_ok empty_ok)))))))
private def sub3 : SwNatBst Int := (NI 2012 496282040229116 (NI 1978 505955215201920 (NI 1961 513187549981519 (NI 1953 512116708210339 (NI 1949 516861118249536 (NI 1947 521758232995811 (NI 1946 505065667318261 (NI 1945 509023681223799 EI EI) EI) (NI 1948 515996676852607 EI EI)) (NI 1951 517006935302639 (NI 1950 504585671503409 EI EI) (NI 1952 513005457467658 EI EI))) (NI 1957 503949588692952 (NI 1955 502303153938452 (NI 1954 510231681472145 EI EI) (NI 1956 511840592407929 EI EI)) (NI 1959 518312913614761 (NI 1958 509629132925233 EI EI) (NI 1960 518793832100535 EI EI)))) (NI 1970 506413820195813 (NI 1966 510443548063921 (NI 1964 512402525670613 (NI 1963 511599754807972 (NI 1962 499687434454456 EI EI) EI) (NI 1965 505613090828470 EI EI)) (NI 1968 504037045544805 (NI 1967 511596661753036 EI EI) (NI 1969 503259774349827 EI EI))) (NI 1974 510751048319605 (NI 1972 514688917339039 (NI 1971 514826220870605 EI EI) (NI 1973 506626479219562 EI EI)) (NI 1976 507393701313194 (NI 1975 504196657262503 EI EI) (NI 1977 504817721390989 EI EI))))) (NI 1995 503033588890492 (NI 1987 500539631169096 (NI 1983 504025392184030 (NI 1981 510264031409481 (NI 1980 507733894888157 (NI 1979 499132412261112 EI EI) EI) (NI 1982 505334451029827 EI EI)) (NI 1985 501390903282323 (NI 1984 504573702768524 EI EI) (NI 1986 503920417302185 EI EI))) (NI 1991 499593387286773 (NI 1989 502284594859641 (NI 1988 496821671216541 EI EI) (NI 1990 498906053722314 EI EI)) (NI 1993 498648028522425 (NI 1992 503790532024607 EI EI) (NI 1994 498201980291380 EI EI)))) (NI 2004 507421392776963 (NI 2000 497228585755026 (NI 1998 499211028179883 (NI 1997 502314621932421 (NI 1996 509457398249621 EI EI) EI) (NI 1999 499483243833367 EI EI)) (NI 2002 499724246569100 (NI 2001 500874946585698 EI EI) (NI 2003 495985674304756 EI EI))) (NI 2008 499394090786741 (NI 2006 490934935479494 (NI 2005 498752267709179 EI EI) (NI 2007 493505658374089 EI EI)) (NI 2010 501837043089310 (NI 2009 497501717267064 EI EI) (NI 2011 495829256613689 EI EI)))))) (NI 2046 492999854586808 (NI 2029 495123986504848 (NI 2021 493724672293544 (NI 2017 498435758261041 (NI 2015 502187009187352 (NI 2014 491681054502280 (NI 2013 503714191478804 EI EI) EI) (NI 2016 498579852854809 EI EI)) (NI 2019 497529765396488 (NI 2018 495549977967003 EI EI) (NI 2020 491140193149871 EI EI))) (NI 2025 491912802892470 (NI 2023 496082640215709 (NI 2022 496514607577251 EI EI) (NI 2024 491397808638750 EI EI)) (NI 2027 489462976067336 (NI 2026 494123157678450 EI EI) (NI 2028 493982390141183 EI EI)))) (NI 2038 494727087753636 (NI 2034 492544781887910 (NI 2032 490296314816753 (NI 2031 487948592990821 (NI 2030 494902885565115 EI EI) EI) (NI 2033 494642139428601 EI EI)) (NI 2036 489121627838860 (NI 2035 489833308334000 EI EI) (NI 2037 488381991657803 EI EI))) (NI 2042 484593949967961 (NI 2040 492105674555206 (NI 2039 489181482210972 EI EI) (NI 2041 488157858711676 EI EI)) (NI 2044 493866676960680 (NI 2043 495635427087009 EI EI) (NI 2045 485641120383827 EI EI))))) (NI 2063 479915591327907 (NI 2055 486146442194921 (NI 2051 487220578338520 (NI 2049 491765239195163 (NI 2048 483987388271390 (NI 2047 490412133470006 EI EI) EI) (NI 2050 482376018824119 EI EI)) (NI 2053 492169673503290 (NI 2052 485078622255875 EI EI) (NI 2054 487369816586241 EI EI))) (NI 2059 488292836941855 (NI 2057 487456337340128 (NI 2056 481308747436638 EI EI) (NI 2058 488258193227039 EI EI)) (NI 2061 485105713083044 (NI 2060 483972435213859 EI EI) (NI 2062 479309977347836 EI EI)))) (NI 2072 490299965748036 (NI 2068 482677709804610 (NI 2066 478891026453281 (NI 2065 486507760509648 (NI 2064 486936242374129 EI EI) EI) (NI 2067 485008724993496 EI EI)) (NI 2070 483477004661837 (NI 2069 488228008597994 EI EI) (NI 2071 483018502553645 EI EI))) (NI 2076 482389992913112 (NI 2074 481699742846089 (NI 2073 476172507079069 EI EI) (NI 2075 483993773437941 EI EI)) (NI 2078 482884683749828 (NI 2077 480543511269374 EI EI) (NI 2079 480088598812176 EI EI)))))))
private theorem sub3_ok : ∀ x y, sub3.get x = some y → certInv128FromL x ((eps128Val (x - 1) + 1) / 2) ((eps128Val x + 1) / 2) = y := (node_ok bin_2012_ok (node_ok bin_1978_ok (node_ok bin_1961_ok (node_ok bin_1953_ok (node_ok bin_1949_ok (node_ok bin_1947_ok (node_ok bin_1946_ok (node_ok bin_1945_ok empty_ok empty_ok) empty_ok) (node_ok bin_1948_ok empty_ok empty_ok)) (node_ok bin_1951_ok (node_ok bin_1950_ok empty_ok empty_ok) (node_ok bin_1952_ok empty_ok empty_ok))) (node_ok bin_1957_ok (node_ok bin_1955_ok (node_ok bin_1954_ok empty_ok empty_ok) (node_ok bin_1956_ok empty_ok empty_ok)) (node_ok bin_1959_ok (node_ok bin_1958_ok empty_ok empty_ok) (node_ok bin_1960_ok empty_ok empty_ok)))) (node_ok bin_1970_ok (node_ok bin_1966_ok (node_ok bin_1964_ok (node_ok bin_1963_ok (node_ok bin_1962_ok empty_ok empty_ok) empty_ok) (node_ok bin_1965_ok empty_ok empty_ok)) (node_ok bin_1968_ok (node_ok bin_1967_ok empty_ok empty_ok) (node_ok bin_1969_ok empty_ok empty_ok))) (node_ok bin_1974_ok (node_ok bin_1972_ok (node_ok bin_1971_ok empty_ok empty_ok) (node_ok bin_1973_ok empty_ok empty_ok)) (node_ok bin_1976_ok (node_ok bin_1975_ok empty_ok empty_ok) (node_ok bin_1977_ok empty_ok empty_ok))))) (node_ok bin_1995_ok (node_ok bin_1987_ok (node_ok bin_1983_ok (node_ok bin_1981_ok (node_ok bin_1980_ok (node_ok bin_1979_ok empty_ok empty_ok) empty_ok) (node_ok bin_1982_ok empty_ok empty_ok)) (node_ok bin_1985_ok (node_ok bin_1984_ok empty_ok empty_ok) (node_ok bin_1986_ok empty_ok empty_ok))) (node_ok bin_1991_ok (node_ok bin_1989_ok (node_ok bin_1988_ok empty_ok empty_ok) (node_ok bin_1990_ok empty_ok empty_ok)) (node_ok bin_1993_ok (node_ok bin_1992_ok empty_ok empty_ok) (node_ok bin_1994_ok empty_ok empty_ok)))) (node_ok bin_2004_ok (node_ok bin_2000_ok (node_ok bin_1998_ok (node_ok bin_1997_ok (node_ok bin_1996_ok empty_ok empty_ok) empty_ok) (node_ok bin_1999_ok empty_ok empty_ok)) (node_ok bin_2002_ok (node_ok bin_2001_ok empty_ok empty_ok) (node_ok bin_2003_ok empty_ok empty_ok))) (node_ok bin_2008_ok (node_ok bin_2006_ok (node_ok bin_2005_ok empty_ok empty_ok) (node_ok bin_2007_ok empty_ok empty_ok)) (node_ok bin_2010_ok (node_ok bin_2009_ok empty_ok empty_ok) (node_ok bin_2011_ok empty_ok empty_ok)))))) (node_ok bin_2046_ok (node_ok bin_2029_ok (node_ok bin_2021_ok (node_ok bin_2017_ok (node_ok bin_2015_ok (node_ok bin_2014_ok (node_ok bin_2013_ok empty_ok empty_ok) empty_ok) (node_ok bin_2016_ok empty_ok empty_ok)) (node_ok bin_2019_ok (node_ok bin_2018_ok empty_ok empty_ok) (node_ok bin_2020_ok empty_ok empty_ok))) (node_ok bin_2025_ok (node_ok bin_2023_ok (node_ok bin_2022_ok empty_ok empty_ok) (node_ok bin_2024_ok empty_ok empty_ok)) (node_ok bin_2027_ok (node_ok bin_2026_ok empty_ok empty_ok) (node_ok bin_2028_ok empty_ok empty_ok)))) (node_ok bin_2038_ok (node_ok bin_2034_ok (node_ok bin_2032_ok (node_ok bin_2031_ok (node_ok bin_2030_ok empty_ok empty_ok) empty_ok) (node_ok bin_2033_ok empty_ok empty_ok)) (node_ok bin_2036_ok (node_ok bin_2035_ok empty_ok empty_ok) (node_ok bin_2037_ok empty_ok empty_ok))) (node_ok bin_2042_ok (node_ok bin_2040_ok (node_ok bin_2039_ok empty_ok empty_ok) (node_ok bin_2041_ok empty_ok empty_ok)) (node_ok bin_2044_ok (node_ok bin_2043_ok empty_ok empty_ok) (node_ok bin_2045_ok empty_ok empty_ok))))) (node_ok bin_2063_ok (node_ok bin_2055_ok (node_ok bin_2051_ok (node_ok bin_2049_ok (node_ok bin_2048_ok (node_ok bin_2047_ok empty_ok empty_ok) empty_ok) (node_ok bin_2050_ok empty_ok empty_ok)) (node_ok bin_2053_ok (node_ok bin_2052_ok empty_ok empty_ok) (node_ok bin_2054_ok empty_ok empty_ok))) (node_ok bin_2059_ok (node_ok bin_2057_ok (node_ok bin_2056_ok empty_ok empty_ok) (node_ok bin_2058_ok empty_ok empty_ok)) (node_ok bin_2061_ok (node_ok bin_2060_ok empty_ok empty_ok) (node_ok bin_2062_ok empty_ok empty_ok)))) (node_ok bin_2072_ok (node_ok bin_2068_ok (node_ok bin_2066_ok (node_ok bin_2065_ok (node_ok bin_2064_ok empty_ok empty_ok) empty_ok) (node_ok bin_2067_ok empty_ok empty_ok)) (node_ok bin_2070_ok (node_ok bin_2069_ok empty_ok empty_ok) (node_ok bin_2071_ok empty_ok empty_ok))) (node_ok bin_2076_ok (node_ok bin_2074_ok (node_ok bin_2073_ok empty_ok empty_ok) (node_ok bin_2075_ok empty_ok empty_ok)) (node_ok bin_2078_ok (node_ok bin_2077_ok empty_ok empty_ok) (node_ok bin_2079_ok empty_ok empty_ok)))))))
def inv128Tree_01 : SwNatBst Int := NI 1808 554724701432072 (NI 1672 643792691551898 sub0 sub1) (NI 1944 517072241094183 sub2 sub3)
theorem inv128Tree_01_range : inv128Tree_01.checkRange 1537 543 = true := by decide +kernel
theorem inv128Tree_01_ok {k : Nat} {v : Int} (h : inv128Tree_01.get k = some v) :
    certInv128FromL k ((eps128Val (k - 1) + 1) / 2) ((eps128Val k + 1) / 2) = v :=
  node_ok bin_1808_ok (node_ok bin_1672_ok sub0_ok sub1_ok) (node_ok bin_1944_ok sub2_ok sub3_ok) k v h

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
