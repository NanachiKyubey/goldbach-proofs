import GBLinnikAngularMomentAnchorCaps
import GBLinnikAngularMomentQ31ZeroBounds
import GBLinnikAngularMomentWeightChecked500
import GBLinnikAngularMomentWeightChecked255
import GBLinnikAngularMomentPureAnchor71
import GBLinnikAngularMomentPureAnchor75
import GBLinnikAngularMomentPureAnchor80
import GBLinnikAngularMomentPureAnchor84
import GBLinnikAngularMomentPureAnchor89
import GBLinnikAngularMomentPureAnchor93
import GBLinnikAngularMomentPureAnchor96
import GBLinnikAngularMomentPureAnchor102
import GBLinnikAngularMomentPureAnchor107
import GBLinnikAngularMomentPureAnchor111
import GBLinnikAngularMomentPureAnchor115
import GBLinnikAngularMomentPureAnchor119
import GBLinnikAngularMomentPureAnchor123
import GBLinnikAngularMomentPureAnchor127

open Finset
namespace GBLinnikAngularMomentHistogram
open GBLinnikAngularFiniteRadii GBLinnikAngularMomentPure
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem q31_anchor_bounds71 :
    anchorMomentR (momentSet31 71) 71 0 ≤ ((1408648070299/10^12:ℚ):ℝ) ∧
    anchorMomentR (momentSet31 71) 71 2 ≤ ((43939790089/10^12:ℚ):ℝ) ∧
    anchorMomentR (momentSet31 71) 71 4 ≤ ((3836213891/10^12:ℚ):ℝ) := by
  have he : momentSet31 71 = q31Set500 := by
    rw [momentSet31_congr (by decide : cutoffFor 71 = cutoffFor 71),q31_eq500]
  rw [he]
  refine ⟨q31_zero500 _, ?_, ?_⟩
  · apply pureAnchor2_le _ 500 commonDen500 71 weights500 (by decide)
      commonDen_pos500 q31_pos_le500 commonDen_dvd500 allWeight500
    rw [sum71N2]
    decide +kernel
  · apply pureAnchor4_le _ 500 commonDen500 71 weights500 (by decide)
      commonDen_pos500 q31_pos_le500 commonDen_dvd500 allWeight500
    rw [sum71N4]
    decide +kernel

theorem q31_anchor_bounds75 :
    anchorMomentR (momentSet31 75) 75 0 ≤ ((1408648070299/10^12:ℚ):ℝ) ∧
    anchorMomentR (momentSet31 75) 75 2 ≤ ((43599072112/10^12:ℚ):ℝ) ∧
    anchorMomentR (momentSet31 75) 75 4 ≤ ((3811083931/10^12:ℚ):ℝ) := by
  have he : momentSet31 75 = q31Set500 := by
    rw [momentSet31_congr (by decide : cutoffFor 75 = cutoffFor 71),q31_eq500]
  rw [he]
  refine ⟨q31_zero500 _, ?_, ?_⟩
  · apply pureAnchor2_le _ 500 commonDen500 75 weights500 (by decide)
      commonDen_pos500 q31_pos_le500 commonDen_dvd500 allWeight500
    rw [sum75N2]
    decide +kernel
  · apply pureAnchor4_le _ 500 commonDen500 75 weights500 (by decide)
      commonDen_pos500 q31_pos_le500 commonDen_dvd500 allWeight500
    rw [sum75N4]
    decide +kernel

theorem q31_anchor_bounds80 :
    anchorMomentR (momentSet31 80) 80 0 ≤ ((1408648070299/10^12:ℚ):ℝ) ∧
    anchorMomentR (momentSet31 80) 80 2 ≤ ((43397560110/10^12:ℚ):ℝ) ∧
    anchorMomentR (momentSet31 80) 80 4 ≤ ((3813236339/10^12:ℚ):ℝ) := by
  have he : momentSet31 80 = q31Set500 := by
    rw [momentSet31_congr (by decide : cutoffFor 80 = cutoffFor 71),q31_eq500]
  rw [he]
  refine ⟨q31_zero500 _, ?_, ?_⟩
  · apply pureAnchor2_le _ 500 commonDen500 80 weights500 (by decide)
      commonDen_pos500 q31_pos_le500 commonDen_dvd500 allWeight500
    rw [sum80N2]
    decide +kernel
  · apply pureAnchor4_le _ 500 commonDen500 80 weights500 (by decide)
      commonDen_pos500 q31_pos_le500 commonDen_dvd500 allWeight500
    rw [sum80N4]
    decide +kernel

theorem q31_anchor_bounds84 :
    anchorMomentR (momentSet31 84) 84 0 ≤ ((1408648070299/10^12:ℚ):ℝ) ∧
    anchorMomentR (momentSet31 84) 84 2 ≤ ((43114782112/10^12:ℚ):ℝ) ∧
    anchorMomentR (momentSet31 84) 84 4 ≤ ((3796308036/10^12:ℚ):ℝ) := by
  have he : momentSet31 84 = q31Set500 := by
    rw [momentSet31_congr (by decide : cutoffFor 84 = cutoffFor 71),q31_eq500]
  rw [he]
  refine ⟨q31_zero500 _, ?_, ?_⟩
  · apply pureAnchor2_le _ 500 commonDen500 84 weights500 (by decide)
      commonDen_pos500 q31_pos_le500 commonDen_dvd500 allWeight500
    rw [sum84N2]
    decide +kernel
  · apply pureAnchor4_le _ 500 commonDen500 84 weights500 (by decide)
      commonDen_pos500 q31_pos_le500 commonDen_dvd500 allWeight500
    rw [sum84N4]
    decide +kernel

theorem q31_anchor_bounds89 :
    anchorMomentR (momentSet31 89) 89 0 ≤ ((1408648070299/10^12:ℚ):ℝ) ∧
    anchorMomentR (momentSet31 89) 89 2 ≤ ((42898223641/10^12:ℚ):ℝ) ∧
    anchorMomentR (momentSet31 89) 89 4 ≤ ((3793214981/10^12:ℚ):ℝ) := by
  have he : momentSet31 89 = q31Set500 := by
    rw [momentSet31_congr (by decide : cutoffFor 89 = cutoffFor 71),q31_eq500]
  rw [he]
  refine ⟨q31_zero500 _, ?_, ?_⟩
  · apply pureAnchor2_le _ 500 commonDen500 89 weights500 (by decide)
      commonDen_pos500 q31_pos_le500 commonDen_dvd500 allWeight500
    rw [sum89N2]
    decide +kernel
  · apply pureAnchor4_le _ 500 commonDen500 89 weights500 (by decide)
      commonDen_pos500 q31_pos_le500 commonDen_dvd500 allWeight500
    rw [sum89N4]
    decide +kernel

theorem q31_anchor_bounds93 :
    anchorMomentR (momentSet31 93) 93 0 ≤ ((1408648070299/10^12:ℚ):ℝ) ∧
    anchorMomentR (momentSet31 93) 93 2 ≤ ((42740864019/10^12:ℚ):ℝ) ∧
    anchorMomentR (momentSet31 93) 93 4 ≤ ((3788473176/10^12:ℚ):ℝ) := by
  have he : momentSet31 93 = q31Set500 := by
    rw [momentSet31_congr (by decide : cutoffFor 93 = cutoffFor 71),q31_eq500]
  rw [he]
  refine ⟨q31_zero500 _, ?_, ?_⟩
  · apply pureAnchor2_le _ 500 commonDen500 93 weights500 (by decide)
      commonDen_pos500 q31_pos_le500 commonDen_dvd500 allWeight500
    rw [sum93N2]
    decide +kernel
  · apply pureAnchor4_le _ 500 commonDen500 93 weights500 (by decide)
      commonDen_pos500 q31_pos_le500 commonDen_dvd500 allWeight500
    rw [sum93N4]
    decide +kernel

theorem q31_anchor_bounds96 :
    anchorMomentR (momentSet31 96) 96 0 ≤ ((1075442516208/10^12:ℚ):ℝ) ∧
    anchorMomentR (momentSet31 96) 96 2 ≤ ((36939208143/10^12:ℚ):ℝ) ∧
    anchorMomentR (momentSet31 96) 96 4 ≤ ((3411466252/10^12:ℚ):ℝ) := by
  have he : momentSet31 96 = q31Set255 := by
    rw [momentSet31_congr (by decide : cutoffFor 96 = cutoffFor 96),q31_eq255]
  rw [he]
  refine ⟨q31_zero255 _, ?_, ?_⟩
  · apply pureAnchor2_le _ 255 commonDen255 96 weights255 (by decide)
      commonDen_pos255 q31_pos_le255 commonDen_dvd255 allWeight255
    rw [sum96N2]
    decide +kernel
  · apply pureAnchor4_le _ 255 commonDen255 96 weights255 (by decide)
      commonDen_pos255 q31_pos_le255 commonDen_dvd255 allWeight255
    rw [sum96N4]
    decide +kernel

theorem q31_anchor_bounds102 :
    anchorMomentR (momentSet31 102) 102 0 ≤ ((1075442516208/10^12:ℚ):ℝ) ∧
    anchorMomentR (momentSet31 102) 102 2 ≤ ((36811730882/10^12:ℚ):ℝ) ∧
    anchorMomentR (momentSet31 102) 102 4 ≤ ((3404836070/10^12:ℚ):ℝ) := by
  have he : momentSet31 102 = q31Set255 := by
    rw [momentSet31_congr (by decide : cutoffFor 102 = cutoffFor 96),q31_eq255]
  rw [he]
  refine ⟨q31_zero255 _, ?_, ?_⟩
  · apply pureAnchor2_le _ 255 commonDen255 102 weights255 (by decide)
      commonDen_pos255 q31_pos_le255 commonDen_dvd255 allWeight255
    rw [sum102N2]
    decide +kernel
  · apply pureAnchor4_le _ 255 commonDen255 102 weights255 (by decide)
      commonDen_pos255 q31_pos_le255 commonDen_dvd255 allWeight255
    rw [sum102N4]
    decide +kernel

theorem q31_anchor_bounds107 :
    anchorMomentR (momentSet31 107) 107 0 ≤ ((1075442516208/10^12:ℚ):ℝ) ∧
    anchorMomentR (momentSet31 107) 107 2 ≤ ((36734182752/10^12:ℚ):ℝ) ∧
    anchorMomentR (momentSet31 107) 107 4 ≤ ((3402247491/10^12:ℚ):ℝ) := by
  have he : momentSet31 107 = q31Set255 := by
    rw [momentSet31_congr (by decide : cutoffFor 107 = cutoffFor 96),q31_eq255]
  rw [he]
  refine ⟨q31_zero255 _, ?_, ?_⟩
  · apply pureAnchor2_le _ 255 commonDen255 107 weights255 (by decide)
      commonDen_pos255 q31_pos_le255 commonDen_dvd255 allWeight255
    rw [sum107N2]
    decide +kernel
  · apply pureAnchor4_le _ 255 commonDen255 107 weights255 (by decide)
      commonDen_pos255 q31_pos_le255 commonDen_dvd255 allWeight255
    rw [sum107N4]
    decide +kernel

theorem q31_anchor_bounds111 :
    anchorMomentR (momentSet31 111) 111 0 ≤ ((1075442516208/10^12:ℚ):ℝ) ∧
    anchorMomentR (momentSet31 111) 111 2 ≤ ((36654337468/10^12:ℚ):ℝ) ∧
    anchorMomentR (momentSet31 111) 111 4 ≤ ((3396155796/10^12:ℚ):ℝ) := by
  have he : momentSet31 111 = q31Set255 := by
    rw [momentSet31_congr (by decide : cutoffFor 111 = cutoffFor 96),q31_eq255]
  rw [he]
  refine ⟨q31_zero255 _, ?_, ?_⟩
  · apply pureAnchor2_le _ 255 commonDen255 111 weights255 (by decide)
      commonDen_pos255 q31_pos_le255 commonDen_dvd255 allWeight255
    rw [sum111N2]
    decide +kernel
  · apply pureAnchor4_le _ 255 commonDen255 111 weights255 (by decide)
      commonDen_pos255 q31_pos_le255 commonDen_dvd255 allWeight255
    rw [sum111N4]
    decide +kernel

theorem q31_anchor_bounds115 :
    anchorMomentR (momentSet31 115) 115 0 ≤ ((1075442516208/10^12:ℚ):ℝ) ∧
    anchorMomentR (momentSet31 115) 115 2 ≤ ((36657878935/10^12:ℚ):ℝ) ∧
    anchorMomentR (momentSet31 115) 115 4 ≤ ((3399788556/10^12:ℚ):ℝ) := by
  have he : momentSet31 115 = q31Set255 := by
    rw [momentSet31_congr (by decide : cutoffFor 115 = cutoffFor 96),q31_eq255]
  rw [he]
  refine ⟨q31_zero255 _, ?_, ?_⟩
  · apply pureAnchor2_le _ 255 commonDen255 115 weights255 (by decide)
      commonDen_pos255 q31_pos_le255 commonDen_dvd255 allWeight255
    rw [sum115N2]
    decide +kernel
  · apply pureAnchor4_le _ 255 commonDen255 115 weights255 (by decide)
      commonDen_pos255 q31_pos_le255 commonDen_dvd255 allWeight255
    rw [sum115N4]
    decide +kernel

theorem q31_anchor_bounds119 :
    anchorMomentR (momentSet31 119) 119 0 ≤ ((1075442516208/10^12:ℚ):ℝ) ∧
    anchorMomentR (momentSet31 119) 119 2 ≤ ((36619009209/10^12:ℚ):ℝ) ∧
    anchorMomentR (momentSet31 119) 119 4 ≤ ((3397680390/10^12:ℚ):ℝ) := by
  have he : momentSet31 119 = q31Set255 := by
    rw [momentSet31_congr (by decide : cutoffFor 119 = cutoffFor 96),q31_eq255]
  rw [he]
  refine ⟨q31_zero255 _, ?_, ?_⟩
  · apply pureAnchor2_le _ 255 commonDen255 119 weights255 (by decide)
      commonDen_pos255 q31_pos_le255 commonDen_dvd255 allWeight255
    rw [sum119N2]
    decide +kernel
  · apply pureAnchor4_le _ 255 commonDen255 119 weights255 (by decide)
      commonDen_pos255 q31_pos_le255 commonDen_dvd255 allWeight255
    rw [sum119N4]
    decide +kernel

theorem q31_anchor_bounds123 :
    anchorMomentR (momentSet31 123) 123 0 ≤ ((1075442516208/10^12:ℚ):ℝ) ∧
    anchorMomentR (momentSet31 123) 123 2 ≤ ((36570631891/10^12:ℚ):ℝ) ∧
    anchorMomentR (momentSet31 123) 123 4 ≤ ((3391234542/10^12:ℚ):ℝ) := by
  have he : momentSet31 123 = q31Set255 := by
    rw [momentSet31_congr (by decide : cutoffFor 123 = cutoffFor 96),q31_eq255]
  rw [he]
  refine ⟨q31_zero255 _, ?_, ?_⟩
  · apply pureAnchor2_le _ 255 commonDen255 123 weights255 (by decide)
      commonDen_pos255 q31_pos_le255 commonDen_dvd255 allWeight255
    rw [sum123N2]
    decide +kernel
  · apply pureAnchor4_le _ 255 commonDen255 123 weights255 (by decide)
      commonDen_pos255 q31_pos_le255 commonDen_dvd255 allWeight255
    rw [sum123N4]
    decide +kernel

theorem q31_anchor_bounds127 :
    anchorMomentR (momentSet31 127) 127 0 ≤ ((1075442516208/10^12:ℚ):ℝ) ∧
    anchorMomentR (momentSet31 127) 127 2 ≤ ((36601273700/10^12:ℚ):ℝ) ∧
    anchorMomentR (momentSet31 127) 127 4 ≤ ((3397934019/10^12:ℚ):ℝ) := by
  have he : momentSet31 127 = q31Set255 := by
    rw [momentSet31_congr (by decide : cutoffFor 127 = cutoffFor 96),q31_eq255]
  rw [he]
  refine ⟨q31_zero255 _, ?_, ?_⟩
  · apply pureAnchor2_le _ 255 commonDen255 127 weights255 (by decide)
      commonDen_pos255 q31_pos_le255 commonDen_dvd255 allWeight255
    rw [sum127N2]
    decide +kernel
  · apply pureAnchor4_le _ 255 commonDen255 127 weights255 (by decide)
      commonDen_pos255 q31_pos_le255 commonDen_dvd255 allWeight255
    rw [sum127N4]
    decide +kernel

theorem all_q31_anchors (e : AnchorRow) (he : e ∈ anchorRows) :
    anchorMomentR (momentSet31 e.center) e.center 0 ≤ (e.bound0:ℝ) ∧
    anchorMomentR (momentSet31 e.center) e.center 2 ≤ (e.bound2:ℝ) ∧
    anchorMomentR (momentSet31 e.center) e.center 4 ≤ (e.bound4:ℝ) := by
  simp only [anchorRows,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact q31_anchor_bounds71
  · exact q31_anchor_bounds75
  · exact q31_anchor_bounds80
  · exact q31_anchor_bounds84
  · exact q31_anchor_bounds89
  · exact q31_anchor_bounds93
  · exact q31_anchor_bounds96
  · exact q31_anchor_bounds102
  · exact q31_anchor_bounds107
  · exact q31_anchor_bounds111
  · exact q31_anchor_bounds115
  · exact q31_anchor_bounds119
  · exact q31_anchor_bounds123
  · exact q31_anchor_bounds127
deriving instance DecidableEq for AnchorRow

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem q31_anchor_numeric_mem (i : Fin 104) :
    anchorRowAt manuscriptTable[i.val]!.cell.L ∈ anchorRows := by
  have h : ∀ j : Fin 104, anchorRowAt manuscriptTable[j.val]!.cell.L ∈ anchorRows := by
    decide +kernel
  exact h i

theorem full_numeric_moments {N : ℕ} (i : Fin 104) (hN : 10^20≤N)
    (hC : let r := manuscriptTable[i.val]!
      (2:ℝ)^r.cell.L≤(101/800)*(N:ℝ))
    (htrig : let r := manuscriptTable[i.val]!
      ∑ q ∈ trigSet31 r.cell.L, actualQ N r.cell.L r.degree q ≤ (trigQ31 r.cell.L r.degree:ℝ)) :
    let r := manuscriptTable[i.val]!;
    ∑ q ∈ cutSet (cutoffFor r.cell.L), actualQ N r.cell.L r.degree q ≤
      (r.exceptionalMajor:ℝ)+(14/100)*(r.cutoff:ℝ)+6/1000 :=
  full_anchor_allowance i hN hC htrig (all_q31_anchors _ (q31_anchor_numeric_mem i))

end GBLinnikAngularMomentHistogram
#print axioms GBLinnikAngularMomentHistogram.full_numeric_moments
