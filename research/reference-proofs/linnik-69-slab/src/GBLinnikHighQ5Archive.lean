import GBLinnikActualGuardTransport
import GBLinnikRootPolygonBridge
import GBLinnikShortGateFreeCommon
import GBLinnikHighQ5CellChunk00
import GBLinnikHighQ5CellChunk01
import GBLinnikHighQ5CellChunk02
import GBLinnikHighQ5CellChunk03
import GBLinnikHighQ5CellChunk04
import GBLinnikHighQ5CellChunk05
import GBLinnikHighQ5CellChunk06
import GBLinnikHighQ5CellChunk07
import GBLinnikHighQ5CellChunk08
import GBLinnikHighQ5CellChunk09
import GBLinnikHighQ5CellChunk10
import GBLinnikHighQ5CellChunk11
import GBLinnikHighQ5CellChunk12
import GBLinnikHighQ5CellChunk13
import GBLinnikHighQ5CellChunk14
import GBLinnikHighQ5CellChunk15
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ5Actual GBLinnikGateFree GBLinnikPolygon.Batch
open Set MeasureTheory GBLinnikSlabs
open GBLinnikTableArithmetic GBLinnikTable GBLinnikTableInterface GBLinnikRootPolygonBridge
open GBLinnikMajorAnalyticCompactRowsCharge GBLinnikActualGuardTransport GBLinnikOverlayFinalGateway GBLinnikOuterActual

theorem all_archive (H : MomentCaps) (i : Fin 104) (hi : (40:ℕ) ≤ i.val) (N : ℕ) (R : ℝ) (E : Set ℝ)
    (hL : slab N=(manuscriptTable[i.val]!).cell.L) (j : ℕ) (hj : j<(certifiedAt i).layers.size) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N (certifiedAt i).layers[j]! direction)).toReal ≤
      ((certifiedAt i).eps[j]!:ℝ)*probabilityWeight direction := by
  fin_cases i
  · exact False.elim ((by decide : ¬ (40≤(0:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(1:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(2:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(3:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(4:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(5:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(6:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(7:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(8:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(9:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(10:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(11:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(12:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(13:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(14:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(15:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(16:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(17:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(18:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(19:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(20:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(21:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(22:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(23:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(24:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(25:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(26:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(27:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(28:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(29:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(30:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(31:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(32:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(33:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(34:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(35:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(36:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(37:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(38:ℕ))) hi)
  · exact False.elim ((by decide : ¬ (40≤(39:ℕ))) hi)
  · exact cell86_0 H hL ⟨j,hj⟩ R E
  · exact cell86_1 H hL ⟨j,hj⟩ R E
  · exact cell87_0 H hL ⟨j,hj⟩ R E
  · exact cell87_1 H hL ⟨j,hj⟩ R E
  · exact cell88_0 H hL ⟨j,hj⟩ R E
  · exact cell88_1 H hL ⟨j,hj⟩ R E
  · exact cell89_0 H hL ⟨j,hj⟩ R E
  · exact cell89_1 H hL ⟨j,hj⟩ R E
  · exact cell90_0 H hL ⟨j,hj⟩ R E
  · exact cell90_1 H hL ⟨j,hj⟩ R E
  · exact cell91_0 H hL ⟨j,hj⟩ R E
  · exact cell91_1 H hL ⟨j,hj⟩ R E
  · exact cell92_0 H hL ⟨j,hj⟩ R E
  · exact cell92_1 H hL ⟨j,hj⟩ R E
  · exact cell93_0 H hL ⟨j,hj⟩ R E
  · exact cell93_1 H hL ⟨j,hj⟩ R E
  · exact cell94_0 H hL ⟨j,hj⟩ R E
  · exact cell94_1 H hL ⟨j,hj⟩ R E
  · exact cell95_0 H hL ⟨j,hj⟩ R E
  · exact cell95_1 H hL ⟨j,hj⟩ R E
  · exact cell96_0 H hL ⟨j,hj⟩ R E
  · exact cell97_0 H hL ⟨j,hj⟩ R E
  · exact cell98_0 H hL ⟨j,hj⟩ R E
  · exact cell99_0 H hL ⟨j,hj⟩ R E
  · exact cell100_0 H hL ⟨j,hj⟩ R E
  · exact cell101_0 H hL ⟨j,hj⟩ R E
  · exact cell102_0 H hL ⟨j,hj⟩ R E
  · exact cell103_0 H hL ⟨j,hj⟩ R E
  · exact cell104_0 H hL ⟨j,hj⟩ R E
  · exact cell105_0 H hL ⟨j,hj⟩ R E
  · exact cell106_0 H hL ⟨j,hj⟩ R E
  · exact cell107_0 H hL ⟨j,hj⟩ R E
  · exact cell108_0 H hL ⟨j,hj⟩ R E
  · exact cell109_0 H hL ⟨j,hj⟩ R E
  · exact cell110_0 H hL ⟨j,hj⟩ R E
  · exact cell111_0 H hL ⟨j,hj⟩ R E
  · exact cell112_0 H hL ⟨j,hj⟩ R E
  · exact cell113_0 H hL ⟨j,hj⟩ R E
  · exact cell114_0 H hL ⟨j,hj⟩ R E
  · exact cell115_0 H hL ⟨j,hj⟩ R E
  · exact cell116_0 H hL ⟨j,hj⟩ R E
  · exact cell117_0 H hL ⟨j,hj⟩ R E
  · exact cell118_0 H hL ⟨j,hj⟩ R E
  · exact cell119_0 H hL ⟨j,hj⟩ R E
  · exact cell120_0 H hL ⟨j,hj⟩ R E
  · exact cell121_0 H hL ⟨j,hj⟩ R E
  · exact cell122_0 H hL ⟨j,hj⟩ R E
  · exact cell123_0 H hL ⟨j,hj⟩ R E
  · exact cell124_0 H hL ⟨j,hj⟩ R E
  · exact cell125_0 H hL ⟨j,hj⟩ R E
  · exact cell126_0 H hL ⟨j,hj⟩ R E
  · exact cell127_0 H hL ⟨j,hj⟩ R E
  · exact cell128_0 H hL ⟨j,hj⟩ R E
  · exact cell129_0 H hL ⟨j,hj⟩ R E
  · exact cell130_0 H hL ⟨j,hj⟩ R E
  · exact cell131_0 H hL ⟨j,hj⟩ R E
  · exact cell132_0 H hL ⟨j,hj⟩ R E
  · exact cell133_0 H hL ⟨j,hj⟩ R E
  · exact cell134_0 H hL ⟨j,hj⟩ R E
  · exact cell135_0 H hL ⟨j,hj⟩ R E
  · exact cell136_0 H hL ⟨j,hj⟩ R E
  · exact cell137_0 H hL ⟨j,hj⟩ R E
  · exact cell138_0 H hL ⟨j,hj⟩ R E
  · exact cell139_0 H hL ⟨j,hj⟩ R E

theorem actual_high_of_moments (H : MomentCaps) {N : ℕ} {c : Cell} (hc : admissibleCell N c)
    (hG : 86≤slab N) (j : ℕ) (hj : j<(certifiedAt (archiveIndex c hc.1)).layers.size) :
    let z := archiveIndex c hc.1
    (volume (domain N (pairAt z) ∩ directionBad N (certifiedAt z).layers[j]! 5)).toReal ≤
      ((certifiedAt z).eps[j]!:ℝ)*probabilityWeight 5 := by
  let z := archiveIndex c hc.1
  let R := exactDelta (pairAt z).2 N/(N:ℝ)
  have hL : (manuscriptTable[z.val]!).cell.L=slab N :=
    (congrArg Cell.L (archiveIndex_spec c hc.1).1).trans hc.2.1
  have hz : (40:ℕ) ≤ z.val := by
    by_contra! h
    have hs := (GBLinnikShortDirection.short_archive_class z).mpr h
    rw [hL] at hs
    omega
  exact all_archive H z hz N R (excluded N (pairAt z)) hL.symm j hj

end GBLinnikHighQ5
