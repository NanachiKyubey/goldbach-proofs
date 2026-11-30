import GBLinnikShortQ0Slab71
import GBLinnikShortQ0Numeric0_72
import GBLinnikShortQ0Numeric0_73
import GBLinnikShortQ0Numeric0_74
import GBLinnikShortQ0Numeric0_75
import GBLinnikShortQ0Numeric0_76
import GBLinnikShortQ0Numeric0_77
import GBLinnikShortQ0Numeric0_78
import GBLinnikShortQ0Numeric0_79
import GBLinnikShortQ0Numeric0_80
import GBLinnikShortQ0Numeric0_81
import GBLinnikShortQ0Numeric0_82
import GBLinnikShortQ0Numeric0_83
import GBLinnikShortQ0Numeric0_84
import GBLinnikShortQ0Numeric0_85
import GBLinnikShortQ0Numeric1_72
import GBLinnikShortQ0Numeric1_73
import GBLinnikShortQ0Numeric1_74
import GBLinnikShortQ0Numeric1_75
import GBLinnikShortQ0Numeric1_76
import GBLinnikShortQ0Numeric1_77
import GBLinnikShortQ0Numeric1_78
import GBLinnikShortQ0Numeric1_79
import GBLinnikShortQ0Numeric1_80
import GBLinnikShortQ0Numeric1_81
import GBLinnikShortQ0Numeric1_82
import GBLinnikShortQ0Numeric1_83
import GBLinnikShortQ0Numeric1_84
import GBLinnikShortQ0Numeric1_85
import GBLinnikShortQ0Numeric2_72
import GBLinnikShortQ0Numeric2_73
import GBLinnikShortQ0Numeric2_74
import GBLinnikShortQ0Numeric2_75
import GBLinnikShortQ0Numeric2_76
import GBLinnikShortQ0Numeric2_77
import GBLinnikShortQ0Numeric2_78
import GBLinnikShortQ0Numeric2_79
import GBLinnikShortQ0Numeric2_80
import GBLinnikShortQ0Numeric2_81
import GBLinnikShortQ0Numeric2_82
import GBLinnikShortQ0Numeric2_83
import GBLinnikShortQ0Numeric2_84
import GBLinnikShortQ0Numeric2_85
import GBLinnikShortQ0Numeric3_72
import GBLinnikShortQ0Numeric3_73
import GBLinnikShortQ0Numeric3_74
import GBLinnikShortQ0Numeric3_75
import GBLinnikShortQ0Numeric3_76
import GBLinnikShortQ0Numeric3_77
import GBLinnikShortQ0Numeric3_78
import GBLinnikShortQ0Numeric3_79
import GBLinnikShortQ0Numeric3_80
import GBLinnikShortQ0Numeric3_81
import GBLinnikShortQ0Numeric3_82
import GBLinnikShortQ0Numeric3_83
import GBLinnikShortQ0Numeric3_84
import GBLinnikShortQ0Numeric3_85

open MeasureTheory Set
noncomputable section
namespace GBLinnikShortQ0All
open GBLinnikShortQ0Slab71 GBLinnikShortQ0Numeric GBLinnikShortQ0Input
open GBLinnikShortQ0Targets GBLinnikShortQ0NumericTransfer
open GBLinnikDyadicPaddedCaps GBLinnikDyadicFinalCharge GBLinnikSlabs
open GBLinnikPolygon.Batch GBLinnikActualGuardTransport
open GBLinnikTable GBLinnikTableArithmetic GBLinnikTableInterface GBLinnikTableSlack
open GBLinnikRootPolygonBridge GBLinnikMajorAnalyticCompactRowsCharge

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem all_numeric (L : ℕ) (hL : 71≤L) (hH : L≤85) (q : Fin 4) :
    total L (bits L-9+1) (bits L) (count L-1) (arrA q) (arrB q) (arrC q) ≤ num L q := by
  interval_cases L <;> fin_cases q
  · change total 71 27 35 38 w00 w01 w02 ≤ num 71 (0:Fin 4)
    rw [total_0_71]; decide +kernel
  · change total 71 27 35 38 w10 w11 w12 ≤ num 71 (1:Fin 4)
    rw [total_1_71]; decide +kernel
  · change total 71 27 35 38 w20 w21 w22 ≤ num 71 (2:Fin 4)
    rw [total_2_71]; decide +kernel
  · change total 71 27 35 38 w30 w31 w32 ≤ num 71 (3:Fin 4)
    rw [total_3_71]; decide +kernel
  · change total 72 27 35 38 w00 w01 w02 ≤ num 72 (0:Fin 4)
    rw [total_0_72]; decide +kernel
  · change total 72 27 35 38 w10 w11 w12 ≤ num 72 (1:Fin 4)
    rw [total_1_72]; decide +kernel
  · change total 72 27 35 38 w20 w21 w22 ≤ num 72 (2:Fin 4)
    rw [total_2_72]; decide +kernel
  · change total 72 27 35 38 w30 w31 w32 ≤ num 72 (3:Fin 4)
    rw [total_3_72]; decide +kernel
  · change total 73 27 35 38 w00 w01 w02 ≤ num 73 (0:Fin 4)
    rw [total_0_73]; decide +kernel
  · change total 73 27 35 38 w10 w11 w12 ≤ num 73 (1:Fin 4)
    rw [total_1_73]; decide +kernel
  · change total 73 27 35 38 w20 w21 w22 ≤ num 73 (2:Fin 4)
    rw [total_2_73]; decide +kernel
  · change total 73 27 35 38 w30 w31 w32 ≤ num 73 (3:Fin 4)
    rw [total_3_73]; decide +kernel
  · change total 74 27 35 38 w00 w01 w02 ≤ num 74 (0:Fin 4)
    rw [total_0_74]; decide +kernel
  · change total 74 27 35 38 w10 w11 w12 ≤ num 74 (1:Fin 4)
    rw [total_1_74]; decide +kernel
  · change total 74 27 35 38 w20 w21 w22 ≤ num 74 (2:Fin 4)
    rw [total_2_74]; decide +kernel
  · change total 74 27 35 38 w30 w31 w32 ≤ num 74 (3:Fin 4)
    rw [total_3_74]; decide +kernel
  · change total 75 27 35 38 w00 w01 w02 ≤ num 75 (0:Fin 4)
    rw [total_0_75]; decide +kernel
  · change total 75 27 35 38 w10 w11 w12 ≤ num 75 (1:Fin 4)
    rw [total_1_75]; decide +kernel
  · change total 75 27 35 38 w20 w21 w22 ≤ num 75 (2:Fin 4)
    rw [total_2_75]; decide +kernel
  · change total 75 27 35 38 w30 w31 w32 ≤ num 75 (3:Fin 4)
    rw [total_3_75]; decide +kernel
  · change total 76 32 40 37 w00 w01 w02 ≤ num 76 (0:Fin 4)
    rw [total_0_76]; decide +kernel
  · change total 76 32 40 37 w10 w11 w12 ≤ num 76 (1:Fin 4)
    rw [total_1_76]; decide +kernel
  · change total 76 32 40 37 w20 w21 w22 ≤ num 76 (2:Fin 4)
    rw [total_2_76]; decide +kernel
  · change total 76 32 40 37 w30 w31 w32 ≤ num 76 (3:Fin 4)
    rw [total_3_76]; decide +kernel
  · change total 77 32 40 37 w00 w01 w02 ≤ num 77 (0:Fin 4)
    rw [total_0_77]; decide +kernel
  · change total 77 32 40 37 w10 w11 w12 ≤ num 77 (1:Fin 4)
    rw [total_1_77]; decide +kernel
  · change total 77 32 40 37 w20 w21 w22 ≤ num 77 (2:Fin 4)
    rw [total_2_77]; decide +kernel
  · change total 77 32 40 37 w30 w31 w32 ≤ num 77 (3:Fin 4)
    rw [total_3_77]; decide +kernel
  · change total 78 32 40 37 w00 w01 w02 ≤ num 78 (0:Fin 4)
    rw [total_0_78]; decide +kernel
  · change total 78 32 40 37 w10 w11 w12 ≤ num 78 (1:Fin 4)
    rw [total_1_78]; decide +kernel
  · change total 78 32 40 37 w20 w21 w22 ≤ num 78 (2:Fin 4)
    rw [total_2_78]; decide +kernel
  · change total 78 32 40 37 w30 w31 w32 ≤ num 78 (3:Fin 4)
    rw [total_3_78]; decide +kernel
  · change total 79 32 40 37 w00 w01 w02 ≤ num 79 (0:Fin 4)
    rw [total_0_79]; decide +kernel
  · change total 79 32 40 37 w10 w11 w12 ≤ num 79 (1:Fin 4)
    rw [total_1_79]; decide +kernel
  · change total 79 32 40 37 w20 w21 w22 ≤ num 79 (2:Fin 4)
    rw [total_2_79]; decide +kernel
  · change total 79 32 40 37 w30 w31 w32 ≤ num 79 (3:Fin 4)
    rw [total_3_79]; decide +kernel
  · change total 80 32 40 37 w00 w01 w02 ≤ num 80 (0:Fin 4)
    rw [total_0_80]; decide +kernel
  · change total 80 32 40 37 w10 w11 w12 ≤ num 80 (1:Fin 4)
    rw [total_1_80]; decide +kernel
  · change total 80 32 40 37 w20 w21 w22 ≤ num 80 (2:Fin 4)
    rw [total_2_80]; decide +kernel
  · change total 80 32 40 37 w30 w31 w32 ≤ num 80 (3:Fin 4)
    rw [total_3_80]; decide +kernel
  · change total 81 32 40 37 w00 w01 w02 ≤ num 81 (0:Fin 4)
    rw [total_0_81]; decide +kernel
  · change total 81 32 40 37 w10 w11 w12 ≤ num 81 (1:Fin 4)
    rw [total_1_81]; decide +kernel
  · change total 81 32 40 37 w20 w21 w22 ≤ num 81 (2:Fin 4)
    rw [total_2_81]; decide +kernel
  · change total 81 32 40 37 w30 w31 w32 ≤ num 81 (3:Fin 4)
    rw [total_3_81]; decide +kernel
  · change total 82 32 40 37 w00 w01 w02 ≤ num 82 (0:Fin 4)
    rw [total_0_82]; decide +kernel
  · change total 82 32 40 37 w10 w11 w12 ≤ num 82 (1:Fin 4)
    rw [total_1_82]; decide +kernel
  · change total 82 32 40 37 w20 w21 w22 ≤ num 82 (2:Fin 4)
    rw [total_2_82]; decide +kernel
  · change total 82 32 40 37 w30 w31 w32 ≤ num 82 (3:Fin 4)
    rw [total_3_82]; decide +kernel
  · change total 83 32 40 37 w00 w01 w02 ≤ num 83 (0:Fin 4)
    rw [total_0_83]; decide +kernel
  · change total 83 32 40 37 w10 w11 w12 ≤ num 83 (1:Fin 4)
    rw [total_1_83]; decide +kernel
  · change total 83 32 40 37 w20 w21 w22 ≤ num 83 (2:Fin 4)
    rw [total_2_83]; decide +kernel
  · change total 83 32 40 37 w30 w31 w32 ≤ num 83 (3:Fin 4)
    rw [total_3_83]; decide +kernel
  · change total 84 32 40 37 w00 w01 w02 ≤ num 84 (0:Fin 4)
    rw [total_0_84]; decide +kernel
  · change total 84 32 40 37 w10 w11 w12 ≤ num 84 (1:Fin 4)
    rw [total_1_84]; decide +kernel
  · change total 84 32 40 37 w20 w21 w22 ≤ num 84 (2:Fin 4)
    rw [total_2_84]; decide +kernel
  · change total 84 32 40 37 w30 w31 w32 ≤ num 84 (3:Fin 4)
    rw [total_3_84]; decide +kernel
  · change total 85 32 40 37 w00 w01 w02 ≤ num 85 (0:Fin 4)
    rw [total_0_85]; decide +kernel
  · change total 85 32 40 37 w10 w11 w12 ≤ num 85 (1:Fin 4)
    rw [total_1_85]; decide +kernel
  · change total 85 32 40 37 w20 w21 w22 ≤ num 85 (2:Fin 4)
    rw [total_2_85]; decide +kernel
  · change total 85 32 40 37 w30 w31 w32 ≤ num 85 (3:Fin 4)
    rw [total_3_85]; decide +kernel

def lift (z : Fin 40) : Fin 104 := ⟨z.val,by omega⟩

def cap (z : Fin 40) : Cap := GBLinnikDyadicPaddedCaps.rows[z.val]'(by
  have h : GBLinnikDyadicPaddedCaps.rows.length=40 := by decide +kernel
  rw [h]; omega)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem key (z : Fin 40) :
    lookupCap (pairAt (lift z)).1.cell=some (cap z) ∧
      (cap z).L=(manuscriptTable[(lift z).val]!).cell.L ∧
      71≤(cap z).L ∧ (cap z).L≤85 ∧ 9≤bits (cap z).L := by
  rw [pairAt_match]
  have h : ∀ w : Fin 40,
      lookupCap (manuscriptTable[(lift w).val]!).cell=some (cap w) ∧
      (cap w).L=(manuscriptTable[(lift w).val]!).cell.L ∧
      71≤(cap w).L ∧ (cap w).L≤85 ∧ 9≤bits (cap w).L := by decide +kernel
  exact h z

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem all_length (z : Fin 40) : (certifiedAt (lift z)).layers.size=24 := by
  have h : ∀ w : Fin 40,(certifiedAt (lift w)).layers.size=24 := by decide +kernel
  exact h z

theorem all_scalar (z : Fin 40) (j : Fin 24) :
    ∃ q : Fin 4, ScalarOK (certifiedAt (lift z)) (cap z).L j.val q := by
  fin_cases z
  · exact ⟨_,scalar71_0 j⟩
  · exact ⟨_,scalar71_1 j⟩
  · exact ⟨_,scalar71_2 j⟩
  · exact ⟨_,scalar71_3 j⟩
  · exact ⟨_,scalar71_4 j⟩
  · exact ⟨_,scalar71_5 j⟩
  · exact ⟨_,scalar72_0 j⟩
  · exact ⟨_,scalar72_1 j⟩
  · exact ⟨_,scalar72_2 j⟩
  · exact ⟨_,scalar72_3 j⟩
  · exact ⟨_,scalar73_0 j⟩
  · exact ⟨_,scalar73_1 j⟩
  · exact ⟨_,scalar73_2 j⟩
  · exact ⟨_,scalar73_3 j⟩
  · exact ⟨_,scalar74_0 j⟩
  · exact ⟨_,scalar74_1 j⟩
  · exact ⟨_,scalar74_2 j⟩
  · exact ⟨_,scalar74_3 j⟩
  · exact ⟨_,scalar75_0 j⟩
  · exact ⟨_,scalar75_1 j⟩
  · exact ⟨_,scalar76_0 j⟩
  · exact ⟨_,scalar76_1 j⟩
  · exact ⟨_,scalar77_0 j⟩
  · exact ⟨_,scalar77_1 j⟩
  · exact ⟨_,scalar78_0 j⟩
  · exact ⟨_,scalar78_1 j⟩
  · exact ⟨_,scalar79_0 j⟩
  · exact ⟨_,scalar79_1 j⟩
  · exact ⟨_,scalar80_0 j⟩
  · exact ⟨_,scalar80_1 j⟩
  · exact ⟨_,scalar81_0 j⟩
  · exact ⟨_,scalar81_1 j⟩
  · exact ⟨_,scalar82_0 j⟩
  · exact ⟨_,scalar82_1 j⟩
  · exact ⟨_,scalar83_0 j⟩
  · exact ⟨_,scalar83_1 j⟩
  · exact ⟨_,scalar84_0 j⟩
  · exact ⟨_,scalar84_1 j⟩
  · exact ⟨_,scalar85_0 j⟩
  · exact ⟨_,scalar85_1 j⟩

/-- All 40 short cells and all 24 layers for the actual q=0 direction. -/
theorem actual_short {N : ℕ} {c : Cell} (hc : admissibleCell N c)
    (hk : (archiveIndex c hc.1).val<40) :
    let k := archiveIndex c hc.1
    let p := pairAt k
    let b := certifiedAt k
    ∀ j < b.layers.size,
      (volume (domain N p ∩ directionBad N b.layers[j]! 0)).toReal ≤
        (b.eps[j]!:ℝ)*probabilityWeight 0 := by
  intro k p b j hj
  let z : Fin 40 := ⟨k.val,hk⟩
  have hz : lift z=k := Fin.ext rfl
  obtain ⟨hcap,hLev,h71,h85,hM⟩ := key z
  rw [hz] at hcap hLev
  have hLC := (archiveIndex_spec c hc.1).1
  change (manuscriptTable[k.val]!).cell=c at hLC
  have hL : (cap z).L=slab N := hLev.trans ((congrArg Cell.L hLC).trans hc.2.1)
  obtain ⟨_,_,hlo,hhi⟩ := pairAt_keys hc
  have hI := (List.of_mem_zip (pairAt_mem k)).2
  obtain ⟨hδ,_,hδ',_⟩ := exact_radius_scales p.2 hI hlo hhi
  have hlen := all_length z
  rw [hz] at hlen
  obtain ⟨q,hq⟩ := all_scalar z ⟨j,hlen ▸ hj⟩
  rw [hz,hL] at hq
  apply actual_of_number (p:=p) b j q (by omega) hcap hM hδ (hδ'.trans (by norm_num))
    hq (arrA q) (arrB q) (arrC q) (arr0_exact q) (arr1_exact q) (arr2_exact q)
  rw [←hL]
  exact all_numeric (cap z).L h71 h85 q

#print axioms actual_short
end GBLinnikShortQ0All

