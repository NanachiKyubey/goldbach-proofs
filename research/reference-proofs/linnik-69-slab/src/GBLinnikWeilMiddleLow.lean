import GBLinnikWeilMiddleLow0
import GBLinnikWeilMiddleLow1
import GBLinnikWeilMiddleLow2
import GBLinnikWeilMiddleLow3
import GBLinnikWeilMiddleLow4
import GBLinnikWeilMiddleLow5
import GBLinnikWeilMiddleLow6
import GBLinnikWeilMiddleLow7
import GBLinnikWeilMiddleLow8
import GBLinnikWeilMiddleLow9
import GBLinnikWeilMiddleLow10
import GBLinnikWeilMiddleLow11
import GBLinnikWeilMiddleLow12
import GBLinnikWeilMiddleLow13
import GBLinnikWeilMiddleLow14
import GBLinnikWeilMiddleLow15
import GBLinnikWeilMiddleLow16
import GBLinnikWeilMiddleLow17
import GBLinnikWeilMiddleLow18
import GBLinnikWeilMiddleLow19
import GBLinnikWeilMiddleLow20
import GBLinnikWeilMiddleLow21
import GBLinnikWeilMiddleLow22
import GBLinnikWeilMiddleLow23
import GBLinnikWeilMiddleLow24
import GBLinnikWeilMiddleLowRounded25
import GBLinnikWeilMiddleLowRounded26
import GBLinnikWeilMiddleLowRounded27
import GBLinnikWeilMiddleLowRounded28
import GBLinnikWeilMiddleLowRounded29
import GBLinnikWeilMiddleLowRounded30
import GBLinnikWeilMiddleLowRounded31
import GBLinnikWeilMiddleLowRounded32
import GBLinnikWeilMiddleLowRounded33
import GBLinnikWeilMiddleLowRounded34
import GBLinnikWeilMiddleLowRounded35
import GBLinnikWeilMiddleLowRounded36
import GBLinnikWeilMiddleLowRounded37
import GBLinnikWeilMiddleLowRounded38
import GBLinnikWeilMiddleLowRounded39
import GBLinnikWeilMiddleLowRounded40
import GBLinnikWeilMiddleLowRounded41
import GBLinnikWeilMiddleLowRounded42
import GBLinnikWeilMiddleLowRounded43
import GBLinnikWeilMiddleLowRounded44
import GBLinnikWeilShortBand
open Set
namespace GBLinnikWeilMiddleLow
open GBLinnikWeilLastTrial (U)
open GBLinnikWeilCentralGrid
theorem all_rows (k : ℕ) (h : k < 45) {t : ℝ} (ht : t ∈ Icc (x k:ℝ) (x (k+1):ℝ)) :
    G (Uhi:ℝ) t ≤ (14/100:ℝ)*W t + (517/500:ℝ)*conv (U:ℝ) t := by
  interval_cases k
  · exact row_spec ht verified_row_0
  · exact row_spec ht verified_row_1
  · exact row_spec ht verified_row_2
  · exact row_spec ht verified_row_3
  · exact row_spec ht verified_row_4
  · exact row_spec ht verified_row_5
  · exact row_spec ht verified_row_6
  · exact row_spec ht verified_row_7
  · exact row_spec ht verified_row_8
  · exact row_spec ht verified_row_9
  · exact row_spec ht verified_row_10
  · exact row_spec ht verified_row_11
  · exact row_spec ht verified_row_12
  · exact row_spec ht verified_row_13
  · exact row_spec ht verified_row_14
  · exact row_spec ht verified_row_15
  · exact row_spec ht verified_row_16
  · exact row_spec ht verified_row_17
  · exact row_spec ht verified_row_18
  · exact row_spec ht verified_row_19
  · exact row_spec ht verified_row_20
  · exact row_spec ht verified_row_21
  · exact row_spec ht verified_row_22
  · exact row_spec ht verified_row_23
  · exact row_spec ht verified_row_24
  · exact GBLinnikWeilMiddleLowRounded.row_spec_rounded ht GBLinnikWeilMiddleLowRounded.verified_row_25
  · exact GBLinnikWeilMiddleLowRounded.row_spec_rounded ht GBLinnikWeilMiddleLowRounded.verified_row_26
  · exact GBLinnikWeilMiddleLowRounded.row_spec_rounded ht GBLinnikWeilMiddleLowRounded.verified_row_27
  · exact GBLinnikWeilMiddleLowRounded.row_spec_rounded ht GBLinnikWeilMiddleLowRounded.verified_row_28
  · exact GBLinnikWeilMiddleLowRounded.row_spec_rounded ht GBLinnikWeilMiddleLowRounded.verified_row_29
  · exact GBLinnikWeilMiddleLowRounded.row_spec_rounded ht GBLinnikWeilMiddleLowRounded.verified_row_30
  · exact GBLinnikWeilMiddleLowRounded.row_spec_rounded ht GBLinnikWeilMiddleLowRounded.verified_row_31
  · exact GBLinnikWeilMiddleLowRounded.row_spec_rounded ht GBLinnikWeilMiddleLowRounded.verified_row_32
  · exact GBLinnikWeilMiddleLowRounded.row_spec_rounded ht GBLinnikWeilMiddleLowRounded.verified_row_33
  · exact GBLinnikWeilMiddleLowRounded.row_spec_rounded ht GBLinnikWeilMiddleLowRounded.verified_row_34
  · exact GBLinnikWeilMiddleLowRounded.row_spec_rounded ht GBLinnikWeilMiddleLowRounded.verified_row_35
  · exact GBLinnikWeilMiddleLowRounded.row_spec_rounded ht GBLinnikWeilMiddleLowRounded.verified_row_36
  · exact GBLinnikWeilMiddleLowRounded.row_spec_rounded ht GBLinnikWeilMiddleLowRounded.verified_row_37
  · exact GBLinnikWeilMiddleLowRounded.row_spec_rounded ht GBLinnikWeilMiddleLowRounded.verified_row_38
  · exact GBLinnikWeilMiddleLowRounded.row_spec_rounded ht GBLinnikWeilMiddleLowRounded.verified_row_39
  · exact GBLinnikWeilMiddleLowRounded.row_spec_rounded ht GBLinnikWeilMiddleLowRounded.verified_row_40
  · exact GBLinnikWeilMiddleLowRounded.row_spec_rounded ht GBLinnikWeilMiddleLowRounded.verified_row_41
  · exact GBLinnikWeilMiddleLowRounded.row_spec_rounded ht GBLinnikWeilMiddleLowRounded.verified_row_42
  · exact GBLinnikWeilMiddleLowRounded.row_spec_rounded ht GBLinnikWeilMiddleLowRounded.verified_row_43
  · exact GBLinnikWeilMiddleLowRounded.row_spec_rounded ht GBLinnikWeilMiddleLowRounded.verified_row_44

theorem cover {t : ℝ} (h : t ∈ Icc (0:ℝ) (9/5)) :
    ∃ k < 45, t ∈ Icc (x k:ℝ) (x (k+1):ℝ) := by
  let k : ℕ := min 44 ⌊t*25⌋₊
  have hk : k ≤ 44 := min_le_left _ _
  refine ⟨k,by omega,?_,?_⟩
  · have hh := Nat.floor_le (show 0 ≤ t*25 by exact mul_nonneg h.1 (by norm_num))
    have hL : (k:ℝ) ≤ (⌊t*25⌋₊:ℝ) := by exact_mod_cast min_le_right 44 ⌊t*25⌋₊
    have hk' := hL.trans hh
    unfold x
    push_cast
    apply (min_le_right _ _).trans
    linarith
  · unfold x
    push_cast
    apply le_min h.2
    by_cases H : 44 ≤ ⌊t*25⌋₊
    · have hk : k = 44 := min_eq_left H
      norm_num [hk]
      linarith only [h.2]
    · have hk : k = ⌊t*25⌋₊ := min_eq_right (le_of_lt (lt_of_not_ge H))
      rw [hk]
      have hz := Nat.lt_floor_add_one (t*25)
      linarith

theorem cross_bound (t : ℝ) (ht : t ∈ Icc (0:ℝ) (9/5)) :
    G (Uhi:ℝ) t ≤ (14/100:ℝ)*W t + (517/500:ℝ)*conv (U:ℝ) t := by
  obtain ⟨k,hk,ht'⟩ := cover ht
  exact all_rows k hk ht'

theorem all_widths (v : ℝ) (hL : (U:ℝ) ≤ v) (hH : v ≤ (Uhi:ℝ)) (t : ℝ) :
    G v t ≤ (14/100:ℝ)*W t + (517/500:ℝ)*conv v t := by
  have hU : 0 ≤ (U:ℝ) := by norm_num [U]
  have hv : 0 ≤ v := hU.trans hL
  apply GBLinnikWeilShortBand.global hv (by norm_num) (by norm_num) (by norm_num) _ t
  intro s hs
  have hh : G v s ≤ G (Uhi:ℝ) s :=
    GBLinnikWeilIntegralParameters.joint_mono_U hv hH _
  have hc := GBLinnikWeilSaturation.conv_mono_U hU hL s
  exact hh.trans ((cross_bound s hs).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 517/500))))

#print axioms all_rows
#print axioms all_widths
end GBLinnikWeilMiddleLow
