import GBLinnikWeilMiddleHighCore
import GBLinnikWeilPointRoundedCases
open Set Finset GBLinnikWeilMiddleHigh
namespace GBLinnikWeilMiddleHighRounded
open GBLinnikWeilMiddleHighTrial (U)
open GBLinnikWeilPointCases GBLinnikWeilPointData
open GBLinnikWeilTailMassNumerical GBLinnikWeilAtanCertificate GBLinnikWeilFastExp
open GBLinnikWeilCentralGrid GBLinnikWeilJointShape
def rowRounded (k : ℕ) : Prop :=
  let b := x (k+1)*V
  (b ≤ 3*piLo → 0 ≤ b ∧ b ≤ 10 ∧ (b < piLo ∨ piHi < b)) ∧
  PointUpper.checks (x k) (upperData k) ∧ GBLinnikWeilPointRoundedCases.maxCases Uhi (x k) (upperData k) ∧
  0 ≤ cLo k ∧ (upperData k).output-(14/100)*wLo k ≤ (209/200)*cLo k
instance (k : ℕ) : Decidable (rowRounded k) := by unfold rowRounded; infer_instance

theorem row_spec_rounded {t : ℝ} {k : ℕ}
    (ht : t ∈ Icc (x k:ℝ) (x (k+1):ℝ)) (hk : rowRounded k) :
    G (Uhi:ℝ) t ≤ (14/100:ℝ)*W t + (209/200:ℝ)*conv (U:ℝ) t := by
  obtain ⟨hW,hp,hc,hconv,hcheck⟩ := hk
  have hG := GBLinnikWeilPointRoundedCases.checked_upper (by norm_num [Uhi]) hp hc
  have ha : 0 ≤ (x k:ℝ) := by exact_mod_cast x_nonneg k
  have hw : (wLo k:ℝ) ≤ W t := by
    by_cases hb : x (k+1)*V ≤ 3*piLo
    · have hwb := wMin_spec (hW hb).1 (hW hb).2.1 (hW hb).2.2
      have he : ((x (k+1)*V:ℚ):ℝ)/(V:ℝ) = (x (k+1):ℝ) := by
        rw [Rat.cast_mul]
        exact mul_div_cancel_right₀ _ (by norm_num [V])
      rw [he] at hwb
      have hb' : (x (k+1):ℝ) ≤ 3*Real.pi/(V:ℝ) := by
        apply (le_div_iff₀ (by norm_num [V])).2
        have h := (Rat.cast_le (K:=ℝ)).mpr hb
        push_cast at h
        linarith only [h,piL]
      have hh := (Rat.cast_le (K:=ℝ)).mpr (down_le (wMin (x (k+1)*V)))
      exact lower_w_at_right_endpoint ha ht hb' (by simpa only [W,wLo,hb,ite_true] using hh.trans hwb)
    · simpa only [W,wLo,hb,ite_false,Rat.cast_zero] using nonneg_hat t
  have hcheck' := (Rat.cast_le (K:=ℝ)).mpr hcheck
  push_cast at hcheck'
  have ht₀ := ha.trans ht.1
  have hG' : G (Uhi:ℝ) t ≤ (upperData k).output := by
    have hA := GBLinnikWeilOrdinate.maxJoint_antitone (U:=(Uhi:ℝ)) (by norm_num [Uhi])
      (mem_Ici.mpr ha) (mem_Ici.mpr ht₀) ht.1
    simpa only [G,abs_of_nonneg ht₀] using hA.trans hG
  exact GBLinnikWeilGrid.majorant_from_cell_data (by norm_num) (by norm_num)
    hG' hw (conv_spec ht hconv) hcheck'

#print axioms row_spec_rounded
end GBLinnikWeilMiddleHighRounded
