import Goldbach.DoubleSieve3ProfileMassChord

/-! # Double sieve 3 · A2m: slice bounds for the window profile (Lemma R5 in iterated form)

With `ψ = psiW X A B`, `C₀ = (524/log x)(B - A)`:
* `u_le`: `U^{K+1} ψ(v) ≤ C₀ (Fk K (w(B) - v) - Fk K (w(A) - 1 - v))`;
* `main_slice`: `(1 - a) U^{K+1} ψ(v) + a · Mg (1-s) (U^K ψ)(v) ≤ (1 - a (w(A) - v)/(K+1)) U^{K+1} ψ(v)`
  (the symmetric chord bound: the mean of `sᵢ` over the slice is at least `(w(A) - v)/(K+1)`);
* `thin_slice`: `Mg thq (U^{K+1} ψ)(v) ≤ w(4) · C₀`. -/

namespace Goldbach

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace Ds3Am

open DsA1

variable {X : ℕ} {A B : ℝ}

lemma u1_le (hx : 1 < x X) (hA : 0 < A) (hAB : A ≤ B) (v : ℝ) :
    Uk 1 (psiW X A B) v ≤ 524 / Real.log (x X) * (B - A) := by
  have hl : 0 < Real.log (x X) := Real.log_pos hx
  have hC : 0 ≤ 524 / Real.log (x X) * (B - A) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hAB)
  have h := u_psiW_le hx hA hAB v
  have h1 : Fk 0 (wq X B - v) - Fk 0 (wq X A - 1 - v) ≤ 1 := by
    linarith [Fk_le_one 0 (wq X B - v), Fk_nonneg 0 (wq X A - 1 - v)]
  calc Uk 1 (psiW X A B) v ≤ 524 / Real.log (x X) * (B - A) *
        (Fk 0 (wq X B - v) - Fk 0 (wq X A - 1 - v)) := h
    _ ≤ 524 / Real.log (x X) * (B - A) * 1 := mul_le_mul_of_nonneg_left h1 hC
    _ = _ := mul_one _

lemma u_le (hx : 1 < x X) (hA : 0 < A) (hAB : A ≤ B) (K : ℕ) (v : ℝ) :
    Uk (K + 1) (psiW X A B) v ≤ 524 / Real.log (x X) * (B - A) *
      (Fk K (wq X B - v) - Fk K (wq X A - 1 - v)) := by
  have hB : 0 < B := hA.trans_le hAB
  have hψ := bdm_psiW (X := X) (A := A) hx hB
  rw [← uk_add (psiW X A B) K 1, ← uk_window]
  exact uk_mono (uk_bdm hψ 1) (bdm_window _ _ _) (fun w => u_psiW_le hx hA hAB w) K v

lemma u_le_const (hx : 1 < x X) (hA : 0 < A) (hAB : A ≤ B) (K : ℕ) (v : ℝ) :
    Uk (K + 1) (psiW X A B) v ≤ 524 / Real.log (x X) * (B - A) := by
  have hB : 0 < B := hA.trans_le hAB
  have hψ := bdm_psiW (X := X) (A := A) hx hB
  rw [← uk_add (psiW X A B) K 1]
  exact uk_le_const (uk_bdm hψ 1) (uk_nonneg (psiW_nonneg X A B) 1) (u1_le hx hA hAB) K v

/-- The symmetric chord bound on the slice. -/
lemma main_slice (hx : 1 < x X) (hA : 0 < A) (hAB : A ≤ B) (K : ℕ) (v : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (1 - a) * Uk (K + 1) (psiW X A B) v + a * Mg idm (Uk K (psiW X A B)) v ≤
      (1 - a * (wq X A - v) / ((K : ℝ) + 1)) * Uk (K + 1) (psiW X A B) v := by
  have hB : 0 < B := hA.trans_le hAB
  have hψ := bdm_psiW (X := X) (A := A) hx hB
  have hT := bdm_T_psiW (X := X) (A := A) hx hB
  have hm := moment_lower hψ hT (psiW_nonneg X A B) (u := wq X A)
    (fun w hw => psiW_supp X A B hw.le) K v
  have hK : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have e : Mg idm (Uk K (psiW X A B)) v =
      Uk (K + 1) (psiW X A B) v - Mg idc (Uk K (psiW X A B)) v := mg_idm (uk_bdm hψ K) v
  have h2 : (wq X A - v) / ((K : ℝ) + 1) * Uk (K + 1) (psiW X A B) v ≤
      Mg idc (Uk K (psiW X A B)) v := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hK]
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 ha
  rw [e]
  have e2 : (1 - a * (wq X A - v) / ((K : ℝ) + 1)) * Uk (K + 1) (psiW X A B) v =
      Uk (K + 1) (psiW X A B) v -
        a * ((wq X A - v) / ((K : ℝ) + 1) * Uk (K + 1) (psiW X A B) v) := by ring
  rw [e2]
  linarith

/-- The thin band of one coordinate. -/
lemma thin_slice (hx : 1 < x X) (hA : 0 < A) (hAB : A ≤ B) (K : ℕ) (v : ℝ) :
    Mg (thq X) (Uk (K + 1) (psiW X A B)) v ≤ wq X 4 * (524 / Real.log (x X) * (B - A)) := by
  have hB : 0 < B := hA.trans_le hAB
  have hl : 0 < Real.log (x X) := Real.log_pos hx
  have hψ := bdm_psiW (X := X) (A := A) hx hB
  have hw4 : 0 ≤ wq X 4 := wq_nonneg hx (by norm_num)
  exact mg_le_of_weight (wt_thq X) hw4 (mul_nonneg (by positivity) (sub_nonneg.mpr hAB))
    (fun s hs => thq_supp X hs) (uk_nonneg (psiW_nonneg X A B) (K + 1))
    (u_le_const hx hA hAB K) (uk_bdm hψ (K + 1)) v

end Ds3Am

end

end Goldbach
