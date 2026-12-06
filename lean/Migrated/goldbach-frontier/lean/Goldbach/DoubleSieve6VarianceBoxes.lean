import Goldbach.DoubleSieve5VarianceAuxDyadic
import Batteries.Tactic.OpenPrivate

/-! Additive windows for the single-prime box. Higher degrees use the DS5
interval theorem directly. -/

namespace Goldbach.DS6

open Finset DSBox DS5Variance
open scoped Classical

noncomputable section

open private windowConstant windowConstant_pos from Goldbach.DoubleSieve5VarianceAuxBox

private theorem singleton_dyadic_window {K : ℝ} (hK : 0 < K) (hT : TwistBound K)
    {X d h : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) {Z a b : ℝ}
    (hX : 16 ≤ X) (hd : d ≤ X) (hh1 : 1 ≤ h) (hhX : h ≤ X)
    (hZ : 2 ≤ Z) (ha : Z ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * a) :
    Var χ [(a, b)] (Icc (X / 8) (3 * X)) h ≤
      6 * (windowConstant K * L X ^ 28 *
        (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / Z else 0))) := by
  let R := windowConstant K * L X ^ 28 *
    (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / Z else 0))
  have hZ₀ : 0 < Z := by linarith
  have hx : 0 ≤ x X := Nat.cast_nonneg X
  have hConst := windowConstant_pos K
  have hR : 0 ≤ R := by
    dsimp [R]
    split_ifs <;> positivity [windowConstant_pos K]
  by_cases hTop : a ≤ 4 * x X
  · let U := X / 8
    have hRange (V : ℕ) (hlo : U ≤ V) (hhi : V ≤ 32 * U) :
        Var χ [(a, b)] (Ico V (2 * V)) h ≤ R := by
      refine box_range_bound_le hK hT hZ χ (by omega) hd hh1 hhX (by simp) (by simp)
        ?_ ?_ (by simpa [aprod] using hTop) (by dsimp [U] at hlo; omega) ?_ ?_
      · intro e he
        rw [List.mem_singleton.mp he]
        exact ⟨by dsimp; linarith, hab, hb, by dsimp; linarith, hTop⟩
      · intro _ e he
        rw [List.mem_singleton.mp he]
        exact hZ.trans ha
      · dsimp [U] at hlo
        unfold x
        exact_mod_cast (show X ≤ 16 * V by omega)
      · dsimp [U] at hhi
        unfold x
        exact_mod_cast (show V ≤ 11 * X by omega)
    have hJoin (u v w : ℕ) (hu : u ≤ v) (hw : v ≤ w) :
        Var χ [(a, b)] (Ico u w) h =
          Var χ [(a, b)] (Ico u v) h + Var χ [(a, b)] (Ico v w) h :=
      (sum_Ico_consecutive _ hu hw).symm
    have hU : Icc (X / 8) (3 * X) ⊆ Ico U (64 * U) := by
      intro n hn
      obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
      exact mem_Ico.mpr ⟨hn₁, by dsimp [U]; omega⟩
    refine (sum_le_sum_of_subset_of_nonneg hU (fun _ _ _ => sq_nonneg _)).trans ?_
    change Var χ [(a, b)] (Ico U (64 * U)) h ≤ 6 * R
    rw [show 64 * U = 2 * (2 * (2 * (2 * (2 * (2 * U))))) by omega]
    rw [hJoin U (2 * U) _ (by omega) (by omega),
      hJoin (2 * U) (2 * (2 * U)) _ (by omega) (by omega),
      hJoin (2 * (2 * U)) (2 * (2 * (2 * U))) _ (by omega) (by omega),
      hJoin (2 * (2 * (2 * U))) (2 * (2 * (2 * (2 * U)))) _ (by omega) (by omega),
      hJoin (2 * (2 * (2 * (2 * U)))) (2 * (2 * (2 * (2 * (2 * U))))) _ (by omega) (by omega)]
    linarith only [hRange U le_rfl (by omega), hRange (2 * U) (by omega) (by omega),
      hRange (2 * (2 * U)) (by omega) (by omega), hRange (2 * (2 * (2 * U))) (by omega) (by omega),
      hRange (2 * (2 * (2 * (2 * U)))) (by omega) (by omega),
      hRange (2 * (2 * (2 * (2 * (2 * U))))) (by omega) (by omega)]
  · have hBox (e : ℝ × ℝ) (he : e ∈ [(a, b)]) : 0 < e.1 ∧ e.1 ≤ e.2 := by
      rw [List.mem_singleton.mp he]
      exact ⟨by dsimp; linarith, hab⟩
    have hz : Var χ [(a, b)] (Icc (X / 8) (3 * X)) h = 0 := by
      unfold Var
      refine sum_eq_zero fun n hn => ?_
      have hnh : (n : ℝ) + h ≤ 4 * x X := by
        unfold x
        exact_mod_cast (show n + h ≤ 4 * X by have := (mem_Icc.mp hn).2; omega)
      have hna : (n : ℝ) < a := by linarith [Nat.cast_nonneg (α := ℝ) h, lt_of_not_ge hTop]
      rw [Wbox_eq_zero_of_lt χ hBox (by simpa [aprod] using hnh.trans_lt (lt_of_not_ge hTop)),
        Wbox_eq_zero_of_lt χ hBox (by simpa [aprod] using hna)]
      simp
    rw [hz]
    exact mul_nonneg (by norm_num) hR

/-- Degree-one specialization of the prime-box window, with arbitrary
interval endpoints through (X^2). -/
theorem prime_window_intervals (H : DirichletLZerosOnLine) {t : ℝ} :
    ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ (X d h : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d)
      (a b : ℝ), 16 ≤ X → d ≤ X → 1 ≤ h → h ≤ X →
      max 2 (x X ^ t) ≤ a → a ≤ b → b ≤ x X ^ 2 →
      Var χ [(a, b)] (Icc (X / 8) (3 * X)) h ≤
        C * L X ^ K * (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / (x X ^ t) else 0)) := by
  obtain ⟨C, hC, hT⟩ := ds_twisted_prefix_of H
  refine ⟨96 * windowConstant C, 30, by positivity [windowConstant_pos C], ?_⟩
  intro X d h _ χ a b hX hd hh1 hhX ha hab hb
  let Z := max 2 (x X ^ t)
  let N := 2 * (Nat.log 2 X + 1)
  let R := 6 * (windowConstant C * L X ^ 28 *
    (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / Z else 0)))
  let c := cut (fun _ => a) (fun _ => b) 0
  have hZ : 2 ≤ Z := le_max_left _ _
  have hZ₀ : 0 < Z := by linarith
  have hx : 0 ≤ x X := Nat.cast_nonneg X
  have hConst := windowConstant_pos C
  have ha₁ : 1 < a := by linarith [hZ.trans ha]
  have hR : 0 ≤ R := by
    dsimp only [R]
    split_ifs <;> positivity [windowConstant_pos C]
  have hc : Monotone c := cut_mono (fun _ => a) (fun _ => b) 0
  have hc₀ : c 0 = a := cut_zero (by linarith) hab
  have hNtop : x X ^ 2 ≤ (2 : ℝ) ^ N := by
    have hx : x X ≤ (2 : ℝ) ^ (Nat.log 2 X + 1) := by
      unfold x
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).le
    dsimp [N]
    rw [mul_comm 2, pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg X) hx _
  have hcN : c N = b := cut_top (hb.trans hNtop)
  have hsplit := Var_split_le χ [] hc N [] (fun _ => ⟨by simp, by rw [hc₀]; linarith, by simp⟩)
    (Icc (X / 8) (3 * X)) h (Bd := R) (fun i _ => by
      have hle := hc (Nat.le_succ i)
      have hlo : Z ≤ c i := ha.trans (lo_le_cut (lo := fun _ => a) (hi := fun _ => b) (i := 0) hab i)
      have hhi : c (i + 1) ≤ 2 * c i := by
        rcases lt_or_eq_of_le hle with hlt | he
        · exact (cut_dyadic (lo := fun _ => a) (hi := fun _ => b) (i := 0) hlt).2
        · rw [← he]
          linarith [hZ.trans hlo]
      simpa using singleton_dyadic_window hC hT χ hX hd hh1 hhX hZ hlo hle hhi)
  simp only [hc₀, hcN, List.nil_append] at hsplit
  have hNlog : (N : ℝ) ≤ 4 * L X := by
    dsimp [N]
    push_cast
    have h := natLog_le_L (by omega : 3 ≤ X)
    push_cast at h
    linarith
  have hden : (if χ = 1 then x X * (h : ℝ) ^ 2 / Z else 0) ≤
      (if χ = 1 then x X * (h : ℝ) ^ 2 / (x X ^ t) else 0) := by
    split_ifs
    · exact div_le_div_of_nonneg_left (by positivity)
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _) (le_max_right _ _)
    · exact le_rfl
  calc
    _ ≤ (N : ℝ) ^ 2 * R := by simpa [mul_comm] using hsplit
    _ ≤ (4 * L X) ^ 2 * R := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hNlog _) hR
    _ ≤ _ := by
      dsimp only [R]
      rw [show (4 * L X) ^ 2 * (6 * (windowConstant C * L X ^ 28 *
          (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / Z else 0)))) =
        96 * windowConstant C * L X ^ 30 *
          (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / Z else 0)) by ring]
      exact mul_le_mul_of_nonneg_left (add_le_add_right hden _) (by positivity)

end

end Goldbach.DS6
