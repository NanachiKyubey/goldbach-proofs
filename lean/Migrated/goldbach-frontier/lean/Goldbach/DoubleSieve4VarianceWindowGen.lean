import Goldbach.DoubleSieveVarianceWindow
import Goldbach.DoubleSieve4VarianceLabels

/-! # Double sieve 4 · V2: generic window lemmas (Step 6)

Arity-free forms of the window layer of `DoubleSieveVarianceWindow`, for the roughness `x^{83/641}`:

* `sum_G_le`: one label box, from the box bound of any arity (real endpoints for the principal
  character, integer endpoints otherwise, endpoint corrections inside the remainder `X h²/Z`);
* `window_labels`: Cauchy–Schwarz over a finite set of label boxes with bounded coefficients;
* `char_window_gen`: the trapezoid is removed by the imported right-anchored Abel summation
  `DsV.window_weighted`: all clipped windows of `R χ − δ_χ ρ` when `R χ − δ_χ ρ = c₀ · w_X · α`
  and the windows of `α` satisfy the box bound. -/

namespace Goldbach.Ds4V

open Finset
open scoped Classical

noncomputable section

/-- One label box: the box bound of the box `(lo, hi]` (principal character) or `(loC, hiC]`
(other characters) gives the window bound of the half-open label count `cnt`. -/
lemma sum_G_le {k : ℕ} (count : (Fin k → ℝ) → (Fin k → ℝ) → ℕ → ℂ)
    (cont : (Fin k → ℝ) → (Fin k → ℝ) → ℝ → ℝ) {C : ℝ} {K : ℕ} (hC : 0 < C) {X d : ℕ}
    [NeZero d] (hX : 3 ≤ X) (χ : DirichletCharacter ℂ d) {m : ℕ} (hm1 : 1 ≤ m)
    (hB : ∀ lo hi : Fin k → ℝ,
      (∀ i, (sr2Z X ds4Theta : ℝ) ≤ lo i + 1 ∧ lo i ≤ hi i ∧ hi i ≤ x X) →
      (χ = 1 → ∀ i, 2 ≤ lo i) →
      (∑ s ∈ Icc (X / 8) (3 * X),
        ‖(∑ n ∈ Ioc s (s + m), count lo hi n) -
          (if χ = 1 then ((cont lo hi (s + m) - cont lo hi s : ℝ) : ℂ) else 0)‖ ^ 2) ≤
        C * L X ^ K * (x X * m + (if χ = 1 then x X * (m : ℝ) ^ 2 / (sr2Z X ds4Theta : ℝ) else 0)))
    (lo hi loC hiC : Fin k → ℝ) (cnt : ℕ → ℕ)
    (hlo : ∀ i, ((sr2Z X ds4Theta : ℝ) ≤ lo i + 1 ∧ lo i ≤ hi i ∧ hi i ≤ x X) ∧ 2 ≤ lo i)
    (hloC : ∀ i, (sr2Z X ds4Theta : ℝ) ≤ loC i + 1 ∧ loC i ≤ hiC i ∧ hiC i ≤ x X)
    (hcntC : ∀ n, ((cnt n : ℕ) : ℂ) * χ (n : ZMod d) = count loC hiC n)
    (hbad : ∀ u, ‖∑ n ∈ Ioc u (u + m), (count lo hi n - ((cnt n : ℕ) : ℂ) * χ (n : ZMod d))‖ ≤
      1200 * ((m : ℝ) / zR X + 1)) :
    ∑ u ∈ Icc (X / 8) (3 * X),
      ‖(∑ n ∈ Ioc u (u + m), ((cnt n : ℕ) : ℂ) * χ (n : ZMod d)) -
        (if χ = 1 then ((cont lo hi (u + m) - cont lo hi u : ℝ) : ℂ) else 0)‖ ^ 2 ≤
      (2 * C + 16 * 1200 ^ 2) * L X ^ K *
        (x X * m + (if χ = 1 then x X * (m : ℝ) ^ 2 / (sr2Z X ds4Theta : ℝ) else 0)) := by
  obtain ⟨hZ, hZx, hx⟩ := zR_facts hX
  have hx0 : 0 < x X := by linarith
  have hL : 1 ≤ L X := DsV.one_le_L (by omega)
  have hLK : 1 ≤ L X ^ K := one_le_pow₀ hL
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hZ' : (2 : ℝ) ≤ (sr2Z X ds4Theta : ℝ) := hZ
  by_cases hχ : χ = 1
  · have h := hB lo hi (fun i => (hlo i).1) (fun _ i => (hlo i).2)
    simp only [if_pos hχ] at h ⊢
    set R : ℝ := x X * m + x X * (m : ℝ) ^ 2 / (sr2Z X ds4Theta : ℝ) with hR
    have hR0 : 0 ≤ R := by positivity
    have hsplit : ∀ u : ℕ, (∑ n ∈ Ioc u (u + m), ((cnt n : ℕ) : ℂ) * χ (n : ZMod d)) -
        ((cont lo hi (u + m) - cont lo hi u : ℝ) : ℂ) =
        ((∑ n ∈ Ioc u (u + m), count lo hi n) - ((cont lo hi (u + m) - cont lo hi u : ℝ) : ℂ)) -
        ∑ n ∈ Ioc u (u + m), (count lo hi n - ((cnt n : ℕ) : ℂ) * χ (n : ZMod d)) := by
      intro u
      rw [Finset.sum_sub_distrib]
      ring
    have hpt : ∀ u ∈ Icc (X / 8) (3 * X),
        ‖(∑ n ∈ Ioc u (u + m), ((cnt n : ℕ) : ℂ) * χ (n : ZMod d)) -
          ((cont lo hi (u + m) - cont lo hi u : ℝ) : ℂ)‖ ^ 2 ≤
        2 * ‖(∑ n ∈ Ioc u (u + m), count lo hi n) - ((cont lo hi (u + m) - cont lo hi u : ℝ) : ℂ)‖ ^ 2 +
        2 * (1200 * ((m : ℝ) / zR X + 1)) ^ 2 := by
      intro u _
      rw [hsplit u]
      refine (DsV.sq_norm_sub_le _ _).trans ?_
      have hb := hbad u
      have := pow_le_pow_left₀ (norm_nonneg _) hb 2
      linarith
    have hcard : ((Icc (X / 8) (3 * X)).card : ℝ) ≤ 4 * x X := by
      rw [Nat.card_Icc]
      have : 3 * X + 1 - X / 8 ≤ 4 * X := by omega
      unfold x
      exact_mod_cast this
    have hq : (1200 * ((m : ℝ) / zR X + 1)) ^ 2 ≤
        1200 ^ 2 * (2 * (m : ℝ) ^ 2 / zR X + 2 * m) := by
      have hZ0 : 0 < zR X := by linarith
      have hq0 : 0 ≤ (m : ℝ) / zR X := by positivity
      have h1 : ((m : ℝ) / zR X) ^ 2 ≤ (m : ℝ) ^ 2 / zR X := by
        rw [div_pow, div_le_div_iff₀ (by positivity) hZ0]
        have : (m : ℝ) ^ 2 * zR X ≤ (m : ℝ) ^ 2 * zR X ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith
        linarith
      have h2 : ((m : ℝ) / zR X + 1) ^ 2 ≤ 2 * ((m : ℝ) / zR X) ^ 2 + 2 := by
        nlinarith [sq_nonneg ((m : ℝ) / zR X - 1)]
      have h3 : (2 : ℝ) ≤ 2 * m := by linarith
      calc (1200 * ((m : ℝ) / zR X + 1)) ^ 2 = 1200 ^ 2 * ((m : ℝ) / zR X + 1) ^ 2 := by ring
        _ ≤ 1200 ^ 2 * (2 * (m : ℝ) ^ 2 / zR X + 2 * m) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            have : 2 * ((m : ℝ) / zR X) ^ 2 ≤ 2 * (m : ℝ) ^ 2 / zR X := by
              rw [mul_div_assoc]
              linarith
            linarith
    have hRq : x X * (2 * (m : ℝ) ^ 2 / zR X + 2 * m) = 2 * R := by
      rw [hR]
      unfold zR
      ring
    calc ∑ u ∈ Icc (X / 8) (3 * X),
          ‖(∑ n ∈ Ioc u (u + m), ((cnt n : ℕ) : ℂ) * χ (n : ZMod d)) -
            ((cont lo hi (u + m) - cont lo hi u : ℝ) : ℂ)‖ ^ 2
        ≤ ∑ u ∈ Icc (X / 8) (3 * X),
          (2 * ‖(∑ n ∈ Ioc u (u + m), count lo hi n) -
            ((cont lo hi (u + m) - cont lo hi u : ℝ) : ℂ)‖ ^ 2 +
          2 * (1200 * ((m : ℝ) / zR X + 1)) ^ 2) := Finset.sum_le_sum hpt
      _ = 2 * (∑ u ∈ Icc (X / 8) (3 * X),
            ‖(∑ n ∈ Ioc u (u + m), count lo hi n) -
              ((cont lo hi (u + m) - cont lo hi u : ℝ) : ℂ)‖ ^ 2) +
          ((Icc (X / 8) (3 * X)).card : ℝ) * (2 * (1200 * ((m : ℝ) / zR X + 1)) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (C * L X ^ K * R) +
          4 * x X * (2 * (1200 ^ 2 * (2 * (m : ℝ) ^ 2 / zR X + 2 * m))) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left h (by norm_num)
          · apply mul_le_mul hcard _ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left hq (by norm_num)
      _ = 2 * C * (L X ^ K * R) + 16 * 1200 ^ 2 * R := by
          have : 4 * x X * (2 * (1200 ^ 2 * (2 * (m : ℝ) ^ 2 / zR X + 2 * m))) =
              8 * 1200 ^ 2 * (x X * (2 * (m : ℝ) ^ 2 / zR X + 2 * m)) := by ring
          rw [this, hRq]
          ring
      _ ≤ 2 * C * (L X ^ K * R) + 16 * 1200 ^ 2 * (L X ^ K * R) := by
          have : R ≤ L X ^ K * R := le_mul_of_one_le_left hR0 hLK
          linarith
      _ = (2 * C + 16 * 1200 ^ 2) * L X ^ K * R := by ring
  · have h := hB loC hiC hloC (fun h => absurd h hχ)
    simp only [if_neg hχ, sub_zero, add_zero] at h ⊢
    simp only [hcntC]
    refine h.trans ?_
    have hpos : 0 ≤ L X ^ K * (x X * m) := by positivity
    nlinarith

/-- Cauchy–Schwarz over finitely many label boxes with coefficients bounded by `B`. -/
lemma window_labels {ι : Type*} (S : Finset ι) (Ψ : ι → ℝ) {B : ℝ} (hΨ : ∀ κ ∈ S, |Ψ κ| ≤ B)
    (G : ι → ℕ → ℂ) (A : ℕ → ℂ) (U : Finset ℕ)
    (hA : ∀ u ∈ U, A u = ∑ κ ∈ S, ((Ψ κ : ℝ) : ℂ) * G κ u) {V : ℝ}
    (hG : ∀ κ ∈ S, ∑ u ∈ U, ‖G κ u‖ ^ 2 ≤ V) :
    ∑ u ∈ U, ‖A u‖ ^ 2 ≤ (S.card : ℝ) ^ 2 * B ^ 2 * V := by
  have hpt : ∀ u ∈ U, ‖A u‖ ^ 2 ≤ (S.card : ℝ) * ∑ κ ∈ S, (B * ‖G κ u‖) ^ 2 := by
    intro u hu
    rw [hA u hu]
    have h1 : ‖∑ κ ∈ S, ((Ψ κ : ℝ) : ℂ) * G κ u‖ ≤ ∑ κ ∈ S, B * ‖G κ u‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun κ hκ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hΨ κ hκ) (norm_nonneg _)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans sq_sum_le_card_mul_sum_sq
  have hinner : ∀ κ ∈ S, ∑ u ∈ U, (B * ‖G κ u‖) ^ 2 = B ^ 2 * ∑ u ∈ U, ‖G κ u‖ ^ 2 := by
    intro κ _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by ring
  calc ∑ u ∈ U, ‖A u‖ ^ 2 ≤ ∑ u ∈ U, (S.card : ℝ) * ∑ κ ∈ S, (B * ‖G κ u‖) ^ 2 :=
        Finset.sum_le_sum hpt
    _ = (S.card : ℝ) * B ^ 2 * ∑ κ ∈ S, ∑ u ∈ U, ‖G κ u‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl hinner, ← Finset.mul_sum]
        ring
    _ ≤ (S.card : ℝ) * B ^ 2 * ∑ _κ ∈ S, V := by
        apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum hG) (by positivity)
    _ = (S.card : ℝ) ^ 2 * B ^ 2 * V := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Step 6, second half, for a twisted sequence `R χ − δ_χ ρ = c₀ · w_X · α`: all
clipped windows, from the windows of `α` with left end in `[X/8, 3X]`. -/
theorem char_window_gen {X d h : ℕ} [NeZero d] (hX : 16 ≤ X) (χ : DirichletCharacter ℂ d)
    (hh1 : 1 ≤ h) (hhX : h ≤ X) (R ρ : ℕ → ℝ) (α : ℕ → ℂ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hc₀L : c₀ ≤ L X)
    (heq : ∀ n, ((R n : ℝ) : ℂ) * χ (n : ZMod d) - (if χ = 1 then ((ρ n : ℝ) : ℂ) else 0) =
      ((c₀ : ℝ) : ℂ) * (((dsRw X n : ℝ) : ℂ) * α n))
    {CV : ℝ} {K : ℕ} (hCV : 0 ≤ CV)
    (hwin : ∀ m, 1 ≤ m → m ≤ h → ∑ u ∈ Icc (X / 8) (3 * X), ‖∑ n ∈ Ioc u (u + m), α n‖ ^ 2 ≤
      CV * L X ^ K *
        (x X * m + (if χ = 1 then x X * (m : ℝ) ^ 2 / (sr2Z X ds4Theta : ℝ) else 0))) :
    ∑ s ∈ range (h + Y X), ‖∑ n ∈ DsV.cWin (Y X) h s,
        (((R n : ℝ) : ℂ) * χ (n : ZMod d) - (if χ = 1 then ((ρ n : ℝ) : ℂ) else 0))‖ ^ 2 ≤
      (2 + 2 * 1024 ^ 2) * CV * L X ^ (K + 2) *
        (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / (sr2Z X ds4Theta : ℝ) else 0)) := by
  obtain ⟨hZ, hZx, hx⟩ := zR_facts (show 3 ≤ X by omega)
  have hx0 : 0 < x X := by linarith
  have hL : 1 ≤ L X := DsV.one_le_L (by omega)
  have hZ' : (2 : ℝ) ≤ (sr2Z X ds4Theta : ℝ) := hZ
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh1
  have hhx : (h : ℝ) ≤ x X := by unfold x; exact_mod_cast hhX
  have hℓL : c₀ ^ 2 ≤ L X ^ 2 := pow_le_pow_left₀ hc₀ hc₀L 2
  set Rf : ℕ → ℝ := fun m =>
    x X * m + (if χ = 1 then x X * (m : ℝ) ^ 2 / (sr2Z X ds4Theta : ℝ) else 0) with hRf
  have hR0 : ∀ m, 0 ≤ Rf m := by
    intro m
    rw [hRf]
    simp only
    split_ifs <;> positivity
  have hRmono : ∀ m, m ≤ h → Rf m ≤ Rf h := by
    intro m hm
    have hmr : (m : ℝ) ≤ h := by exact_mod_cast hm
    rw [hRf]
    simp only
    have h1 : x X * (m : ℝ) ≤ x X * h := mul_le_mul_of_nonneg_left hmr hx0.le
    split_ifs
    · have h2 : x X * (m : ℝ) ^ 2 / (sr2Z X ds4Theta : ℝ) ≤
          x X * (h : ℝ) ^ 2 / (sr2Z X ds4Theta : ℝ) := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        apply mul_le_mul_of_nonneg_left _ hx0.le
        exact pow_le_pow_left₀ (Nat.cast_nonneg m) hmr 2
      linarith
    · linarith
  have hV : ∀ m, 1 ≤ m → m ≤ h → ∑ u ∈ Icc (X / 8) (3 * X),
      ‖∑ n ∈ Ioc u (u + m), α n‖ ^ 2 ≤ CV * L X ^ K * Rf h := by
    intro m hm1 hmh
    refine (hwin m hm1 hmh).trans ?_
    exact mul_le_mul_of_nonneg_left (hRmono m hmh) (mul_nonneg hCV (pow_nonneg (by linarith) K))
  have hB0 : 0 ≤ CV * L X ^ K * Rf h :=
    mul_nonneg (mul_nonneg hCV (pow_nonneg (by linarith) K)) (hR0 h)
  have hweighted := DsV.window_weighted (fun n => dsRw X n) α hX hhX
    (c := 1024 / x X)
    (fun n => by
      rw [abs_of_nonneg (DsM1.dsRw_nonneg X n)]
      exact DsM1.dsRw_le_one X n)
    (fun n => by
      have := DsV.dsRw_lip X hx0 ((n + 1 : ℕ) : ℝ) (n : ℝ)
      have e : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
      rw [e, abs_one, mul_one] at this
      exact this)
    (fun n hn => DsV.dsRw_nat_support hX hn)
  have hsum : ∑ m ∈ Ico 1 h, ∑ u ∈ Icc (X / 8) (3 * X),
      ‖∑ n ∈ Ioc u (u + m), α n‖ ^ 2 ≤ (h : ℝ) * (CV * L X ^ K * Rf h) := by
    calc _ ≤ ∑ _m ∈ Ico 1 h, CV * L X ^ K * Rf h :=
          Finset.sum_le_sum fun m hm => hV m (mem_Ico.mp hm).1 (mem_Ico.mp hm).2.le
      _ = ((Ico 1 h).card : ℝ) * (CV * L X ^ K * Rf h) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (h : ℝ) * (CV * L X ^ K * Rf h) := by
          apply mul_le_mul_of_nonneg_right _ hB0
          rw [Nat.card_Ico]
          have : h - 1 ≤ h := Nat.sub_le h 1
          exact_mod_cast this
  have hY : Y X = 2 * X := rfl
  rw [hY]
  have hrew : ∀ s : ℕ, ‖∑ n ∈ DsV.cWin (2 * X) h s,
      (((R n : ℝ) : ℂ) * χ (n : ZMod d) - (if χ = 1 then ((ρ n : ℝ) : ℂ) else 0))‖ ^ 2 =
      c₀ ^ 2 * ‖∑ n ∈ DsV.cWin (2 * X) h s, ((dsRw X n : ℝ) : ℂ) * α n‖ ^ 2 := by
    intro s
    rw [Finset.sum_congr rfl fun n _ => heq n, ← Finset.mul_sum, norm_mul, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_congr rfl fun s _ => hrew s, ← Finset.mul_sum]
  have hc2 : (h : ℝ) * ((1024 / x X) ^ 2 * ((h : ℝ) * (CV * L X ^ K * Rf h))) ≤
      1024 ^ 2 * (CV * L X ^ K * Rf h) := by
    have hratio : (h : ℝ) / x X ≤ 1 := by rw [div_le_one hx0]; exact hhx
    have hratio0 : 0 ≤ (h : ℝ) / x X := by positivity
    have e : (h : ℝ) * ((1024 / x X) ^ 2 * ((h : ℝ) * (CV * L X ^ K * Rf h))) =
        1024 ^ 2 * ((h : ℝ) / x X) ^ 2 * (CV * L X ^ K * Rf h) := by
      field_simp
    rw [e]
    apply mul_le_mul_of_nonneg_right _ hB0
    have : ((h : ℝ) / x X) ^ 2 ≤ 1 := pow_le_one₀ hratio0 hratio
    nlinarith
  calc c₀ ^ 2 * ∑ s ∈ range (h + 2 * X),
        ‖∑ n ∈ DsV.cWin (2 * X) h s, ((dsRw X n : ℝ) : ℂ) * α n‖ ^ 2
      ≤ L X ^ 2 * (2 * (CV * L X ^ K * Rf h) +
          2 * ((h : ℝ) * ((1024 / x X) ^ 2 * ((h : ℝ) * (CV * L X ^ K * Rf h))))) := by
        apply mul_le_mul hℓL _ (Finset.sum_nonneg fun s _ => sq_nonneg _) (by positivity)
        refine hweighted.trans ?_
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (hV h hh1 le_rfl) (by norm_num)
        · rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ ≤ L X ^ 2 * (2 * (CV * L X ^ K * Rf h) + 2 * (1024 ^ 2 * (CV * L X ^ K * Rf h))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ = (2 + 2 * 1024 ^ 2) * CV * L X ^ (K + 2) * Rf h := by
        ring

end

end Goldbach.Ds4V
