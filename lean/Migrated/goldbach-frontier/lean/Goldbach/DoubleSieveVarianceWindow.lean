import Goldbach.DoubleSieveBoxStatement
import Goldbach.DoubleSieveVarianceAtoms
import Goldbach.DoubleSieveVarianceReindex

/-! # Double sieve · V: window variance of the twisted overshoot weight (PLAN §2.6, Step 6)

* `window_alpha`: for a character `χ` modulo `d`, the windows of
  `a_χ(n) = dsOrd(n) χ(n) - δ_χ (dsCont n - dsCont (n-1))` satisfy the box bound, with the constant
  multiplied by `(600^5)^2 · 765^2` (Cauchy–Schwarz over the label boxes); the endpoint corrections
  of the principal character are inside the remainder `X h^2 / Z`.
* `window_weighted`: the trapezoid is removed by Abel summation anchored at the right end of each
  window, so that every sub-window `(u, b]` with a nonzero coefficient has `X/8 ≤ u ≤ X`. (The plan
  anchors at the left end and has to cut long windows into 17 pieces; this is not needed.)
* `char_window`: the windows of `R'(n) χ(n) - δ_χ ρ(n)` over all clipped windows. -/

namespace Goldbach.DsV

open Finset
open scoped Classical

noncomputable section

attribute [local irreducible] K5

/-- The statement inside `ds_box_window_fixed` (module B, `Goldbach/DoubleSieveBoxStatement.lean`) for
given constants: `ds_box_window_fixed` is `DirichletLZerosOnLine → ∃ C K, 0 < C ∧ BoxBound C K`. It
is only an abbreviation for passing the bound to the lemmas below; the interface theorem takes
`ds_box_window_fixed` itself. -/
def BoxBound (C : ℝ) (K : ℕ) : Prop :=
  ∀ (X d h : ℕ) [NeZero d]
    (χ : DirichletCharacter ℂ d) (lo hi : Fin 5 → ℝ), 3 ≤ X → d ≤ X → 1 ≤ h → h ≤ X →
    (∀ i, (sr2Z X dsTheta : ℝ) ≤ lo i + 1 ∧ lo i ≤ hi i ∧ hi i ≤ x X) →
    (χ = 1 → ∀ i, 2 ≤ lo i) →
    (∑ s ∈ Icc (X / 8) (3 * X),
      ‖(∑ n ∈ Ioc s (s + h), dsBoxCount χ lo hi n) -
        (if χ = 1 then ((dsBoxCont lo hi (s + h) - dsBoxCont lo hi s : ℝ) : ℂ) else 0)‖ ^ 2) ≤
      C * L X ^ K * (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ) else 0))

lemma sq_norm_add_le (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

lemma sq_norm_sub_le (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

lemma one_le_L {X : ℕ} (hX : 1 ≤ X) : 1 ≤ L X := by
  unfold L x
  have : (1 : ℝ) ≤ 2 * (X : ℝ) := by
    have : (1 : ℝ) ≤ X := by exact_mod_cast hX
    linarith
  linarith [Real.log_nonneg this]

/-- Twisted and centred coefficient of the overshoot weight, before the trapezoid. -/
def alphaChi (τ : DSTable) (X : ℕ) {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (n : ℕ) : ℂ :=
  ((dsOrd τ X n : ℝ) : ℂ) * χ (n : ZMod d) -
    (if χ = 1 then ((dsCont τ X n - dsCont τ X ((n : ℝ) - 1) : ℝ) : ℂ) else 0)

/-- The window error of one label box. -/
def Gk (X : ℕ) {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (κ : ℕ × ℕ × ℕ × ℕ × ℕ)
    (m u : ℕ) : ℂ :=
  (∑ n ∈ Ioc u (u + m), ((cntIco X κ n : ℕ) : ℂ) * χ (n : ZMod d)) -
    (if χ = 1 then ((dsBoxCont (loK X κ) (hiK X κ) (u + m) -
      dsBoxCont (loK X κ) (hiK X κ) u : ℝ) : ℂ) else 0)

lemma telescope (g : ℝ → ℝ) (u m : ℕ) :
    ∑ n ∈ Ioc u (u + m), (g n - g ((n : ℝ) - 1)) = g ((u : ℝ) + m) - g u := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, Finset.sum_Ioc_succ_top (Nat.le_add_right u m), ih]
    have e1 : (((u + m + 1 : ℕ) : ℝ) - 1) = (u : ℝ) + m := by push_cast; ring
    have e2 : ((u + m + 1 : ℕ) : ℝ) = (u : ℝ) + ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [e1, e2]
    ring

/-- The window sums of `a_χ` are the `Psi0`-combinations of the window errors of the label
boxes. -/
lemma sum_alpha_eq (τ : DSTable) {X : ℕ} (hX : 3 ≤ X) {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) {u m : ℕ} (hum : u + m ≤ 4 * X) :
    ∑ n ∈ Ioc u (u + m), alphaChi τ X χ n =
      ∑ κ ∈ K5, ((PsiK τ κ : ℝ) : ℂ) * Gk X χ κ m u := by
  have hord : ∀ n ∈ Ioc u (u + m), ((dsOrd τ X n : ℝ) : ℂ) * χ (n : ZMod d) =
      ∑ κ ∈ K5, ((PsiK τ κ : ℝ) : ℂ) * (((cntIco X κ n : ℕ) : ℂ) * χ (n : ZMod d)) := by
    intro n hn
    have hn4 : n ≤ 4 * X := (mem_Ioc.mp hn).2.trans hum
    rw [dsOrd_eq_sum τ hX hn4]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun κ _ => by ring
  have hcont : ∑ n ∈ Ioc u (u + m), (dsCont τ X n - dsCont τ X ((n : ℝ) - 1)) =
      ∑ κ ∈ K5, PsiK τ κ * (dsBoxCont (loK X κ) (hiK X κ) ((u : ℝ) + m) -
        dsBoxCont (loK X κ) (hiK X κ) u) := by
    rw [telescope (dsCont τ X) u m, dsCont_eq_sum τ hX, dsCont_eq_sum τ hX,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun κ _ => by ring
  have hmain : ∑ n ∈ Ioc u (u + m), ((dsOrd τ X n : ℝ) : ℂ) * χ (n : ZMod d) =
      ∑ κ ∈ K5, ((PsiK τ κ : ℝ) : ℂ) *
        ∑ n ∈ Ioc u (u + m), ((cntIco X κ n : ℕ) : ℂ) * χ (n : ZMod d) := by
    rw [Finset.sum_congr rfl hord, Finset.sum_comm]
    exact Finset.sum_congr rfl fun κ _ => by rw [Finset.mul_sum]
  unfold alphaChi Gk
  by_cases hχ : χ = 1
  · simp only [if_pos hχ]
    rw [Finset.sum_sub_distrib, hmain, ← Complex.ofReal_sum, hcont]
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib]
  · simp only [if_neg hχ, sub_zero]
    exact hmain

/-- One label box: the box bound, with the endpoint correction for the principal character. -/
lemma sum_Gk_le {C : ℝ} {K : ℕ} (hC : 0 < C) (hbox : BoxBound C K) {X d : ℕ} [NeZero d]
    (hX : 3 ≤ X) (hd : d ≤ X) (χ : DirichletCharacter ℂ d) (κ : ℕ × ℕ × ℕ × ℕ × ℕ) {m : ℕ}
    (hm1 : 1 ≤ m) (hmX : m ≤ X) :
    ∑ u ∈ Icc (X / 8) (3 * X), ‖Gk X χ κ m u‖ ^ 2 ≤
      (2 * C + 16 * 1200 ^ 2) * L X ^ K *
        (x X * m + (if χ = 1 then x X * (m : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ) else 0)) := by
  obtain ⟨hZ, hZx, hx⟩ := zR_facts hX
  have hx0 : 0 < x X := by linarith
  have hL : 1 ≤ L X := one_le_L (by omega)
  have hLK : 1 ≤ L X ^ K := one_le_pow₀ hL
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hZ' : (2 : ℝ) ≤ (sr2Z X dsTheta : ℝ) := hZ
  by_cases hχ : χ = 1
  · have h := hbox X d m χ (loK X κ) (hiK X κ) hX hd hm1 hmX (fun i => (loK_ok hX κ i).1)
      (fun _ i => (loK_ok hX κ i).2)
    simp only [if_pos hχ] at h ⊢
    set R : ℝ := x X * m + x X * (m : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ) with hR
    have hR0 : 0 ≤ R := by positivity
    have hsplit : ∀ u : ℕ, Gk X χ κ m u =
        ((∑ n ∈ Ioc u (u + m), dsBoxCount χ (loK X κ) (hiK X κ) n) -
          ((dsBoxCont (loK X κ) (hiK X κ) (u + m) -
            dsBoxCont (loK X κ) (hiK X κ) u : ℝ) : ℂ)) -
        ∑ n ∈ Ioc u (u + m),
          (dsBoxCount χ (loK X κ) (hiK X κ) n - ((cntIco X κ n : ℕ) : ℂ) * χ (n : ZMod d)) := by
      intro u
      unfold Gk
      rw [if_pos hχ, Finset.sum_sub_distrib]
      ring
    have hpt : ∀ u ∈ Icc (X / 8) (3 * X), ‖Gk X χ κ m u‖ ^ 2 ≤
        2 * ‖(∑ n ∈ Ioc u (u + m), dsBoxCount χ (loK X κ) (hiK X κ) n) -
          ((dsBoxCont (loK X κ) (hiK X κ) (u + m) -
            dsBoxCont (loK X κ) (hiK X κ) u : ℝ) : ℂ)‖ ^ 2 +
        2 * (1200 * ((m : ℝ) / zR X + 1)) ^ 2 := by
      intro u _
      rw [hsplit u]
      refine (sq_norm_sub_le _ _).trans ?_
      have hb := bad_window χ hX κ u m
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
    calc ∑ u ∈ Icc (X / 8) (3 * X), ‖Gk X χ κ m u‖ ^ 2
        ≤ ∑ u ∈ Icc (X / 8) (3 * X),
          (2 * ‖(∑ n ∈ Ioc u (u + m), dsBoxCount χ (loK X κ) (hiK X κ) n) -
            ((dsBoxCont (loK X κ) (hiK X κ) (u + m) -
              dsBoxCont (loK X κ) (hiK X κ) u : ℝ) : ℂ)‖ ^ 2 +
          2 * (1200 * ((m : ℝ) / zR X + 1)) ^ 2) := Finset.sum_le_sum hpt
      _ = 2 * (∑ u ∈ Icc (X / 8) (3 * X),
            ‖(∑ n ∈ Ioc u (u + m), dsBoxCount χ (loK X κ) (hiK X κ) n) -
              ((dsBoxCont (loK X κ) (hiK X κ) (u + m) -
                dsBoxCont (loK X κ) (hiK X κ) u : ℝ) : ℂ)‖ ^ 2) +
          ((Icc (X / 8) (3 * X)).card : ℝ) * (2 * (1200 * ((m : ℝ) / zR X + 1)) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (C * L X ^ K * R) + 4 * x X * (2 * (1200 ^ 2 * (2 * (m : ℝ) ^ 2 / zR X + 2 * m))) := by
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
  · have h := hbox X d m χ (loC X κ) (hiC X κ) hX hd hm1 hmX (loC_ok hX κ)
      (fun h => absurd h hχ)
    simp only [if_neg hχ, sub_zero, add_zero] at h ⊢
    have e : ∀ u : ℕ, Gk X χ κ m u =
        ∑ n ∈ Ioc u (u + m), dsBoxCount χ (loC X κ) (hiC X κ) n := by
      intro u
      unfold Gk
      rw [if_neg hχ, sub_zero]
      exact Finset.sum_congr rfl fun n _ => cnt_mul_chi χ X κ n
    simp only [e]
    refine h.trans ?_
    have hpos : 0 ≤ L X ^ K * (x X * m) := by positivity
    nlinarith

/-- The constant of `window_alpha`. -/
def CV (C : ℝ) : ℝ := (600 ^ 5) ^ 2 * 765 ^ 2 * (2 * C + 16 * 1200 ^ 2)

lemma CV_pos {C : ℝ} (hC : 0 < C) : 0 < CV C := by
  unfold CV
  positivity

/-- PLAN §2.6, Step 6, first half: the windows of `a_χ` satisfy the box bound. -/
theorem window_alpha {C : ℝ} {K : ℕ} (hC : 0 < C) (hbox : BoxBound C K) {τ : DSTable}
    (hτ : dsTableOK τ) {X d : ℕ} [NeZero d] (hX : 3 ≤ X) (hd : d ≤ X)
    (χ : DirichletCharacter ℂ d) {m : ℕ} (hm1 : 1 ≤ m) (hmX : m ≤ X) :
    ∑ u ∈ Icc (X / 8) (3 * X), ‖∑ n ∈ Ioc u (u + m), alphaChi τ X χ n‖ ^ 2 ≤
      CV C * L X ^ K *
        (x X * m + (if χ = 1 then x X * (m : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ) else 0)) := by
  set R : ℝ := x X * m + (if χ = 1 then x X * (m : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ) else 0) with hR
  have hK : (K5.card : ℝ) = 600 ^ 5 := by rw [card_K5]; norm_num
  have hpt : ∀ u ∈ Icc (X / 8) (3 * X), ‖∑ n ∈ Ioc u (u + m), alphaChi τ X χ n‖ ^ 2 ≤
      600 ^ 5 * ∑ κ ∈ K5, (765 * ‖Gk X χ κ m u‖) ^ 2 := by
    intro u hu
    have hum : u + m ≤ 4 * X := by
      have := (mem_Icc.mp hu).2
      omega
    rw [sum_alpha_eq τ hX χ hum]
    have h1 : ‖∑ κ ∈ K5, ((PsiK τ κ : ℝ) : ℂ) * Gk X χ κ m u‖ ≤
        ∑ κ ∈ K5, 765 * ‖Gk X χ κ m u‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun κ _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (PsiK_nonneg τ κ)]
      exact mul_le_mul_of_nonneg_right (PsiK_le hτ κ) (norm_nonneg _)
    exact ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans sq_sum_le_card_mul_sum_sq).trans_eq
      (by rw [hK])
  have hinner : ∀ κ ∈ K5, ∑ u ∈ Icc (X / 8) (3 * X), (765 * ‖Gk X χ κ m u‖) ^ 2 =
      765 ^ 2 * ∑ u ∈ Icc (X / 8) (3 * X), ‖Gk X χ κ m u‖ ^ 2 := by
    intro κ _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by ring
  calc ∑ u ∈ Icc (X / 8) (3 * X), ‖∑ n ∈ Ioc u (u + m), alphaChi τ X χ n‖ ^ 2
      ≤ ∑ u ∈ Icc (X / 8) (3 * X), 600 ^ 5 * ∑ κ ∈ K5, (765 * ‖Gk X χ κ m u‖) ^ 2 :=
        Finset.sum_le_sum hpt
    _ = 600 ^ 5 * 765 ^ 2 * ∑ κ ∈ K5, ∑ u ∈ Icc (X / 8) (3 * X), ‖Gk X χ κ m u‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl hinner, ← Finset.mul_sum]
        ring
    _ ≤ 600 ^ 5 * 765 ^ 2 * ∑ _κ ∈ K5, (2 * C + 16 * 1200 ^ 2) * L X ^ K * R := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Finset.sum_le_sum fun κ _ => sum_Gk_le hC hbox hX hd χ κ hm1 hmX
    _ = CV C * L X ^ K * R := by
        rw [Finset.sum_const, nsmul_eq_mul, hK]
        unfold CV
        ring

/-! ### Abel summation anchored at the right end of a window -/

lemma abel_end (w : ℕ → ℝ) (α : ℕ → ℂ) (j : ℕ) : ∀ a : ℕ,
    ∑ n ∈ Ioc a (a + j), ((w n : ℝ) : ℂ) * α n =
      ((w (a + 1) : ℝ) : ℂ) * ∑ n ∈ Ioc a (a + j), α n +
        ∑ m ∈ Ico 1 j, ((w (a + j - m + 1) - w (a + j - m) : ℝ) : ℂ) *
          ∑ n ∈ Ioc (a + j - m) (a + j), α n := by
  induction j with
  | zero =>
    intro a
    simp
  | succ j ih =>
    intro a
    have e : a + (j + 1) = a + 1 + j := by omega
    have hsplit : ∀ f : ℕ → ℂ, ∑ n ∈ Ioc a (a + 1 + j), f n =
        f (a + 1) + ∑ n ∈ Ioc (a + 1) (a + 1 + j), f n := by
      intro f
      rw [← Finset.sum_Ioc_consecutive f (Nat.le_succ a) (Nat.le_add_right (a + 1) j),
        Nat.Ioc_succ_singleton, Finset.sum_singleton]
    rw [e, hsplit, hsplit, ih (a + 1)]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · rw [Finset.sum_Ico_succ_top hj]
      have e2 : a + 1 + j - j = a + 1 := by omega
      rw [e2]
      push_cast
      ring

/-- One window: the square of the weighted sum against the unweighted sums of the sub-windows
with the same right end. -/
lemma window_sq_le (w : ℕ → ℝ) (α : ℕ → ℂ) (a j h : ℕ) (hj : j ≤ h) :
    ‖∑ n ∈ Ioc a (a + j), ((w n : ℝ) : ℂ) * α n‖ ^ 2 ≤
      2 * (w (a + 1) ^ 2 * ‖∑ n ∈ Ioc a (a + j), α n‖ ^ 2) +
        2 * (h : ℝ) * ∑ m ∈ Ico 1 j, (w (a + j - m + 1) - w (a + j - m)) ^ 2 *
          ‖∑ n ∈ Ioc (a + j - m) (a + j), α n‖ ^ 2 := by
  rw [abel_end]
  refine (sq_norm_add_le _ _).trans ?_
  have h1 : ‖((w (a + 1) : ℝ) : ℂ) * ∑ n ∈ Ioc a (a + j), α n‖ ^ 2 =
      w (a + 1) ^ 2 * ‖∑ n ∈ Ioc a (a + j), α n‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hterm : ∀ m : ℕ, ‖((w (a + j - m + 1) - w (a + j - m) : ℝ) : ℂ) *
      ∑ n ∈ Ioc (a + j - m) (a + j), α n‖ ^ 2 =
      (w (a + j - m + 1) - w (a + j - m)) ^ 2 * ‖∑ n ∈ Ioc (a + j - m) (a + j), α n‖ ^ 2 := by
    intro m
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hcard : ((Ico 1 j).card : ℝ) ≤ h := by
    rw [Nat.card_Ico]
    have : j - 1 ≤ h := by omega
    exact_mod_cast this
  have h2 : ‖∑ m ∈ Ico 1 j, ((w (a + j - m + 1) - w (a + j - m) : ℝ) : ℂ) *
      ∑ n ∈ Ioc (a + j - m) (a + j), α n‖ ^ 2 ≤
      (h : ℝ) * ∑ m ∈ Ico 1 j, (w (a + j - m + 1) - w (a + j - m)) ^ 2 *
        ‖∑ n ∈ Ioc (a + j - m) (a + j), α n‖ ^ 2 := by
    calc _ ≤ (∑ m ∈ Ico 1 j, ‖((w (a + j - m + 1) - w (a + j - m) : ℝ) : ℂ) *
          ∑ n ∈ Ioc (a + j - m) (a + j), α n‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ ((Ico 1 j).card : ℝ) * ∑ m ∈ Ico 1 j, ‖((w (a + j - m + 1) - w (a + j - m) : ℝ) : ℂ) *
          ∑ n ∈ Ioc (a + j - m) (a + j), α n‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ (h : ℝ) * ∑ m ∈ Ico 1 j, ‖((w (a + j - m + 1) - w (a + j - m) : ℝ) : ℂ) *
          ∑ n ∈ Ioc (a + j - m) (a + j), α n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun m _ => sq_nonneg _)
      _ = _ := by rw [Finset.sum_congr rfl fun m _ => hterm m]
  rw [h1]
  linarith

lemma shift_sum (N m : ℕ) (U : Finset ℕ) (G : ℕ → ℝ) (hG : ∀ u, 0 ≤ G u) :
    ∑ s ∈ range N, (if m ≤ s ∧ s - m ∈ U then G (s - m) else 0) ≤ ∑ u ∈ U, G u := by
  rw [← Finset.sum_filter]
  have himg : ∑ s ∈ (range N).filter (fun s => m ≤ s ∧ s - m ∈ U), G (s - m) =
      ∑ u ∈ ((range N).filter (fun s => m ≤ s ∧ s - m ∈ U)).image (fun s => s - m), G u := by
    rw [Finset.sum_image]
    intro s hs s' hs' he
    have h1 := (mem_filter.mp hs).2.1
    have h2 := (mem_filter.mp hs').2.1
    simp only at he
    omega
  rw [himg]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ => hG u)
  intro u hu
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hu
  exact (mem_filter.mp hs).2.2

/-- PLAN §2.6, Step 6, second half, for an arbitrary weight that is bounded by `1`, `c`-Lipschitz
and supported in `(X/8, X]`: all clipped windows of `w · α` against the windows of `α` with left
end in `[X/8, 3X]`. -/
theorem window_weighted (w : ℕ → ℝ) (α : ℕ → ℂ) {X h : ℕ} (hX : 16 ≤ X) (hhX : h ≤ X)
    {c : ℝ} (hw1 : ∀ n, |w n| ≤ 1) (hlip : ∀ n, |w (n + 1) - w n| ≤ c)
    (hsupp : ∀ n, w n ≠ 0 → X / 8 < n ∧ n ≤ X) :
    ∑ s ∈ range (h + 2 * X), ‖∑ n ∈ cWin (2 * X) h s, ((w n : ℝ) : ℂ) * α n‖ ^ 2 ≤
      2 * (∑ u ∈ Icc (X / 8) (3 * X), ‖∑ n ∈ Ioc u (u + h), α n‖ ^ 2) +
        2 * (h : ℝ) * (c ^ 2 * ∑ m ∈ Ico 1 h, ∑ u ∈ Icc (X / 8) (3 * X),
          ‖∑ n ∈ Ioc u (u + m), α n‖ ^ 2) := by
  set U := Icc (X / 8) (3 * X) with hU
  set G : ℕ → ℕ → ℝ := fun m u => ‖∑ n ∈ Ioc u (u + m), α n‖ ^ 2 with hG
  have hG0 : ∀ m u, 0 ≤ G m u := fun m u => sq_nonneg _
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hlip 0)
  have hpt : ∀ s ∈ range (h + 2 * X),
      ‖∑ n ∈ cWin (2 * X) h s, ((w n : ℝ) : ℂ) * α n‖ ^ 2 ≤
        2 * (if h ≤ s ∧ s - h ∈ U then G h (s - h) else 0) +
          2 * (h : ℝ) * ∑ m ∈ Ico 1 h, c ^ 2 * (if m ≤ s ∧ s - m ∈ U then G m (s - m) else 0) := by
    intro s _
    obtain ⟨a, ha⟩ : ∃ a, a = min (2 * X) (s - h) := ⟨_, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j, j = min (2 * X) s - a := ⟨_, rfl⟩
    have hjh : j ≤ h := by omega
    have hwin : cWin (2 * X) h s = Ioc a (a + j) := by
      unfold cWin
      rw [← ha]
      congr 1
      omega
    rw [hwin]
    refine (window_sq_le w α a j h hjh).trans ?_
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      by_cases hw0 : w (a + 1) = 0
      · rw [hw0]
        have : (0 : ℝ) ^ 2 * ‖∑ n ∈ Ioc a (a + j), α n‖ ^ 2 = 0 := by ring
        rw [this]
        split_ifs
        · exact hG0 _ _
        · exact le_rfl
      · obtain ⟨h1, h2⟩ := hsupp _ hw0
        have hfacts : h ≤ s ∧ s - h = a ∧ j = h ∧ X / 8 ≤ a ∧ a ≤ 3 * X := by omega
        obtain ⟨f1, f2, f3, f4, f5⟩ := hfacts
        rw [if_pos ⟨f1, by rw [f2, hU]; exact mem_Icc.mpr ⟨f4, f5⟩⟩, f2, hG, f3]
        have hw2 : w (a + 1) ^ 2 ≤ 1 := by
          have := hw1 (a + 1)
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) this
        exact mul_le_of_le_one_left (sq_nonneg _) hw2
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hterm : ∀ m ∈ Ico 1 j, (w (a + j - m + 1) - w (a + j - m)) ^ 2 *
          ‖∑ n ∈ Ioc (a + j - m) (a + j), α n‖ ^ 2 ≤
          c ^ 2 * (if m ≤ s ∧ s - m ∈ U then G m (s - m) else 0) := by
        intro m hm
        obtain ⟨hm1, hm2⟩ := mem_Ico.mp hm
        by_cases hΔ : w (a + j - m + 1) - w (a + j - m) = 0
        · rw [hΔ]
          have : (0 : ℝ) ^ 2 * ‖∑ n ∈ Ioc (a + j - m) (a + j), α n‖ ^ 2 = 0 := by ring
          rw [this]
          apply mul_nonneg (sq_nonneg _)
          split_ifs
          · exact hG0 _ _
          · exact le_rfl
        · have hu : X / 8 ≤ a + j - m ∧ a + j - m ≤ X := by
            by_cases h1 : w (a + j - m + 1) = 0
            · have h2 : w (a + j - m) ≠ 0 := by
                intro h2
                apply hΔ
                rw [h1, h2, sub_zero]
              have := hsupp _ h2
              omega
            · have := hsupp _ h1
              omega
          have hfacts : m ≤ s ∧ s - m = a + j - m ∧ a + j - m + m = a + j ∧ a + j - m ≤ 3 * X := by
            omega
          obtain ⟨f1, f2, f3, f4⟩ := hfacts
          rw [if_pos ⟨f1, by rw [f2, hU]; exact mem_Icc.mpr ⟨hu.1, f4⟩⟩, f2, hG]
          simp only
          rw [f3]
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          have := hlip (a + j - m)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
      calc ∑ m ∈ Ico 1 j, (w (a + j - m + 1) - w (a + j - m)) ^ 2 *
            ‖∑ n ∈ Ioc (a + j - m) (a + j), α n‖ ^ 2
          ≤ ∑ m ∈ Ico 1 j, c ^ 2 * (if m ≤ s ∧ s - m ∈ U then G m (s - m) else 0) :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ m ∈ Ico 1 h, c ^ 2 * (if m ≤ s ∧ s - m ∈ U then G m (s - m) else 0) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl hjh)
            intro m _ _
            apply mul_nonneg (sq_nonneg _)
            split_ifs
            · exact hG0 _ _
            · exact le_rfl
  calc ∑ s ∈ range (h + 2 * X), ‖∑ n ∈ cWin (2 * X) h s, ((w n : ℝ) : ℂ) * α n‖ ^ 2
      ≤ ∑ s ∈ range (h + 2 * X), (2 * (if h ≤ s ∧ s - h ∈ U then G h (s - h) else 0) +
          2 * (h : ℝ) * ∑ m ∈ Ico 1 h, c ^ 2 *
            (if m ≤ s ∧ s - m ∈ U then G m (s - m) else 0)) := Finset.sum_le_sum hpt
    _ = 2 * (∑ s ∈ range (h + 2 * X), (if h ≤ s ∧ s - h ∈ U then G h (s - h) else 0)) +
          2 * (h : ℝ) * (c ^ 2 * ∑ m ∈ Ico 1 h, ∑ s ∈ range (h + 2 * X),
            (if m ≤ s ∧ s - m ∈ U then G m (s - m) else 0)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
        congr 2
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]
    _ ≤ 2 * (∑ u ∈ U, G h u) + 2 * (h : ℝ) * (c ^ 2 * ∑ m ∈ Ico 1 h, ∑ u ∈ U, G m u) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (shift_sum _ h U (G h) (hG0 h)) (by norm_num)
        · apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          exact Finset.sum_le_sum fun m _ => shift_sum _ m U (G m) (hG0 m)

/-! ### The trapezoid -/

lemma dsRw_lip (X : ℕ) (hx : 0 < x X) (t t' : ℝ) :
    |dsRw X t - dsRw X t'| ≤ 1024 / x X * |t - t'| := by
  have hd : 0 < x X / 1024 := by positivity
  unfold dsRw
  have ha : |(t - (x X / 4 - x X / 1024)) / (x X / 1024) -
      (t' - (x X / 4 - x X / 1024)) / (x X / 1024)| = 1024 / x X * |t - t'| := by
    rw [← sub_div, abs_div, abs_of_pos hd]; field_simp; ring_nf
  have hb : |(x X / 2 + x X / 1024 - t) / (x X / 1024) -
      (x X / 2 + x X / 1024 - t') / (x X / 1024)| = 1024 / x X * |t - t'| := by
    rw [← sub_div, abs_div, abs_of_pos hd, abs_sub_comm]; field_simp; ring_nf
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (by positivity) ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (by positivity) ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [ha, hb, max_self]

lemma dsRw_nat_support {X : ℕ} (hX : 16 ≤ X) {n : ℕ} (h : dsRw X n ≠ 0) :
    X / 8 < n ∧ n ≤ X := by
  obtain ⟨h1, h2⟩ := DsM1.dsRw_support (by omega) h
  have hx : (16 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  constructor
  · by_contra hle
    have : n ≤ X / 8 := not_lt.mp hle
    have h8 : (n : ℝ) * 8 ≤ x X := by
      have : n * 8 ≤ X := by omega
      unfold x
      exact_mod_cast this
    linarith
  · by_contra hle
    have : X + 1 ≤ n := by omega
    have h8 : x X + 1 ≤ (n : ℝ) := by
      unfold x
      exact_mod_cast this
    linarith

/-- The constant of `char_window`. -/
def CW (C : ℝ) : ℝ := (2 + 2 * 1024 ^ 2) * CV C

lemma CW_pos {C : ℝ} (hC : 0 < C) : 0 < CW C := by
  unfold CW
  have := CV_pos hC
  positivity

/-- `R'(n) χ(n) - δ_χ ρ(n)` is `(log x / 120) · w_X(n) · a_χ(n)`. -/
lemma twisted_eq (τ : DSTable) (X : ℕ) {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (n : ℕ) :
    ((dsR τ X n : ℝ) : ℂ) * χ (n : ZMod d) - (if χ = 1 then ((dsRho τ X n : ℝ) : ℂ) else 0) =
      ((Real.log (x X) / 120 : ℝ) : ℂ) * (((dsRw X n : ℝ) : ℂ) * alphaChi τ X χ n) := by
  unfold alphaChi dsR dsRho
  by_cases hχ : χ = 1
  · simp only [if_pos hχ]
    push_cast
    ring
  · simp only [if_neg hχ, sub_zero]
    push_cast
    ring

/-- PLAN §2.6, Step 6: all clipped windows of `R' χ - δ_χ ρ`. -/
theorem char_window {C : ℝ} {K : ℕ} (hC : 0 < C) (hbox : BoxBound C K) {τ : DSTable}
    (hτ : dsTableOK τ) {X d h : ℕ} [NeZero d] (hX : 16 ≤ X) (hd : d ≤ X)
    (χ : DirichletCharacter ℂ d) (hh1 : 1 ≤ h) (hhX : h ≤ X) :
    ∑ s ∈ range (h + Y X), ‖∑ n ∈ cWin (Y X) h s,
        (((dsR τ X n : ℝ) : ℂ) * χ (n : ZMod d) -
          (if χ = 1 then ((dsRho τ X n : ℝ) : ℂ) else 0))‖ ^ 2 ≤
      CW C * L X ^ (K + 2) *
        (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ) else 0)) := by
  obtain ⟨hZ, hZx, hx⟩ := zR_facts (show 3 ≤ X by omega)
  have hx0 : 0 < x X := by linarith
  have hL : 1 ≤ L X := one_le_L (by omega)
  have hZ' : (2 : ℝ) ≤ (sr2Z X dsTheta : ℝ) := hZ
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh1
  have hhx : (h : ℝ) ≤ x X := by unfold x; exact_mod_cast hhX
  set ℓ : ℝ := Real.log (x X) / 120 with hℓ
  have hlog0 : 0 ≤ Real.log (x X) := Real.log_nonneg hx.le
  have hℓL : ℓ ^ 2 ≤ L X ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    have : Real.log (x X) ≤ Real.log (2 * x X) := Real.log_le_log hx0 (by linarith)
    unfold L
    rw [hℓ]
    linarith
  set R : ℕ → ℝ := fun m =>
    x X * m + (if χ = 1 then x X * (m : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ) else 0) with hR
  have hR0 : ∀ m, 0 ≤ R m := by
    intro m
    rw [hR]
    simp only
    split_ifs <;> positivity
  have hRmono : ∀ m, m ≤ h → R m ≤ R h := by
    intro m hm
    have hmr : (m : ℝ) ≤ h := by exact_mod_cast hm
    rw [hR]
    simp only
    have h1 : x X * (m : ℝ) ≤ x X * h := mul_le_mul_of_nonneg_left hmr hx0.le
    split_ifs
    · have h2 : x X * (m : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ) ≤
          x X * (h : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ) := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        apply mul_le_mul_of_nonneg_left _ hx0.le
        exact pow_le_pow_left₀ (Nat.cast_nonneg m) hmr 2
      linarith
    · linarith
  have hV : ∀ m, 1 ≤ m → m ≤ h → ∑ u ∈ Icc (X / 8) (3 * X),
      ‖∑ n ∈ Ioc u (u + m), alphaChi τ X χ n‖ ^ 2 ≤ CV C * L X ^ K * R h := by
    intro m hm1 hmh
    refine (window_alpha hC hbox hτ (by omega) hd χ hm1 (hmh.trans hhX)).trans ?_
    exact mul_le_mul_of_nonneg_left (hRmono m hmh)
      (mul_nonneg (CV_pos hC).le (pow_nonneg (by linarith) K))
  have hB0 : 0 ≤ CV C * L X ^ K * R h :=
    mul_nonneg (mul_nonneg (CV_pos hC).le (pow_nonneg (by linarith) K)) (hR0 h)
  have hweighted := window_weighted (fun n => dsRw X n) (alphaChi τ X χ) hX hhX
    (c := 1024 / x X)
    (fun n => by
      rw [abs_of_nonneg (DsM1.dsRw_nonneg X n)]
      exact DsM1.dsRw_le_one X n)
    (fun n => by
      have := dsRw_lip X hx0 ((n + 1 : ℕ) : ℝ) (n : ℝ)
      have e : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
      rw [e, abs_one, mul_one] at this
      exact this)
    (fun n hn => dsRw_nat_support hX hn)
  have hsum : ∑ m ∈ Ico 1 h, ∑ u ∈ Icc (X / 8) (3 * X),
      ‖∑ n ∈ Ioc u (u + m), alphaChi τ X χ n‖ ^ 2 ≤ (h : ℝ) * (CV C * L X ^ K * R h) := by
    calc _ ≤ ∑ _m ∈ Ico 1 h, CV C * L X ^ K * R h :=
          Finset.sum_le_sum fun m hm => hV m (mem_Ico.mp hm).1 (mem_Ico.mp hm).2.le
      _ = ((Ico 1 h).card : ℝ) * (CV C * L X ^ K * R h) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (h : ℝ) * (CV C * L X ^ K * R h) := by
          apply mul_le_mul_of_nonneg_right _ hB0
          rw [Nat.card_Ico]
          have : h - 1 ≤ h := Nat.sub_le h 1
          exact_mod_cast this
  have hY : Y X = 2 * X := rfl
  rw [hY]
  have hrew : ∀ s : ℕ, ‖∑ n ∈ cWin (2 * X) h s,
      (((dsR τ X n : ℝ) : ℂ) * χ (n : ZMod d) -
        (if χ = 1 then ((dsRho τ X n : ℝ) : ℂ) else 0))‖ ^ 2 =
      ℓ ^ 2 * ‖∑ n ∈ cWin (2 * X) h s, ((dsRw X n : ℝ) : ℂ) * alphaChi τ X χ n‖ ^ 2 := by
    intro s
    rw [Finset.sum_congr rfl fun n _ => twisted_eq τ X χ n, ← Finset.mul_sum, norm_mul, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_congr rfl fun s _ => hrew s, ← Finset.mul_sum]
  have hc2 : (h : ℝ) * ((1024 / x X) ^ 2 * ((h : ℝ) * (CV C * L X ^ K * R h))) ≤
      1024 ^ 2 * (CV C * L X ^ K * R h) := by
    have hratio : (h : ℝ) / x X ≤ 1 := by rw [div_le_one hx0]; exact hhx
    have hratio0 : 0 ≤ (h : ℝ) / x X := by positivity
    have e : (h : ℝ) * ((1024 / x X) ^ 2 * ((h : ℝ) * (CV C * L X ^ K * R h))) =
        1024 ^ 2 * ((h : ℝ) / x X) ^ 2 * (CV C * L X ^ K * R h) := by
      field_simp
    rw [e]
    apply mul_le_mul_of_nonneg_right _ hB0
    have : ((h : ℝ) / x X) ^ 2 ≤ 1 := pow_le_one₀ hratio0 hratio
    nlinarith
  calc ℓ ^ 2 * ∑ s ∈ range (h + 2 * X),
        ‖∑ n ∈ cWin (2 * X) h s, ((dsRw X n : ℝ) : ℂ) * alphaChi τ X χ n‖ ^ 2
      ≤ L X ^ 2 * (2 * (CV C * L X ^ K * R h) +
          2 * ((h : ℝ) * ((1024 / x X) ^ 2 * ((h : ℝ) * (CV C * L X ^ K * R h))))) := by
        apply mul_le_mul hℓL _ (Finset.sum_nonneg fun s _ => sq_nonneg _) (by positivity)
        refine hweighted.trans ?_
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (hV h hh1 le_rfl) (by norm_num)
        · rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ ≤ L X ^ 2 * (2 * (CV C * L X ^ K * R h) + 2 * (1024 ^ 2 * (CV C * L X ^ K * R h))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ = CW C * L X ^ (K + 2) * R h := by
        unfold CW
        ring

end

end Goldbach.DsV
