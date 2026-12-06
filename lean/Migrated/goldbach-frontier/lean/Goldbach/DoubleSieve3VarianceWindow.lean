import Goldbach.DoubleSieve3VarianceAtoms2
import Goldbach.DoubleSieve3VarianceWindowGen

/-! # Double sieve 3 · V2: window variance of the twisted parts `R₅`, `R₂` (Step 6)

For each part, `a_χ(n) = Ord(n) χ(n) - δ_χ (Cont n - Cont (n-1))` is the `Psi`-combination of the
window errors of the label boxes (`sum_alpha_eq5/2`); each label box satisfies the box bound
(`sum_G_le` with `ds3_box_window5/2`), Cauchy–Schwarz over the labels (`window_labels`) gives
`window_alpha5/2`, and `char_window_gen` removes the trapezoid (`char_window5/2`).
The two-fold decomposition needs `Z ≥ 5` (`five_le_Z`: `X ≥ 4^8`). -/

namespace Goldbach.Ds3V

open Finset
open scoped Classical

noncomputable section

attribute [local irreducible] K5

/-- The statement inside `ds3_box_window5` for given constants. -/
def BoxBound5 (C : ℝ) (K : ℕ) : Prop :=
  ∀ (X d h : ℕ) [NeZero d]
    (χ : DirichletCharacter ℂ d) (lo hi : Fin 5 → ℝ), 3 ≤ X → d ≤ X → 1 ≤ h → h ≤ X →
    (∀ i, (sr2Z X ds3Theta : ℝ) ≤ lo i + 1 ∧ lo i ≤ hi i ∧ hi i ≤ x X) →
    (χ = 1 → ∀ i, 2 ≤ lo i) →
    (∑ s ∈ Icc (X / 8) (3 * X),
      ‖(∑ n ∈ Ioc s (s + h), dsBoxCount χ lo hi n) -
        (if χ = 1 then ((dsBoxCont lo hi (s + h) - dsBoxCont lo hi s : ℝ) : ℂ) else 0)‖ ^ 2) ≤
      C * L X ^ K * (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ) else 0))

/-- The statement inside `ds3_box_window2` for given constants. -/
def BoxBound2 (C : ℝ) (K : ℕ) : Prop :=
  ∀ (X d h : ℕ) [NeZero d]
    (χ : DirichletCharacter ℂ d) (lo hi : Fin 2 → ℝ), 3 ≤ X → d ≤ X → 1 ≤ h → h ≤ X →
    (∀ i, (sr2Z X ds3Theta : ℝ) ≤ lo i + 1 ∧ lo i ≤ hi i ∧ hi i ≤ x X) →
    (χ = 1 → ∀ i, 2 ≤ lo i) →
    (∑ s ∈ Icc (X / 8) (3 * X),
      ‖(∑ n ∈ Ioc s (s + h), ds3BoxCount2 χ lo hi n) -
        (if χ = 1 then ((ds3BoxCont2 lo hi (s + h) - ds3BoxCont2 lo hi s : ℝ) : ℂ) else 0)‖ ^ 2) ≤
      C * L X ^ K * (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ) else 0))

lemma log_div_le_L {X : ℕ} (hX : 1 ≤ X) {c : ℝ} (hc : 1 ≤ c) : Real.log (x X) / c ≤ L X := by
  have hx : (1 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  have h0 : 0 ≤ Real.log (x X) := Real.log_nonneg hx
  have h1 : Real.log (x X) / c ≤ Real.log (x X) := div_le_self h0 hc
  have h2 : Real.log (x X) ≤ Real.log (2 * x X) := Real.log_le_log (by linarith) (by linarith)
  unfold L
  linarith

lemma log_div_nonneg (X : ℕ) {c : ℝ} (hc : 0 ≤ c) : 0 ≤ Real.log (x X) / c :=
  div_nonneg (Real.log_natCast_nonneg X) hc

/-! ### Five factors -/

/-- Twisted and centred coefficient of `R₅`, before the trapezoid. -/
def alphaChi5 (τ : DSTable) (X : ℕ) {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (n : ℕ) : ℂ :=
  ((ds3Ord5 τ X n : ℝ) : ℂ) * χ (n : ZMod d) -
    (if χ = 1 then ((ds3Cont5 τ X n - ds3Cont5 τ X ((n : ℝ) - 1) : ℝ) : ℂ) else 0)

/-- The window error of one five-fold label box. -/
def G5 (X : ℕ) {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (κ : ℕ × ℕ × ℕ × ℕ × ℕ)
    (m u : ℕ) : ℂ :=
  (∑ n ∈ Ioc u (u + m), ((cnt5 X κ n : ℕ) : ℂ) * χ (n : ZMod d)) -
    (if χ = 1 then ((dsBoxCont (loK5 X κ) (hiK5 X κ) (u + m) -
      dsBoxCont (loK5 X κ) (hiK5 X κ) u : ℝ) : ℂ) else 0)

lemma sum_alpha_eq5 (τ : DSTable) {X : ℕ} (hX : 3 ≤ X) {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) {u m : ℕ} (hum : u + m ≤ 4 * X) :
    ∑ n ∈ Ioc u (u + m), alphaChi5 τ X χ n =
      ∑ κ ∈ K5, ((PsiK5 τ κ : ℝ) : ℂ) * G5 X χ κ m u := by
  have hord : ∀ n ∈ Ioc u (u + m), ((ds3Ord5 τ X n : ℝ) : ℂ) * χ (n : ZMod d) =
      ∑ κ ∈ K5, ((PsiK5 τ κ : ℝ) : ℂ) * (((cnt5 X κ n : ℕ) : ℂ) * χ (n : ZMod d)) := by
    intro n hn
    have hn4 : n ≤ 4 * X := (mem_Ioc.mp hn).2.trans hum
    rw [ds3Ord5_eq_sum τ hX hn4]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun κ _ => by ring
  have hcont : ∑ n ∈ Ioc u (u + m), (ds3Cont5 τ X n - ds3Cont5 τ X ((n : ℝ) - 1)) =
      ∑ κ ∈ K5, PsiK5 τ κ * (dsBoxCont (loK5 X κ) (hiK5 X κ) ((u : ℝ) + m) -
        dsBoxCont (loK5 X κ) (hiK5 X κ) u) := by
    rw [DsV.telescope (ds3Cont5 τ X) u m, ds3Cont5_eq_sum τ hX, ds3Cont5_eq_sum τ hX,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun κ _ => by ring
  have hmain : ∑ n ∈ Ioc u (u + m), ((ds3Ord5 τ X n : ℝ) : ℂ) * χ (n : ZMod d) =
      ∑ κ ∈ K5, ((PsiK5 τ κ : ℝ) : ℂ) *
        ∑ n ∈ Ioc u (u + m), ((cnt5 X κ n : ℕ) : ℂ) * χ (n : ZMod d) := by
    rw [Finset.sum_congr rfl hord, Finset.sum_comm]
    exact Finset.sum_congr rfl fun κ _ => by rw [Finset.mul_sum]
  unfold alphaChi5 G5
  by_cases hχ : χ = 1
  · simp only [if_pos hχ]
    rw [Finset.sum_sub_distrib, hmain, ← Complex.ofReal_sum, hcont]
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib]
  · simp only [if_neg hχ, sub_zero]
    exact hmain

/-- The constant of `window_alpha5`. -/
def CV5 (C : ℝ) : ℝ := (1048 ^ 5) ^ 2 * 1436 ^ 2 * (2 * C + 16 * 1200 ^ 2)

lemma CV5_pos {C : ℝ} (hC : 0 < C) : 0 < CV5 C := by
  unfold CV5
  positivity

/-- Step 6, first half, for `R₅`. -/
theorem window_alpha5 {C : ℝ} {K : ℕ} (hC : 0 < C) (hbox : BoxBound5 C K) {τ : DSTable}
    (hτ : ds3TableOK τ) {X d : ℕ} [NeZero d] (hX : 3 ≤ X) (hd : d ≤ X)
    (χ : DirichletCharacter ℂ d) {m : ℕ} (hm1 : 1 ≤ m) (hmX : m ≤ X) :
    ∑ u ∈ Icc (X / 8) (3 * X), ‖∑ n ∈ Ioc u (u + m), alphaChi5 τ X χ n‖ ^ 2 ≤
      CV5 C * L X ^ K *
        (x X * m + (if χ = 1 then x X * (m : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ) else 0)) := by
  have h := window_labels K5 (PsiK5 τ) (B := 1436)
    (fun κ _ => by rw [abs_of_nonneg (PsiK5_nonneg τ κ)]; exact PsiK5_le hτ κ)
    (fun κ u => G5 X χ κ m u) (fun u => ∑ n ∈ Ioc u (u + m), alphaChi5 τ X χ n)
    (Icc (X / 8) (3 * X))
    (fun u hu => sum_alpha_eq5 τ hX χ (by have := (mem_Icc.mp hu).2; omega))
    (V := (2 * C + 16 * 1200 ^ 2) * L X ^ K *
      (x X * m + (if χ = 1 then x X * (m : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ) else 0)))
    (fun κ _ => sum_G_le (fun lo hi n => dsBoxCount χ lo hi n) dsBoxCont hC hX χ hm1
      (fun lo hi h1 h2 => hbox X d m χ lo hi hX hd hm1 hmX h1 h2)
      (loK5 X κ) (hiK5 X κ) (loC5 X κ) (hiC5 X κ) (cnt5 X κ) (loK5_ok hX κ) (loC5_ok hX κ)
      (fun n => cnt5_mul_chi χ X κ n) (fun u => bad_window5 χ hX κ u m))
  refine h.trans_eq ?_
  rw [card_K5]
  unfold CV5
  push_cast
  ring

/-- `R₅(n) χ(n) - δ_χ ρ₅(n)` is `(log x / 120) · w_X(n) · a_χ(n)`. -/
lemma twisted_eq5 (τ : DSTable) (X : ℕ) {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (n : ℕ) :
    ((ds3R5 τ X n : ℝ) : ℂ) * χ (n : ZMod d) - (if χ = 1 then ((ds3Rho5 τ X n : ℝ) : ℂ) else 0) =
      ((Real.log (x X) / 120 : ℝ) : ℂ) * (((dsRw X n : ℝ) : ℂ) * alphaChi5 τ X χ n) := by
  unfold alphaChi5 ds3R5 ds3Rho5
  by_cases hχ : χ = 1
  · simp only [if_pos hχ]
    push_cast
    ring
  · simp only [if_neg hχ, sub_zero]
    push_cast
    ring

/-- Step 6, for `R₅`: all clipped windows of `R₅ χ − δ_χ ρ₅`. -/
theorem char_window5 {C : ℝ} {K : ℕ} (hC : 0 < C) (hbox : BoxBound5 C K) {τ : DSTable}
    (hτ : ds3TableOK τ) {X d h : ℕ} [NeZero d] (hX : 16 ≤ X) (hd : d ≤ X)
    (χ : DirichletCharacter ℂ d) (hh1 : 1 ≤ h) (hhX : h ≤ X) :
    ∑ s ∈ range (h + Y X), ‖∑ n ∈ DsV.cWin (Y X) h s,
        (((ds3R5 τ X n : ℝ) : ℂ) * χ (n : ZMod d) -
          (if χ = 1 then ((ds3Rho5 τ X n : ℝ) : ℂ) else 0))‖ ^ 2 ≤
      (2 + 2 * 1024 ^ 2) * CV5 C * L X ^ (K + 2) *
        (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ) else 0)) :=
  char_window_gen hX χ hh1 hhX (ds3R5 τ X) (ds3Rho5 τ X) (alphaChi5 τ X χ)
    (log_div_nonneg X (by norm_num)) (log_div_le_L (by omega) (by norm_num))
    (twisted_eq5 τ X χ) (CV5_pos hC).le
    (fun m hm1 hmh => window_alpha5 hC hbox hτ (by omega) hd χ hm1 (hmh.trans hhX))

/-! ### Two factors -/

/-- Twisted and centred coefficient of `R₂`, before the trapezoid. -/
def alphaChi2 (τ : DSTable) (X : ℕ) {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (n : ℕ) : ℂ :=
  ((ds3Ord2 τ X n : ℝ) : ℂ) * χ (n : ZMod d) -
    (if χ = 1 then ((ds3Cont2 τ X n - ds3Cont2 τ X ((n : ℝ) - 1) : ℝ) : ℂ) else 0)

/-- The window error of one two-fold label box. -/
def G2 (X : ℕ) {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (κ : ℕ × ℕ) (m u : ℕ) : ℂ :=
  (∑ n ∈ Ioc u (u + m), ((cnt2 X κ n : ℕ) : ℂ) * χ (n : ZMod d)) -
    (if χ = 1 then ((ds3BoxCont2 (loK2 X κ) (hiK2 X κ) (u + m) -
      ds3BoxCont2 (loK2 X κ) (hiK2 X κ) u : ℝ) : ℂ) else 0)

lemma sum_alpha_eq2 (τ : DSTable) {X : ℕ} (hX : 3 ≤ X) (hZ5 : 5 ≤ sr2Z X ds3Theta) {d : ℕ}
    [NeZero d] (χ : DirichletCharacter ℂ d) {u m : ℕ} (hum : u + m ≤ 4 * X) :
    ∑ n ∈ Ioc u (u + m), alphaChi2 τ X χ n =
      ∑ κ ∈ K2, ((PsiK2 τ κ : ℝ) : ℂ) * G2 X χ κ m u := by
  have hord : ∀ n ∈ Ioc u (u + m), ((ds3Ord2 τ X n : ℝ) : ℂ) * χ (n : ZMod d) =
      ∑ κ ∈ K2, ((PsiK2 τ κ : ℝ) : ℂ) * (((cnt2 X κ n : ℕ) : ℂ) * χ (n : ZMod d)) := by
    intro n hn
    have hn4 : n ≤ 4 * X := (mem_Ioc.mp hn).2.trans hum
    rw [ds3Ord2_eq_sum τ hX hZ5 hn4]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun κ _ => by ring
  have hcont : ∑ n ∈ Ioc u (u + m), (ds3Cont2 τ X n - ds3Cont2 τ X ((n : ℝ) - 1)) =
      ∑ κ ∈ K2, PsiK2 τ κ * (ds3BoxCont2 (loK2 X κ) (hiK2 X κ) ((u : ℝ) + m) -
        ds3BoxCont2 (loK2 X κ) (hiK2 X κ) u) := by
    rw [DsV.telescope (ds3Cont2 τ X) u m, ds3Cont2_eq_sum τ hX, ds3Cont2_eq_sum τ hX,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun κ _ => by ring
  have hmain : ∑ n ∈ Ioc u (u + m), ((ds3Ord2 τ X n : ℝ) : ℂ) * χ (n : ZMod d) =
      ∑ κ ∈ K2, ((PsiK2 τ κ : ℝ) : ℂ) *
        ∑ n ∈ Ioc u (u + m), ((cnt2 X κ n : ℕ) : ℂ) * χ (n : ZMod d) := by
    rw [Finset.sum_congr rfl hord, Finset.sum_comm]
    exact Finset.sum_congr rfl fun κ _ => by rw [Finset.mul_sum]
  unfold alphaChi2 G2
  by_cases hχ : χ = 1
  · simp only [if_pos hχ]
    rw [Finset.sum_sub_distrib, hmain, ← Complex.ofReal_sum, hcont]
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib]
  · simp only [if_neg hχ, sub_zero]
    exact hmain

/-- The constant of `window_alpha2`. -/
def CV2 (C : ℝ) : ℝ := (1048 ^ 2) ^ 2 * 1436 ^ 2 * (2 * C + 16 * 1200 ^ 2)

lemma CV2_pos {C : ℝ} (hC : 0 < C) : 0 < CV2 C := by
  unfold CV2
  positivity

/-- Step 6, first half, for `R₂` (`Z ≥ 5`). -/
theorem window_alpha2 {C : ℝ} {K : ℕ} (hC : 0 < C) (hbox : BoxBound2 C K) {τ : DSTable}
    (hτ : ds3TableOK τ) {X d : ℕ} [NeZero d] (hX : 3 ≤ X) (hZ5 : 5 ≤ sr2Z X ds3Theta)
    (hd : d ≤ X) (χ : DirichletCharacter ℂ d) {m : ℕ} (hm1 : 1 ≤ m) (hmX : m ≤ X) :
    ∑ u ∈ Icc (X / 8) (3 * X), ‖∑ n ∈ Ioc u (u + m), alphaChi2 τ X χ n‖ ^ 2 ≤
      CV2 C * L X ^ K *
        (x X * m + (if χ = 1 then x X * (m : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ) else 0)) := by
  have h := window_labels K2 (PsiK2 τ) (B := 1436)
    (fun κ _ => by rw [abs_of_nonneg (PsiK2_nonneg τ κ)]; exact PsiK2_le hτ κ)
    (fun κ u => G2 X χ κ m u) (fun u => ∑ n ∈ Ioc u (u + m), alphaChi2 τ X χ n)
    (Icc (X / 8) (3 * X))
    (fun u hu => sum_alpha_eq2 τ hX hZ5 χ (by have := (mem_Icc.mp hu).2; omega))
    (V := (2 * C + 16 * 1200 ^ 2) * L X ^ K *
      (x X * m + (if χ = 1 then x X * (m : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ) else 0)))
    (fun κ _ => sum_G_le (fun lo hi n => ds3BoxCount2 χ lo hi n) ds3BoxCont2 hC hX χ hm1
      (fun lo hi h1 h2 => hbox X d m χ lo hi hX hd hm1 hmX h1 h2)
      (loK2 X κ) (hiK2 X κ) (loC2 X κ) (hiC2 X κ) (cnt2 X κ) (loK2_ok hX κ) (loC2_ok hX κ)
      (fun n => cnt2_mul_chi χ X κ n) (fun u => bad_window2 χ hX κ u m))
  refine h.trans_eq ?_
  rw [card_K2]
  unfold CV2
  push_cast
  ring

/-- `R₂(n) χ(n) - δ_χ ρ₂(n)` is `(log x / 2) · w_X(n) · a_χ(n)`. -/
lemma twisted_eq2 (τ : DSTable) (X : ℕ) {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (n : ℕ) :
    ((ds3R2 τ X n : ℝ) : ℂ) * χ (n : ZMod d) - (if χ = 1 then ((ds3Rho2 τ X n : ℝ) : ℂ) else 0) =
      ((Real.log (x X) / 2 : ℝ) : ℂ) * (((dsRw X n : ℝ) : ℂ) * alphaChi2 τ X χ n) := by
  unfold alphaChi2 ds3R2 ds3Rho2
  by_cases hχ : χ = 1
  · simp only [if_pos hχ]
    push_cast
    ring
  · simp only [if_neg hχ, sub_zero]
    push_cast
    ring

/-- Step 6, for `R₂`: all clipped windows of `R₂ χ − δ_χ ρ₂` (`Z ≥ 5`). -/
theorem char_window2 {C : ℝ} {K : ℕ} (hC : 0 < C) (hbox : BoxBound2 C K) {τ : DSTable}
    (hτ : ds3TableOK τ) {X d h : ℕ} [NeZero d] (hX : 16 ≤ X) (hZ5 : 5 ≤ sr2Z X ds3Theta)
    (hd : d ≤ X) (χ : DirichletCharacter ℂ d) (hh1 : 1 ≤ h) (hhX : h ≤ X) :
    ∑ s ∈ range (h + Y X), ‖∑ n ∈ DsV.cWin (Y X) h s,
        (((ds3R2 τ X n : ℝ) : ℂ) * χ (n : ZMod d) -
          (if χ = 1 then ((ds3Rho2 τ X n : ℝ) : ℂ) else 0))‖ ^ 2 ≤
      (2 + 2 * 1024 ^ 2) * CV2 C * L X ^ (K + 2) *
        (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ) else 0)) :=
  char_window_gen hX χ hh1 hhX (ds3R2 τ X) (ds3Rho2 τ X) (alphaChi2 τ X χ)
    (log_div_nonneg X (by norm_num)) (log_div_le_L (by omega) (by norm_num))
    (twisted_eq2 τ X χ) (CV2_pos hC).le
    (fun m hm1 hmh => window_alpha2 hC hbox hτ (by omega) hZ5 hd χ hm1 (hmh.trans hhX))

end

end Goldbach.Ds3V
