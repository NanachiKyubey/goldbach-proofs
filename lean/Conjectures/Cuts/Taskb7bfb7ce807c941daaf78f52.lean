import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

private theorem squareBlockCover (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b)
    (c : ℝ) (h : ∀ k ≥ a,
      ∑ j ∈ Finset.Ioc (k ^ 2) ((k + 1) ^ 2), f j ≤
        c * (((k + 1 : ℕ) : ℝ)^2 - (k : ℝ)^2)) :
    ∑ j ∈ Finset.Ioc (a ^ 2) (b ^ 2), f j ≤
      c * ((b : ℝ)^2 - (a : ℝ)^2) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [← Finset.sum_Ioc_consecutive f (Nat.pow_le_pow_left hak 2)
      (Nat.pow_le_pow_left (Nat.le_succ k) 2)]
    have hk := h k hak
    linarith only [ih, hk]

theorem Conjectures.Cuts.Taskb7bfb7ce807c941daaf78f52 : (∀ (x1 : ℕ → ℝ) (x2 : ℝ) (x3 : ℕ), (∀ (x4 : ℕ), (0 : ℝ) ≤ x1 x4) → (0 : ℝ) < x2 → (∀ (x6 : ℕ), x3 ≤ x6 → ∑ x8 ∈ Finset.Ioc (x6 ^ (2 : ℕ)) ((x6 + (1 : ℕ)) ^ (2 : ℕ)), x1 x8 ≤ x2 * ((2 : ℝ) * ↑x6 + (1 : ℝ)) / Real.log ↑(x6 ^ (2 : ℕ)) ^ (3 : ℕ)) → ∃ (x7 : ℕ), ∀ (x8 : ℕ), x7 ≤ x8 → ∀ (x10 : ℕ), x8 ≤ x10 ^ (2 : ℕ) → x10 ≤ x8 → ∑ x13 ∈ Finset.Ioc x8 (x8 + x10), x1 x13 ≤ (80 : ℝ) * x2 * ↑x10 / Real.log ↑x8 ^ (3 : ℕ)) := by
  intro f B T hf hB blocks
  refine ⟨max 4 (T ^ 2), ?_⟩
  intro X hX H hXH hHX
  let a := Nat.sqrt X
  let d := Nat.sqrt (X + H)
  let b := d + 1
  have h4 : 4 ≤ X := (le_max_left _ _).trans hX
  have haT : T ≤ a := Nat.le_sqrt'.mpr ((le_max_right _ _).trans hX)
  have ha2 : 2 ≤ a := Nat.le_sqrt'.mpr h4
  have haSq : a ^ 2 ≤ X := Nat.sqrt_le' X
  have hXupper : X < (a + 1) ^ 2 := Nat.lt_succ_sqrt' X
  have hdSq : d ^ 2 ≤ X + H := Nat.sqrt_le' (X + H)
  have hbSq : X + H ≤ b ^ 2 := (Nat.lt_succ_sqrt' (X + H)).le
  have hab : a ≤ b := (Nat.sqrt_le_sqrt (Nat.le_add_right X H)).trans (Nat.le_succ d)
  have haH : a ≤ H := by
    have hh : a < H + 1 := Nat.sqrt_lt'.2 (hXH.trans_lt (by nlinarith))
    omega
  have hH : 1 ≤ H := by omega
  have hdH : d ≤ 2 * H := by
    have hh : d < 2 * H + 1 := Nat.sqrt_lt'.2 (by nlinarith [Nat.zero_le (H ^ 2)])
    omega
  have width : (b : ℝ)^2 - (a : ℝ)^2 ≤ 9 * (H : ℝ) := by
    have h₁ : (d : ℝ)^2 ≤ (X : ℝ) + H := by exact_mod_cast hdSq
    have h₂ : (X : ℝ) ≤ ((a : ℝ) + 1)^2 := by exact_mod_cast hXupper.le
    have h₃ : (a : ℝ) ≤ H := by exact_mod_cast haH
    have h₄ : (d : ℝ) ≤ 2 * (H : ℝ) := by exact_mod_cast hdH
    have h₅ : (1 : ℝ) ≤ H := by exact_mod_cast hH
    simp only [b, Nat.cast_add, Nat.cast_one]
    nlinarith only [h₁, h₂, h₃, h₄, h₅]
  have hXreal : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos hXreal
  let c : ℝ := (8 * B) / Real.log (X : ℝ)^3
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have bound (k : ℕ) (hak : a ≤ k) :
      ∑ j ∈ Finset.Ioc (k ^ 2) ((k + 1) ^ 2), f j ≤
        c * (((k + 1 : ℕ) : ℝ)^2 - (k : ℝ)^2) := by
    have hk2 : 2 ≤ k := ha2.trans hak
    have hlow : a + 1 ≤ k^2 := by
      have hkk : k + 1 ≤ k^2 := by nlinarith
      omega
    have hXk : (X : ℝ) ≤ (((k^2 : ℕ) : ℝ)^2) :=
      by exact_mod_cast hXupper.le.trans (Nat.pow_le_pow_left hlow 2)
    have hlog := Real.log_le_log (lt_trans zero_lt_one hXreal) hXk
    rw [Real.log_pow] at hlog
    rw [Nat.cast_ofNat] at hlog
    have hlogk : 0 < Real.log ((k^2 : ℕ) : ℝ) := by linarith
    have hcubes : Real.log (X : ℝ)^3 ≤ 8 * Real.log ((k^2 : ℕ) : ℝ)^3 := by
      calc
        _ ≤ (2 * Real.log ((k^2 : ℕ) : ℝ))^3 :=
          pow_le_pow_left₀ hlogX.le hlog 3
        _ = _ := by ring
    refine (blocks k (haT.trans hak)).trans ?_
    calc
      _ ≤ 8 * (B * (2 * (k : ℝ) + 1)) / Real.log (X : ℝ)^3 := by
        apply (div_le_div_iff₀ (pow_pos hlogk 3) (pow_pos hlogX 3)).mpr
        calc
          _ ≤ (B * (2 * (k : ℝ) + 1)) * (8 * Real.log ((k^2 : ℕ) : ℝ)^3) :=
            mul_le_mul_of_nonneg_left hcubes (by positivity)
          _ = _ := by ring
      _ = _ := by simp only [c, Nat.cast_add, Nat.cast_one]; ring
  calc
    _ ≤ ∑ j ∈ Finset.Ioc (a^2) (b^2), f j :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj => Finset.mem_Ioc.mpr
          ⟨haSq.trans_lt (Finset.mem_Ioc.mp hj).1,
            (Finset.mem_Ioc.mp hj).2.trans hbSq⟩)
        (fun j _ _ => hf j)
    _ ≤ c * ((b : ℝ)^2 - (a : ℝ)^2) := squareBlockCover f a b hab c bound
    _ ≤ c * (9 * (H : ℝ)) := mul_le_mul_of_nonneg_left width hc
    _ ≤ _ := by
      dsimp [c]
      rw [show 8 * B / Real.log (X : ℝ)^3 * (9 * (H : ℝ)) =
        72 * B * (H : ℝ) / Real.log (X : ℝ)^3 by ring]
      exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hB.le (Nat.cast_nonneg (α := ℝ) H)]) (pow_nonneg hlogX.le 3)
