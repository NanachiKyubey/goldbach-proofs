import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

set_option maxHeartbeats 800000 in
theorem Conjectures.Cuts.Cut67925de607ec5422ec059241
    -- child 1 en: The global square-root bound on Goldbach exceptions through X, as in the existing sibling of the centered-discrepancy task.
    -- child 1 zh: 沿用原数字集路线的全局平方根例外数上界。
    (hGlobal : have x1 : ℕ → Prop := fun (x1 : ℕ) => Even x1 ∧ ¬∃ (x2 : ℕ) (x3 : ℕ), Nat.Prime x2 ∧ Nat.Prime x3 ∧ x2 + x3 = x1; ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ∀ x6 ⊆ Finset.Icc (1 : ℕ) x4, (∀ x8 ∈ x6, x1 x8) → ↑x6.card ≤ x2 * √(↑x4 + (1 : ℝ)))
    -- child 2 en: At the middle digit split, each residue weight is bounded by a constant times the square root of the total weight.
    -- child 2 zh: 在中间位数截断处，每个低位剩余类的精确前缀权重至多为总权重平方根的常数倍。
    (hFiber : ∀ b : ℕ, 2 ≤ b → ∀ D ⊆ range b, 2 ≤ D.card →
      ∃ K : ℝ, 0 < K ∧ ∃ T : ℕ, ∀ X ≥ T,
      let k := Nat.log b X / 2
      let P := b^k
      let ok := fun n : ℕ => (b.digits n).all (fun d => decide (d ∈ D))
      let W := fun r : ℕ => if ok r = true then
        (if 0 < r ∧ r ≤ X then 1 else 0) +
        (if (b.digits r).length = k ∨ 0 ∈ D then
          ((Icc 1 ((X-r)/P)).filter (fun q => ok q = true)).card else 0) else 0
      ∀ r ∈ range P, (W r:ℝ) ≤ K * Real.sqrt (∑ s ∈ range P, W s : ℕ)) :
    (∀ (x1 : ℕ),   (2 : ℕ) ≤ x1 →     ∀ x3 ⊆ Finset.range x1,       (2 : ℕ) ≤ x3.card →         ∃ (x6 : ℝ),           (0 : ℝ) < x6 ∧             ∃ (x7 : ℕ),               ∀ x8 ≥ x7,                 ∀ (x10 : Finset ℕ),                   (∀ (x11 : ℕ), x11 ∈ x10 ↔ x11 ∈ Finset.Icc (1 : ℕ) x8 ∧ Even x11 ∧ ¬∃ (x12 : ℕ) (x13 : ℕ), Nat.Prime x12 ∧ Nat.Prime x13 ∧ x12 + x13 = x11) →                     have x12 : ℕ := Nat.log x1 x8 / (2 : ℕ);                     have x13 : ℕ := x1 ^ x12;                     have x14 : ℕ → Bool := fun (x14 : ℕ) => (x1.digits x14).all fun (x15 : ℕ) => Decidable.decide (x15 ∈ x3);                     have x15 : ℕ → ℕ := fun (x15 : ℕ) => if x14 x15 = Bool.true then (if (0 : ℕ) < x15 ∧ x15 ≤ x8 then (1 : ℕ) else (0 : ℕ)) + if (x1.digits x15).length = x12 ∨ (0 : ℕ) ∈ x3 then {x16 ∈ Finset.Icc (1 : ℕ) ((x8 - x15) / x13) | x14 x16 = Bool.true}.card else (0 : ℕ) else (0 : ℕ);                     have x16 : Finset ℕ → ℕ → ℝ := fun (x16 : Finset ℕ) (x17 : ℕ) => ↑{x18 ∈ x16 | x18 % x13 = x17}.card;                     have x17 : ℕ := ∑ x17 ∈ Finset.range x13, x15 x17;                     ∑ x18 ∈ Finset.range x13, ↑(x15 x18) * (x16 x10 x18 / x16 (Finset.range (x8 + (1 : ℕ))) x18) - ↑x17 * ↑x10.card / ↑(x8 + (1 : ℕ)) ≤ x6 * √↑x17) := by
  classical
  intro b hb D hDb hD
  obtain ⟨C,hC,T,hT⟩ := hGlobal
  obtain ⟨K,hK,F,hF⟩ := hFiber b hb D hDb hD
  refine ⟨K*(C*b),by positivity,max 1 (max T F),?_⟩
  intro X hX E hE k P ok W cnt total
  have hx : 0 < X := by omega
  have hp : 0 < P := by dsimp [P]; positivity
  have hpr : 0 < (P:ℝ) := by exact_mod_cast hp
  have pp : P^2 ≤ X := by
    dsimp only [P]
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by omega) (by dsimp [k]; omega)).trans (Nat.pow_log_le_self b hx.ne')
  have xupper : X+1 ≤ (b*P)^2 := by
    have hnext := Nat.lt_pow_succ_log_self (by omega : 1 < b) X
    have hupper : b^(Nat.log b X+1) ≤ (b*P)^2 := by
      dsimp only [P]
      rw [← pow_succ', ← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by dsimp [k]; omega)
    exact (Nat.succ_le_of_lt hnext).trans hupper
  have hsqrt : Real.sqrt ((X:ℝ)+1) ≤ (b:ℝ)*P := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by positivity,by exact_mod_cast xupper⟩
  have pop (r : ℕ) (hr : r ∈ range P) : (P:ℝ) ≤ cnt (range (X+1)) r := by
    have raw : (range P).card ≤ ((range (X+1)).filter (fun n => n % P = r)).card := by
      apply card_le_card_of_injOn (fun q : ℕ => r+P*q)
      · intro q hq
        have hq' := mem_range.mp hq
        have hr' := mem_range.mp hr
        have hm := Nat.mul_le_mul_left P (show q+1 ≤ P from hq')
        rw [Nat.mul_succ, ← sq] at hm
        exact mem_filter.mpr ⟨mem_range.mpr (by change r+P*q < X+1; omega),by simp [Nat.mod_eq_of_lt hr']⟩
      · intro i _ j _ h
        exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel h)
    change (P:ℝ) ≤ (((range (X+1)).filter (fun n => n % P = r)).card:ℝ)
    exact_mod_cast (by simpa using raw : P ≤ ((range (X+1)).filter (fun n => n % P = r)).card)
  have ecard : (E.card:ℝ) ≤ C*((b:ℝ)*P) :=
    (hT X (by omega) E (fun n hn => ((hE n).mp hn).1)
      (fun n hn => ((hE n).mp hn).2)).trans (mul_le_mul_of_nonneg_left hsqrt hC.le)
  let V := K*Real.sqrt (total:ℝ)
  have hv : 0 ≤ V := mul_nonneg hK.le (Real.sqrt_nonneg _)
  have term (r : ℕ) (hr : r ∈ range P) :
      (W r:ℝ)*(cnt E r / cnt (range (X+1)) r) ≤ (V/P)*cnt E r := by
    have hden := pop r hr
    have hxE : 0 ≤ cnt E r := Nat.cast_nonneg _
    have hratio : cnt E r / cnt (range (X+1)) r ≤ cnt E r / P :=
      div_le_div_of_nonneg_left hxE hpr hden
    have hW : (W r:ℝ) ≤ V := hF X (by omega) r hr
    calc
      _ ≤ V*(cnt E r / P) :=
        mul_le_mul hW hratio (div_nonneg hxE (hpr.le.trans hden)) hv
      _ = _ := by ring
  have hsum : (∑ r ∈ range P, cnt E r) = (E.card:ℝ) := by
    dsimp only [cnt]
    rw [← Nat.cast_sum]
    exact_mod_cast (card_eq_sum_card_fiberwise (f:=fun n => n % P)
      (fun n (_ : n ∈ E) => mem_range.mpr (Nat.mod_lt _ hp))).symm
  have htot := sum_le_sum term
  rw [← mul_sum,hsum] at htot
  have hup := htot.trans (mul_le_mul_of_nonneg_left ecard (div_nonneg hv hpr.le))
  have ident : V/P*(C*((b:ℝ)*P)) = K*(C*b)*Real.sqrt (total:ℝ) := by
    calc
      _ = V*(C*b) := by field_simp
      _ = _ := by change (K*Real.sqrt (total:ℝ))*(C*b) = _; ring
  have hbase : 0 ≤ (total:ℝ)*E.card/((X+1:ℕ):ℝ) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  rw [ident] at hup
  exact (sub_le_self _ hbase).trans hup
