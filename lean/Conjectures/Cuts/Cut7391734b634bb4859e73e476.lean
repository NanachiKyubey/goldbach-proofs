import Mathlib
import Conjectures.Goldbach.BinaryShiftThirteen

open Finset MeasureTheory
open scoped Topology BigOperators

-- child 1 zh: 对 1000j 不超过 260L 或平方振幅门槛至少为 n 的 97/56 次幂的层给出全额估计，其余层在窄弧内使用一半预算。
-- child 1 en: Bound the full bin at either boundary and use half the budget inside the denominator n to the power 2/7 arcs at intermediate heights.
-- child 2 zh: 对 1000j 大于 260L 且平方振幅门槛低于 n 的 97/56 次幂的层，在分母至 n 的 2/7 次幂的窄弧外给出另一半预算。
-- child 2 en: Bound the exterior bins with 1000j above 260L and squared height below n to the power 97/56 using half the original budget.

theorem Conjectures.Cuts.Cut7391734b634bb4859e73e476
  (coveredPart : (∃ (x1 : ℕ),   ∀ x2 ≥ x1,     Even x2 →       have x5 : ℕ := Max.max (1 : ℕ) (Nat.log (2 : ℕ) x2 / (2 : ℕ));       have x6 : ℕ := Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ);       have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - ↑x10 / ↑x9| ≤ ↑x7 / (↑x9 * ↑x2)};       have x8 : ℕ → ℝ := fun (x8 : ℕ) => if Nat.Prime x8 then Real.log ↑x8 else (0 : ℝ);       have x9 : ℝ → ℝ := fun (x9 : ℝ) => ‖∑ x10 ∈ Finset.range (x2 + (1 : ℕ)), ↑(x8 x10 - if x10 ^ (3 : ℕ) ≤ x2 then x8 x10 else (0 : ℝ)) * Complex.exp (↑((2 : ℝ) * Real.pi * (↑x10 * x9)) * Complex.I)‖ ^ (2 : ℕ);       have x10 : ℝ := (1 : ℝ) + Real.log ↑x2;       ∀ (x11 : ℕ),         x5 / (4 : ℕ) < x11 →           x11 < Nat.log (2 : ℕ) x2 + (3 : ℕ) →             (259 : ℕ) * x5 < (1000 : ℕ) * x11 →               have x15 : ℝ := (2 : ℝ) ^ x11 * (↑x2 * x10 ^ (4 : ℕ));               x15 < (4 : ℝ) * ↑x2 ^ (2 : ℕ) → x15 < ↑x2 ^ (7 / 4 : ℝ) → (((1000 : ℕ) * x11 ≤ (260 : ℕ) * x5 ∨ (↑x2 : ℝ) ^ (97 / 56 : ℝ) ≤ x15) → (x15 * ∫ (x18 : ℝ) in (0 : ℝ)..(1 : ℝ), {x19 : ℝ | x19 ∉ x7 x6 ∧ (1 / 2 : ℝ) < (∑ x20 ∈ Finset.range x5, Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x20 + (1 : ℕ)) * x19)) / ↑x5 ∧ x19 ∉ x7 (x6 ^ (2 : ℕ)) ∧ x15 < x9 x19 ∧ x9 x19 ≤ (2 : ℝ) * x15}.indicator (fun (x19 : ℝ) => (1 : ℝ)) x18 ≤ ↑x2 / ((100000 : ℝ) * x10 ^ (2 : ℕ)))) ∧ (¬ ((1000 : ℕ) * x11 ≤ (260 : ℕ) * x5 ∨ (↑x2 : ℝ) ^ (97 / 56 : ℝ) ≤ x15) → (x15 * ∫ (x18 : ℝ) in (0 : ℝ)..(1 : ℝ), ({x19 : ℝ | x19 ∉ x7 x6 ∧ (1 / 2 : ℝ) < (∑ x20 ∈ Finset.range x5, Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x20 + (1 : ℕ)) * x19)) / ↑x5 ∧ x19 ∉ x7 (x6 ^ (2 : ℕ)) ∧ x15 < x9 x19 ∧ x9 x19 ≤ (2 : ℝ) * x15} ∩ x7 ⌊(↑x2 : ℝ) ^ (2 / 7 : ℝ)⌋₊).indicator (fun (x19 : ℝ) => (1 : ℝ)) x18 ≤ ↑x2 / ((200000 : ℝ) * x10 ^ (2 : ℕ))))))
  (exteriorPart : (∃ (x1 : ℕ),   ∀ x2 ≥ x1,     Even x2 →       have x5 : ℕ := Max.max (1 : ℕ) (Nat.log (2 : ℕ) x2 / (2 : ℕ));       have x6 : ℕ := Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ);       have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - ↑x10 / ↑x9| ≤ ↑x7 / (↑x9 * ↑x2)};       have x8 : ℕ → ℝ := fun (x8 : ℕ) => if Nat.Prime x8 then Real.log ↑x8 else (0 : ℝ);       have x9 : ℝ → ℝ := fun (x9 : ℝ) => ‖∑ x10 ∈ Finset.range (x2 + (1 : ℕ)), ↑(x8 x10 - if x10 ^ (3 : ℕ) ≤ x2 then x8 x10 else (0 : ℝ)) * Complex.exp (↑((2 : ℝ) * Real.pi * (↑x10 * x9)) * Complex.I)‖ ^ (2 : ℕ);       have x10 : ℝ := (1 : ℝ) + Real.log ↑x2;       ∀ (x11 : ℕ),         x5 / (4 : ℕ) < x11 →           x11 < Nat.log (2 : ℕ) x2 + (3 : ℕ) →             (259 : ℕ) * x5 < (1000 : ℕ) * x11 →               have x15 : ℝ := (2 : ℝ) ^ x11 * (↑x2 * x10 ^ (4 : ℕ));               x15 < (4 : ℝ) * ↑x2 ^ (2 : ℕ) → x15 < ↑x2 ^ (7 / 4 : ℝ) → (260 : ℕ) * x5 < (1000 : ℕ) * x11 → x15 < (↑x2 : ℝ) ^ (97 / 56 : ℝ) → x15 * ∫ (x18 : ℝ) in (0 : ℝ)..(1 : ℝ), ({x19 : ℝ | x19 ∉ x7 x6 ∧ (1 / 2 : ℝ) < (∑ x20 ∈ Finset.range x5, Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x20 + (1 : ℕ)) * x19)) / ↑x5 ∧ x19 ∉ x7 (x6 ^ (2 : ℕ)) ∧ x15 < x9 x19 ∧ x9 x19 ≤ (2 : ℝ) * x15} \ x7 ⌊(↑x2 : ℝ) ^ (2 / 7 : ℝ)⌋₊).indicator (fun (x19 : ℝ) => (1 : ℝ)) x18 ≤ ↑x2 / ((200000 : ℝ) * x10 ^ (2 : ℕ)))) :
  (∃ (x1 : ℕ),   ∀ x2 ≥ x1,     Even x2 →       have x5 : ℕ := Max.max (1 : ℕ) (Nat.log (2 : ℕ) x2 / (2 : ℕ));       have x6 : ℕ := Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ);       have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - ↑x10 / ↑x9| ≤ ↑x7 / (↑x9 * ↑x2)};       have x8 : ℕ → ℝ := fun (x8 : ℕ) => if Nat.Prime x8 then Real.log ↑x8 else (0 : ℝ);       have x9 : ℝ → ℝ := fun (x9 : ℝ) => ‖∑ x10 ∈ Finset.range (x2 + (1 : ℕ)), ↑(x8 x10 - if x10 ^ (3 : ℕ) ≤ x2 then x8 x10 else (0 : ℝ)) * Complex.exp (↑((2 : ℝ) * Real.pi * (↑x10 * x9)) * Complex.I)‖ ^ (2 : ℕ);       have x10 : ℝ := (1 : ℝ) + Real.log ↑x2;       ∀ (x11 : ℕ),         x5 / (4 : ℕ) < x11 →           x11 < Nat.log (2 : ℕ) x2 + (3 : ℕ) →             (259 : ℕ) * x5 < (1000 : ℕ) * x11 →               have x15 : ℝ := (2 : ℝ) ^ x11 * (↑x2 * x10 ^ (4 : ℕ));               x15 < (4 : ℝ) * ↑x2 ^ (2 : ℕ) → x15 < ↑x2 ^ (7 / 4 : ℝ) → x15 * ∫ (x18 : ℝ) in (0 : ℝ)..(1 : ℝ), {x19 : ℝ | x19 ∉ x7 x6 ∧ (1 / 2 : ℝ) < (∑ x20 ∈ Finset.range x5, Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x20 + (1 : ℕ)) * x19)) / ↑x5 ∧ x19 ∉ x7 (x6 ^ (2 : ℕ)) ∧ x15 < x9 x19 ∧ x9 x19 ≤ (2 : ℝ) * x15}.indicator (fun (x19 : ℝ) => (1 : ℝ)) x18 ≤ ↑x2 / ((100000 : ℝ) * x10 ^ (2 : ℕ))) := by
  classical
  obtain ⟨Nin, hcover⟩ := coveredPart
  obtain ⟨Nout, hfar⟩ := exteriorPart
  refine ⟨max Nin Nout, ?_⟩
  intro n hn heven
  dsimp only
  intro j hquarter htop hstart hupper hmiddle
  let L := max 1 (Nat.log 2 n / 2)
  let Q := (Nat.log 2 (n + 2)) ^ 2
  let P := ⌊(n : ℝ) ^ (2 / 7 : ℝ)⌋₊
  let A := Binary13.q5.arcs n P
  let ell := 1 + Real.log (n : ℝ)
  let y := (2 : ℝ) ^ j * ((n : ℝ) * ell ^ 4)
  let w := fun k : ℕ => if k.Prime then Real.log (k : ℝ) else 0
  let S := fun t : ℝ => ∑ k ∈ Finset.range (n + 1),
    ((w k - if k ^ 3 ≤ n then w k else 0 : ℝ) : ℂ) *
      Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)
  let C := fun t : ℝ =>
    (∑ r ∈ Finset.range L, Real.cos (2 * Real.pi * (2 : ℝ) ^ (r + 1) * t)) / (L : ℝ)
  let D := {t : ℝ | t ∉ Binary13.q5.arcs n Q ∧ (1 / 2 : ℝ) < C t ∧
    t ∉ Binary13.q5.arcs n (Q ^ 2) ∧ y < ‖S t‖ ^ 2 ∧ ‖S t‖ ^ 2 ≤ 2 * y}
  let B := 1000 * j ≤ 260 * L ∨ (n : ℝ) ^ (97 / 56 : ℝ) ≤ y
  let I := fun E : Set ℝ => ∫ t in (0 : ℝ)..1, E.indicator (fun _ => (1 : ℝ)) t
  change y * I D ≤ (n : ℝ) / (100000 * ell ^ 2)
  have hc : (B → y * I D ≤ (n : ℝ) / (100000 * ell ^ 2)) ∧
      (¬ B → y * I (D ∩ A) ≤ (n : ℝ) / (200000 * ell ^ 2)) :=
    hcover n ((le_max_left Nin Nout).trans hn) heven j hquarter htop hstart hupper hmiddle
  by_cases hb : B
  · exact hc.1 hb
  have hin := hc.2 hb
  have hlo : 260 * L < 1000 * j := lt_of_not_ge (fun h => hb (Or.inl h))
  have hhi : y < (n : ℝ) ^ (97 / 56 : ℝ) := lt_of_not_ge (fun h => hb (Or.inr h))
  have hout : y * I (D \ A) ≤ (n : ℝ) / (200000 * ell ^ 2) :=
    hfar n ((le_max_right Nin Nout).trans hn) heven j hquarter htop hstart hupper hmiddle hlo hhi
  have hC : Continuous C := by
    dsimp only [C]
    fun_prop
  have hS : Continuous (fun t => ‖S t‖ ^ 2) := by
    dsimp only [S]
    fun_prop
  have hD : MeasurableSet D := by
    change MeasurableSet ((Binary13.q5.arcs n Q)ᶜ ∩
      ({t : ℝ | (1 / 2 : ℝ) < C t} ∩
        ((Binary13.q5.arcs n (Q ^ 2))ᶜ ∩ ({t : ℝ | y < ‖S t‖ ^ 2} ∩
          {t : ℝ | ‖S t‖ ^ 2 ≤ 2 * y}))))
    exact (Binary13.q5.Gw n Q).compl.inter
      ((isOpen_lt continuous_const hC).measurableSet.inter
        ((Binary13.q5.Gw n (Q ^ 2)).compl.inter
          ((isOpen_lt continuous_const hS).measurableSet.inter
            (isClosed_le hS continuous_const).measurableSet)))
  have hA : MeasurableSet A := Binary13.q5.Gw n P
  have masked (E : Set ℝ) (hE : MeasurableSet E) :
      IntervalIntegrable (E.indicator (fun _ => (1 : ℝ))) volume (0 : ℝ) 1 :=
    ⟨intervalIntegrable_const.1.indicator hE, intervalIntegrable_const.2.indicator hE⟩
  have hsum : D.indicator (fun _ => (1 : ℝ)) =
      fun t => (D ∩ A).indicator (fun _ => (1 : ℝ)) t +
        (D \ A).indicator (fun _ => (1 : ℝ)) t := by
    funext t
    by_cases hd : t ∈ D
    · rw [Set.indicator_of_mem hd]
      by_cases ha : t ∈ A
      · rw [Set.indicator_of_mem (show t ∈ D ∩ A from ⟨hd, ha⟩),
          Set.indicator_of_notMem (fun ht : t ∈ D \ A => ht.2 ha), add_zero]
      · rw [Set.indicator_of_notMem (fun ht : t ∈ D ∩ A => ha ht.2),
          Set.indicator_of_mem (show t ∈ D \ A from ⟨hd, ha⟩), zero_add]
    · rw [Set.indicator_of_notMem hd,
        Set.indicator_of_notMem (fun ht : t ∈ D ∩ A => hd ht.1),
        Set.indicator_of_notMem (fun ht : t ∈ D \ A => hd ht.1), zero_add]
  have hsplit : I D = I (D ∩ A) + I (D \ A) := by
    dsimp only [I]
    rw [hsum, intervalIntegral.integral_add (masked _ (hD.inter hA)) (masked _ (hD.diff hA))]
  rw [hsplit, mul_add]
  refine (add_le_add hin hout).trans_eq ?_
  have hscale : (2 : ℝ) * 100000 = 200000 := by norm_num
  rw [← add_div, ← two_mul, ← hscale, mul_assoc]
  exact mul_div_mul_left _ _ two_ne_zero
