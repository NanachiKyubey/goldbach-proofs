import Mathlib

open Finset Filter ArithmeticFunction MeasureTheory
open scoped Classical ArithmeticFunction.zeta

-- child 1 zh: 共振素数带的有号主密度为 o(n)。
-- child 1 en: The signed main density in the resonant prime band is o(n).
-- child 2 zh: 固定偶数目标的双锐 Möbius 前缀有限有号命中为 o(n)。
-- child 2 en: The finite signed hit with two sharp Möbius sums is o(n) at a fixed even target.
-- child 3 zh: 冻结共振积分与有限中心化命中的差为 o(n)。
-- child 3 en: The frozen resonant integral differs from the centered finite hit by o(n).

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
theorem Conjectures.Cuts.Cut0dbc13ab587b477bba8ddf07 :
(let f : ℕ → ℝ → ℕ := fun n s => ⌊(n : ℝ) ^ s⌋₊
let u : ℕ → ℕ := fun n => f n (1/16)
let t : ℕ → ℕ := fun n => f n (63/64)
let P : ℕ → ℕ → ℂ := fun n m =>
  ∑ d ∈ Finset.Icc 1 (u n) with d ∣ m, (ArithmeticFunction.moebius d : ℂ)
let A : ℕ → ℕ → ℂ := fun n m =>
  ∑ a ∈ m.divisors with u n < a ∧ a ≤ f n (1/4) ∧ u n < m/a,
    P n a * (ArithmeticFunction.vonMangoldt (m/a) : ℂ)
let B : ℕ → Finset ℕ := fun n =>
  (Finset.Ioc (f n (111/256)) (f n (1/2))).filter (fun b => Nat.Prime b ∧ ¬b ∣ n)
∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
  |((∑ m ∈ Finset.Ioo (t n) (n - t n), A n m * P n (n-m)) *
     ∑ b ∈ B n, (ArithmeticFunction.vonMangoldt b : ℂ)/(b : ℂ)).re| ≤ ε * (n : ℝ)) →
(let f : ℕ → ℝ → ℕ := fun n s => ⌊(n : ℝ) ^ s⌋₊
let u : ℕ → ℕ := fun n => f n (1/16)
let t : ℕ → ℕ := fun n => f n (63/64)
let P : ℕ → ℕ → ℂ := fun n m =>
  ∑ d ∈ Finset.Icc 1 (u n) with d ∣ m, (ArithmeticFunction.moebius d : ℂ)
let A : ℕ → ℕ → ℂ := fun n m =>
  ∑ a ∈ m.divisors with u n < a ∧ a ≤ f n (1/4) ∧ u n < m/a,
    P n a * (ArithmeticFunction.vonMangoldt (m/a) : ℂ)
let B : ℕ → Finset ℕ := fun n =>
  (Finset.Ioc (f n (111/256)) (f n (1/2))).filter (fun b => Nat.Prime b ∧ ¬b ∣ n)
∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
  |(∑ m ∈ Finset.Ioo (t n) (n - t n), A n m *
    ∑ b ∈ B n, if b ∣ n-m then (ArithmeticFunction.vonMangoldt b : ℂ) *
      P n ((n-m)/b) else 0).re| ≤ ε * (n : ℝ)) →
(let f : ℕ → ℝ → ℕ := fun n s => ⌊(n : ℝ)^s⌋₊
let u : ℕ → ℕ := fun n => f n (1/16)
let t : ℕ → ℕ := fun n => f n (63/64)
let S : ℕ → Finset ℕ := fun n => Finset.Ioo (t n) (n-t n)
let B : ℕ → Finset ℕ := fun n => (Finset.Ioc (f n (111/256)) (f n (1/2))).filter (fun b => b.Prime ∧ ¬b∣n)
let E : ℝ → ℂ := fun x => (Real.fourierChar x : ℂ)
let R : ℕ → ℕ → Set ℝ := fun n d =>
  {x | ∃ q a : ℕ, 1≤q ∧ q∣d ∧ a≤q ∧ a.Coprime q ∧
    |x-(a:ℝ)/q| ≤ ((256*f n (1/3)*(Nat.log 2 (n+2))^2 : ℕ) : ℝ)/((q:ℝ)*n)}
let P : ℕ → ℕ → ℂ := fun n m =>
  ∑ d ∈ Finset.Icc 1 (u n) with d∣m, (ArithmeticFunction.moebius d : ℂ)
let A : ℕ → ℕ → ℂ := fun n m =>
  ∑ a ∈ m.divisors with u n < a ∧ a ≤ f n (1/4) ∧ u n < m/a,
    P n a * (ArithmeticFunction.vonMangoldt (m/a) : ℂ)
let W : ℕ → ℂ := fun n =>
  ∫ x : ℝ in (0:ℝ)..1,
    (∑ m ∈ S n, -(A n m) * E (((m:ℝ)-n)*x)) *
    ∑ b ∈ B n, ∑ d ∈ Finset.Icc 1 (u n) with u n*f n (111/256) < d*b,
      -(ArithmeticFunction.moebius d : ℂ)*(ArithmeticFunction.vonMangoldt b : ℂ) *
      (R n d)ᶜ.indicator (fun y =>
        ∑ j ∈ Finset.Ioc (t n/(d*b)) ((n-t n-1)/(d*b)), E (((d*b*j:ℕ):ℝ)*y)) x
let K : ℕ → ℂ := fun n =>
  ∑ m ∈ S n, A n m *
    ∑ b ∈ B n, (ArithmeticFunction.vonMangoldt b : ℂ) *
      ((if b∣n-m then P n ((n-m)/b) else 0) - P n (n-m)/(b:ℂ))
∀ ε : ℝ, 0<ε → ∀ᶠ n in Filter.atTop, Even n → |(W n - K n).re| ≤ ε*(n:ℝ)) →
(have x1 : ℕ → ℝ → ℕ := fun (x1 : ℕ) (x2 : ℝ) => ⌊(↑x1 : ℝ) ^ x2⌋₊; have x2 : ℕ → ℕ := fun (x2 : ℕ) => x1 x2 (63 / 64 : ℝ); have x3 : ℕ → ℕ := fun (x3 : ℕ) => (256 : ℕ) * x1 x3 (1 / 3 : ℝ) * Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℝ → ℂ := fun (x4 : ℝ) => (↑((Real.fourierChar : ℝ → Circle) x4) : ℂ); have x5 : ℕ → ℕ → ℂ := fun (x5 x6 : ℕ) => ∑ x7 ∈ x6.divisors with x1 x5 (1 / 16 : ℝ) < x7 ∧ x7 ≤ x1 x5 (1 / 4 : ℝ) ∧ x1 x5 (1 / 16 : ℝ) < x6 / x7, (∑ x8 ∈ x7.divisors with x1 x5 (1 / 16 : ℝ) < x8, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x8) : ℂ)) * (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x6 / x7)) : ℂ); have x6 : ℕ → ℕ → Set ℝ := fun (x6 x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ∣ x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑(x3 x6) : ℝ) / ((↑x9 : ℝ) * (↑x6 : ℝ))}; ∀ (x7 : ℝ), (0 : ℝ) < x7 → ∃ (x9 : ℕ), ∀ (x10 : ℕ), x9 ≤ x10 → Even x10 → |(∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), (∑ x14 ∈ Finset.Ioo (x2 x10) (x10 - x2 x10), x5 x10 x14 * x4 (((↑x14 : ℝ) - (↑x10 : ℝ)) * x13)) * ∑ x14 ∈ Finset.Ioc (x1 x10 (111 / 256 : ℝ)) (x1 x10 (1 / 2 : ℝ)) with Nat.Prime x14 ∧ ¬x14 ∣ x10, ∑ x15 ∈ Finset.Icc (1 : ℕ) (x1 x10 (1 / 16 : ℝ)) with x1 x10 (1 / 16 : ℝ) * x1 x10 (111 / 256 : ℝ) < x15 * x14, -(↑((ArithmeticFunction.moebius : ℕ → ℤ) x15) : ℂ) * (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x14) : ℂ) * (x6 x10 x15)ᶜ.indicator (fun (x16 : ℝ) => ∑ x17 ∈ Finset.Ioc (x2 x10 / (x15 * x14)) ((x10 - x2 x10 - (1 : ℕ)) / (x15 * x14)), x4 ((↑(x15 * x14 * x17) : ℝ) * x16)) x13).re| ≤ x7 * (↑x10 : ℝ)) := by
  intro hd hh ht
  let f : ℕ → ℝ → ℕ := fun n s => ⌊(n : ℝ)^s⌋₊
  let u : ℕ → ℕ := fun n => f n (1/16)
  let t : ℕ → ℕ := fun n => f n (63/64)
  let S : ℕ → Finset ℕ := fun n => Finset.Ioo (t n) (n-t n)
  let B : ℕ → Finset ℕ := fun n => (Finset.Ioc (f n (111/256)) (f n (1/2))).filter (fun b => b.Prime ∧ ¬b∣n)
  let E : ℝ → ℂ := fun x => (Real.fourierChar x : ℂ)
  let R : ℕ → ℕ → Set ℝ := fun n d =>
    {x | ∃ q a : ℕ, 1≤q ∧ q∣d ∧ a≤q ∧ a.Coprime q ∧
      |x-(a:ℝ)/q| ≤ ((256*f n (1/3)*(Nat.log 2 (n+2))^2 : ℕ) : ℝ)/((q:ℝ)*n)}
  let P : ℕ → ℕ → ℂ := fun n m =>
    ∑ d ∈ Finset.Icc 1 (u n) with d∣m, (ArithmeticFunction.moebius d : ℂ)
  let A : ℕ → ℕ → ℂ := fun n m =>
    ∑ a ∈ m.divisors with u n < a ∧ a ≤ f n (1/4) ∧ u n < m/a,
      P n a * (ArithmeticFunction.vonMangoldt (m/a) : ℂ)
  let W : ℕ → ℂ := fun n =>
    ∫ x : ℝ in (0:ℝ)..1,
      (∑ m ∈ S n, -(A n m) * E (((m:ℝ)-n)*x)) *
      ∑ b ∈ B n, ∑ d ∈ Finset.Icc 1 (u n) with u n*f n (111/256) < d*b,
        -(ArithmeticFunction.moebius d : ℂ)*(ArithmeticFunction.vonMangoldt b : ℂ) *
        (R n d)ᶜ.indicator (fun y =>
          ∑ j ∈ Finset.Ioc (t n/(d*b)) ((n-t n-1)/(d*b)), E (((d*b*j:ℕ):ℝ)*y)) x
  let K : ℕ → ℂ := fun n =>
    ∑ m ∈ S n, A n m *
      ∑ b ∈ B n, (ArithmeticFunction.vonMangoldt b : ℂ) *
        ((if b∣n-m then P n ((n-m)/b) else 0) - P n (n-m)/(b:ℂ))
  let rawLeft : ℕ → ℕ → ℂ := fun n m =>
    ∑ a ∈ m.divisors with u n < a ∧ a ≤ f n (1/4) ∧ u n < m/a,
      (∑ d ∈ a.divisors with u n < d, (ArithmeticFunction.moebius d : ℂ)) *
        (ArithmeticFunction.vonMangoldt (m/a) : ℂ)
  let rawWave : ℕ → ℂ := fun n =>
    ∫ x : ℝ in (0:ℝ)..1,
      (∑ m ∈ S n, rawLeft n m * E (((m:ℝ)-n)*x)) *
      ∑ b ∈ B n, ∑ d ∈ Finset.Icc 1 (u n) with u n*f n (111/256) < d*b,
        -(ArithmeticFunction.moebius d : ℂ)*(ArithmeticFunction.vonMangoldt b : ℂ) *
        (R n d)ᶜ.indicator (fun y =>
          ∑ j ∈ Finset.Ioc (t n/(d*b)) ((n-t n-1)/(d*b)), E (((d*b*j:ℕ):ℝ)*y)) x
  have left_eq (n m : ℕ) (hn : 1 ≤ n) : rawLeft n m = -A n m := by
    have hOne : 1 ≤ u n := Nat.le_floor (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))
    unfold rawLeft A
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro a ha
    have hau := (mem_filter.mp ha).2.1
    have ha0 : a ≠ 0 := by omega
    have ha1 : a ≠ 1 := by omega
    have total : (∑ d ∈ a.divisors, (ArithmeticFunction.moebius d : ℂ)) = 0 := by
      have hz := congrArg (fun F : ArithmeticFunction ℂ => F a)
        (coe_moebius_mul_coe_zeta (R := ℂ))
      rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply_ne ha1] at hz
      exact hz
    have filtered : a.divisors.filter (fun d => ¬u n < d) =
        (Icc 1 (u n)).filter (fun d => d∣a) := by
      ext d
      simp only [mem_filter, mem_Icc, Nat.mem_divisors, not_lt]
      constructor
      · intro h
        exact ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 (by omega), h.2⟩, h.1.1⟩
      · intro h
        exact ⟨⟨h.2, ha0⟩, h.1.2⟩
    have split := sum_filter_add_sum_filter_not (s := a.divisors) (p := fun d => u n < d)
      (f := fun d => (ArithmeticFunction.moebius d : ℂ))
    rw [filtered,total] at split
    rw [show (∑ d ∈ a.divisors with u n < d, (ArithmeticFunction.moebius d : ℂ)) =
      -P n a from eq_neg_iff_add_eq_zero.mpr split, neg_mul]
  have wave_eq (n : ℕ) (hn : 1 ≤ n) : rawWave n = W n := by
    unfold rawWave W
    simp_rw [left_eq n _ hn]
  let V : ℕ → ℕ → ℂ := fun n m =>
    ∑ a ∈ m.divisors with u n < a ∧ a ≤ f n (1/4) ∧ u n < m/a,
      P n a * (ArithmeticFunction.vonMangoldt (m/a) : ℂ)
  let D : ℕ → ℂ := fun n =>
    (∑ m ∈ S n, V n m * P n (n-m)) *
      ∑ b ∈ B n, (ArithmeticFunction.vonMangoldt b : ℂ)/(b : ℂ)
  let H : ℕ → ℂ := fun n =>
    ∑ m ∈ S n, V n m * ∑ b ∈ B n,
      if b ∣ n-m then (ArithmeticFunction.vonMangoldt b : ℂ) * P n ((n-m)/b) else 0
  have hK (n : ℕ) : K n = H n - D n := by
    unfold K H D
    change ∑ m ∈ S n, V n m * (∑ b ∈ B n, (vonMangoldt b : ℂ) *
        ((if b∣n-m then P n ((n-m)/b) else 0) - P n (n-m)/(b:ℂ))) = _
    simp only [mul_sub, sum_sub_distrib, mul_ite, mul_zero]
    congr 1
    rw [sum_mul]
    apply sum_congr rfl
    intro m _
    rw [mul_sum, mul_sum]
    exact sum_congr rfl (fun b _ => by ring)
  change (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      |(D n).re| ≤ ε * (n : ℝ)) at hd
  change (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      |(H n).re| ≤ ε * (n : ℝ)) at hh
  change (∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, Even n →
      |(W n - K n).re| ≤ ε * (n : ℝ)) at ht
  change ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → |(rawWave n).re| ≤ ε * (n : ℝ)
  intro ε hε
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨N₁,h₁⟩ := hd (ε/3) hε'
  obtain ⟨N₂,h₂⟩ := hh (ε/3) hε'
  obtain ⟨N₃,h₃⟩ := eventually_atTop.mp (ht (ε/3) hε')
  refine ⟨max 1 (max N₁ (max N₂ N₃)), fun n hn he => ?_⟩
  have p₁ := h₁ n (by omega) he
  have p₂ := h₂ n (by omega) he
  have p₃ := h₃ n (by omega) he
  rw [hK] at p₃
  have hEq : (W n).re = (W n - (H n - D n)).re + ((H n).re - (D n).re) := by
    simp only [Complex.sub_re]
    ring
  rw [wave_eq n (by omega), hEq]
  calc
    _ ≤ |(W n - (H n - D n)).re| + |(H n).re - (D n).re| := abs_add_le _ _
    _ ≤ |(W n - (H n - D n)).re| + (|(H n).re| + |(D n).re|) := by
      exact add_le_add le_rfl (abs_sub ((H n).re) ((D n).re))
    _ ≤ _ := by linarith only [p₁,p₂,p₃]
