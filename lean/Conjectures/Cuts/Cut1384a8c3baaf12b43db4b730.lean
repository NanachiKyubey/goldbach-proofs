import Mathlib

open scoped BigOperators

-- child 1 zh: 对任意有界序列和任意分组，长度变化产生的轮模型修正项统一为 o(n)，只需有限滞后都在一到四次方根之间。
-- child 1 en: The lag-length correction is uniformly o(n) for bounded sequences and arbitrary grouping when all lags lie between one and the fourth root.
-- child 2 zh: 将配对长度统一为 n+1 后，保留符号的细轮与粗轮协方差主项最终至多为 n/294912。
-- child 2 en: With the pair length replaced by n+1, the signed refined-minus-coarse wheel covariance is eventually at most n/294912.

theorem Conjectures.Cuts.Cut1384a8c3baaf12b43db4b730 (hError : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
  ∀ F : Finset ℕ, F ⊆ Finset.Icc 1 n.sqrt.sqrt → ∀ (g : ℕ → ℕ) (v : ℕ → ℝ),
  (∀ h, |v h| ≤ 1) →
  let L := max 1 (Nat.log 2 n / 2);
  let gamma : ℕ → ℝ := fun h => if 2 ∣ h then
    ((15 / 32 : ℝ) * if 3 ∣ h then 2 else 1) * if 5 ∣ h then 4 else 3 else 0;
  let refined : ℕ → ℝ := fun h => gamma h *
    ∏ p ∈ (Finset.Icc 7 L).filter Nat.Prime,
      (p : ℝ) * ((p : ℝ) - if p ∣ h then 1 else 2) / ((p : ℝ) - 1)^2;
  let avg : ℕ → ℝ := fun h =>
    (∑ j ∈ F.filter (fun j => g j = g h), v j) / ((F.filter (fun j => g j = g h)).card : ℝ);
  |2 * ∑ h ∈ F, (h : ℝ) * (refined h - gamma h) * (v h - avg h)| ≤ ε * n) (hMain : have x1 : ℕ → ℕ := fun (x1 : ℕ) => Nat.log (2 : ℕ) (x1 + (2 : ℕ)) ^ (2 : ℕ); have x2 : ℕ → Set ℝ := fun (x2 : ℕ) => {x3 : ℝ | ∃ (x4 : ℕ) (x5 : ℕ), (1 : ℕ) ≤ x4 ∧ x4 ≤ x1 x2 ∧ x5 ≤ x4 ∧ x5.Coprime x4 ∧ |x3 - (↑x5 : ℝ) / (↑x4 : ℝ)| ≤ (↑(x1 x2) : ℝ) / ((↑x4 : ℝ) * (↑x2 : ℝ))}; have x3 : ℕ → ℕ := fun (x3 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x3 / (2 : ℕ)); have x4 : ℕ → ℝ → ℝ := fun (x4 : ℕ) (x5 : ℝ) => (∑ x6 ∈ Finset.range (x3 x4), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x6 + (1 : ℕ)) * x5)) / (↑(x3 x4) : ℝ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | x6 ∉ x2 x5 ∧ (1 / 2 : ℝ) < x4 x5 x6}; have x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) => intervalIntegral ((x5 x6).indicator fun (x8 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * (↑x7 : ℝ) * x8)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x7 : ℕ → ℝ := fun (x7 : ℕ) => if (2 : ℕ) ∣ x7 then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ x7 then (2 : ℝ) else (1 : ℝ)) * if (5 : ℕ) ∣ x7 then (4 : ℝ) else (3 : ℝ) else (0 : ℝ); have x8 : ℕ → Finset ℕ := fun (x8 : ℕ) => Finset.filter Even (Finset.Icc (Max.max (x3 x8 ^ (2 : ℕ) + (1 : ℕ)) ⌊Real.exp ((↑(x3 x8) : ℝ) / (16 : ℝ))⌋₊) x8.sqrt.sqrt); have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) =>   have x11 : Finset ℕ := {x11 ∈ x8 x9 | Nat.log (2 : ℕ) x11 = Nat.log (2 : ℕ) x10};   (∑ x12 ∈ x11, x6 x9 x12) / (↑x11.card : ℝ); have x10 : ℕ → ℕ → ℝ := fun (x10 x11 : ℕ) => x7 x11 * ∏ x12 ∈ Finset.Icc (7 : ℕ) (x3 x10) with Nat.Prime x12, (↑x12 : ℝ) * ((↑x12 : ℝ) - if x12 ∣ x11 then (1 : ℝ) else (2 : ℝ)) / ((↑x12 : ℝ) - (1 : ℝ)) ^ (2 : ℕ); ∃ (x11 : ℕ), ∀ x12 ≥ x11, Even x12 → (2 : ℝ) * ∑ x15 ∈ x8 x12, (↑(x12 + (1 : ℕ)) : ℝ) * (x10 x12 x15 - x7 x15) * (x6 x12 x15 - x9 x12 x15) ≤ (↑x12 : ℝ) / (294912 : ℝ)) : (have x1 : ℕ → ℕ := fun (x1 : ℕ) => Nat.log (2 : ℕ) (x1 + (2 : ℕ)) ^ (2 : ℕ); have x2 : ℕ → Set ℝ := fun (x2 : ℕ) => {x3 : ℝ | ∃ (x4 : ℕ) (x5 : ℕ), (1 : ℕ) ≤ x4 ∧ x4 ≤ x1 x2 ∧ x5 ≤ x4 ∧ x5.Coprime x4 ∧ |x3 - (↑x5 : ℝ) / (↑x4 : ℝ)| ≤ (↑(x1 x2) : ℝ) / ((↑x4 : ℝ) * (↑x2 : ℝ))}; have x3 : ℕ → ℕ := fun (x3 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x3 / (2 : ℕ)); have x4 : ℕ → ℝ → ℝ := fun (x4 : ℕ) (x5 : ℝ) => (∑ x6 ∈ Finset.range (x3 x4), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x6 + (1 : ℕ)) * x5)) / (↑(x3 x4) : ℝ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | x6 ∉ x2 x5 ∧ (1 / 2 : ℝ) < x4 x5 x6}; have x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) => intervalIntegral ((x5 x6).indicator fun (x8 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * (↑x7 : ℝ) * x8)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x7 : ℕ → ℝ := fun (x7 : ℕ) => if (2 : ℕ) ∣ x7 then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ x7 then (2 : ℝ) else (1 : ℝ)) * if (5 : ℕ) ∣ x7 then (4 : ℝ) else (3 : ℝ) else (0 : ℝ); have x8 : ℕ → Finset ℕ := fun (x8 : ℕ) => Finset.filter Even (Finset.Icc (Max.max (x3 x8 ^ (2 : ℕ) + (1 : ℕ)) ⌊Real.exp ((↑(x3 x8) : ℝ) / (16 : ℝ))⌋₊) x8.sqrt.sqrt); have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) =>   have x11 : Finset ℕ := {x11 ∈ x8 x9 | Nat.log (2 : ℕ) x11 = Nat.log (2 : ℕ) x10};   (∑ x12 ∈ x11, x6 x9 x12) / (↑x11.card : ℝ); have x10 : ℕ → ℕ → ℝ := fun (x10 x11 : ℕ) => x7 x11 * ∏ x12 ∈ Finset.Icc (7 : ℕ) (x3 x10) with Nat.Prime x12, (↑x12 : ℝ) * ((↑x12 : ℝ) - if x12 ∣ x11 then (1 : ℝ) else (2 : ℝ)) / ((↑x12 : ℝ) - (1 : ℝ)) ^ (2 : ℕ); ∃ (x11 : ℕ), ∀ x12 ≥ x11, Even x12 → (2 : ℝ) * ∑ x15 ∈ x8 x12, (↑(x12 + (1 : ℕ) - x15) : ℝ) * (x10 x12 x15 - x7 x15) * (x6 x12 x15 - x9 x12 x15) ≤ (↑x12 : ℝ) / (147456 : ℝ)) := by
  classical
  intro Q arcs L K B V gamma F avg refined
  have hV (n h : ℕ) : |V n h| ≤ 1 := by
    have hb : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖(B n).indicator (fun t => Real.cos (2 * Real.pi * (h : ℝ) * t)) t‖ ≤ 1 := by
      intro t _ht
      by_cases ht : t ∈ B n
      · rw [Set.indicator_of_mem ht, Real.norm_eq_abs]
        exact Real.abs_cos_le_one _
      · rw [Set.indicator_of_notMem ht, norm_zero]
        norm_num
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const hb
    simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hh
  have hF (n : ℕ) : F n ⊆ Finset.Icc 1 n.sqrt.sqrt := by
    intro h hh
    have hhI := Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1
    exact Finset.mem_Icc.mpr ⟨by have := le_max_left (L n^2+1) ⌊Real.exp ((L n : ℝ)/16)⌋₊; omega, hhI.2⟩
  obtain ⟨N₀, hN₀⟩ := hError (1 / 294912) (by norm_num)
  obtain ⟨N₁, hN₁⟩ := hMain
  refine ⟨max N₀ N₁, ?_⟩
  intro n hn he
  have herr := hN₀ n ((le_max_left ..).trans hn) (F n) (hF n) (Nat.log 2) (V n) (hV n)
  change |2 * ∑ h ∈ F n, (h : ℝ) * (refined n h - gamma h) * (V n h - avg n h)| ≤
    (1 / 294912 : ℝ) * n at herr
  have hmain := hN₁ n ((le_max_right ..).trans hn) he
  change (2 : ℝ) * ∑ h ∈ F n, ((n + 1 : ℕ) : ℝ) * (refined n h - gamma h) *
    (V n h - avg n h) ≤ (n : ℝ) / 294912 at hmain
  have hsplit : (2 : ℝ) * ∑ h ∈ F n, ((n + 1 - h : ℕ) : ℝ) * (refined n h - gamma h) *
      (V n h - avg n h) =
      (2 : ℝ) * ∑ h ∈ F n, ((n + 1 : ℕ) : ℝ) * (refined n h - gamma h) * (V n h - avg n h) -
      (2 : ℝ) * ∑ h ∈ F n, (h : ℝ) * (refined n h - gamma h) * (V n h - avg n h) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro h hh
    have hhN : h ≤ n := (Finset.mem_Icc.mp (hF n hh)).2.trans
      ((Nat.sqrt_le_self n.sqrt).trans (Nat.sqrt_le_self n))
    rw [Nat.cast_sub (by omega : h ≤ n + 1)]
    ring
  rw [hsplit]
  have hlo := (abs_le.mp herr).1
  linarith
