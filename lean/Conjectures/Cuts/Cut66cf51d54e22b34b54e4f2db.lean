import Mathlib
import Conjectures.Cuts.Task99950cab5c8977334dbea5e5

open Finset ArithmeticFunction

-- child 1 zh: 给定任意正误差指数，模 p² 的互素类相关和在 X 不超过 N 的 3/4 加四分之一误差指数次幂时满足四分之一误差预算。
-- child 1 en: Obtain the quarter-budget unit-class correlation bound through the expanding cutoff N to the power three quarters plus one quarter of the error exponent.
-- child 2 zh: 对剩余较长截断，逐个素数平方模数，控制互素类质量围绕其实际均值的方差，保留完整对角项与一半幂次误差。
-- child 2 en: At the remaining long cutoffs bound the individual prime-square variance around the observed unit-class mean by its diagonal plus half the power error.

theorem Conjectures.Cuts.Cut66cf51d54e22b34b54e4f2db
  (hBand : let C := fun (w : ℕ → ℝ) (X q : ℕ) => ∑ d ∈ Finset.Icc 1 ((X-1)/q), ∑ k ∈ Finset.range (X-q*d), w k * w (k+q*d)
    let U := fun (p k : ℕ) => if p ∣ k then 0 else ArithmeticFunction.vonMangoldt k
    let T := fun (p X : ℕ) => ∑ k ∈ (Finset.range X).filter (fun k => ¬ p ∣ k), ArithmeticFunction.vonMangoldt k
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N p X : ℕ, N₀ ≤ N → 2 ≤ N → p.Prime →
      N ≤ 4*(p^2)^2 → X ≤ N → (X:ℝ) ≤ (N:ℝ)^(3/4+η/4 : ℝ) →
      C (U p) X (p^2) - (T p X)^2 / (2*(p:ℝ)*((p:ℝ)-1)) ≤ (N:ℝ)^(1+η)/4)
  (hTail : let U := fun (p k : ℕ) => if p ∣ k then 0 else ArithmeticFunction.vonMangoldt k
    let T := fun (p X : ℕ) => ∑ k ∈ (Finset.range X).filter (fun k => ¬ p ∣ k), ArithmeticFunction.vonMangoldt k
    let M := fun (p X r : ℕ) => ∑ k ∈ (Finset.range X).filter (fun (k : ℕ) => HMod.hMod k (p^2) = r), U p k
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N p X : ℕ, N₀ ≤ N → 2 ≤ N → p.Prime →
      (p^2)^2 ≤ N → N ≤ 4*(p^2)^2 → X ≤ N → N^3 < X^4 →
      (N:ℝ)^(3/4+η/4 : ℝ) < (X:ℝ) →
      (∑ r ∈ (Finset.range (p^2)).filter (fun r => ¬ p ∣ r),
        (M p X r - T p X/((p:ℝ)*((p:ℝ)-1)))^2) ≤
      (∑ k ∈ Finset.range X, (U p k)^2) + (N:ℝ)^(1+η)/2) : (
have x1 : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun (x1 : ℕ → ℝ) (x2 x3 : ℕ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) ((x2 - (1 : ℕ)) / x3), ∑ x5 ∈ Finset.range (x2 - x3 * x4), x1 x5 * x1 (x5 + x3 * x4); have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) => (∑ x4 ∈ Finset.range x2 with ¬x3 ∣ x4, ArithmeticFunction.vonMangoldt x4) ^ (2 : ℕ) / ((2 : ℝ) * ↑x3 * (↑x3 - (1 : ℝ))); ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → (2 : ℕ) ≤ x6 → Nat.Prime x7 → (x7 ^ (2 : ℕ)) ^ (2 : ℕ) ≤ x6 → x6 ≤ (4 : ℕ) * (x7 ^ (2 : ℕ)) ^ (2 : ℕ) → ∀ x13 ≤ x6, x6 ^ (3 : ℕ) < x13 ^ (4 : ℕ) → x1 (fun (x16 : ℕ) => if x7 ∣ x16 then (0 : ℝ) else ArithmeticFunction.vonMangoldt x16) x13 (x7 ^ (2 : ℕ)) - x2 x13 x7 ≤ ↑x6 ^ ((1 : ℝ) + x3) / (4 : ℝ)
) := by
  -- Positive lags, the strict cutoff and the prime weight match the research desk.
  let corr (w : ℕ → ℝ) (X q : ℕ) :=
    ∑ d ∈ Icc 1 ((X-1)/q), ∑ k ∈ range (X-q*d), w k * w (k+q*d)

  let unitWeight (p k : ℕ) : ℝ := if p ∣ k then 0 else vonMangoldt k

  let mass (p X r : ℕ) : ℝ :=
    ∑ k ∈ (range X).filter (fun k => Nat.mod k (p^2) = r), unitWeight p k

  let total (p X : ℕ) : ℝ :=
    ∑ k ∈ (range X).filter (fun k => ¬ p ∣ k), vonMangoldt k

  let variance (p X : ℕ) : ℝ :=
    ∑ r ∈ (range (p^2)).filter (fun r => ¬ p ∣ r),
      (mass p X r - total p X / ((p:ℝ)*((p:ℝ)-1)))^2

  let diagonal (p X : ℕ) : ℝ :=
    ∑ k ∈ range X, (unitWeight p k)^2

  have unit_count (p : ℕ) (hp : p.Prime) :
      ((range (p^2)).filter (fun r => ¬ p ∣ r)).card = p*(p-1) := by
    have hset : (range (p^2)).filter (fun r => ¬ p ∣ r) =
        (range (p^2)).filter (fun r => (p^2).Coprime r) := by
      ext r
      simp only [mem_filter]
      exact and_congr_right fun _ => (hp.coprime_iff_not_dvd.symm.trans
        ⟨fun h => h.pow_left 2, fun h => h.of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0))⟩)
    rw [hset, ← Nat.totient_eq_card_coprime, Nat.totient_prime_pow_succ hp 1, pow_one]

  have zero_nonunit (p X r : ℕ) (hr : p ∣ r) : mass p X r = 0 := by
    apply sum_eq_zero
    intro k hk
    have he := (mem_filter.mp hk).2
    have hd : p ∣ Nat.mod k (p^2) := he.symm ▸ hr
    have hd' : p ∣ k := ((Nat.mod_modEq k (p^2)).dvd_iff (dvd_pow_self _ (by decide : 2 ≠ 0))).mp hd
    simp [unitWeight, hd']

  have center_sum (s : Finset ℕ) (f : ℕ → ℝ) (t : ℝ) :
      (∑ r ∈ s, (f r - t)^2) =
        (∑ r ∈ s, (f r)^2) - 2*(∑ r ∈ s, f r)*t + s.card*t^2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul,
      sum_const, nsmul_eq_mul]

  -- This identity is pointwise in p and X and makes no analytic assumptions.
  have exact_variance (p X : ℕ) (hp : p.Prime) :
      2 * (corr (unitWeight p) X (p^2) - (total p X)^2 / (2*(p:ℝ)*((p:ℝ)-1))) =
        variance p X - diagonal p X := by
    let S := (range (p^2)).filter (fun r => ¬ p ∣ r)
    have hsqpos : 0 < p^2 := pow_pos hp.pos 2
    have htotal : (∑ r ∈ range (p^2), mass p X r) = total p X := by
      dsimp only [mass]
      trans ∑ k ∈ range X, unitWeight p k
      · exact sum_fiberwise_of_maps_to (fun k (_ : k ∈ range X) =>
          show Nat.mod k (p^2) ∈ range (p^2) from mem_range.mpr (Nat.mod_lt k hsqpos)) _
      simp only [total, unitWeight, sum_filter]
      apply sum_congr rfl
      intro k _
      by_cases h : p ∣ k <;> simp [h]
    have restore (f : ℝ → ℝ) (hf : f 0 = 0) :
        (∑ r ∈ S, f (mass p X r)) = ∑ r ∈ range (p^2), f (mass p X r) := by
      apply sum_subset (filter_subset _ _)
      intro r hr hS
      have h : p ∣ r := by
        by_contra h
        exact hS (mem_filter.mpr ⟨hr,h⟩)
      rw [zero_nonunit p X r h, hf]
    have hm : (∑ r ∈ S, mass p X r) = total p X := (restore id rfl).trans htotal
    have hSecond := Conjectures.Cuts.Task99950cab5c8977334dbea5e5 (unitWeight p) X (p^2) hsqpos
    change (∑ r ∈ range (p^2), (mass p X r)^2) =
      diagonal p X + 2*corr (unitWeight p) X (p^2) at hSecond
    have hcard : (S.card : ℝ) = (p:ℝ)*((p:ℝ)-1) := by
      change (((range (p^2)).filter (fun r => ¬ p ∣ r)).card : ℝ) = _
      rw [unit_count p hp, Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    have hpR : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    change _ = (∑ r ∈ S, (mass p X r - total p X / ((p:ℝ)*((p:ℝ)-1)))^2) - _
    rw [center_sum, hm, restore (fun t => t^2) (by norm_num), hSecond, hcard]
    field_simp
    ring

  have bound_iff (p X : ℕ) (hp : p.Prime) (E : ℝ) :
      corr (unitWeight p) X (p^2) - (total p X)^2 / (2*(p:ℝ)*((p:ℝ)-1)) ≤ E/4 ↔
        variance p X ≤ diagonal p X + E/2 := by
    have h := exact_variance p X hp
    constructor <;> intro he <;> linarith
  intro C main η hη
  obtain ⟨B, hb⟩ := hBand η hη
  obtain ⟨V, hv⟩ := hTail η hη
  refine ⟨max B V, ?_⟩
  intro N p hN h2 hp hlo hhi X hX hlong
  by_cases hs : (X:ℝ) ≤ (N:ℝ)^(3/4+η/4 : ℝ)
  · exact hb N p X (by omega) h2 hp hhi hX hs
  · apply (bound_iff p X hp ((N:ℝ)^(1+η))).2
    exact hv N p X (by omega) h2 hp hlo hhi hX hlong (lt_of_not_ge hs)
