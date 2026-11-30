import Mathlib
import Conjectures.Goldbach.ContinuousParseval

open scoped BigOperators

/-!
# L-goldbach-cut-0e0ffd30f142132aba264387

Prime-power transfer on the frozen square-root band.

The difference between the prime exponential sum and the von Mangoldt exponential sum of
length `n` is the exponential sum with the weight `w k = [k prime]·log k − Λ k`, which is
supported on the proper prime powers `p^e`, `e ≥ 2`, and is bounded by `(log n)/2` there.
The band is contained in `(0,1]`, so by monotonicity of the set integral and the accepted
`Conjectures.Goldbach.ContinuousParseval` (integrated spectral energy = squared coefficient
mass on `[0,1]`), the integral is at most `∑_{k ≤ n} (w k)^2`.

Counting: the map `k ↦ (minFac k, factorization k (minFac k))` injects the proper prime
powers `≤ n` into `(range (√n + 1)) ×ˢ (range (log₂ n + 1))` (from `k = p^e` with `e ≥ 2`),
so that sum is at most `(√n + 1)(log₂ n + 1)(log n)^2 = o(n / log n)`.  The `o` is
supplied by `isLittleO_log_rpow_rpow_atTop`.
-/

namespace Conjectures.Cuts.Task0e0ffd30f142132aba264387_aux

noncomputable def w (k : ℕ) : ℝ :=
  (if Nat.Prime k then Real.log (k : ℝ) else 0) - ArithmeticFunction.vonMangoldt k

theorem w_of_prime {k : ℕ} (hk : k.Prime) : w k = 0 := by
  unfold w
  rw [ite_eq_left hk, ArithmeticFunction.vonMangoldt_apply_prime hk, sub_self]

theorem w_of_not_prime {k : ℕ} (hk : ¬ k.Prime) : w k = -ArithmeticFunction.vonMangoldt k := by
  unfold w
  rw [ite_eq_right hk, zero_sub]

/-- The proper prime powers up to `n`. -/
def S (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun k => ¬ k.Prime ∧ IsPrimePow k)

theorem sum_w_sq (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (w k) ^ 2 =
      ∑ k ∈ S n, (ArithmeticFunction.vonMangoldt k) ^ 2 := by
  have h1 : ∑ k ∈ Finset.range (n + 1), (w k) ^ 2 =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k.Prime),
        (ArithmeticFunction.vonMangoldt k) ^ 2 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k.Prime
    · rw [w_of_prime h]
      simp [h]
    · rw [w_of_not_prime h]
      simp [h]
  rw [h1]
  symm
  have hsub : S n ⊆ (Finset.range (n + 1)).filter (fun k => ¬ k.Prime) := by
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hk'.1, hk'.2.1⟩
  refine Finset.sum_subset hsub ?_
  intro k hk1 hk2
  have hk1' := Finset.mem_filter.mp hk1
  have hpp : ¬ IsPrimePow k := fun h => hk2 (Finset.mem_filter.mpr ⟨hk1'.1, hk1'.2, h⟩)
  rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, sq, mul_zero]

theorem card_S_le (n : ℕ) : (S n).card ≤ (Nat.sqrt n + 1) * (Nat.log 2 n + 1) := by
  classical
  let f : ℕ → ℕ × ℕ := fun k => (k.minFac, k.factorization k.minFac)
  let t : Finset (ℕ × ℕ) :=
    (Finset.range (Nat.sqrt n + 1)) ×ˢ (Finset.range (Nat.log 2 n + 1))
  have hmaps : Set.MapsTo f (S n : Set ℕ) (t : Set (ℕ × ℕ)) := by
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    have hn : k ≤ n := by have := Finset.mem_range.mp hk'.1; omega
    have hpp : IsPrimePow k := hk'.2.2
    have hnp : ¬ k.Prime := hk'.2.1
    have hp : k.minFac.Prime := Nat.minFac_prime hpp.ne_one
    have he : k.minFac ^ k.factorization k.minFac = k := hpp.minFac_pow_factorization_eq
    have he0 : k.factorization k.minFac ≠ 0 := by
      intro h0
      rw [h0] at he
      simp at he
      exact hpp.ne_one he.symm
    have he1 : k.factorization k.minFac ≠ 1 := by
      intro h1'
      rw [h1'] at he
      simp at he
      exact hnp (he ▸ hp)
    have he2 : 2 ≤ k.factorization k.minFac := by omega
    have hp2 : 2 ≤ k.minFac := hp.two_le
    have hsq : k.minFac ^ 2 ≤ n := by
      calc k.minFac ^ 2 ≤ k.minFac ^ k.factorization k.minFac :=
            Nat.pow_le_pow_right (by omega) he2
        _ = k := he
        _ ≤ n := hn
    have hlog : 2 ^ k.factorization k.minFac ≤ n := by
      calc 2 ^ k.factorization k.minFac ≤ k.minFac ^ k.factorization k.minFac :=
            Nat.pow_le_pow_left hp2 _
        _ = k := he
        _ ≤ n := hn
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    dsimp [f]
    refine ⟨Nat.lt_succ_of_le (Nat.le_sqrt'.mpr hsq), ?_⟩
    have hle := Nat.le_log_of_pow_le (by decide : 1 < 2) hlog
    omega
  have hinj : ((S n : Set ℕ)).InjOn f := by
    intro a ha b hb hab
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have hea : a.minFac ^ a.factorization a.minFac = a := ha'.2.2.minFac_pow_factorization_eq
    have heb : b.minFac ^ b.factorization b.minFac = b := hb'.2.2.minFac_pow_factorization_eq
    have h1 : a.minFac = b.minFac := congrArg Prod.fst hab
    have h2 : a.factorization a.minFac = b.factorization b.minFac := congrArg Prod.snd hab
    have h2' : a.factorization b.minFac = b.factorization b.minFac := by
      calc a.factorization b.minFac = a.factorization a.minFac := by rw [h1]
        _ = b.factorization b.minFac := h2
    rw [← hea, h1, h2', heb]
  calc (S n).card ≤ t.card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = (Nat.sqrt n + 1) * (Nat.log 2 n + 1) := by
      simp [t]

theorem term_le (n k : ℕ) (hk : k ∈ S n) :
    (ArithmeticFunction.vonMangoldt k) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 := by
  have hk' := Finset.mem_filter.mp hk
  have hn : k ≤ n := by have := Finset.mem_range.mp hk'.1; omega
  have hpp : IsPrimePow k := hk'.2.2
  have h0 : 0 ≤ ArithmeticFunction.vonMangoldt k := ArithmeticFunction.vonMangoldt_nonneg
  have h1 : ArithmeticFunction.vonMangoldt k ≤ Real.log (k : ℝ) :=
    ArithmeticFunction.vonMangoldt_le_log
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
    have : 1 < k := hpp.one_lt
    exact_mod_cast this.le
  have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2 : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log (by linarith) hkn
  nlinarith

theorem sum_bound (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (w k) ^ 2 ≤
      ((Nat.sqrt n : ℝ) + 1) * ((Nat.log 2 n : ℝ) + 1) * (Real.log (n : ℝ)) ^ 2 := by
  rw [sum_w_sq]
  calc ∑ k ∈ S n, (ArithmeticFunction.vonMangoldt k) ^ 2
      ≤ ∑ _k ∈ S n, (Real.log (n : ℝ)) ^ 2 := Finset.sum_le_sum (fun k hk => term_le n k hk)
    _ = ((S n).card : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Nat.sqrt n : ℝ) + 1) * ((Nat.log 2 n : ℝ) + 1) * (Real.log (n : ℝ)) ^ 2 := by
        have hc : ((S n).card : ℝ) ≤ ((Nat.sqrt n : ℝ) + 1) * ((Nat.log 2 n : ℝ) + 1) := by
          have := card_S_le n
          exact_mod_cast this
        have hnn : (0 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := sq_nonneg _
        nlinarith

theorem eventually_bound (x1 : ℝ) (hx1 : 0 < x1) :
    ∃ x3 : ℕ, ∀ n : ℕ, x3 ≤ n →
      ((Nat.sqrt n : ℝ) + 1) * ((Nat.log 2 n : ℝ) + 1) * (Real.log (n : ℝ)) ^ 2 ≤
        x1 * (n : ℝ) / max 1 (Real.log (n : ℝ)) := by
  have hlo : (fun x : ℝ => Real.log x ^ (4 : ℝ)) =o[Filter.atTop] fun x => x ^ (1 / 2 : ℝ) :=
    isLittleO_log_rpow_rpow_atTop 4 (by norm_num)
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      6 * (Real.log x) ^ 4 ≤ x1 * Real.sqrt x := by
    filter_upwards [(hlo.def (by positivity : 0 < x1 / 6)), Filter.eventually_ge_atTop (1 : ℝ)]
      with x hx hx1'
    have h1 : ‖Real.log x ^ (4 : ℝ)‖ = (Real.log x) ^ (4 : ℕ) := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)]
      exact Real.rpow_natCast _ 4
    have h2 : ‖x ^ (1 / 2 : ℝ)‖ = Real.sqrt x := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), ← Real.sqrt_eq_rpow]
    rw [h1, h2] at hx
    linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max (Nat.ceil N) 4, fun n hn => ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N ≤ (n : ℝ) := by
    have h1 : Nat.ceil N ≤ n := le_trans (le_max_left _ _) hn
    exact le_trans (Nat.le_ceil N) (by exact_mod_cast h1)
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : (4 : ℕ) ≤ n := hn4
    exact_mod_cast (by omega : 1 ≤ n)
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    linarith [Real.exp_one_lt_d9]
  have hlogpos : 0 < Real.log (n : ℝ) := by linarith
  have hmax : max (1 : ℝ) (Real.log (n : ℝ)) = Real.log (n : ℝ) := max_eq_right hlog1
  have hsq : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := Nat.sqrt_le' n
    exact_mod_cast this
  have hsqrt1 : 1 ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hn1
  have hA : (Nat.sqrt n : ℝ) + 1 ≤ 2 * Real.sqrt (n : ℝ) := by linarith
  have hk : (Nat.log 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have hn0' : n ≠ 0 := by omega
    have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0'
    have hle : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by exact_mod_cast hpow
    have hlog : Real.log ((2 : ℝ) ^ Nat.log 2 n) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    nlinarith
  have hB : (Nat.log 2 n : ℝ) + 1 ≤ 3 * Real.log (n : ℝ) := by linarith
  have hmain : 6 * (Real.log (n : ℝ)) ^ 4 ≤ x1 * Real.sqrt (n : ℝ) := hN (n : ℝ) hnN
  have hstep : 6 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 3 * Real.log (n : ℝ)
      ≤ x1 * (n : ℝ) := by
    calc 6 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 3 * Real.log (n : ℝ)
        = 6 * (Real.log (n : ℝ)) ^ 4 * Real.sqrt (n : ℝ) := by ring
      _ ≤ x1 * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_right hmain (Real.sqrt_nonneg _)
      _ = x1 * (n : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt hn0]
  have hL : ((Nat.sqrt n : ℝ) + 1) * ((Nat.log 2 n : ℝ) + 1) * (Real.log (n : ℝ)) ^ 2 ≤
      6 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 3 := by
    calc ((Nat.sqrt n : ℝ) + 1) * ((Nat.log 2 n : ℝ) + 1) * (Real.log (n : ℝ)) ^ 2
        ≤ (2 * Real.sqrt (n : ℝ)) * (3 * Real.log (n : ℝ)) * (Real.log (n : ℝ)) ^ 2 := by
          gcongr
      _ = 6 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 3 := by ring
  rw [hmax, le_div_iff₀ hlogpos]
  calc ((Nat.sqrt n : ℝ) + 1) * ((Nat.log 2 n : ℝ) + 1) * (Real.log (n : ℝ)) ^ 2 *
        Real.log (n : ℝ)
      ≤ 6 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 3 * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right hL hlogpos.le
    _ ≤ x1 * (n : ℝ) := hstep

end Conjectures.Cuts.Task0e0ffd30f142132aba264387_aux

open Conjectures.Cuts.Task0e0ffd30f142132aba264387_aux

theorem Conjectures.Cuts.Task0e0ffd30f142132aba264387 :
∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ (x4 : ℕ),         x3 ≤ x4 →           Even x4 →             have x7 : ℕ := Nat.log (2 : ℕ) (x4 + (2 : ℕ));             have x8 : ℕ := ⌊√(↑x4 : ℝ) / (↑x7 : ℝ) ^ (4 : ℕ)⌋₊;             have x9 : ℕ → ℕ → ℕ → Set ℝ := fun (x9 x10 x11 : ℕ) => {x12 : ℝ | |x12 - (↑x11 : ℝ) / (↑x10 : ℝ)| ≤ (↑((256 : ℕ) * x9 * x7 ^ (2 : ℕ)) : ℝ) / ((↑x10 : ℝ) * (↑x4 : ℝ))};             have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x10 ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ x11 ∈ x9 x10 x12 x13};             have x11 : Set ℝ := Set.Ioc (0 : ℝ) (1 : ℝ) ∩ (x10 x8 \ x10 ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊);             have x12 : ℝ → ℂ := fun (x12 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x12) : ℂ) * Complex.I);             have x13 : ℝ → ℂ := fun (x13 : ℝ) => ∑ x14 ∈ Finset.range (x4 + (1 : ℕ)), (↑(if Nat.Prime x14 then Real.log (↑x14 : ℝ) else (0 : ℝ)) : ℂ) * x12 ((↑x14 : ℝ) * x13);             have x14 : ℝ → ℂ := fun (x14 : ℝ) => ∑ x15 ∈ Finset.range (x4 + (1 : ℕ)), (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x15) : ℂ) * x12 ((↑x15 : ℝ) * x14);             ∫ (x15 : ℝ) in x11, ‖x13 x15 - x14 x15‖ ^ (2 : ℕ) ≤ x1 * (↑x4 : ℝ) / Max.max (1 : ℝ) (Real.log (↑x4 : ℝ)) := by
  intro x1 hx1
  obtain ⟨x3, hx3⟩ := eventually_bound x1 hx1
  refine ⟨x3, fun x4 hx4 _ => ?_⟩
  dsimp only
  let D : ℝ → ℂ := fun t => ∑ k ∈ Finset.range (x4 + 1),
    (↑(w k) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑k : ℝ) * t)) : ℂ) * Complex.I)
  have hD : ∀ t : ℝ,
      (∑ k ∈ Finset.range (x4 + 1),
          (↑(if Nat.Prime k then Real.log (↑k : ℝ) else (0 : ℝ)) : ℂ) *
            Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑k : ℝ) * t)) : ℂ) * Complex.I)) -
      (∑ k ∈ Finset.range (x4 + 1),
          (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) k) : ℂ) *
            Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑k : ℝ) * t)) : ℂ) * Complex.I)) =
      D t := by
    intro t
    dsimp only [D]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    unfold w
    push_cast
    ring
  have hfun : (fun t : ℝ =>
      ‖(∑ k ∈ Finset.range (x4 + 1),
          (↑(if Nat.Prime k then Real.log (↑k : ℝ) else (0 : ℝ)) : ℂ) *
            Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑k : ℝ) * t)) : ℂ) * Complex.I)) -
      (∑ k ∈ Finset.range (x4 + 1),
          (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) k) : ℂ) *
            Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑k : ℝ) * t)) : ℂ) * Complex.I))‖ ^ 2) =
      (fun t : ℝ => ‖D t‖ ^ 2) := by
    ext t
    rw [hD t]
  have hcont : Continuous (fun t : ℝ => ‖D t‖ ^ 2) := by
    dsimp only [D]
    fun_prop
  have hint : MeasureTheory.IntegrableOn (fun t : ℝ => ‖D t‖ ^ 2)
      (Set.Ioc (0 : ℝ) 1) MeasureTheory.volume :=
    (hcont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hparseval : (∫ t in (0 : ℝ)..1, ‖D t‖ ^ 2) = ∑ k ∈ Finset.range (x4 + 1), (w k) ^ 2 := by
    have h := Conjectures.Goldbach.ContinuousParseval x4 w
    simpa only [D] using h
  have hgen : ∀ s : Set ℝ, s ⊆ Set.Ioc (0 : ℝ) 1 →
      (∫ t in s, ‖D t‖ ^ 2) ≤ ∑ k ∈ Finset.range (x4 + 1), (w k) ^ 2 := by
    intro s hs
    calc (∫ t in s, ‖D t‖ ^ 2)
        ≤ ∫ t in Set.Ioc (0 : ℝ) 1, ‖D t‖ ^ 2 :=
          MeasureTheory.setIntegral_mono_set hint
            (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
            (Filter.Eventually.of_forall (fun x hx => hs hx))
      _ = ∫ t in (0 : ℝ)..1, ‖D t‖ ^ 2 := by
          rw [intervalIntegral.integral_of_le (by norm_num)]
      _ = ∑ k ∈ Finset.range (x4 + 1), (w k) ^ 2 := hparseval
  refine le_trans ?_ (le_trans (sum_bound x4) (hx3 x4 hx4))
  rw [hfun]
  exact hgen _ Set.inter_subset_left
