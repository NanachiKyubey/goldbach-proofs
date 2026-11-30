import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators Topology
open Filter

-- The modulus-30 comparison is due to xiaoshihou514.
-- https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/4479

/-- Among three consecutive odd numbers, one is coprime to 30. -/
private theorem exists_coprime_shift (a : ℕ) (ha : Nat.mod a 2 = 1) :
    ∃ j ∈ Finset.range 3, (a + 2 * j).Coprime 30 := by
  have residues : ∀ r : Fin 30, Nat.mod r.val 2 = 1 →
      ∃ j : Fin 3, (r.val + 2 * j.val).Coprime 30 := by decide
  let r : Fin 30 := ⟨HMod.hMod a (30 : ℕ), Nat.mod_lt a (by decide)⟩
  have hr : Nat.mod r.val 2 = 1 :=
    (Nat.mod_mod_of_dvd a (by decide : 2 ∣ 30)).trans ha
  obtain ⟨j, hj⟩ := residues r hr
  refine ⟨j.val, Finset.mem_range.mpr j.isLt, ?_⟩
  have hm : (HMod.hMod (a + 2 * j.val) (30 : ℕ) : ℕ) =
    HMod.hMod (r.val + 2 * j.val) (30 : ℕ) := by
    rw [Nat.add_mod a (2 * j.val) 30, Nat.add_mod r.val (2 * j.val) 30]
    simp [r]
  change Nat.gcd (a + 2 * j.val) 30 = 1
  calc
    Nat.gcd (a + 2 * j.val) 30 = Nat.gcd (r.val + 2 * j.val) 30 := by
      rw [Nat.gcd_comm (a + 2 * j.val) 30, Nat.gcd_comm (r.val + 2 * j.val) 30,
        Nat.gcd_rec 30 (a + 2 * j.val), Nat.gcd_rec 30 (r.val + 2 * j.val), hm]
    _ = 1 := hj

private theorem theta_bounds : ∃ K : ℕ, ∀ a : ℕ, K ≤ a →
    (3 / 4 : ℝ) * a ≤ Chebyshev.theta a ∧ Chebyshev.theta a ≤ (5 / 4 : ℝ) * a := by
  have limit : Tendsto (fun a : ℕ => Chebyshev.theta a / (a : ℝ)) atTop (𝓝 1) :=
    Chebyshev.tendsto_theta_div_atTop.comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.mp
  filter_upwards [limit.eventually_const_lt (show (3 / 4 : ℝ) < 1 by norm_num),
    limit.eventually_lt_const (show (1 : ℝ) < 5 / 4 by norm_num),
    eventually_ge_atTop (1 : ℕ)] with a hlo hhi ha
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  exact ⟨(le_div_iff₀ ha_pos).mp hlo.le, (div_le_iff₀ ha_pos).mp hhi.le⟩

private theorem theta_sub_eq_sum (a b : ℕ) (hab : a ≤ b) :
    Chebyshev.theta (b : ℝ) - Chebyshev.theta (a : ℝ) =
      ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log (p : ℝ) := by
  have expand (n : ℕ) : Chebyshev.theta (n : ℝ) =
      ∑ p ∈ Finset.Ioc 0 n, if p.Prime then Real.log (p : ℝ) else 0 := by
    simp [Chebyshev.theta, Finset.sum_filter]
  have split := Finset.sum_union (f := fun p : ℕ => if p.Prime then Real.log (p : ℝ) else 0)
    (Finset.Ioc_disjoint_Ioc_of_le (a := 0) (b := a) (c := a) (d := b) le_rfl)
  rw [Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hab] at split
  rw [expand, expand, split, Finset.sum_filter]
  ring

theorem Conjectures.Cuts.Task8ffdc3948dee7122ce13b3c9 :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → Even x3 →
      x1 * ↑x3 ≤ ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)) with
        (3 : ℕ) * x6 ≤ (2 : ℕ) * x3 ∧ (2 : ℕ) * x3 ≤ (6 : ℕ) * x6,
        ∑ x7 ∈ Finset.range (3 : ℕ), (if Nat.Prime x6 then Real.log ↑x6 else (0 : ℝ)) *
          if (x3 + (2 : ℕ) * x7 - (2 : ℕ) - x6).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ) := by
  obtain ⟨K, hK⟩ := theta_bounds
  refine ⟨1 / 16, by norm_num, 3 * max K 2, ?_⟩
  intro n hn h_even
  let a := n / 3
  have h_div : 3 * a ≤ n ∧ n ≤ 3 * a + 2 := by dsimp [a]; omega
  have haK : K ≤ a := by
    have := le_max_left K 2
    omega
  have ha2 : 2 ≤ a := by
    have := le_max_right K 2
    omega
  let primes := (Finset.Ioc a (2 * a)).filter Nat.Prime
  have mass : (a : ℝ) / 4 ≤ ∑ p ∈ primes, Real.log (p : ℝ) := by
    change (a : ℝ) / 4 ≤ ∑ p ∈ (Finset.Ioc a (2 * a)).filter Nat.Prime, Real.log (p : ℝ)
    rw [← theta_sub_eq_sum a (2 * a) (by omega)]
    have lower := (hK (2 * a) (by omega)).1
    have upper := (hK a haK).2
    push_cast at lower ⊢
    linarith
  let window := (Finset.range (n + 1)).filter (fun p => 3 * p ≤ 2 * n ∧ 2 * n ≤ 6 * p)
  let term (p j : ℕ) : ℝ := (if p.Prime then Real.log (p : ℝ) else 0) *
    (if (n + 2 * j - 2 - p).Coprime 30 then 15 / 4 else 0)
  have term_nonneg (p j : ℕ) : 0 ≤ term p j := by
    unfold term
    apply mul_nonneg
    · split_ifs
      · exact Real.log_natCast_nonneg p
      · exact le_rfl
    · split_ifs <;> norm_num
  have subset : primes ⊆ window := by
    intro p hp
    obtain ⟨hp_lower, hp_upper⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
  have log_le_row (p : ℕ) (hp : p ∈ primes) :
      Real.log (p : ℝ) ≤ ∑ j ∈ Finset.range 3, term p j := by
    obtain ⟨hp_mem, hp_prime⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp_lower, hp_upper⟩ := Finset.mem_Ioc.mp hp_mem
    have hn_even := Nat.even_iff.mp h_even
    have hp_odd := hp_prime.eq_two_or_odd.resolve_left (by omega)
    have h_room : p + 2 ≤ n := by omega
    have h_odd : Nat.mod (n - 2 - p) 2 = 1 := by
      change (HMod.hMod (n - 2 - p) (2 : ℕ) : ℕ) = 1
      omega
    obtain ⟨j, hj, hj_coprime⟩ := exists_coprime_shift (n - 2 - p) h_odd
    have hc : (n + 2 * j - 2 - p).Coprime 30 := by
      rw [show n + 2 * j - 2 - p = (n - 2 - p) + 2 * j by omega]
      exact hj_coprime
    calc
      Real.log (p : ℝ) ≤ term p j := by
        simp only [term, ite_eq_left hp_prime, ite_eq_left hc]
        linarith [Real.log_natCast_nonneg p]
      _ ≤ ∑ i ∈ Finset.range 3, term p i :=
        Finset.single_le_sum (f := term p) (fun i _ => term_nonneg p i) hj
  have hn_bound : (n : ℝ) ≤ 4 * (a : ℝ) := by exact_mod_cast (show n ≤ 4 * a by omega)
  change (1 / 16 : ℝ) * (n : ℝ) ≤ ∑ p ∈ window, ∑ j ∈ Finset.range 3, term p j
  calc
    (1 / 16 : ℝ) * (n : ℝ) ≤ (a : ℝ) / 4 := by linarith
    _ ≤ ∑ p ∈ primes, Real.log (p : ℝ) := mass
    _ ≤ ∑ p ∈ primes, ∑ j ∈ Finset.range 3, term p j := Finset.sum_le_sum log_le_row
    _ ≤ ∑ p ∈ window, ∑ j ∈ Finset.range 3, term p j :=
      Finset.sum_le_sum_of_subset_of_nonneg subset
        (fun p _ _ => Finset.sum_nonneg (fun j _ => term_nonneg p j))
