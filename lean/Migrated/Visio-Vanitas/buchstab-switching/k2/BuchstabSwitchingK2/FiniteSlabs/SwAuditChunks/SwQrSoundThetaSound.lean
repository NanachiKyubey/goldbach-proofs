import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrSoundArith
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrSoundThetaCheck
import BuchstabSwitchingK2.FiniteSlabs.PrimeBitmaskSieve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Soundness of Verified Chebyshev `θ(x)` & Mertens `S(x)` Tables on `[24.5, 178683908]`

Bridges the pure-Init kernel computations in `SwQrSoundTheta_00..12` and `SwQrSoundThetaCheck`
to exact Mathlib real-valued bounds on:
- `primeRecipSum x = ∑_{p ≤ x} 1/p` and `primeRecipSumLeft x = ∑_{p < x} 1/p` on `[24.5, 163844]`;
- `Chebyshev.theta x` and `thetaLeft x = ∑_{p < x} log p` on `[2980, 163844]` (constant `199/5000`)
  and `[163844, 178683908]` (constant `1/50`, covering up to `> e^19`).
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

private lemma SW18_pos_z : (0 : ℤ) < SW18 := by norm_num [SW18]
private lemma SW18_nonneg_z : (0 : ℤ) ≤ SW18 := SW18_pos_z.le
private lemma SW18_NAT_pos : 0 < SW18_NAT := by norm_num [SW18_NAT]

/-! ## Section 1: Exact Real Prime-Sum Definitions & Monotonicity Helpers -/

/-- Exact Mertens prime-reciprocal sum `S(x) = ∑_{p ≤ x} 1/p`. -/
noncomputable def primeRecipSum (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Iic (Nat.floor x)).filter Nat.Prime, (1 / (p : ℝ))

/-- Left-limit Mertens sum `S(x⁻) = ∑_{p < x} 1/p`. -/
noncomputable def primeRecipSumLeft (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Iio (Nat.ceil x)).filter Nat.Prime, (1 / (p : ℝ))

/-- Left-limit Chebyshev `θ(x⁻) = ∑_{p < x} log p`. -/
noncomputable def thetaLeft (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Iio (Nat.ceil x)).filter Nat.Prime, Real.log (p : ℝ)

/-- Exact count of odd primes `2*k + 1` for `k ∈ [L, L + W)`. -/
def oddPrimeCount (L W : ℕ) : ℕ :=
  ((Finset.Ico L (L + W)).filter (fun k => (2 * k + 1).Prime)).card

theorem theta_eq_sum_primes (x : ℝ) (_hx : 0 ≤ x) :
    Chebyshev.theta x = ∑ p ∈ (Finset.Iic (Nat.floor x)).filter Nat.Prime, Real.log (p : ℝ) := by
  unfold Chebyshev.theta
  congr 1

theorem theta_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Chebyshev.theta x ≤ Chebyshev.theta y := by
  rw [theta_eq_sum_primes x hx, theta_eq_sum_primes y (hx.trans hxy)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Iic] at hp ⊢
    exact ⟨hp.1.trans (Nat.floor_mono hxy), hp.2⟩
  · intro p hp _
    exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)

theorem primeRecipSum_mono {x y : ℝ} (hxy : x ≤ y) :
    primeRecipSum x ≤ primeRecipSum y := by
  unfold primeRecipSum
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Iic] at hp ⊢
    exact ⟨hp.1.trans (Nat.floor_mono hxy), hp.2⟩
  · intro p _ _; positivity

theorem primeRecipSumLeft_le_primeRecipSum (x : ℝ) :
    primeRecipSumLeft x ≤ primeRecipSum x := by
  unfold primeRecipSumLeft primeRecipSum
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Iio, Finset.mem_Iic] at hp ⊢
    refine ⟨?_, hp.2⟩
    by_cases hx : 0 ≤ x
    · exact Nat.le_floor ((Nat.lt_ceil.mp hp.1).le)
    · have hc : Nat.ceil x = 0 := Nat.ceil_eq_zero.mpr (le_of_not_ge hx)
      lia
  · intro p _ _; positivity

theorem primeRecipSum_le_primeRecipSumLeft {a x : ℝ} (ha0 : 0 ≤ a) (ha : a < x) :
    primeRecipSum a ≤ primeRecipSumLeft x := by
  unfold primeRecipSum primeRecipSumLeft
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Iio] at hp ⊢
    exact ⟨Nat.lt_ceil.mpr (lt_of_le_of_lt ((Nat.le_floor_iff ha0).mp hp.1) ha), hp.2⟩
  · intro p _ _; positivity

theorem thetaLeft_le_theta {x : ℝ} (hx : 0 ≤ x) :
    thetaLeft x ≤ Chebyshev.theta x := by
  rw [theta_eq_sum_primes x hx]; unfold thetaLeft
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Iio, Finset.mem_Iic] at hp ⊢
    exact ⟨Nat.le_floor ((Nat.lt_ceil.mp hp.1).le), hp.2⟩
  · intro p hp _
    exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)

theorem theta_le_thetaLeft {a x : ℝ} (ha : 0 ≤ a) (hax : a < x) :
    Chebyshev.theta a ≤ thetaLeft x := by
  rw [theta_eq_sum_primes a ha]; unfold thetaLeft
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Iio] at hp ⊢
    exact ⟨Nat.lt_ceil.mpr (lt_of_le_of_lt ((Nat.le_floor_iff ha).mp hp.1) hax), hp.2⟩
  · intro p hp _
    exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)

theorem primeRecipSumLeft_eq_of_nat (n : ℕ) (hn : ¬ n.Prime) :
    primeRecipSumLeft (n : ℝ) = primeRecipSum (n : ℝ) := by
  unfold primeRecipSumLeft primeRecipSum
  congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_Iio, Finset.mem_Iic, Nat.ceil_natCast, Nat.floor_natCast]
  constructor
  · intro ⟨hlt, hp⟩; exact ⟨hlt.le, hp⟩
  · intro ⟨hle, hp⟩
    refine ⟨lt_of_le_of_ne hle ?_, hp⟩
    rintro rfl; exact hn hp

theorem thetaLeft_eq_of_nat (n : ℕ) (hn : ¬ n.Prime) :
    thetaLeft (n : ℝ) = Chebyshev.theta (n : ℝ) := by
  rw [theta_eq_sum_primes (n : ℝ) (Nat.cast_nonneg n)]
  unfold thetaLeft
  congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_Iio, Finset.mem_Iic, Nat.ceil_natCast, Nat.floor_natCast]
  constructor
  · intro ⟨hlt, hp⟩; exact ⟨hlt.le, hp⟩
  · intro ⟨hle, hp⟩
    refine ⟨lt_of_le_of_ne hle ?_, hp⟩
    rintro rfl; exact hn hp

theorem primeRecipSumLeft_nat_eq_pred {n : ℕ} (hn : 1 ≤ n) :
    primeRecipSumLeft (n : ℝ) = primeRecipSum ((n - 1 : ℕ) : ℝ) := by
  unfold primeRecipSumLeft primeRecipSum
  congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_Iio, Finset.mem_Iic, Nat.ceil_natCast, Nat.floor_natCast]
  exact ⟨fun ⟨h, hp⟩ => ⟨by lia, hp⟩, fun ⟨h, hp⟩ => ⟨by lia, hp⟩⟩

theorem thetaLeft_nat_eq_pred {n : ℕ} (hn : 1 ≤ n) :
    thetaLeft (n : ℝ) = Chebyshev.theta ((n - 1 : ℕ) : ℝ) := by
  rw [theta_eq_sum_primes _ (Nat.cast_nonneg _)]
  unfold thetaLeft
  congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_Iio, Finset.mem_Iic, Nat.ceil_natCast, Nat.floor_natCast]
  exact ⟨fun ⟨h, hp⟩ => ⟨by lia, hp⟩, fun ⟨h, hp⟩ => ⟨by lia, hp⟩⟩

private lemma not_prime_two_mul {m : ℕ} (hm : 2 ≤ m) : ¬ (2 * m).Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd 2 ⟨m, rfl⟩ with h | h <;> lia

theorem primeRecipSum_step_odd (pos : ℕ) (hpos : 1 ≤ pos) :
    primeRecipSum ((2 * pos + 1 : ℕ) : ℝ) =
      primeRecipSum ((2 * pos : ℕ) : ℝ) +
      (if (2 * pos + 1).Prime then 1 / ((2 * pos + 1 : ℕ) : ℝ) else 0) ∧
    primeRecipSum ((2 * pos + 2 : ℕ) : ℝ) = primeRecipSum ((2 * pos + 1 : ℕ) : ℝ) := by
  constructor
  · unfold primeRecipSum
    simp only [Nat.floor_natCast]
    have hset : (Finset.Iic (2 * pos + 1)).filter Nat.Prime =
        (if (2 * pos + 1).Prime then insert (2 * pos + 1) ((Finset.Iic (2 * pos)).filter Nat.Prime)
         else (Finset.Iic (2 * pos)).filter Nat.Prime) := by
      split_ifs with hp
      · ext q; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_insert]
        constructor
        · intro ⟨hq, hqp⟩
          rcases eq_or_lt_of_le hq with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨by lia, hqp⟩
        · rintro (rfl | ⟨hq, hqp⟩)
          · exact ⟨le_rfl, hp⟩
          · exact ⟨by lia, hqp⟩
      · ext q; simp only [Finset.mem_filter, Finset.mem_Iic]
        constructor
        · intro ⟨hq, hqp⟩
          refine ⟨?_, hqp⟩
          by_contra hgt; have : q = 2 * pos + 1 := by lia
          subst this; exact hp hqp
        · intro ⟨hq, hqp⟩; exact ⟨by lia, hqp⟩
    rw [hset]
    split_ifs with hp
    · rw [Finset.sum_insert (by simp), add_comm]
    · simp
  · unfold primeRecipSum
    simp only [Nat.floor_natCast]
    congr 1; ext q
    simp only [Finset.mem_filter, Finset.mem_Iic]
    constructor
    · intro ⟨hq, hqp⟩
      refine ⟨?_, hqp⟩
      by_contra hgt
      have hqeq : q = 2 * pos + 2 := by lia
      subst hqeq
      exact not_prime_two_mul (m := pos + 1) (by lia) (by simpa [show 2 * (pos + 1) = 2 * pos + 2 by ring] using hqp)
    · intro ⟨hq, hqp⟩; exact ⟨by lia, hqp⟩

theorem theta_step_odd (pos : ℕ) (hpos : 1 ≤ pos) :
    Chebyshev.theta ((2 * pos + 1 : ℕ) : ℝ) =
      Chebyshev.theta ((2 * pos : ℕ) : ℝ) +
      (if (2 * pos + 1).Prime then Real.log ((2 * pos + 1 : ℕ) : ℝ) else 0) ∧
    Chebyshev.theta ((2 * pos + 2 : ℕ) : ℝ) = Chebyshev.theta ((2 * pos + 1 : ℕ) : ℝ) := by
  rw [theta_eq_sum_primes _ (Nat.cast_nonneg _), theta_eq_sum_primes _ (Nat.cast_nonneg _),
      theta_eq_sum_primes _ (Nat.cast_nonneg _)]
  simp only [Nat.floor_natCast]
  constructor
  · have hset : (Finset.Iic (2 * pos + 1)).filter Nat.Prime =
        (if (2 * pos + 1).Prime then insert (2 * pos + 1) ((Finset.Iic (2 * pos)).filter Nat.Prime)
         else (Finset.Iic (2 * pos)).filter Nat.Prime) := by
      split_ifs with hp
      · ext q; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_insert]
        constructor
        · intro ⟨hq, hqp⟩
          rcases eq_or_lt_of_le hq with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨by lia, hqp⟩
        · rintro (rfl | ⟨hq, hqp⟩)
          · exact ⟨le_rfl, hp⟩
          · exact ⟨by lia, hqp⟩
      · ext q; simp only [Finset.mem_filter, Finset.mem_Iic]
        constructor
        · intro ⟨hq, hqp⟩
          refine ⟨?_, hqp⟩
          by_contra hgt; have : q = 2 * pos + 1 := by lia
          subst this; exact hp hqp
        · intro ⟨hq, hqp⟩; exact ⟨by lia, hqp⟩
    rw [hset]
    split_ifs with hp
    · rw [Finset.sum_insert (by simp), add_comm]
    · simp
  · congr 1; ext q
    simp only [Finset.mem_filter, Finset.mem_Iic]
    constructor
    · intro ⟨hq, hqp⟩
      refine ⟨?_, hqp⟩
      by_contra hgt
      have hqeq : q = 2 * pos + 2 := by lia
      subst hqeq
      exact not_prime_two_mul (m := pos + 1) (by lia) (by simpa [show 2 * (pos + 1) = 2 * pos + 2 by ring] using hqp)
    · intro ⟨hq, hqp⟩; exact ⟨by lia, hqp⟩

theorem theta_diff_block {L W : ℕ} (hL : 1 ≤ L) (hW : 0 < W) :
    (oddPrimeCount L W : ℝ) * Real.log ((2 * L : ℕ) : ℝ) ≤
      Chebyshev.theta ((2 * (L + W) : ℕ) : ℝ) - Chebyshev.theta ((2 * L : ℕ) : ℝ) ∧
    Chebyshev.theta ((2 * (L + W) : ℕ) : ℝ) - Chebyshev.theta ((2 * L : ℕ) : ℝ) ≤
      (oddPrimeCount L W : ℝ) * Real.log ((2 * (L + W) : ℕ) : ℝ) := by
  rw [theta_eq_sum_primes _ (Nat.cast_nonneg _), theta_eq_sum_primes _ (Nat.cast_nonneg _)]
  simp only [Nat.floor_natCast]
  have hsub : (Finset.Iic (2 * L)).filter Nat.Prime ⊆ (Finset.Iic (2 * (L + W))).filter Nat.Prime := by
    intro p hp; simp only [Finset.mem_filter, Finset.mem_Iic] at hp ⊢; exact ⟨by lia, hp.2⟩
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  have hdiff_eq : ∑ p ∈ (Finset.Iic (2 * (L + W))).filter Nat.Prime \ (Finset.Iic (2 * L)).filter Nat.Prime,
        Real.log (p : ℝ) =
      ∑ k ∈ (Finset.Ico L (L + W)).filter (fun k => (2 * k + 1).Prime),
        Real.log ((2 * k + 1 : ℕ) : ℝ) := by
    symm
    refine Finset.sum_nbij (fun k => 2 * k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Iic]
      exact ⟨⟨by lia, hk.2⟩, fun h => by lia⟩
    · intro k1 _ k2 _ h; lia
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Iic] at hp
      have hgt : 2 * L < p := by by_contra hle; exact hp.2 ⟨by lia, hp.1.2⟩
      have hodd : p % 2 = 1 := by
        rcases hp.1.2.eq_two_or_odd with rfl | h
        · lia
        · exact h
      refine ⟨p / 2, ?_, by lia⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
      have hp_eq : 2 * (p / 2) + 1 = p := by lia
      rw [hp_eq]; exact ⟨⟨by lia, by lia⟩, hp.1.2⟩
    · intro _ _; rfl
  rw [hdiff_eq]; unfold oddPrimeCount
  constructor
  · calc (((Finset.Ico L (L + W)).filter (fun k => (2 * k + 1).Prime)).card : ℝ) * Real.log ((2 * L : ℕ) : ℝ)
        = ∑ _k ∈ (Finset.Ico L (L + W)).filter (fun k => (2 * k + 1).Prime), Real.log ((2 * L : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun k hk => by
            have hkL := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).1
            exact Real.log_le_log (by exact_mod_cast (show 0 < 2 * L by lia)) (by exact_mod_cast (show 2 * L ≤ 2 * k + 1 by lia))
  · calc _ ≤ ∑ _k ∈ (Finset.Ico L (L + W)).filter (fun k => (2 * k + 1).Prime), Real.log ((2 * (L + W) : ℕ) : ℝ) :=
            Finset.sum_le_sum fun k hk => by
              have hkR := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).2
              exact Real.log_le_log (by exact_mod_cast (show 0 < 2 * k + 1 by lia)) (by exact_mod_cast (show 2 * k + 1 ≤ 2 * (L + W) by lia))
      _ = (((Finset.Ico L (L + W)).filter (fun k => (2 * k + 1).Prime)).card : ℝ) * Real.log ((2 * (L + W) : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]

theorem primeRecipSum_diff_block {L W : ℕ} (hL : 1 ≤ L) (hW : 0 < W) :
    (oddPrimeCount L W : ℝ) / ((2 * (L + W) - 1 : ℕ) : ℝ) ≤
      primeRecipSum ((2 * (L + W) : ℕ) : ℝ) - primeRecipSum ((2 * L : ℕ) : ℝ) ∧
    primeRecipSum ((2 * (L + W) : ℕ) : ℝ) - primeRecipSum ((2 * L : ℕ) : ℝ) ≤
      (oddPrimeCount L W : ℝ) / ((2 * L + 1 : ℕ) : ℝ) := by
  unfold primeRecipSum
  simp only [Nat.floor_natCast]
  have hsub : (Finset.Iic (2 * L)).filter Nat.Prime ⊆ (Finset.Iic (2 * (L + W))).filter Nat.Prime := by
    intro p hp; simp only [Finset.mem_filter, Finset.mem_Iic] at hp ⊢; exact ⟨by lia, hp.2⟩
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  have hdiff_eq : ∑ p ∈ (Finset.Iic (2 * (L + W))).filter Nat.Prime \ (Finset.Iic (2 * L)).filter Nat.Prime,
        (1 / (p : ℝ)) =
      ∑ k ∈ (Finset.Ico L (L + W)).filter (fun k => (2 * k + 1).Prime),
        (1 / ((2 * k + 1 : ℕ) : ℝ)) := by
    symm
    refine Finset.sum_nbij (fun k => 2 * k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Iic]
      exact ⟨⟨by lia, hk.2⟩, fun h => by lia⟩
    · intro k1 _ k2 _ h; lia
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Iic] at hp
      have hgt : 2 * L < p := by by_contra hle; exact hp.2 ⟨by lia, hp.1.2⟩
      have hodd : p % 2 = 1 := by
        rcases hp.1.2.eq_two_or_odd with rfl | h
        · lia
        · exact h
      refine ⟨p / 2, ?_, by lia⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
      have hp_eq : 2 * (p / 2) + 1 = p := by lia
      rw [hp_eq]; exact ⟨⟨by lia, by lia⟩, hp.1.2⟩
    · intro _ _; rfl
  rw [hdiff_eq]; unfold oddPrimeCount
  constructor
  · calc (((Finset.Ico L (L + W)).filter (fun k => (2 * k + 1).Prime)).card : ℝ) / ((2 * (L + W) - 1 : ℕ) : ℝ)
        = ∑ _k ∈ (Finset.Ico L (L + W)).filter (fun k => (2 * k + 1).Prime), (1 / ((2 * (L + W) - 1 : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ _ := Finset.sum_le_sum fun k hk => by
            have hkR := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).2
            exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < 2 * k + 1 by lia))
              (by exact_mod_cast (show 2 * k + 1 ≤ 2 * (L + W) - 1 by lia))
  · calc _ ≤ ∑ _k ∈ (Finset.Ico L (L + W)).filter (fun k => (2 * k + 1).Prime), (1 / ((2 * L + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun k hk => by
              have hkL := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).1
              exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < 2 * L + 1 by lia))
                (by exact_mod_cast (show 2 * L + 1 ≤ 2 * k + 1 by lia))
      _ = (((Finset.Ico L (L + W)).filter (fun k => (2 * k + 1).Prime)).card : ℝ) / ((2 * L + 1 : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- `t ↦ (log t) / √t` is antitone on `[8, ∞)` (`e^2 < 8`). -/
theorem log_div_sqrt_antitone {x y : ℝ} (hx : 8 ≤ x) (hxy : x ≤ y) :
    Real.log y / Real.sqrt y ≤ Real.log x / Real.sqrt x := by
  have he2 : Real.exp 2 ≤ 8 := by
    have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hanti : AntitoneOn (fun t : ℝ => Real.log t / Real.sqrt t) (Set.Ici (Real.exp 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici (Real.exp 2)) ?_ ?_ ?_
    · intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 2) ht
      exact ((Real.hasDerivAt_log ht_pos.ne').div (Real.hasDerivAt_sqrt ht_pos.ne')
        (Real.sqrt_pos.mpr ht_pos).ne').continuousAt.continuousWithinAt
    · intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 2) (le_of_lt (by simpa [interior_Ici] using ht))
      exact ((Real.hasDerivAt_log ht_pos.ne').div (Real.hasDerivAt_sqrt ht_pos.ne')
        (Real.sqrt_pos.mpr ht_pos).ne').differentiableAt.differentiableWithinAt
    · intro t ht
      have ht_gt : Real.exp 2 < t := by simpa [interior_Ici] using ht
      have ht_pos : 0 < t := (Real.exp_pos 2).trans ht_gt
      have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
      have hd : HasDerivAt (fun u : ℝ => Real.log u / Real.sqrt u)
          ((t⁻¹ * Real.sqrt t - Real.log t * (1 / (2 * Real.sqrt t))) / (Real.sqrt t) ^ 2) t :=
        (Real.hasDerivAt_log ht_pos.ne').div (Real.hasDerivAt_sqrt ht_pos.ne') hsq_pos.ne'
      rw [hd.deriv]
      simp only [one_div]
      have hlog_ge : 2 ≤ Real.log t := by
        rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) ht_gt.le
      have hnum : t⁻¹ * Real.sqrt t - Real.log t * (2 * Real.sqrt t)⁻¹ ≤ 0 := by
        have h1 : t⁻¹ * Real.sqrt t = (Real.sqrt t)⁻¹ := by
          calc t⁻¹ * Real.sqrt t
              = (Real.sqrt t * Real.sqrt t)⁻¹ * Real.sqrt t := by rw [Real.mul_self_sqrt ht_pos.le]
            _ = (Real.sqrt t)⁻¹ := by field_simp [hsq_pos.ne']
        rw [h1]
        have h2 : Real.log t * (2 * Real.sqrt t)⁻¹ = (Real.log t / 2) * (Real.sqrt t)⁻¹ := by ring
        rw [h2]
        nlinarith [inv_pos.mpr hsq_pos]
      exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg _)
  exact hanti (le_trans he2 hx) (le_trans he2 (hx.trans hxy)) hxy

/-! ## Section 2: Wide-SWAR Popcount & `extractCounts` Soundness -/

private lemma testBit_add_mul_two_pow {a b s k : ℕ} (ha : a < 2 ^ s) :
    (a + b * 2 ^ s).testBit k = if k < s then a.testBit k else b.testBit (k - s) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  split_ifs with hk
  · have hpow : 2 ^ s = 2 ^ k * 2 ^ (s - k) := by rw [← pow_add, Nat.add_sub_of_le hk.le]
    have hdiv : (a + b * 2 ^ s) / 2 ^ k = a / 2 ^ k + b * 2 ^ (s - k) := by
      rw [hpow, ← mul_assoc, mul_comm b (2 ^ k), mul_assoc, Nat.add_mul_div_left _ _ (pow_pos two_pos k)]
    rw [hdiv]
    have heven : 2 ∣ 2 ^ (s - k) := dvd_pow_self 2 (by lia)
    rcases heven with ⟨q, hq⟩
    rw [hq, show b * (2 * q) = 2 * (b * q) by ring, Nat.add_mul_mod_self_left]
  · have hks : s ≤ k := Nat.le_of_not_lt hk
    have hpow : 2 ^ k = 2 ^ s * 2 ^ (k - s) := by rw [← pow_add, Nat.add_sub_of_le hks]
    have hdiv1 : (a + b * 2 ^ s) / 2 ^ s = b := by
      rw [Nat.add_mul_div_right _ _ (pow_pos two_pos s), Nat.div_eq_of_lt ha, zero_add]
    rw [hpow, ← Nat.div_div_eq_div_mul, hdiv1]

private lemma repMask_spec : ∀ (d w m : ℕ), 0 < w → m < 2 ^ w →
    repMask d w m < 2 ^ (w * 2 ^ d) ∧
    ∀ k < w * 2 ^ d, (repMask d w m).testBit k = m.testBit (k % w)
  | 0, w, m, _, hm => by
    simp only [repMask, pow_zero, mul_one]
    exact ⟨hm, fun k hk => by rw [Nat.mod_eq_of_lt hk]⟩
  | d + 1, w, m, hw, hm => by
    dsimp only [repMask]
    have hm_shift : m ||| (m <<< w) = m + m * 2 ^ w := by
      rw [Nat.shiftLeft_eq]
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_or, testBit_add_mul_two_pow hm, Nat.testBit_mul_two_pow]
      split_ifs with hk
      · simp [hk]
      · have hmk : m.testBit k = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right two_pos (Nat.le_of_not_lt hk)))
        simp [hmk, Nat.le_of_not_lt hk]
    have hm'lt : m ||| (m <<< w) < 2 ^ (2 * w) := by
      rw [hm_shift, show 2 ^ (2 * w) = 2 ^ w * 2 ^ w by rw [← pow_add, two_mul]]
      have h1 : m + 1 ≤ 2 ^ w := hm
      nlinarith [pow_pos (by decide : 0 < 2) w]
    have ih := repMask_spec d (2 * w) (m ||| (m <<< w)) (by lia) hm'lt
    have heq : 2 * w * 2 ^ d = w * 2 ^ (d + 1) := by rw [pow_succ]; ring
    rw [heq] at ih
    refine ⟨ih.1, fun k hk => ?_⟩
    rw [ih.2 k hk, hm_shift, testBit_add_mul_two_pow hm]
    have hmod_lt : k % (2 * w) < 2 * w := Nat.mod_lt k (by lia)
    split_ifs with hlt
    · congr 1
      have h1 : (k % (2 * w)) % w = k % w := Nat.mod_mod_of_dvd k (dvd_mul_left w 2)
      rw [← h1, Nat.mod_eq_of_lt hlt]
    · congr 1
      have hge : w ≤ k % (2 * w) := Nat.le_of_not_lt hlt
      have h1 : (k % (2 * w)) % w = k % w := Nat.mod_mod_of_dvd k (dvd_mul_left w 2)
      symm; rw [← h1, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by lia)]

private def packPow (W : ℕ) (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, f j * (2 ^ W) ^ j

private lemma packPow_add (W n : ℕ) (f g : ℕ → ℕ) :
    packPow W n f + packPow W n g = packPow W n (fun j => f j + g j) := by
  unfold packPow
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma packPow_lt {W : ℕ} : ∀ {n : ℕ} {f : ℕ → ℕ},
    (∀ j < n, f j < 2 ^ W) → packPow W n f < 2 ^ (n * W)
  | 0, f, _ => by simp [packPow]
  | n + 1, f, hf => by
    unfold packPow
    rw [Finset.sum_range_succ]
    have hprev : packPow W n f < 2 ^ (n * W) := packPow_lt (fun j hj => hf j (Nat.lt_succ_of_lt hj))
    have hfn : f n + 1 ≤ 2 ^ W := hf n (Nat.lt_succ_self n)
    have hpow : (2 ^ W) ^ n = 2 ^ (n * W) := by rw [← pow_mul, mul_comm]
    have hpow2 : 2 ^ ((n + 1) * W) = 2 ^ W * 2 ^ (n * W) := by
      rw [Nat.succ_mul, pow_add, mul_comm]
    rw [hpow, hpow2]
    change packPow W n f + f n * 2 ^ (n * W) < 2 ^ W * 2 ^ (n * W)
    nlinarith [pow_pos (by decide : 0 < 2) (n * W)]

private lemma packPow_testBit {W : ℕ} (hW : 0 < W) : ∀ {n : ℕ} {f : ℕ → ℕ},
    (∀ j < n, f j < 2 ^ W) → ∀ k : ℕ,
      (packPow W n f).testBit k = if k / W < n then (f (k / W)).testBit (k % W) else false
  | 0, f, _, k => by simp [packPow]
  | n + 1, f, hf, k => by
    have hprev_lt : packPow W n f < 2 ^ (n * W) := packPow_lt (fun j hj => hf j (Nat.lt_succ_of_lt hj))
    have heq : packPow W (n + 1) f = packPow W n f + f n * 2 ^ (n * W) := by
      unfold packPow; rw [Finset.sum_range_succ, ← pow_mul, mul_comm W n]
    rw [heq, testBit_add_mul_two_pow hprev_lt]
    by_cases hkn : k < n * W
    · have hdiv_lt : k / W < n := (Nat.div_lt_iff_lt_mul hW).mpr hkn
      have hdiv_lt' : k / W < n + 1 := Nat.lt_succ_of_lt hdiv_lt
      simp only [hkn, hdiv_lt', ↓reduceIte]
      rw [packPow_testBit hW (fun j hj => hf j (Nat.lt_succ_of_lt hj)) k]
      simp only [hdiv_lt, ↓reduceIte]
    · simp only [hkn, ↓reduceIte]
      by_cases hdiv : k / W < n + 1
      · simp only [hdiv, ↓reduceIte]
        have hge : n * W ≤ k := Nat.le_of_not_lt hkn
        have hq : k / W = n := by
          have h1 : n ≤ k / W := (Nat.le_div_iff_mul_le hW).mpr hge
          lia
        have hsub : k - n * W = k % W := by
          have := Nat.div_add_mod k W
          rw [hq, mul_comm] at this; lia
        rw [hq, hsub]
      · simp only [hdiv, ↓reduceIte]
        have hge : (n + 1) * W ≤ k := by
          have : n + 1 ≤ k / W := Nat.le_of_not_lt hdiv
          calc (n + 1) * W ≤ (k / W) * W := Nat.mul_le_mul_right W this
            _ ≤ k := by rw [mul_comm]; exact Nat.mul_div_le k W
        have hWle : W ≤ k - n * W := by rw [Nat.succ_mul] at hge; lia
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (hf n (Nat.lt_succ_self n)) (Nat.pow_le_pow_right two_pos hWle))

private lemma swarStep_packPow {w m : ℕ} (hw : 0 < w) {mask : ℕ} {f : ℕ → ℕ}
    (hf : ∀ j < 2 * m, f j < 2 ^ w)
    (hm_lt : mask < 2 ^ (2 * m * w))
    (hm_bit : ∀ k < 2 * m * w, mask.testBit k = decide (k % (2 * w) < w)) :
    swarStep w mask (packPow w (2 * m) f) =
      packPow (2 * w) m (fun j => f (2 * j) + f (2 * j + 1)) := by
  unfold swarStep
  rw [← packPow_add]
  have hf_even : ∀ j < m, f (2 * j) < 2 ^ (2 * w) := fun j hj =>
    lt_of_lt_of_le (hf (2 * j) (by lia)) (Nat.pow_le_pow_right two_pos (by lia))
  have hf_odd : ∀ j < m, f (2 * j + 1) < 2 ^ (2 * w) := fun j hj =>
    lt_of_lt_of_le (hf (2 * j + 1) (by lia)) (Nat.pow_le_pow_right two_pos (by lia))
  have h1 : packPow w (2 * m) f &&& mask = packPow (2 * w) m (fun j => f (2 * j)) := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, packPow_testBit hw hf k, packPow_testBit (by lia : 0 < 2 * w) hf_even k]
    by_cases hk : k < 2 * m * w
    · rw [hm_bit k hk]
      have hdiv_lt : k / (2 * w) < m := by
        rw [Nat.div_lt_iff_lt_mul (by lia : 0 < 2 * w)]; lia
      have hdiv_w : k / w < 2 * m := by
        rw [Nat.div_lt_iff_lt_mul hw]; lia
      simp only [hdiv_w, hdiv_lt, ↓reduceIte]
      by_cases hmod : k % (2 * w) < w
      · have hq : k / w = 2 * (k / (2 * w)) := by
          have hd := Nat.div_add_mod k (2 * w)
          have h1 : k = w * (2 * (k / (2 * w))) + k % (2 * w) := by lia
          conv_lhs => rw [h1]
          rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hmod, add_zero]
        have hr : k % w = k % (2 * w) := by
          have := Nat.mod_mod_of_dvd k (dvd_mul_left w 2)
          rw [← this, Nat.mod_eq_of_lt hmod]
        simp [hmod, hq, hr]
      · have hge : w ≤ k % (2 * w) := Nat.le_of_not_lt hmod
        have hfalse : (f (2 * (k / (2 * w)))).testBit (k % (2 * w)) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (hf _ (by lia)) (Nat.pow_le_pow_right two_pos hge))
        simp [hmod, hfalse]
    · have hge : 2 * m * w ≤ k := Nat.le_of_not_lt hk
      have hmf : mask.testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hm_lt (Nat.pow_le_pow_right two_pos hge))
      have hndiv : ¬ k / (2 * w) < m := by
        rw [Nat.div_lt_iff_lt_mul (by lia : 0 < 2 * w)]; lia
      simp [hmf, hndiv]
  have h2 : (packPow w (2 * m) f >>> w) &&& mask = packPow (2 * w) m (fun j => f (2 * j + 1)) := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_shiftRight, packPow_testBit hw hf (w + k),
        packPow_testBit (by lia : 0 < 2 * w) hf_odd k]
    by_cases hk : k < 2 * m * w
    · rw [hm_bit k hk]
      have hdiv_lt : k / (2 * w) < m := by
        rw [Nat.div_lt_iff_lt_mul (by lia : 0 < 2 * w)]; lia
      simp only [hdiv_lt, ↓reduceIte]
      by_cases hmod : k % (2 * w) < w
      · have hq : (w + k) / w = 2 * (k / (2 * w)) + 1 := by
          have hd := Nat.div_add_mod k (2 * w)
          have h1 : w + k = w * (2 * (k / (2 * w)) + 1) + k % (2 * w) := by lia
          conv_lhs => rw [h1]
          rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hmod, add_zero]
        have hr : (w + k) % w = k % (2 * w) := by
          rw [Nat.add_mod_left]
          have := Nat.mod_mod_of_dvd k (dvd_mul_left w 2)
          rw [← this, Nat.mod_eq_of_lt hmod]
        have hlt_w' : 2 * (k / (2 * w)) + 1 < 2 * m := by lia
        simp only [hmod, hq, hr, hlt_w', decide_true, Bool.and_true, ↓reduceIte]
      · have hge : w ≤ k % (2 * w) := Nat.le_of_not_lt hmod
        have hfalse : (f (2 * (k / (2 * w)) + 1)).testBit (k % (2 * w)) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (hf _ (by lia)) (Nat.pow_le_pow_right two_pos hge))
        simp [hmod, hfalse]
    · have hge : 2 * m * w ≤ k := Nat.le_of_not_lt hk
      have hmf : mask.testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hm_lt (Nat.pow_le_pow_right two_pos hge))
      have hndiv : ¬ k / (2 * w) < m := by
        rw [Nat.div_lt_iff_lt_mul (by lia : 0 < 2 * w)]; lia
      simp [hmf, hndiv]
  rw [h1, h2]

private lemma packPow_bit_init {n x : ℕ} (hx : x < 2 ^ n) :
    x = packPow 1 n (fun k => if x.testBit k then 1 else 0) := by
  apply Nat.eq_of_testBit_eq; intro k
  have hf : ∀ j < n, (if x.testBit j then 1 else 0) < 2 ^ 1 := fun j _ => by split_ifs <;> decide
  rw [packPow_testBit one_pos hf k]
  simp only [Nat.div_one, Nat.mod_one]
  by_cases hk : k < n
  · simp only [hk, ↓reduceIte]; cases x.testBit k <;> rfl
  · simp only [hk, ↓reduceIte]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right two_pos (Nat.le_of_not_lt hk)))

private lemma repMask_swar_bits {d w : ℕ} (hw : 0 < w) :
    repMask d (2 * w) ((1 <<< w) - 1) < 2 ^ (2 * w * 2 ^ d) ∧
    ∀ k < 2 * w * 2 ^ d, (repMask d (2 * w) ((1 <<< w) - 1)).testBit k = decide (k % (2 * w) < w) := by
  have hm_eq : (1 <<< w) - 1 = 2 ^ w - 1 := by simp [Nat.shiftLeft_eq]
  have hm_lt : (1 <<< w) - 1 < 2 ^ (2 * w) := by
    rw [hm_eq]
    have h1 : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right two_pos (by lia)
    have h2 : 0 < 2 ^ w := pow_pos two_pos w
    lia
  have hspec := repMask_spec d (2 * w) ((1 <<< w) - 1) (by lia) hm_lt
  refine ⟨hspec.1, fun k hk => ?_⟩
  rw [hspec.2 k hk, hm_eq, Nat.testBit_two_pow_sub_one]

private lemma sum_pair_range {m : ℕ} (f : ℕ → ℕ) :
    ∑ j ∈ Finset.range m, (f (2 * j) + f (2 * j + 1)) = ∑ j ∈ Finset.range (2 * m), f j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (m + 1) = (2 * m + 1) + 1 by lia,
        Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]

private lemma swarStep_iter {w m B : ℕ} (hw : 0 < w) (hB : B < 2 ^ w)
    {mask : ℕ} {f : ℕ → ℕ}
    (hf : ∀ j < 2 * m, f j ≤ B)
    (hm : mask < 2 ^ (2 * m * w) ∧ ∀ k < 2 * m * w, mask.testBit k = decide (k % (2 * w) < w)) :
    ∃ g : ℕ → ℕ,
      swarStep w mask (packPow w (2 * m) f) = packPow (2 * w) m g ∧
      (∀ j < m, g j ≤ 2 * B) ∧
      ∑ j ∈ Finset.range m, g j = ∑ j ∈ Finset.range (2 * m), f j := by
  refine ⟨fun j => f (2 * j) + f (2 * j + 1), ?_, ?_, sum_pair_range f⟩
  · exact swarStep_packPow hw (fun j hj => lt_of_le_of_lt (hf j hj) hB) hm.1 hm.2
  · intro j hj; have h1 := hf (2 * j) (by lia); have h2 := hf (2 * j + 1) (by lia); lia

theorem pop8192_eq {x : ℕ} (hx : x < 2 ^ 8192) : pop8192 x = bitCount 8192 x := by
  unfold pop8192
  have hx0 : x = packPow 1 8192 (fun k => if x.testBit k then 1 else 0) := packPow_bit_init hx
  have hf0 : ∀ j < 8192, (if x.testBit j then 1 else 0) ≤ 1 := fun j _ => by split_ifs <;> decide
  have hm_mk : ∀ {d w m mask : ℕ}, 0 < w → 2 * w * 2 ^ d = 2 * m * w → mask = repMask d (2 * w) ((1 <<< w) - 1) →
      mask < 2 ^ (2 * m * w) ∧ ∀ k < 2 * m * w, mask.testBit k = decide (k % (2 * w) < w) := by
    intro d w m mask hw hdim hmask; rw [hmask, ← hdim]; exact repMask_swar_bits hw
  have hm1  := hm_mk (d := 12) (w := 1) (m := 4096) (mask := M1_8K) (by decide) (by decide) (by rfl)
  have hm2  := hm_mk (d := 11) (w := 2) (m := 2048) (mask := M2_8K) (by decide) (by decide) (by rfl)
  have hm4  := hm_mk (d := 10) (w := 4) (m := 1024) (mask := M4_8K) (by decide) (by decide) (by rfl)
  have hm8  := hm_mk (d := 9) (w := 8) (m := 512) (mask := M8_8K) (by decide) (by decide) (by rfl)
  have hm16 := hm_mk (d := 8) (w := 16) (m := 256) (mask := M16_8K) (by decide) (by decide) (by rfl)
  have hm32 := hm_mk (d := 7) (w := 32) (m := 128) (mask := M32_8K) (by decide) (by decide) (by rfl)
  have hm64 := hm_mk (d := 6) (w := 64) (m := 64) (mask := M64_8K) (by decide) (by decide) (by rfl)
  have hm128 := hm_mk (d := 5) (w := 128) (m := 32) (mask := M128_8K) (by decide) (by decide) (by rfl)
  have hm256 := hm_mk (d := 4) (w := 256) (m := 16) (mask := M256_8K) (by decide) (by decide) (by rfl)
  have hm512 := hm_mk (d := 3) (w := 512) (m := 8) (mask := M512_8K) (by decide) (by decide) (by rfl)
  have hm1024 := hm_mk (d := 2) (w := 1024) (m := 4) (mask := M1024_8K) (by decide) (by decide) (by rfl)
  have hm2048 := hm_mk (d := 1) (w := 2048) (m := 2) (mask := M2048_8K) (by decide) (by decide) (by rfl)
  have hstep : ∀ {w m : ℕ} (hw : 0 < w) {mask : ℕ} {f : ℕ → ℕ},
      (∀ j < 2 * m, f j ≤ w) →
      (mask < 2 ^ (2 * m * w) ∧ ∀ k < 2 * m * w, mask.testBit k = decide (k % (2 * w) < w)) →
      ∃ g : ℕ → ℕ, swarStep w mask (packPow w (2 * m) f) = packPow (2 * w) m g ∧
        (∀ j < m, g j ≤ 2 * w) ∧ ∑ j ∈ Finset.range m, g j = ∑ j ∈ Finset.range (2 * m), f j :=
    fun {w m} hw {mask f} hf hm => swarStep_iter hw Nat.lt_two_pow_self hf hm
  obtain ⟨f1, e1, b1, s1⟩ := hstep (w := 1) (m := 4096) one_pos hf0 hm1
  obtain ⟨f2, e2, b2, s2⟩ := hstep (w := 2) (m := 2048) (by decide) b1 hm2
  obtain ⟨f3, e3, b3, s3⟩ := hstep (w := 4) (m := 1024) (by decide) b2 hm4
  obtain ⟨f4, e4, b4, s4⟩ := hstep (w := 8) (m := 512) (by decide) b3 hm8
  obtain ⟨f5, e5, b5, s5⟩ := hstep (w := 16) (m := 256) (by decide) b4 hm16
  obtain ⟨f6, e6, b6, s6⟩ := hstep (w := 32) (m := 128) (by decide) b5 hm32
  obtain ⟨f7, e7, b7, s7⟩ := hstep (w := 64) (m := 64) (by decide) b6 hm64
  obtain ⟨f8, e8, b8, s8⟩ := hstep (w := 128) (m := 32) (by decide) b7 hm128
  obtain ⟨f9, e9, b9, s9⟩ := hstep (w := 256) (m := 16) (by decide) b8 hm256
  obtain ⟨f10, e10, b10, s10⟩ := hstep (w := 512) (m := 8) (by decide) b9 hm512
  obtain ⟨f11, e11, b11, s11⟩ := hstep (w := 1024) (m := 4) (by decide) b10 hm1024
  obtain ⟨f12, e12, b12, s12⟩ := hstep (w := 2048) (m := 2) (by decide) b11 hm2048
  dsimp only
  conv_lhs => rw [hx0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]
  have hpack2 : packPow 4096 2 f12 = f12 0 + f12 1 * 2 ^ 4096 := by
    have hgen : ∀ (W : ℕ) (g : ℕ → ℕ), packPow W 2 g = g 0 + g 1 * 2 ^ W := fun W g => by
      unfold packPow; simp [Finset.sum_range_succ]
    exact hgen 4096 f12
  have hf12_0 : f12 0 < 2 ^ 4096 := by
    have hgen : ∀ (W k a : ℕ), 2 * W = k → a ≤ 2 * W → a < 2 ^ k := fun W k a h ha => by
      subst h; exact lt_of_le_of_lt ha Nat.lt_two_pow_self
    exact hgen 2048 4096 (f12 0) (by decide) (b12 0 (by decide))
  have hlow : (f12 0 + f12 1 * 2 ^ 4096) &&& BLOCK_MASK4096 = f12 0 := by
    have hgen : ∀ (W a b : ℕ), a < 2 ^ W → (a + b * 2 ^ W) &&& ((1 <<< W) - 1) = a := fun W a b ha => by
      rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
    exact hgen 4096 (f12 0) (f12 1) hf12_0
  have hhigh : (f12 0 + f12 1 * 2 ^ 4096) >>> 4096 = f12 1 := by
    have hgen : ∀ (W a b : ℕ), a < 2 ^ W → (a + b * 2 ^ W) >>> W = b := fun W a b ha => by
      rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (pow_pos two_pos W), Nat.div_eq_of_lt ha, zero_add]
    exact hgen 4096 (f12 0) (f12 1) hf12_0
  rw [hpack2, hlow, hhigh]
  have hsum2 : f12 0 + f12 1 = ∑ j ∈ Finset.range 2, f12 j := by simp [Finset.sum_range_succ]
  rw [hsum2, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
  rw [show 2 * 4096 = 8192 by decide]
  unfold bitCount
  refine Finset.sum_congr rfl fun k _ => ?_
  cases x.testBit k <;> rfl

private lemma two_pow_le_of_le {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right two_pos h

theorem pop2048_eq {x : ℕ} (hx : x < 2 ^ 2048) : pop2048 x = bitCount 2048 x := by
  unfold pop2048
  rw [pop8192_eq (lt_of_lt_of_le hx (two_pow_le_of_le (by decide)))]
  unfold bitCount
  symm
  refine Finset.sum_subset (Finset.range_mono (by decide : 2048 ≤ 8192)) fun i _ hi => ?_
  have hge : 2048 ≤ i := by simpa using hi
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (two_pow_le_of_le hge))]; rfl

theorem bitCount_add (a b x : ℕ) :
    bitCount (a + b) x = bitCount a x + bitCount b (x >>> a) := by
  unfold bitCount
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.testBit_shiftRight]

theorem bitCount_and_two_pow_sub_one (w n x : ℕ) (hwn : w ≤ n) :
    bitCount w (x &&& (2 ^ n - 1)) = bitCount w x := by
  unfold bitCount
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i < n := lt_of_lt_of_le (Finset.mem_range.mp hi) hwn
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hin, Bool.and_true]

theorem pop256_eq {x : ℕ} (hx : x < 2 ^ 256) : pop256 x = bitCount 256 x := by
  unfold pop256
  have hm64 : MASK64 = 2 ^ 64 - 1 := by decide
  have h1 : x &&& MASK64 < 2 ^ 64 := by rw [hm64, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (pow_pos two_pos 64)
  have h2 : (x >>> 64) &&& MASK64 < 2 ^ 64 := by rw [hm64, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (pow_pos two_pos 64)
  have h3 : (x >>> 128) &&& MASK64 < 2 ^ 64 := by rw [hm64, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (pow_pos two_pos 64)
  have h4 : x >>> 192 < 2 ^ 64 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (pow_pos two_pos 192)]
    simpa [← pow_add] using hx
  rw [pop64_eq h1, pop64_eq h2, pop64_eq h3, pop64_eq h4, hm64,
      bitCount_and_two_pow_sub_one 64 64 _ le_rfl,
      bitCount_and_two_pow_sub_one 64 64 _ le_rfl,
      bitCount_and_two_pow_sub_one 64 64 _ le_rfl]
  have h256 : bitCount 256 x = bitCount 64 x + bitCount 64 (x >>> 64) +
      bitCount 64 (x >>> 128) + bitCount 64 (x >>> 192) := by
    have e1 := bitCount_add 64 192 x
    have e2 := bitCount_add 64 128 (x >>> 64)
    have e3 := bitCount_add 64 64 (x >>> 128)
    rw [← Nat.shiftRight_add] at e2 e3
    lia
  exact h256.symm

theorem pop64_small_eq {w x : ℕ} (hw : w ≤ 64) (hx : x < 2 ^ w) :
    pop64 x = bitCount w x := by
  rw [pop64_eq (lt_of_lt_of_le hx (Nat.pow_le_pow_right two_pos hw))]
  unfold bitCount
  symm
  refine Finset.sum_subset (Finset.range_mono hw) fun i _ hi => ?_
  have hge : w ≤ i := by simpa using hi
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (two_pow_le_of_le hge))]; rfl

theorem extractCounts_spec {popFn : ℕ → ℕ} {leafW : ℕ}
    (hpop : ∀ y < 2 ^ leafW, popFn y = bitCount leafW y) :
    ∀ (d x : ℕ) (acc : List ℕ), x < 2 ^ (leafW <<< d) →
      extractCounts popFn leafW d x acc =
        (List.range (2 ^ d)).map (fun i => bitCount leafW (x >>> (i * leafW))) ++ acc
  | 0, x, acc, hx => by
    simp only [extractCounts, Nat.shiftLeft_zero] at hx ⊢
    simp [hpop x hx]
  | d + 1, x, acc, hx => by
    dsimp only [extractCounts]
    have hhalf_eq : leafW <<< d = leafW * 2 ^ d := Nat.shiftLeft_eq _ _
    have hfull_eq : leafW <<< (d + 1) = (leafW <<< d) + (leafW <<< d) := by
      simp only [Nat.shiftLeft_eq, pow_succ]; ring
    have hmask : (1 <<< (leafW <<< d)) - 1 = 2 ^ (leafW <<< d) - 1 := by simp [Nat.shiftLeft_eq]
    have hx_lo : x &&& ((1 <<< (leafW <<< d)) - 1) < 2 ^ (leafW <<< d) := by
      rw [hmask, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (pow_pos two_pos _)
    have hx_hi : x >>> (leafW <<< d) < 2 ^ (leafW <<< d) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (pow_pos two_pos _), ← pow_add, ← hfull_eq]
      exact hx
    rw [extractCounts_spec hpop d (x >>> (leafW <<< d)) acc hx_hi,
        extractCounts_spec hpop d (x &&& ((1 <<< (leafW <<< d)) - 1)) _ hx_lo,
        ← List.append_assoc]
    congr 1
    have hrange : List.range (2 ^ (d + 1)) =
        List.range (2 ^ d) ++ (List.range (2 ^ d)).map (· + 2 ^ d) := by
      rw [pow_succ, mul_two, List.range_add]
      congr 1; apply List.map_congr_left; intro i _; lia
    rw [hrange, List.map_append, List.map_map]
    congr 1
    · apply List.map_congr_left; intro i hi
      have hil : i < 2 ^ d := List.mem_range.mp hi
      unfold bitCount
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjl : j < leafW := Finset.mem_range.mp hj
      rw [Nat.testBit_shiftRight, Nat.testBit_and, hmask, Nat.testBit_two_pow_sub_one,
          Nat.testBit_shiftRight]
      have hlt : i * leafW + j < leafW <<< d := by
        rw [hhalf_eq]
        have : (i + 1) * leafW ≤ 2 ^ d * leafW := Nat.mul_le_mul_right leafW hil
        nlinarith
      simp [hlt]
    · apply List.map_congr_left; intro i _
      simp only [Function.comp_def]
      rw [← Nat.shiftRight_add]
      congr 2; rw [hhalf_eq]; ring

/-- Verified prime-count list specification for a segment starting at `L0` with leaf width `lw`. -/
def ValidSegSpec (L0 lw : ℕ) (cs : List ℕ) : Prop :=
  0 < lw ∧ 1 ≤ L0 ∧
  ∃ n : ℕ, cs = (List.range n).map (fun i => oddPrimeCount (L0 + i * lw) lw)

private lemma segCounts_valid_general {popFn : ℕ → ℕ} {lw L0 d : ℕ}
    (hlw : 0 < lw) (hpop : ∀ y < 2 ^ lw, popFn y = bitCount lw y)
    (hL0 : 1 ≤ L0) (hhi : 2 * (L0 + (lw <<< d)) ≤ 13368 * 13368) :
    ValidSegSpec L0 lw (extractCounts popFn lw d (segPrimeMask L0 (lw <<< d)) []) := by
  obtain ⟨hpm_lt, hpm_bit⟩ := segPrimeMask_spec hL0 hhi
  refine ⟨hlw, hL0, 2 ^ d, ?_⟩
  rw [extractCounts_spec hpop d _ [] hpm_lt, List.append_nil]
  apply List.map_congr_left; intro i hi
  have hil : i < 2 ^ d := List.mem_range.mp hi
  unfold bitCount oddPrimeCount
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_nbij (fun j => L0 + i * lw + j) ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Ico]; lia
  · intro j1 _ j2 _ h; lia
  · intro k hk; simp only [Finset.mem_coe, Finset.mem_Ico] at hk
    exact ⟨k - (L0 + i * lw), Finset.mem_range.mpr (by lia), by lia⟩
  · intro j hj
    have hjl : j < lw := Finset.mem_range.mp hj
    have hlt : i * lw + j < lw <<< d := by
      rw [Nat.shiftLeft_eq]
      have : (i + 1) * lw ≤ 2 ^ d * lw := Nat.mul_le_mul_right lw hil
      nlinarith
    rw [Nat.testBit_shiftRight, hpm_bit (i * lw + j) hlt]
    have heq : L0 + (i * lw + j) = L0 + i * lw + j := by ring
    rw [heq]; split_ifs with h1 h2 <;> simp_all

private lemma mkSeg8 {L0 d cs} (heq : segCounts8 L0 d = cs)
    (hL0 : 1 ≤ L0) (hhi : 2 * (L0 + (8 <<< d)) ≤ 13368 * 13368) : ValidSegSpec L0 8 cs :=
  heq ▸ segCounts_valid_general (by decide) (fun _ h => pop64_small_eq (by decide) h) hL0 hhi

private lemma mkSeg16 {L0 d cs} (heq : segCounts16 L0 d = cs)
    (hL0 : 1 ≤ L0) (hhi : 2 * (L0 + (16 <<< d)) ≤ 13368 * 13368) : ValidSegSpec L0 16 cs :=
  heq ▸ segCounts_valid_general (by decide) (fun _ h => pop64_small_eq (by decide) h) hL0 hhi

private lemma mkSeg64 {L0 d cs} (heq : segCounts64 L0 d = cs)
    (hL0 : 1 ≤ L0) (hhi : 2 * (L0 + (64 <<< d)) ≤ 13368 * 13368) : ValidSegSpec L0 64 cs :=
  heq ▸ segCounts_valid_general (by decide) (fun _ h => pop64_eq h) hL0 hhi

private lemma mkSeg256 {L0 d cs} (heq : segCounts256 L0 d = cs)
    (hL0 : 1 ≤ L0) (hhi : 2 * (L0 + (256 <<< d)) ≤ 13368 * 13368) : ValidSegSpec L0 256 cs :=
  heq ▸ segCounts_valid_general (by decide) (fun _ h => pop256_eq h) hL0 hhi

private lemma mkSeg2048 {L0 d cs} (heq : segCounts2048 L0 d = cs)
    (hL0 : 1 ≤ L0) (hhi : 2 * (L0 + (2048 <<< d)) ≤ 13368 * 13368) : ValidSegSpec L0 2048 cs :=
  heq ▸ segCounts_valid_general (by decide) (fun _ h => pop2048_eq h) hL0 hhi

private lemma mkSeg8192 {L0 d cs} (heq : segCounts8192 L0 d = cs)
    (hL0 : 1 ≤ L0) (hhi : 2 * (L0 + (8192 <<< d)) ≤ 13368 * 13368) : ValidSegSpec L0 8192 cs :=
  heq ▸ segCounts_valid_general (by decide) (fun _ h => pop8192_eq h) hL0 hhi

/-! ## Section 3: Exact-Log & Incremental-Log Step Helpers -/

private lemma swCeilDivN_le_div_add_one (a b : ℕ) :
    swCeilDivN a b ≤ a / b + 1 := by
  unfold swCeilDivN
  by_cases hb : b = 0
  · subst hb; simp
  · have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
    have h1 : (a + b - 1) / b ≤ (a + b) / b := Nat.div_le_div_right (by lia)
    rw [Nat.add_div_right _ hb_pos] at h1
    exact h1

private lemma swAtanh2HiLoop_le : ∀ (f j u w pwr acc : ℕ), 0 < w → u ≤ w →
    (swAtanh2HiLoop f j u w pwr acc).1 ≤ pwr + f ∧
    (swAtanh2HiLoop f j u w pwr acc).2 ≤ acc + f * (pwr + f)
  | 0, _, _, _, pwr, acc, _, _ => by simp [swAtanh2HiLoop]
  | f + 1, j, u, w, pwr, acc, hw, huw => by
    dsimp only [swAtanh2HiLoop]
    have hterm : swCeilDivN pwr (2 * j + 1) ≤ pwr + 1 :=
      (swCeilDivN_le_div_add_one pwr (2 * j + 1)).trans (Nat.add_le_add_right (Nat.div_le_self _ _) 1)
    have hnext : swCeilDivN (pwr * u * u) (w * w) ≤ pwr + 1 := by
      have hmul : pwr * u * u ≤ pwr * (w * w) := by rw [mul_assoc]; exact Nat.mul_le_mul_left pwr (Nat.mul_le_mul huw huw)
      have hdiv : (pwr * u * u) / (w * w) ≤ pwr :=
        Nat.div_le_of_le_mul (by nlinarith [hmul])
      exact (swCeilDivN_le_div_add_one _ _).trans (Nat.add_le_add_right hdiv 1)
    have ih := swAtanh2HiLoop_le f (j + 1) u w (swCeilDivN (pwr * u * u) (w * w))
      (acc + swCeilDivN pwr (2 * j + 1)) hw huw
    constructor
    · lia
    · have h1 : f * (swCeilDivN (pwr * u * u) (w * w) + f) ≤ f * (pwr + 1 + f) :=
        Nat.mul_le_mul_left f (by lia)
      have h2 : acc + swCeilDivN pwr (2 * j + 1) + f * (pwr + 1 + f) ≤ acc + (f + 1) * (pwr + (f + 1)) := by
        nlinarith [hterm]
      lia

private lemma atanh2Hi22_le_coarse {u w : ℕ} (huw : u ≤ w) :
    atanh2Hi22 u w ≤ 50 * SW_PREC := by
  unfold atanh2Hi22
  split_ifs with h
  · simp
  · have hw : 0 < w := by
      have : ¬ (w == 0) = true := by intro hw0; apply h; simp [hw0]
      have : w ≠ 0 := by simpa using this
      lia
    have hp0 : swCeilDivN (2 * SW_PREC * u) w ≤ 2 * SW_PREC + 1 := by
      have hdiv : (2 * SW_PREC * u) / w ≤ 2 * SW_PREC :=
        Nat.div_le_of_le_mul (by nlinarith)
      exact (swCeilDivN_le_div_add_one _ _).trans (Nat.add_le_add_right hdiv 1)
    have hloop := swAtanh2HiLoop_le 22 0 u w (swCeilDivN (2 * SW_PREC * u) w) 0 hw huw
    have htail : swCeilDivN (swAtanh2HiLoop 22 0 u w (swCeilDivN (2 * SW_PREC * u) w) 0).1 40 ≤
        (swAtanh2HiLoop 22 0 u w (swCeilDivN (2 * SW_PREC * u) w) 0).1 + 1 :=
      (swCeilDivN_le_div_add_one _ _).trans (Nat.add_le_add_right (Nat.div_le_self _ _) 1)
    have hsw : 1000 ≤ SW_PREC := by decide
    nlinarith [hp0, hloop.1, hloop.2, htail, hsw]

private lemma swLog2Floor_k_le : ∀ (f num d2k k : ℕ),
    (swLog2Floor f num d2k k).2 ≤ k + f
  | 0, _, _, _ => by simp [swLog2Floor]
  | f + 1, num, d2k, k => by
    dsimp only [swLog2Floor]; split_ifs
    · have := swLog2Floor_k_le f num (2 * d2k) (k + 1); lia
    · lia

private lemma swLog2Floor_spec_local : ∀ (f num d2k k : ℕ),
    0 < d2k → d2k ≤ num → num < d2k * 2 ^ (f + 1) →
    let res := swLog2Floor f num d2k k
    res.1 = d2k * 2 ^ (res.2 - k) ∧ k ≤ res.2 ∧ res.1 ≤ num ∧ num < 2 * res.1
  | 0, num, d2k, k, _, hle, hlt => by
    dsimp only [swLog2Floor]; exact ⟨by simp, le_rfl, hle, by simpa [pow_one, mul_comm] using hlt⟩
  | f + 1, num, d2k, k, hd, hle, hlt => by
    dsimp only [swLog2Floor]; split_ifs with h2
    · have h2' : 2 * d2k ≤ num := by simp only [Nat.ble_eq] at h2; lia
      have hlt' : num < (2 * d2k) * 2 ^ (f + 1) := by
        have : (2 * d2k) * 2 ^ (f + 1) = d2k * 2 ^ (f + 2) := by ring
        lia
      obtain ⟨heq, hk1, h1, h2''⟩ := swLog2Floor_spec_local f num (2 * d2k) (k + 1) (by lia) h2' hlt'
      have hpow : 2 ^ ((swLog2Floor f num (2 * d2k) (k + 1)).2 - k) =
          2 * 2 ^ ((swLog2Floor f num (2 * d2k) (k + 1)).2 - (k + 1)) := by
        have hsub : (swLog2Floor f num (2 * d2k) (k + 1)).2 - k =
            ((swLog2Floor f num (2 * d2k) (k + 1)).2 - (k + 1)) + 1 := by lia
        rw [hsub, pow_succ, mul_comm]
      exact ⟨by rw [heq, hpow]; ring, by lia, h1, h2''⟩
    · have h2' : num < 2 * d2k := by simp only [Nat.ble_eq] at h2; lia
      exact ⟨by simp, le_rfl, hle, h2'⟩

private lemma swAtanh2LoLoop_ge_acc : ∀ (f j u w pwr acc : ℕ),
    acc ≤ swAtanh2LoLoop f j u w pwr acc
  | 0, _, _, _, _, _ => le_rfl
  | f + 1, j, u, w, _, acc =>
    le_trans (Nat.le_add_right acc _) (swAtanh2LoLoop_ge_acc f (j + 1) u w _ _)

private lemma swAtanh2LoLoop_succ (f j u w pwr acc : ℕ) :
    swAtanh2LoLoop (f + 1) j u w pwr acc =
      swAtanh2LoLoop f (j + 1) u w ((pwr * u * u) / (w * w)) (acc + pwr / (2 * j + 1)) := rfl

private lemma log2_lo22_ge : (2 * SW_PREC) / 3 ≤ LOG2_LO22 := by
  unfold LOG2_LO22 atanh2Lo22
  simp only [show (3 == 0 || 1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte, mul_one]
  rw [swAtanh2LoLoop_succ]
  have h1 := swAtanh2LoLoop_ge_acc 21 1 1 3 (((2 * SW_PREC) / 3 * 1 * 1) / (3 * 3)) (0 + ((2 * SW_PREC) / 3) / (2 * 0 + 1))
  simpa only [zero_add, mul_zero, Nat.div_one] using h1

private lemma logPosLo18_ge_SW18_ratio {num den : ℕ} (hden : 0 < den)
    (h4 : 4 * den ≤ num) (hnlt : num < den * 2 ^ 200) :
    SW18 ≤ logPosLo18 num den := by
  unfold logPosLo18
  have hc : (den == 0 || decide (num ≤ den)) = false := by
    simp [beq_false_of_ne hden.ne', show ¬ num ≤ den by lia]
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  have hfuel : ∀ f : ℕ, 200 ≤ f + 1 → num < den * 2 ^ (f + 1) := fun f hf =>
    lt_of_lt_of_le hnlt (Nat.mul_le_mul_left den (Nat.pow_le_pow_right (Nat.succ_pos 1) hf))
  have hres := swLog2Floor_spec_local 1024 num den 0 hden (by lia) (hfuel 1024 (by decide))
  clear hfuel hnlt
  generalize swLog2Floor 1024 num den 0 = pair at hres ⊢
  rcases pair with ⟨d2k, k⟩
  rcases hres with ⟨hd2k, _, _, hlt2⟩
  simp only [Nat.sub_zero] at hd2k
  have hk2 : 2 ≤ k := by
    by_contra hk
    have hk1 : k ≤ 1 := by lia
    have hpow : 2 ^ k ≤ 2 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl <;> decide
    have : d2k ≤ 2 * den := by rw [hd2k]; nlinarith
    lia
  have hval : 2 * LOG2_LO22 ≤ k * LOG2_LO22 + atanh2Lo22 (num - d2k) (num + d2k) :=
    (Nat.mul_le_mul_right LOG2_LO22 hk2).trans (Nat.le_add_right _ _)
  have hswN : SW18_NAT ≤ (2 * LOG2_LO22) / 10000 := by
    have h1 : SW_PREC ≤ 2 * ((2 * SW_PREC) / 3) := by norm_num [SW_PREC]
    have h2 : SW_PREC ≤ 2 * LOG2_LO22 := h1.trans (Nat.mul_le_mul_left 2 log2_lo22_ge)
    have h3 : SW18_NAT = SW_PREC / 10000 := by norm_num [SW18_NAT, SW_PREC]
    rw [h3]; exact Nat.div_le_div_right h2
  have hsw : SW18 ≤ (((2 * LOG2_LO22) / 10000 : ℕ) : ℤ) := by
    rw [← SW18_NAT_eq]; exact Int.ofNat_le.mpr hswN

  exact hsw.trans (Int.ofNat_le.mpr (Nat.div_le_div_right hval))

private lemma logPosLo18_ge_SW18 {n : ℕ} (hn4 : 4 ≤ n) (hnlt : n < 2 ^ 200) :
    SW18 ≤ logPosLo18 n 1 :=
  logPosLo18_ge_SW18_ratio one_pos (by lia) (by simpa using hnlt)

private lemma logPosHi18_toNat_lt_200 {x : ℕ} :
    (logPosHi18 x 1).toNat < SW18_NAT * 2 ^ 200 := by
  have hle : (logPosHi18 x 1).toNat ≤ 60000 * SW18_NAT := by
    unfold logPosHi18
    split_ifs with h
    · simp
    · have hk := swLog2Floor_k_le 1024 x 1 0
      generalize swLog2Floor 1024 x 1 0 = pair at hk ⊢
      rcases pair with ⟨d2k, k⟩
      dsimp only at hk ⊢
      have hat : atanh2Hi22 (x - d2k) (x + d2k) ≤ 50 * SW_PREC := atanh2Hi22_le_coarse (by lia)
      have hlog2 : LOG2_HI22 ≤ 50 * SW_PREC := atanh2Hi22_le_coarse (by decide)
      have hring : ∀ P : ℕ, 1024 * (50 * P) + 50 * P = 51250 * P := fun P => by ring
      have hval : k * LOG2_HI22 + atanh2Hi22 (x - d2k) (x + d2k) ≤ 51250 * SW_PREC :=
        (Nat.add_le_add (Nat.mul_le_mul hk hlog2) hat).trans (le_of_eq (hring SW_PREC))
      have hdiv : swCeilDivN (k * LOG2_HI22 + atanh2Hi22 (x - d2k) (x + d2k)) 10000 ≤ 60000 * SW18_NAT := by
        have h1 := swCeilDivN_le_div_add_one (k * LOG2_HI22 + atanh2Hi22 (x - d2k) (x + d2k)) 10000
        have h2 : (51250 * SW_PREC) / 10000 + 1 ≤ 60000 * SW18_NAT := by norm_num [SW_PREC, SW18_NAT]
        have h3 := Nat.div_le_div_right (c := 10000) hval
        exact h1.trans ((Nat.add_le_add_right h3 1).trans h2)
      exact (Int.toNat_natCast _).le.trans hdiv
  have h60k : 60000 < 2 ^ 200 := lt_of_lt_of_le (by decide : 60000 < 2 ^ 16) (Nat.pow_le_pow_right two_pos (by decide))
  calc (logPosHi18 x 1).toNat ≤ 60000 * SW18_NAT := hle
    _ = SW18_NAT * 60000 := mul_comm _ _
    _ < SW18_NAT * 2 ^ 200 := Nat.mul_lt_mul_of_pos_left h60k SW18_NAT_pos

private lemma log_ll_exact_bounds {x : ℕ} (hx4 : 4 ≤ x) (hxlt : x < 2 ^ 30) :
    let lLo := logPosLo18 x 1
    let lHi := logPosHi18 x 1
    let llLo := logPosLo18 lLo.toNat SW18_NAT
    let llHi := logPosHi18 lHi.toNat SW18_NAT
    SW18 ≤ lLo ∧
    (lLo : ℝ) / SW18 ≤ Real.log (x : ℝ) ∧ Real.log (x : ℝ) ≤ (lHi : ℝ) / SW18 ∧
    (llLo : ℝ) / SW18 ≤ Real.log (Real.log (x : ℝ)) ∧ Real.log (Real.log (x : ℝ)) ≤ (llHi : ℝ) / SW18 := by
  have hx200 : x < 1 * 2 ^ 200 := by
    rw [one_mul]; exact lt_of_lt_of_le hxlt (Nat.pow_le_pow_right two_pos (by decide))
  have hlLo_ge : SW18 ≤ logPosLo18 x 1 := logPosLo18_ge_SW18 hx4 (by simpa using hx200)
  have hlLo_le : (logPosLo18 x 1 : ℝ) / SW18 ≤ Real.log (x : ℝ) := by
    simpa [div_one] using logPosLo18_sound one_pos (by lia : 1 ≤ x) hx200
  have hlHi_ge : Real.log (x : ℝ) ≤ (logPosHi18 x 1 : ℝ) / SW18 := by
    simpa [div_one] using logPosHi18_sound one_pos (by lia : 1 ≤ x) hx200
  have hlogx_gt1 : 1 < Real.log (x : ℝ) := by
    have he4 : Real.exp 1 < (x : ℝ) :=
      lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 4)) (by exact_mod_cast hx4)
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) he4
  have hlogx_lt : Real.log (x : ℝ) < 30 := by
    have hpow : (x : ℝ) < Real.exp 30 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) (le_of_lt Real.exp_one_gt_d9)
      have h230 : (2 : ℝ) ^ (30 : ℕ) ≤ Real.exp 30 := by
        calc (2 : ℝ) ^ (30 : ℕ) ≤ (Real.exp 1) ^ (30 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 30
          _ = Real.exp 30 := by rw [← Real.exp_nat_mul]; norm_num
      exact lt_of_lt_of_le (by exact_mod_cast hxlt) h230
    rw [← Real.log_exp 30]; exact Real.log_lt_log (by exact_mod_cast (show 0 < x by lia)) hpow
  have hlLo_cast : ((logPosLo18 x 1).toNat : ℝ) = (logPosLo18 x 1 : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (le_trans SW18_nonneg_z hlLo_ge)
  have hlLo_lt200 : (logPosLo18 x 1).toNat < SW18_NAT * 2 ^ 200 := by
    have hleR : ((logPosLo18 x 1).toNat : ℝ) < 30 * (SW18_NAT : ℝ) := by
      rw [hlLo_cast, show (SW18_NAT : ℝ) = (SW18 : ℝ) by exact_mod_cast SW18_NAT_eq]
      have : (logPosLo18 x 1 : ℝ) ≤ Real.log (x : ℝ) * SW18 := (div_le_iff₀ SW18_real_pos).mp hlLo_le
      nlinarith [SW18_real_pos]
    have hleN : (logPosLo18 x 1).toNat < 30 * SW18_NAT := by
      have hR : (((logPosLo18 x 1).toNat : ℕ) : ℝ) < ((30 * SW18_NAT : ℕ) : ℝ) := by push_cast; exact hleR
      exact Nat.cast_lt.mp hR
    have h30 : 30 < 2 ^ 200 := lt_of_lt_of_le (by decide : 30 < 2 ^ 10) (Nat.pow_le_pow_right two_pos (by decide))
    calc (logPosLo18 x 1).toNat < 30 * SW18_NAT := hleN
      _ = SW18_NAT * 30 := mul_comm _ _
      _ < SW18_NAT * 2 ^ 200 := Nat.mul_lt_mul_of_pos_left h30 SW18_NAT_pos
  have hllLo : (logPosLo18 (logPosLo18 x 1).toNat SW18_NAT : ℝ) / SW18 ≤ Real.log (Real.log (x : ℝ)) := by
    have hsw_le : SW18_NAT ≤ (logPosLo18 x 1).toNat := by
      have : (SW18_NAT : ℤ) = SW18 := SW18_NAT_eq; lia
    have h1 := logPosLo18_sound SW18_NAT_pos hsw_le hlLo_lt200
    have h2 : ((logPosLo18 x 1).toNat : ℝ) / (SW18_NAT : ℝ) ≤ Real.log (x : ℝ) := by
      rwa [hlLo_cast, show (SW18_NAT : ℝ) = (SW18 : ℝ) by exact_mod_cast SW18_NAT_eq]
    have hpos : 0 < ((logPosLo18 x 1).toNat : ℝ) / (SW18_NAT : ℝ) := by
      rw [hlLo_cast, show (SW18_NAT : ℝ) = (SW18 : ℝ) by exact_mod_cast SW18_NAT_eq]
      exact div_pos (lt_of_lt_of_le SW18_real_pos (by exact_mod_cast hlLo_ge)) SW18_real_pos
    exact h1.trans (Real.log_le_log hpos h2)
  have hlHi_ge_SW : SW18 ≤ logPosHi18 x 1 := by
    have h1 : (SW18 : ℝ) < (logPosHi18 x 1 : ℝ) := by
      have := (le_div_iff₀ SW18_real_pos).mp hlHi_ge; nlinarith [SW18_real_pos]
    have h2 : SW18 < logPosHi18 x 1 := by exact_mod_cast h1
    lia
  have hlHi_cast : ((logPosHi18 x 1).toNat : ℝ) = (logPosHi18 x 1 : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (le_trans SW18_nonneg_z hlHi_ge_SW)
  have hllHi : Real.log (Real.log (x : ℝ)) ≤ (logPosHi18 (logPosHi18 x 1).toNat SW18_NAT : ℝ) / SW18 := by
    have hsw_le : SW18_NAT ≤ (logPosHi18 x 1).toNat := by
      have : (SW18_NAT : ℤ) = SW18 := SW18_NAT_eq; lia
    have h1 := logPosHi18_sound SW18_NAT_pos hsw_le logPosHi18_toNat_lt_200
    have h2 : Real.log (x : ℝ) ≤ ((logPosHi18 x 1).toNat : ℝ) / (SW18_NAT : ℝ) := by
      rwa [hlHi_cast, show (SW18_NAT : ℝ) = (SW18 : ℝ) by exact_mod_cast SW18_NAT_eq]
    exact (Real.log_le_log (by linarith) h2).trans h1
  exact ⟨hlLo_ge, hlLo_le, hlHi_ge, hllLo, hllHi⟩

private lemma log_inc_bounds {x Δ : ℕ} {logLo logHi : ℤ}
    (hx : 0 < x) (hΔ : 0 < Δ)
    (hlo : (logLo : ℝ) / SW18 ≤ Real.log (x : ℝ))
    (hhi : Real.log (x : ℝ) ≤ (logHi : ℝ) / SW18) :
    let dHi : ℤ := ceilDiv ((Δ : ℤ) * SW18) (x : ℤ)
    let dLo : ℤ := ((Δ : ℤ) * SW18) / (x : ℤ) - ceilDiv ((Δ : ℤ) * (Δ : ℤ) * SW18) (2 * (x : ℤ) * (x : ℤ))
    (dLo : ℝ) / SW18 ≤ Real.log ((x + Δ : ℕ) : ℝ) - Real.log (x : ℝ) ∧
    Real.log ((x + Δ : ℕ) : ℝ) - Real.log (x : ℝ) ≤ (dHi : ℝ) / SW18 ∧
    ((logLo + dLo : ℤ) : ℝ) / SW18 ≤ Real.log ((x + Δ : ℕ) : ℝ) ∧
    Real.log ((x + Δ : ℕ) : ℝ) ≤ ((logHi + dHi : ℤ) : ℝ) / SW18 := by
  have hxR : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx
  have hΔR : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
  have hdiff : Real.log ((x + Δ : ℕ) : ℝ) - Real.log (x : ℝ) = Real.log (1 + (Δ : ℝ) / (x : ℝ)) := by
    rw [← Real.log_div (by positivity) hxR.ne']
    congr 1; push_cast; field_simp [hxR.ne']
  have ht0 : 0 ≤ (Δ : ℝ) / (x : ℝ) := div_nonneg hΔR.le hxR.le
  have hub : Real.log (1 + (Δ : ℝ) / (x : ℝ)) ≤ (ceilDiv ((Δ : ℤ) * SW18) (x : ℤ) : ℝ) / SW18 := by
    have h1 := log_one_add_le_self ht0
    have h2 : ((Δ : ℤ) * SW18 : ℝ) / (x : ℝ) ≤ (ceilDiv ((Δ : ℤ) * SW18) (x : ℤ) : ℝ) := by
      have hc := le_ceilDiv_real (n := (Δ : ℤ) * SW18) (d := (x : ℤ)) (hd := by exact_mod_cast hx)
      simpa [Int.cast_mul, Int.cast_natCast] using hc
    have h3 : (Δ : ℝ) / (x : ℝ) ≤ (ceilDiv ((Δ : ℤ) * SW18) (x : ℤ) : ℝ) / SW18 := by
      rw [le_div_iff₀ SW18_real_pos]
      have : (Δ : ℝ) / (x : ℝ) * SW18 = ((Δ : ℤ) * SW18 : ℝ) / (x : ℝ) := by push_cast; ring
      rw [this]; exact h2
    exact h1.trans h3
  have hlb : ((((Δ : ℤ) * SW18) / (x : ℤ) - ceilDiv ((Δ : ℤ) * (Δ : ℤ) * SW18) (2 * (x : ℤ) * (x : ℤ)) : ℤ) : ℝ) / SW18 ≤
      Real.log (1 + (Δ : ℝ) / (x : ℝ)) := by
    have h1 := sub_half_sq_le_log_one_add ht0
    have hq1 : ((((Δ : ℤ) * SW18) / (x : ℤ) : ℤ) : ℝ) ≤ ((Δ : ℤ) * SW18 : ℝ) / (x : ℝ) := by
      rw [le_div_iff₀ hxR]
      have hmul : (((Δ : ℤ) * SW18) / (x : ℤ)) * (x : ℤ) ≤ (Δ : ℤ) * SW18 :=
        Int.ediv_mul_le _ (by exact_mod_cast hx.ne')
      exact_mod_cast hmul
    have hq2 : ((Δ : ℤ) * (Δ : ℤ) * SW18 : ℝ) / (2 * (x : ℝ) * (x : ℝ)) ≤
        (ceilDiv ((Δ : ℤ) * (Δ : ℤ) * SW18) (2 * (x : ℤ) * (x : ℤ)) : ℝ) := by
      have hc := le_ceilDiv_real (n := (Δ : ℤ) * (Δ : ℤ) * SW18) (d := 2 * (x : ℤ) * (x : ℤ)) (hd := by positivity)
      simpa [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using hc
    have hterm1 : ((((Δ : ℤ) * SW18) / (x : ℤ) : ℤ) : ℝ) / SW18 ≤ (Δ : ℝ) / (x : ℝ) := by
      rw [div_le_iff₀ SW18_real_pos]
      have : (Δ : ℝ) / (x : ℝ) * SW18 = ((Δ : ℤ) * SW18 : ℝ) / (x : ℝ) := by push_cast; ring
      rw [this]; exact hq1
    have hterm2 : ((Δ : ℝ) / (x : ℝ)) ^ 2 / 2 ≤
        (ceilDiv ((Δ : ℤ) * (Δ : ℤ) * SW18) (2 * (x : ℤ) * (x : ℤ)) : ℝ) / SW18 := by
      rw [le_div_iff₀ SW18_real_pos]
      have : ((Δ : ℝ) / (x : ℝ)) ^ 2 / 2 * SW18 = ((Δ : ℤ) * (Δ : ℤ) * SW18 : ℝ) / (2 * (x : ℝ) * (x : ℝ)) := by
        push_cast; ring
      rw [this]; exact hq2
    have hsub : (((((Δ : ℤ) * SW18) / (x : ℤ) - ceilDiv ((Δ : ℤ) * (Δ : ℤ) * SW18) (2 * (x : ℤ) * (x : ℤ)) : ℤ) : ℝ)) / SW18 =
        ((((Δ : ℤ) * SW18) / (x : ℤ) : ℤ) : ℝ) / SW18 -
        (ceilDiv ((Δ : ℤ) * (Δ : ℤ) * SW18) (2 * (x : ℤ) * (x : ℤ)) : ℝ) / SW18 := by
      push_cast; ring
    rw [hsub]; linarith
  rw [hdiff]
  refine ⟨hlb, hub, ?_, ?_⟩
  · rw [Int.cast_add, add_div]; linarith
  · rw [Int.cast_add, add_div]; linarith

private lemma ll_inc_bounds {lx lx' : ℝ} {logLo logHi llLo llHi dLo dHi : ℤ}
    (hlx : 1 ≤ lx) (hinc : lx ≤ lx')
    (hlogLo_pos : 0 < logLo) (hlogLo : (logLo : ℝ) / SW18 ≤ lx) (hlogHi : lx ≤ (logHi : ℝ) / SW18)
    (hllLo : (llLo : ℝ) / SW18 ≤ Real.log lx) (hllHi : Real.log lx ≤ (llHi : ℝ) / SW18)
    (hdLo0 : 0 ≤ dLo) (hdLo : (dLo : ℝ) / SW18 ≤ lx' - lx) (hdHi : lx' - lx ≤ (dHi : ℝ) / SW18) :
    let dlHi := divHi18 dHi logLo
    let dlLo := divLo18 dLo logHi - ceilDiv (mulHi18 dlHi dlHi) 2
    ((llLo + dlLo : ℤ) : ℝ) / SW18 ≤ Real.log lx' ∧
    Real.log lx' ≤ ((llHi + dlHi : ℤ) : ℝ) / SW18 := by
  have hlx_pos : 0 < lx := by linarith
  have hlx'_pos : 0 < lx' := by linarith
  have hlogHi_pos : 0 < logHi := by
    have : (0 : ℝ) < (logHi : ℝ) := by
      have := (le_div_iff₀ SW18_real_pos).mp hlogHi; nlinarith [SW18_real_pos]
    exact_mod_cast this
  set s := (lx' - lx) / lx
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hlx_pos.le
  have hdiff : Real.log lx' - Real.log lx = Real.log (1 + s) := by
    rw [← Real.log_div hlx'_pos.ne' hlx_pos.ne']
    congr 1; dsimp [s]; field_simp [hlx_pos.ne']; ring
  have hsHi : s ≤ (divHi18 dHi logLo : ℝ) / SW18 :=
    divHi18_sound (by linarith) hlogLo_pos hdHi hlogLo
  have hsLo : (divLo18 dLo logHi : ℝ) / SW18 ≤ s :=
    divLo18_sound hdLo0 hlogHi_pos hdLo hlogHi hlx_pos
  have hsqHi : s ^ 2 ≤ (mulHi18 (divHi18 dHi logLo) (divHi18 dHi logLo) : ℝ) / SW18 := by
    rw [sq]; exact mulHi18_sound hs0 hs0 hsHi hsHi
  have hhalf : s ^ 2 / 2 ≤ (ceilDiv (mulHi18 (divHi18 dHi logLo) (divHi18 dHi logLo)) 2 : ℝ) / SW18 := by
    have hc : (mulHi18 (divHi18 dHi logLo) (divHi18 dHi logLo) : ℝ) / 2 ≤
        (ceilDiv (mulHi18 (divHi18 dHi logLo) (divHi18 dHi logLo)) 2 : ℝ) := by
      simpa using le_ceilDiv_real (n := mulHi18 (divHi18 dHi logLo) (divHi18 dHi logLo)) (d := 2) (hd := by norm_num)
    have h2 : ((mulHi18 (divHi18 dHi logLo) (divHi18 dHi logLo) : ℝ) / SW18) / 2 ≤
        (ceilDiv (mulHi18 (divHi18 dHi logLo) (divHi18 dHi logLo)) 2 : ℝ) / SW18 := by
      rw [div_div, le_div_iff₀ SW18_real_pos]
      have : (mulHi18 (divHi18 dHi logLo) (divHi18 dHi logLo) : ℝ) / (SW18 * 2) * SW18 =
          (mulHi18 (divHi18 dHi logLo) (divHi18 dHi logLo) : ℝ) / 2 := by field_simp [SW18_real_pos.ne']
      rw [this]; exact hc
    linarith [hsqHi, h2]
  constructor
  · have hlb := sub_half_sq_le_log_one_add hs0
    have hsplit : ((llLo + (divLo18 dLo logHi - ceilDiv (mulHi18 (divHi18 dHi logLo) (divHi18 dHi logLo)) 2) : ℤ) : ℝ) / SW18 =
        (llLo : ℝ) / SW18 + (divLo18 dLo logHi : ℝ) / SW18 -
        (ceilDiv (mulHi18 (divHi18 dHi logLo) (divHi18 dHi logLo)) 2 : ℝ) / SW18 := by
      push_cast; ring
    rw [hsplit]; linarith [hdiff, hlb, hllLo, hsLo, hhalf]
  · have hub := log_one_add_le_self hs0
    have hsplit : ((llHi + divHi18 dHi logLo : ℤ) : ℝ) / SW18 =
        (llHi : ℝ) / SW18 + (divHi18 dHi logLo : ℝ) / SW18 := by push_cast; ring
    rw [hsplit]; linarith [hdiff, hub, hllHi, hsHi]

private lemma ceilDiv_eq_ediv {n d : ℤ} (hn : 0 ≤ n) (hd : 0 < d) :
    ceilDiv n d = (n + d - 1) / d := by
  cases n with
  | ofNat nn =>
    cases d with
    | ofNat dd =>
      cases dd with
      | zero => exfalso; lia
      | succ dd =>
        change (((nn + dd) / (dd + 1) : ℕ) : ℤ) = ((nn : ℤ) + ((dd + 1 : ℕ) : ℤ) - 1) / ((dd + 1 : ℕ) : ℤ)
        have h1 : (nn : ℤ) + ((dd + 1 : ℕ) : ℤ) - 1 = ((nn + dd : ℕ) : ℤ) := by push_cast; ring
        rw [h1]; rfl
    | negSucc _ => exfalso; lia
  | negSucc _ => exfalso; lia

private lemma two_w_dLo_eq (xL w : ℕ) :
    (2 * (w : ℤ) * SW18) / (xL : ℤ) - ceilDiv (2 * (w : ℤ) * (w : ℤ) * SW18) ((xL : ℤ) * (xL : ℤ)) =
    (((2 * w : ℕ) : ℤ) * SW18) / (xL : ℤ) - ceilDiv (((2 * w : ℕ) : ℤ) * ((2 * w : ℕ) : ℤ) * SW18) (2 * (xL : ℤ) * (xL : ℤ)) := by
  have h1 : ((2 * w : ℕ) : ℤ) = 2 * (w : ℤ) := by push_cast; rfl
  rw [h1]
  refine congrArg (fun z => (2 * (w : ℤ) * SW18) / (xL : ℤ) - z) ?_
  have hnum : 2 * (w : ℤ) * (2 * (w : ℤ)) * SW18 = 2 * (2 * (w : ℤ) * (w : ℤ) * SW18) := by ring
  have hden : 2 * (xL : ℤ) * (xL : ℤ) = 2 * ((xL : ℤ) * (xL : ℤ)) := by ring
  by_cases hx : xL = 0
  · subst hx
    have h0 : ∀ n : ℤ, ceilDiv n 0 = 0 := fun n => by
      cases n <;> simp [ceilDiv]
    simp only [Nat.cast_zero, mul_zero, h0]
  · have hd0 : 0 < (xL : ℤ) * (xL : ℤ) := by positivity
    have hn0 : 0 ≤ 2 * (w : ℤ) * (w : ℤ) * SW18 := mul_nonneg (by positivity) SW18_nonneg_z
    rw [hnum, hden, ceilDiv_eq_ediv hn0 hd0, ceilDiv_eq_ediv (mul_nonneg (by norm_num) hn0) (mul_pos two_pos hd0)]
    have hstep : ∀ (a b : ℤ), 0 < b → (2 * a + 2 * b - 1) / (2 * b) = (a + b - 1) / b := fun a b _ => by
      rw [← Int.ediv_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
      have h2a : (2 * a + 2 * b - 1) / 2 = a + b - 1 := by lia
      rw [h2a]
    exact (hstep _ _ hd0).symm

private lemma dLo_nonneg {x Δ : ℕ} (hx : 2 * Δ ≤ x) (hΔ : 1 ≤ Δ) (hxhi : x ≤ 200000000) :
    0 ≤ ((Δ : ℤ) * SW18) / (x : ℤ) - ceilDiv ((Δ : ℤ) * (Δ : ℤ) * SW18) (2 * (x : ℤ) * (x : ℤ)) := by
  have hx_pos : (0 : ℤ) < (x : ℤ) := by lia
  have h1 : (Δ : ℤ) * SW18 / (x : ℤ) ≥ (Δ : ℤ) * SW18 / (2 * (x : ℤ)) + 2 := by
    have hsw : SW18 = 1000000000000000000 := rfl
    have hq : 2 * (x : ℤ) * 2 + 2 * (x : ℤ) ≤ (Δ : ℤ) * SW18 := by nlinarith
    have hmul : (((Δ : ℤ) * SW18) / (2 * (x : ℤ)) + 2) * (x : ℤ) ≤ (Δ : ℤ) * SW18 := by
      have hm := Int.ediv_mul_le ((Δ : ℤ) * SW18) (show (2 * (x : ℤ)) ≠ 0 by lia)
      nlinarith
    exact (Int.le_ediv_iff_mul_le hx_pos).mpr hmul
  have h2 : ceilDiv ((Δ : ℤ) * (Δ : ℤ) * SW18) (2 * (x : ℤ) * (x : ℤ)) ≤
      ((Δ : ℤ) * SW18) / (2 * (x : ℤ)) + 1 := by
    have hd : 0 < 2 * (x : ℤ) * (x : ℤ) := by nlinarith
    have hn : 0 ≤ (Δ : ℤ) * (Δ : ℤ) * SW18 := mul_nonneg (by positivity) SW18_nonneg_z
    rw [ceilDiv_eq_ediv hn hd]
    have hmul : (Δ : ℤ) * (Δ : ℤ) * SW18 + 2 * (x : ℤ) * (x : ℤ) - 1 <
        (((Δ : ℤ) * SW18) / (2 * (x : ℤ)) + 2) * (2 * (x : ℤ) * (x : ℤ)) := by
      have hm : (Δ : ℤ) * SW18 < (((Δ : ℤ) * SW18) / (2 * (x : ℤ)) + 1) * (2 * (x : ℤ)) := by
        have hrem := Int.mul_ediv_add_emod ((Δ : ℤ) * SW18) (2 * (x : ℤ))
        have hmod := Int.emod_lt_of_pos ((Δ : ℤ) * SW18) (by lia : 0 < 2 * (x : ℤ))
        linarith
      have hΔle : (Δ : ℤ) ≤ (x : ℤ) := by lia
      have h1_mul : (Δ : ℤ) * ((Δ : ℤ) * SW18) ≤ (x : ℤ) * ((Δ : ℤ) * SW18) :=
        mul_le_mul_of_nonneg_right hΔle (mul_nonneg (by lia) SW18_nonneg_z)
      have h2_mul : (x : ℤ) * ((Δ : ℤ) * SW18) < (x : ℤ) * ((((Δ : ℤ) * SW18) / (2 * (x : ℤ)) + 1) * (2 * (x : ℤ))) :=
        mul_lt_mul_of_pos_left hm hx_pos
      linarith
    have hlt := (Int.ediv_lt_iff_lt_mul hd).mpr hmul
    lia
  lia

private lemma budS_le_real {x : ℕ} {logLo : ℤ}
    (hx : 1 ≤ x) (hlogLo0 : 0 ≤ logLo) (hlogLo : (logLo : ℝ) / SW18 ≤ Real.log (x : ℝ)) :
    (((120 * logLo) / ((Nat.sqrt (x * 1000000) + 1 : ℕ) : ℤ) : ℤ) : ℝ) / SW18 ≤
      (3 / 25 : ℝ) * Real.log (x : ℝ) / Real.sqrt (x : ℝ) := by
  have hsq_gt : Real.sqrt (x : ℝ) * 1000 < ((Nat.sqrt (x * 1000000) + 1 : ℕ) : ℝ) := by
    have hlt : x * 1000000 < (Nat.sqrt (x * 1000000) + 1) ^ 2 := by
      rw [sq]; exact Nat.lt_succ_sqrt (x * 1000000)
    have hltR : (x : ℝ) * 1000000 < (((Nat.sqrt (x * 1000000) + 1 : ℕ) : ℝ)) ^ 2 := by exact_mod_cast hlt
    have hsq_eq : (Real.sqrt (x : ℝ) * 1000) ^ 2 = (x : ℝ) * 1000000 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg x)]; norm_num
    nlinarith [Real.sqrt_nonneg (x : ℝ), show (0 : ℝ) ≤ ((Nat.sqrt (x * 1000000) + 1 : ℕ) : ℝ) by positivity]
  have hd_pos : (0 : ℤ) < ((Nat.sqrt (x * 1000000) + 1 : ℕ) : ℤ) := by positivity
  have hdiv : (((120 * logLo) / ((Nat.sqrt (x * 1000000) + 1 : ℕ) : ℤ) : ℤ) : ℝ) ≤
      (120 * (logLo : ℝ)) / ((Nat.sqrt (x * 1000000) + 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hd_pos)]
    have hm := Int.ediv_mul_le (120 * logLo) hd_pos.ne'
    exact_mod_cast hm
  have h1 : (((120 * logLo) / ((Nat.sqrt (x * 1000000) + 1 : ℕ) : ℤ) : ℤ) : ℝ) / SW18 ≤
      (120 * ((logLo : ℝ) / SW18)) / ((Nat.sqrt (x * 1000000) + 1 : ℕ) : ℝ) := by
    calc _ ≤ ((120 * (logLo : ℝ)) / ((Nat.sqrt (x * 1000000) + 1 : ℕ) : ℝ)) / SW18 :=
            div_le_div_of_nonneg_right hdiv SW18_real_pos.le
      _ = (120 * ((logLo : ℝ) / SW18)) / ((Nat.sqrt (x * 1000000) + 1 : ℕ) : ℝ) := by ring
  have h2 : (120 * ((logLo : ℝ) / SW18)) / ((Nat.sqrt (x * 1000000) + 1 : ℕ) : ℝ) ≤
      (120 * Real.log (x : ℝ)) / (Real.sqrt (x : ℝ) * 1000) := by
    have hlog_nn : 0 ≤ (logLo : ℝ) / SW18 := div_nonneg ((by exact_mod_cast hlogLo0 : (0 : ℝ) ≤ (logLo : ℝ))) SW18_real_pos.le
    have hnum : 120 * ((logLo : ℝ) / SW18) ≤ 120 * Real.log (x : ℝ) := by linarith
    have hsq_pos : 0 < Real.sqrt (x : ℝ) * 1000 := mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hx)) (by norm_num)
    calc _ ≤ (120 * Real.log (x : ℝ)) / ((Nat.sqrt (x * 1000000) + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (120 * Real.log (x : ℝ)) / (Real.sqrt (x : ℝ) * 1000) :=
            div_le_div_of_nonneg_left (by linarith) hsq_pos hsq_gt.le
  calc _ ≤ (120 * Real.log (x : ℝ)) / (Real.sqrt (x : ℝ) * 1000) := h1.trans h2
    _ = (3 / 25 : ℝ) * Real.log (x : ℝ) / Real.sqrt (x : ℝ) := by ring

private lemma budT_le_real {x : ℕ} {cNum cDen : ℤ} {logLo : ℤ}
    (hcNum : 0 ≤ cNum) (hcDen : 0 < cDen)
    (hlogLo0 : 0 ≤ logLo) (hlogLo : (logLo : ℝ) / SW18 ≤ Real.log (x : ℝ)) :
    (((cNum * (Nat.sqrt x : ℤ) * mulLo18 logLo logLo) / cDen : ℤ) : ℝ) / SW18 ≤
      ((cNum : ℝ) / (cDen : ℝ)) * Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2 := by
  have hsq_le : ((Nat.sqrt x : ℕ) : ℝ) ≤ Real.sqrt (x : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have := Nat.sqrt_le x
    exact_mod_cast (by simpa [sq] using this : (Nat.sqrt x) ^ 2 ≤ x)
  have hmul_le : (mulLo18 logLo logLo : ℝ) / SW18 ≤ (Real.log (x : ℝ)) ^ 2 := by
    rw [sq]; exact mulLo18_sound hlogLo0 hlogLo0 hlogLo hlogLo
  have hmul_nn : 0 ≤ (mulLo18 logLo logLo : ℝ) / SW18 := by
    unfold mulLo18
    have : 0 ≤ (logLo * logLo) / SW18 := Int.ediv_nonneg (mul_nonneg hlogLo0 hlogLo0) SW18_nonneg_z
    exact div_nonneg ((by exact_mod_cast this : (0 : ℝ) ≤ ((logLo * logLo) / SW18 : ℤ))) SW18_real_pos.le
  have hdiv : (((cNum * (Nat.sqrt x : ℤ) * mulLo18 logLo logLo) / cDen : ℤ) : ℝ) ≤
      ((cNum : ℝ) * ((Nat.sqrt x : ℕ) : ℝ) * (mulLo18 logLo logLo : ℝ)) / (cDen : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hcDen)]
    have hm := Int.ediv_mul_le (cNum * (Nat.sqrt x : ℤ) * mulLo18 logLo logLo) hcDen.ne'
    exact_mod_cast hm
  have h1 : (((cNum * (Nat.sqrt x : ℤ) * mulLo18 logLo logLo) / cDen : ℤ) : ℝ) / SW18 ≤
      ((cNum : ℝ) / (cDen : ℝ)) * ((Nat.sqrt x : ℕ) : ℝ) * ((mulLo18 logLo logLo : ℝ) / SW18) := by
    calc _ ≤ (((cNum : ℝ) * ((Nat.sqrt x : ℕ) : ℝ) * (mulLo18 logLo logLo : ℝ)) / (cDen : ℝ)) / SW18 :=
            div_le_div_of_nonneg_right hdiv SW18_real_pos.le
      _ = ((cNum : ℝ) / (cDen : ℝ)) * ((Nat.sqrt x : ℕ) : ℝ) * ((mulLo18 logLo logLo : ℝ) / SW18) := by ring
  have hprod : ((Nat.sqrt x : ℕ) : ℝ) * ((mulLo18 logLo logLo : ℝ) / SW18) ≤
      Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2 :=
    mul_le_mul hsq_le hmul_le hmul_nn (Real.sqrt_nonneg _)
  have hc_nn : 0 ≤ (cNum : ℝ) / (cDen : ℝ) := div_nonneg ((by exact_mod_cast hcNum : (0 : ℝ) ≤ (cNum : ℝ))) (Int.cast_pos.mpr hcDen).le
  calc _ ≤ ((cNum : ℝ) / (cDen : ℝ)) * (((Nat.sqrt x : ℕ) : ℝ) * ((mulLo18 logLo logLo : ℝ) / SW18)) := by linarith
    _ ≤ ((cNum : ℝ) / (cDen : ℝ)) * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hprod hc_nn
    _ = ((cNum : ℝ) / (cDen : ℝ)) * Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2 := by ring

/-! ## Section 4: Soundness of `SwQrSoundThetaCheck` Walkers & Shards -/

/-- Exact Mertens enclosure property at a real point `x` (both right- and left-limit). -/
def MertensPt (x : ℝ) : Prop :=
  primeRecipSum x - Real.log (Real.log x) - (C0_SW18 : ℝ) / SW18 ≤
    (3 / 25 : ℝ) * Real.log x / Real.sqrt x ∧
  (C0_SW18 : ℝ) / SW18 + Real.log (Real.log x) - primeRecipSumLeft x + (TAIL_U0_SW18 : ℝ) / SW18 ≤
    (3 / 25 : ℝ) * Real.log x / Real.sqrt x

/-- Exact `|θ(x) - x| ≤ C √x (log x)^2` property at `x` (both right- and left-limit). -/
def ThetaPt (C x : ℝ) : Prop :=
  |Chebyshev.theta x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 2 ∧
  |thetaLeft x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 2

private lemma mertensUpper_of_pt {a b x sHi llALo : ℝ}
    (ha8 : 8 ≤ a) (hax : a ≤ x) (hxb : x ≤ b)
    (hSx : primeRecipSum x ≤ sHi) (hllA : llALo ≤ Real.log (Real.log a))
    (hub : sHi - llALo - (C0_SW18 : ℝ) / SW18 ≤ (3 / 25 : ℝ) * Real.log b / Real.sqrt b) :
    primeRecipSum x - Real.log (Real.log x) - (C0_SW18 : ℝ) / SW18 ≤
      (3 / 25 : ℝ) * Real.log x / Real.sqrt x := by
  have hll_lo : Real.log (Real.log a) ≤ Real.log (Real.log x) :=
    Real.log_le_log (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) hax)
  have hbud : (3 / 25 : ℝ) * Real.log b / Real.sqrt b ≤ (3 / 25 : ℝ) * Real.log x / Real.sqrt x := by
    have hanti := log_div_sqrt_antitone (le_trans ha8 hax) hxb
    calc (3 / 25 : ℝ) * Real.log b / Real.sqrt b = (3 / 25 : ℝ) * (Real.log b / Real.sqrt b) := by ring
      _ ≤ (3 / 25 : ℝ) * (Real.log x / Real.sqrt x) := mul_le_mul_of_nonneg_left hanti (by norm_num)
      _ = (3 / 25 : ℝ) * Real.log x / Real.sqrt x := by ring
  linarith

private lemma mertensLowerLeft_of_pt {a b x sLo llBHi : ℝ}
    (ha8 : 8 ≤ a) (hax : a ≤ x) (hxb : x ≤ b)
    (hSLx : sLo ≤ primeRecipSumLeft x) (hllB : Real.log (Real.log b) ≤ llBHi)
    (hlb : (C0_SW18 : ℝ) / SW18 + llBHi - sLo + (TAIL_U0_SW18 : ℝ) / SW18 ≤ (3 / 25 : ℝ) * Real.log b / Real.sqrt b) :
    (C0_SW18 : ℝ) / SW18 + Real.log (Real.log x) - primeRecipSumLeft x + (TAIL_U0_SW18 : ℝ) / SW18 ≤
      (3 / 25 : ℝ) * Real.log x / Real.sqrt x := by
  have hll_hi : Real.log (Real.log x) ≤ Real.log (Real.log b) :=
    Real.log_le_log (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) hxb)
  have hbud : (3 / 25 : ℝ) * Real.log b / Real.sqrt b ≤ (3 / 25 : ℝ) * Real.log x / Real.sqrt x := by
    have hanti := log_div_sqrt_antitone (le_trans ha8 hax) hxb
    calc (3 / 25 : ℝ) * Real.log b / Real.sqrt b = (3 / 25 : ℝ) * (Real.log b / Real.sqrt b) := by ring
      _ ≤ (3 / 25 : ℝ) * (Real.log x / Real.sqrt x) := mul_le_mul_of_nonneg_left hanti (by norm_num)
      _ = (3 / 25 : ℝ) * Real.log x / Real.sqrt x := by ring
  linarith

private lemma thetaAbs_of_pt {C a b x val thLo thHi : ℝ}
    (hC : 0 ≤ C) (ha1 : 1 ≤ a) (hax : a ≤ x) (hxb : x ≤ b)
    (hvLo : thLo ≤ val) (hvHi : val ≤ thHi)
    (hub : thHi - a ≤ C * Real.sqrt a * (Real.log a) ^ 2)
    (hlb : b - thLo ≤ C * Real.sqrt a * (Real.log a) ^ 2) :
    |val - x| ≤ C * Real.sqrt x * (Real.log x) ^ 2 := by
  have hlog_nn : 0 ≤ Real.log a := Real.log_nonneg ha1
  have hlog_mono : Real.log a ≤ Real.log x := Real.log_le_log (by linarith) hax
  have hbud : C * Real.sqrt a * (Real.log a) ^ 2 ≤ C * Real.sqrt x * (Real.log x) ^ 2 := by
    have hsq : Real.sqrt a ≤ Real.sqrt x := Real.sqrt_le_sqrt hax
    have hlp : (Real.log a) ^ 2 ≤ (Real.log x) ^ 2 := sq_le_sq' (by linarith) hlog_mono
    have hmul : Real.sqrt a * (Real.log a) ^ 2 ≤ Real.sqrt x * (Real.log x) ^ 2 :=
      mul_le_mul hsq hlp (sq_nonneg _) (Real.sqrt_nonneg _)
    calc C * Real.sqrt a * (Real.log a) ^ 2 = C * (Real.sqrt a * (Real.log a) ^ 2) := by ring
      _ ≤ C * (Real.sqrt x * (Real.log x) ^ 2) := mul_le_mul_of_nonneg_left hmul hC
      _ = C * Real.sqrt x * (Real.log x) ^ 2 := by ring
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Invariant tracked by `MidSmallAcc`. -/
structure MidSmallInv (st : MidSmallAcc) : Prop where
  pos_ge : 2 ≤ st.pos
  pos_le : st.pos ≤ 81922
  th_lo  : (st.thLo : ℝ) / SW18 ≤ Chebyshev.theta ((2 * st.pos : ℕ) : ℝ)
  th_hi  : Chebyshev.theta ((2 * st.pos : ℕ) : ℝ) ≤ (st.thHi : ℝ) / SW18
  s_lo   : (st.sLo : ℝ) / SW18 ≤ primeRecipSum ((2 * st.pos : ℕ) : ℝ)
  s_hi   : primeRecipSum ((2 * st.pos : ℕ) : ℝ) ≤ (st.sHi : ℝ) / SW18
  log_ge : SW18 ≤ st.logLo
  log_lo : (st.logLo : ℝ) / SW18 ≤ Real.log ((2 * st.pos : ℕ) : ℝ)
  log_hi : Real.log ((2 * st.pos : ℕ) : ℝ) ≤ (st.logHi : ℝ) / SW18
  ll_lo  : (st.llLo : ℝ) / SW18 ≤ Real.log (Real.log ((2 * st.pos : ℕ) : ℝ))
  ll_hi  : Real.log (Real.log ((2 * st.pos : ℕ) : ℝ)) ≤ (st.llHi : ℝ) / SW18

private lemma refreshMidSmall_inv {st : MidSmallAcc}
    (hge : 2 ≤ st.pos) (hle : st.pos ≤ 81922)
    (hthLo : (st.thLo : ℝ) / SW18 ≤ Chebyshev.theta ((2 * st.pos : ℕ) : ℝ))
    (hthHi : Chebyshev.theta ((2 * st.pos : ℕ) : ℝ) ≤ (st.thHi : ℝ) / SW18)
    (hsLo : (st.sLo : ℝ) / SW18 ≤ primeRecipSum ((2 * st.pos : ℕ) : ℝ))
    (hsHi : primeRecipSum ((2 * st.pos : ℕ) : ℝ) ≤ (st.sHi : ℝ) / SW18) :
    MidSmallInv (refreshMidSmall st) := by
  have hbd := log_ll_exact_bounds (x := 2 * st.pos) (by lia) (by lia)
  exact ⟨hge, hle, hthLo, hthHi, hsLo, hsHi, hbd.1, hbd.2.1, hbd.2.2.1, hbd.2.2.2.1, hbd.2.2.2.2⟩

private lemma smallInitSt_inv : MidSmallInv smallInitSt := by
  unfold smallInitSt
  refine refreshMidSmall_inv (by decide) (by decide) ?_ ?_ ?_ ?_
  · have hth4 : Chebyshev.theta ((2 * 2 : ℕ) : ℝ) = Real.log 2 + Real.log 3 := by
      rw [theta_eq_sum_primes _ (by positivity)]
      have hset : (Finset.Iic (Nat.floor ((2 * 2 : ℕ) : ℝ))).filter Nat.Prime = {2, 3} := by
        rw [Nat.floor_natCast]; decide
      rw [hset, Finset.sum_pair (by decide)]; norm_num
    rw [hth4]
    have h2 : (logPosLo18 2 1 : ℝ) / SW18 ≤ Real.log 2 := by
      simpa using logPosLo18_sound (num := 2) (den := 1) one_pos (by decide) (by rw [one_mul]; exact lt_of_lt_of_le (by decide : 2 < 2 ^ 10) (two_pow_le_of_le (by decide : 10 ≤ 200)))
    have h3 : (logPosLo18 3 1 : ℝ) / SW18 ≤ Real.log 3 := by
      simpa using logPosLo18_sound (num := 3) (den := 1) one_pos (by decide) (by rw [one_mul]; exact lt_of_lt_of_le (by decide : 3 < 2 ^ 10) (two_pow_le_of_le (by decide : 10 ≤ 200)))
    push_cast; rw [add_div]; linarith
  · have hth4 : Chebyshev.theta ((2 * 2 : ℕ) : ℝ) = Real.log 2 + Real.log 3 := by
      rw [theta_eq_sum_primes _ (by positivity)]
      have hset : (Finset.Iic (Nat.floor ((2 * 2 : ℕ) : ℝ))).filter Nat.Prime = {2, 3} := by
        rw [Nat.floor_natCast]; decide
      rw [hset, Finset.sum_pair (by decide)]; norm_num
    rw [hth4]
    have h2 : Real.log 2 ≤ (logPosHi18 2 1 : ℝ) / SW18 := by
      simpa using logPosHi18_sound (num := 2) (den := 1) one_pos (by decide) (by rw [one_mul]; exact lt_of_lt_of_le (by decide : 2 < 2 ^ 10) (two_pow_le_of_le (by decide : 10 ≤ 200)))
    have h3 : Real.log 3 ≤ (logPosHi18 3 1 : ℝ) / SW18 := by
      simpa using logPosHi18_sound (num := 3) (den := 1) one_pos (by decide) (by rw [one_mul]; exact lt_of_lt_of_le (by decide : 3 < 2 ^ 10) (two_pow_le_of_le (by decide : 10 ≤ 200)))
    push_cast; rw [add_div]; linarith
  · have hs4 : primeRecipSum ((2 * 2 : ℕ) : ℝ) = 1 / 2 + 1 / 3 := by
      unfold primeRecipSum
      have hset : (Finset.Iic (Nat.floor ((2 * 2 : ℕ) : ℝ))).filter Nat.Prime = {2, 3} := by
        rw [Nat.floor_natCast]; decide
      rw [hset, Finset.sum_pair (by decide)]; norm_num
    rw [hs4]
    have h2 : ((SW18 / 2 : ℤ) : ℝ) / SW18 ≤ 1 / 2 := by rw [div_le_iff₀ SW18_real_pos]; norm_num [SW18]
    have h3 : ((SW18 / 3 : ℤ) : ℝ) / SW18 ≤ 1 / 3 := by rw [div_le_iff₀ SW18_real_pos]; norm_num [SW18]
    push_cast; rw [add_div]; linarith
  · have hs4 : primeRecipSum ((2 * 2 : ℕ) : ℝ) = 1 / 2 + 1 / 3 := by
      unfold primeRecipSum
      have hset : (Finset.Iic (Nat.floor ((2 * 2 : ℕ) : ℝ))).filter Nat.Prime = {2, 3} := by
        rw [Nat.floor_natCast]; decide
      rw [hset, Finset.sum_pair (by decide)]; norm_num
    rw [hs4]
    have h2 : (1 : ℝ) / 2 ≤ (ceilDiv SW18 2 : ℝ) / SW18 := by
      rw [le_div_iff₀ SW18_real_pos]; norm_num [SW18, ceilDiv]
    have h3 : (1 : ℝ) / 3 ≤ (ceilDiv SW18 3 : ℝ) / SW18 := by
      rw [le_div_iff₀ SW18_real_pos]; norm_num [SW18, ceilDiv]
    push_cast; rw [add_div]; linarith

private lemma checkSmallBitFast_sound {st : MidSmallAcc}
    (hinv : MidSmallInv st) (hpos_lt : st.pos < 2050)
    (hok : (checkSmallBitFast (decide (2 * st.pos + 1).Prime) st).ok = true) :
    let st' := checkSmallBitFast (decide (2 * st.pos + 1).Prime) st
    st'.pos = st.pos + 1 ∧ MidSmallInv st' ∧
    (∀ x, (25 : ℝ) ≤ x → ((2 * st.pos : ℕ) : ℝ) ≤ x → x < ((2 * (st.pos + 1) : ℕ) : ℝ) → MertensPt x) ∧
    (2980 ≤ 2 * st.pos → ∀ x, ((2 * st.pos : ℕ) : ℝ) ≤ x → x < ((2 * (st.pos + 1) : ℕ) : ℝ) →
      ThetaPt (199 / 5000) x) := by
  have hst_ok : st.ok = true := by
    by_contra h; have hf : st.ok = false := Bool.eq_false_iff.mpr h
    unfold checkSmallBitFast at hok; simp [hf] at hok
  unfold checkSmallBitFast at hok ⊢
  simp only [hst_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  set x0 := 2 * st.pos
  set p := 2 * st.pos + 1
  set x2 := 2 * st.pos + 2
  set exact := Nat.blt x0 256
  set logPLo := if exact then logPosLo18 p 1 else st.logLo + SW18 / (x0 : ℤ) - ceilDiv SW18 (2 * (x0 : ℤ) * (x0 : ℤ))
  set logPHi := if exact then logPosHi18 p 1 else st.logHi + ceilDiv SW18 (x0 : ℤ)
  set log2Lo := if exact then logPosLo18 x2 1 else logPLo + SW18 / (p : ℤ) - ceilDiv SW18 (2 * (p : ℤ) * (p : ℤ))
  set log2Hi := if exact then logPosHi18 x2 1 else logPHi + ceilDiv SW18 (p : ℤ)
  set llPLo := if exact then logPosLo18 logPLo.toNat SW18_NAT
               else st.llLo + divLo18 (SW18 / (x0 : ℤ) - ceilDiv SW18 (2 * (x0 : ℤ) * (x0 : ℤ))) st.logHi -
                 ceilDiv (mulHi18 (divHi18 (ceilDiv SW18 (x0 : ℤ)) st.logLo) (divHi18 (ceilDiv SW18 (x0 : ℤ)) st.logLo)) 2
  set llPHi := if exact then logPosHi18 logPHi.toNat SW18_NAT
               else st.llHi + divHi18 (ceilDiv SW18 (x0 : ℤ)) st.logLo
  set ll2Lo := if exact then logPosLo18 log2Lo.toNat SW18_NAT
               else llPLo + divLo18 (SW18 / (p : ℤ) - ceilDiv SW18 (2 * (p : ℤ) * (p : ℤ))) logPHi -
                 ceilDiv (mulHi18 (divHi18 (ceilDiv SW18 (p : ℤ)) logPLo) (divHi18 (ceilDiv SW18 (p : ℤ)) logPLo)) 2
  set ll2Hi := if exact then logPosHi18 log2Hi.toNat SW18_NAT
               else llPHi + divHi18 (ceilDiv SW18 (p : ℤ)) logPLo
  set thLo' := if decide p.Prime then st.thLo + logPLo else st.thLo
  set thHi' := if decide p.Prime then st.thHi + logPHi else st.thHi
  set sLo' := if decide p.Prime then st.sLo + SW18 / (p : ℤ) else st.sLo
  set sHi' := if decide p.Prime then st.sHi + ceilDiv SW18 (p : ℤ) else st.sHi
  have hlogP : SW18 ≤ logPLo ∧ (logPLo : ℝ) / SW18 ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ (logPHi : ℝ) / SW18 ∧
      (llPLo : ℝ) / SW18 ≤ Real.log (Real.log (p : ℝ)) ∧ Real.log (Real.log (p : ℝ)) ≤ (llPHi : ℝ) / SW18 := by
    by_cases hex : exact = true
    · have hp_ex := log_ll_exact_bounds (x := p) (by have := hinv.pos_ge; lia) (by lia)
      simp only [logPLo, logPHi, llPLo, llPHi, hex, ↓reduceIte]; exact hp_ex
    · have hexF : exact = false := Bool.eq_false_iff.mpr hex
      have hx0_ge : 256 ≤ x0 := by
        have : ¬ x0 < 256 := by intro h; exact hex (by simpa [exact, Nat.blt_eq] using h)
        lia
      have hd1_nn : 0 ≤ SW18 / (x0 : ℤ) - ceilDiv SW18 (2 * (x0 : ℤ) * (x0 : ℤ)) := by
        simpa [one_mul] using dLo_nonneg (x := x0) (Δ := 1) (by lia) le_rfl (by lia)
      have hinc1 := log_inc_bounds (x := x0) (Δ := 1) (by lia) one_pos hinv.log_lo hinv.log_hi
      have hll1 := ll_inc_bounds
        (lx := Real.log (x0 : ℝ)) (lx' := Real.log ((x0 + 1 : ℕ) : ℝ))
        (by
          have he : Real.exp 1 ≤ (x0 : ℝ) :=
            le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 4))) (by exact_mod_cast (show 4 ≤ x0 by lia))
          rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he)
        (Real.log_le_log (by positivity) (by exact_mod_cast (show x0 ≤ x0 + 1 by lia)))
        (lt_of_lt_of_le SW18_pos_z hinv.log_ge)
        hinv.log_lo hinv.log_hi hinv.ll_lo hinv.ll_hi
        hd1_nn
        (by have h := hinc1.1; simp only [Nat.cast_one, one_mul] at h; exact h)
        (by have h := hinc1.2.1; simp only [Nat.cast_one, one_mul] at h; exact h)
      simp only [logPLo, logPHi, llPLo, llPHi, hexF, Bool.false_eq_true, ↓reduceIte]
      have hp_eq : x0 + 1 = p := by lia
      rw [← hp_eq]
      refine ⟨by have := hinv.log_ge; lia, ?_, ?_, ?_, ?_⟩
      · have h := hinc1.2.2.1; simp only [Nat.cast_one, one_mul] at h; rw [← add_sub_assoc] at h; exact h
      · have h := hinc1.2.2.2; simp only [Nat.cast_one, one_mul] at h; exact h
      · have h := hll1.1; rw [← add_sub_assoc] at h; exact h
      · exact hll1.2
  have hlog2 : SW18 ≤ log2Lo ∧ (log2Lo : ℝ) / SW18 ≤ Real.log (x2 : ℝ) ∧ Real.log (x2 : ℝ) ≤ (log2Hi : ℝ) / SW18 ∧
      (ll2Lo : ℝ) / SW18 ≤ Real.log (Real.log (x2 : ℝ)) ∧ Real.log (Real.log (x2 : ℝ)) ≤ (ll2Hi : ℝ) / SW18 := by
    by_cases hex : exact = true
    · have h2_ex := log_ll_exact_bounds (x := x2) (by have := hinv.pos_ge; lia) (by lia)
      simp only [log2Lo, log2Hi, ll2Lo, ll2Hi, hex, ↓reduceIte]; exact h2_ex
    · have hexF : exact = false := Bool.eq_false_iff.mpr hex
      have hx0_ge : 256 ≤ x0 := by
        have : ¬ x0 < 256 := by intro h; exact hex (by simpa [exact, Nat.blt_eq] using h)
        lia
      have hd2_nn : 0 ≤ SW18 / (p : ℤ) - ceilDiv SW18 (2 * (p : ℤ) * (p : ℤ)) := by
        simpa [one_mul] using dLo_nonneg (x := p) (Δ := 1) (by lia) le_rfl (by lia)
      have hinc2 := log_inc_bounds (x := p) (Δ := 1) (by lia) one_pos hlogP.2.1 hlogP.2.2.1
      have hll2 := ll_inc_bounds
        (lx := Real.log (p : ℝ)) (lx' := Real.log ((p + 1 : ℕ) : ℝ))
        (by
          have he : Real.exp 1 ≤ (p : ℝ) :=
            le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 4))) (by exact_mod_cast (show 4 ≤ p by lia))
          rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he)
        (Real.log_le_log (by positivity) (by exact_mod_cast (show p ≤ p + 1 by lia)))
        (lt_of_lt_of_le SW18_pos_z hlogP.1)
        hlogP.2.1 hlogP.2.2.1 hlogP.2.2.2.1 hlogP.2.2.2.2
        hd2_nn
        (by have h := hinc2.1; simp only [Nat.cast_one, one_mul] at h; exact h)
        (by have h := hinc2.2.1; simp only [Nat.cast_one, one_mul] at h; exact h)
      simp only [log2Lo, log2Hi, ll2Lo, ll2Hi, hexF, Bool.false_eq_true, ↓reduceIte]
      have hx2_eq : p + 1 = x2 := by lia
      rw [← hx2_eq]
      refine ⟨by have := hlogP.1; lia, ?_, ?_, ?_, ?_⟩
      · have h := hinc2.2.2.1; simp only [Nat.cast_one, one_mul] at h; rw [← add_sub_assoc] at h; exact h
      · have h := hinc2.2.2.2; simp only [Nat.cast_one, one_mul] at h; exact h
      · have h := hll2.1; rw [← add_sub_assoc] at h; exact h
      · exact hll2.2
  have hstepT : Chebyshev.theta (p : ℝ) = Chebyshev.theta (x0 : ℝ) + (if p.Prime then Real.log (p : ℝ) else 0) ∧
      Chebyshev.theta (x2 : ℝ) = Chebyshev.theta (p : ℝ) := theta_step_odd st.pos (by have := hinv.pos_ge; lia)
  have hstepS : primeRecipSum (p : ℝ) = primeRecipSum (x0 : ℝ) + (if p.Prime then 1 / (p : ℝ) else 0) ∧
      primeRecipSum (x2 : ℝ) = primeRecipSum (p : ℝ) := primeRecipSum_step_odd st.pos (by have := hinv.pos_ge; lia)
  have hthP_lo : (thLo' : ℝ) / SW18 ≤ Chebyshev.theta (p : ℝ) := by
    dsimp [thLo']; rw [hstepT.1]
    by_cases hp : p.Prime
    · simp only [hp, decide_true, ↓reduceIte]; push_cast; rw [add_div]; linarith [hinv.th_lo, hlogP.2.1]
    · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]; exact hinv.th_lo
  have hthP_hi : Chebyshev.theta (p : ℝ) ≤ (thHi' : ℝ) / SW18 := by
    dsimp [thHi']; rw [hstepT.1]
    by_cases hp : p.Prime
    · simp only [hp, decide_true, ↓reduceIte]; push_cast; rw [add_div]; linarith [hinv.th_hi, hlogP.2.2.1]
    · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]; exact hinv.th_hi
  have hsP_lo : (sLo' : ℝ) / SW18 ≤ primeRecipSum (p : ℝ) := by
    dsimp [sLo']; rw [hstepS.1]
    by_cases hp : p.Prime
    · simp only [hp, decide_true, ↓reduceIte]; push_cast; rw [add_div]
      have hd : ((SW18 / (p : ℤ) : ℤ) : ℝ) / SW18 ≤ 1 / (p : ℝ) := by
        rw [div_le_div_iff₀ SW18_real_pos (by positivity), one_mul]
        have hm := Int.ediv_mul_le SW18 (show (p : ℤ) ≠ 0 by lia)
        exact_mod_cast hm
      linarith [hinv.s_lo, hd]
    · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]; exact hinv.s_lo
  have hsP_hi : primeRecipSum (p : ℝ) ≤ (sHi' : ℝ) / SW18 := by
    dsimp [sHi']; rw [hstepS.1]
    by_cases hp : p.Prime
    · simp only [hp, decide_true, ↓reduceIte]; push_cast; rw [add_div]
      have hd : 1 / (p : ℝ) ≤ (ceilDiv SW18 (p : ℤ) : ℝ) / SW18 := by
        rw [div_le_div_iff₀ (by positivity) SW18_real_pos, one_mul]
        have hc := le_ceilDiv_real (n := SW18) (d := (p : ℤ)) (hd := by positivity)
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < (p : ℝ))).mp (by simpa using hc)
        linarith
      linarith [hinv.s_hi, hd]
    · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]; exact hinv.s_hi
  have heq2 : 2 * (st.pos + 1) = x2 := by lia
  have hinv_any : ∀ okB : Bool, MidSmallInv
      { ok := okB, pos := st.pos + 1, thLo := thLo', thHi := thHi',
        sLo := sLo', sHi := sHi', logLo := log2Lo, logHi := log2Hi, llLo := ll2Lo, llHi := ll2Hi } := fun _ =>
    ⟨by have := hinv.pos_ge; lia, by lia,
     heq2 ▸ hstepT.2 ▸ hthP_lo, heq2 ▸ hstepT.2 ▸ hthP_hi,
     heq2 ▸ hstepS.2 ▸ hsP_lo, heq2 ▸ hstepS.2 ▸ hsP_hi,
     hlog2.1, heq2 ▸ hlog2.2.1, heq2 ▸ hlog2.2.2.1, heq2 ▸ hlog2.2.2.2.1, heq2 ▸ hlog2.2.2.2.2⟩
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨hokS1, hokS2⟩, hokT1⟩, hokT2⟩
  have hx0_np : ¬ x0.Prime := not_prime_two_mul hinv.pos_ge
  refine ⟨trivial, hinv_any _, ?_, ?_⟩
  · intro x hx25 hlo hhi
    rw [heq2] at hhi
    have hp_ge25 : 25 ≤ p := by
      have h25x2 : 25 < x2 := by exact_mod_cast (lt_of_le_of_lt hx25 hhi)
      lia
    have hble2 : Nat.ble 25 p = true := Nat.ble_eq.mpr hp_ge25
    simp only [hble2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bleInt_eq, decide_eq_true_eq] at hokS2
    have hbud2 := budS_le_real (x := x2) (logLo := log2Lo) (by lia) (le_trans SW18_nonneg_z hlog2.1) hlog2.2.1
    have hub2 : (sHi' : ℝ) / SW18 - (llPLo : ℝ) / SW18 - (C0_SW18 : ℝ) / SW18 ≤
        (3 / 25 : ℝ) * Real.log (x2 : ℝ) / Real.sqrt (x2 : ℝ) := by
      have h1 : ((sHi' - llPLo - C0_SW18 : ℤ) : ℝ) / SW18 ≤
          (((120 * log2Lo) / ((Nat.sqrt (x2 * 1000000) + 1 : ℕ) : ℤ) : ℤ) : ℝ) / SW18 :=
        div_le_div_of_nonneg_right (by exact_mod_cast hokS2.1) SW18_real_pos.le
      have h2 : ((sHi' - llPLo - C0_SW18 : ℤ) : ℝ) / SW18 =
          (sHi' : ℝ) / SW18 - (llPLo : ℝ) / SW18 - (C0_SW18 : ℝ) / SW18 := by push_cast; ring
      linarith
    have hlb2 : (C0_SW18 : ℝ) / SW18 + (ll2Hi : ℝ) / SW18 - (sLo' : ℝ) / SW18 + (TAIL_U0_SW18 : ℝ) / SW18 ≤
        (3 / 25 : ℝ) * Real.log (x2 : ℝ) / Real.sqrt (x2 : ℝ) := by
      have h1 : ((C0_SW18 + ll2Hi - sLo' + TAIL_U0_SW18 : ℤ) : ℝ) / SW18 ≤
          (((120 * log2Lo) / ((Nat.sqrt (x2 * 1000000) + 1 : ℕ) : ℤ) : ℤ) : ℝ) / SW18 :=
        div_le_div_of_nonneg_right (by exact_mod_cast hokS2.2) SW18_real_pos.le
      have h2 : ((C0_SW18 + ll2Hi - sLo' + TAIL_U0_SW18 : ℤ) : ℝ) / SW18 =
          (C0_SW18 : ℝ) / SW18 + (ll2Hi : ℝ) / SW18 - (sLo' : ℝ) / SW18 + (TAIL_U0_SW18 : ℝ) / SW18 := by push_cast; ring
      linarith
    by_cases hltP : x < (p : ℝ)
    · have hx0_ge25 : 25 ≤ x0 := by
        have : 25 < p := by exact_mod_cast (lt_of_le_of_lt hx25 hltP)
        lia
      have hble1 : Nat.ble 25 x0 = true := Nat.ble_eq.mpr hx0_ge25
      simp only [hble1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bleInt_eq, decide_eq_true_eq] at hokS1
      have hbud1 := budS_le_real (x := p) (logLo := logPLo) (by lia) (le_trans SW18_nonneg_z hlogP.1) hlogP.2.1
      have hub1 : (st.sHi : ℝ) / SW18 - (st.llLo : ℝ) / SW18 - (C0_SW18 : ℝ) / SW18 ≤
          (3 / 25 : ℝ) * Real.log (p : ℝ) / Real.sqrt (p : ℝ) := by
        have h1 : ((st.sHi - st.llLo - C0_SW18 : ℤ) : ℝ) / SW18 ≤
            (((120 * logPLo) / ((Nat.sqrt (p * 1000000) + 1 : ℕ) : ℤ) : ℤ) : ℝ) / SW18 :=
          div_le_div_of_nonneg_right (by exact_mod_cast hokS1.1) SW18_real_pos.le
        have h2 : ((st.sHi - st.llLo - C0_SW18 : ℤ) : ℝ) / SW18 =
            (st.sHi : ℝ) / SW18 - (st.llLo : ℝ) / SW18 - (C0_SW18 : ℝ) / SW18 := by push_cast; ring
        linarith
      have hlb1 : (C0_SW18 : ℝ) / SW18 + (llPHi : ℝ) / SW18 - (st.sLo : ℝ) / SW18 + (TAIL_U0_SW18 : ℝ) / SW18 ≤
          (3 / 25 : ℝ) * Real.log (p : ℝ) / Real.sqrt (p : ℝ) := by
        have h1 : ((C0_SW18 + llPHi - st.sLo + TAIL_U0_SW18 : ℤ) : ℝ) / SW18 ≤
            (((120 * logPLo) / ((Nat.sqrt (p * 1000000) + 1 : ℕ) : ℤ) : ℤ) : ℝ) / SW18 :=
          div_le_div_of_nonneg_right (by exact_mod_cast hokS1.2) SW18_real_pos.le
        have h2 : ((C0_SW18 + llPHi - st.sLo + TAIL_U0_SW18 : ℤ) : ℝ) / SW18 =
            (C0_SW18 : ℝ) / SW18 + (llPHi : ℝ) / SW18 - (st.sLo : ℝ) / SW18 + (TAIL_U0_SW18 : ℝ) / SW18 := by push_cast; ring
        linarith
      have hfloor : Nat.floor x = x0 := (Nat.floor_eq_iff (by linarith)).mpr ⟨hlo, by dsimp [x0, p] at hltP ⊢; push_cast at hltP ⊢; linarith⟩
      have hSx : primeRecipSum x = primeRecipSum (x0 : ℝ) := by unfold primeRecipSum; rw [hfloor, Nat.floor_natCast]
      have hSLx : (st.sLo : ℝ) / SW18 ≤ primeRecipSumLeft x := by
        by_cases hxeq : x = (x0 : ℝ)
        · rw [hxeq, primeRecipSumLeft_eq_of_nat x0 hx0_np]; exact hinv.s_lo
        · exact hinv.s_lo.trans (primeRecipSum_le_primeRecipSumLeft (by positivity) (lt_of_le_of_ne hlo (Ne.symm hxeq)))
      exact ⟨mertensUpper_of_pt (by exact_mod_cast (show 8 ≤ x0 by lia)) hlo hltP.le (hSx.le.trans hinv.s_hi) hinv.ll_lo hub1,
             mertensLowerLeft_of_pt (by exact_mod_cast (show 8 ≤ x0 by lia)) hlo hltP.le hSLx hlogP.2.2.2.2 hlb1⟩
    · have hgeP : (p : ℝ) ≤ x := le_of_not_gt hltP
      have hSx : primeRecipSum x ≤ (sHi' : ℝ) / SW18 :=
        (primeRecipSum_mono hhi.le).trans (hstepS.2 ▸ hsP_hi)
      have hub_x := mertensUpper_of_pt (by exact_mod_cast (show 8 ≤ p by lia)) hgeP hhi.le hSx hlogP.2.2.2.1 hub2
      by_cases hxeqP : x = (p : ℝ)
      · subst hxeqP
        by_cases hp_eq25 : p = 25
        · have hnp25 : ¬ p.Prime := by rw [hp_eq25]; decide
          have hSL : (sLo' : ℝ) / SW18 ≤ primeRecipSumLeft (p : ℝ) := by
            rw [primeRecipSumLeft_eq_of_nat p hnp25]; exact hsP_lo
          exact ⟨hub_x, mertensLowerLeft_of_pt (by exact_mod_cast (show 8 ≤ p by lia)) le_rfl hhi.le hSL hlog2.2.2.2.2 hlb2⟩
        · have hx0_ge25 : 25 ≤ x0 := by lia
          have hble1 : Nat.ble 25 x0 = true := Nat.ble_eq.mpr hx0_ge25
          simp only [hble1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bleInt_eq, decide_eq_true_eq] at hokS1
          have hbud1 := budS_le_real (x := p) (logLo := logPLo) (by lia) (le_trans SW18_nonneg_z hlogP.1) hlogP.2.1
          have hlb1 : (C0_SW18 : ℝ) / SW18 + (llPHi : ℝ) / SW18 - (st.sLo : ℝ) / SW18 + (TAIL_U0_SW18 : ℝ) / SW18 ≤
              (3 / 25 : ℝ) * Real.log (p : ℝ) / Real.sqrt (p : ℝ) := by
            have h1 : ((C0_SW18 + llPHi - st.sLo + TAIL_U0_SW18 : ℤ) : ℝ) / SW18 ≤
                (((120 * logPLo) / ((Nat.sqrt (p * 1000000) + 1 : ℕ) : ℤ) : ℤ) : ℝ) / SW18 :=
              div_le_div_of_nonneg_right (by exact_mod_cast hokS1.2) SW18_real_pos.le
            have h2 : ((C0_SW18 + llPHi - st.sLo + TAIL_U0_SW18 : ℤ) : ℝ) / SW18 =
                (C0_SW18 : ℝ) / SW18 + (llPHi : ℝ) / SW18 - (st.sLo : ℝ) / SW18 + (TAIL_U0_SW18 : ℝ) / SW18 := by push_cast; ring
            linarith
          have hSL : (st.sLo : ℝ) / SW18 ≤ primeRecipSumLeft (p : ℝ) := by
            rw [primeRecipSumLeft_nat_eq_pred (by lia), show p - 1 = x0 by lia]; exact hinv.s_lo
          exact ⟨hub_x, mertensLowerLeft_of_pt (by exact_mod_cast (show 8 ≤ x0 by lia)) hlo le_rfl hSL hlogP.2.2.2.2 hlb1⟩
      · have hgtP : (p : ℝ) < x := lt_of_le_of_ne hgeP (Ne.symm hxeqP)
        have hSL : (sLo' : ℝ) / SW18 ≤ primeRecipSumLeft x :=
          hsP_lo.trans (primeRecipSum_le_primeRecipSumLeft (by positivity) hgtP)
        exact ⟨hub_x, mertensLowerLeft_of_pt (by exact_mod_cast (show 8 ≤ p by lia)) hgeP hhi.le hSL hlog2.2.2.2.2 hlb2⟩
  · intro hx0_2980 x hlo hhi
    rw [heq2] at hhi
    have hbleT : Nat.ble 2980 x0 = true := Nat.ble_eq.mpr hx0_2980
    simp only [hbleT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bleInt_eq, decide_eq_true_eq] at hokT1 hokT2
    have hbudT1 := budT_le_real (x := x0) (cNum := 199) (cDen := 5000) (by decide) (by decide) (le_trans SW18_nonneg_z hinv.log_ge) hinv.log_lo
    have hbudT2 := budT_le_real (x := p) (cNum := 199) (cDen := 5000) (by decide) (by decide) (le_trans SW18_nonneg_z hlogP.1) hlogP.2.1
    have hub1 : (st.thHi : ℝ) / SW18 - (x0 : ℝ) ≤ (199 / 5000 : ℝ) * Real.sqrt (x0 : ℝ) * (Real.log (x0 : ℝ)) ^ 2 := by
      have h1 : ((st.thHi - (x0 : ℤ) * SW18 : ℤ) : ℝ) / SW18 ≤
          (((199 * (Nat.sqrt x0 : ℤ) * mulLo18 st.logLo st.logLo) / 5000 : ℤ) : ℝ) / SW18 :=
        div_le_div_of_nonneg_right (by exact_mod_cast hokT1.1) SW18_real_pos.le
      have h2 : ((st.thHi - (x0 : ℤ) * SW18 : ℤ) : ℝ) / SW18 = (st.thHi : ℝ) / SW18 - (x0 : ℝ) := by
        push_cast; field_simp [SW18_real_pos.ne']
      norm_num at hbudT1; linarith
    have hlb1 : (p : ℝ) - (st.thLo : ℝ) / SW18 ≤ (199 / 5000 : ℝ) * Real.sqrt (x0 : ℝ) * (Real.log (x0 : ℝ)) ^ 2 := by
      have h1 : (((p : ℤ) * SW18 - st.thLo : ℤ) : ℝ) / SW18 ≤
          (((199 * (Nat.sqrt x0 : ℤ) * mulLo18 st.logLo st.logLo) / 5000 : ℤ) : ℝ) / SW18 :=
        div_le_div_of_nonneg_right (by exact_mod_cast hokT1.2) SW18_real_pos.le
      have h2 : (((p : ℤ) * SW18 - st.thLo : ℤ) : ℝ) / SW18 = (p : ℝ) - (st.thLo : ℝ) / SW18 := by
        push_cast; field_simp [SW18_real_pos.ne']
      norm_num at hbudT1; linarith
    have hub2 : (thHi' : ℝ) / SW18 - (p : ℝ) ≤ (199 / 5000 : ℝ) * Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 2 := by
      have h1 : ((thHi' - (p : ℤ) * SW18 : ℤ) : ℝ) / SW18 ≤
          (((199 * (Nat.sqrt p : ℤ) * mulLo18 logPLo logPLo) / 5000 : ℤ) : ℝ) / SW18 :=
        div_le_div_of_nonneg_right (by exact_mod_cast hokT2.1) SW18_real_pos.le
      have h2 : ((thHi' - (p : ℤ) * SW18 : ℤ) : ℝ) / SW18 = (thHi' : ℝ) / SW18 - (p : ℝ) := by
        push_cast; field_simp [SW18_real_pos.ne']
      norm_num at hbudT2; linarith
    have hlb2 : (x2 : ℝ) - (thLo' : ℝ) / SW18 ≤ (199 / 5000 : ℝ) * Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 2 := by
      have h1 : (((x2 : ℤ) * SW18 - thLo' : ℤ) : ℝ) / SW18 ≤
          (((199 * (Nat.sqrt p : ℤ) * mulLo18 logPLo logPLo) / 5000 : ℤ) : ℝ) / SW18 :=
        div_le_div_of_nonneg_right (by exact_mod_cast hokT2.2) SW18_real_pos.le
      have h2 : (((x2 : ℤ) * SW18 - thLo' : ℤ) : ℝ) / SW18 = (x2 : ℝ) - (thLo' : ℝ) / SW18 := by
        push_cast; field_simp [SW18_real_pos.ne']
      norm_num at hbudT2; linarith
    by_cases hltP : x < (p : ℝ)
    · have hfloor : Nat.floor x = x0 := (Nat.floor_eq_iff (by linarith)).mpr ⟨hlo, by dsimp [x0, p] at hltP ⊢; push_cast at hltP ⊢; linarith⟩
      have hTx : Chebyshev.theta x = Chebyshev.theta (x0 : ℝ) := by
        rw [theta_eq_sum_primes _ (by linarith), theta_eq_sum_primes _ (by positivity), hfloor, Nat.floor_natCast]
      have hTLx : (st.thLo : ℝ) / SW18 ≤ thetaLeft x := by
        by_cases hxeq : x = (x0 : ℝ)
        · rw [hxeq, thetaLeft_eq_of_nat x0 hx0_np]; exact hinv.th_lo
        · exact hinv.th_lo.trans (theta_le_thetaLeft (by positivity) (lt_of_le_of_ne hlo (Ne.symm hxeq)))
      have hTL_hi : thetaLeft x ≤ (st.thHi : ℝ) / SW18 := (thetaLeft_le_theta (by linarith)).trans (hTx.le.trans hinv.th_hi)
      exact ⟨thetaAbs_of_pt (by norm_num) (by exact_mod_cast (show 1 ≤ x0 by lia)) hlo hltP.le (hTx ▸ hinv.th_lo) (hTx.le.trans hinv.th_hi) hub1 hlb1,
             thetaAbs_of_pt (by norm_num) (by exact_mod_cast (show 1 ≤ x0 by lia)) hlo hltP.le hTLx hTL_hi hub1 hlb1⟩
    · have hgeP : (p : ℝ) ≤ x := le_of_not_gt hltP
      have hTx_lo : (thLo' : ℝ) / SW18 ≤ Chebyshev.theta x := hthP_lo.trans (theta_mono (by positivity) hgeP)
      have hTx_hi : Chebyshev.theta x ≤ (thHi' : ℝ) / SW18 := (theta_mono (by linarith) hhi.le).trans (hstepT.2 ▸ hthP_hi)
      have hR := thetaAbs_of_pt (by norm_num) (by exact_mod_cast (show 1 ≤ p by lia)) hgeP hhi.le hTx_lo hTx_hi hub2 hlb2
      by_cases hxeqP : x = (p : ℝ)
      · subst hxeqP
        have hTL_eq : thetaLeft (p : ℝ) = Chebyshev.theta (x0 : ℝ) := by
          rw [thetaLeft_nat_eq_pred (by lia), show p - 1 = x0 by lia]
        exact ⟨hR, thetaAbs_of_pt (by norm_num) (by exact_mod_cast (show 1 ≤ x0 by lia)) hlo le_rfl (hTL_eq ▸ hinv.th_lo) (hTL_eq ▸ hinv.th_hi) hub1 hlb1⟩
      · have hgtP : (p : ℝ) < x := lt_of_le_of_ne hgeP (Ne.symm hxeqP)
        have hTL_lo : (thLo' : ℝ) / SW18 ≤ thetaLeft x := hthP_lo.trans (theta_le_thetaLeft (by positivity) hgtP)
        have hTL_hi : thetaLeft x ≤ (thHi' : ℝ) / SW18 := (thetaLeft_le_theta (by linarith)).trans hTx_hi
        exact ⟨hR, thetaAbs_of_pt (by norm_num) (by exact_mod_cast (show 1 ≤ p by lia)) hgeP hhi.le hTL_lo hTL_hi hub2 hlb2⟩

private lemma scanSmallBitsFast_ok_of_false : ∀ (k w : ℕ) (st : MidSmallAcc),
    st.ok = false → (scanSmallBitsFast k w st).ok = false
  | 0, _, st, h => h
  | k + 1, _, st, h => by simp [scanSmallBitsFast, h]

private lemma scanSmallBitsFast_sound : ∀ (k w : ℕ) (st : MidSmallAcc),
    MidSmallInv st → st.pos + k ≤ 2050 →
    (∀ i < k, w.testBit i = decide (2 * (st.pos + i) + 1).Prime) →
    (scanSmallBitsFast k w st).ok = true →
    let st' := scanSmallBitsFast k w st
    st'.pos = st.pos + k ∧ MidSmallInv st' ∧
    (∀ x, (25 : ℝ) ≤ x → ((2 * st.pos : ℕ) : ℝ) ≤ x → x < ((2 * (st.pos + k) : ℕ) : ℝ) → MertensPt x) ∧
    (∀ x, (2980 : ℝ) ≤ x → ((2 * st.pos : ℕ) : ℝ) ≤ x → x < ((2 * (st.pos + k) : ℕ) : ℝ) →
      ThetaPt (199 / 5000) x)
  | 0, _, st, hinv, _, _, _ =>
    ⟨rfl, hinv, fun _ _ h1 h2 => by simp only [add_zero] at h2; linarith, fun _ _ h1 h2 => by simp only [add_zero] at h2; linarith⟩
  | k + 1, w, st, hinv, hle, hbits, hok => by
    have hst_ok : st.ok = true := by
      by_contra h; have hf : st.ok = false := Bool.eq_false_iff.mpr h
      unfold scanSmallBitsFast at hok; simp [hf] at hok
    have hbit0 : (w &&& 1 == 1) = decide (2 * st.pos + 1).Prime := by
      have h0 := hbits 0 (Nat.succ_pos k)
      simp only [add_zero] at h0
      rw [← h0, Nat.testBit_zero]
      have : w &&& 1 = w % 2 := Nat.and_two_pow_sub_one_eq_mod w 1
      rw [this]; cases hw : w % 2 with
      | zero => simp
      | succ n =>
        have hlt : w % 2 < 2 := Nat.mod_lt w two_pos
        have : n = 0 := by lia
        subst this; simp
    unfold scanSmallBitsFast at hok ⊢
    simp only [hst_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbit0] at hok ⊢
    set st1 := checkSmallBitFast (decide (2 * st.pos + 1).Prime) st
    have hst1_ok : st1.ok = true := by
      by_contra h; have hf : st1.ok = false := Bool.eq_false_iff.mpr h
      have := scanSmallBitsFast_ok_of_false k (w >>> 1) st1 hf
      rw [this] at hok; exact Bool.false_ne_true hok
    obtain ⟨hpos1, hinv1, hmert1, hth1⟩ := checkSmallBitFast_sound hinv (by lia) hst1_ok
    have hbits1 : ∀ i < k, (w >>> 1).testBit i = decide (2 * (st1.pos + i) + 1).Prime := by
      intro i hi
      rw [Nat.testBit_shiftRight, hpos1, show st.pos + 1 + i = st.pos + (1 + i) by lia]
      exact hbits (1 + i) (by lia)
    obtain ⟨hpos_end, hinv_end, hmert_end, hth_end⟩ :=
      scanSmallBitsFast_sound k (w >>> 1) st1 hinv1 (by lia) hbits1 hok
    refine ⟨by lia, hinv_end, ?_, ?_⟩
    · intro x hx25 hlo hhi
      by_cases hx1 : x < ((2 * (st.pos + 1) : ℕ) : ℝ)
      · exact hmert1 x hx25 hlo hx1
      · exact hmert_end x hx25 (by rw [hpos1]; exact le_of_not_gt hx1)
          (by rw [hpos1, show st.pos + 1 + k = st.pos + (k + 1) by lia]; exact hhi)
    · intro x hx2980 hlo hhi
      by_cases hx1 : x < ((2 * (st.pos + 1) : ℕ) : ℝ)
      · have h2980 : 2980 ≤ 2 * st.pos := by
          have hlt : 2980 < 2 * (st.pos + 1) := by exact_mod_cast (lt_of_le_of_lt hx2980 hx1)
          lia
        exact hth1 h2980 x hlo hx1
      · exact hth_end x hx2980 (by rw [hpos1]; exact le_of_not_gt hx1)
          (by rw [hpos1, show st.pos + 1 + k = st.pos + (k + 1) by lia]; exact hhi)

private lemma walkSmallFast_ok_of_false : ∀ (d x : ℕ) (st : MidSmallAcc),
    st.ok = false → (walkSmallFast d x st).ok = false
  | 0, w, st, h => scanSmallBitsFast_ok_of_false 64 w (refreshMidSmall st) h
  | d + 1, _, st, h => by simp [walkSmallFast, h]

private lemma walkSmallFast_sound : ∀ (d x : ℕ) (st : MidSmallAcc),
    MidSmallInv st → st.pos + (64 <<< d) ≤ 2050 →
    (∀ i < 64 <<< d, x.testBit i = decide (2 * (st.pos + i) + 1).Prime) →
    (walkSmallFast d x st).ok = true →
    let st' := walkSmallFast d x st
    st'.pos = st.pos + (64 <<< d) ∧ MidSmallInv st' ∧
    (∀ y, (25 : ℝ) ≤ y → ((2 * st.pos : ℕ) : ℝ) ≤ y → y < ((2 * (st.pos + (64 <<< d)) : ℕ) : ℝ) → MertensPt y) ∧
    (∀ y, (2980 : ℝ) ≤ y → ((2 * st.pos : ℕ) : ℝ) ≤ y → y < ((2 * (st.pos + (64 <<< d)) : ℕ) : ℝ) →
      ThetaPt (199 / 5000) y)
  | 0, w, st, hinv, hle, hbits, hok => by
    have hinv_ref : MidSmallInv (refreshMidSmall st) :=
      refreshMidSmall_inv hinv.pos_ge hinv.pos_le hinv.th_lo hinv.th_hi hinv.s_lo hinv.s_hi
    simpa [walkSmallFast, refreshMidSmall] using scanSmallBitsFast_sound 64 w (refreshMidSmall st) hinv_ref hle hbits hok
  | d + 1, x, st, hinv, hle, hbits, hok => by
    have hst_ok : st.ok = true := by
      by_contra h; have hf : st.ok = false := Bool.eq_false_iff.mpr h
      unfold walkSmallFast at hok; simp [hf] at hok
    have hfull : 64 <<< (d + 1) = (64 <<< d) + (64 <<< d) := by
      simp only [Nat.shiftLeft_eq, pow_succ]; ring
    unfold walkSmallFast at hok ⊢
    simp only [hst_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    set half := 64 <<< d
    set mask := (1 <<< half) - 1
    set st1 := walkSmallFast d (x &&& mask) st
    have hst1_ok : st1.ok = true := by
      by_contra h; have hf : st1.ok = false := Bool.eq_false_iff.mpr h
      have := walkSmallFast_ok_of_false d (x >>> half) st1 hf
      rw [this] at hok; exact Bool.false_ne_true hok
    have hbits1 : ∀ i < half, (x &&& mask).testBit i = decide (2 * (st.pos + i) + 1).Prime := by
      intro i hi
      have hm : mask = 2 ^ half - 1 := by simp [mask, Nat.shiftLeft_eq]
      rw [Nat.testBit_and, hm, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true]
      exact hbits i (by lia)
    obtain ⟨hpos1, hinv1, hmert1, hth1⟩ := walkSmallFast_sound d (x &&& mask) st hinv (by lia) hbits1 hst1_ok
    have hbits2 : ∀ i < half, (x >>> half).testBit i = decide (2 * (st1.pos + i) + 1).Prime := by
      intro i hi
      rw [Nat.testBit_shiftRight, hpos1, show st.pos + half + i = st.pos + (half + i) by lia]
      exact hbits (half + i) (by lia)
    obtain ⟨hpos2, hinv2, hmert2, hth2⟩ := walkSmallFast_sound d (x >>> half) st1 hinv1 (by lia) hbits2 hok
    refine ⟨by lia, hinv2, ?_, ?_⟩
    · intro y hy25 hlo hhi
      by_cases hy1 : y < ((2 * (st.pos + half) : ℕ) : ℝ)
      · exact hmert1 y hy25 hlo hy1
      · exact hmert2 y hy25 (by rw [hpos1]; exact le_of_not_gt hy1) (by rw [hpos1, show st.pos + half + half = st.pos + (64 <<< (d + 1)) by lia]; exact hhi)
    · intro y hy2980 hlo hhi
      by_cases hy1 : y < ((2 * (st.pos + half) : ℕ) : ℝ)
      · exact hth1 y hy2980 hlo hy1
      · exact hth2 y hy2980 (by rw [hpos1]; exact le_of_not_gt hy1) (by rw [hpos1, show st.pos + half + half = st.pos + (64 <<< (d + 1)) by lia]; exact hhi)

/-- Soundness of `[24.5, 25)` from `small_245_ok`. -/
private theorem mertens_245_to_25 : ∀ x : ℝ, 49 / 2 ≤ x → x < 25 → MertensPt x := by
  have hpm := segPrimeMask_spec (L0 := 2) (W := 2048) (by decide) (by decide)
  have hbits : ∀ i < 10, (pmSmall2048 &&& 1023).testBit i = decide (2 * (smallInitSt.pos + i) + 1).Prime := by
    intro i hi
    have hm : (1023 : ℕ) = 2 ^ 10 - 1 := by decide
    rw [Nat.testBit_and, hm, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true,
        ← pmSmall2048_eq]
    exact hpm.2 i (by lia)
  obtain ⟨hok24, hpos24, hchk245⟩ := small_245_ok
  obtain ⟨_, hinv24, _, _⟩ := scanSmallBitsFast_sound 10 (pmSmall2048 &&& 1023) smallInitSt smallInitSt_inv (by decide) hbits hok24
  set st24 := scanSmallBitsFast 10 (pmSmall2048 &&& 1023) smallInitSt
  have hs24_lo : (st24.sLo : ℝ) / SW18 ≤ primeRecipSum (24 : ℝ) := by
    have := hinv24.s_lo; rw [hpos24] at this; simpa using this
  have hs24_hi : primeRecipSum (24 : ℝ) ≤ (st24.sHi : ℝ) / SW18 := by
    have := hinv24.s_hi; rw [hpos24] at this; simpa using this
  unfold checkInterval245 at hchk245
  simp only [Bool.and_eq_true, bleInt_eq, decide_eq_true_eq] at hchk245
  have hlog245 : (logPosLo18 49 2 : ℝ) / SW18 ≤ Real.log (49 / 2 : ℝ) := by
    simpa using logPosLo18_sound (by decide) (by decide) (lt_of_lt_of_le (by decide : 49 < 2 * 2 ^ 10) (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right two_pos (by decide))))
  have h245_ge : SW18 ≤ logPosLo18 49 2 :=
    logPosLo18_ge_SW18_ratio (by decide) (by decide)
      (lt_of_lt_of_le (by decide : 49 < 2 * 2 ^ 10) (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right two_pos (by decide))))
  have hll245 : (logPosLo18 (logPosLo18 49 2).toNat SW18_NAT : ℝ) / SW18 ≤ Real.log (Real.log (49 / 2 : ℝ)) := by
    have hsw : SW18_NAT ≤ (logPosLo18 49 2).toNat := by
      have : (SW18_NAT : ℤ) = SW18 := SW18_NAT_eq; lia
    have hlt : (logPosLo18 49 2).toNat < SW18_NAT * 2 ^ 200 := by
      have hlog30 : Real.log (49 / 2 : ℝ) < 30 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) (le_of_lt Real.exp_one_gt_d9)
        have h30 : (49 / 2 : ℝ) < Real.exp 30 := by
          have : (2 : ℝ) ^ (5 : ℕ) ≤ Real.exp 30 := by
            calc (2 : ℝ) ^ (5 : ℕ) ≤ (Real.exp 1) ^ (5 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 5
              _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
              _ ≤ Real.exp 30 := Real.exp_le_exp.mpr (by norm_num)
          linarith [show (2 : ℝ) ^ (5 : ℕ) = 32 by norm_num]
        rw [← Real.log_exp 30]; exact Real.log_lt_log (by norm_num) h30
      have hcast0 : ((logPosLo18 49 2).toNat : ℝ) = (logPosLo18 49 2 : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (le_trans SW18_nonneg_z h245_ge)
      have hleR : ((logPosLo18 49 2).toNat : ℝ) < 30 * (SW18_NAT : ℝ) := by
        rw [hcast0, show (SW18_NAT : ℝ) = (SW18 : ℝ) by exact_mod_cast SW18_NAT_eq]
        have h1 : (logPosLo18 49 2 : ℝ) ≤ Real.log (49 / 2 : ℝ) * SW18 := (div_le_iff₀ SW18_real_pos).mp hlog245
        have h2 : Real.log (49 / 2 : ℝ) * SW18 < 30 * SW18 := mul_lt_mul_of_pos_right hlog30 SW18_real_pos
        exact lt_of_le_of_lt h1 h2
      have hleN : (logPosLo18 49 2).toNat < 30 * SW18_NAT := by
        have hR : (((logPosLo18 49 2).toNat : ℕ) : ℝ) < ((30 * SW18_NAT : ℕ) : ℝ) := by push_cast; exact hleR
        exact Nat.cast_lt.mp hR
      have h30 : 30 < 2 ^ 200 := lt_of_lt_of_le (by decide : 30 < 2 ^ 10) (Nat.pow_le_pow_right two_pos (by decide))
      calc (logPosLo18 49 2).toNat < 30 * SW18_NAT := hleN
        _ = SW18_NAT * 30 := mul_comm _ _
        _ < SW18_NAT * 2 ^ 200 := Nat.mul_lt_mul_of_pos_left h30 SW18_NAT_pos
    have h1 := logPosLo18_sound SW18_NAT_pos hsw hlt
    have hcast : ((logPosLo18 49 2).toNat : ℝ) / (SW18_NAT : ℝ) = (logPosLo18 49 2 : ℝ) / SW18 := by
      rw [show ((logPosLo18 49 2).toNat : ℝ) = (logPosLo18 49 2 : ℝ) by exact_mod_cast Int.toNat_of_nonneg (le_trans SW18_nonneg_z h245_ge),
          show (SW18_NAT : ℝ) = (SW18 : ℝ) by exact_mod_cast SW18_NAT_eq]
    have hpos : 0 < (logPosLo18 49 2 : ℝ) / SW18 := div_pos (lt_of_lt_of_le SW18_real_pos (by exact_mod_cast h245_ge)) SW18_real_pos
    exact h1.trans (Real.log_le_log (hcast ▸ hpos) (hcast ▸ hlog245))
  have h25 := log_ll_exact_bounds (x := 25) (by decide) (by decide)
  have hbud25 : (((3 * logPosLo18 25 1) / (25 * 5) : ℤ) : ℝ) / SW18 ≤ (3 / 25 : ℝ) * Real.log (25 : ℝ) / Real.sqrt (25 : ℝ) := by
    have hsq25 : Real.sqrt (25 : ℝ) = 5 := by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq25]
    have hdiv : (((3 * logPosLo18 25 1) / (25 * 5) : ℤ) : ℝ) ≤ (3 * (logPosLo18 25 1 : ℝ)) / 125 := by
      rw [le_div_iff₀ (by norm_num)]
      have hm := Int.ediv_mul_le (3 * logPosLo18 25 1) (by decide : (25 * 5 : ℤ) ≠ 0)
      exact_mod_cast (by simpa using hm : (3 * logPosLo18 25 1) / (25 * 5) * 125 ≤ 3 * logPosLo18 25 1)
    have h1 : (((3 * logPosLo18 25 1) / (25 * 5) : ℤ) : ℝ) / SW18 ≤
        (3 / 125 : ℝ) * ((logPosLo18 25 1 : ℝ) / SW18) := by
      calc _ ≤ ((3 * (logPosLo18 25 1 : ℝ)) / 125) / SW18 := div_le_div_of_nonneg_right hdiv SW18_real_pos.le
        _ = (3 / 125 : ℝ) * ((logPosLo18 25 1 : ℝ) / SW18) := by ring
    have h2 : (3 / 125 : ℝ) * ((logPosLo18 25 1 : ℝ) / SW18) ≤ (3 / 125 : ℝ) * Real.log (25 : ℝ) :=
      mul_le_mul_of_nonneg_left (by simpa using h25.2.1) (by norm_num)
    linarith [show (3 / 125 : ℝ) * Real.log (25 : ℝ) = (3 / 25 : ℝ) * Real.log (25 : ℝ) / 5 by ring]
  have hub : (st24.sHi : ℝ) / SW18 - (logPosLo18 (logPosLo18 49 2).toNat SW18_NAT : ℝ) / SW18 - (C0_SW18 : ℝ) / SW18 ≤
      (3 / 25 : ℝ) * Real.log (25 : ℝ) / Real.sqrt (25 : ℝ) := by
    have h1 : ((st24.sHi - logPosLo18 (logPosLo18 49 2).toNat SW18_NAT - C0_SW18 : ℤ) : ℝ) / SW18 ≤
        (((3 * logPosLo18 25 1) / (25 * 5) : ℤ) : ℝ) / SW18 :=
      div_le_div_of_nonneg_right (by exact_mod_cast hchk245.1) SW18_real_pos.le
    have h2 : ((st24.sHi - logPosLo18 (logPosLo18 49 2).toNat SW18_NAT - C0_SW18 : ℤ) : ℝ) / SW18 =
        (st24.sHi : ℝ) / SW18 - (logPosLo18 (logPosLo18 49 2).toNat SW18_NAT : ℝ) / SW18 - (C0_SW18 : ℝ) / SW18 := by
      push_cast; ring
    linarith
  have hlb : (C0_SW18 : ℝ) / SW18 + (logPosHi18 (logPosHi18 25 1).toNat SW18_NAT : ℝ) / SW18 - (st24.sLo : ℝ) / SW18 + (TAIL_U0_SW18 : ℝ) / SW18 ≤
      (3 / 25 : ℝ) * Real.log (25 : ℝ) / Real.sqrt (25 : ℝ) := by
    have h1 : ((C0_SW18 + logPosHi18 (logPosHi18 25 1).toNat SW18_NAT - st24.sLo + TAIL_U0_SW18 : ℤ) : ℝ) / SW18 ≤
        (((3 * logPosLo18 25 1) / (25 * 5) : ℤ) : ℝ) / SW18 :=
      div_le_div_of_nonneg_right (by exact_mod_cast hchk245.2) SW18_real_pos.le
    have h2 : ((C0_SW18 + logPosHi18 (logPosHi18 25 1).toNat SW18_NAT - st24.sLo + TAIL_U0_SW18 : ℤ) : ℝ) / SW18 =
        (C0_SW18 : ℝ) / SW18 + (logPosHi18 (logPosHi18 25 1).toNat SW18_NAT : ℝ) / SW18 - (st24.sLo : ℝ) / SW18 + (TAIL_U0_SW18 : ℝ) / SW18 := by
      push_cast; ring
    linarith
  intro x hlo hhi
  have hfloor : Nat.floor x = 24 := (Nat.floor_eq_iff (by linarith)).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hSx : primeRecipSum x = primeRecipSum (24 : ℝ) := by unfold primeRecipSum; rw [hfloor, show Nat.floor (24 : ℝ) = 24 by norm_num]
  have hSLx : primeRecipSum (24 : ℝ) ≤ primeRecipSumLeft x := primeRecipSum_le_primeRecipSumLeft (by norm_num) (by linarith)
  exact ⟨mertensUpper_of_pt (by norm_num) hlo hhi.le (hSx.le.trans hs24_hi) hll245 hub,
         mertensLowerLeft_of_pt (by norm_num) hlo hhi.le (hs24_lo.trans hSLx) (by simpa using h25.2.2.2.2) hlb⟩

/-- Soundness of `[25, 4100)` Mertens and `[2980, 4100)` `θ` + state at `pos = 2050` from `smallA_ok`. -/
private theorem smallA_sound :
    MidSmallInv (mkMidSt 2050 4035725375679979992757 4035744512653654881148 2382291072353533242 2382291072353533805) ∧
    (∀ x : ℝ, 25 ≤ x → x < 4100 → MertensPt x) ∧
    (∀ x : ℝ, 2980 ≤ x → x < 4100 → ThetaPt (199 / 5000) x) := by
  have hpm := segPrimeMask_spec (L0 := 2) (W := 2048) (by decide) (by decide)
  have hbits : ∀ i < 64 <<< 5, pmSmall2048.testBit i = decide (2 * (smallInitSt.pos + i) + 1).Prime := by
    intro i hi; rw [← pmSmall2048_eq]; exact hpm.2 i (by simpa using hi)
  obtain ⟨hok, hpos, hthLo, hthHi, hsLo, hsHi⟩ := smallA_ok
  obtain ⟨_, hinv, hmert, hth⟩ := walkSmallFast_sound 5 pmSmall2048 smallInitSt smallInitSt_inv (by decide) hbits hok
  refine ⟨?_, ?_, ?_⟩
  · unfold mkMidSt
    refine refreshMidSmall_inv (by decide) (by decide) ?_ ?_ ?_ ?_
    · rw [← hthLo, ← hpos]; exact hinv.th_lo
    · rw [← hthHi, ← hpos]; exact hinv.th_hi
    · rw [← hsLo, ← hpos]; exact hinv.s_lo
    · rw [← hsHi, ← hpos]; exact hinv.s_hi
  · intro x h1 h2; exact hmert x h1 (by norm_num [smallInitSt, refreshMidSmall]; linarith) (by norm_num [smallInitSt, refreshMidSmall]; linarith)
  · intro x h1 h2; exact hth x h1 (by norm_num [smallInitSt, refreshMidSmall]; linarith) (by norm_num [smallInitSt, refreshMidSmall]; linarith)

private lemma checkMidSmallList_ok_of_false (w : ℕ) : ∀ (cs : List ℕ) (st : MidSmallAcc),
    st.ok = false → (checkMidSmallList w cs st).ok = false
  | [], st, h => h
  | _ :: _, st, h => by simp [checkMidSmallList, h]

private lemma checkMidSmallList_sound (w : ℕ) (hw : 0 < w) :
    ∀ (n : ℕ) (st : MidSmallAcc),
      MidSmallInv st → 2050 ≤ st.pos → 2 * w ≤ st.pos → st.pos + n * w ≤ 81922 →
      (checkMidSmallList w ((List.range n).map (fun i => oddPrimeCount (st.pos + i * w) w)) st).ok = true →
      let st' := checkMidSmallList w ((List.range n).map (fun i => oddPrimeCount (st.pos + i * w) w)) st
      st'.pos = st.pos + n * w ∧ MidSmallInv st' ∧
      (0 < n → ∀ x, ((2 * st.pos : ℕ) : ℝ) ≤ x → x ≤ ((2 * (st.pos + n * w) : ℕ) : ℝ) →
        MertensPt x ∧ ThetaPt (199 / 5000) x)
  | 0, st, hinv, _, _, _, _ => ⟨by simp [checkMidSmallList], hinv, fun h => by lia⟩
  | n + 1, st, hinv, h2050, h2w, hle, hok => by
    have hmap : (List.range (n + 1)).map (fun i => oddPrimeCount (st.pos + i * w) w) =
        oddPrimeCount st.pos w :: (List.range n).map (fun i => oddPrimeCount ((st.pos + w) + i * w) w) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [zero_mul, add_zero]
      congr 1; apply List.map_congr_left; intro i _
      simp only [Function.comp_def]; rw [show st.pos + (i + 1) * w = st.pos + w + i * w by ring]
    have hst_ok : st.ok = true := by
      by_contra h; have hf : st.ok = false := Bool.eq_false_iff.mpr h
      rw [hmap] at hok; unfold checkMidSmallList at hok; simp [hf] at hok
    rw [hmap] at hok ⊢
    unfold checkMidSmallList at hok ⊢
    simp only [hst_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    set xL := 2 * st.pos
    set xR := 2 * (st.pos + w)
    set dHi := ceilDiv (2 * (w : ℤ) * SW18) (xL : ℤ)
    set dLo := (2 * (w : ℤ) * SW18) / (xL : ℤ) - ceilDiv (2 * (w : ℤ) * (w : ℤ) * SW18) ((xL : ℤ) * (xL : ℤ))
    set logRLo := st.logLo + dLo
    set logRHi := st.logHi + dHi
    set dlHi := divHi18 dHi st.logLo
    set dlLo := divLo18 dLo st.logHi - ceilDiv (mulHi18 dlHi dlHi) 2
    set llRLo := st.llLo + dlLo
    set llRHi := st.llHi + dlHi
    set c := oddPrimeCount st.pos w
    set thLo' := st.thLo + (c : ℤ) * st.logLo
    set thHi' := st.thHi + (c : ℤ) * logRHi
    set sLo' := st.sLo + ((c : ℤ) * SW18) / (2 * (st.pos + w : ℤ) - 1)
    set sHi' := st.sHi + ceilDiv ((c : ℤ) * SW18) (2 * (st.pos : ℤ) + 1)
    set sqHi1000 : ℤ := (Nat.sqrt (xR * 1000000) : ℤ) + 1
    set budS := (120 * logRLo) / sqHi1000
    set okS := bleInt (sHi' - st.llLo - C0_SW18) budS && bleInt (C0_SW18 + llRHi - st.sLo + TAIL_U0_SW18) budS
    set sqLo : ℤ := (Nat.sqrt xL : ℤ)
    set budT := (199 * sqLo * mulLo18 st.logLo st.logLo) / 5000
    set okT := bleInt (thHi' - (xL : ℤ) * SW18) budT && bleInt ((xR : ℤ) * SW18 - st.thLo) budT
    set st1 : MidSmallAcc :=
      { ok := okS && okT, pos := st.pos + w, thLo := thLo', thHi := thHi',
        sLo := sLo', sHi := sHi', logLo := logRLo, logHi := logRHi, llLo := llRLo, llHi := llRHi }
    have hst1_ok : st1.ok = true := by
      by_contra h; have hf : st1.ok = false := Bool.eq_false_iff.mpr h
      have := checkMidSmallList_ok_of_false w ((List.range n).map (fun i => oddPrimeCount ((st.pos + w) + i * w) w)) st1 hf
      rw [this] at hok; exact Bool.false_ne_true hok
    have hdLo_eq : dLo = (((2 * w : ℕ) : ℤ) * SW18) / (xL : ℤ) -
        ceilDiv (((2 * w : ℕ) : ℤ) * ((2 * w : ℕ) : ℤ) * SW18) (2 * (xL : ℤ) * (xL : ℤ)) := two_w_dLo_eq xL w
    have hdLo_nn : 0 ≤ dLo := by rw [hdLo_eq]; exact dLo_nonneg (x := xL) (Δ := 2 * w) (by lia) (by lia) (by lia)
    have hinc := log_inc_bounds (x := xL) (Δ := 2 * w) (by lia) (by lia) hinv.log_lo hinv.log_hi
    have hxR_eq : xL + 2 * w = xR := by lia
    have hdHi_eq : dHi = ceilDiv (((2 * w : ℕ) : ℤ) * SW18) (xL : ℤ) := by simp only [dHi, Nat.cast_mul, Nat.cast_ofNat]
    have hlogRLo : (logRLo : ℝ) / SW18 ≤ Real.log (xR : ℝ) := by
      rw [← hxR_eq]; dsimp [logRLo]; rw [hdLo_eq]; exact hinc.2.2.1
    have hlogRHi : Real.log (xR : ℝ) ≤ (logRHi : ℝ) / SW18 := by
      rw [← hxR_eq]; dsimp [logRHi]; rw [hdHi_eq]; exact hinc.2.2.2
    have hll := ll_inc_bounds (lx := Real.log (xL : ℝ)) (lx' := Real.log (xR : ℝ)) (dLo := dLo) (dHi := dHi)
      (by
        have he : Real.exp 1 ≤ (xL : ℝ) :=
          le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 4))) (by exact_mod_cast (show 4 ≤ xL by lia))
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he)
      (Real.log_le_log (by positivity) (by exact_mod_cast (show xL ≤ xR by lia)))
      (lt_of_lt_of_le SW18_pos_z hinv.log_ge)
      hinv.log_lo hinv.log_hi hinv.ll_lo hinv.ll_hi hdLo_nn
      (by rw [← hxR_eq, hdLo_eq]; exact hinc.1) (by rw [← hxR_eq, hdHi_eq]; exact hinc.2.1)
    have hTdiff := theta_diff_block (L := st.pos) (W := w) (by lia) hw
    have hSdiff := primeRecipSum_diff_block (L := st.pos) (W := w) (by lia) hw
    have hth1_lo : (thLo' : ℝ) / SW18 ≤ Chebyshev.theta (xR : ℝ) := by
      dsimp [thLo']; push_cast; rw [add_div, mul_div_assoc]
      have h1 : (c : ℝ) * ((st.logLo : ℝ) / SW18) ≤ (c : ℝ) * Real.log (xL : ℝ) :=
        mul_le_mul_of_nonneg_left hinv.log_lo (Nat.cast_nonneg c)
      linarith [hinv.th_lo, hTdiff.1]
    have hth1_hi : Chebyshev.theta (xR : ℝ) ≤ (thHi' : ℝ) / SW18 := by
      dsimp [thHi']; push_cast; rw [add_div, mul_div_assoc]
      have h1 : (c : ℝ) * Real.log (xR : ℝ) ≤ (c : ℝ) * ((logRHi : ℝ) / SW18) :=
        mul_le_mul_of_nonneg_left hlogRHi (Nat.cast_nonneg c)
      linarith [hinv.th_hi, hTdiff.2]
    have hs1_lo : (sLo' : ℝ) / SW18 ≤ primeRecipSum (xR : ℝ) := by
      dsimp [sLo']; rw [Int.cast_add, add_div]
      have hden_eq : (2 * (st.pos + w : ℤ) - 1) = ((2 * (st.pos + w) - 1 : ℕ) : ℤ) := by lia
      have hden_pos : (0 : ℤ) < ((2 * (st.pos + w) - 1 : ℕ) : ℤ) := by lia
      have hd : ((((c : ℤ) * SW18) / (2 * (st.pos + w : ℤ) - 1) : ℤ) : ℝ) / SW18 ≤
          (c : ℝ) / ((2 * (st.pos + w) - 1 : ℕ) : ℝ) := by
        rw [hden_eq, div_le_div_iff₀ SW18_real_pos (by exact_mod_cast hden_pos)]
        have hm := Int.ediv_mul_le ((c : ℤ) * SW18) hden_pos.ne'
        exact_mod_cast hm
      linarith [hinv.s_lo, hSdiff.1]
    have hs1_hi : primeRecipSum (xR : ℝ) ≤ (sHi' : ℝ) / SW18 := by
      dsimp [sHi']; rw [Int.cast_add, add_div]
      have hden_eq : (2 * (st.pos : ℤ) + 1) = ((2 * st.pos + 1 : ℕ) : ℤ) := by lia
      have hden_pos : (0 : ℤ) < ((2 * st.pos + 1 : ℕ) : ℤ) := by lia
      have hd : (c : ℝ) / ((2 * st.pos + 1 : ℕ) : ℝ) ≤
          (ceilDiv ((c : ℤ) * SW18) (2 * (st.pos : ℤ) + 1) : ℝ) / SW18 := by
        rw [hden_eq, div_le_div_iff₀ (by positivity) SW18_real_pos]
        have hc := le_ceilDiv_real (n := (c : ℤ) * SW18) (d := ((2 * st.pos + 1 : ℕ) : ℤ)) (hd := hden_pos)
        have h1 := (div_le_iff₀ (by exact_mod_cast hden_pos : (0 : ℝ) < (((2 * st.pos + 1 : ℕ) : ℤ) : ℝ))).mp hc
        push_cast at h1 ⊢; linarith
      linarith [hinv.s_hi, hSdiff.2]
    have hinv1 : MidSmallInv st1 :=
      ⟨by lia, by lia, hth1_lo, hth1_hi, hs1_lo, hs1_hi, by have := hinv.log_ge; lia,
       hlogRLo, hlogRHi, hll.1, hll.2⟩
    have hstep_pts : ∀ x, (xL : ℝ) ≤ x → x ≤ (xR : ℝ) → MertensPt x ∧ ThetaPt (199 / 5000) x := by
      have hokST : okS = true ∧ okT = true := by simpa [st1, Bool.and_eq_true] using hst1_ok
      rcases hokST with ⟨hokS_t, hokT_t⟩
      simp only [okS, okT, Bool.and_eq_true, bleInt_eq, decide_eq_true_eq] at hokS_t hokT_t
      have hsq_eq : ((Nat.sqrt (xR * 1000000) + 1 : ℕ) : ℤ) = sqHi1000 := rfl
      have hbudS := budS_le_real (x := xR) (logLo := logRLo) (by lia) (le_trans SW18_nonneg_z hinv1.log_ge) hlogRLo
      rw [hsq_eq] at hbudS
      have hubS : (sHi' : ℝ) / SW18 - (st.llLo : ℝ) / SW18 - (C0_SW18 : ℝ) / SW18 ≤
          (3 / 25 : ℝ) * Real.log (xR : ℝ) / Real.sqrt (xR : ℝ) := by
        have h1 : ((sHi' - st.llLo - C0_SW18 : ℤ) : ℝ) / SW18 ≤ (budS : ℝ) / SW18 :=
          div_le_div_of_nonneg_right (by exact_mod_cast hokS_t.1) SW18_real_pos.le
        have h2 : ((sHi' - st.llLo - C0_SW18 : ℤ) : ℝ) / SW18 =
            (sHi' : ℝ) / SW18 - (st.llLo : ℝ) / SW18 - (C0_SW18 : ℝ) / SW18 := by push_cast; ring
        linarith
      have hlbS : (C0_SW18 : ℝ) / SW18 + (llRHi : ℝ) / SW18 - (st.sLo : ℝ) / SW18 + (TAIL_U0_SW18 : ℝ) / SW18 ≤
          (3 / 25 : ℝ) * Real.log (xR : ℝ) / Real.sqrt (xR : ℝ) := by
        have h1 : ((C0_SW18 + llRHi - st.sLo + TAIL_U0_SW18 : ℤ) : ℝ) / SW18 ≤ (budS : ℝ) / SW18 :=
          div_le_div_of_nonneg_right (by exact_mod_cast hokS_t.2) SW18_real_pos.le
        have h2 : ((C0_SW18 + llRHi - st.sLo + TAIL_U0_SW18 : ℤ) : ℝ) / SW18 =
            (C0_SW18 : ℝ) / SW18 + (llRHi : ℝ) / SW18 - (st.sLo : ℝ) / SW18 + (TAIL_U0_SW18 : ℝ) / SW18 := by push_cast; ring
        linarith
      have hbudT := budT_le_real (x := xL) (cNum := 199) (cDen := 5000) (by decide) (by decide)
        (le_trans SW18_nonneg_z hinv.log_ge) hinv.log_lo
      have hubT : (thHi' : ℝ) / SW18 - (xL : ℝ) ≤ (199 / 5000 : ℝ) * Real.sqrt (xL : ℝ) * (Real.log (xL : ℝ)) ^ 2 := by
        have h1 : ((thHi' - (xL : ℤ) * SW18 : ℤ) : ℝ) / SW18 ≤ (budT : ℝ) / SW18 :=
          div_le_div_of_nonneg_right (by exact_mod_cast hokT_t.1) SW18_real_pos.le
        have h2 : ((thHi' - (xL : ℤ) * SW18 : ℤ) : ℝ) / SW18 = (thHi' : ℝ) / SW18 - (xL : ℝ) := by
          push_cast; field_simp [SW18_real_pos.ne']
        norm_num at hbudT; linarith
      have hlbT : (xR : ℝ) - (st.thLo : ℝ) / SW18 ≤ (199 / 5000 : ℝ) * Real.sqrt (xL : ℝ) * (Real.log (xL : ℝ)) ^ 2 := by
        have h1 : (((xR : ℤ) * SW18 - st.thLo : ℤ) : ℝ) / SW18 ≤ (budT : ℝ) / SW18 :=
          div_le_div_of_nonneg_right (by exact_mod_cast hokT_t.2) SW18_real_pos.le
        have h2 : (((xR : ℤ) * SW18 - st.thLo : ℤ) : ℝ) / SW18 = (xR : ℝ) - (st.thLo : ℝ) / SW18 := by
          push_cast; field_simp [SW18_real_pos.ne']
        norm_num at hbudT; linarith
      have hxL_np : ¬ xL.Prime := not_prime_two_mul hinv.pos_ge
      intro x hlo hhi
      have hSx_hi : primeRecipSum x ≤ (sHi' : ℝ) / SW18 := (primeRecipSum_mono hhi).trans hs1_hi
      have hSLx_lo : (st.sLo : ℝ) / SW18 ≤ primeRecipSumLeft x := by
        by_cases hxeq : x = (xL : ℝ)
        · rw [hxeq, primeRecipSumLeft_eq_of_nat xL hxL_np]; exact hinv.s_lo
        · exact hinv.s_lo.trans (primeRecipSum_le_primeRecipSumLeft (by positivity) (lt_of_le_of_ne hlo (Ne.symm hxeq)))
      have hTx_lo : (st.thLo : ℝ) / SW18 ≤ Chebyshev.theta x := hinv.th_lo.trans (theta_mono (by positivity) hlo)
      have hTx_hi : Chebyshev.theta x ≤ (thHi' : ℝ) / SW18 := (theta_mono (by linarith) hhi).trans hth1_hi
      have hTLx_lo : (st.thLo : ℝ) / SW18 ≤ thetaLeft x := by
        by_cases hxeq : x = (xL : ℝ)
        · rw [hxeq, thetaLeft_eq_of_nat xL hxL_np]; exact hinv.th_lo
        · exact hinv.th_lo.trans (theta_le_thetaLeft (by positivity) (lt_of_le_of_ne hlo (Ne.symm hxeq)))
      have hTLx_hi : thetaLeft x ≤ (thHi' : ℝ) / SW18 := (thetaLeft_le_theta (by linarith)).trans hTx_hi
      refine ⟨⟨mertensUpper_of_pt (by exact_mod_cast (show 8 ≤ xL by lia)) hlo hhi hSx_hi hinv.ll_lo hubS,
               mertensLowerLeft_of_pt (by exact_mod_cast (show 8 ≤ xL by lia)) hlo hhi hSLx_lo hll.2 hlbS⟩,
              ⟨thetaAbs_of_pt (by norm_num) (by exact_mod_cast (show 1 ≤ xL by lia)) hlo hhi hTx_lo hTx_hi hubT hlbT,
               thetaAbs_of_pt (by norm_num) (by exact_mod_cast (show 1 ≤ xL by lia)) hlo hhi hTLx_lo hTLx_hi hubT hlbT⟩⟩
    obtain ⟨hpos_end, hinv_end, hpts_end⟩ := checkMidSmallList_sound w hw n st1 hinv1 (by dsimp [st1]; lia) (by dsimp [st1]; lia) (by dsimp [st1]; lia) hok
    refine ⟨by dsimp [st1] at hpos_end; lia, hinv_end, ?_⟩
    intro _ x hlo hhi
    by_cases hxR : x ≤ (xR : ℝ)
    · exact hstep_pts x hlo hxR
    · have hn0 : 0 < n := by
        by_contra hn; have : n = 0 := by lia
        subst this; simp only [zero_add, one_mul] at hhi; linarith
      exact hpts_end hn0 x (le_of_not_ge hxR) (by dsimp [st1]; rw [show st.pos + w + n * w = st.pos + (n + 1) * w by ring]; exact hhi)

/-- Helper applying `checkMidSmallList_sound` to a `ValidSegSpec` mid-small shard. -/
private lemma midSmall_shard_step {L0 w : ℕ} {cs : List ℕ} {st : MidSmallAcc}
    (hspec : ValidSegSpec L0 w cs) (hinv : MidSmallInv st) (hL0 : st.pos = L0)
    (h2050 : 2050 ≤ L0) (h2w : 2 * w ≤ L0)
    {endPos : ℕ} {thLo' thHi' sLo' sHi' : ℤ}
    (hend_le : endPos ≤ 81922) (hpos_lt : L0 < endPos)
    (hok : (checkMidSmallList w cs st).ok = true ∧ (checkMidSmallList w cs st).pos = endPos ∧
      (checkMidSmallList w cs st).thLo = thLo' ∧ (checkMidSmallList w cs st).thHi = thHi' ∧
      (checkMidSmallList w cs st).sLo = sLo' ∧ (checkMidSmallList w cs st).sHi = sHi') :
    MidSmallInv (mkMidSt endPos thLo' thHi' sLo' sHi') ∧
    (∀ x, ((2 * L0 : ℕ) : ℝ) ≤ x → x ≤ ((2 * endPos : ℕ) : ℝ) → MertensPt x ∧ ThetaPt (199 / 5000) x) := by
  rcases hspec with ⟨hw, _, n, rfl⟩
  have hlen : ∀ (cs : List ℕ) (s : MidSmallAcc),
      (checkMidSmallList w cs s).ok = true →
      (checkMidSmallList w cs s).pos = s.pos + cs.length * w := by
    intro cs; induction cs with
    | nil => intro s _; simp [checkMidSmallList]
    | cons c cs ih =>
      intro s hs
      have hs_ok : s.ok = true := by
        by_contra h; have hf : s.ok = false := Bool.eq_false_iff.mpr h
        unfold checkMidSmallList at hs; simp [hf] at hs
      unfold checkMidSmallList at hs ⊢
      simp only [hs_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs ⊢
      have hstep := ih _ hs
      dsimp only at hstep
      simp only [List.length_cons]; lia
  rw [← hL0] at hok ⊢
  have hpos_eq : st.pos + n * w = endPos := by
    have h1 := hlen ((List.range n).map (fun i => oddPrimeCount (st.pos + i * w) w)) st hok.1
    simp only [List.length_map, List.length_range] at h1
    exact h1.symm.trans hok.2.1
  have hn0 : 0 < n := by
    by_contra hn
    have h0 : n = 0 := by lia
    rw [h0, zero_mul, add_zero] at hpos_eq
    lia
  obtain ⟨_, hinv_end, hpts⟩ := checkMidSmallList_sound w hw n st hinv (by lia) (by lia) (by lia) hok.1
  refine ⟨?_, ?_⟩
  · unfold mkMidSt
    refine refreshMidSmall_inv (by lia) hend_le ?_ ?_ ?_ ?_
    · rw [← hok.2.2.1, ← hok.2.1]; exact hinv_end.th_lo
    · rw [← hok.2.2.2.1, ← hok.2.1]; exact hinv_end.th_hi
    · rw [← hok.2.2.2.2.1, ← hok.2.1]; exact hinv_end.s_lo
    · rw [← hok.2.2.2.2.2, ← hok.2.1]; exact hinv_end.s_hi
  · intro x h1 h2; exact hpts hn0 x h1 (by rw [hpos_eq]; exact h2)

/-- Complete soundness of `SwQrSoundThetaCheck` on `[24.5, 163844]`. -/
theorem small_and_midsmall_sound :
    (∀ x : ℝ, 49 / 2 ≤ x → x ≤ 163844 → MertensPt x) ∧
    (∀ x : ℝ, 2980 ≤ x → x ≤ 163844 → ThetaPt (199 / 5000) x) ∧
    (163379400476072239633335 : ℝ) / SW18 ≤ Chebyshev.theta (163844 : ℝ) ∧
    Chebyshev.theta (163844 : ℝ) ≤ (163389013965223341946139 : ℝ) / SW18 ∧
    primeRecipSum (163844 : ℝ) - Real.log (Real.log (163844 : ℝ)) - (C0_SW18 : ℝ) / SW18 ≤ 2 / 10000 := by
  obtain ⟨hinv0, hmertA, hthA⟩ := smallA_sound
  obtain ⟨hinv1, hpts0⟩ := midSmall_shard_step (mkSeg8 ms0Cnts_eq (by decide) (by decide)) hinv0 rfl (by decide) (by decide) (by decide) (by decide) midSmall_0_ok
  obtain ⟨hinv2, hpts1⟩ := midSmall_shard_step (mkSeg8 ms1Cnts_eq (by decide) (by decide)) hinv1 rfl (by decide) (by decide) (by decide) (by decide) midSmall_1_ok
  obtain ⟨hinv3, hpts2⟩ := midSmall_shard_step (mkSeg8 ms2Cnts_eq (by decide) (by decide)) hinv2 rfl (by decide) (by decide) (by decide) (by decide) midSmall_2_ok
  obtain ⟨hinv4, hpts3⟩ := midSmall_shard_step (mkSeg16 ms3Cnts_eq (by decide) (by decide)) hinv3 rfl (by decide) (by decide) (by decide) (by decide) midSmall_3_ok
  obtain ⟨hinv5, hpts4⟩ := midSmall_shard_step (mkSeg16 ms4Cnts_eq (by decide) (by decide)) hinv4 rfl (by decide) (by decide) (by decide) (by decide) midSmall_4_ok
  obtain ⟨hinv6, hpts5⟩ := midSmall_shard_step (mkSeg16 ms5Cnts_eq (by decide) (by decide)) hinv5 rfl (by decide) (by decide) (by decide) (by decide) midSmall_5_ok
  obtain ⟨hinv7, hpts6⟩ := midSmall_shard_step (mkSeg16 ms6Cnts_eq (by decide) (by decide)) hinv6 rfl (by decide) (by decide) (by decide) (by decide) midSmall_6_ok
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x h1 h2
    by_cases c0 : x < 25
    · exact mertens_245_to_25 x h1 c0
    · by_cases c1 : x < 4100
      · exact hmertA x (le_of_not_gt c0) c1
      · by_cases c2 : x ≤ 8196
        · exact (hpts0 x (by norm_num; linarith) (by norm_num; linarith)).1
        · by_cases c3 : x ≤ 16388
          · exact (hpts1 x (by norm_num; linarith) (by norm_num; linarith)).1
          · by_cases c4 : x ≤ 32772
            · exact (hpts2 x (by norm_num; linarith) (by norm_num; linarith)).1
            · by_cases c5 : x ≤ 65540
              · exact (hpts3 x (by norm_num; linarith) (by norm_num; linarith)).1
              · by_cases c6 : x ≤ 98308
                · exact (hpts4 x (by norm_num; linarith) (by norm_num; linarith)).1
                · by_cases c7 : x ≤ 131076
                  · exact (hpts5 x (by norm_num; linarith) (by norm_num; linarith)).1
                  · exact (hpts6 x (by norm_num; linarith) (by norm_num; linarith)).1
  · intro x h1 h2
    by_cases c1 : x < 4100
    · exact hthA x h1 c1
    · by_cases c2 : x ≤ 8196
      · exact (hpts0 x (by norm_num; linarith) (by norm_num; linarith)).2
      · by_cases c3 : x ≤ 16388
        · exact (hpts1 x (by norm_num; linarith) (by norm_num; linarith)).2
        · by_cases c4 : x ≤ 32772
          · exact (hpts2 x (by norm_num; linarith) (by norm_num; linarith)).2
          · by_cases c5 : x ≤ 65540
            · exact (hpts3 x (by norm_num; linarith) (by norm_num; linarith)).2
            · by_cases c6 : x ≤ 98308
              · exact (hpts4 x (by norm_num; linarith) (by norm_num; linarith)).2
              · by_cases c7 : x ≤ 131076
                · exact (hpts5 x (by norm_num; linarith) (by norm_num; linarith)).2
                · exact (hpts6 x (by norm_num; linarith) (by norm_num; linarith)).2
  · simpa [mkMidSt, refreshMidSmall] using hinv7.th_lo
  · simpa [mkMidSt, refreshMidSmall] using hinv7.th_hi
  · have hc0 := midSmall_end_c0_bound
    simp only [bleInt_eq, decide_eq_true_eq] at hc0
    have hll := (log_ll_exact_bounds (x := 163844) (by decide) (by decide)).2.2.2.1
    have hsHi : primeRecipSum (163844 : ℝ) ≤ (2747355803136950781 : ℝ) / SW18 := by
      simpa [mkMidSt, refreshMidSmall] using hinv7.s_hi
    have h1 : ((2747355803136950781 - logPosLo18 (logPosLo18 163844 1).toNat SW18_NAT - C0_SW18 : ℤ) : ℝ) / SW18 ≤
        (200000000000000 : ℝ) / SW18 := div_le_div_of_nonneg_right (by exact_mod_cast hc0) SW18_real_pos.le
    have h2 : ((2747355803136950781 - logPosLo18 (logPosLo18 163844 1).toNat SW18_NAT - C0_SW18 : ℤ) : ℝ) / SW18 =
        (2747355803136950781 : ℝ) / SW18 - (logPosLo18 (logPosLo18 163844 1).toNat SW18_NAT : ℝ) / SW18 - (C0_SW18 : ℝ) / SW18 := by
      push_cast; ring
    have h3 : (200000000000000 : ℝ) / SW18 = 2 / 10000 := by norm_num [SW18]
    linarith

/-! ## Section 5: Large `θ(x)` Soundness on `[163844, 178683908]` (`1/50`) -/

structure LargeThetaInv (st : LargeThetaAcc) : Prop where
  pos_ge : 81922 ≤ st.pos
  pos_le : st.pos ≤ 89341954
  th_lo  : (st.thLo : ℝ) / SW18 ≤ Chebyshev.theta ((2 * st.pos : ℕ) : ℝ)
  th_hi  : Chebyshev.theta ((2 * st.pos : ℕ) : ℝ) ≤ (st.thHi : ℝ) / SW18
  log_ge : SW18 ≤ st.logLo
  log_lo : (st.logLo : ℝ) / SW18 ≤ Real.log ((2 * st.pos : ℕ) : ℝ)
  log_hi : Real.log ((2 * st.pos : ℕ) : ℝ) ≤ (st.logHi : ℝ) / SW18

private lemma checkLargeThetaList_ok_of_false (w : ℕ) : ∀ (cs : List ℕ) (st : LargeThetaAcc),
    st.ok = false → (checkLargeThetaList w cs st).ok = false
  | [], st, h => h
  | _ :: _, st, h => by simp [checkLargeThetaList, h]

private lemma checkLargeThetaList_sound (w : ℕ) (hw : 0 < w) :
    ∀ (n : ℕ) (st : LargeThetaAcc),
      LargeThetaInv st → 2 * w ≤ st.pos → st.pos + n * w ≤ 89341954 →
      (checkLargeThetaList w ((List.range n).map (fun i => oddPrimeCount (st.pos + i * w) w)) st).ok = true →
      let st' := checkLargeThetaList w ((List.range n).map (fun i => oddPrimeCount (st.pos + i * w) w)) st
      st'.pos = st.pos + n * w ∧ LargeThetaInv st' ∧
      (0 < n → ∀ x, ((2 * st.pos : ℕ) : ℝ) ≤ x → x ≤ ((2 * (st.pos + n * w) : ℕ) : ℝ) →
        ThetaPt (1 / 50) x)
  | 0, st, hinv, _, _, _ => ⟨by simp [checkLargeThetaList], hinv, fun h => by lia⟩
  | n + 1, st, hinv, h2w, hle, hok => by
    have hmap : (List.range (n + 1)).map (fun i => oddPrimeCount (st.pos + i * w) w) =
        oddPrimeCount st.pos w :: (List.range n).map (fun i => oddPrimeCount ((st.pos + w) + i * w) w) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]; simp only [zero_mul, add_zero]
      congr 1; apply List.map_congr_left; intro i _; simp only [Function.comp_def]; rw [show st.pos + (i + 1) * w = st.pos + w + i * w by ring]
    have hst_ok : st.ok = true := by
      by_contra h; have hf : st.ok = false := Bool.eq_false_iff.mpr h
      rw [hmap] at hok; unfold checkLargeThetaList at hok; simp [hf] at hok
    rw [hmap] at hok ⊢
    unfold checkLargeThetaList at hok ⊢
    simp only [hst_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    set xL := 2 * st.pos
    set xR := 2 * (st.pos + w)
    set dHi := ceilDiv (2 * (w : ℤ) * SW18) (xL : ℤ)
    set dLo := (2 * (w : ℤ) * SW18) / (xL : ℤ) - ceilDiv (2 * (w : ℤ) * (w : ℤ) * SW18) ((xL : ℤ) * (xL : ℤ))
    set logRLo := st.logLo + dLo
    set logRHi := st.logHi + dHi
    set c := oddPrimeCount st.pos w
    set thLo' := st.thLo + (c : ℤ) * st.logLo
    set thHi' := st.thHi + (c : ℤ) * logRHi
    set sqLo : ℤ := (Nat.sqrt xL : ℤ)
    set bud := (sqLo * mulLo18 st.logLo st.logLo) / 50
    set ok1 := bleInt (thHi' - (xL : ℤ) * SW18) bud
    set ok2 := bleInt ((xR : ℤ) * SW18 - st.thLo) bud
    set st1 : LargeThetaAcc :=
      { ok := ok1 && ok2, pos := st.pos + w, thLo := thLo', thHi := thHi',
        logLo := logRLo, logHi := logRHi }
    have hst1_ok : st1.ok = true := by
      by_contra h; have hf : st1.ok = false := Bool.eq_false_iff.mpr h
      have := checkLargeThetaList_ok_of_false w ((List.range n).map (fun i => oddPrimeCount ((st.pos + w) + i * w) w)) st1 hf
      rw [this] at hok; exact Bool.false_ne_true hok
    have hdLo_eq : dLo = (((2 * w : ℕ) : ℤ) * SW18) / (xL : ℤ) -
        ceilDiv (((2 * w : ℕ) : ℤ) * ((2 * w : ℕ) : ℤ) * SW18) (2 * (xL : ℤ) * (xL : ℤ)) := two_w_dLo_eq xL w
    have hdLo_nn : 0 ≤ dLo := by rw [hdLo_eq]; exact dLo_nonneg (x := xL) (Δ := 2 * w) (by lia) (by lia) (by have := hinv.pos_le; lia)
    have hinc := log_inc_bounds (x := xL) (Δ := 2 * w) (by have := hinv.pos_ge; lia) (by lia) hinv.log_lo hinv.log_hi
    have hxR_eq : xL + 2 * w = xR := by lia
    have hdHi_eq : dHi = ceilDiv (((2 * w : ℕ) : ℤ) * SW18) (xL : ℤ) := by simp only [dHi, Nat.cast_mul, Nat.cast_ofNat]
    have hlogRLo : (logRLo : ℝ) / SW18 ≤ Real.log (xR : ℝ) := by
      rw [← hxR_eq]; dsimp [logRLo]; rw [hdLo_eq]; exact hinc.2.2.1
    have hlogRHi : Real.log (xR : ℝ) ≤ (logRHi : ℝ) / SW18 := by
      rw [← hxR_eq]; dsimp [logRHi]; rw [hdHi_eq]; exact hinc.2.2.2
    have hTdiff := theta_diff_block (L := st.pos) (W := w) (by have := hinv.pos_ge; lia) hw
    have hth1_lo : (thLo' : ℝ) / SW18 ≤ Chebyshev.theta (xR : ℝ) := by
      dsimp [thLo']; push_cast; rw [add_div, mul_div_assoc]
      have h1 : (c : ℝ) * ((st.logLo : ℝ) / SW18) ≤ (c : ℝ) * Real.log (xL : ℝ) :=
        mul_le_mul_of_nonneg_left hinv.log_lo (Nat.cast_nonneg c)
      linarith [hinv.th_lo, hTdiff.1]
    have hth1_hi : Chebyshev.theta (xR : ℝ) ≤ (thHi' : ℝ) / SW18 := by
      dsimp [thHi']; push_cast; rw [add_div, mul_div_assoc]
      have h1 : (c : ℝ) * Real.log (xR : ℝ) ≤ (c : ℝ) * ((logRHi : ℝ) / SW18) :=
        mul_le_mul_of_nonneg_left hlogRHi (Nat.cast_nonneg c)
      linarith [hinv.th_hi, hTdiff.2]
    have hinv1 : LargeThetaInv st1 :=
      ⟨by have := hinv.pos_ge; dsimp [st1]; lia, by dsimp [st1]; nlinarith, hth1_lo, hth1_hi, by have := hinv.log_ge; dsimp [st1]; lia, hlogRLo, hlogRHi⟩
    have hstep_pts : ∀ x, (xL : ℝ) ≤ x → x ≤ (xR : ℝ) → ThetaPt (1 / 50) x := by
      have hok12 : ok1 = true ∧ ok2 = true := by simpa [st1, Bool.and_eq_true] using hst1_ok
      simp only [ok1, ok2, bleInt_eq, decide_eq_true_eq] at hok12
      have hbudT := budT_le_real (x := xL) (cNum := 1) (cDen := 50) (by decide) (by decide)
        (le_trans SW18_nonneg_z hinv.log_ge) hinv.log_lo
      have hbud_eq : (((1 * (Nat.sqrt xL : ℤ) * mulLo18 st.logLo st.logLo) / 50 : ℤ) : ℝ) / SW18 = (bud : ℝ) / SW18 := by
        simp [bud, sqLo]
      have hubT : (thHi' : ℝ) / SW18 - (xL : ℝ) ≤ (1 / 50 : ℝ) * Real.sqrt (xL : ℝ) * (Real.log (xL : ℝ)) ^ 2 := by
        have h1 : ((thHi' - (xL : ℤ) * SW18 : ℤ) : ℝ) / SW18 ≤ (bud : ℝ) / SW18 :=
          div_le_div_of_nonneg_right (by exact_mod_cast hok12.1) SW18_real_pos.le
        have h2 : ((thHi' - (xL : ℤ) * SW18 : ℤ) : ℝ) / SW18 = (thHi' : ℝ) / SW18 - (xL : ℝ) := by
          push_cast; field_simp [SW18_real_pos.ne']
        norm_num at hbudT; linarith
      have hlbT : (xR : ℝ) - (st.thLo : ℝ) / SW18 ≤ (1 / 50 : ℝ) * Real.sqrt (xL : ℝ) * (Real.log (xL : ℝ)) ^ 2 := by
        have h1 : (((xR : ℤ) * SW18 - st.thLo : ℤ) : ℝ) / SW18 ≤ (bud : ℝ) / SW18 :=
          div_le_div_of_nonneg_right (by exact_mod_cast hok12.2) SW18_real_pos.le
        have h2 : (((xR : ℤ) * SW18 - st.thLo : ℤ) : ℝ) / SW18 = (xR : ℝ) - (st.thLo : ℝ) / SW18 := by
          push_cast; field_simp [SW18_real_pos.ne']
        norm_num at hbudT; linarith
      have hxL_np : ¬ xL.Prime := not_prime_two_mul (by have := hinv.pos_ge; lia)
      intro x hlo hhi
      have hTx_lo : (st.thLo : ℝ) / SW18 ≤ Chebyshev.theta x := hinv.th_lo.trans (theta_mono (by positivity) hlo)
      have hTx_hi : Chebyshev.theta x ≤ (thHi' : ℝ) / SW18 := (theta_mono (by linarith) hhi).trans hth1_hi
      have hTLx_lo : (st.thLo : ℝ) / SW18 ≤ thetaLeft x := by
        by_cases hxeq : x = (xL : ℝ)
        · rw [hxeq, thetaLeft_eq_of_nat xL hxL_np]; exact hinv.th_lo
        · exact hinv.th_lo.trans (theta_le_thetaLeft (by positivity) (lt_of_le_of_ne hlo (Ne.symm hxeq)))
      have hTLx_hi : thetaLeft x ≤ (thHi' : ℝ) / SW18 := (thetaLeft_le_theta (by linarith)).trans hTx_hi
      exact ⟨thetaAbs_of_pt (by norm_num) (by exact_mod_cast (show 1 ≤ xL by have := hinv.pos_ge; lia)) hlo hhi hTx_lo hTx_hi hubT hlbT,
             thetaAbs_of_pt (by norm_num) (by exact_mod_cast (show 1 ≤ xL by have := hinv.pos_ge; lia)) hlo hhi hTLx_lo hTLx_hi hubT hlbT⟩
    obtain ⟨hpos_end, hinv_end, hpts_end⟩ := checkLargeThetaList_sound w hw n st1 hinv1 (by dsimp [st1]; lia) (by dsimp [st1]; nlinarith) hok
    refine ⟨by dsimp [st1] at hpos_end; lia, hinv_end, ?_⟩
    intro _ x hlo hhi
    by_cases hxR : x ≤ (xR : ℝ)
    · exact hstep_pts x hlo hxR
    · have hn0 : 0 < n := by
        by_contra hn; have : n = 0 := by lia
        subst this; simp only [zero_add, one_mul] at hhi; linarith
      exact hpts_end hn0 x (le_of_not_ge hxR) (by dsimp [st1]; rw [show st.pos + w + n * w = st.pos + (n + 1) * w by ring]; exact hhi)

private lemma runChainLarge_sound : ∀ (segs : List (ℕ × ℕ × List ℕ)) (pos : ℕ) (tL tH : ℤ)
    (out : ChainOut),
    (∀ s ∈ segs, ValidSegSpec s.1 s.2.1 s.2.2) →
    (∀ s ∈ segs, 2 * s.2.1 ≤ s.1) →
    81922 ≤ pos → out.pos ≤ 89341954 →
    (tL : ℝ) / SW18 ≤ Chebyshev.theta ((2 * pos : ℕ) : ℝ) →
    Chebyshev.theta ((2 * pos : ℕ) : ℝ) ≤ (tH : ℝ) / SW18 →
    runChainLarge segs pos tL tH = out → out.ok = true →
    (pos ≤ out.pos ∧
     (out.thLo : ℝ) / SW18 ≤ Chebyshev.theta ((2 * out.pos : ℕ) : ℝ) ∧
     Chebyshev.theta ((2 * out.pos : ℕ) : ℝ) ≤ (out.thHi : ℝ) / SW18 ∧
     (pos < out.pos → ∀ x, ((2 * pos : ℕ) : ℝ) ≤ x → x ≤ ((2 * out.pos : ℕ) : ℝ) → ThetaPt (1 / 50) x))
  | [], pos, tL, tH, out, _, _, _, _, hlo, hhi, heq, _ => by
    unfold runChainLarge at heq; subst heq
    exact ⟨le_rfl, hlo, hhi, fun h => by lia⟩
  | (L0, lw, cs) :: rest, pos, tL, tH, out, hspec, h2w, hge, hout_le, hlo, hhi, heq, hok => by
    unfold runChainLarge at heq
    have hL0 : L0 = pos := by
      by_contra hne
      have hb : (L0 != pos) = true := by simp [bne_iff_ne, hne]
      simp only [hb, ↓reduceIte] at heq; rw [← heq] at hok; exact Bool.false_ne_true hok
    rw [hL0] at heq hspec h2w
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at heq
    set st := checkLargeThetaSeg lw cs pos tL tH
    have hst_ok : st.ok = true := by
      by_contra h; have hf : st.ok = false := Bool.eq_false_iff.mpr h
      change (if (!st.ok) = true then { ok := false, pos := st.pos, thLo := st.thLo, thHi := st.thHi }
              else runChainLarge rest st.pos st.thLo st.thHi) = out at heq
      simp only [hf, Bool.not_false, ↓reduceIte] at heq
      rw [← heq] at hok; exact Bool.false_ne_true hok
    change (if (!st.ok) = true then { ok := false, pos := st.pos, thLo := st.thLo, thHi := st.thHi }
            else runChainLarge rest st.pos st.thLo st.thHi) = out at heq
    simp only [hst_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heq
    have hs0 := hspec (pos, lw, cs) (List.mem_cons_self ..)
    have h2w0 : 2 * lw ≤ pos := h2w (pos, lw, cs) (List.mem_cons_self ..)
    rcases hs0 with ⟨hlw, _, n, hcs⟩
    -- Determine st.pos = pos + n * lw and show pos + n * lw ≤ out.pos
    have hmono_chain : ∀ (rs : List (ℕ × ℕ × List ℕ)) (p : ℕ) (a b : ℤ) (o : ChainOut),
        runChainLarge rs p a b = o → o.ok = true → p ≤ o.pos := by
      intro rs; induction rs with
      | nil => intro p a b o he _; unfold runChainLarge at he; rw [← he]
      | cons hd tl ih =>
        rcases hd with ⟨L1, lw1, cs1⟩
        intro p a b o he ho
        unfold runChainLarge at he
        by_cases h1 : (L1 != p) = true
        · simp only [h1, ↓reduceIte] at he; rw [← he] at ho; exact absurd ho Bool.false_ne_true
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at he
          by_cases h2 : (!(checkLargeThetaSeg lw1 cs1 p a b).ok) = true
          · simp only [h2, ↓reduceIte] at he; rw [← he] at ho; exact absurd ho Bool.false_ne_true
          · simp only [h2, Bool.false_eq_true, ↓reduceIte] at he
            have hle_st : p ≤ (checkLargeThetaSeg lw1 cs1 p a b).pos := by
              unfold checkLargeThetaSeg
              have hstep : ∀ (xs : List ℕ) (s : LargeThetaAcc) (q : ℕ), q ≤ s.pos → q ≤ (checkLargeThetaList lw1 xs s).pos := by
                intro xs; induction xs with
                | nil => intro s q hq; exact hq
                | cons c xs ihx =>
                  intro s q hq; unfold checkLargeThetaList; split_ifs
                  · exact hq
                  · dsimp only; exact ihx _ q (hq.trans (Nat.le_add_right s.pos lw1))
              dsimp only; exact hstep cs1 _ p le_rfl
            exact hle_st.trans (ih _ _ _ o he ho)
    have hst_le_out : st.pos ≤ out.pos := hmono_chain rest st.pos st.thLo st.thHi out heq hok
    have hpos_len : ∀ (xs : List ℕ) (s : LargeThetaAcc),
        (checkLargeThetaList lw xs s).ok = true →
        (checkLargeThetaList lw xs s).pos = s.pos + xs.length * lw := by
      intro xs; induction xs with
      | nil => intro s _; simp [checkLargeThetaList]
      | cons c xs ih =>
        intro s hs
        have hs_ok : s.ok = true := by
          by_contra h; have hf : s.ok = false := Bool.eq_false_iff.mpr h
          unfold checkLargeThetaList at hs; simp [hf] at hs
        unfold checkLargeThetaList at hs ⊢
        simp only [hs_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs ⊢
        have hstep := ih _ hs; dsimp only at hstep; simp only [List.length_cons]; lia
    dsimp only at hlw hcs
    have hst_eq : st = checkLargeThetaList lw ((List.range n).map (fun i => oddPrimeCount (pos + i * lw) lw))
        { ok := true, pos := pos, thLo := tL, thHi := tH,
          logLo := logPosLo18 (2 * pos) 1, logHi := logPosHi18 (2 * pos) 1 } := by
      unfold st checkLargeThetaSeg; rw [hcs]
    have hst_pos : st.pos = pos + n * lw := by
      have h1 := hpos_len _ _ (hst_eq ▸ hst_ok)
      simp only [List.length_map, List.length_range] at h1
      rw [hst_eq]; exact h1
    have hlog := log_ll_exact_bounds (x := 2 * pos) (by lia) (by lia)
    have hinv0 : LargeThetaInv
        { ok := true, pos := pos, thLo := tL, thHi := tH,
          logLo := logPosLo18 (2 * pos) 1, logHi := logPosHi18 (2 * pos) 1 } :=
      ⟨hge, by lia, hlo, hhi, hlog.1, hlog.2.1, hlog.2.2.1⟩
    obtain ⟨_, hinv1, hpts1⟩ := checkLargeThetaList_sound lw hlw n _ hinv0 h2w0 (by lia) (hst_eq ▸ hst_ok)
    have hinv1_st : LargeThetaInv st := hst_eq.symm ▸ hinv1
    obtain ⟨hpos_r, hlo_r, hhi_r, hpts_r⟩ := runChainLarge_sound rest st.pos st.thLo st.thHi out
      (fun s hs => hspec s (List.mem_cons_of_mem _ hs))
      (fun s hs => h2w s (List.mem_cons_of_mem _ hs))
      (by lia) hout_le hinv1_st.th_lo hinv1_st.th_hi heq hok
    refine ⟨by lia, hlo_r, hhi_r, ?_⟩
    intro hlt x hx1 hx2
    by_cases hx_st : x ≤ ((2 * st.pos : ℕ) : ℝ)
    · by_cases hn0 : 0 < n
      · exact hpts1 hn0 x hx1 (by rw [← hst_pos]; exact hx_st)
      · have hn_eq : n = 0 := by lia
        have hst_eq : st.pos = pos := by lia
        have hlt_r : st.pos < out.pos := by lia
        exact hpts_r hlt_r x (by rw [hst_eq]; exact hx1) hx2
    · have hlt_r : st.pos < out.pos := by
        by_contra hle_r
        have hge_r : out.pos ≤ st.pos := Nat.le_of_not_lt hle_r
        have : ((2 * out.pos : ℕ) : ℝ) ≤ ((2 * st.pos : ℕ) : ℝ) := by exact_mod_cast (show 2 * out.pos ≤ 2 * st.pos by lia)
        linarith
      exact hpts_r hlt_r x (le_of_not_ge hx_st) hx2

private theorem lgShard_01_valid : ∀ s ∈ lgShard_01, ValidSegSpec s.1 s.2.1 s.2.2 := by
  unfold lgShard_01
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨mkSeg64 lgCnts_000_eq (by decide) (by decide),
    mkSeg256 lgCnts_001_eq (by decide) (by decide),
    mkSeg256 lgCnts_002_eq (by decide) (by decide),
    mkSeg2048 lgCnts_003_eq (by decide) (by decide),
    mkSeg2048 lgCnts_004_eq (by decide) (by decide),
    mkSeg2048 lgCnts_005_eq (by decide) (by decide)⟩

private theorem lgShard_02_valid : ∀ s ∈ lgShard_02, ValidSegSpec s.1 s.2.1 s.2.2 := by
  unfold lgShard_02
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨mkSeg2048 lgCnts_006_eq (by decide) (by decide),
    mkSeg2048 lgCnts_007_eq (by decide) (by decide),
    mkSeg2048 lgCnts_008_eq (by decide) (by decide),
    mkSeg2048 lgCnts_009_eq (by decide) (by decide),
    mkSeg2048 lgCnts_010_eq (by decide) (by decide),
    mkSeg2048 lgCnts_011_eq (by decide) (by decide),
    mkSeg2048 lgCnts_012_eq (by decide) (by decide),
    mkSeg2048 lgCnts_013_eq (by decide) (by decide),
    mkSeg2048 lgCnts_014_eq (by decide) (by decide),
    mkSeg2048 lgCnts_015_eq (by decide) (by decide),
    mkSeg2048 lgCnts_016_eq (by decide) (by decide),
    mkSeg2048 lgCnts_017_eq (by decide) (by decide),
    mkSeg2048 lgCnts_018_eq (by decide) (by decide),
    mkSeg2048 lgCnts_019_eq (by decide) (by decide),
    mkSeg8192 lgCnts_020_eq (by decide) (by decide)⟩

private theorem lgShard_03_valid : ∀ s ∈ lgShard_03, ValidSegSpec s.1 s.2.1 s.2.2 := by
  unfold lgShard_03
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨mkSeg8192 lgCnts_021_eq (by decide) (by decide),
    mkSeg8192 lgCnts_022_eq (by decide) (by decide),
    mkSeg8192 lgCnts_023_eq (by decide) (by decide),
    mkSeg8192 lgCnts_024_eq (by decide) (by decide),
    mkSeg8192 lgCnts_025_eq (by decide) (by decide),
    mkSeg8192 lgCnts_026_eq (by decide) (by decide),
    mkSeg8192 lgCnts_027_eq (by decide) (by decide),
    mkSeg8192 lgCnts_028_eq (by decide) (by decide),
    mkSeg8192 lgCnts_029_eq (by decide) (by decide),
    mkSeg8192 lgCnts_030_eq (by decide) (by decide),
    mkSeg8192 lgCnts_031_eq (by decide) (by decide),
    mkSeg8192 lgCnts_032_eq (by decide) (by decide),
    mkSeg8192 lgCnts_033_eq (by decide) (by decide),
    mkSeg8192 lgCnts_034_eq (by decide) (by decide),
    mkSeg8192 lgCnts_035_eq (by decide) (by decide)⟩

private theorem lgShard_04_valid : ∀ s ∈ lgShard_04, ValidSegSpec s.1 s.2.1 s.2.2 := by
  unfold lgShard_04
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨mkSeg8192 lgCnts_036_eq (by decide) (by decide),
    mkSeg8192 lgCnts_037_eq (by decide) (by decide),
    mkSeg8192 lgCnts_038_eq (by decide) (by decide),
    mkSeg8192 lgCnts_039_eq (by decide) (by decide),
    mkSeg8192 lgCnts_040_eq (by decide) (by decide),
    mkSeg8192 lgCnts_041_eq (by decide) (by decide),
    mkSeg8192 lgCnts_042_eq (by decide) (by decide),
    mkSeg8192 lgCnts_043_eq (by decide) (by decide),
    mkSeg8192 lgCnts_044_eq (by decide) (by decide),
    mkSeg8192 lgCnts_045_eq (by decide) (by decide),
    mkSeg8192 lgCnts_046_eq (by decide) (by decide),
    mkSeg8192 lgCnts_047_eq (by decide) (by decide),
    mkSeg8192 lgCnts_048_eq (by decide) (by decide),
    mkSeg8192 lgCnts_049_eq (by decide) (by decide),
    mkSeg8192 lgCnts_050_eq (by decide) (by decide)⟩

private theorem lgShard_05_valid : ∀ s ∈ lgShard_05, ValidSegSpec s.1 s.2.1 s.2.2 := by
  unfold lgShard_05
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨mkSeg8192 lgCnts_051_eq (by decide) (by decide),
    mkSeg8192 lgCnts_052_eq (by decide) (by decide),
    mkSeg8192 lgCnts_053_eq (by decide) (by decide),
    mkSeg8192 lgCnts_054_eq (by decide) (by decide),
    mkSeg8192 lgCnts_055_eq (by decide) (by decide),
    mkSeg8192 lgCnts_056_eq (by decide) (by decide),
    mkSeg8192 lgCnts_057_eq (by decide) (by decide),
    mkSeg8192 lgCnts_058_eq (by decide) (by decide),
    mkSeg8192 lgCnts_059_eq (by decide) (by decide),
    mkSeg8192 lgCnts_060_eq (by decide) (by decide),
    mkSeg8192 lgCnts_061_eq (by decide) (by decide),
    mkSeg8192 lgCnts_062_eq (by decide) (by decide),
    mkSeg8192 lgCnts_063_eq (by decide) (by decide),
    mkSeg8192 lgCnts_064_eq (by decide) (by decide),
    mkSeg8192 lgCnts_065_eq (by decide) (by decide)⟩

private theorem lgShard_06_valid : ∀ s ∈ lgShard_06, ValidSegSpec s.1 s.2.1 s.2.2 := by
  unfold lgShard_06
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨mkSeg8192 lgCnts_066_eq (by decide) (by decide),
    mkSeg8192 lgCnts_067_eq (by decide) (by decide),
    mkSeg8192 lgCnts_068_eq (by decide) (by decide),
    mkSeg8192 lgCnts_069_eq (by decide) (by decide),
    mkSeg8192 lgCnts_070_eq (by decide) (by decide),
    mkSeg8192 lgCnts_071_eq (by decide) (by decide),
    mkSeg8192 lgCnts_072_eq (by decide) (by decide),
    mkSeg8192 lgCnts_073_eq (by decide) (by decide),
    mkSeg8192 lgCnts_074_eq (by decide) (by decide),
    mkSeg8192 lgCnts_075_eq (by decide) (by decide),
    mkSeg8192 lgCnts_076_eq (by decide) (by decide),
    mkSeg8192 lgCnts_077_eq (by decide) (by decide),
    mkSeg8192 lgCnts_078_eq (by decide) (by decide),
    mkSeg8192 lgCnts_079_eq (by decide) (by decide),
    mkSeg8192 lgCnts_080_eq (by decide) (by decide)⟩

private theorem lgShard_07_valid : ∀ s ∈ lgShard_07, ValidSegSpec s.1 s.2.1 s.2.2 := by
  unfold lgShard_07
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨mkSeg8192 lgCnts_081_eq (by decide) (by decide),
    mkSeg8192 lgCnts_082_eq (by decide) (by decide),
    mkSeg8192 lgCnts_083_eq (by decide) (by decide),
    mkSeg8192 lgCnts_084_eq (by decide) (by decide),
    mkSeg8192 lgCnts_085_eq (by decide) (by decide),
    mkSeg8192 lgCnts_086_eq (by decide) (by decide),
    mkSeg8192 lgCnts_087_eq (by decide) (by decide),
    mkSeg8192 lgCnts_088_eq (by decide) (by decide),
    mkSeg8192 lgCnts_089_eq (by decide) (by decide),
    mkSeg8192 lgCnts_090_eq (by decide) (by decide),
    mkSeg8192 lgCnts_091_eq (by decide) (by decide),
    mkSeg8192 lgCnts_092_eq (by decide) (by decide),
    mkSeg8192 lgCnts_093_eq (by decide) (by decide),
    mkSeg8192 lgCnts_094_eq (by decide) (by decide),
    mkSeg8192 lgCnts_095_eq (by decide) (by decide)⟩

private theorem lgShard_08_valid : ∀ s ∈ lgShard_08, ValidSegSpec s.1 s.2.1 s.2.2 := by
  unfold lgShard_08
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨mkSeg8192 lgCnts_096_eq (by decide) (by decide),
    mkSeg8192 lgCnts_097_eq (by decide) (by decide),
    mkSeg8192 lgCnts_098_eq (by decide) (by decide),
    mkSeg8192 lgCnts_099_eq (by decide) (by decide),
    mkSeg8192 lgCnts_100_eq (by decide) (by decide),
    mkSeg8192 lgCnts_101_eq (by decide) (by decide),
    mkSeg8192 lgCnts_102_eq (by decide) (by decide),
    mkSeg8192 lgCnts_103_eq (by decide) (by decide),
    mkSeg8192 lgCnts_104_eq (by decide) (by decide),
    mkSeg8192 lgCnts_105_eq (by decide) (by decide),
    mkSeg8192 lgCnts_106_eq (by decide) (by decide),
    mkSeg8192 lgCnts_107_eq (by decide) (by decide),
    mkSeg8192 lgCnts_108_eq (by decide) (by decide),
    mkSeg8192 lgCnts_109_eq (by decide) (by decide),
    mkSeg8192 lgCnts_110_eq (by decide) (by decide)⟩

private theorem lgShard_09_valid : ∀ s ∈ lgShard_09, ValidSegSpec s.1 s.2.1 s.2.2 := by
  unfold lgShard_09
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨mkSeg8192 lgCnts_111_eq (by decide) (by decide),
    mkSeg8192 lgCnts_112_eq (by decide) (by decide),
    mkSeg8192 lgCnts_113_eq (by decide) (by decide),
    mkSeg8192 lgCnts_114_eq (by decide) (by decide),
    mkSeg8192 lgCnts_115_eq (by decide) (by decide),
    mkSeg8192 lgCnts_116_eq (by decide) (by decide),
    mkSeg8192 lgCnts_117_eq (by decide) (by decide),
    mkSeg8192 lgCnts_118_eq (by decide) (by decide),
    mkSeg8192 lgCnts_119_eq (by decide) (by decide),
    mkSeg8192 lgCnts_120_eq (by decide) (by decide),
    mkSeg8192 lgCnts_121_eq (by decide) (by decide),
    mkSeg8192 lgCnts_122_eq (by decide) (by decide),
    mkSeg8192 lgCnts_123_eq (by decide) (by decide),
    mkSeg8192 lgCnts_124_eq (by decide) (by decide),
    mkSeg8192 lgCnts_125_eq (by decide) (by decide)⟩

private theorem lgShard_10_valid : ∀ s ∈ lgShard_10, ValidSegSpec s.1 s.2.1 s.2.2 := by
  unfold lgShard_10
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨mkSeg8192 lgCnts_126_eq (by decide) (by decide),
    mkSeg8192 lgCnts_127_eq (by decide) (by decide),
    mkSeg8192 lgCnts_128_eq (by decide) (by decide),
    mkSeg8192 lgCnts_129_eq (by decide) (by decide),
    mkSeg8192 lgCnts_130_eq (by decide) (by decide),
    mkSeg8192 lgCnts_131_eq (by decide) (by decide),
    mkSeg8192 lgCnts_132_eq (by decide) (by decide),
    mkSeg8192 lgCnts_133_eq (by decide) (by decide),
    mkSeg8192 lgCnts_134_eq (by decide) (by decide),
    mkSeg8192 lgCnts_135_eq (by decide) (by decide),
    mkSeg8192 lgCnts_136_eq (by decide) (by decide),
    mkSeg8192 lgCnts_137_eq (by decide) (by decide),
    mkSeg8192 lgCnts_138_eq (by decide) (by decide),
    mkSeg8192 lgCnts_139_eq (by decide) (by decide),
    mkSeg8192 lgCnts_140_eq (by decide) (by decide)⟩

private theorem lgShard_11_valid : ∀ s ∈ lgShard_11, ValidSegSpec s.1 s.2.1 s.2.2 := by
  unfold lgShard_11
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨mkSeg8192 lgCnts_141_eq (by decide) (by decide),
    mkSeg8192 lgCnts_142_eq (by decide) (by decide),
    mkSeg8192 lgCnts_143_eq (by decide) (by decide),
    mkSeg8192 lgCnts_144_eq (by decide) (by decide),
    mkSeg8192 lgCnts_145_eq (by decide) (by decide),
    mkSeg8192 lgCnts_146_eq (by decide) (by decide),
    mkSeg8192 lgCnts_147_eq (by decide) (by decide),
    mkSeg8192 lgCnts_148_eq (by decide) (by decide),
    mkSeg8192 lgCnts_149_eq (by decide) (by decide),
    mkSeg8192 lgCnts_150_eq (by decide) (by decide),
    mkSeg8192 lgCnts_151_eq (by decide) (by decide),
    mkSeg8192 lgCnts_152_eq (by decide) (by decide),
    mkSeg8192 lgCnts_153_eq (by decide) (by decide),
    mkSeg8192 lgCnts_154_eq (by decide) (by decide),
    mkSeg8192 lgCnts_155_eq (by decide) (by decide)⟩

private theorem lgShard_12_valid : ∀ s ∈ lgShard_12, ValidSegSpec s.1 s.2.1 s.2.2 := by
  unfold lgShard_12
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨mkSeg8192 lgCnts_156_eq (by decide) (by decide),
    mkSeg8192 lgCnts_157_eq (by decide) (by decide),
    mkSeg8192 lgCnts_158_eq (by decide) (by decide),
    mkSeg8192 lgCnts_159_eq (by decide) (by decide),
    mkSeg8192 lgCnts_160_eq (by decide) (by decide),
    mkSeg8192 lgCnts_161_eq (by decide) (by decide),
    mkSeg8192 lgCnts_162_eq (by decide) (by decide),
    mkSeg8192 lgCnts_163_eq (by decide) (by decide),
    mkSeg8192 lgCnts_164_eq (by decide) (by decide),
    mkSeg8192 lgCnts_165_eq (by decide) (by decide),
    mkSeg8192 lgCnts_166_eq (by decide) (by decide),
    mkSeg8192 lgCnts_167_eq (by decide) (by decide),
    mkSeg8192 lgCnts_168_eq (by decide) (by decide),
    mkSeg8192 lgCnts_169_eq (by decide) (by decide),
    mkSeg8192 lgCnts_170_eq (by decide) (by decide)⟩

/-- Complete large-range `|θ(x) - x| ≤ (1/50) √x (log x)^2` soundness on `[163844, 178683908]`. -/
theorem large_theta_sound : ∀ x : ℝ, 163844 ≤ x → x ≤ 178683908 → ThetaPt (1 / 50) x := by
  have hbase := small_and_midsmall_sound
  have h1 := runChainLarge_sound lgShard_01 81922 163379400476072239633335 163389013965223341946139 _ lgShard_01_valid (by unfold lgShard_01; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; decide) (by decide) (by decide) hbase.2.2.1 hbase.2.2.2.1 lgShard_01_ok rfl
  have h2 := runChainLarge_sound lgShard_02 2834434 5665511007445900107439967 5665861250677650071884114 _ lgShard_02_valid (by unfold lgShard_02; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; decide) (by decide) (by decide) h1.2.1 h1.2.2.1 lgShard_02_ok rfl
  have h3 := runChainLarge_sound lgShard_03 10698754 21391951415769647353297279 21392683489302885904101799 _ lgShard_03_valid (by unfold lgShard_03; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; decide) (by decide) (by decide) h2.2.1 h2.2.2.1 lgShard_03_ok rfl
  have h4 := runChainLarge_sound lgShard_04 18563074 37117325374876513158929723 37118588817153534957147661 _ lgShard_04_valid (by unfold lgShard_04; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; decide) (by decide) (by decide) h3.2.1 h3.2.2.1 lgShard_04_ok rfl
  have h5 := runChainLarge_sound lgShard_05 26427394 52846978208898788750284182 52848572399156791270091987 _ lgShard_05_valid (by unfold lgShard_05; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; decide) (by decide) (by decide) h4.2.1 h4.2.2.1 lgShard_05_ok rfl
  have h6 := runChainLarge_sound lgShard_06 34291714 68575132688331620307214405 68576966196507001607875496 _ lgShard_06_valid (by unfold lgShard_06; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; decide) (by decide) (by decide) h5.2.1 h5.2.2.1 lgShard_06_ok rfl
  have h7 := runChainLarge_sound lgShard_07 42156034 84301655154702575938463790 84303675715441790457483090 _ lgShard_07_valid (by unfold lgShard_07; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; decide) (by decide) (by decide) h6.2.1 h6.2.2.1 lgShard_07_ok rfl
  have h8 := runChainLarge_sound lgShard_08 50020354 100027459803950212007625245 100029633629093301877322460 _ lgShard_08_valid (by unfold lgShard_08; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; decide) (by decide) (by decide) h7.2.1 h7.2.2.1 lgShard_08_ok rfl
  have h9 := runChainLarge_sound lgShard_09 57884674 115757130737618908675660722 115759434258814168021684917 _ lgShard_09_valid (by unfold lgShard_09; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; decide) (by decide) (by decide) h8.2.1 h8.2.2.1 lgShard_09_ok rfl
  have h10 := runChainLarge_sound lgShard_10 65748994 131487244074976678864593378 131489659877097900471815759 _ lgShard_10_valid (by unfold lgShard_10; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; decide) (by decide) (by decide) h9.2.1 h9.2.2.1 lgShard_10_ok rfl
  have h11 := runChainLarge_sound lgShard_11 73613314 147216374107469175612862281 147218888819745634063590467 _ lgShard_11_valid (by unfold lgShard_11; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; decide) (by decide) (by decide) h10.2.1 h10.2.2.1 lgShard_11_ok rfl
  have h12 := runChainLarge_sound lgShard_12 81477634 162937486202702415645857150 162940089209432546527965438 _ lgShard_12_valid (by unfold lgShard_12; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; decide) (by decide) (by decide) h11.2.1 h11.2.2.1 lgShard_12_ok rfl
  intro x hlo hhi
  by_cases c1 : x ≤ 5668868
  · exact h1.2.2.2 (by decide) x (by norm_num; linarith) (by norm_num; linarith)
  · by_cases c2 : x ≤ 21397508
    · exact h2.2.2.2 (by decide) x (by norm_num; linarith) (by norm_num; linarith)
    · by_cases c3 : x ≤ 37126148
      · exact h3.2.2.2 (by decide) x (by norm_num; linarith) (by norm_num; linarith)
      · by_cases c4 : x ≤ 52854788
        · exact h4.2.2.2 (by decide) x (by norm_num; linarith) (by norm_num; linarith)
        · by_cases c5 : x ≤ 68583428
          · exact h5.2.2.2 (by decide) x (by norm_num; linarith) (by norm_num; linarith)
          · by_cases c6 : x ≤ 84312068
            · exact h6.2.2.2 (by decide) x (by norm_num; linarith) (by norm_num; linarith)
            · by_cases c7 : x ≤ 100040708
              · exact h7.2.2.2 (by decide) x (by norm_num; linarith) (by norm_num; linarith)
              · by_cases c8 : x ≤ 115769348
                · exact h8.2.2.2 (by decide) x (by norm_num; linarith) (by norm_num; linarith)
                · by_cases c9 : x ≤ 131497988
                  · exact h9.2.2.2 (by decide) x (by norm_num; linarith) (by norm_num; linarith)
                  · by_cases c10 : x ≤ 147226628
                    · exact h10.2.2.2 (by decide) x (by norm_num; linarith) (by norm_num; linarith)
                    · by_cases c11 : x ≤ 162955268
                      · exact h11.2.2.2 (by decide) x (by norm_num; linarith) (by norm_num; linarith)
                      · exact h12.2.2.2 (by decide) x (by norm_num; linarith) (by norm_num; linarith)

/-! ## Section 6: Clean Public Export API -/

theorem small_mertens_upper {x : ℝ} (h1 : 49 / 2 ≤ x) (h2 : x ≤ 163844) :
    primeRecipSum x - Real.log (Real.log x) - (C0_SW18 : ℝ) / SW18 ≤
      (3 / 25 : ℝ) * Real.log x / Real.sqrt x :=
  (small_and_midsmall_sound.1 x h1 h2).1

theorem small_mertens_lower_left {x : ℝ} (h1 : 49 / 2 ≤ x) (h2 : x ≤ 163844) :
    (C0_SW18 : ℝ) / SW18 + Real.log (Real.log x) - primeRecipSumLeft x + (TAIL_U0_SW18 : ℝ) / SW18 ≤
      (3 / 25 : ℝ) * Real.log x / Real.sqrt x :=
  (small_and_midsmall_sound.1 x h1 h2).2

theorem primeRecipSum_163844_sub_c0_le :
    primeRecipSum (163844 : ℝ) - Real.log (Real.log (163844 : ℝ)) - (C0_SW18 : ℝ) / SW18 ≤ 2 / 10000 :=
  small_and_midsmall_sound.2.2.2.2

theorem abs_theta_sub_le_small {x : ℝ} (h1 : 2980 ≤ x) (h2 : x ≤ 163844) :
    |Chebyshev.theta x - x| ≤ (199 / 5000 : ℝ) * Real.sqrt x * (Real.log x) ^ 2 :=
  (small_and_midsmall_sound.2.1 x h1 h2).1

theorem abs_thetaLeft_sub_le_small {x : ℝ} (h1 : 2980 ≤ x) (h2 : x ≤ 163844) :
    |thetaLeft x - x| ≤ (199 / 5000 : ℝ) * Real.sqrt x * (Real.log x) ^ 2 :=
  (small_and_midsmall_sound.2.1 x h1 h2).2

theorem abs_theta_sub_le_mid {x : ℝ} (h1 : 163844 ≤ x) (h2 : x ≤ 178683908) :
    |Chebyshev.theta x - x| ≤ (1 / 50 : ℝ) * Real.sqrt x * (Real.log x) ^ 2 :=
  (large_theta_sound x h1 h2).1

theorem abs_thetaLeft_sub_le_mid {x : ℝ} (h1 : 163844 ≤ x) (h2 : x ≤ 178683908) :
    |thetaLeft x - x| ≤ (1 / 50 : ℝ) * Real.sqrt x * (Real.log x) ^ 2 :=
  (large_theta_sound x h1 h2).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
