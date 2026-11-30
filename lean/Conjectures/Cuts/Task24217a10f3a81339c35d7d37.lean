import Mathlib
import Conjectures.Goldbach.BinaryShiftOrderTail

/-!
# Cut `L-goldbach-cut-24217a10f3a81339c35d7d37`

Thin prime reservoir: for every intensity `K > 0` the independent Bernoulli sample which keeps
a prime `p` with probability `clip(K log p log log p / p)` almost surely has counting function
eventually bounded by `C K log X log log X`.

Method.  The number `N(X)` of retained primes up to `X` is a sum of independent indicators under
the infinite product measure, so its variance is at most its mean, and the mean is at most
`K log log X (log X + C_M)` by Mertens' first theorem
(taken from `Conjectures.Goldbach.BinaryShiftOrderTail`).  Chebyshev on the scales
`X_k = 2^(2^k)` (where `log X_k = 2^k log 2` doubles from one scale to the next, so that
`L(X_{k+1}) <= 3 L(X_k)`) gives a summable tail, and the first Borel-Cantelli lemma
(`measure_limsup_atTop_eq_zero`) shows that almost surely `N(X_k) <= 4 K L(X_k)` for all large
`k`.  Monotonicity of `N` and of `L` on `[3, ∞)` then interpolates to all `X`.

Mathlib and the Mertens estimate of `Conjectures.Goldbach.BinaryShiftOrderTail` are the only inputs.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal

namespace Conjectures.Cuts.Task24217a10f3a81339c35d7d37_aux

/-! ### Definitions -/

/-- The clipped retention probability at `n`. -/
noncomputable def prob (K : ℝ) (n : ℕ) : ℝ :=
  (Set.projIcc (0 : ℝ) (1 : ℝ) zero_le_one
    (K * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) / (n : ℝ)) : ℝ)

/-- The Bernoulli measure of the `n`-th coordinate. -/
noncomputable def pmeas (K : ℝ) (n : ℕ) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure Bool.true Bool.false
    (Set.projIcc (0 : ℝ) (1 : ℝ) zero_le_one
      (K * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) / (n : ℝ)))

instance instPmeas (K : ℝ) (n : ℕ) : IsProbabilityMeasure (pmeas K n) := by
  unfold pmeas
  infer_instance

instance instPmeasAll (K : ℝ) : ∀ n, IsProbabilityMeasure (pmeas K n) := fun n => instPmeas K n

/-- The indicator of `true`. -/
noncomputable def ind (b : Bool) : ℝ := if b = true then 1 else 0

/-- The `n`-th indicator random variable. -/
noncomputable def fl (n : ℕ) (ω : ℕ → Bool) : ℝ := ind (ω n)

/-- The primes in `[1, X]`. -/
def pset (X : ℕ) : Finset ℕ := (Finset.Icc 1 X).filter Nat.Prime

/-- The number of retained primes up to `X`. -/
noncomputable def cnt (X : ℕ) (ω : ℕ → Bool) : ℝ := ∑ p ∈ pset X, fl p ω

/-- The sparsity budget `log X log log X`. -/
noncomputable def Lfun (X : ℕ) : ℝ := Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))

/-- The scales `2^(2^k)`. -/
def Y (k : ℕ) : ℕ := 2 ^ (2 ^ k)

/-! ### Elementary facts about the indicator and the probability -/

lemma ind_nonneg (b : Bool) : 0 ≤ ind b := by unfold ind; split_ifs <;> norm_num

lemma ind_le_one (b : Bool) : ind b ≤ 1 := by unfold ind; split_ifs <;> norm_num

lemma ind_sq (b : Bool) : ind b ^ 2 = ind b := by unfold ind; split_ifs <;> norm_num

lemma prob_eq_max_min (K : ℝ) (n : ℕ) :
    prob K n = max 0 (min 1 (K * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) / (n : ℝ))) :=
  rfl

lemma prob_nonneg (K : ℝ) (n : ℕ) : 0 ≤ prob K n :=
  (Set.projIcc (0 : ℝ) (1 : ℝ) zero_le_one _).2.1

lemma prob_le_one (K : ℝ) (n : ℕ) : prob K n ≤ 1 :=
  (Set.projIcc (0 : ℝ) (1 : ℝ) zero_le_one _).2.2

lemma prob_two (K : ℝ) (hK : 0 < K) : prob K 2 = 0 := by
  have hlog2 : Real.log (2 : ℝ) < 1 := by linarith [Real.log_two_lt_d9]
  have hneg : Real.log (Real.log (2 : ℝ)) < 0 :=
    (Real.log_neg_iff (Real.log_pos (by norm_num))).mpr hlog2
  have hmul : K * Real.log (2 : ℝ) * Real.log (Real.log (2 : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hK.le (Real.log_nonneg (by norm_num))) hneg.le
  have hv : K * Real.log (2 : ℝ) * Real.log (Real.log (2 : ℝ)) / (2 : ℝ) ≤ 0 := by
    have : K * Real.log (2 : ℝ) * Real.log (Real.log (2 : ℝ)) / (2 : ℝ) =
        (K * Real.log (2 : ℝ) * Real.log (Real.log (2 : ℝ))) / 2 := rfl
    rw [this]
    linarith
  rw [prob_eq_max_min]
  exact max_eq_left (le_trans (min_le_right _ _) hv)

lemma prob_le_of_three (K : ℝ) (hK : 0 < K) (n : ℕ) (hn : 3 ≤ n) :
    prob K n ≤ K * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) / (n : ℝ) := by
  have h1 : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h3 : (1 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : Real.log 3 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn3
  have h2 : (0 : ℝ) < Real.log (Real.log (n : ℝ)) := Real.log_pos (by linarith)
  have hv : 0 ≤ K * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) / (n : ℝ) := by
    have : K * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) / (n : ℝ) =
        (K * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ) := rfl
    rw [this]
    exact div_nonneg (mul_nonneg (mul_nonneg hK.le h1.le) h2.le) (by positivity)
  rw [prob_eq_max_min, max_eq_right (le_min zero_le_one hv)]
  exact min_le_right _ _

/-! ### The counting function -/

lemma cnt_eq_card (X : ℕ) (ω : ℕ → Bool) :
    cnt X ω = (↑{p ∈ Finset.Icc 1 X | Nat.Prime p ∧ ω p = Bool.true}.card : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  simp only [cnt, pset, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  by_cases hp : Nat.Prime p <;> by_cases hω : ω p = true <;> simp [hp, hω, fl, ind]

lemma cnt_mono {X X' : ℕ} (h : X ≤ X') (ω : ℕ → Bool) : cnt X ω ≤ cnt X' ω := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => ind_nonneg (ω p))
  intro p hp
  simp only [pset, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
  exact ⟨⟨hp.1.1, le_trans hp.1.2 h⟩, hp.2⟩

lemma measurable_ind : Measurable ind := measurable_of_countable ind

lemma measurable_fl (n : ℕ) : Measurable (fl n) := measurable_ind.comp (measurable_pi_apply n)

lemma measurable_cnt (X : ℕ) : Measurable (cnt X) :=
  Finset.measurable_sum _ (fun p _ => measurable_fl p)

/-! ### Measure theory of the product measure -/

lemma integral_fl (K : ℝ) (n : ℕ) :
    ∫ ω, fl n ω ∂(Measure.infinitePi (pmeas K)) = prob K n := by
  have hm : (Measure.infinitePi (pmeas K)).map (Function.eval n) = pmeas K n :=
    Measure.infinitePi_map_eval (pmeas K) n
  have h1 : ∫ ω, fl n ω ∂(Measure.infinitePi (pmeas K)) = ∫ b, ind b ∂(pmeas K n) := by
    rw [← hm]
    exact (integral_map (measurable_pi_apply n).aemeasurable
      measurable_ind.aestronglyMeasurable).symm
  rw [h1]
  unfold pmeas
  rw [integral_bernoulliMeasure]
  simp [ind, prob]

lemma memLp_fl (K : ℝ) (n : ℕ) : MemLp (fl n) 2 (Measure.infinitePi (pmeas K)) := by
  refine MemLp.of_bound (measurable_fl n).aestronglyMeasurable 1 ?_
  filter_upwards with ω
  unfold fl
  rw [Real.norm_of_nonneg (ind_nonneg (ω n))]
  exact ind_le_one (ω n)

lemma memLp_cnt (K : ℝ) (X : ℕ) : MemLp (cnt X) 2 (Measure.infinitePi (pmeas K)) := by
  refine MemLp.of_bound (measurable_cnt X).aestronglyMeasurable ((pset X).card : ℝ) ?_
  filter_upwards with ω
  unfold cnt
  have hnn : 0 ≤ ∑ p ∈ pset X, fl p ω := Finset.sum_nonneg (fun p _ => ind_nonneg (ω p))
  rw [Real.norm_of_nonneg hnn]
  calc (∑ p ∈ pset X, fl p ω) ≤ ∑ _p ∈ pset X, (1 : ℝ) :=
        Finset.sum_le_sum (fun p _ => ind_le_one (ω p))
    _ = ((pset X).card : ℝ) := by simp

lemma integral_cnt (K : ℝ) (X : ℕ) :
    ∫ ω, cnt X ω ∂(Measure.infinitePi (pmeas K)) = ∑ p ∈ pset X, prob K p := by
  unfold cnt
  rw [integral_finsetSum _ (fun p _ => (memLp_fl K p).integrable one_le_two)]
  exact Finset.sum_congr rfl (fun p _ => integral_fl K p)

lemma variance_fl (K : ℝ) (n : ℕ) :
    Var[fl n; Measure.infinitePi (pmeas K)] = prob K n - (prob K n) ^ 2 := by
  rw [variance_eq_sub (memLp_fl K n)]
  have hsq : (fl n) ^ 2 = fl n := by
    ext ω
    exact ind_sq (ω n)
  rw [hsq, integral_fl]

lemma variance_cnt_le (K : ℝ) (X : ℕ) :
    Var[cnt X; Measure.infinitePi (pmeas K)] ≤ ∑ p ∈ pset X, prob K p := by
  have hindep : iIndepFun (fun n ω => ind (ω n)) (Measure.infinitePi (pmeas K)) :=
    iIndepFun_infinitePi (fun _ => measurable_ind)
  have hcov0 : ∀ p q : ℕ, p ≠ q →
      cov[fl p, fl q; Measure.infinitePi (pmeas K)] = 0 := by
    intro p q hpq
    have hmul : ∫ x, (fl p * fl q) x ∂(Measure.infinitePi (pmeas K)) =
        (∫ x, fl p x ∂(Measure.infinitePi (pmeas K))) *
          ∫ x, fl q x ∂(Measure.infinitePi (pmeas K)) :=
      (hindep.indepFun hpq).integral_mul_eq_mul_integral
        (measurable_fl p).aestronglyMeasurable (measurable_fl q).aestronglyMeasurable
    rw [covariance_eq_sub (memLp_fl K p) (memLp_fl K q), hmul]
    ring
  have hdiag : ∀ p ∈ pset X,
      ∑ q ∈ pset X, cov[fl p, fl q; Measure.infinitePi (pmeas K)] =
        Var[fl p; Measure.infinitePi (pmeas K)] := by
    intro p hp
    rw [Finset.sum_eq_single p (fun q _ hqp => hcov0 p q (Ne.symm hqp)) (fun h => absurd hp h),
      covariance_self (measurable_fl p).aemeasurable]
  have hvar : Var[cnt X; Measure.infinitePi (pmeas K)] =
      ∑ p ∈ pset X, Var[fl p; Measure.infinitePi (pmeas K)] := by
    have h := variance_fun_sum' (s := pset X) (X := fl) (fun p _ => memLp_fl K p)
    change Var[fun ω => ∑ p ∈ pset X, fl p ω; Measure.infinitePi (pmeas K)] = _
    rw [h, Finset.sum_congr rfl hdiag]
  rw [hvar]
  refine Finset.sum_le_sum (fun p _ => ?_)
  rw [variance_fl K p]
  linarith [sq_nonneg (prob K p)]

/-! ### The Mertens input -/

lemma pset_eq_primesUpTo (X : ℕ) :
    pset X = ErdosStraus.PrimeEstimates.Mertens.primesUpTo X := by
  ext p
  simp only [pset, Finset.mem_filter, Finset.mem_Icc,
    ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo]
  constructor
  · rintro ⟨⟨_, hpx⟩, hp⟩
    exact ⟨hp, hpx⟩
  · rintro ⟨hp, hpx⟩
    exact ⟨⟨le_trans (by norm_num) hp.two_le, hpx⟩, hp⟩

lemma sum_log_div_le {C : ℝ}
    (hC : ∀ x : ℝ, 2 ≤ x → |ErdosStraus.PrimeEstimates.Mertens.mertensRemainder x| ≤ C)
    (X : ℕ) (hX : 2 ≤ X) :
    (∑ p ∈ pset X, Real.log (p : ℝ) / (p : ℝ)) ≤ Real.log (X : ℝ) + C := by
  have h := hC (X : ℝ) (by exact_mod_cast hX)
  have hfloor : (⌊(X : ℝ)⌋₊ : ℕ) = X := Nat.floor_natCast X
  have h2 : ErdosStraus.PrimeEstimates.Mertens.mertensRemainder (X : ℝ) =
      (∑ p ∈ pset X, Real.log (p : ℝ) / (p : ℝ)) - Real.log (X : ℝ) := by
    unfold ErdosStraus.PrimeEstimates.Mertens.mertensRemainder
      ErdosStraus.PrimeEstimates.Mertens.primeLogReciprocal
    rw [hfloor, pset_eq_primesUpTo]
  rw [h2] at h
  linarith [abs_le.mp h]

lemma prob_le_term (K : ℝ) (hK : 0 < K) (X : ℕ) (hX : 3 ≤ X) (p : ℕ)
    (hp : Nat.Prime p) (hpX : p ≤ X) :
    prob K p ≤ K * Real.log (Real.log (X : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)) := by
  have hlogX : 1 ≤ Real.log (X : ℝ) := by
    have h3 : (1 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
    have hX3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith [Real.log_le_log (by norm_num) hX3]
  have hloglogX : 0 ≤ Real.log (Real.log (X : ℝ)) := Real.log_nonneg hlogX
  rcases Nat.lt_or_ge p 3 with h3 | h3
  · have hp2 : p = 2 := by
      have := hp.two_le
      omega
    subst hp2
    rw [prob_two K hK]
    have : 0 ≤ K * Real.log (Real.log (X : ℝ)) * (Real.log (2 : ℝ) / (2 : ℝ)) := by
      have : K * Real.log (Real.log (X : ℝ)) * (Real.log (2 : ℝ) / (2 : ℝ)) =
          (K * Real.log (Real.log (X : ℝ))) * (Real.log 2 / 2) := rfl
      rw [this]
      exact mul_nonneg (mul_nonneg hK.le hloglogX) (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))
    exact this
  · have hv := prob_le_of_three K hK p h3
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
    have hlogp : Real.log (p : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by linarith) (by exact_mod_cast hpX)
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h3
    have hlogp1 : 1 < Real.log (p : ℝ) := by
      have : (1 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
      linarith [Real.log_le_log (by norm_num) hp3]
    have hloglog : Real.log (Real.log (p : ℝ)) ≤ Real.log (Real.log (X : ℝ)) :=
      Real.log_le_log (by linarith) hlogp
    have hdiv : 0 ≤ Real.log (p : ℝ) / (p : ℝ) :=
      div_nonneg (Real.log_nonneg hp1) (by linarith)
    calc prob K p ≤ K * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) / (p : ℝ) := hv
      _ = K * (Real.log (Real.log (p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ))) := by ring
      _ ≤ K * (Real.log (Real.log (X : ℝ)) * (Real.log (p : ℝ) / (p : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ hK.le
          exact mul_le_mul_of_nonneg_right hloglog hdiv
      _ = K * Real.log (Real.log (X : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)) := by ring

lemma sum_prob_le (K : ℝ) (hK : 0 < K) (C : ℝ)
    (hM : ∀ x : ℝ, 2 ≤ x → |ErdosStraus.PrimeEstimates.Mertens.mertensRemainder x| ≤ C)
    (X : ℕ) (hX : 3 ≤ X) :
    (∑ p ∈ pset X, prob K p) ≤
      K * Real.log (Real.log (X : ℝ)) * (Real.log (X : ℝ) + C) := by
  have hlogX : 1 ≤ Real.log (X : ℝ) := by
    have h3 : (1 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
    have hX3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith [Real.log_le_log (by norm_num) hX3]
  have hloglogX : 0 ≤ Real.log (Real.log (X : ℝ)) := Real.log_nonneg hlogX
  calc (∑ p ∈ pset X, prob K p)
      ≤ ∑ p ∈ pset X, K * Real.log (Real.log (X : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)) := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hp' := Finset.mem_filter.mp hp
        have hp'' := Finset.mem_Icc.mp hp'.1
        exact prob_le_term K hK X hX p hp'.2 hp''.2
    _ = K * Real.log (Real.log (X : ℝ)) * ∑ p ∈ pset X, Real.log (p : ℝ) / (p : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ K * Real.log (Real.log (X : ℝ)) * (Real.log (X : ℝ) + C) := by
        refine mul_le_mul_of_nonneg_left (sum_log_div_le hM X (by omega)) ?_
        exact mul_nonneg hK.le hloglogX

/-! ### The scales -/

lemma Y_mono : Monotone Y := fun a b hab =>
  Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.pow_le_pow_right (n := 2) (by norm_num) hab)

lemma Y_gt_self (k : ℕ) : k < Y k := by
  have h1 : k < 2 ^ k := Nat.lt_two_pow_self
  have h2 : 2 ^ k < 2 ^ (2 ^ k) := Nat.pow_lt_pow_right (by norm_num) h1
  exact lt_trans h1 h2

lemma Y_ge_three {k : ℕ} (hk : 1 ≤ k) : 3 ≤ Y k := by
  have h1 : (2 : ℕ) ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) hk
  have h2 : (2 : ℕ) ^ (2 : ℕ) ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (n := 2) (by norm_num) h1
  exact le_trans (by norm_num) h2

lemma logY (k : ℕ) : Real.log ((Y k : ℕ) : ℝ) = (2 : ℝ) ^ k * Real.log 2 := by
  have h1 : ((Y k : ℕ) : ℝ) = (2 : ℝ) ^ (2 ^ k) := by simp [Y]
  rw [h1, Real.log_pow]
  push_cast
  ring

lemma log_half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]

lemma u_ge_four {k : ℕ} (hk : 3 ≤ k) : 4 ≤ Real.log ((Y k : ℕ) : ℝ) := by
  rw [logY]
  have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ k := by
    have h : (8 : ℕ) ≤ 2 ^ k := Nat.pow_le_pow_right (n := 2) (by norm_num) hk
    exact_mod_cast h
  calc (4 : ℝ) = 8 * (1 / 2) := by norm_num
    _ ≤ (2 : ℝ) ^ k * Real.log 2 := mul_le_mul hpow log_half_le_log_two (by norm_num) (by positivity)

lemma one_le_log_u {k : ℕ} (hk : 3 ≤ k) : 1 ≤ Real.log (Real.log ((Y k : ℕ) : ℝ)) := by
  have h4 : 4 ≤ Real.log ((Y k : ℕ) : ℝ) := u_ge_four hk
  have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
    rw [Real.log_four_eq]
    linarith [Real.log_two_gt_d9]
  have h : Real.log 4 ≤ Real.log (Real.log ((Y k : ℕ) : ℝ)) :=
    Real.log_le_log (by norm_num) h4
  linarith

lemma Lfun_ge {k : ℕ} (hk : 3 ≤ k) : (2 : ℝ) ^ k / 2 ≤ Lfun (Y k) := by
  have hu : (2 : ℝ) ^ k / 2 ≤ Real.log ((Y k : ℕ) : ℝ) := by
    rw [logY]
    have : (2 : ℝ) ^ k / 2 = (2 : ℝ) ^ k * (1 / 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left log_half_le_log_two (by positivity)
  have h1 : 1 ≤ Real.log (Real.log ((Y k : ℕ) : ℝ)) := one_le_log_u hk
  have hpos : 0 ≤ Real.log ((Y k : ℕ) : ℝ) := by linarith [u_ge_four hk]
  calc (2 : ℝ) ^ k / 2 ≤ Real.log ((Y k : ℕ) : ℝ) * 1 := by rw [mul_one]; exact hu
    _ ≤ Real.log ((Y k : ℕ) : ℝ) * Real.log (Real.log ((Y k : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 hpos
    _ = Lfun (Y k) := rfl

lemma Lfun_Y_succ {k : ℕ} (hk : 3 ≤ k) : Lfun (Y (k + 1)) ≤ 3 * Lfun (Y k) := by
  have hsucc : Real.log ((Y (k + 1) : ℕ) : ℝ) = 2 * Real.log ((Y k : ℕ) : ℝ) := by
    rw [logY, logY]; ring
  have hu4 : 4 ≤ Real.log ((Y k : ℕ) : ℝ) := u_ge_four hk
  have hupos : 0 < Real.log ((Y k : ℕ) : ℝ) := by linarith
  have hlog2u : Real.log (2 * Real.log ((Y k : ℕ) : ℝ)) =
      Real.log 2 + Real.log (Real.log ((Y k : ℕ) : ℝ)) :=
    Real.log_mul (by norm_num) hupos.ne'
  have h4 : Real.log 4 ≤ Real.log (Real.log ((Y k : ℕ) : ℝ)) :=
    Real.log_le_log (by norm_num) hu4
  have h2log2 : 2 * Real.log 2 ≤ Real.log (Real.log ((Y k : ℕ) : ℝ)) := by
    rw [← Real.log_four_eq]; exact h4
  have hL : Lfun (Y (k + 1)) =
      2 * Real.log ((Y k : ℕ) : ℝ) * Real.log (2 * Real.log ((Y k : ℕ) : ℝ)) := by
    unfold Lfun
    rw [hsucc]
  rw [hL, hlog2u]
  have hexpand : 2 * Real.log ((Y k : ℕ) : ℝ) *
      (Real.log 2 + Real.log (Real.log ((Y k : ℕ) : ℝ))) =
      2 * Lfun (Y k) + 2 * Real.log 2 * Real.log ((Y k : ℕ) : ℝ) := by
    unfold Lfun; ring
  rw [hexpand]
  have hkey : 2 * Real.log 2 * Real.log ((Y k : ℕ) : ℝ) ≤ Lfun (Y k) := by
    unfold Lfun
    calc 2 * Real.log 2 * Real.log ((Y k : ℕ) : ℝ)
        = Real.log ((Y k : ℕ) : ℝ) * (2 * Real.log 2) := by ring
      _ ≤ Real.log ((Y k : ℕ) : ℝ) * Real.log (Real.log ((Y k : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left h2log2 (by linarith)
  linarith

lemma Lfun_mono {a b : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) : Lfun a ≤ Lfun b := by
  have hla : 1 ≤ Real.log (a : ℝ) := by
    have h3 : (1 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
    have ha3 : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith [Real.log_le_log (by norm_num) ha3]
  have hlb : 1 ≤ Real.log (b : ℝ) := by
    have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    linarith [Real.log_le_log (by positivity) hab']
  have h1 : Real.log (a : ℝ) ≤ Real.log (b : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hab)
  have h2 : Real.log (Real.log (a : ℝ)) ≤ Real.log (Real.log (b : ℝ)) :=
    Real.log_le_log (by positivity) h1
  have h3 : 0 ≤ Real.log (Real.log (a : ℝ)) := Real.log_nonneg hla
  calc Lfun a = Real.log (a : ℝ) * Real.log (Real.log (a : ℝ)) := rfl
    _ ≤ Real.log (b : ℝ) * Real.log (Real.log (a : ℝ)) := mul_le_mul_of_nonneg_right h1 h3
    _ ≤ Real.log (b : ℝ) * Real.log (Real.log (b : ℝ)) :=
      mul_le_mul_of_nonneg_left h2 (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b)))
    _ = Lfun b := rfl

lemma exists_level {k0 x6 : ℕ} (hx6 : Y k0 ≤ x6) :
    ∃ k, k0 ≤ k ∧ Y k ≤ x6 ∧ x6 < Y (k + 1) := by
  have hex : ∃ k, x6 < Y k := ⟨x6, Y_gt_self x6⟩
  let k := Nat.find hex
  have hk : x6 < Y k := Nat.find_spec hex
  have hmin : ∀ j < k, ¬ (x6 < Y j) := fun j hj => Nat.find_min hex hj
  have hk0 : k0 < k := by
    by_contra hle
    have hle' : k ≤ k0 := le_of_not_gt hle
    have : Y k ≤ Y k0 := Y_mono hle' 
    omega
  refine ⟨k - 1, by omega, ?_, ?_⟩
  · have := hmin (k - 1) (by omega)
    omega
  · have hk1 : k - 1 + 1 = k := by omega
    rw [hk1]
    exact hk

end Conjectures.Cuts.Task24217a10f3a81339c35d7d37_aux

open Conjectures.Cuts.Task24217a10f3a81339c35d7d37_aux

theorem Conjectures.Cuts.Task24217a10f3a81339c35d7d37 :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ᵐ (x3 : ℕ → Bool) ∂MeasureTheory.Measure.infinitePi fun (x3 : ℕ) => ProbabilityTheory.bernoulliMeasure Bool.true Bool.false (Set.projIcc (0 : ℝ) (1 : ℝ) zero_le_one (x1 * Real.log ↑x3 * Real.log (Real.log ↑x3) / ↑x3)), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → ↑{x8 ∈ Finset.Icc (1 : ℕ) x6 | Nat.Prime x8 ∧ x3 x8 = Bool.true}.card ≤ x4 * Real.log ↑x6 * Real.log (Real.log ↑x6) := by
  intro K hK
  obtain ⟨C, hCpos, hC⟩ := ErdosStraus.PrimeEstimates.Mertens.mertensRemainder_bound
  let k1 : ℕ := max 3 (Nat.ceil (2 * C) + 1)
  have hk1 : 3 ≤ k1 := le_max_left _ _
  have hk1C : 2 * C ≤ (k1 : ℝ) := by
    have h1 : Nat.ceil (2 * C) + 1 ≤ k1 := le_max_right _ _
    have h2 : (2 * C) ≤ ((Nat.ceil (2 * C) : ℕ) : ℝ) := Nat.le_ceil _
    have h3 : (((Nat.ceil (2 * C) : ℕ) : ℝ) + 1) ≤ (k1 : ℝ) := by exact_mod_cast h1
    linarith
  change ∀ᵐ ω ∂(Measure.infinitePi (pmeas K)), _
  -- Chebyshev on the scales
  have hcheb : ∀ k : ℕ, k1 ≤ k →
      (Measure.infinitePi (pmeas K)) {ω | 4 * K * Lfun (Y k) ≤ cnt (Y k) ω} ≤
        ENNReal.ofReal ((1 / K) * (1 / 2) ^ k) := by
    intro k hk
    have hk3 : 3 ≤ k := le_trans hk1 hk
    have hY3 : 3 ≤ Y k := Y_ge_three (by omega)
    have hLpos : 0 < Lfun (Y k) := by
      have := Lfun_ge hk3
      linarith [show (0 : ℝ) < (2 : ℝ) ^ k / 2 by positivity]
    have hC_le : C ≤ Real.log ((Y k : ℕ) : ℝ) := by
      rw [logY]
      have hpow : (k1 : ℝ) ≤ (2 : ℝ) ^ k := by
        have h1 : (k1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have h2 : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
        exact le_trans h1 h2
      have h4 : 2 * C ≤ (2 : ℝ) ^ k := le_trans hk1C hpow
      calc C ≤ (2 : ℝ) ^ k / 2 := by linarith
        _ = (2 : ℝ) ^ k * (1 / 2) := by ring
        _ ≤ (2 : ℝ) ^ k * Real.log 2 := mul_le_mul_of_nonneg_left log_half_le_log_two (by positivity)
    have hloglog : 0 ≤ Real.log (Real.log ((Y k : ℕ) : ℝ)) :=
      Real.log_nonneg (by linarith [u_ge_four hk3])
    have hsum2 : (∑ p ∈ pset (Y k), prob K p) ≤ 2 * K * Lfun (Y k) := by
      calc (∑ p ∈ pset (Y k), prob K p)
          ≤ K * Real.log (Real.log ((Y k : ℕ) : ℝ)) *
              (Real.log ((Y k : ℕ) : ℝ) + C) := sum_prob_le K hK C hC (Y k) hY3
        _ ≤ K * Real.log (Real.log ((Y k : ℕ) : ℝ)) *
              (Real.log ((Y k : ℕ) : ℝ) + Real.log ((Y k : ℕ) : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK.le hloglog)
            linarith
        _ = 2 * K * Lfun (Y k) := by unfold Lfun; ring
    have hE : (∫ ω, cnt (Y k) ω ∂(Measure.infinitePi (pmeas K))) ≤ 2 * K * Lfun (Y k) := by
      rw [integral_cnt]
      exact hsum2
    have hVar : Var[cnt (Y k); Measure.infinitePi (pmeas K)] ≤ 2 * K * Lfun (Y k) :=
      le_trans (variance_cnt_le K (Y k)) hsum2
    have hc : 0 < 2 * K * Lfun (Y k) := by positivity
    have hsub : {ω | 4 * K * Lfun (Y k) ≤ cnt (Y k) ω} ⊆
        {ω | 2 * K * Lfun (Y k) ≤
          |cnt (Y k) ω - ∫ ω', cnt (Y k) ω' ∂(Measure.infinitePi (pmeas K))|} := by
      intro ω hω
      change 4 * K * Lfun (Y k) ≤ cnt (Y k) ω at hω
      change 2 * K * Lfun (Y k) ≤ |cnt (Y k) ω - ∫ ω', cnt (Y k) ω' ∂(Measure.infinitePi (pmeas K))|
      have h1 : 2 * K * Lfun (Y k) ≤
          cnt (Y k) ω - ∫ ω', cnt (Y k) ω' ∂(Measure.infinitePi (pmeas K)) := by
        linarith [hE]
      rw [abs_of_pos (by linarith)]
      exact h1
    calc (Measure.infinitePi (pmeas K)) {ω | 4 * K * Lfun (Y k) ≤ cnt (Y k) ω}
        ≤ (Measure.infinitePi (pmeas K))
            {ω | 2 * K * Lfun (Y k) ≤
              |cnt (Y k) ω - ∫ ω', cnt (Y k) ω' ∂(Measure.infinitePi (pmeas K))|} :=
          measure_mono hsub
      _ ≤ ENNReal.ofReal
            (Var[cnt (Y k); Measure.infinitePi (pmeas K)] / (2 * K * Lfun (Y k)) ^ 2) :=
          meas_ge_le_variance_div_sq (memLp_cnt K (Y k)) hc
      _ ≤ ENNReal.ofReal ((1 / K) * (1 / 2) ^ k) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hstep : Var[cnt (Y k); Measure.infinitePi (pmeas K)] /
              (2 * K * Lfun (Y k)) ^ 2 ≤ 1 / (2 * K * Lfun (Y k)) := by
            rw [div_le_iff₀ (by positivity)]
            calc Var[cnt (Y k); Measure.infinitePi (pmeas K)] ≤ 2 * K * Lfun (Y k) := hVar
              _ = 1 / (2 * K * Lfun (Y k)) * (2 * K * Lfun (Y k)) ^ 2 := by
                  field_simp
          have hstep2 : 1 / (2 * K * Lfun (Y k)) ≤ (1 / K) * (1 / 2) ^ k := by
            have hL : (2 : ℝ) ^ k / 2 ≤ Lfun (Y k) := Lfun_ge hk3
            have h2L : (2 : ℝ) ^ k ≤ 2 * Lfun (Y k) := by linarith
            calc 1 / (2 * K * Lfun (Y k)) = (1 / K) * (1 / (2 * Lfun (Y k))) := by ring
              _ ≤ (1 / K) * (1 / (2 : ℝ) ^ k) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  exact (one_div_le_one_div (by positivity) (by positivity)).mpr h2L
              _ = (1 / K) * (1 / 2) ^ k := by rw [← one_div_pow]
          exact le_trans hstep hstep2
  -- Borel-Cantelli
  let s : ℕ → Set (ℕ → Bool) := fun k =>
    if k1 ≤ k then {ω | 4 * K * Lfun (Y k) ≤ cnt (Y k) ω} else ∅
  have hle : ∀ k, (Measure.infinitePi (pmeas K)) (s k) ≤
      ENNReal.ofReal ((1 / K) * (1 / 2) ^ k) := by
    intro k
    by_cases hk : k1 ≤ k
    · simp only [s, hk, ↓reduceIte]
      exact hcheb k hk
    · simp only [s, hk, ↓reduceIte, measure_empty]
      exact zero_le
  have hsummable : Summable (fun k : ℕ => (1 / K : ℝ) * (1 / 2) ^ k) :=
    (summable_geometric_of_lt_one (r := (1 : ℝ) / 2) (by norm_num) (by norm_num)).mul_left (1 / K)
  have hsum : ∑' k, (Measure.infinitePi (pmeas K)) (s k) ≠ ⊤ := by
    have h1 : ∑' k, (Measure.infinitePi (pmeas K)) (s k) ≤
        ∑' k, ENNReal.ofReal ((1 / K) * (1 / 2) ^ k) := tsum_le_tsum hle
    have h2 : ∑' k, ENNReal.ofReal ((1 / K) * (1 / 2) ^ k) < ∞ :=
      Summable.tsum_ofReal_lt_top hsummable
    exact (lt_of_le_of_lt h1 h2).ne
  have hbc : (Measure.infinitePi (pmeas K)) (Filter.limsup s Filter.atTop) = 0 :=
    measure_limsup_atTop_eq_zero hsum
  rw [ae_iff]
  refine measure_mono_null ?_ hbc
  intro ω hω
  have hω' := hω
  by_contra hlim
  have hgood : ∃ N, ∀ k ≥ N, ω ∉ s k := by
    rw [← Filter.eventually_atTop, ← Filter.not_frequently,
      ← Filter.mem_limsup_iff_frequently_mem]
    exact hlim
  obtain ⟨N, hN⟩ := hgood
  let k0 : ℕ := max N k1
  have hEv : ∀ k, k0 ≤ k → ω ∉ {ω | 4 * K * Lfun (Y k) ≤ cnt (Y k) ω} := by
    intro k hk
    have h1 := hN k (le_trans (le_max_left N k1) hk)
    have hk1' : k1 ≤ k := le_trans (le_max_right N k1) hk
    simpa only [s, hk1', ↓reduceIte] using h1
  refine hω' ⟨12 * K, by positivity, Y k0, fun x6 hx6 => ?_⟩
  obtain ⟨k, hkk0, hYk, hYk1⟩ := exists_level hx6
  have hk3 : 3 ≤ k := le_trans hk1 (le_trans (le_max_right N k1) hkk0)
  have hgood' : cnt (Y (k + 1)) ω < 4 * K * Lfun (Y (k + 1)) := by
    have h := hEv (k + 1) (by omega)
    change ¬ (4 * K * Lfun (Y (k + 1)) ≤ cnt (Y (k + 1)) ω) at h
    exact lt_of_not_ge h
  calc (↑{x8 ∈ Finset.Icc 1 x6 | Nat.Prime x8 ∧ ω x8 = Bool.true}.card : ℝ)
      = cnt x6 ω := (cnt_eq_card x6 ω).symm
    _ ≤ cnt (Y (k + 1)) ω := cnt_mono (le_of_lt hYk1) ω
    _ ≤ 4 * K * Lfun (Y (k + 1)) := le_of_lt hgood'
    _ ≤ 4 * K * (3 * Lfun (Y k)) :=
        mul_le_mul_of_nonneg_left (Lfun_Y_succ hk3) (by positivity)
    _ = 12 * K * Lfun (Y k) := by ring
    _ ≤ 12 * K * Lfun x6 :=
        mul_le_mul_of_nonneg_left (Lfun_mono (Y_ge_three (by omega)) hYk) (by positivity)
    _ = 12 * K * Real.log (x6 : ℝ) * Real.log (Real.log (x6 : ℝ)) := by unfold Lfun; ring
