import Goldbach.Linnik4Defs
import Goldbach.DigitsRamanujan
import Goldbach.DigitsSieveAuxKernel
import Goldbach.DigitsSieveAuxSep
import Goldbach.HeathBrownAuxDivisors
import Goldbach.LinnikMassAuxBasic

/-!
# K4 module 4X, part 1: the change of the model cutoff (`lk4_model_gap`)

Plan §2.8(f). With `R₁ = Q₀ X ≤ R₂ = Q₂ X` and `N = Y X`:

* `M(α) = ∑_{R₁ < q ≤ R₂} μ(q)/φ(q) ∑*_{b mod q} ∑_{m ≤ N} e(m (α + b/q))`
  (Ramanujan expansion `dg_model_ramanujan_of` and Kluyver's formula `dg_kluyver_of`);
* each inner sum is at most `N · env N (α + b/q)` (`DigitsSieve.norm_dirichlet_le`);
* the reduced fractions with `q ≤ R₂` are `1/R₂²`-separated (`DigitsSieve.farey_sep`), so for
  `R₂² ≤ N` the envelopes add up to at most `3 + log R₂²` (`DigitsSieve.farey_count`);
* `1/φ(q) ≤ d(q)/q ≤ C_k q^(1/k - 1)` (`q ≤ d(q) φ(q)` and `card_divisors_pow_le`), and
  `q > R₁` gives `q ≥ x^(1/3)`.

Hence `|M| ≤ 6 C_k L · x^(2/3 + 1/(3k)) ≤ x^(2/3 + ε)` for `k > 1/ε`.
-/

namespace Goldbach

open Finset Filter
open scoped Classical

noncomputable section

open Linnik Linnik4

namespace Linnik4Model

/-- `μ(q)/φ(q)` as a real number. -/
def cq (q : ℕ) : ℝ := ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)

lemma modelR_sub (R₁ R₂ m : ℕ) (h : R₁ ≤ R₂) :
    modelR R₂ m - modelR R₁ m =
      ∑ q ∈ (Icc 1 R₂).filter (fun q => ¬ q ≤ R₁), cq q * ModelCount.ram q m := by
  rw [dg_model_ramanujan_of R₂ m, dg_model_ramanujan_of R₁ m,
    ← sum_filter_add_sum_filter_not (Icc 1 R₂) (fun q => q ≤ R₁)]
  have hs : (Icc 1 R₂).filter (fun q => q ≤ R₁) = Icc 1 R₁ := by
    ext q
    simp only [mem_filter, mem_Icc]
    omega
  rw [hs]
  simp only [cq]
  ring

/-- The difference of the two model sums as a sum over the reduced fractions `b/q`,
`R₁ < q ≤ R₂`. -/
lemma expSum_model_sub (R₁ R₂ N : ℕ) (h : R₁ ≤ R₂) (α : ℝ) :
    expSum (model R₂) N α - expSum (model R₁) N α =
      ∑ q ∈ (Icc 1 R₂).filter (fun q => ¬ q ≤ R₁), (cq q : ℂ) *
        ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
          ∑ m ∈ Icc 1 N, e ((m : ℝ) * (α + (b : ℝ) / q)) := by
  unfold expSum
  rw [← sum_sub_distrib]
  have h1 : ∀ m ∈ Icc 1 N, model R₂ m * e (m * α) - model R₁ m * e (m * α) =
      ∑ q ∈ (Icc 1 R₂).filter (fun q => ¬ q ≤ R₁), (cq q : ℂ) *
        ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q), e ((m : ℝ) * (α + (b : ℝ) / q)) := by
    intro m _
    rw [← sub_mul]
    have hm : model R₂ m - model R₁ m = ((modelR R₂ m - modelR R₁ m : ℝ) : ℂ) := by
      simp [model]
    rw [hm, modelR_sub R₁ R₂ m h, Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun q hq => ?_
    have hq0 : 0 < q := (mem_Icc.mp (mem_filter.mp hq).1).1
    rw [Complex.ofReal_mul, dg_kluyver_of q m hq0, mul_assoc, sum_mul]
    congr 1
    refine sum_congr rfl fun b _ => ?_
    rw [← Fourier.e_add]
    congr 1
    ring
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← mul_sum, sum_comm]

private lemma sum_Icc_one' (f : ℕ → ℂ) (l : ℕ) :
    ∑ ν ∈ Icc 1 l, f ν = ∑ k ∈ range l, f (k + 1) := by
  induction l with
  | zero => simp
  | succ l ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

/-- `‖∑_{1 ≤ m ≤ N} e(m β)‖ ≤ N · env N β`. -/
lemma norm_sum_Icc_e_le (N : ℕ) (hN : 0 < N) (β : ℝ) :
    ‖∑ m ∈ Icc 1 N, e ((m : ℝ) * β)‖ ≤ (N : ℝ) * DigitsSieve.env N β := by
  have h : ∑ m ∈ Icc 1 N, e ((m : ℝ) * β) = e β * ∑ a ∈ range N, e ((a : ℝ) * β) := by
    rw [sum_Icc_one' (fun m => e ((m : ℝ) * β)), mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [← Fourier.e_add]
    congr 1
    push_cast
    ring
  rw [h, norm_mul, ModelMajor.norm_e, one_mul]
  exact DigitsSieve.norm_dirichlet_le N hN β

/-- The envelopes around the reduced fractions of denominator `≤ R` add up to at most
`3 + log R²` when `R² ≤ N`. -/
lemma farey_sum (R N : ℕ) (hR : 1 ≤ R) (hRN : R ^ 2 ≤ N) (α : ℝ) :
    ∑ q ∈ Icc 1 R, ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
      DigitsSieve.env N (α + (b : ℝ) / q) ≤ 3 + Real.log ((R ^ 2 : ℕ) : ℝ) := by
  set s : Finset (ℕ × ℕ) := ((Icc 1 R) ×ˢ (range R)).filter
    (fun p => p.2 < p.1 ∧ Nat.Coprime p.2 p.1) with hs
  have hmem : ∀ p : ℕ × ℕ, p ∈ s ↔
      p.1 ∈ Icc 1 R ∧ p.2 ∈ (range p.1).filter (fun b => Nat.Coprime b p.1) := by
    intro p
    simp only [hs, mem_filter, mem_product, mem_Icc, mem_range]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, _⟩, h4, h5⟩
      exact ⟨⟨h1, h2⟩, h4, h5⟩
    · rintro ⟨⟨h1, h2⟩, h4, h5⟩
      exact ⟨⟨⟨h1, h2⟩, by omega⟩, h4, h5⟩
  rw [← sum_finset_product s _ _ hmem (f := fun p => DigitsSieve.env N (α + (p.2 : ℝ) / p.1))]
  have hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ n : ℤ,
      (1 : ℝ) / ((R ^ 2 : ℕ) : ℝ) ≤ |(i.2 : ℝ) / i.1 - (j.2 : ℝ) / j.1 - n| := by
    intro i hi j hj hij n
    obtain ⟨hi1, hi2⟩ := (hmem i).mp hi
    obtain ⟨hj1, hj2⟩ := (hmem j).mp hj
    obtain ⟨hi1a, hi1b⟩ := mem_Icc.mp hi1
    obtain ⟨hj1a, hj1b⟩ := mem_Icc.mp hj1
    obtain ⟨hi2a, hi2b⟩ := mem_filter.mp hi2
    obtain ⟨hj2a, hj2b⟩ := mem_filter.mp hj2
    refine DigitsSieve.farey_sep R i.1 i.2 j.1 j.2 hi1a hi1b (mem_range.mp hi2a) hi2b
      hj1a hj1b (mem_range.mp hj2a) hj2b ?_ n
    rwa [Prod.mk.eta, Prod.mk.eta]
  have hc := DigitsSieve.farey_count s (fun p => (p.2 : ℝ) / p.1) (R ^ 2)
    (Nat.one_le_pow _ _ hR) hsep (-α) N (by exact_mod_cast hRN)
  refine le_trans (le_of_eq (sum_congr rfl fun p _ => ?_)) hc
  congr 1
  ring

/-- `q ≤ d(q) φ(q)`. -/
lemma le_card_divisors_mul_totient (q : ℕ) (hq : 0 < q) :
    q ≤ q.divisors.card * q.totient := by
  have key := Nat.totient_mul_prod_primeFactors q
  have hP : 0 < ∏ p ∈ q.primeFactors, (p - 1) := prod_pos fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have h2 : ∏ p ∈ q.primeFactors, p ≤
      2 ^ q.primeFactors.card * ∏ p ∈ q.primeFactors, (p - 1) := by
    rw [← prod_const, ← prod_mul_distrib]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => by
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      omega
  have h3 : 2 ^ q.primeFactors.card ≤ q.divisors.card := by
    rw [Nat.card_divisors hq.ne', ← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => by
      have : q.factorization p ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]
        exact hp
      omega
  have h4 : q * ∏ p ∈ q.primeFactors, (p - 1) ≤
      (q.divisors.card * q.totient) * ∏ p ∈ q.primeFactors, (p - 1) := by
    rw [← key]
    calc q.totient * ∏ p ∈ q.primeFactors, p
        ≤ q.totient * (2 ^ q.primeFactors.card * ∏ p ∈ q.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ h2
      _ ≤ q.totient * (q.divisors.card * ∏ p ∈ q.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right h4 hP

/-- `1/φ(q) ≤ C_k q^(1/k - 1)`. -/
lemma inv_totient_le (k : ℕ) (hk : 0 < k) : ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q →
    1 / (q.totient : ℝ) ≤ C * (q : ℝ) ^ ((1 : ℝ) / k - 1) := by
  obtain ⟨C, hC, hd⟩ := card_divisors_pow_le k
  refine ⟨C ^ ((1 : ℝ) / k), Real.rpow_pos_of_pos hC _, fun q hq => ?_⟩
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hdiv : (q.divisors.card : ℝ) ≤ (C * q) ^ ((1 : ℝ) / k) := by
    have h1 := hd q hq.ne'
    calc (q.divisors.card : ℝ) = ((q.divisors.card : ℝ) ^ k) ^ ((k : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by positivity) hk.ne').symm
      _ ≤ (C * q) ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = _ := by rw [one_div]
  have hle : (q : ℝ) ≤ q.divisors.card * q.totient := by
    exact_mod_cast le_card_divisors_mul_totient q hq
  have h2 : 1 / (q.totient : ℝ) ≤ q.divisors.card / q := by
    rw [div_le_div_iff₀ hφ hq']
    linarith
  calc 1 / (q.totient : ℝ) ≤ q.divisors.card / q := h2
    _ ≤ (C * q) ^ ((1 : ℝ) / k) / q := div_le_div_of_nonneg_right hdiv hq'.le
    _ = C ^ ((1 : ℝ) / k) * (q : ℝ) ^ ((1 : ℝ) / k - 1) := by
      rw [Real.mul_rpow hC.le hq'.le, Real.rpow_sub hq', Real.rpow_one]
      ring

/-- The pointwise bound of the model gap at fixed cutoffs. -/
lemma gap_pointwise (R₁ R₂ N : ℕ) (hR : R₁ ≤ R₂) (hR2 : 1 ≤ R₂) (hRN : R₂ ^ 2 ≤ N)
    (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ q, R₁ < q → q ≤ R₂ → |cq q| ≤ B) (α : ℝ) :
    ‖expSum (model R₂) N α - expSum (model R₁) N α‖ ≤
      B * N * (3 + Real.log ((R₂ ^ 2 : ℕ) : ℝ)) := by
  have hN : 0 < N := lt_of_lt_of_le (Nat.one_le_pow _ _ hR2) hRN
  rw [expSum_model_sub R₁ R₂ N hR α]
  have step1 : ‖∑ q ∈ (Icc 1 R₂).filter (fun q => ¬ q ≤ R₁), (cq q : ℂ) *
        ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
          ∑ m ∈ Icc 1 N, e ((m : ℝ) * (α + (b : ℝ) / q))‖ ≤
      ∑ q ∈ (Icc 1 R₂).filter (fun q => ¬ q ≤ R₁), B *
        ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
          (N : ℝ) * DigitsSieve.env N (α + (b : ℝ) / q) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
    have hq' := mem_filter.mp hq
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hB q (by omega) (mem_Icc.mp hq'.1).2)
      ((norm_sum_le _ _).trans (sum_le_sum fun b _ => norm_sum_Icc_e_le N hN _))
      (norm_nonneg _) hB0
  have step2 : ∑ q ∈ (Icc 1 R₂).filter (fun q => ¬ q ≤ R₁), B *
        ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
          (N : ℝ) * DigitsSieve.env N (α + (b : ℝ) / q) ≤
      ∑ q ∈ Icc 1 R₂, B *
        ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
          (N : ℝ) * DigitsSieve.env N (α + (b : ℝ) / q) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q _ _ =>
      mul_nonneg hB0 (sum_nonneg fun b _ =>
        mul_nonneg (Nat.cast_nonneg _) (DigitsSieve.env_nonneg _ _))
  have step3 : ∑ q ∈ Icc 1 R₂, B *
        ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
          (N : ℝ) * DigitsSieve.env N (α + (b : ℝ) / q) =
      B * N * ∑ q ∈ Icc 1 R₂, ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
          DigitsSieve.env N (α + (b : ℝ) / q) := by
    rw [mul_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [← mul_sum]
    ring
  refine step1.trans (step2.trans (le_of_eq step3 |>.trans ?_))
  exact mul_le_mul_of_nonneg_left (farey_sum R₂ N hR2 hRN α) (by positivity)

end Linnik4Model

open Linnik4Model

/-- **4X · the change of the model cutoff.** `sup_α |S_{g₂} - S_g| ≤ x^(2/3 + ε)`. -/
theorem lk4_model_gap_of : lk4_model_gap := by
  intro ε hε
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 1 / ε < k := exists_nat_gt (1 / ε)
  have hk0' : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk0 : 0 < k := by exact_mod_cast hk0'
  have hkε : (1 : ℝ) / k < ε := by
    rw [div_lt_iff₀ hk0']
    rw [div_lt_iff₀ hε] at hk
    linarith
  obtain ⟨C, hC, hφ⟩ := inv_totient_le k hk0
  have hev := LinnikMass.eventually_log_le (8 * C) (ε / 2) 1 (by positivity)
  filter_upwards [hev, eventually_ge_atTop 1] with X hX hX1 α
  have hx1 : (1 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX1
  have hx0 : (0 : ℝ) < x X := lt_of_lt_of_le one_pos hx1
  have hβ : (1 / 3 : ℝ) ≤ beta4 := by norm_num [beta4]
  have hR : Q₀ X ≤ Q₂ X :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 hβ)
  have hR2 : 1 ≤ Q₂ X := by
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact Real.one_le_rpow hx1 (by norm_num [beta4])
  have hQ2le : (Q₂ X : ℝ) ≤ x X ^ beta4 := Nat.floor_le (by positivity)
  have hRN : Q₂ X ^ 2 ≤ Y X := by
    have h1 : ((Q₂ X : ℝ)) ^ 2 ≤ (x X ^ beta4) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hQ2le 2
    have h2 : (x X ^ beta4) ^ 2 ≤ x X := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      calc x X ^ (beta4 * ((2 : ℕ) : ℝ)) ≤ x X ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [beta4])
        _ = x X := Real.rpow_one _
    have h3 : ((Q₂ X ^ 2 : ℕ) : ℝ) ≤ ((Y X : ℕ) : ℝ) := by
      push_cast
      unfold Y
      push_cast
      have : x X = (X : ℝ) := rfl
      linarith
    exact_mod_cast h3
  set z : ℝ := (1 : ℝ) / k - 1 with hz
  have hz0 : z ≤ 0 := by
    have : (1 : ℝ) / k ≤ 1 := by
      rw [div_le_one hk0']
      exact_mod_cast hk0
    linarith
  set B : ℝ := C * (x X ^ (1 / 3 : ℝ)) ^ z with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hB : ∀ q, Q₀ X < q → q ≤ Q₂ X → |cq q| ≤ B := by
    intro q hq _
    have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hq
    have hφpos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
    have hμ : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by
      rw [← Int.cast_abs]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hxq : x X ^ (1 / 3 : ℝ) ≤ q :=
      ((Nat.floor_lt (by positivity)).mp hq).le
    calc |cq q| = |((ArithmeticFunction.moebius q : ℤ) : ℝ)| / (q.totient : ℝ) := by
          rw [cq, abs_div, abs_of_pos hφpos]
      _ ≤ 1 / (q.totient : ℝ) := div_le_div_of_nonneg_right hμ hφpos.le
      _ ≤ C * (q : ℝ) ^ z := hφ q hq0
      _ ≤ B := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) hxq hz0) hC.le
  have hgap := gap_pointwise (Q₀ X) (Q₂ X) (Y X) hR hR2 hRN B hB0 hB α
  -- the logarithm
  have hYx : ((Y X : ℕ) : ℝ) = 2 * x X := by unfold Y; push_cast; rfl
  have hlog0 : 0 ≤ Real.log (2 * x X) := Real.log_nonneg (by linarith)
  have hlogR : Real.log ((Q₂ X ^ 2 : ℕ) : ℝ) ≤ Real.log (2 * x X) := by
    rw [← hYx]
    exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (by positivity))
      (by exact_mod_cast hRN)
  have hT : 3 + Real.log ((Q₂ X ^ 2 : ℕ) : ℝ) ≤ 3 * L X := by
    unfold L
    linarith
  -- the power of x
  have hP : (x X ^ (1 / 3 : ℝ)) ^ z * x X ≤ x X ^ (2 / 3 + ε / 2) := by
    rw [← Real.rpow_mul hx0.le]
    calc x X ^ (1 / 3 * z) * x X = x X ^ (1 / 3 * z + 1) := by
          rw [Real.rpow_add hx0, Real.rpow_one]
      _ ≤ x X ^ (2 / 3 + ε / 2) := Real.rpow_le_rpow_of_exponent_le hx1 (by rw [hz]; linarith)
  have hL : |8 * C| * L X ^ 1 = 8 * C * L X := by
    rw [abs_of_pos (by positivity), pow_one]
  rw [hL] at hX
  have hLpos : 0 ≤ L X := by unfold L; linarith
  calc ‖expSum (g₂ X) (Y X) α - expSum (g X) (Y X) α‖
      ≤ B * ((Y X : ℕ) : ℝ) * (3 + Real.log ((Q₂ X ^ 2 : ℕ) : ℝ)) := hgap
    _ = 2 * C * ((x X ^ (1 / 3 : ℝ)) ^ z * x X) * (3 + Real.log ((Q₂ X ^ 2 : ℕ) : ℝ)) := by
        rw [hYx, hBdef]; ring
    _ ≤ 2 * C * x X ^ (2 / 3 + ε / 2) * (3 * L X) := by
        have hlR0 : 0 ≤ Real.log ((Q₂ X ^ 2 : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast Nat.one_le_pow _ _ hR2)
        apply mul_le_mul _ hT (by linarith) (by positivity)
        exact mul_le_mul_of_nonneg_left hP (by positivity)
    _ ≤ (8 * C * L X) * x X ^ (2 / 3 + ε / 2) := by
        have : 0 ≤ C * L X * x X ^ (2 / 3 + ε / 2) := by positivity
        nlinarith
    _ ≤ x X ^ (ε / 2) * x X ^ (2 / 3 + ε / 2) :=
        mul_le_mul_of_nonneg_right hX (by positivity)
    _ = x X ^ (2 / 3 + ε) := by
        rw [← Real.rpow_add hx0]
        ring_nf

end

end Goldbach
