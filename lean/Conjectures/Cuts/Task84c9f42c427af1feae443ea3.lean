import Mathlib
import Conjectures.Goldbach.EstermannAlmostAllPolylog

/-!
# Cut `L-goldbach-cut-84c9f42c427af1feae443ea3`

Premise 2/2 of `L-goldbach-cut-110f8ec1eedb468a4b32f7d1`: a one-sided (lower) bound for
the integral of the squared central prime exponential sum over the *complement* of the
Farey arcs of level `Q = (log₂ (N + 2))²`, on the dyadic scale `N = 2 ^ x10`.

Method.  With `F t = S t ^ 2 * e(-N t)` and `S t = Σ_{N/3 ≤ p ≤ 2N/3} (log p) e(p t)`,

* `∫₀¹ F = Σ_{p + q = N} (log p)(log q) ≥ 0` (finite Fourier orthogonality);
* `∫₀¹ (arcs)ᶜ.indicator F = ∫₀¹ F - ∫₀¹ (arcs).indicator F`;
* the major-arc integral is `model + O(Q⁴ · E)` with `E` the prefixError envelope
  (`CentralNarrow.major_error`, adapted from the accepted proof of
  `Conjectures.Cuts.Task44cc050b744ef62ef57cacb7`, which itself adapts
  `BulkCircle.major_error` of `Conjectures.Goldbach.EstermannAlmostAllPolylog`);
* an *upper* bound for the model: the arithmetic part is a sum of Ramanujan
  coefficients `μ(q)² c_q(N) / φ(q)²` over `q ≤ Q`, which for `N = 2 ^ k` equals
  `Σ_{d odd, sqfree} μ(d)/φ(d)² · (W d + W (2d))` with `W` the (decreasing)
  Fejér-kernel mass at the arc of denominator `q`.  Dropping the odd-cardinality
  terms and using `∏_{p>2} (1 + 1/(p-1)²) ≤ 5/3` gives
  `model ≤ (29/24)(W 1 + W 2) ≤ (29/12)(D + 1) ≤ (29/36) N + 29/12`, which is
  `< C N` for every `C > 1` and `N` large enough.

Hence `Re ∫ (arcs)ᶜ.indicator F ≥ -(C N)` eventually, as required.
-/

namespace Conjectures.Cuts.Task84c9f42c427af1feae443ea3_aux

open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc BulkCircle GoldbachBlockGeometry
open Finset MeasureTheory Filter
open scoped Topology

/-! ### Finite Fourier orthogonality on `[0, 1]` -/

theorem integral_phase_int (m : ℤ) :
    (∫ t in (0:ℝ)..1, phase ((m:ℝ)*t)) = if m = 0 then 1 else 0 := by
  have hrewrite : (∫ t in (0:ℝ)..1, phase ((m:ℝ)*t)) =
      ∫ t in (0:ℝ)..1, Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) * (t : ℂ)) := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    unfold phase
    congr 1
    push_cast
    ring
  rw [hrewrite]
  by_cases hm : m = 0
  · subst hm; simp
  · have hmr : (m : ℝ) ≠ 0 := by intro hz; exact hm (by exact_mod_cast hz)
    have hc : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      have h2 : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) ≠ 0 := by
        simpa [Complex.ofReal_eq_zero] using
          mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmr
      exact mul_ne_zero h2 Complex.I_ne_zero
    have hval2 : Complex.exp (2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I) = 1 := by
      rw [show 2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring,
        Complex.exp_int_mul_two_pi_mul_I]
    rw [integral_exp_mul_complex hc]
    have e1 : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) * ((1 : ℝ) : ℂ) =
        2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I := by push_cast; ring
    have e0 : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) * ((0 : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [e1, e0, hval2, Complex.exp_zero]
    simp [hm]

/-- The central prime weight of the statement. -/
noncomputable def cw (n p : ℕ) : ℝ := if n ≤ 3*p ∧ 3*p ≤ 2*n ∧ p.Prime then Real.log (p:ℝ) else 0

theorem cw_nonneg (n p : ℕ) : 0 ≤ cw n p := by
  unfold cw
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.2.2.one_le)
  · rfl

/-- The full-period integral of the squared prime sum is a sum of products of nonnegative
weights, hence has nonnegative real part. -/
theorem full_re_nonneg (n : ℕ) :
    0 ≤ (∫ t in (0:ℝ)..1, (∑ p ∈ range (n+1), ((cw n p : ℝ) : ℂ) * phase ((p:ℝ)*t))^2 *
      phase (-(n:ℝ)*t)).re := by
  set T : Finset ℕ := range (n+1)
  have hpt : ∀ t : ℝ, (∑ p ∈ T, ((cw n p : ℝ) : ℂ) * phase ((p:ℝ)*t))^2 * phase (-(n:ℝ)*t) =
      ∑ p ∈ T, ∑ q ∈ T, (((cw n p : ℝ) : ℂ) * ((cw n q : ℝ) : ℂ)) *
        phase ((((p : ℤ) + (q : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) := by
    intro t
    rw [sq, Finset.sum_mul_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    calc
      _ = (((cw n p : ℝ) : ℂ) * ((cw n q : ℝ) : ℂ)) *
          ((phase ((p:ℝ)*t) * phase ((q:ℝ)*t)) * phase (-(n:ℝ)*t)) := by ring
      _ = _ := by
        rw [← phase_add, ← phase_add]
        congr 1
        congr 1
        push_cast
        ring
  have hcont : ∀ p q : ℕ, Continuous (fun t : ℝ => (((cw n p : ℝ) : ℂ) * ((cw n q : ℝ) : ℂ)) *
      phase ((((p : ℤ) + (q : ℤ) - (n : ℤ) : ℤ) : ℝ) * t)) := by
    intro p q; unfold phase; fun_prop
  have hint : ∀ p q : ℕ, IntervalIntegrable (fun t : ℝ => (((cw n p : ℝ) : ℂ) * ((cw n q : ℝ) : ℂ)) *
      phase ((((p : ℤ) + (q : ℤ) - (n : ℤ) : ℤ) : ℝ) * t)) volume 0 1 := by
    intro p q; exact (hcont p q).intervalIntegrable 0 1
  simp_rw [hpt]
  have houter : ∀ p ∈ T, IntervalIntegrable (fun t : ℝ => ∑ q ∈ T, (((cw n p : ℝ) : ℂ) * ((cw n q : ℝ) : ℂ)) *
      phase ((((p : ℤ) + (q : ℤ) - (n : ℤ) : ℤ) : ℝ) * t)) volume 0 1 := by
    intro p _
    exact (continuous_finsetSum T (fun q _ => hcont p q)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_finsetSum houter]
  have hrow : ∀ p ∈ T, (∫ t in (0:ℝ)..1, ∑ q ∈ T, (((cw n p : ℝ) : ℂ) * ((cw n q : ℝ) : ℂ)) *
      phase ((((p : ℤ) + (q : ℤ) - (n : ℤ) : ℤ) : ℝ) * t)) = ((cw n p * cw n (n-p) : ℝ) : ℂ) := by
    intro p hp
    have hp' : p ≤ n := by have := Finset.mem_range.mp hp; omega
    rw [intervalIntegral.integral_finsetSum (fun q _ => hint p q)]
    have hsingle : ∀ q : ℕ, (∫ t in (0:ℝ)..1, (((cw n p : ℝ) : ℂ) * ((cw n q : ℝ) : ℂ)) *
        phase ((((p : ℤ) + (q : ℤ) - (n : ℤ) : ℤ) : ℝ) * t)) =
        if (p : ℤ) + (q : ℤ) - (n : ℤ) = 0 then ((cw n p : ℝ) : ℂ) * ((cw n q : ℝ) : ℂ) else 0 := by
      intro q
      rw [intervalIntegral.integral_const_mul, integral_phase_int]
      split_ifs <;> ring
    simp_rw [hsingle]
    have hkey : (p : ℤ) + ((n - p : ℕ) : ℤ) - (n : ℤ) = 0 := by omega
    rw [Finset.sum_eq_single (n - p)]
    · rw [ite_eq_left hkey]
      push_cast
      ring
    · intro q _ hne
      rw [ite_eq_right]
      intro hz
      apply hne
      omega
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega : n - p < n + 1)) hmem
  rw [Finset.sum_congr rfl hrow]
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun p _ => ?_
  rw [Complex.ofReal_re]
  exact mul_nonneg (cw_nonneg n p) (cw_nonneg n (n-p))

/-! ### Splitting off the arcs -/

theorem arcs_measurable (Q n : ℕ) : MeasurableSet (arcs Q n) := by
  exact GoldbachEstermann.measurable_block_arcs Q n

theorem compl_integral (Q n : ℕ) (F : ℝ → ℂ) (hF : Continuous F) :
    (∫ t in (0:ℝ)..1, (arcs Q n)ᶜ.indicator F t) =
      (∫ t in (0:ℝ)..1, F t) - majorContribution Q n F := by
  have hA : MeasurableSet (arcs Q n) := arcs_measurable Q n
  have hpt : ∀ t : ℝ, (arcs Q n)ᶜ.indicator F t = F t - (arcs Q n).indicator F t := by
    intro t
    by_cases ht : t ∈ arcs Q n
    · rw [Set.indicator_of_notMem (by simp [ht]), Set.indicator_of_mem ht, sub_self]
    · rw [Set.indicator_of_mem (by simp [ht]), Set.indicator_of_notMem ht, sub_zero]
  simp_rw [hpt]
  unfold majorContribution
  exact intervalIntegral.integral_sub (hF.intervalIntegrable 0 1)
    ⟨(hF.intervalIntegrable 0 1).1.indicator hA, (hF.intervalIntegrable 0 1).2.indicator hA⟩


/-! ### Euler products and the model term -/
example (k : ℕ) : Even (k+1) ↔ ¬ Even k := by exact Nat.even_add_one
noncomputable def evsum (s : Finset ℕ) : ℝ :=
  ∑ u ∈ s.powerset, (if Even u.card then ∏ p ∈ u, badFactor p else 0)
noncomputable def odsum (s : Finset ℕ) : ℝ :=
  ∑ u ∈ s.powerset, (if Even u.card then 0 else ∏ p ∈ u, badFactor p)

theorem evsum_insert {a : ℕ} {s : Finset ℕ} (ha : a ∉ s) :
    evsum (insert a s) = evsum s + badFactor a * odsum s := by
  unfold evsum odsum
  rw [Finset.sum_powerset_insert ha]
  have h1 : ∀ u ∈ s.powerset, (if Even (insert a u).card then ∏ p ∈ insert a u, badFactor p else 0) =
      badFactor a * (if Even u.card then 0 else ∏ p ∈ u, badFactor p) := by
    intro u hu
    have hau : a ∉ u := Finset.notMem_of_mem_powerset_of_notMem hu ha
    have hcard : (insert a u).card = u.card + 1 := Finset.card_insert_of_notMem hau
    have hev : Even (insert a u).card ↔ ¬ Even u.card := by rw [hcard]; exact Nat.even_add_one
    simp only [Finset.prod_insert hau]
    by_cases h : Even u.card
    · have h2 : ¬ Even (insert a u).card := by rw [hev]; exact not_not.mpr h
      simp [h, h2]
    · have h2 : Even (insert a u).card := by rw [hev]; exact h
      simp [h, h2]
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]

theorem odsum_insert {a : ℕ} {s : Finset ℕ} (ha : a ∉ s) :
    odsum (insert a s) = odsum s + badFactor a * evsum s := by
  unfold evsum odsum
  rw [Finset.sum_powerset_insert ha]
  have h1 : ∀ u ∈ s.powerset, (if Even (insert a u).card then (0:ℝ) else ∏ p ∈ insert a u, badFactor p) =
      badFactor a * (if Even u.card then ∏ p ∈ u, badFactor p else 0) := by
    intro u hu
    have hau : a ∉ u := Finset.notMem_of_mem_powerset_of_notMem hu ha
    have hcard : (insert a u).card = u.card + 1 := Finset.card_insert_of_notMem hau
    have hev : Even (insert a u).card ↔ ¬ Even u.card := by rw [hcard]; exact Nat.even_add_one
    simp only [Finset.prod_insert hau]
    by_cases h : Even u.card
    · have h2 : ¬ Even (insert a u).card := by rw [hev]; exact not_not.mpr h
      simp [h, h2]
    · have h2 : Even (insert a u).card := by rw [hev]; exact h
      simp [h, h2]
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]

theorem evsum_add_odsum (s : Finset ℕ) : evsum s + odsum s = ∏ p ∈ s, (1 + badFactor p) := by
  induction s using Finset.induction_on with
  | empty => simp [evsum, odsum]
  | @insert a s ha ih =>
    rw [evsum_insert ha, odsum_insert ha, Finset.prod_insert ha]
    calc
      evsum s + badFactor a * odsum s + (odsum s + badFactor a * evsum s)
          = (1 + badFactor a) * (evsum s + odsum s) := by ring
      _ = (1 + badFactor a) * ∏ p ∈ s, (1 + badFactor p) := by rw [ih]
      _ = _ := by ring

theorem evsum_sub_odsum (s : Finset ℕ) : evsum s - odsum s = ∏ p ∈ s, (1 - badFactor p) := by
  induction s using Finset.induction_on with
  | empty => simp [evsum, odsum]
  | @insert a s ha ih =>
    rw [evsum_insert ha, odsum_insert ha, Finset.prod_insert ha]
    calc
      evsum s + badFactor a * odsum s - (odsum s + badFactor a * evsum s)
          = (1 - badFactor a) * (evsum s - odsum s) := by ring
      _ = (1 - badFactor a) * ∏ p ∈ s, (1 - badFactor p) := by rw [ih]
      _ = _ := by ring

theorem coefficient_not_squarefree' {q : ℕ} (n : ℕ) (hq : 0 < q) (hs : ¬ Squarefree q) :
    coefficient q n = 0 := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact (hs squarefree_one).elim
  | prime_pow p k hp hk =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => exact (hs (by simpa using hp.squarefree)).elim
      | succ j => exact coefficient_higher_power hp j n
  | coprime a b ha hb hab ia ib =>
    rw [coefficient_mul (by omega) (by omega) hab]
    by_cases h : Squarefree a
    · rw [ib (by omega) (fun h' => hs ((Nat.squarefree_mul hab).mpr ⟨h,h'⟩)), mul_zero]
    · rw [ia (by omega) h, zero_mul]

theorem coefficient_prime_product' (n : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    coefficient (∏ p ∈ s, p) n = ((∏ p ∈ s, localCoefficient p n : ℝ) : ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp [coefficient_one]
  | @insert p s hp ih =>
    have hprime := hs p (mem_insert_self _ _)
    have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (mem_insert_of_mem hr)
    have hcop : p.Coprime (∏ r ∈ s, r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
      (Nat.coprime_primes hprime (hs' r hr)).mpr fun he => hp (he ▸ hr)
    rw [prod_insert hp, prod_insert hp, coefficient_mul hprime.pos (prod_pos fun r hr => (hs' r hr).pos) hcop,
      coefficient_prime hprime, ih hs', Complex.ofReal_mul]

theorem reindex' (Q n : ℕ) (W : ℕ → ℝ) (hcut : ∀ q, Q < q → W q = 0) :
    (∑ q ∈ Icc 1 Q, (coefficient q n).re * W q) =
    ∑ t ∈ ((range (Q + 1)).filter Nat.Prime).powerset, (∏ p ∈ t, localCoefficient p n) * W (∏ p ∈ t, p) := by
  classical
  let P := (range (Q + 1)).filter Nat.Prime
  have hprime {t : Finset ℕ} (ht : t ∈ P.powerset) : ∀ p ∈ t, p.Prime :=
    fun p hp => (mem_filter.mp (mem_powerset.mp ht hp)).2
  symm
  apply sum_bij_ne_zero (fun t _ _ => ∏ p ∈ t, p)
  · intro t ht hnz
    exact mem_Icc.mpr ⟨prod_pos fun p hp => (hprime ht p hp).pos,
      le_of_not_gt fun h => hnz (by rw [hcut _ h, mul_zero])⟩
  · intro s hs _ t ht _ he
    exact (Nat.primeFactors_prod (hprime hs)).symm.trans
      ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod (hprime ht)))
  · intro q hq hnz
    have hq' := mem_Icc.mp hq
    have hsq : Squarefree q := by
      by_contra hh
      exact hnz (by rw [coefficient_not_squarefree' n hq'.1 hh]; simp)
    have hprod := Nat.prod_primeFactors_of_squarefree hsq
    have hsub : q.primeFactors ∈ P.powerset := by
      apply mem_powerset.mpr
      intro p hp
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans hq'.2)),
        Nat.prime_of_mem_primeFactors hp⟩
    have hc := coefficient_prime_product' n q.primeFactors (hprime hsub)
    rw [hprod] at hc
    exact ⟨q.primeFactors, hsub, fun hh => hnz (by rw [hprod] at hh; simpa only [hc, Complex.ofReal_re] using hh),
      hprod⟩
  · intro t ht _
    rw [coefficient_prime_product' n t (hprime ht), Complex.ofReal_re]

theorem powerset_two_split (n : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 2 < p ∧ ¬ p ∣ n) (h2 : 2 ∣ n) (U : ℕ → ℝ) :
    (∑ t ∈ (insert 2 s).powerset, (∏ p ∈ t, localCoefficient p n) * U (∏ p ∈ t, p)) =
    ∑ u ∈ s.powerset, (∏ p ∈ u, -badFactor p) * (U (∏ p ∈ u, p) + U (2 * ∏ p ∈ u, p)) := by
  induction s using Finset.induction_on generalizing U with
  | empty =>
    have hlc : localCoefficient 2 n = 1 := by
      unfold localCoefficient
      rw [ite_eq_left h2]
      norm_num
    have h2e : (insert 2 (∅ : Finset ℕ)) = {2} := by ext x; simp
    rw [Finset.sum_powerset_insert (by simp : (2:ℕ) ∉ (∅ : Finset ℕ))]
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.prod_empty, h2e,
      Finset.prod_singleton, hlc, mul_one, one_mul]
  | @insert p s hp ih =>
    have hp' := hs p (mem_insert_self _ _)
    have hs' : ∀ r ∈ s, r.Prime ∧ 2 < r ∧ ¬ r ∣ n := fun r hr => hs r (mem_insert_of_mem hr)
    have h2s : (2 : ℕ) ∉ insert p s := by
      rw [Finset.mem_insert]
      rintro (rfl | h)
      · omega
      · exact absurd (hs' 2 h).2.1 (by omega)
    have hps : p ∉ insert 2 s := by
      rw [Finset.mem_insert]
      rintro (rfl | h)
      · omega
      · exact hp h
    have hlc : localCoefficient p n = -badFactor p := by
      unfold localCoefficient badFactor
      rw [ite_eq_right hp'.2.2]
    have hcomm : insert 2 (insert p s) = insert p (insert 2 s) := Finset.insert_comm _ _ _
    rw [hcomm, Finset.sum_powerset_insert hps, ih hs' U]
    have hsecond : (∑ t ∈ (insert 2 s).powerset, (∏ r ∈ insert p t, localCoefficient r n) *
        U (∏ r ∈ insert p t, r)) =
        -badFactor p * ∑ u ∈ s.powerset, (∏ r ∈ u, -badFactor r) *
          (U (p * ∏ r ∈ u, r) + U (2 * (p * ∏ r ∈ u, r))) := by
      have hterm : ∀ t ∈ (insert 2 s).powerset, (∏ r ∈ insert p t, localCoefficient r n) *
          U (∏ r ∈ insert p t, r) = -badFactor p * ((∏ r ∈ t, localCoefficient r n) * U (p * ∏ r ∈ t, r)) := by
        intro t ht
        have hpt : p ∉ t := Finset.notMem_of_mem_powerset_of_notMem ht hps
        rw [Finset.prod_insert hpt, Finset.prod_insert hpt, hlc]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      rw [ih hs' (fun d => U (p * d))]
      refine congrArg (fun z => -badFactor p * z) ?_
      refine Finset.sum_congr rfl fun u _ => ?_
      ring
    rw [hsecond]
    rw [Finset.sum_powerset_insert hp]
    have hterm2 : ∀ u ∈ s.powerset, (∏ r ∈ insert p u, -badFactor r) *
        (U (∏ r ∈ insert p u, r) + U (2 * ∏ r ∈ insert p u, r)) =
        -badFactor p * ((∏ r ∈ u, -badFactor r) *
          (U (p * ∏ r ∈ u, r) + U (2 * (p * ∏ r ∈ u, r)))) := by
      intro u hu
      have hpu : p ∉ u := Finset.notMem_of_mem_powerset_of_notMem hu hp
      rw [Finset.prod_insert hpu, Finset.prod_insert hpu]
      ring
    rw [Finset.sum_congr rfl hterm2, ← Finset.mul_sum]


theorem badFactor_nonneg' (p : ℕ) : 0 ≤ badFactor p := by unfold badFactor; positivity

theorem badFactor_le_one {p : ℕ} (hp : 2 ≤ p) : badFactor p ≤ 1 := by
  unfold badFactor
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp
  have h2 : (1:ℝ) ≤ ((p:ℝ) - 1)^2 := by nlinarith
  exact div_le_self (by norm_num) h2

theorem prod_neg (s : Finset ℕ) (f : ℕ → ℝ) :
    ∏ p ∈ s, -f p = (-1 : ℝ)^s.card * ∏ p ∈ s, f p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha, ih, pow_succ]
    ring

theorem prod_one_sub_le_one (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    ∏ p ∈ s, (1 - badFactor p) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha2 : 2 ≤ a := hs a (mem_insert_self _ _)
    have hs' : ∀ p ∈ s, 2 ≤ p := fun p hp => hs p (mem_insert_of_mem hp)
    have hrest := ih hs'
    have h0 : 0 ≤ 1 - badFactor a := by linarith [badFactor_le_one ha2]
    have h1 : 0 ≤ ∏ p ∈ s, (1 - badFactor p) :=
      Finset.prod_nonneg fun p hp => by linarith [badFactor_le_one (hs' p hp)]
    have hm := mul_le_mul_of_nonneg_left hrest h0
    have ha1 : 1 - badFactor a ≤ 1 := by linarith [badFactor_nonneg' a]
    linarith

theorem evsum_bound (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 2 < p) : evsum s ≤ 29/24 := by
  have hP : ∏ p ∈ s, (1 + badFactor p) ≤ 5/3 := product_bad_factors hs
  have hQ1 : ∏ p ∈ s, (1 - badFactor p) ≤ 1 := prod_one_sub_le_one s (fun p hp => by have := (hs p hp).2; omega)
  have h2 : 2 * evsum s = (∏ p ∈ s, (1 + badFactor p)) + (∏ p ∈ s, (1 - badFactor p)) := by
    have h1 := evsum_add_odsum s
    have h3 := evsum_sub_odsum s
    linarith
  by_cases h3 : (3:ℕ) ∈ s
  · have hQ : ∏ p ∈ s, (1 - badFactor p) ≤ 3/4 := by
      have hsplit : ∏ p ∈ s, (1 - badFactor p) =
          (1 - badFactor 3) * ∏ p ∈ s.erase 3, (1 - badFactor p) :=
        (Finset.mul_prod_erase s (fun p => 1 - badFactor p) h3).symm
      have hb3 : (1 - badFactor 3) = 3/4 := by norm_num [badFactor]
      have hrest : ∏ p ∈ s.erase 3, (1 - badFactor p) ≤ 1 :=
        prod_one_sub_le_one _ (fun p hp => by
          have := hs p (mem_of_mem_erase hp); omega)
      have hnn : 0 ≤ ∏ p ∈ s.erase 3, (1 - badFactor p) :=
        Finset.prod_nonneg fun p hp => by
          have := hs p (mem_of_mem_erase hp)
          linarith [badFactor_le_one (by omega : 2 ≤ p)]
      rw [hsplit, hb3]
      linarith [mul_le_mul_of_nonneg_left hrest (by norm_num : (0:ℝ) ≤ 3/4)]
    linarith
  · have hP' : ∏ p ∈ s, (1 + badFactor p) ≤ 4/3 := by
      have hins : ∏ p ∈ insert 3 s, (1 + badFactor p) = (5/4) * ∏ p ∈ s, (1 + badFactor p) := by
        rw [Finset.prod_insert h3]
        have hb3 : (1 + badFactor 3) = 5/4 := by norm_num [badFactor]
        rw [hb3]
      have hbound : ∏ p ∈ insert 3 s, (1 + badFactor p) ≤ 5/3 :=
        product_bad_factors (fun p hp => by
          rcases Finset.mem_insert.mp hp with rfl | hmem
          · exact ⟨by decide, by norm_num⟩
          · exact hs p hmem)
      linarith
    linarith


theorem model_upper (n Q : ℕ) (hn2 : 2 ∣ n) (hdiv : ∀ p, p.Prime → p ∣ n → p = 2)
    (hQ : 2 ≤ Q) (W : ℕ → ℝ) (hnon : ∀ q, 0 ≤ W q)
    (hmono : ∀ i j : ℕ, 0 < i → i ≤ j → W j ≤ W i) (hcut : ∀ q, Q < q → W q = 0) :
    (∑ q ∈ Icc 1 Q, (coefficient q n).re * W q) ≤ (29/24) * (W 1 + W 2) := by
  classical
  rw [reindex' Q n W hcut]
  have h2mem : (2:ℕ) ∈ (range (Q+1)).filter Nat.Prime :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_two⟩
  have hPeq : (range (Q+1)).filter Nat.Prime =
      insert 2 (((range (Q+1)).filter Nat.Prime).erase 2) := (Finset.insert_erase h2mem).symm
  have hs : ∀ p ∈ ((range (Q+1)).filter Nat.Prime).erase 2, p.Prime ∧ 2 < p ∧ ¬ p ∣ n := by
    intro p hp
    have hpm := (mem_filter.mp (mem_of_mem_erase hp)).2
    have hne := (mem_erase.mp hp).1
    refine ⟨hpm, by have := hpm.two_le; omega, fun hd => hne (hdiv p hpm hd)⟩
  rw [hPeq, powerset_two_split n _ hs hn2 W]
  set s := ((range (Q+1)).filter Nat.Prime).erase 2
  have hV : 0 ≤ W 1 + W 2 := by linarith [hnon 1, hnon 2]
  have hstep : ∀ u ∈ s.powerset, (∏ p ∈ u, -badFactor p) *
      (W (∏ p ∈ u, p) + W (2 * ∏ p ∈ u, p)) ≤
      (if Even u.card then ∏ p ∈ u, badFactor p else 0) * (W 1 + W 2) := by
    intro u hu
    have hmem : ∀ p ∈ u, p.Prime ∧ 2 < p ∧ ¬ p ∣ n := fun p hp => hs p (mem_powerset.mp hu hp)
    have hd : 1 ≤ ∏ p ∈ u, p := Finset.one_le_prod (fun p hp => (hmem p hp).1.pos)
    have hW1 : W (∏ p ∈ u, p) ≤ W 1 := hmono 1 _ one_pos hd
    have hW2 : W (2 * ∏ p ∈ u, p) ≤ W 2 := hmono 2 _ two_pos (by omega)
    have hV' : 0 ≤ W (∏ p ∈ u, p) + W (2 * ∏ p ∈ u, p) := by linarith [hnon (∏ p ∈ u, p), hnon (2 * ∏ p ∈ u, p)]
    have hprod : 0 ≤ ∏ p ∈ u, badFactor p := Finset.prod_nonneg fun p hp => badFactor_nonneg' p
    rw [prod_neg u (fun p => badFactor p)]
    by_cases hev : Even u.card
    · rw [Even.neg_one_pow hev, ite_eq_left hev, one_mul]
      exact mul_le_mul_of_nonneg_left
        (show W (∏ p ∈ u, p) + W (2 * ∏ p ∈ u, p) ≤ W 1 + W 2 by linarith) hprod
    · rw [Odd.neg_one_pow (Nat.not_even_iff_odd.mp hev), ite_eq_right hev]
      rw [zero_mul]
      have hneg : (-1:ℝ) * ∏ p ∈ u, badFactor p ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by norm_num) hprod
      exact mul_nonpos_of_nonpos_of_nonneg hneg hV'
  calc
    _ ≤ ∑ u ∈ s.powerset, (if Even u.card then ∏ p ∈ u, badFactor p else 0) * (W 1 + W 2) :=
      Finset.sum_le_sum hstep
    _ = evsum s * (W 1 + W 2) := by unfold evsum; rw [← Finset.sum_mul]
    _ ≤ (29/24) * (W 1 + W 2) :=
      mul_le_mul_of_nonneg_right (evsum_bound s (fun p hp => ⟨(hs p hp).1, (hs p hp).2.1⟩)) hV

theorem twisted_re_eq_kernelMass (D : ℕ) {b : ℝ} (h0 : 0 ≤ b) (hb : b ≤ 1/2) :
    (∫ β in -b..b, (GoldbachEstermannKernel.twisted D D β).re) = kernelMass D b := by
  obtain ⟨hlo, hhi⟩ := GoldbachEstermannKernel.loss_on_interval D D le_rfl
    (by linarith : -(1/2:ℝ) ≤ -b) (by linarith : -b ≤ b) hb
  change 0 ≤ kernelMass D b - _ at hlo
  change kernelMass D b - _ ≤ (D:ℝ) - D at hhi
  linarith

theorem integral_re_of (f : ℝ → ℂ) (hf : Continuous f) (a b : ℝ) :
    (∫ t in a..b, (f t).re) = (∫ t in a..b, f t).re :=
  intervalIntegral.intervalIntegral_re (𝕜 := ℂ) (hf.intervalIntegrable _ _)

theorem kernelMass_half (D : ℕ) : kernelMass D (1/2) = (D:ℝ) + 1 := by
  have hcont : Continuous (GoldbachEstermannKernel.twisted D D) := by
    unfold GoldbachEstermannKernel.twisted GoldbachEstermannKernel.kernel GoldbachEstermannKernel.phase
    fun_prop
  obtain ⟨hlo, hhi⟩ := GoldbachEstermannKernel.loss_on_interval D D le_rfl
    (le_rfl : -(1/2:ℝ) ≤ -(1/2)) (by norm_num) le_rfl
  change 0 ≤ kernelMass D (1/2) - _ at hlo
  change kernelMass D (1/2) - _ ≤ (D:ℝ) - D at hhi
  have hfull := GoldbachEstermannKernel.full_coefficient D D le_rfl
  have hre : (∫ t in (-(1/2):ℝ)..1/2, (GoldbachEstermannKernel.twisted D D t).re) = (D:ℝ) + 1 := by
    rw [integral_re_of _ hcont]
    have h := congrArg Complex.re hfull
    simpa using h
  linarith

theorem model_le (n Q D : ℕ) (hQ : 2 ≤ Q) (hdis : 2 * Q ≤ n) (hn2 : 2 ∣ n)
    (hdiv : ∀ p, p.Prime → p ∣ n → p = 2) :
    (∑ q ∈ Icc 1 Q, (coefficient q n).re *
      ∫ β in -(blockWidth n Q q)..blockWidth n Q q,
        (GoldbachEstermannKernel.twisted D D β).re) ≤ (29/12) * ((D:ℝ) + 1) := by
  let W (q : ℕ) := if q ≤ Q then kernelMass D (blockWidth n Q q) else 0
  have hnr : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hwr (q : ℕ) : 0 ≤ blockWidth n Q q := by unfold blockWidth; positivity
  have hhalf (q : ℕ) (hq : 1 ≤ q) : blockWidth n Q q ≤ 1/2 := by
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hdis' : 2 * (Q : ℝ) ≤ n := by exact_mod_cast hdis
    unfold blockWidth
    apply (div_le_iff₀ (mul_pos (by linarith) hnr)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hq' hnr.le]
  have hnon (q : ℕ) : 0 ≤ W q := by
    dsimp only [W]; split_ifs
    · apply intervalIntegral.integral_nonneg (by linarith [hwr q])
      intro t _; exact sq_nonneg _
    · rfl
  have hmono (i j : ℕ) (hi : 0 < i) (hij : i ≤ j) : W j ≤ W i := by
    by_cases hj : j ≤ Q
    · simp only [W, ite_eq_left hj, ite_eq_left (hij.trans hj)]
      apply kernelMass_mono (hwr j)
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos (by exact_mod_cast hi) hnr)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hnr.le
    · simp only [W, ite_eq_right hj]
      exact hnon i
  have hmodel := model_upper n Q hn2 hdiv hQ W hnon hmono (fun q hq => by simp [W, not_le.mpr hq])
  have hW1 : W 1 ≤ (D:ℝ) + 1 := by
    have h1 : W 1 = kernelMass D (blockWidth n Q 1) := by
      simp [W, show (1:ℕ) ≤ Q by omega]
    rw [h1, ← kernelMass_half D]
    exact kernelMass_mono (hwr 1) (hhalf 1 le_rfl) D
  have hW2 : W 2 ≤ (D:ℝ) + 1 := by
    have h2 : W 2 = kernelMass D (blockWidth n Q 2) := by simp [W, hQ]
    rw [h2, ← kernelMass_half D]
    exact kernelMass_mono (hwr 2) (hhalf 2 (by omega)) D
  have hsum : (∑ q ∈ Icc 1 Q, (coefficient q n).re *
      ∫ β in -(blockWidth n Q q)..blockWidth n Q q,
        (GoldbachEstermannKernel.twisted D D β).re) = ∑ q ∈ Icc 1 Q, (coefficient q n).re * W q := by
    apply sum_congr rfl
    intro q hq
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    rw [show W q = kernelMass D (blockWidth n Q q) by simp [W, (mem_Icc.mp hq).2]]
    congr 1
    exact twisted_re_eq_kernelMass D (hwr q) (hhalf q hq1)
  rw [hsum]
  have hmul := mul_le_mul_of_nonneg_left
    (by linarith [hW1, hW2] : W 1 + W 2 ≤ 2 * ((D:ℝ) + 1)) (by norm_num : (0:ℝ) ≤ 29/24)
  linarith


/-! ### The major-arc error -/

-- Adapted from `CentralNarrow.major_error` of the accepted proof of
-- `Conjectures.Cuts.Task44cc050b744ef62ef57cacb7`, which itself adapts
-- `BulkCircle.major_error` of `Conjectures.Goldbach.EstermannAlmostAllPolylog`.
theorem major_re_le {n Q L D : ℕ} (hx : n ≤ 64*D) (hL : 0 < L) (hux : L+D+1 ≤ n)
    (hn : n = D+2*(L+1)) (hsep : 2*Q^2 < n) (hQ : 1 ≤ Q) {E : ℝ} (hE0 : 0 ≤ E)
    (hE : ∀ q a : ℕ, 0 < q → q ≤ Q → prefixError n ((a:ℝ)/q) (unitMean q a) ≤ q*E) :
    (majorContribution Q n (integrand L D n)).re ≤
      (∑ q ∈ Icc 1 Q, (coefficient q n).re *
        ∫ β in -(blockWidth n Q q)..blockWidth n Q q,
          (GoldbachEstermannKernel.twisted D D β).re) + 2048000*(Q:ℝ)^4*E := by
  let C (q a : ℕ) := unitMean q a ^ 2 * phase (-(n:ℝ)*GoldbachBlockGeometry.center q a)
  let K := GoldbachEstermannKernel.twisted D D
  have hC : C 1 0 = C 1 1 := by
    have hu (a : ℕ) : unitMean 1 a = 1 := by rw [unitMean_eq_ram (by simp),ram_one]; simp
    have hz : phase 0 = 1 := by simp [phase]
    have hint : phase (-(n:ℝ)) = 1 := by
      unfold phase
      convert Complex.exp_int_mul_two_pi_mul_I (-(n:ℤ)) using 2
      push_cast
      ring
    simp [C,hu,GoldbachBlockGeometry.center,hz,hint]
  have hF : Continuous (integrand L D n) := by unfold integrand S primeSum phase; fun_prop
  have hK : Continuous K := by
    unfold K GoldbachEstermannKernel.twisted GoldbachEstermannKernel.kernel GoldbachEstermannKernel.phase
    fun_prop
  have h := GoldbachBlockGeometry.major_error (integrand L D n) K hF hK C hC hsep
  have hcoef (q : ℕ) : (∑ a ∈ (range q).filter (fun a => a.Coprime q), C q a) = coefficient q n :=
    sum_centers_eq_coefficient q n
  simp_rw [hcoef] at h
  let model := ∑ q ∈ Icc 1 Q, coefficient q n * ∫ β in -(blockWidth n Q q)..blockWidth n Q q, K β
  have ht (q a : ℕ) (t : ℝ) : ‖integrand L D n (GoldbachBlockGeometry.center q a + t)-C q a*K t‖ =
      ‖S L D ((a:ℝ)/q+t)^2-(unitMean q a*U L D t)^2‖ := remove_phase q a L D n D hn t
  simp_rw [ht] at h
  have hreal : model.re = (∑ q ∈ Icc 1 Q, (coefficient q n).re *
      ∫ β in -(blockWidth n Q q)..blockWidth n Q q, (K β).re) := by
    unfold model
    rw [Complex.re_sum]
    apply sum_congr rfl
    intro q hq
    rw [Complex.mul_re, coefficient_im_zero n (by have := (mem_Icc.mp hq).1; omega),
      zero_mul, sub_zero]
    exact congrArg ((coefficient q n).re * ·) (integral_re_of K hK _ _).symm
  have h' : ‖GoldbachBlockGeometry.majorContribution Q n (integrand L D n) - model‖ ≤
      2048000*(Q:ℝ)^4*E := by
    apply h.trans
    apply le_trans _ (total_squared hx hL hux hQ hE0 hE)
    apply sum_le_sum
    intro q hq
    apply sum_le_sum
    intro a _
    have hqr : (0:ℝ) < q := by exact_mod_cast (show 0 < q from (mem_Icc.mp hq).1)
    have hDr : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
    have hwidth : blockWidth n Q q ≤ blockWidth D Q q := by
      unfold blockWidth
      apply div_le_div_of_nonneg_left (by positivity) (mul_pos hqr hDr)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show D ≤ n by omega)) hqr.le
    have hnw : 0 ≤ blockWidth n Q q := by unfold blockWidth; positivity
    apply intervalIntegral.integral_mono_interval (neg_le_neg hwidth) (by linarith only [hnw]) hwidth
    · exact Filter.Eventually.of_forall (fun _ => norm_nonneg _)
    · apply Continuous.intervalIntegrable
      unfold S U primeSum kernel phase
      fun_prop
  have hr2 := Complex.re_le_norm
    (GoldbachBlockGeometry.majorContribution Q n (integrand L D n) - model)
  rw [Complex.sub_re] at hr2
  have hstep := hr2.trans h'
  rw [hreal] at hstep
  linarith

/-! ### The cutoff and the window sum -/

-- Adapted from `CentralNarrow.small_cutoff` of the accepted proof of
-- `Conjectures.Cuts.Task44cc050b744ef62ef57cacb7`.
theorem small_cutoff (Q : ℕ → ℕ)
    (hQ : ∀ n ≥ 2, (Q n : ℝ) ≤ (4 * Real.log n)^2) :
    ∀ᶠ n in atTop, 12 * (Q n)^2 < n := by
  have hlog : Tendsto (fun n : ℕ => (Real.log n)^4 / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast, Real.rpow_one] using
      ((isLittleO_log_rpow_rpow_atTop (4:ℕ) (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [hlog.eventually_lt_const (by norm_num : (0:ℝ)<1/4096),
    eventually_ge_atTop (2:ℕ)] with n h hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  change (Real.log n)^4 / (n : ℝ) < 1/4096 at h
  have h₁ := (div_lt_iff₀ hn').mp h
  have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg (Q n) (α := ℝ)) (hQ n hn) 2
  exact_mod_cast (show 12 * (Q n : ℝ)^2 < n by nlinarith only [h₁,h₂,hn'])

-- Copied from `DyadicCentralMajor.central_window_sum` of the accepted proof of
-- `Conjectures.Cuts.Task44cc050b744ef62ef57cacb7`.
theorem central_window_sum (n : ℕ) (hn : 4 ≤ n) (t : ℝ) :
    (∑ p ∈ range (n+1), ((cw n p : ℝ) : ℂ) * phase ((p:ℝ)*t)) =
    BulkCircle.S ((n+2)/3 - 1) (n-2*((n+2)/3)) t := by
  let c := (n+2)/3
  let d := n-2*c
  let f (p : ℕ) : ℂ := (primeWeight p : ℂ) * phase ((p:ℝ)*t)
  have hc : 1 ≤ c := by dsimp [c]; omega
  have hu : c+d = 2*n/3 := by dsimp [c,d]; omega
  have hge : c ≤ c+d+1 := by omega
  have hS : BulkCircle.S (c-1) d t = ∑ p ∈ Ico c (c+d+1), f p := by
    rw [Finset.sum_Ico_eq_sub _ hge]
    dsimp only [BulkCircle.S,primeSum,f]
    rw [show c-1+d+1+1=c+d+1 by omega, show c-1+1=c by omega]
  change _ = BulkCircle.S (c-1) d t
  rw [hS]
  have hset : ((range (n+1)).filter fun p => n ≤ 3*p ∧ 3*p ≤ 2*n) = Ico c (c+d+1) := by
    ext p
    simp only [mem_filter,mem_range,mem_Ico]
    rw [show c+d+1=(2*n)/3+1 by omega]
    dsimp only [c]
    omega
  rw [←hset,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hc1 : n ≤ 3*p <;> by_cases hc2 : 3*p ≤ 2*n <;> by_cases hp' : p.Prime <;>
    simp [hc1,hc2,hp',f,primeWeight,cw]

/-! ### The eventual bound -/

theorem eventual_major_upper (C : ℝ) (hC : 1 < C) :
    ∀ᶠ n : ℕ in atTop, 2 ∣ n → (∀ p, p.Prime → p ∣ n → p = 2) →
      (majorContribution (Polylog.cutoff 2 n) n
        (BulkCircle.integrand ((n+2)/3 - 1) (n-2*((n+2)/3)) n)).re ≤ C * (n : ℝ) := by
  obtain ⟨M,hM,hpre⟩ := Polylog.uniform_prefix_error 2 8 (by decide)
  let C0 : ℝ := 2048000 * (4^2)^4
  have hlim := (Polylog.envelope_saving 2 8 M).const_mul C0
  simp only [mul_zero] at hlim
  have hsmall := small_cutoff (Polylog.cutoff 2) (fun n hn => Polylog.cutoff_le_log 2 hn)
  have hδ : 0 < C - 29/36 := by linarith
  filter_upwards [hpre, hlim.eventually_lt_const (by linarith : (0:ℝ) < (C - 29/36)/2),
    hsmall, eventually_ge_atTop (24:ℕ),
    eventually_ge_atTop (⌈(29:ℝ)/(6*(C - 29/36))⌉₊ + 1)] with n hp herr hs hn hnδ
  intro hn2 hdiv
  set L := (n+2)/3 - 1
  set D := n - 2*((n+2)/3)
  let Q := Polylog.cutoff 2 n
  have hQ : 1 ≤ Q := pow_pos (Nat.log_pos (by decide : 1<2) (by omega : 2≤n+2)) _
  have hQ2 : 2 ≤ Q := by
    have h2 : 2 ≤ Nat.log 2 (n+2) := Nat.le_log_of_pow_le (by decide) (by omega)
    dsimp [Q, Polylog.cutoff]
    nlinarith
  change 12*Q^2 < n at hs
  have hND : n ≤ 6*D := by dsimp [D]; omega
  have hD0 : 0 < D := by dsimp [D]; omega
  have hL : 0<L := by dsimp [L]; omega
  have hux : L+D+1 ≤ n := by dsimp [L,D]; omega
  have hmode : n = D+2*(L+1) := by dsimp [L,D]; omega
  have hsep : 2*Q^2<n := by omega
  have hdis : 2*Q ≤ n := by
    have hq2 : Q ≤ Q^2 := Nat.le_self_pow (by decide : 2≠0) Q
    omega
  have hD3 : 3*D ≤ n := by dsimp [D]; omega
  let env := Polylog.errorEnvelope 2 8 M n
  have hE : 0 ≤ env := by unfold env Polylog.errorEnvelope; positivity
  have hmodel := model_le n Q D hQ2 hdis hn2 hdiv
  have happ := major_re_le (by omega : n ≤ 64*D) hL hux hmode hsep hQ hE hp
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) Q)
    (Polylog.cutoff_le_log 2 (by omega : 2 ≤ n)) 4
  have hcomp : (Q:ℝ)^4 ≤ (4^2)^4 * (Real.log n)^8 := by
    calc
      _ ≤ ((4 * Real.log n)^2)^4 := hpow
      _ = _ := by ring
  have hnr : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  change C0 * (((Real.log n)^8*env)/(n:ℝ)) < (C - 29/36)/2 at herr
  rw [← mul_div_assoc, div_lt_iff₀ hnr] at herr
  dsimp [C0] at herr
  have hcost := mul_le_mul_of_nonneg_right hcomp hE
  have hlow : (29:ℝ)/12 ≤ (C - 29/36)/2 * n := by
    have hceil : (29:ℝ)/(6*(C - 29/36)) ≤ n := by
      calc (29:ℝ)/(6*(C - 29/36)) ≤ ⌈(29:ℝ)/(6*(C - 29/36))⌉₊ := Nat.le_ceil _
        _ ≤ n := by exact_mod_cast (by omega : ⌈(29:ℝ)/(6*(C-29/36))⌉₊ ≤ n)
    have hmul := (div_le_iff₀ (by positivity : (0:ℝ) < 6*(C - 29/36))).mp hceil
    linarith
  have hD3r : (D:ℝ) ≤ (n:ℝ)/3 := by
    have h : (3:ℝ)*(D:ℝ) ≤ n := by exact_mod_cast hD3
    linarith
  nlinarith only [happ, hmodel, herr, hcost, hlow, hD3r, hnr]

theorem integrand_continuous (L D n : ℕ) : Continuous (integrand L D n) := by
  unfold integrand S primeSum phase; fun_prop

theorem integrand_eq (n : ℕ) (hn : 4 ≤ n) (t : ℝ) :
    integrand ((n+2)/3-1) (n-2*((n+2)/3)) n t =
      (∑ p ∈ range (n+1), ((cw n p : ℝ) : ℂ) * phase ((p:ℝ)*t))^2 * phase (-(n:ℝ)*t) := by
  unfold integrand
  rw [central_window_sum n hn]

theorem full_integral_re (n : ℕ) (hn : 4 ≤ n) :
    0 ≤ (∫ t in (0:ℝ)..1, integrand ((n+2)/3-1) (n-2*((n+2)/3)) n t).re := by
  have h := full_re_nonneg n
  rw [show (fun t => integrand ((n+2)/3-1) (n-2*((n+2)/3)) n t) =
      (fun t => (∑ p ∈ range (n+1), ((cw n p : ℝ) : ℂ) * phase ((p:ℝ)*t))^2 *
        phase (-(n:ℝ)*t)) from funext (integrand_eq n hn)]
  exact h

end Conjectures.Cuts.Task84c9f42c427af1feae443ea3_aux

open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open Conjectures.Cuts.Task84c9f42c427af1feae443ea3_aux in
theorem Conjectures.Cuts.Task84c9f42c427af1feae443ea3 : have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) => if x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * x2 ∧ Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → Set ℝ := fun (x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x3 x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - ↑x7 / ↑x6| ≤ ↑(x3 x4) / (↑x6 * ↑x4)}; have x5 : ℕ → ℝ → ℂ := fun (x5 : ℕ) (x6 : ℝ) => (∑ x7 ∈ Finset.range (x5 + (1 : ℕ)), ↑(x2 x5 x7) * x1 (↑x7 * x6)) ^ (2 : ℕ) * x1 (-↑x5 * x6); ∀ (x6 : ℝ),   (0 : ℝ) < x6 →     ¬x6 ≤ (1 : ℝ) →       ∃ (x9 : ℕ),         ∀ x10 ≥ x9,           have x12 : ℕ := (2 : ℕ) ^ x10;           -(x6 * ↑x12) ≤ (intervalIntegral ((x4 x12)ᶜ.indicator (x5 x12)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume).re := by
  intro E W Q A F
  intro x6 hx6 hx6'
  have hC : 1 < x6 := not_le.mp hx6'
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (eventual_major_upper x6 hC)
  refine ⟨max N 4, ?_⟩
  intro k hk n
  have hk4 : 4 ≤ k := (le_max_right N 4).trans hk
  have hkn : k < n := by
    dsimp [n]
    exact Nat.lt_two_pow_self
  have hnN : N ≤ n := (le_max_left N 4).trans (hk.trans hkn.le)
  have hn4 : 4 ≤ n := by
    dsimp [n]
    calc (4:ℕ) ≤ 2^4 := by decide
      _ ≤ 2^k := Nat.pow_le_pow_right (by decide) hk4
  have he : Even n := by
    dsimp [n]
    exact even_two.pow_of_ne_zero (by omega : k ≠ 0)
  have hn2 : 2 ∣ n := he.two_dvd
  have hdiv : ∀ p, p.Prime → p ∣ n → p = 2 := by
    intro p hp hd
    have hd2 : p ∣ 2 := hp.dvd_of_dvd_pow hd
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd2
    have hge := hp.two_le
    omega
  have h := hN n hnN hn2 hdiv
  have hfun : F n = BulkCircle.integrand ((n+2)/3-1) (n-2*((n+2)/3)) n := by
    funext t
    exact (integrand_eq n hn4 t).symm
  have hfull := full_integral_re n hn4
  have hmain : intervalIntegral ((A n)ᶜ.indicator (F n)) (0:ℝ) (1:ℝ)
      MeasureTheory.MeasureSpace.volume =
      (∫ t in (0:ℝ)..1, BulkCircle.integrand ((n+2)/3-1) (n-2*((n+2)/3)) n t) -
        GoldbachBlockGeometry.majorContribution (GoldbachMajorArc.Polylog.cutoff 2 n) n
          (BulkCircle.integrand ((n+2)/3-1) (n-2*((n+2)/3)) n) := by
    rw [hfun]
    exact compl_integral _ _ _ (integrand_continuous _ _ _)
  rw [hmain, Complex.sub_re]
  linarith
