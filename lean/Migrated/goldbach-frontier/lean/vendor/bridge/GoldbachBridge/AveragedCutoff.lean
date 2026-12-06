import GoldbachBridge.RoughCofactorGram
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace GoldbachBridge.RoughReflection

open Finset ArithmeticFunction MeasureTheory
open scoped Classical

/-- A distribution over integer cutoffs replaces each divisor test by its
tail probability. The result includes divisors at the cutoff. -/
theorem cutoff_mixture {ι : Type*} (C : Finset ι) (w : ι → ℝ) (T : ι → ℕ) (n : ℕ) :
    ∑ i ∈ C, w i * (clipMu (T i + 1) n : ℝ) =
      ∑ d ∈ n.divisors, (moebius d : ℝ) * ∑ i ∈ C with d ≤ T i, w i := by
  unfold clipMu
  push_cast
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : d ≤ T i <;> simp [h, mul_comm]

/-- Averaging the entire original detector keeps one common cut in its
full and small-prime divisor sums. -/
theorem averaged_halfTail {ι : Type*} (C : Finset ι) (w : ι → ℝ) (T : ι → ℕ)
    (hw : ∑ i ∈ C, w i = 1) (z n : ℕ) :
    ∑ i ∈ C, w i * (halfTail z (T i) n : ℝ) =
      (signAt z n : ℝ) -
        (2 * (∑ d ∈ n.divisors, (moebius d : ℝ) * ∑ i ∈ C with d ≤ T i, w i) -
          ∑ d ∈ (smallCore z n).divisors, (moebius d : ℝ) * ∑ i ∈ C with d ≤ T i, w i) := by
  rw [← cutoff_mixture, ← cutoff_mixture]
  simp only [halfTail, halfApprox, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, mul_sub]
  simp_rw [← mul_assoc, mul_comm (w _) 2, mul_assoc]
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hw, one_mul]

/-- Index each nonzero Möbius coefficient by its distinct primes. The
input may have any prime exponents. -/
theorem moebius_divisors_powerset {n : ℕ} (hn : n ≠ 0) (F : ℕ → ℂ) :
    ∑ d ∈ n.divisors, (moebius d : ℂ) * F d =
      ∑ s ∈ n.primeFactors.powerset, (-1 : ℂ)^s.card * F (∏ p ∈ s, p) := by
  let m : Finset ℕ → ℕ := fun s => ∏ p ∈ s, p
  have hp (s : Finset ℕ) (hs : s ∈ n.primeFactors.powerset) : ∀ p ∈ s, p.Prime :=
    fun _ h => Nat.prime_of_mem_primeFactors (mem_powerset.mp hs h)
  have he (s : Finset ℕ) (hs : s ∈ n.primeFactors.powerset) : (m s).primeFactors = s :=
    Nat.primeFactors_prod (hp s hs)
  have hsub : n.primeFactors.powerset.image m ⊆ n.divisors := by
    intro d hd
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨(prod_dvd_prod_of_subset _ _ id (mem_powerset.mp hs)).trans
      n.prod_primeFactors_dvd, hn⟩
  calc
    _ = ∑ d ∈ n.primeFactors.powerset.image m, (moebius d : ℂ) * F d := by
      refine (sum_subset hsub fun d hd ho => ?_).symm
      suffices h : moebius d = 0 by simp [h]
      by_contra h
      have hsf := moebius_ne_zero_iff_squarefree.mp h
      exact ho (mem_image.mpr ⟨d.primeFactors,
        mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hn),
        Nat.prod_primeFactors_of_squarefree hsf⟩)
    _ = _ := by
      rw [sum_image (fun a ha b hb hab => (he a ha).symm.trans ((congrArg Nat.primeFactors hab).trans (he b hb)))]
      refine sum_congr rfl fun s hs => ?_
      change (moebius (∏ p ∈ s, p) : ℂ) * _ = _
      rw [isMultiplicative_moebius.map_prod_of_prime s (hp s hs)]
      simp [m, prod_congr rfl (fun p h => moebius_apply_prime (hp s hs p h))]

/-- Euler product of the divisor-frequency sum at every nonzero input,
with a completely free complex local multiplier on each distinct prime. -/
theorem moebius_frequency_product {n : ℕ} (hn : n ≠ 0) (v : ℕ → ℂ) :
    ∑ d ∈ n.divisors, (moebius d : ℂ) * ∏ p ∈ d.primeFactors, v p =
      ∏ p ∈ n.primeFactors, (1 - v p) := by
  rw [moebius_divisors_powerset hn, show (∏ p ∈ n.primeFactors, (1-v p)) =
    ∑ s ∈ n.primeFactors.powerset, ∏ p ∈ s, -v p by
      simp [sub_eq_add_neg, prod_one_add]]
  refine sum_congr rfl fun s hs => ?_
  rw [Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp)]
  simp [prod_neg]

/-- The unshifted logarithmic Fourier mode has one local factor per
distinct prime of the original integer. -/
theorem logarithmic_divisor_frequency {n : ℕ} (hn : n ≠ 0) (c : ℂ) :
    ∑ d ∈ n.divisors, (moebius d : ℂ) * Complex.exp (c * (Real.log (d : ℝ) : ℂ)) =
      ∏ p ∈ n.primeFactors, (1 - Complex.exp (c * (Real.log (p : ℝ) : ℂ))) := by
  rw [moebius_divisors_powerset hn, show (∏ p ∈ n.primeFactors,
    (1 - Complex.exp (c * (Real.log (p : ℝ) : ℂ)))) =
      ∑ s ∈ n.primeFactors.powerset, ∏ p ∈ s, -Complex.exp (c * (Real.log (p : ℝ) : ℂ)) by
        simp [sub_eq_add_neg, prod_one_add]]
  refine sum_congr rfl fun s hs => ?_
  have hp (p : ℕ) (h : p ∈ s) : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.prime_of_mem_primeFactors (mem_powerset.mp hs h)).ne_zero
  rw [Nat.cast_prod, Real.log_prod hp, Complex.ofReal_sum, mul_sum, Complex.exp_sum, prod_neg]

/-- Integration of each Fourier mode commutes with the finite divisor
expansion, including at integers divisible by prime squares. -/
theorem integrated_cutoff_product {n : ℕ} (hn : n ≠ 0) (w c : ℝ → ℂ)
    (h : ∀ d ∈ n.divisors, MeasureTheory.Integrable (fun t =>
      w t * Complex.exp (c t * (Real.log (d : ℝ) : ℂ)))) :
    ∑ d ∈ n.divisors, (moebius d : ℂ) * ∫ t : ℝ, w t * Complex.exp (c t * (Real.log (d : ℝ) : ℂ)) =
      ∫ t : ℝ, w t * ∏ p ∈ n.primeFactors, (1-Complex.exp (c t * (Real.log (p : ℝ) : ℂ))) := by
  simp_rw [← logarithmic_divisor_frequency hn, mul_sum]
  have eqint (t : ℝ) (d : ℕ) : w t * ((moebius d : ℂ) * Complex.exp (c t * (Real.log (d : ℝ) : ℂ))) =
      (moebius d : ℂ) * (w t * Complex.exp (c t * (Real.log (d : ℝ) : ℂ))) := by ring
  simp_rw [eqint]
  rw [MeasureTheory.integral_finsetSum n.divisors (fun d hd => (h d hd).const_mul (moebius d : ℂ))]
  simp_rw [MeasureTheory.integral_const_mul]

/-- The first-order gain for a marked small prime is capped by two at
every real frequency. -/
theorem local_frequency_gain (x : ℝ) :
    ‖1 - Complex.exp (Complex.I * (x : ℂ))‖ ≤ min 2 |x| := by
  refine le_min ?_ ?_
  · simpa only [norm_one, Complex.norm_exp_I_mul_ofReal, one_add_one_eq_two] using
      norm_sub_le (1 : ℂ) (Complex.exp (Complex.I * (x : ℂ)))
  · rw [norm_sub_rev]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- Taking a square root of the local majorant keeps its domination and
extracts a gain at a prime whose phase is small. -/
theorem frequency_sqrt_majorant {h a : ℝ} (hh : 0 ≤ h) (h₂ : h ≤ 2) (ha : h ≤ a) :
    h ≤ Real.sqrt (2*h) ∧ h ≤ Real.sqrt (a/2) * Real.sqrt (2*h) := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    nlinarith [mul_nonneg hh (sub_nonneg.mpr h₂)]
  · rw [← Real.sqrt_mul (by linarith : 0 ≤ a/2)]
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_nonneg hh (sub_nonneg.mpr ha)]

/-- A gain at a marked member survives multiplication by all other
nonnegative local frequency factors. -/
theorem marked_frequency_product {α : Type*} [DecidableEq α] (S : Finset α)
    {p : α} (hp : p ∈ S) (h b : α → ℝ) {g : ℝ} (hg : 0 ≤ g)
    (hh : ∀ q ∈ S, 0 ≤ h q) (hb : ∀ q ∈ S, h q ≤ b q) (hs : h p ≤ g*b p) :
    (∏ q ∈ S, h q) ≤ g * ∏ q ∈ S, b q := by
  have hrest : (∏ q ∈ S.erase p, h q) ≤ ∏ q ∈ S.erase p, b q :=
    Finset.prod_le_prod (fun q hq => hh q (mem_erase.mp hq).2)
      (fun q hq => hb q (mem_erase.mp hq).2)
  rw [← mul_prod_erase S h hp, ← mul_prod_erase S b hp, ← mul_assoc]
  exact mul_le_mul hs hrest (Finset.prod_nonneg fun q hq => hh q (mem_erase.mp hq).2)
    (mul_nonneg hg ((hh p hp).trans (hb p hp)))

/-- A quartic box charged only for its residual keeps its complete pair
score in the matched open sum. -/
theorem sameCut_retained_pairs (c : Cuts) (hc : c.S = c.T) (m : ℕ)
    (hw : m.Coprime c.W) (hf : furtherFactors c m = false) :
    openAt c m = pairProbe c.z c.T m := by
  simp [openAt, hw, hf, sameCut_longPair c hc]

/-- For complementary pairs, disjointness of the two short tests makes
the score equal to the total pair count plus the short-pair count. -/
theorem complementary_pair_score {α : Type*} (S : Finset α) (op : α ≃ α)
    (hs : S.map op.toEmbedding = S) (v : α → ℝ)
    (h : ∀ i ∈ S, v i * v (op i) = 0) :
    (∑ i ∈ S, (1-v i)*(1+2*v (op i))) = (S.card : ℝ) + ∑ i ∈ S, v i := by
  have hinv : (∑ i ∈ S, v (op i)) = ∑ i ∈ S, v i := by
    calc
      _ = ∑ i ∈ S.map op.toEmbedding, v i := by simp
      _ = _ := by rw [hs]
  calc
    _ = ∑ i ∈ S, (1-v i+2*v (op i)) := by
      refine sum_congr rfl fun i hi => ?_
      linear_combination -2 * h i hi
    _ = _ := by rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hinv]; simp; ring

/-- At even squarefree parity the only contribution to the doubled
clipped sum comes from the strict central interval of divisors. -/
theorem even_divisor_middle_strip {m : ℕ} (hm : 1 < m) (hs : Squarefree m)
    (hmu : moebius m = 1) (T : ℕ) (hT : T*T < m) :
    2 * clipMu (T+1) m =
      -(∑ d ∈ m.divisors, if T < d ∧ T < m/d then moebius d else 0) := by
  have h := clipMu_dual hm hs T
  rw [hmu, one_mul] at h
  have hsplit : (∑ d ∈ m.divisors, if T < m/d then moebius d else 0) =
      clipMu (T+1) m + ∑ d ∈ m.divisors, if T < d ∧ T < m/d then moebius d else 0 := by
    unfold clipMu
    rw [← sum_add_distrib]
    refine sum_congr rfl fun d hd => ?_
    have hfar (hdT : d ≤ T) : T < m/d := by
      by_contra! he
      have prod_le := Nat.mul_le_mul hdT he
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)] at prod_le
      omega
    by_cases hdT : d ≤ T
    · simp [hdT, hfar hdT, not_lt.mpr hdT]
    · simp [hdT, lt_of_not_ge hdT]
  rw [hsplit] at h
  omega

/-- At the floor of a strict geometric midpoint exactly one member of
each complementary divisor pair is short. -/
theorem midpoint_pair_test {a b T : ℕ} (lo : T*T < a*b) (hi : a*b < (T+1)*(T+1)) :
    T < a ↔ b ≤ T := by
  constructor
  · intro ha
    by_contra! hb
    exact (not_le_of_gt hi) (Nat.mul_le_mul ha hb)
  · intro hb
    by_contra! ha
    exact (not_le_of_gt lo) (Nat.mul_le_mul ha hb)

/-- With one large prime and even core parity, the complete midpoint
clip equals twice the clip of the small-prime core. -/
theorem single_large_midpoint_clip {p g T : ℕ} (hp : p.Prime) (hc : p.Coprime g)
    (hg : 1 < g) (hs : Squarefree g) (hmu : moebius g = 1)
    (lo : T*T < p*g) (hi : p*g < (T+1)*(T+1)) :
    clipMu (T+1) (p*g) = 2*clipMu (T+1) g := by
  have h := clipMu_dual hg hs T
  have hr : (∑ d ∈ g.divisors, if T < g/d then moebius d else 0) =
      clipMu (T/p+1) g := by
    unfold clipMu
    refine sum_congr rfl fun d hd => ?_
    have he : (g/d)*(p*d) = p*g := by
      rw [mul_left_comm, Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]
    have ht := midpoint_pair_test (a := g/d) (b := p*d) (T := T) (he ▸ lo) (he ▸ hi)
    have eq : T < g/d ↔ d ≤ T/p := ht.trans (by rw [Nat.le_div_iff_mul_le hp.pos, mul_comm])
    simp [eq]
  rw [hmu, one_mul, hr] at h
  rw [clipMu_prime_step hp hc]
  omega

/-- Five ordered logarithms with total twice the threshold. A fourth
long pair occurs exactly when the largest factor pairs with the least. -/
theorem quintic_long_pair_test (a b c d e T : ℝ) (ha : 0 < a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (ht : a+b+c+d+e = 2*T) :
    let hit := fun x : ℝ => if T < x then (1 : ℤ) else 0
    let count := hit (a+b) + hit (a+c) + hit (a+d) + hit (a+e) +
      hit (b+c) + hit (d+e) + hit (b+d) + hit (c+e) + hit (b+e) + hit (c+d)
    (3 < count ↔ T < a+e) ∧ (T < a+e → count = 4 ∧ 2*T < 3*e) := by
  let hit := fun x : ℝ => if T < x then (1 : ℤ) else 0
  change (3 < _ ↔ T < a+e) ∧ _
  have one (x y : ℝ) (hxy : x+y ≤ 2*T) : hit x + hit y ≤ 1 := by
    dsimp [hit]
    split_ifs <;> first | decide | linarith
  by_cases h : T < a+e
  · have hcd' : c+d ≤ T := by linarith
    have hab' : a+b ≤ T := by linarith
    have hac' : a+c ≤ T := by linarith
    have had' : a+d ≤ T := by linarith
    have hbc' : b+c ≤ T := by linarith
    have hbd' : b+d ≤ T := by linarith
    have hbe' : T < b+e := by linarith
    have hce' : T < c+e := by linarith
    have hde' : T < d+e := by linarith
    simp [h, not_lt.mpr hab', not_lt.mpr hac', not_lt.mpr had', not_lt.mpr hbc',
      not_lt.mpr hbd', not_lt.mpr hcd', hbe', hce', hde']
    linarith
  · have hab' : a+b ≤ T := by linarith
    have hac' : a+c ≤ T := by linarith
    have had' : a+d ≤ T := by linarith
    have h₁ := one (b+c) (d+e) (by linarith)
    have h₂ := one (b+d) (c+e) (by linarith)
    have h₃ := one (b+e) (c+d) (by linarith)
    dsimp [hit] at h₁ h₂ h₃
    simp [h, not_lt.mpr hab', not_lt.mpr hac', not_lt.mpr had']
    omega

/-- The prime-based upper sieve on the three-smaller-primes quartic box
costs less than five thousandths in the original normalization. -/
theorem quartic_prime_sieve_budget :
    4 / (6*(43/100 : ℝ)^2) * (Real.log (19/17))^3 < 5/1000 := by
  have h : Real.log (19/17) < (1113/10000 : ℝ) := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (x := (1113/10000 : ℝ)) (by norm_num) 4)
    norm_num [sum_range_succ, Nat.factorial]
  calc
    _ ≤ 4 / (6*(43/100 : ℝ)^2) * (1113/10000 : ℝ)^3 := by gcongr
    _ < _ := by norm_num

/-- Updating both cuts in the original finite pointwise identity preserves
the combined baseline and open sum, also after a normalized mixture. -/
theorem mixture_accounting {ι : Type*} (C : Finset ι) (weight : ι → ℝ)
    (hw : ∑ i ∈ C, weight i = 1) (T : ι → ℕ) (N : ℕ) (c : Cuts) :
    (∑ i ∈ C, weight i * (baseline N {c with T := T i, S := T i} +
      openLoss N {c with T := T i, S := T i})) = baseline N c + openLoss N c := by
  have h (i : ι) : baseline N {c with T := T i, S := T i} +
      openLoss N {c with T := T i, S := T i} = baseline N c + openLoss N c := by
    rw [← three_kept_eq_baseline_add_open, ← three_kept_eq_baseline_add_open]
  simp_rw [h]
  rw [← sum_mul, hw, one_mul]

/-- Any strict bound for the combined averaged loss yields prime
witnesses, allowing the pair and residual to be recombined on any box. -/
theorem goldbach_of_averaged_total {ι : Type*} (C : Finset ι) (weight : ι → ℝ)
    (hw : ∑ i ∈ C, weight i = 1) (T : ι → ℕ) {N : ℕ} (c : Cuts)
    (hyv : c.y ≤ c.v) (hvw : c.v ≤ c.w) (hwt : c.w ≤ c.terminal) (htz : c.terminal ≤ c.z)
    (hmargin : (∑ i ∈ C, weight i * (baseline N {c with T := T i, S := T i} +
      openLoss N {c with T := T i, S := T i})) + (discardedLoss N c : ℝ) <
      (excess (central N) N c.z c.y : ℝ)) :
    ∃ p q : ℕ, p ∈ central N ∧ q ∈ central N ∧ p.Prime ∧ q.Prime ∧ p+q = N := by
  have htotal := hmargin
  rw [mixture_accounting C weight hw T N c] at htotal
  have hwz := hwt.trans htz
  apply goldbach_of_loss_lt (central N) N c.z c.y (central_reflect N) (hyv.trans (hvw.trans hwz))
  rw [loss_add _ _ _ _ c.v _ hyv (hvw.trans hwz), loss_add _ _ _ _ c.w _ hvw hwz,
      loss_add _ _ _ _ c.terminal _ hwt htz]
  have hr (a b h : ℕ) : (loss (central N) N c.z a b : ℝ) ≤
      (kept (central N) N c.z a b h : ℝ) + (discarded (central N) N c.z a b h : ℝ) := by
    exact_mod_cast loss_le_kept_add (central N) N c.z a b h
  unfold discardedLoss at htotal
  push_cast at htotal
  exact_mod_cast (show (loss (central N) N c.z c.y c.v : ℝ) +
    ((loss (central N) N c.z c.v c.w : ℝ) + ((loss (central N) N c.z c.w c.terminal : ℝ) +
      (loss (central N) N c.z c.terminal c.z : ℝ))) < (excess (central N) N c.z c.y : ℝ) by
      linarith [hr c.y c.v 5, hr c.v c.w 4, hr c.w c.terminal 3, three_kept_eq_baseline_add_open N c])

/-- The finite Goldbach implication with the original row sums averaged
over matched cuts and the extra errors allowed in the compact reduction. -/
theorem goldbach_of_cutoff_mixture {ι : Type*} (C : Finset ι) (weight : ι → ℝ)
    (hw : ∑ i ∈ C, weight i = 1) (T : ι → ℕ) {N : ℕ} (c : Cuts) {U e₁ e₂ : ℝ} (hU : 0 < U)
    (hyv : c.y ≤ c.v) (hvw : c.v ≤ c.w) (hwt : c.w ≤ c.terminal) (htz : c.terminal ≤ c.z)
    (hstart : (6059/5000 : ℝ)*U ≤ (excess (central N) N c.z c.y : ℝ))
    (hbase : (∑ i ∈ C, weight i * baseline N {c with T := T i, S := T i}) +
      (discardedLoss N c : ℝ) ≤ (10333/10000 : ℝ)*U + e₁)
    (hopen : (∑ i ∈ C, weight i * openLoss N {c with T := T i, S := T i}) ≤
      (172/1000 : ℝ)*U + e₂)
    (herr : e₁ + e₂ ≤ (3/1000 : ℝ)*U) :
    ∃ p q : ℕ, p ∈ central N ∧ q ∈ central N ∧ p.Prime ∧ q.Prime ∧ p+q = N := by
  apply goldbach_of_averaged_total C weight hw T c hyv hvw hwt htz
  simp_rw [mul_add]
  rw [sum_add_distrib]
  linarith

end GoldbachBridge.RoughReflection
