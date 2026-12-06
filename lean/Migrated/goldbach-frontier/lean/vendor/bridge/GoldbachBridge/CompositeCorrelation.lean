import GoldbachBridge.AveragedCutoff
import GoldbachBridge.Hinge
import Mathlib.Analysis.Calculus.Deriv.Polynomial

namespace GoldbachBridge.RoughReflection

open Finset ArithmeticFunction
open scoped Classical

/-- A short affine Möbius test on the units of the wheel. -/
noncomputable def affineClip (W T : ℕ) (s : ℝ) (n : ℕ) : ℝ :=
  if n.Coprime W then
    ∑ d ∈ n.divisors, if d ≤ T then (moebius d : ℝ) * (1 - s * Real.log d) else 0
  else 0

theorem affineClip_prime {p W T : ℕ} (hp : p.Prime) (hw : p.Coprime W)
    (ht : 1 ≤ T) (htp : T < p) (s : ℝ) : affineClip W T s p = 1 := by
  rw [affineClip, if_pos hw, hp.divisors, sum_insert (by simp [hp.ne_one.symm]), sum_singleton]
  simp [ht, not_le.mpr htp]

/-- The ordered-pair sum at a fixed target, allowing unrelated weights on the two sides. -/
noncomputable def reflectedSum (N : ℕ) (f g : ℕ → ℝ) : ℝ :=
  ∑ n ∈ central N, f n * g (N-n)

noncomputable def primeIndicator (n : ℕ) : ℝ := if n.Prime then 1 else 0

noncomputable def compositePart (f : ℕ → ℝ) (n : ℕ) : ℝ := if n.Prime then 0 else f n

theorem reflectedSum_comm (N : ℕ) (f g : ℕ → ℝ) :
    reflectedSum N f g = reflectedSum N g f := by
  apply sum_nbij' (fun n => N-n) (fun n => N-n)
    (fun n hn => (central_reflect N n hn).2) (fun n hn => (central_reflect N n hn).2)
    (fun n hn => Nat.sub_sub_self (central_reflect N n hn).1)
    (fun n hn => Nat.sub_sub_self (central_reflect N n hn).1)
  intro n hn
  rw [Nat.sub_sub_self (central_reflect N n hn).1, mul_comm]

/-- Two prime-normalized tests express the exact prime-pair count as
three short correlations and a correlation supported on two composites. -/
theorem composite_correlation_identity (N : ℕ) (f g : ℕ → ℝ)
    (hf : ∀ n ∈ central N, n.Prime → f n = 1)
    (hg : ∀ n ∈ central N, n.Prime → g n = 1) :
    reflectedSum N primeIndicator primeIndicator =
      reflectedSum N (compositePart f) (compositePart g) +
      reflectedSum N primeIndicator g + reflectedSum N f primeIndicator - reflectedSum N f g := by
  unfold reflectedSum
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  have hm := (central_reflect N n hn).2
  by_cases hp : n.Prime <;> by_cases hq : (N-n).Prime <;>
    simp_all [primeIndicator, compositePart]

theorem affine_composite_correlation (N W T U : ℕ) (s t : ℝ) (hT : 1 ≤ T) (hU : 1 ≤ U)
    (h : ∀ p ∈ central N, p.Prime → p.Coprime W ∧ T < p ∧ U < p) :
    let f := affineClip W T s
    let g := affineClip W U t
    reflectedSum N primeIndicator primeIndicator =
      reflectedSum N (compositePart f) (compositePart g) + reflectedSum N primeIndicator g +
      reflectedSum N f primeIndicator - reflectedSum N f g := by
  apply composite_correlation_identity
  · intro p hm hp
    exact affineClip_prime hp (h p hm hp).1 hT (h p hm hp).2.1 s
  · intro p hm hp
    exact affineClip_prime hp (h p hm hp).1 hU (h p hm hp).2.2 t

theorem goldbach_of_reflected_pos {N : ℕ} (h : 0 < reflectedSum N primeIndicator primeIndicator) :
    ∃ p q : ℕ, p ∈ central N ∧ q ∈ central N ∧ p.Prime ∧ q.Prime ∧ p+q = N := by
  by_contra hnone
  apply h.ne'
  apply sum_eq_zero
  intro p hp
  have hq := central_reflect N p hp
  by_cases hpp : p.Prime
  · have hnq : ¬(N-p).Prime :=
      fun hqp => hnone ⟨p, N-p, hp, hq.2, hpp, hqp, Nat.add_sub_of_le hq.1⟩
    simp [primeIndicator, hnq]
  · simp [primeIndicator, hpp]

/-- A pointwise lower bound for the composite correlation and bounds for
the three short terms give two actual primes. The three errors can differ. -/
theorem goldbach_of_composite_correlation {N : ℕ} (f g : ℕ → ℝ)
    (hf : ∀ n ∈ central N, n.Prime → f n = 1)
    (hg : ∀ n ∈ central N, n.Prime → g n = 1)
    (H a b e₁ e₂ e₃ : ℝ)
    (h₁ : b*H - e₁ ≤ reflectedSum N primeIndicator g)
    (h₂ : a*H - e₂ ≤ reflectedSum N f primeIndicator)
    (h₃ : reflectedSum N f g ≤ a*b*H + e₃)
    (hgap : e₁ + e₂ + e₃ - (a+b-a*b)*H < reflectedSum N (compositePart f) (compositePart g)) :
    ∃ p q : ℕ, p ∈ central N ∧ q ∈ central N ∧ p.Prime ∧ q.Prime ∧ p+q = N := by
  apply goldbach_of_reflected_pos
  rw [composite_correlation_identity N f g hf hg]
  linarith

/-- The prime-only one-sided endpoint with an arbitrary row, model and short test. -/
theorem rough_composite_correlation (N : ℕ) (A F E : ℕ → ℝ) :
    reflectedSum N primeIndicator primeIndicator =
      reflectedSum N (primeIndicator + A) primeIndicator - reflectedSum N F primeIndicator -
      reflectedSum N (A-F) (primeIndicator-E) - reflectedSum N (A-F) E := by
  unfold reflectedSum
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- Pricing the triple sector at 0.784504 leaves a sufficient bound 0.118
for its exact complement, including a finite error allowance. -/
theorem goldbach_of_priced_triples {N : ℕ} (A F E strip B₃ : ℕ → ℝ) (H e₁ e₂ e₃ : ℝ)
    (hH : 0 < H)
    (hmain : (90272/100000 : ℝ)*H - e₁ ≤ reflectedSum N (primeIndicator+A) primeIndicator -
      reflectedSum N F primeIndicator - reflectedSum N (A-F) E)
    (hstrip : reflectedSum N strip B₃ ≤ (784504/1000000 : ℝ)*H + e₂)
    (hrest : reflectedSum N (A-F) (primeIndicator-E) - reflectedSum N strip B₃ ≤
      (118/1000 : ℝ)*H + e₃)
    (herr : e₁+e₂+e₃ ≤ (1/5000 : ℝ)*H) :
    ∃ p q : ℕ, p ∈ central N ∧ q ∈ central N ∧ p.Prime ∧ q.Prime ∧ p+q = N := by
  apply goldbach_of_reflected_pos
  rw [rough_composite_correlation N A F E]
  linarith

/-- The exact bilinear expansion behind the Liouville transfer, valid for
either choice of the two signs and arbitrary real local weights. -/
theorem reflected_parity_transfer (N : ℕ) (l f g : ℕ → ℝ) (a b : ℝ) (ha : a^2 = 1) (hb : b^2 = 1) :
    let D := fun n => (1+a*l n)*f n
    let D' := fun n => (1+b*l n)*g n
    reflectedSum N (l*f) (l*g) = a*b*(reflectedSum N D D' - reflectedSum N D g -
      reflectedSum N f D' + reflectedSum N f g) := by
  intro D D'
  unfold reflectedSum
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  dsimp [D, D']
  calc
    _ = a^2*b^2*(l n*f n*(l (N-n)*g (N-n))) := by rw [ha, hb]; ring
    _ = _ := by ring

/-- Splitting off two finite lower-order corrections retains the two short
correlations that calibrate their contributions in the arithmetic pairing. -/
theorem reflected_low_factor_corrections (N : ℕ) (f g r s : ℕ → ℝ) :
    let P := primeIndicator
    reflectedSum N (f-P) (g-P) =
      reflectedSum N (f-P-r) (g-P-s) + reflectedSum N r g + reflectedSum N f s -
      reflectedSum N r P - reflectedSum N P s - reflectedSum N r s := by
  intro P
  unfold reflectedSum
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  simp only [Pi.sub_apply]
  ring

/-- At the physical midpoint this separates the sharp test from the
centered logarithmic hinge, including exact threshold ties. -/
theorem affine_midpoint_split (n : ℕ) (c s : ℝ) :
    divisorFunctional n (fun x => if x ≤ c then 1 - s*x else 0) =
      (1-s*c) * divisorFunctional n (fun x => if x ≤ c then 1 else 0) +
      s * divisorFunctional n (fun x => max (c-x) 0) := by
  unfold divisorFunctional
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : Real.log d ≤ c
  · simp only [h, if_true, max_eq_left (sub_nonneg.mpr h)]
    ring
  · simp [h, max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]

/-- Complementary divisor pairing kills the sharp half at even squarefree parity. -/
theorem even_midpoint_clip {n T : ℕ} (hn : 1 < n) (hs : Squarefree n) (hmu : moebius n = 1)
    (lo : T*T < n) (hi : n < (T+1)*(T+1)) : clipMu (T+1) n = 0 := by
  have h := even_divisor_middle_strip hn hs hmu T lo
  have hz : (∑ d ∈ n.divisors, if T < d ∧ T < n/d then moebius d else 0) = 0 := by
    refine sum_eq_zero fun d hd => ?_
    have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have ht := midpoint_pair_test (a := d) (b := n/d) (T := T) (by simpa only [he] using lo)
      (by simpa only [he] using hi)
    exact if_neg (fun hh => (not_lt.mpr (ht.mp hh.1)) hh.2)
  omega

/-- A polynomial moment at the physical midpoint splits into two complementary
divisor halves. The Möbius sign of the original integer selects their parity. -/
theorem polynomial_midpoint_fold {n j : ℕ} (hn : 0 < n) (hs : Squarefree n) (hj : 0 < j) :
    let c := Real.log n / 2
    divisorFunctional n (fun x => (c-x)^j) =
      (1 + (-1 : ℝ)^j * muReal n) * divisorFunctional n (fun x => (max (c-x) 0)^j) := by
  intro c
  let F (d : ℕ) := muReal d * (max (c-Real.log d) 0)^j
  have hc : ∀ d ∈ n.divisors, c - Real.log ((n/d : ℕ) : ℝ) = -(c - Real.log d) := by
    intro d hd
    have hdv := Nat.dvd_of_mem_divisors hd
    have hdpos := Nat.pos_of_mem_divisors hd
    have hkpos := Nat.div_pos (Nat.le_of_dvd hn hdv) hdpos
    have he : (d : ℝ) * ((n/d : ℕ) : ℝ) = n := by exact_mod_cast Nat.mul_div_cancel' hdv
    have hl := Real.log_mul (Nat.cast_ne_zero.mpr hdpos.ne') (Nat.cast_ne_zero.mpr hkpos.ne')
    rw [he] at hl
    dsimp [c]
    linarith
  have hsq : muReal n ^ 2 = 1 := by
    unfold muReal
    exact_mod_cast moebius_sq_eq_one_of_squarefree hs
  have hpow (x : ℝ) : x^j = (max x 0)^j + (-1 : ℝ)^j * (max (-x) 0)^j := by
    by_cases h : 0 ≤ x
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h), zero_pow hj.ne']
    · have hx := le_of_not_ge h
      rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_pow hj.ne', zero_add,
        ← mul_pow]; simp
  calc
    _ = ∑ d ∈ n.divisors, (F d + ((-1 : ℝ)^j * muReal n) * F (n/d)) := by
      refine sum_congr rfl fun d hd => ?_
      have hm : muReal (n/d) = muReal n * muReal d := by
        unfold muReal
        exact_mod_cast moebius_complement hs (Nat.dvd_of_mem_divisors hd)
      dsimp only [F]
      rw [hpow, hc d hd, hm]
      linear_combination -((-1 : ℝ)^j * muReal d * (max (-(c-Real.log d)) 0)^j) * hsq
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, Nat.sum_div_divisors]
      change _ = (1 + _) * (∑ d ∈ n.divisors, F d)
      ring

/-- On odd squarefree composites the centered hinge vanishes. -/
theorem odd_midpoint_hinge {n : ℕ} (hn : 1 < n) (hs : Squarefree n)
    (hc : ¬ n.Prime) (hmu : moebius n = -1) :
    divisorFunctional n (fun x => max (Real.log n / 2 - x) 0) = 0 := by
  have hz : ∑ d ∈ n.divisors, muReal d = 0 := by
    unfold muReal
    exact_mod_cast (show ∑ d ∈ n.divisors, moebius d = 0 by
      rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta]; simp [hn.ne'])
  have hv : vonMangoldt n = 0 := vonMangoldt_eq_zero_iff.mpr
    (fun hh => hc (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs, hh⟩))
  have hlog : ∑ d ∈ n.divisors, muReal d * Real.log d = 0 := by
    simpa only [hv, neg_zero, muReal, ArithmeticFunction.log_apply] using (sum_moebius_mul_log_eq (n := n))
  have hlinear : divisorFunctional n (fun x => Real.log n / 2-x) = 0 := by
    unfold divisorFunctional
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, hz, hlog, zero_mul, sub_zero]
  have h := polynomial_midpoint_fold (j := 1) (by omega : 0 < n) hs (by decide)
  simp only [pow_one, muReal, hmu, Int.cast_neg, Int.cast_one, mul_neg,
    mul_one, neg_neg, hlinear] at h
  linarith

/-- More independent differences than the degree annihilate every real polynomial. -/
theorem iterDiff_polynomial_zero (steps : List ℝ) (p : Polynomial ℝ)
    (h : p.natDegree < steps.length) (x : ℝ) : iterDiff steps p.eval x = 0 := by
  let D (i : ℕ) := Polynomial.derivative^[i] p
  have hderiv (i : ℕ) (_hi : i < steps.length) (y : ℝ) :
      HasDerivAt (D i).eval ((D (i+1)).eval y) y := by
    simpa [D, Function.iterate_succ_apply'] using (D i).hasDerivAt y
  have hz : D steps.length = 0 := Polynomial.iterate_derivative_eq_zero_of_degree_lt
    (lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast h))
  have hb := iterDiff_bound steps (fun i => (D i).eval) hderiv (M := 0) (by simp [hz]) x
  simpa [D] using hb

/-- The saturated parity contribution is exactly zero above the polynomial degree
on an actual squarefree product of distinct primes. -/
theorem high_parity_midpoint_zero (ps : List ℕ) {j : ℕ} (hj : 0 < j)
    (hsize : j < ps.length) (hp : ∀ p ∈ ps, p.Prime) (hd : ps.Nodup)
    (hs : Squarefree ps.prod) (hpar : (-1 : ℝ)^j * muReal ps.prod = 1) :
    divisorFunctional ps.prod (fun x => (max (Real.log ps.prod/2-x) 0)^j) = 0 := by
  let c := Real.log ps.prod / 2
  let p : Polynomial ℝ := (Polynomial.C c - Polynomial.X)^j
  have hdeg : p.natDegree ≤ j := by
    have h₁ : (Polynomial.C c - Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    simpa [p] using (Polynomial.natDegree_pow_le_of_le j h₁)
  have hzero := iterDiff_polynomial_zero (ps.map (fun t => Real.log (t : ℝ))) p
    (by simpa using hdeg.trans_lt hsize) 0
  have hplain := divisorFunctional_prime_list ps (n := 1) one_ne_zero hp hd
    (fun t _ => Nat.coprime_one_right t) p.eval
  simp only [Nat.mul_one, divisorFunctional, Nat.divisors_one, sum_singleton, muReal,
    moebius_apply_one, Int.cast_one, Nat.cast_one, Real.log_one, one_mul] at hplain
  have hsum : divisorFunctional ps.prod (fun x => (c-x)^j) = 0 := by
    rw [← hzero, ← hplain]
    simp [divisorFunctional, muReal, p]
  have hn : 0 < ps.prod := lt_of_le_of_ne (Nat.zero_le _) hs.ne_zero.symm
  have hfold := polynomial_midpoint_fold hn hs hj
  change divisorFunctional ps.prod (fun x => (c-x)^j) = _ at hfold
  rw [hsum, hpar] at hfold
  linarith

end GoldbachBridge.RoughReflection
