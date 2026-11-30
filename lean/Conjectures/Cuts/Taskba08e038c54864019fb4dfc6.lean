import Mathlib

/-!
Cut `L-goldbach-cut-ba08e038c54864019fb4dfc6` (route `exceptions`): large range, `x3 > 1`.

Method.  Fix the polynomial `P` with `3 ≤ P.natDegree` and a real `x3 > 1`, and take
`ε = x3 - 1 > 0`.  The pair-collision bound (adapted from the accepted proof of
`Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b`, itself built on the divisor estimate and the
difference-polynomial count of `Conjectures.Cuts.Task733b3154d864a8789ba8886e`) gives a constant
`C > 0` with
`#{(a,b,c,d) ∈ A^4 : P a + P b = P c + P d} ≤ C · M^ε · |A|^2`
for every `A ⊆ Finset.Icc 1 M`, `M ≥ 2`.  Freezing the first coordinate on each side of a triple
collision (the Cauchy–Schwarz shift argument `triple_le`, adapted from the accepted proof of
`Conjectures.Cuts.Taskc1374e5a144c390fd55782fc`) bounds the number of equal-sum triples, and a
fortiori the non-permutation ones counted in the statement, by `|A|^2 · pairs ≤ C · M^ε · |A|^4`.
Since `|A| ≤ M` and `M^ε · M = M^{x3}`, this is `≤ C · M^{x3} · |A|^3` when `P.natDegree ≠ 3`
(the exponent in the statement is then `3`), and `≤ C · M^{x3} · |A|^4` when `P.natDegree = 3`
(the exponent is then `4`), because `M^ε ≤ M^{x3}`.  The constant `C` depends only on `P` and `x3`.

Self-contained: Mathlib only (the cited accepted `Cuts` modules are not on the site's verified
module list, so their lemmas are reproduced here under the auxiliary namespace).
-/

namespace Conjectures.Cuts.Taskba08e038c54864019fb4dfc6_aux

open Finset Polynomial Classical
open scoped BigOperators

private lemma succ_le_mul_pow {a : ℝ} (ha : 1 < a) (e : ℕ) :
    (e + 1 : ℝ) ≤ max 1 (1 / (a - 1)) * a ^ e := by
  have ht : 0 < a - 1 := by linarith
  have h1 : 1 + (e : ℝ) * (a - 1) ≤ a ^ e := by
    have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ a - 1) e
    simpa [add_sub_cancel] using this
  have hC1 : 1 ≤ max 1 (1 / (a - 1)) := le_max_left _ _
  have hCt : 1 ≤ max 1 (1 / (a - 1)) * (a - 1) :=
    (div_le_iff₀ ht).mp (le_max_right _ _)
  have he : (e : ℝ) ≤ max 1 (1 / (a - 1)) * (a - 1) * (e : ℝ) := by
    have := mul_le_mul_of_nonneg_right hCt (Nat.cast_nonneg e)
    linarith
  calc (e + 1 : ℝ) ≤ max 1 (1 / (a - 1)) + max 1 (1 / (a - 1)) * (a - 1) * (e : ℝ) := by
        linarith
    _ = max 1 (1 / (a - 1)) * (1 + (e : ℝ) * (a - 1)) := by ring
    _ ≤ max 1 (1 / (a - 1)) * a ^ e :=
        mul_le_mul_of_nonneg_left h1 (le_trans zero_le_one hC1)

private lemma succ_le_two_pow (e : ℕ) : (e + 1 : ℝ) ≤ (2 : ℝ) ^ e := by
  calc (e + 1 : ℝ) = 1 + (e : ℝ) * 1 := by ring
    _ ≤ (1 + 1 : ℝ) ^ e := one_add_mul_le_pow (by norm_num) e
    _ = (2 : ℝ) ^ e := by norm_num

theorem divisor_bound :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  intro ε hε
  have ha : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have hC0ex : ∃ C0 : ℝ, 1 ≤ C0 ∧ ∀ e : ℕ, (e + 1 : ℝ) ≤ C0 * ((2 : ℝ) ^ ε) ^ e :=
    ⟨max 1 (1 / ((2 : ℝ) ^ ε - 1)), le_max_left _ _, fun e => succ_le_mul_pow ha e⟩
  obtain ⟨C0, hC0, hC0e⟩ := hC0ex
  set P : ℕ := ⌈(2 : ℝ) ^ (ε⁻¹)⌉₊
  refine ⟨C0 ^ P, pow_pos (lt_of_lt_of_le zero_lt_one hC0) P, ?_⟩
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Nat.divisors_zero, Real.zero_rpow hε.ne']
  have hcard : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.card_divisors hn
  have hper : ∀ p ∈ n.primeFactors,
      ((n.factorization p + 1 : ℕ) : ℝ) ≤
        (if (p : ℝ) ^ ε < 2 then C0 else 1) * ((p : ℝ) ^ ε) ^ n.factorization p := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have hpa : (2 : ℝ) ^ ε ≤ (p : ℝ) ^ ε :=
      Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp2) hε.le
    by_cases h : (p : ℝ) ^ ε < 2
    · simp only [h, ↓reduceIte]
      have h1 := hC0e (n.factorization p)
      have h2 : ((2 : ℝ) ^ ε) ^ n.factorization p ≤ ((p : ℝ) ^ ε) ^ n.factorization p :=
        pow_le_pow_left₀ (le_trans zero_le_one ha.le) hpa _
      simpa using h1.trans (mul_le_mul_of_nonneg_left h2 (le_trans zero_le_one hC0))
    · simp only [h, ↓reduceIte, one_mul]
      have h2 : (2 : ℝ) ^ n.factorization p ≤ ((p : ℝ) ^ ε) ^ n.factorization p :=
        pow_le_pow_left₀ (by norm_num) (le_of_not_gt h) _
      simpa using (succ_le_two_pow (n.factorization p)).trans h2
  have h1 : (n.divisors.card : ℝ) ≤
      ∏ p ∈ n.primeFactors,
        ((if (p : ℝ) ^ ε < 2 then C0 else 1) * ((p : ℝ) ^ ε) ^ n.factorization p) := by
    rw [hcard]
    exact Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg _) hper
  have h2 : ∏ p ∈ n.primeFactors, (if (p : ℝ) ^ ε < 2 then C0 else 1) ≤ C0 ^ P := by
    rw [← Finset.prod_filter, Finset.prod_const]
    refine pow_le_pow_right₀ hC0 ?_
    have hsub : n.primeFactors.filter (fun p : ℕ => (p : ℝ) ^ ε < 2) ⊆ Finset.range P := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_range]
      have hlt : (p : ℝ) < (2 : ℝ) ^ (ε⁻¹) :=
        (Real.lt_rpow_inv_iff_of_pos (Nat.cast_nonneg p) (by norm_num : (0 : ℝ) ≤ 2) hε).mpr hp.2
      exact Nat.lt_ceil.mpr hlt
    exact (Finset.card_le_card hsub).trans (le_of_eq (Finset.card_range P))
  have h3 : ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ n.factorization p = (n : ℝ) ^ ε := by
    have hcongr : ∀ p ∈ n.primeFactors,
        ((p : ℝ) ^ ε) ^ n.factorization p = ((p : ℝ) ^ n.factorization p) ^ ε := by
      intro p hp
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      rw [← Real.rpow_natCast ((p : ℝ) ^ ε) (n.factorization p),
        ← Real.rpow_mul hp0 ε (n.factorization p : ℝ),
        ← Real.rpow_natCast (p : ℝ) (n.factorization p),
        ← Real.rpow_mul hp0 (n.factorization p : ℝ) ε, mul_comm]
    rw [Finset.prod_congr rfl hcongr, Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    have hnprod : ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p = (n : ℝ) := by
      exact_mod_cast Nat.prod_factorization_pow_eq_self hn
    rw [hnprod]
  rw [Finset.prod_mul_distrib, h3] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right h2 ?_)
  exact Real.rpow_nonneg (Nat.cast_nonneg n) ε

noncomputable def differencePolynomial (P : Polynomial ℤ) (h u : ℤ) : Polynomial ℤ :=
  P.taylor h - P - Polynomial.C u

theorem differencePolynomial_ne_zero (P : Polynomial ℤ) (h u : ℤ)
    (hdegree : 2 ≤ P.natDegree) (hh : h ≠ 0) :
    differencePolynomial P h u ≠ 0 := by
  let k := P.natDegree - 1
  let H := P.hasseDeriv k
  have hk0 : k ≠ 0 := by dsimp [k]; omega
  have h1k : 1 + k = P.natDegree := by dsimp [k]; omega
  have hHdeg : H.natDegree ≤ 1 := by
    apply (Polynomial.natDegree_hasseDeriv_le P k).trans
    dsimp [k]
    omega
  have hH_eval : H.eval h = H.coeff 1 * h + H.coeff 0 := by
    conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hHdeg]
    simp
  have hP0 : P ≠ 0 := by
    intro he
    simp [he] at hdegree
  have hH1 : H.coeff 1 ≠ 0 := by
    change (P.hasseDeriv k).coeff 1 ≠ 0
    rw [Polynomial.hasseDeriv_coeff, h1k, Polynomial.coeff_natDegree]
    apply mul_ne_zero
    · exact_mod_cast (Nat.choose_pos (show k ≤ P.natDegree by dsimp [k]; omega)).ne'
    · exact Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hH0 : H.coeff 0 = P.coeff k := by
    change (P.hasseDeriv k).coeff 0 = P.coeff k
    rw [Polynomial.hasseDeriv_coeff]
    simp
  have hC : ((Polynomial.C u : Polynomial ℤ).coeff k) = 0 :=
    Polynomial.coeff_C_of_ne_zero hk0
  have hq : (differencePolynomial P h u).coeff k = H.coeff 1 * h := by
    simp only [differencePolynomial, Polynomial.coeff_sub, Polynomial.taylor_coeff, hC]
    change H.eval h - P.coeff k - 0 = H.coeff 1 * h
    rw [hH_eval, hH0]
    ring
  intro he
  rw [he, Polynomial.coeff_zero] at hq
  exact (mul_ne_zero hH1 hh) hq.symm

theorem differencePolynomial_natDegree_le (P : Polynomial ℤ) (h u : ℤ) :
    (differencePolynomial P h u).natDegree ≤ P.natDegree := by
  unfold differencePolynomial
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le
  · exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  · simp

theorem differencePolynomial_eval (P : Polynomial ℤ) (h u x : ℤ) :
    (differencePolynomial P h u).eval x = P.eval (x + h) - P.eval x - u := by
  simp [differencePolynomial, Polynomial.taylor_apply, Polynomial.eval_comp]

def differencePairs (P : Polynomial ℤ) (A : Finset ℤ) (u : ℤ) : Finset (ℤ × ℤ) :=
  (A.product A).filter fun v => P.eval v.2 - P.eval v.1 = u

private def signedDivisors (u : ℤ) : Finset ℤ :=
  (u.natAbs.divisors.image fun d : ℕ => (d : ℤ)) ∪
    (u.natAbs.divisors.image fun d : ℕ => -(d : ℤ))

private theorem signedDivisors_card (u : ℤ) :
    (signedDivisors u).card ≤ 2 * u.natAbs.divisors.card := by
  unfold signedDivisors
  rw [two_mul]
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

private theorem signedDivisors_mem {u h : ℤ} (hu : u ≠ 0) (hd : h ∣ u) :
    h ∈ signedDivisors u := by
  have habs : u.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hu
  have hh : h.natAbs ∈ u.natAbs.divisors :=
    Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hd, habs⟩
  unfold signedDivisors
  by_cases hn : 0 ≤ h
  · exact mem_union_left _ (mem_image.mpr ⟨h.natAbs, hh, Int.natAbs_of_nonneg hn⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨h.natAbs, hh,
      (Int.eq_neg_natAbs_of_nonpos (le_of_not_ge hn)).symm⟩)

private theorem signedDivisors_ne_zero {u h : ℤ} (hh : h ∈ signedDivisors u) : h ≠ 0 := by
  have hpos {n : ℕ} (hn : n ∈ u.natAbs.divisors) : 0 < n := Nat.pos_of_mem_divisors hn
  unfold signedDivisors at hh
  rcases mem_union.mp hh with hh | hh
  · obtain ⟨n, hn, rfl⟩ := mem_image.mp hh
    exact Int.ofNat_ne_zero.mpr (hpos hn).ne'
  · obtain ⟨n, hn, rfl⟩ := mem_image.mp hh
    exact neg_ne_zero.mpr (Int.ofNat_ne_zero.mpr (hpos hn).ne')

theorem differencePairs_card_le (P : Polynomial ℤ) (A : Finset ℤ) (u : ℤ)
    (hdegree : 2 ≤ P.natDegree) (hu : u ≠ 0) :
    (differencePairs P A u).card ≤ 2 * P.natDegree * u.natAbs.divisors.card := by
  let B := signedDivisors u
  let R (h : ℤ) := (differencePolynomial P h u).roots.toFinset
  let f (x : ℤ × ℤ) : Σ _ : ℤ, ℤ := ⟨x.2 - x.1, x.1⟩
  have hmaps (x : ℤ × ℤ) (hx : x ∈ differencePairs P A u) : f x ∈ B.sigma R := by
    rcases x with ⟨b, d⟩
    have hd := (mem_filter.mp hx).2
    change P.eval d - P.eval b = u at hd
    have hdvd : d - b ∣ u := hd ▸ Polynomial.sub_dvd_eval_sub d b P
    have hmem : d - b ∈ B := signedDivisors_mem hu hdvd
    have hne := differencePolynomial_ne_zero P (d - b) u hdegree (signedDivisors_ne_zero hmem)
    apply Finset.mem_sigma.mpr
    refine ⟨hmem, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr ?_)⟩
    change (differencePolynomial P (d - b) u).eval b = 0
    rw [differencePolynomial_eval, show b + (d - b) = d by omega, hd, sub_self]
  have hf : Set.InjOn f (↑(differencePairs P A u) : Set (ℤ × ℤ)) := by
    intro x _ y _ h
    have h1 := congrArg (fun z : Σ _ : ℤ, ℤ => z.2) h
    have h2 := congrArg (fun z : Σ _ : ℤ, ℤ => z.1) h
    change x.1 = y.1 at h1
    change x.2 - x.1 = y.2 - y.1 at h2
    exact Prod.ext h1 (by omega)
  calc
    _ ≤ (B.sigma R).card := Finset.card_le_card_of_injOn f hmaps hf
    _ = ∑ h ∈ B, (R h).card := Finset.card_sigma _ _
    _ ≤ ∑ _h ∈ B, P.natDegree := by
      apply Finset.sum_le_sum
      intro h _
      exact (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans (differencePolynomial_natDegree_le P h u))
    _ = B.card * P.natDegree := by simp
    _ ≤ (2 * u.natAbs.divisors.card) * P.natDegree :=
      Nat.mul_le_mul_right _ (signedDivisors_card u)
    _ = _ := by ring

theorem evalFiber_card_le (P : Polynomial ℤ) (A : Finset ℤ) (v : ℤ)
    (hdegree : 0 < P.natDegree) :
    (A.filter fun x => P.eval x = v).card ≤ P.natDegree := by
  let Q := P - Polynomial.C v
  have hn : Q ≠ 0 := by
    intro h
    have he : P = Polynomial.C v := sub_eq_zero.mp h
    rw [he, Polynomial.natDegree_C] at hdegree
    exact (lt_irrefl _ hdegree)
  have hQdeg : Q.natDegree ≤ P.natDegree := (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have hsub : (A.filter fun x => P.eval x = v) ⊆ Q.roots.toFinset := by
    intro x hx
    have hxv := (Finset.mem_filter.mp hx).2
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hn).mpr
    change (P - Polynomial.C v).eval x = 0
    simp [hxv]
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hQdeg))

theorem differencePairs_zero_le (P : Polynomial ℤ) (A : Finset ℤ)
    (hdegree : 0 < P.natDegree) :
    (differencePairs P A 0).card ≤ A.card * P.natDegree := by
  let T (b : ℤ) := A.filter fun d => P.eval d = P.eval b
  let f (x : ℤ × ℤ) : Σ _ : ℤ, ℤ := ⟨x.1, x.2⟩
  have hm (x : ℤ × ℤ) (hx : x ∈ differencePairs P A 0) : f x ∈ A.sigma T := by
    have h := Finset.mem_filter.mp hx
    obtain ⟨hb, hd⟩ := Finset.mem_product.mp h.1
    exact Finset.mem_sigma.mpr ⟨hb, Finset.mem_filter.mpr ⟨hd, sub_eq_zero.mp h.2⟩⟩
  have hi : Function.Injective f := by
    intro x y h
    exact Prod.ext (congrArg (fun z : Σ _ : ℤ, ℤ => z.1) h)
      (congrArg (fun z : Σ _ : ℤ, ℤ => z.2) h)
  calc
    _ ≤ (A.sigma T).card := Finset.card_le_card_of_injOn f hm hi.injOn
    _ = ∑ b ∈ A, (T b).card := Finset.card_sigma _ _
    _ ≤ ∑ _b ∈ A, P.natDegree :=
      Finset.sum_le_sum fun b _ => evalFiber_card_le P A (P.eval b) hdegree
    _ = _ := by simp

noncomputable def coefficientBound (P : Polynomial ℤ) : ℝ :=
  2 * (1 + ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|)

theorem coefficientBound_pos (P : Polynomial ℤ) : 0 < coefficientBound P := by
  unfold coefficientBound
  positivity

private theorem eval_magnitude (P : Polynomial ℤ) (M a : ℕ) (hM : 1 ≤ M) (ha : a ≤ M) :
    |(((P.eval (a : ℤ) : ℤ) : ℝ))| ≤
      (∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|) * (M : ℝ) ^ P.natDegree := by
  have hMR : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have haR : (a : ℝ) ≤ M := by exact_mod_cast ha
  rw [Polynomial.eval_eq_sum_range]
  push_cast
  calc
    |∑ i ∈ range (P.natDegree + 1), (P.coeff i : ℝ) * (a : ℝ) ^ i|
      ≤ ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ) * (a : ℝ) ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)| * (M : ℝ) ^ P.natDegree := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (a : ℝ) ^ i)]
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (Nat.cast_nonneg a) haR i).trans
          (pow_le_pow_right₀ hMR (by simpa using mem_range.mp hi))) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]

theorem natAbs_eval_sub_le (P : Polynomial ℤ) (M a c : ℕ)
    (hM : 1 ≤ M) (ha : a ≤ M) (hc : c ≤ M) :
    ((P.eval (a : ℤ) - P.eval (c : ℤ)).natAbs : ℝ) ≤
      coefficientBound P * (M : ℝ) ^ P.natDegree := by
  let S : ℝ := ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|
  have haMag : |(((P.eval (a : ℤ) : ℤ) : ℝ))| ≤ S * (M : ℝ) ^ P.natDegree := eval_magnitude P M a hM ha
  have hcMag : |(((P.eval (c : ℤ) : ℤ) : ℝ))| ≤ S * (M : ℝ) ^ P.natDegree := eval_magnitude P M c hM hc
  rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
  calc
    _ ≤ |(((P.eval (a : ℤ) : ℤ) : ℝ))| + |(((P.eval (c : ℤ) : ℤ) : ℝ))| := abs_sub _ _
    _ ≤ S * (M : ℝ) ^ P.natDegree + S * (M : ℝ) ^ P.natDegree := add_le_add haMag hcMag
    _ ≤ _ := by
      change _ ≤ 2 * (1 + S) * (M : ℝ) ^ P.natDegree
      nlinarith only [show 0 ≤ (M : ℝ) ^ P.natDegree by positivity]

theorem rpow_natAbs_eval_sub_le (P : Polynomial ℤ) (hP : 0 < P.natDegree)
    (ε : ℝ) (hε : 0 < ε) (M a c : ℕ) (hM : 1 ≤ M) (ha : a ≤ M) (hc : c ≤ M) :
    ((P.eval (a : ℤ) - P.eval (c : ℤ)).natAbs : ℝ) ^ (ε / (P.natDegree : ℝ)) ≤
      (coefficientBound P) ^ (ε / (P.natDegree : ℝ)) * (M : ℝ) ^ ε := by
  have hD : 0 < (P.natDegree : ℝ) := by exact_mod_cast hP
  let δ : ℝ := ε / (P.natDegree : ℝ)
  have hδ : 0 ≤ δ := div_nonneg hε.le hD.le
  change _ ^ δ ≤ (coefficientBound P) ^ δ * (M : ℝ) ^ ε
  calc
    _ ≤ (coefficientBound P * (M : ℝ) ^ P.natDegree) ^ δ :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (natAbs_eval_sub_le P M a c hM ha hc) hδ
    _ = _ := by
      rw [Real.mul_rpow (coefficientBound_pos P).le (by positivity)]
      congr 1
      rw [← Real.rpow_natCast_mul (by positivity)]
      congr 1
      dsimp [δ]
      field_simp

def liftSupport (A : Finset ℕ) : Finset ℤ :=
  A.map ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩

theorem mem_liftSupport {A : Finset ℕ} {z : ℤ} :
    z ∈ liftSupport A ↔ ∃ a ∈ A, (a : ℤ) = z :=
  mem_map

theorem liftSupport_card (A : Finset ℕ) : (liftSupport A).card = A.card :=
  card_map _

def evalDifference (P : Polynomial ℤ) (z : ℤ × ℤ) : ℤ :=
  P.eval z.2 - P.eval z.1

theorem card_equal_fibers_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (g : α → β) :
    ((S ×ˢ S).filter (fun p => g p.1 = g p.2)).card =
      ∑ x ∈ S, (S.filter (fun y => g y = g x)).card := by
  let R := (S ×ˢ S).filter (fun p => g p.1 = g p.2)
  have hR : R.filter (fun p => p.1 ∈ S) = R :=
    filter_eq_self.mpr (fun _ hp => (mem_product.mp (mem_filter.mp hp).1).1)
  change R.card = _
  rw [← hR, ← sum_card_fiberwise_eq_card_filter R S Prod.fst]
  apply sum_congr rfl
  intro x hx
  let e : α ↪ α × α := ⟨fun y => (x, y), fun _ _ h => congrArg Prod.snd h⟩
  rw [← card_map (s := S.filter (fun y => g y = g x)) e]
  congr 1
  ext p
  rcases p with ⟨a, b⟩
  simp only [R, mem_filter, mem_product, mem_map]
  constructor
  · rintro ⟨⟨⟨_, hb⟩, h⟩, rfl⟩
    exact ⟨b, ⟨hb, h.symm⟩, rfl⟩
  · rintro ⟨y, ⟨hy, h⟩, he⟩
    change (x, y) = (a, b) at he
    cases he
    exact ⟨⟨⟨hx, hy⟩, h.symm⟩, rfl⟩

theorem aggregate (P : Polynomial ℤ) (A : Finset ℤ) (hP : 0 < P.natDegree)
    (B : ℝ) (hB : 0 ≤ B)
    (hnonzero : ∀ x ∈ A ×ˢ A, P.eval x.2 - P.eval x.1 ≠ 0 →
      ((differencePairs P A (P.eval x.2 - P.eval x.1)).card : ℝ) ≤ B) :
    (∑ x ∈ A ×ˢ A, ((differencePairs P A (P.eval x.2 - P.eval x.1)).card : ℝ)) ≤
      ((P.natDegree : ℝ) ^ 2 + B) * (A.card : ℝ) ^ 2 := by
  let S := A ×ˢ A
  let f (x : ℤ × ℤ) := P.eval x.2 - P.eval x.1
  let g (x : ℤ × ℤ) := ((differencePairs P A (f x)).card : ℝ)
  let Z := S.filter (fun x => f x = 0)
  let U := S.filter (fun x => f x ≠ 0)
  have hZ : Z = differencePairs P A 0 := rfl
  have hC : (Z.card : ℝ) ≤ (P.natDegree : ℝ) * (A.card : ℝ) := by
    rw [hZ, ← Nat.cast_mul]
    exact_mod_cast (show _ ≤ P.natDegree * A.card by
      simpa only [mul_comm] using differencePairs_zero_le P A hP)
  have hzero : (∑ x ∈ Z, g x) = (Z.card : ℝ) ^ 2 := by
    calc
      _ = ∑ _x ∈ Z, (Z.card : ℝ) := by
        apply Finset.sum_congr rfl
        intro x hx
        dsimp only [g]
        rw [(Finset.mem_filter.mp hx).2, hZ]
      _ = _ := by simp [nsmul_eq_mul, pow_two]
  have hU : (U.card : ℝ) ≤ (A.card : ℝ) ^ 2 := by
    rw [pow_two, ← Nat.cast_mul, ← Finset.card_product]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ S)
  have hup : (∑ x ∈ U, g x) ≤ (U.card : ℝ) * B := calc
    _ ≤ ∑ _x ∈ U, B := Finset.sum_le_sum (fun x hx =>
      hnonzero x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)
    _ = _ := by simp [nsmul_eq_mul]
  change (∑ x ∈ S, g x) ≤ _
  calc
    _ = (∑ x ∈ Z, g x) + (∑ x ∈ U, g x) :=
      (Finset.sum_filter_add_sum_filter_not S (fun x => f x = 0) g).symm
    _ ≤ (Z.card : ℝ) ^ 2 + (U.card : ℝ) * B := add_le_add hzero.le hup
    _ ≤ ((P.natDegree : ℝ) * (A.card : ℝ)) ^ 2 + (A.card : ℝ) ^ 2 * B :=
      (add_le_add (pow_le_pow_left₀ (Nat.cast_nonneg _) hC 2) (mul_le_mul_of_nonneg_right hU hB))
    _ = _ := by ring

theorem collision_card_eq_difference_pairs (P : Polynomial ℤ) (A : Finset ℕ) :
    let wt := fun x : Fin 2 → ↥A => ∑ i, P.eval ((x i : ℕ) : ℤ)
    ((univ : Finset ((Fin 2 → ↥A) × (Fin 2 → ↥A))).filter
      (fun z => wt z.1 = wt z.2)).card =
      (((liftSupport A ×ˢ liftSupport A) ×ˢ (liftSupport A ×ˢ liftSupport A)).filter
        (fun z => evalDifference P z.1 = evalDifference P z.2)).card := by
  classical
  dsimp only
  let reorder (z : (Fin 2 → ↥A) × (Fin 2 → ↥A)) : (ℤ × ℤ) × (ℤ × ℤ) :=
    ((((z.2 0 : ℕ) : ℤ), ((z.1 0 : ℕ) : ℤ)), (((z.1 1 : ℕ) : ℤ), ((z.2 1 : ℕ) : ℤ)))
  have hmem (a : ↥A) : ((a : ℕ) : ℤ) ∈ liftSupport A :=
    mem_liftSupport.mpr ⟨a, a.property, rfl⟩
  apply Finset.card_bij (fun z _ => reorder z)
  · intro z hz
    refine mem_filter.mpr ⟨?_, ?_⟩
    · exact mem_product.mpr ⟨mem_product.mpr ⟨hmem _, hmem _⟩,
        mem_product.mpr ⟨hmem _, hmem _⟩⟩
    · have h := (mem_filter.mp hz).2
      rw [Fin.sum_univ_two, Fin.sum_univ_two] at h
      dsimp only [reorder, evalDifference]
      linarith only [h]
  · intro x _ y _ h
    apply Prod.ext
    · funext i
      apply Subtype.ext
      fin_cases i
      · exact Int.ofNat.inj (congrArg (fun z : (ℤ × ℤ) × (ℤ × ℤ) => z.1.2) h)
      · exact Int.ofNat.inj (congrArg (fun z : (ℤ × ℤ) × (ℤ × ℤ) => z.2.1) h)
    · funext i
      apply Subtype.ext
      fin_cases i
      · exact Int.ofNat.inj (congrArg (fun z : (ℤ × ℤ) × (ℤ × ℤ) => z.1.1) h)
      · exact Int.ofNat.inj (congrArg (fun z : (ℤ × ℤ) × (ℤ × ℤ) => z.2.2) h)
  · intro z hz
    obtain ⟨hz, h⟩ := mem_filter.mp hz
    obtain ⟨h1,h2⟩ := mem_product.mp hz
    obtain ⟨h11,h12⟩ := mem_product.mp h1
    obtain ⟨h21,h22⟩ := mem_product.mp h2
    rcases z with ⟨⟨z11,z12⟩,⟨z21,z22⟩⟩
    obtain ⟨c,hc,rfl⟩ := mem_liftSupport.mp h11
    obtain ⟨a,ha,rfl⟩ := mem_liftSupport.mp h12
    obtain ⟨b,hb,rfl⟩ := mem_liftSupport.mp h21
    obtain ⟨d,hd,rfl⟩ := mem_liftSupport.mp h22
    let lhs : Fin 2 → ↥A := ![⟨a,ha⟩, ⟨b,hb⟩]
    let rhs : Fin 2 → ↥A := ![⟨c,hc⟩, ⟨d,hd⟩]
    refine ⟨(lhs,rhs), mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    simp only [Fin.sum_univ_two, lhs, rhs, Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only [evalDifference] at h
    linarith only [h]

theorem collision_card_eq_difference_sum (P : Polynomial ℤ) (A : Finset ℕ) :
    let wt := fun x : Fin 2 → ↥A => ∑ i, P.eval ((x i : ℕ) : ℤ)
    let B := liftSupport A
    ((univ : Finset ((Fin 2 → ↥A) × (Fin 2 → ↥A))).filter
      (fun z => wt z.1 = wt z.2)).card =
        ∑ z ∈ B ×ˢ B, ((B ×ˢ B).filter (fun w => evalDifference P w = evalDifference P z)).card := by
  exact (collision_card_eq_difference_pairs P A).trans
    (card_equal_fibers_sum (liftSupport A ×ˢ liftSupport A) (evalDifference P))

/-- Pair collisions: the number of equal two-term polynomial sums on a support
`A ⊆ Finset.Icc 1 M` is `O(M^ε |A|^2)`.  Adapted from the accepted proof of
`Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b`. -/
theorem pair_collision_bound (P : Polynomial ℤ) (hdegree : 2 ≤ P.natDegree) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      (((Finset.univ : Finset ((Fin 2 → ↥A) × (Fin 2 → ↥A))).filter
        (fun z => (∑ i : Fin 2, P.eval ((z.1 i : ℕ) : ℤ)) =
          ∑ i : Fin 2, P.eval ((z.2 i : ℕ) : ℤ))).card : ℝ) ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 := by
  have hP : 0 < P.natDegree := by omega
  let D : ℝ := P.natDegree
  have hD : 0 < D := by
    dsimp only [D]
    exact_mod_cast hP
  let δ : ℝ := ε / D
  have hδ : 0 < δ := div_pos hε hD
  obtain ⟨C, hC, hdiv⟩ := divisor_bound δ hδ
  let T := 2*D*C*(coefficientBound P)^δ
  have hK : 0 < coefficientBound P := coefficientBound_pos P
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨D^2+T, by positivity, ?_⟩
  intro M hM A hA
  have hM1 : 1 ≤ M := by omega
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hpow : 1 ≤ (M : ℝ)^ε := Real.one_le_rpow hMR hε.le
  let B := liftSupport A
  have hBcard : (B.card : ℝ) = A.card := by
    exact_mod_cast liftSupport_card A
  have hcount := collision_card_eq_difference_sum P A
  dsimp only at hcount ⊢
  rw [hcount]
  push_cast
  have H (z : ℤ × ℤ) (hz : z ∈ B ×ˢ B) (hu : P.eval z.2 - P.eval z.1 ≠ 0) :
      ((differencePairs P B (P.eval z.2 - P.eval z.1)).card : ℝ) ≤ T*(M : ℝ)^ε := by
    obtain ⟨z1,z2⟩ := z
    obtain ⟨hz1,hz2⟩ := Finset.mem_product.mp hz
    obtain ⟨c,hc,rfl⟩ := mem_liftSupport.mp hz1
    obtain ⟨a,ha,rfl⟩ := mem_liftSupport.mp hz2
    let u := P.eval (a : ℤ) - P.eval (c : ℤ)
    change u ≠ 0 at hu
    change ((differencePairs P B u).card : ℝ) ≤ T*(M : ℝ)^ε
    have huMag : (u.natAbs : ℝ)^δ ≤ (coefficientBound P)^δ * (M : ℝ)^ε :=
      rpow_natAbs_eval_sub_le P hP ε hε M a c hM1
        (mem_Icc.mp (hA ha)).2 (mem_Icc.mp (hA hc)).2
    calc
      _ ≤ 2*D*(u.natAbs.divisors.card : ℝ) := by
        dsimp only [D]
        exact_mod_cast differencePairs_card_le P B u hdegree hu
      _ ≤ 2*D*(C*(u.natAbs : ℝ)^δ) := by gcongr; exact hdiv _
      _ ≤ 2*D*(C*((coefficientBound P)^δ*(M : ℝ)^ε)) := by gcongr
      _ = _ := by dsimp [T]; ring
  have hagg := aggregate P B hP (T*(M : ℝ)^ε) (by positivity) H
  change (∑ z ∈ B ×ˢ B, ((differencePairs P B (P.eval z.2 - P.eval z.1)).card : ℝ)) ≤ _
  have hscaled : D^2 ≤ D^2*(M : ℝ)^ε := le_mul_of_one_le_right (sq_nonneg D) hpow
  calc
    _ ≤ (D^2 + T*(M : ℝ)^ε) * (B.card : ℝ)^2 := hagg
    _ ≤ (D^2*(M : ℝ)^ε + T*(M : ℝ)^ε) * (B.card : ℝ)^2 :=
      mul_le_mul_of_nonneg_right (add_le_add_left hscaled _) (sq_nonneg _)
    _ = _ := by rw [hBcard]; ring

namespace CubicTripleCount

/-- Translating one copy of a finite integer-valued distribution cannot
increase the number of equal-value pairs, by Cauchy–Schwarz on the fibers. -/
theorem shift_le {β : Type*} [Fintype β] [DecidableEq β] (f : β → ℤ) (d : ℤ) :
    ((Finset.univ : Finset (β × β)).filter (fun z => f z.1 = f z.2 + d)).card ≤
    ((Finset.univ : Finset (β × β)).filter (fun z => f z.1 = f z.2)).card := by
  classical
  let g : β → ℤ := fun x => f x + d
  let S := Finset.univ.image f ∪ Finset.univ.image g
  let fiber (h : β → ℤ) (t : ℤ) := (Finset.univ : Finset β).filter (fun x => h x = t)
  let pairs (h k : β → ℤ) := (Finset.univ : Finset (β × β)).filter (fun z => h z.1 = k z.2)
  have formula (h k : β → ℤ) (hh : ∀ x, h x ∈ S) :
      (pairs h k).card = ∑ t ∈ S, (fiber h t).card * (fiber k t).card := by
    refine (Finset.card_eq_sum_card_fiberwise (f := fun z : β × β => h z.1)
      (t := S) (s := pairs h k) (fun z _ => hh z.1)).trans ?_
    apply Finset.sum_congr rfl
    intro t _
    rw [← Finset.card_product]
    apply congrArg Finset.card
    ext z
    simp only [pairs, fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    exact ⟨fun ⟨he, ht⟩ => ⟨ht, he.symm.trans ht⟩,
      fun ⟨h₁, h₂⟩ => ⟨h₁.trans h₂.symm, h₁⟩⟩
  have hf (x : β) : f x ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  have hg (x : β) : g x ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  have hdiag : pairs g g = pairs f f := by simp [pairs, g]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun t => (fiber f t).card)
    (fun t => (fiber g t).card)
  simp only [sq, ← formula f g hf, ← formula f f hf, ← formula g g hg, hdiag] at hcs
  change (pairs f g).card ≤ (pairs f f).card
  nlinarith

/-- Fix the first index on each side of a triple collision. The remaining
two coordinates on each side give a pair collision with a fixed shift. -/
theorem triple_le (A : Finset ℕ) (v : ℕ → ℤ) :
    let T := Fintype.piFinset fun _ : Fin 3 => A
    let w := fun x : Fin 3 → ℕ => ∑ i, v (x i)
    ((T.product T).filter (fun z => w z.1 = w z.2)).card ≤ A.card ^ 2 *
      ((Finset.univ : Finset ((Fin 2 → ↥A) × (Fin 2 → ↥A))).filter
        (fun z => (∑ i, v (z.1 i)) = ∑ i, v (z.2 i))).card := by
  classical
  intro T w
  let S := (T.product T).filter (fun z => w z.1 = w z.2)
  let first := fun z : (Fin 3 → ℕ) × (Fin 3 → ℕ) => (z.1 0, z.2 0)
  let f := fun x : Fin 2 → ↥A => ∑ i, v (x i)
  let H := (Finset.univ : Finset ((Fin 2 → ↥A) × (Fin 2 → ↥A))).filter (fun z => f z.1 = f z.2)
  have mems {z} (hz : z ∈ S) : (∀ i, z.1 i ∈ A) ∧ (∀ i, z.2 i ∈ A) := by
    obtain ⟨hl, hr⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
    exact ⟨Fintype.mem_piFinset.mp hl, Fintype.mem_piFinset.mp hr⟩
  have maps : ∀ z ∈ S, first z ∈ A.product A := fun z hz =>
    Finset.mem_product.mpr ⟨(mems hz).1 0, (mems hz).2 0⟩
  have bound (b : ℕ × ℕ) (_ : b ∈ A.product A) :
      (S.filter (fun z => first z = b)).card ≤ H.card := by
    let B := S.filter (fun z => first z = b)
    let D := (Finset.univ : Finset ((Fin 2 → ↥A) × (Fin 2 → ↥A))).filter
      (fun z => f z.1 = f z.2 + (v b.2 - v b.1))
    let tailPair (z : ↥B) : (Fin 2 → ↥A) × (Fin 2 → ↥A) :=
      (fun i => ⟨z.val.1 i.succ, (mems (Finset.mem_filter.mp z.prop).1).1 i.succ⟩,
       fun i => ⟨z.val.2 i.succ, (mems (Finset.mem_filter.mp z.prop).1).2 i.succ⟩)
    have hmem (z : ↥B) : tailPair z ∈ D := by
      obtain ⟨hz, hfix⟩ := Finset.mem_filter.mp z.prop
      have hw := (Finset.mem_filter.mp hz).2
      have h1 : z.val.1 0 = b.1 := congrArg Prod.fst hfix
      have h2 : z.val.2 0 = b.2 := congrArg Prod.snd hfix
      simp only [w, Fin.sum_univ_succ] at hw
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp [f, tailPair]
      rw [← h1, ← h2]
      simp only [Fin.sum_univ_succ]
      omega
    let pack := fun z : ↥B => (⟨tailPair z, hmem z⟩ : ↥D)
    have hinj : Function.Injective pack := by
      intro x y hxy
      have ht : tailPair x = tailPair y := congrArg Subtype.val hxy
      have hf : first x.val = first y.val :=
        (Finset.mem_filter.mp x.prop).2.trans (Finset.mem_filter.mp y.prop).2.symm
      apply Subtype.ext
      apply Prod.ext
      · funext i
        refine Fin.cases (congrArg Prod.fst hf) (fun j => ?_) i
        exact congrArg (fun z : (Fin 2 → ↥A) × (Fin 2 → ↥A) => (z.1 j : ℕ)) ht
      · funext i
        refine Fin.cases (congrArg Prod.snd hf) (fun j => ?_) i
        exact congrArg (fun z : (Fin 2 → ↥A) × (Fin 2 → ↥A) => (z.2 j : ℕ)) ht
    exact (Finset.card_le_card_of_injective hinj).trans (shift_le f (v b.2 - v b.1))
  have h := Finset.card_le_mul_card_image_of_maps_to maps H.card bound
  have hc : (A.product A).card = A.card * A.card := Finset.card_product A A
  rw [hc, Nat.mul_comm H.card] at h
  simpa only [pow_two] using h

end CubicTripleCount

end Conjectures.Cuts.Taskba08e038c54864019fb4dfc6_aux

open Conjectures.Cuts.Taskba08e038c54864019fb4dfc6_aux
open Conjectures.Cuts.Taskba08e038c54864019fb4dfc6_aux.CubicTripleCount

theorem Conjectures.Cuts.Taskba08e038c54864019fb4dfc6 :
    ∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (1 : ℝ) < x3 →         (0 : ℝ) < x3 →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 →                   (2 : ℕ) + (1 : ℕ) ≤ x7 →                     ∀ x10 ⊆ Finset.Icc (1 : ℕ) x7,                       have x12 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x12 : Fin (3 : ℕ)) => x10;                       have x13 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x13 : Fin (3 : ℕ) → ℕ) => ∑ x14 : Fin (3 : ℕ), Polynomial.eval (↑(x13 x14)) x1;                       ↑{x14 ∈ x12.product x12 | x13 x14.1 = x13 x14.2 ∧ ∀ (x15 : Equiv.Perm (Fin (3 : ℕ))), x14.2 ≠ x14.1 ∘ ⇑x15}.card ≤ x6 * ↑x7 ^ x3 * ↑x10.card ^ if x1.natDegree = (3 : ℕ) then (4 : ℕ) else (3 : ℕ) := by
  classical
  intro P hdeg x3 hx3 _
  have hdeg2 : 2 ≤ P.natDegree := by omega
  have hε : 0 < x3 - 1 := by linarith
  obtain ⟨C, hC, hpairs⟩ := pair_collision_bound P hdeg2 (x3 - 1) hε
  refine ⟨C, hC, ?_⟩
  intro M hM _hM3 A hA T w
  have hM1 : 1 ≤ M := by omega
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have hAcard : A.card ≤ M := by
    have h := Finset.card_le_card hA
    have hIcc : (Finset.Icc (1 : ℕ) M).card = M := by simp
    omega
  have hAcardR : (A.card : ℝ) ≤ M := by exact_mod_cast hAcard
  let v : ℕ → ℤ := fun a => P.eval (a : ℤ)
  have hsub : ({z ∈ T.product T | w z.1 = w z.2 ∧
      ∀ σ : Equiv.Perm (Fin 3), z.2 ≠ z.1 ∘ ⇑σ}).card ≤
      ({z ∈ T.product T | w z.1 = w z.2}).card :=
    Finset.card_le_card (Finset.monotone_filter_right (T.product T) (fun z _ h => h.1))
  have htrip : ({z ∈ T.product T | w z.1 = w z.2}).card ≤ A.card ^ 2 *
      ((Finset.univ : Finset ((Fin 2 → ↥A) × (Fin 2 → ↥A))).filter
        (fun z => (∑ i, v (z.1 i)) = ∑ i, v (z.2 i))).card := by
    have h := triple_le A v
    simpa [T, w, v] using h
  have hp : (((Finset.univ : Finset ((Fin 2 → ↥A) × (Fin 2 → ↥A))).filter
        (fun z => (∑ i, v (z.1 i)) = ∑ i, v (z.2 i))).card : ℝ) ≤
      C * (M : ℝ) ^ (x3 - 1) * (A.card : ℝ) ^ 2 := by
    simpa [v] using hpairs M hM A hA
  have hcount : (({z ∈ T.product T | w z.1 = w z.2 ∧
      ∀ σ : Equiv.Perm (Fin 3), z.2 ≠ z.1 ∘ ⇑σ}).card : ℝ) ≤
      C * (M : ℝ) ^ (x3 - 1) * (A.card : ℝ) ^ 4 := by
    calc
      _ ≤ (({z ∈ T.product T | w z.1 = w z.2}).card : ℝ) := by exact_mod_cast hsub
      _ ≤ ((A.card ^ 2 *
          ((Finset.univ : Finset ((Fin 2 → ↥A) × (Fin 2 → ↥A))).filter
            (fun z => (∑ i, v (z.1 i)) = ∑ i, v (z.2 i))).card : ℕ) : ℝ) := by
        exact_mod_cast htrip
      _ = (A.card : ℝ) ^ 2 *
          (((Finset.univ : Finset ((Fin 2 → ↥A) × (Fin 2 → ↥A))).filter
            (fun z => (∑ i, v (z.1 i)) = ∑ i, v (z.2 i))).card : ℝ) := by
        push_cast; ring
      _ ≤ (A.card : ℝ) ^ 2 * (C * (M : ℝ) ^ (x3 - 1) * (A.card : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hp (sq_nonneg _)
      _ = _ := by ring
  have hMpow : (M : ℝ) ^ (x3 - 1) * (M : ℝ) = (M : ℝ) ^ x3 := by
    calc
      (M : ℝ) ^ (x3 - 1) * (M : ℝ)
          = (M : ℝ) ^ (x3 - 1) * (M : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (M : ℝ) ^ ((x3 - 1) + 1) :=
        (Real.rpow_add (by positivity : (0 : ℝ) < M) (x3 - 1) 1).symm
      _ = (M : ℝ) ^ x3 := by ring_nf
  split_ifs with h3
  · have hle : (M : ℝ) ^ (x3 - 1) ≤ (M : ℝ) ^ x3 :=
      Real.rpow_le_rpow_of_exponent_le hMR (by linarith)
    calc
      _ ≤ C * (M : ℝ) ^ (x3 - 1) * (A.card : ℝ) ^ 4 := hcount
      _ ≤ C * (M : ℝ) ^ x3 * (A.card : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hC.le) (by positivity)
  · calc
      _ ≤ C * (M : ℝ) ^ (x3 - 1) * (A.card : ℝ) ^ 4 := hcount
      _ ≤ C * (M : ℝ) ^ (x3 - 1) * ((A.card : ℝ) ^ 3 * (M : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC.le (Real.rpow_nonneg hM0 _))
        calc
          (A.card : ℝ) ^ 4 = (A.card : ℝ) ^ 3 * (A.card : ℝ) := by ring
          _ ≤ (A.card : ℝ) ^ 3 * (M : ℝ) :=
            mul_le_mul_of_nonneg_left hAcardR (by positivity)
      _ = C * (A.card : ℝ) ^ 3 * ((M : ℝ) ^ (x3 - 1) * (M : ℝ)) := by ring
      _ = C * (M : ℝ) ^ x3 * (A.card : ℝ) ^ 3 := by rw [hMpow]; ring
