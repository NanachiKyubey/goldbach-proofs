import Mathlib

namespace Task733b_aux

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

theorem rpow_natAbs_triple_diff_le (P : Polynomial ℤ) (hP : 0 < P.natDegree)
    (ε : ℝ) (hε : 0 < ε) (M a c d : ℕ) (hM : 1 ≤ M) (ha : a ≤ M) (hc : c ≤ M) (hd : d ≤ M) :
    ((P.eval (c : ℤ) + P.eval (d : ℤ) - 2 * P.eval (a : ℤ)).natAbs : ℝ) ^ (ε / (P.natDegree : ℝ)) ≤
      (2 * coefficientBound P) ^ (ε / (P.natDegree : ℝ)) * (M : ℝ) ^ ε := by
  have hD : 0 < (P.natDegree : ℝ) := by exact_mod_cast hP
  let δ : ℝ := ε / (P.natDegree : ℝ)
  have hδ : 0 ≤ δ := div_nonneg hε.le hD.le
  have hmag : ((P.eval (c : ℤ) + P.eval (d : ℤ) - 2 * P.eval (a : ℤ)).natAbs : ℝ) ≤
      2 * coefficientBound P * (M : ℝ) ^ P.natDegree := by
    have hsplit : P.eval (c : ℤ) + P.eval (d : ℤ) - 2 * P.eval (a : ℤ) =
        (P.eval (c : ℤ) - P.eval (a : ℤ)) + (P.eval (d : ℤ) - P.eval (a : ℤ)) := by ring
    have hca := natAbs_eval_sub_le P M c a hM hc ha
    have hda := natAbs_eval_sub_le P M d a hM hd ha
    rw [Nat.cast_natAbs, Int.cast_abs] at hca hda ⊢
    rw [hsplit, Int.cast_add]
    calc |((P.eval (c : ℤ) - P.eval (a : ℤ) : ℤ) : ℝ) +
          ((P.eval (d : ℤ) - P.eval (a : ℤ) : ℤ) : ℝ)|
        ≤ |((P.eval (c : ℤ) - P.eval (a : ℤ) : ℤ) : ℝ)| +
          |((P.eval (d : ℤ) - P.eval (a : ℤ) : ℤ) : ℝ)| := abs_add_le _ _
      _ ≤ coefficientBound P * (M : ℝ) ^ P.natDegree +
          coefficientBound P * (M : ℝ) ^ P.natDegree := add_le_add hca hda
      _ = 2 * coefficientBound P * (M : ℝ) ^ P.natDegree := by ring
  calc
    _ ≤ (2 * coefficientBound P * (M : ℝ) ^ P.natDegree) ^ δ :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hmag hδ
    _ = _ := by
      rw [Real.mul_rpow (mul_pos (by norm_num) (coefficientBound_pos P)).le (by positivity)]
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

lemma fin3_sum_split (i : Fin 3) (u : Fin 3 → ℤ) :
    ∑ k : Fin 3, u k = u i + u (i.succAbove 0) + u (i.succAbove 1) := by
  fin_cases i <;> simp [Fin.sum_univ_three, Fin.succAbove] <;> ring

lemma fin3_ext_succAbove (i : Fin 3) {x y : Fin 3 → ℕ}
    (h0 : x i = y i) (h1 : x (i.succAbove 0) = y (i.succAbove 0))
    (h2 : x (i.succAbove 1) = y (i.succAbove 1)) : x = y := by
  funext k
  fin_cases i <;> fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h1
  · exact h0
  · exact h2
  · exact h1
  · exact h2
  · exact h0

lemma fin3_not_injective_exists {x : Fin 3 → ℕ} (hx : ¬Function.Injective x) :
    ∃ k : Fin 3, x (k.succAbove 0) = x (k.succAbove 1) := by
  by_contra h
  push Not at h
  apply hx
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij (h 2)
  · exact absurd hij (h 1)
  · exact absurd hij.symm (h 2)
  · rfl
  · exact absurd hij (h 0)
  · exact absurd hij.symm (h 1)
  · exact absurd hij.symm (h 0)
  · rfl

end Task733b_aux

theorem Conjectures.Cuts.Task733b3154d864a8789ba8886e : (∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (3 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (3 : ℕ)) => x8;                   have x11 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x11 : Fin (3 : ℕ) → ℕ) => ∑ x12 : Fin (3 : ℕ), Polynomial.eval (↑(x11 x12)) x1;                   ↑{x12 ∈ x10.product x10 | x11 x12.1 = x11 x12.2 ∧ (∀ (x13 : Equiv.Perm (Fin (3 : ℕ))), x12.2 ≠ x12.1 ∘ ⇑x13) ∧ ((∃ (x13 : Fin (3 : ℕ) × Fin (3 : ℕ)), x12.1 x13.1 = x12.2 x13.2) ∨ ¬Function.Injective x12.1 ∨ ¬Function.Injective x12.2)}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (3 : ℕ)) := by
  classical
  intro P hdeg4 ε hε
  have hdeg2 : 2 ≤ P.natDegree := by omega
  have hP : 0 < P.natDegree := by omega
  let D : ℝ := P.natDegree
  have hD : 0 < D := by
    dsimp only [D]
    exact_mod_cast hP
  let δ : ℝ := ε / D
  have hδ : 0 < δ := div_pos hε hD
  obtain ⟨Cdiv, hCdiv, hdiv⟩ := Task733b_aux.divisor_bound δ hδ
  let T₁ : ℝ := 2 * D * Cdiv * (Task733b_aux.coefficientBound P) ^ δ
  let T₂ : ℝ := 2 * D * Cdiv * (2 * Task733b_aux.coefficientBound P) ^ δ
  have hK : 0 < Task733b_aux.coefficientBound P := Task733b_aux.coefficientBound_pos P
  have hT₁ : 0 < T₁ := by dsimp [T₁]; positivity
  have hT₂ : 0 < T₂ := by dsimp [T₂]; positivity
  refine ⟨15 * D ^ 2 + 9 * T₁ + 6 * T₂, by positivity, ?_⟩
  intro M hM3 A hA
  have hM1 : 1 ≤ M := by omega
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hpow : 1 ≤ (M : ℝ) ^ ε := Real.one_le_rpow hMR hε.le
  let S : Finset (Fin 3 → ℕ) := Fintype.piFinset (fun _ : Fin 3 => A)
  let w : (Fin 3 → ℕ) → ℤ := fun x => ∑ k : Fin 3, P.eval (x k : ℤ)
  let B : Finset ℤ := Task733b_aux.liftSupport A
  have hBcard : (B.card : ℝ) = A.card := by
    exact_mod_cast Task733b_aux.liftSupport_card A
  have hBcardNat : B.card = A.card := Task733b_aux.liftSupport_card A
  let Target := (S.product S).filter (fun z =>
    w z.1 = w z.2 ∧ (∀ ρ : Equiv.Perm (Fin 3), z.2 ≠ z.1 ∘ ρ) ∧
      ((∃ ij : Fin 3 × Fin 3, z.1 ij.1 = z.2 ij.2) ∨
        ¬Function.Injective z.1 ∨ ¬Function.Injective z.2))
  let Shared := (S ×ˢ S).filter (fun z => w z.1 = w z.2 ∧ ∃ ij : Fin 3 × Fin 3, z.1 ij.1 = z.2 ij.2)
  let RepL := (S ×ˢ S).filter (fun z => w z.1 = w z.2 ∧ ¬Function.Injective z.1)
  let RepR := (S ×ˢ S).filter (fun z => w z.1 = w z.2 ∧ ¬Function.Injective z.2)
  have hTargetSub : Target ⊆ Shared ∪ (RepL ∪ RepR) := by
    intro z hz
    obtain ⟨hzS, hw, _, hcond⟩ := Finset.mem_filter.mp hz
    have hzS' : z ∈ S ×ˢ S := hzS
    rcases hcond with hsh | hrl | hrr
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzS', hw, hsh⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzS', hw, hrl⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzS', hw, hrr⟩))
  have hTargetCard : Target.card ≤ Shared.card + RepL.card + RepR.card := by
    calc Target.card ≤ (Shared ∪ (RepL ∪ RepR)).card := Finset.card_le_card hTargetSub
      _ ≤ Shared.card + (RepL ∪ RepR).card := Finset.card_union_le _ _
      _ ≤ Shared.card + (RepL.card + RepR.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = Shared.card + RepL.card + RepR.card := by ring
  let Pair2 := ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
    (fun z => Task733b_aux.evalDifference P z.1 = Task733b_aux.evalDifference P z.2)
  have hPair2_card : (Pair2.card : ℝ) ≤ (D ^ 2 + T₁ * (M : ℝ) ^ ε) * (A.card : ℝ) ^ 2 := by
    have hsum_eq : Pair2.card =
        ∑ z ∈ B ×ˢ B, ((Task733b_aux.differencePairs P B (P.eval z.2 - P.eval z.1)).card) := by
      have h1 := Task733b_aux.card_equal_fibers_sum (B ×ˢ B) (Task733b_aux.evalDifference P)
      change Pair2.card = _
      rw [h1]
      apply Finset.sum_congr rfl
      intro z _
      dsimp only [Task733b_aux.differencePairs, Task733b_aux.evalDifference]
      congr 1
    have hH : ∀ z ∈ B ×ˢ B, P.eval z.2 - P.eval z.1 ≠ 0 →
        ((Task733b_aux.differencePairs P B (P.eval z.2 - P.eval z.1)).card : ℝ) ≤
          T₁ * (M : ℝ) ^ ε := by
      intro z hz hu
      obtain ⟨z1, z2⟩ := z
      obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hz
      obtain ⟨c, hc, rfl⟩ := Task733b_aux.mem_liftSupport.mp hz1
      obtain ⟨a, ha, rfl⟩ := Task733b_aux.mem_liftSupport.mp hz2
      let u := P.eval (a : ℤ) - P.eval (c : ℤ)
      change u ≠ 0 at hu
      change ((Task733b_aux.differencePairs P B u).card : ℝ) ≤ T₁ * (M : ℝ) ^ ε
      have hm : 0 < u.natAbs := Int.natAbs_pos.mpr hu
      have huMag : (u.natAbs : ℝ) ^ δ ≤ (Task733b_aux.coefficientBound P) ^ δ * (M : ℝ) ^ ε :=
        Task733b_aux.rpow_natAbs_eval_sub_le P hP ε hε M a c hM1
          (Finset.mem_Icc.mp (hA ha)).2 (Finset.mem_Icc.mp (hA hc)).2
      calc
        ((Task733b_aux.differencePairs P B u).card : ℝ)
          ≤ 2 * D * (u.natAbs.divisors.card : ℝ) := by
            dsimp only [D]
            exact_mod_cast Task733b_aux.differencePairs_card_le P B u hdeg2 hu
        _ ≤ 2 * D * (Cdiv * (u.natAbs : ℝ) ^ δ) := by
            gcongr
            exact hdiv _
        _ ≤ 2 * D * (Cdiv * ((Task733b_aux.coefficientBound P) ^ δ * (M : ℝ) ^ ε)) := by
            gcongr
        _ = T₁ * (M : ℝ) ^ ε := by dsimp [T₁]; ring
    have hagg := Task733b_aux.aggregate P B hP (T₁ * (M : ℝ) ^ ε) (by positivity) hH
    rw [hsum_eq]
    push_cast
    simpa [D, hBcard] using hagg
  let SharedAt (i j : Fin 3) := (S ×ˢ S).filter (fun z => w z.1 = w z.2 ∧ z.1 i = z.2 j)
  have hSharedSub : Shared ⊆ Finset.univ.biUnion (fun ij : Fin 3 × Fin 3 => SharedAt ij.1 ij.2) := by
    intro z hz
    obtain ⟨hzS, hw, ij, hij⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_biUnion.mpr ⟨ij, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hzS, hw, hij⟩⟩
  have hSharedAtCard : ∀ i j : Fin 3, (SharedAt i j).card ≤ A.card * Pair2.card := by
    intro i j
    let f (z : (Fin 3 → ℕ) × (Fin 3 → ℕ)) : ℕ × ((ℤ × ℤ) × (ℤ × ℤ)) :=
      (z.1 i, (((z.2 (j.succAbove 0) : ℕ) : ℤ), ((z.1 (i.succAbove 0) : ℕ) : ℤ)),
        (((z.1 (i.succAbove 1) : ℕ) : ℤ), ((z.2 (j.succAbove 1) : ℕ) : ℤ)))
    have hf_maps : ∀ z ∈ SharedAt i j, f z ∈ A ×ˢ Pair2 := by
      intro z hz
      obtain ⟨hzS, hw, heq⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hzS
      have hx_mem : ∀ k : Fin 3, z.1 k ∈ A := fun k => (Fintype.mem_piFinset.mp hz1) k
      have hy_mem : ∀ k : Fin 3, z.2 k ∈ A := fun k => (Fintype.mem_piFinset.mp hz2) k
      have hb1 : ∀ k : Fin 3, (z.1 k : ℤ) ∈ B := fun k =>
        Task733b_aux.mem_liftSupport.mpr ⟨z.1 k, hx_mem k, rfl⟩
      have hb2 : ∀ k : Fin 3, (z.2 k : ℤ) ∈ B := fun k =>
        Task733b_aux.mem_liftSupport.mpr ⟨z.2 k, hy_mem k, rfl⟩
      refine Finset.mem_product.mpr ⟨hx_mem i, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hb2 _, hb1 _⟩,
          Finset.mem_product.mpr ⟨hb1 _, hb2 _⟩⟩
      · have hwx := Task733b_aux.fin3_sum_split i (fun k => P.eval (z.1 k : ℤ))
        have hwy := Task733b_aux.fin3_sum_split j (fun k => P.eval (z.2 k : ℤ))
        have hw' : w z.1 = w z.2 := hw
        dsimp only [w] at hw'
        rw [hwx, hwy, heq] at hw'
        dsimp only [f, Task733b_aux.evalDifference]
        linarith
    have hf_inj : Set.InjOn f (↑(SharedAt i j) : Set ((Fin 3 → ℕ) × (Fin 3 → ℕ))) := by
      intro z₁ hz₁ z₂ hz₂ hfeq
      have he1 : z₁.1 i = z₂.1 i := congrArg Prod.fst hfeq
      have he2 : z₁.2 (j.succAbove 0) = z₂.2 (j.succAbove 0) :=
        Int.ofNat.inj (congrArg (fun p : ℕ × ((ℤ × ℤ) × (ℤ × ℤ)) => p.2.1.1) hfeq)
      have he3 : z₁.1 (i.succAbove 0) = z₂.1 (i.succAbove 0) :=
        Int.ofNat.inj (congrArg (fun p : ℕ × ((ℤ × ℤ) × (ℤ × ℤ)) => p.2.1.2) hfeq)
      have he4 : z₁.1 (i.succAbove 1) = z₂.1 (i.succAbove 1) :=
        Int.ofNat.inj (congrArg (fun p : ℕ × ((ℤ × ℤ) × (ℤ × ℤ)) => p.2.2.1) hfeq)
      have he5 : z₁.2 (j.succAbove 1) = z₂.2 (j.succAbove 1) :=
        Int.ofNat.inj (congrArg (fun p : ℕ × ((ℤ × ℤ) × (ℤ × ℤ)) => p.2.2.2) hfeq)
      have h1_eq : z₁.1 = z₂.1 := Task733b_aux.fin3_ext_succAbove i he1 he3 he4
      have hj1 : z₁.1 i = z₁.2 j := (Finset.mem_filter.mp hz₁).2.2
      have hj2 : z₂.1 i = z₂.2 j := (Finset.mem_filter.mp hz₂).2.2
      have hej : z₁.2 j = z₂.2 j := by rw [← hj1, ← hj2, he1]
      have h2_eq : z₁.2 = z₂.2 := Task733b_aux.fin3_ext_succAbove j hej he2 he5
      exact Prod.ext h1_eq h2_eq
    calc (SharedAt i j).card
        ≤ (A ×ˢ Pair2).card := Finset.card_le_card_of_injOn f hf_maps hf_inj
      _ = A.card * Pair2.card := Finset.card_product _ _
  have hSharedCard : (Shared.card : ℝ) ≤ 9 * (D ^ 2 + T₁ * (M : ℝ) ^ ε) * (A.card : ℝ) ^ 3 := by
    have hnat : Shared.card ≤ 9 * (A.card * Pair2.card) := by
      calc Shared.card
          ≤ (Finset.univ.biUnion (fun ij : Fin 3 × Fin 3 => SharedAt ij.1 ij.2)).card :=
            Finset.card_le_card hSharedSub
        _ ≤ ∑ ij : Fin 3 × Fin 3, (SharedAt ij.1 ij.2).card := Finset.card_biUnion_le
        _ ≤ ∑ _ij : Fin 3 × Fin 3, A.card * Pair2.card :=
            Finset.sum_le_sum (fun ij _ => hSharedAtCard ij.1 ij.2)
        _ = 9 * (A.card * Pair2.card) := by simp
    have hcast : (Shared.card : ℝ) ≤ 9 * ((A.card : ℝ) * (Pair2.card : ℝ)) := by
      exact_mod_cast hnat
    calc (Shared.card : ℝ)
        ≤ 9 * ((A.card : ℝ) * (Pair2.card : ℝ)) := hcast
      _ ≤ 9 * ((A.card : ℝ) * ((D ^ 2 + T₁ * (M : ℝ) ^ ε) * (A.card : ℝ) ^ 2)) := by
          gcongr
      _ = 9 * (D ^ 2 + T₁ * (M : ℝ) ^ ε) * (A.card : ℝ) ^ 3 := by ring
  let RepAt (k : Fin 3) := (S ×ˢ S).filter (fun z => w z.1 = w z.2 ∧ z.1 (k.succAbove 0) = z.1 (k.succAbove 1))
  have hRepLSub : RepL ⊆ Finset.univ.biUnion RepAt := by
    intro z hz
    obtain ⟨hzS, hw, hnotinj⟩ := Finset.mem_filter.mp hz
    obtain ⟨k, hk⟩ := Task733b_aux.fin3_not_injective_exists hnotinj
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hzS, hw, hk⟩⟩
  let uTriple (a c d : ℤ) : ℤ := P.eval c + P.eval d - 2 * P.eval a
  have hRepAtCard : ∀ k : Fin 3,
      ((RepAt k).card : ℝ) ≤ (D ^ 2 + T₂ * (M : ℝ) ^ ε) * (A.card : ℝ) ^ 3 := by
    intro k
    let R0 := (RepAt k).filter (fun z => uTriple (z.1 (k.succAbove 0) : ℤ) (z.2 0 : ℤ) (z.2 1 : ℤ) = 0)
    let Rnz := (RepAt k).filter (fun z => uTriple (z.1 (k.succAbove 0) : ℤ) (z.2 0 : ℤ) (z.2 1 : ℤ) ≠ 0)
    have hsplit : (RepAt k).card = R0.card + Rnz.card := by
      dsimp only [R0, Rnz]
      rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
      convert (Finset.sum_filter_add_sum_filter_not (RepAt k)
        (fun z => uTriple (z.1 (k.succAbove 0) : ℤ) (z.2 0 : ℤ) (z.2 1 : ℤ) = 0)
        (fun _ => 1)).symm
    let u_map := fun t : ℤ × (ℤ × ℤ) => uTriple t.1 t.2.1 t.2.2
    let B3nz := (B ×ˢ (B ×ˢ B)).filter (fun t => u_map t ≠ 0)
    let f_nz (z : (Fin 3 → ℕ) × (Fin 3 → ℕ)) : Σ _ : ℤ × (ℤ × ℤ), ℤ × ℤ :=
      ⟨((z.1 (k.succAbove 0) : ℤ), ((z.2 0 : ℤ), (z.2 1 : ℤ))), ((z.2 2 : ℤ), (z.1 k : ℤ))⟩
    have hnz_maps : ∀ z ∈ Rnz,
        f_nz z ∈ B3nz.sigma (fun t => Task733b_aux.differencePairs P B (u_map t)) := by
      intro z hz
      obtain ⟨hzRep, hne⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzS, hw, hrep⟩ := Finset.mem_filter.mp hzRep
      obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hzS
      have hx_mem : ∀ i : Fin 3, z.1 i ∈ A := fun i => (Fintype.mem_piFinset.mp hz1) i
      have hy_mem : ∀ i : Fin 3, z.2 i ∈ A := fun i => (Fintype.mem_piFinset.mp hz2) i
      have hb1 : ∀ i : Fin 3, (z.1 i : ℤ) ∈ B := fun i =>
        Task733b_aux.mem_liftSupport.mpr ⟨z.1 i, hx_mem i, rfl⟩
      have hb2 : ∀ i : Fin 3, (z.2 i : ℤ) ∈ B := fun i =>
        Task733b_aux.mem_liftSupport.mpr ⟨z.2 i, hy_mem i, rfl⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hb1 _, Finset.mem_product.mpr ⟨hb2 0, hb2 1⟩⟩, hne⟩, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb2 2, hb1 k⟩, ?_⟩
      have hwx := Task733b_aux.fin3_sum_split k (fun i => P.eval (z.1 i : ℤ))
      have hwy := Fin.sum_univ_three (fun i => P.eval (z.2 i : ℤ))
      have hw' : w z.1 = w z.2 := hw
      dsimp only [w] at hw'
      rw [hwx, hrep, hwy] at hw'
      dsimp only [f_nz, u_map, uTriple]
      linarith
    have hnz_inj : Set.InjOn f_nz (↑Rnz : Set ((Fin 3 → ℕ) × (Fin 3 → ℕ))) := by
      intro z₁ hz₁ z₂ hz₂ hfeq
      have hrep1 : z₁.1 (k.succAbove 0) = z₁.1 (k.succAbove 1) :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hz₁).1).2.2
      have hrep2 : z₂.1 (k.succAbove 0) = z₂.1 (k.succAbove 1) :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hz₂).1).2.2
      have hfst := congrArg Sigma.fst hfeq
      have hsnd := (Sigma.ext_iff.mp hfeq).2
      have ha : z₁.1 (k.succAbove 0) = z₂.1 (k.succAbove 0) :=
        Int.ofNat.inj (congrArg Prod.fst hfst)
      have ha1 : z₁.1 (k.succAbove 1) = z₂.1 (k.succAbove 1) := by
        rw [← hrep1, ← hrep2, ha]
      have hc : z₁.2 0 = z₂.2 0 :=
        Int.ofNat.inj (congrArg (fun p : ℤ × (ℤ × ℤ) => p.2.1) hfst)
      have hd : z₁.2 1 = z₂.2 1 :=
        Int.ofNat.inj (congrArg (fun p : ℤ × (ℤ × ℤ) => p.2.2) hfst)
      have heq_snd :
          (((z₁.2 2 : ℤ), (z₁.1 k : ℤ)) : ℤ × ℤ) = ((z₂.2 2 : ℤ), (z₂.1 k : ℤ)) :=
        eq_of_heq hsnd
      have he : z₁.2 2 = z₂.2 2 := Int.ofNat.inj (congrArg Prod.fst heq_snd)
      have hbk : z₁.1 k = z₂.1 k := Int.ofNat.inj (congrArg Prod.snd heq_snd)
      have h1_eq : z₁.1 = z₂.1 := Task733b_aux.fin3_ext_succAbove k hbk ha ha1
      have h2_eq : z₁.2 = z₂.2 := by
        funext i
        fin_cases i
        · exact hc
        · exact hd
        · exact he
      exact Prod.ext h1_eq h2_eq
    have hRnz_card : (Rnz.card : ℝ) ≤ T₂ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
      have hnz_sub :
          Rnz.card ≤ (B3nz.sigma (fun t => Task733b_aux.differencePairs P B (u_map t))).card :=
        Finset.card_le_card_of_injOn f_nz hnz_maps hnz_inj
      have hsigma_eq :
          (B3nz.sigma (fun t => Task733b_aux.differencePairs P B (u_map t))).card =
            ∑ t ∈ B3nz, (Task733b_aux.differencePairs P B (u_map t)).card :=
        Finset.card_sigma _ _
      have hterm : ∀ t ∈ B3nz,
          ((Task733b_aux.differencePairs P B (u_map t)).card : ℝ) ≤ T₂ * (M : ℝ) ^ ε := by
        intro (t : ℤ × (ℤ × ℤ)) ht
        rcases t with ⟨ta, tc, td⟩
        obtain ⟨htB, hu⟩ := Finset.mem_filter.mp ht
        obtain ⟨hta, htc_td⟩ := Finset.mem_product.mp htB
        obtain ⟨htc, htd⟩ := Finset.mem_product.mp htc_td
        obtain ⟨a₀, ha₀, rfl⟩ := Task733b_aux.mem_liftSupport.mp hta
        obtain ⟨c₀, hc₀, rfl⟩ := Task733b_aux.mem_liftSupport.mp htc
        obtain ⟨d₀, hd₀, rfl⟩ := Task733b_aux.mem_liftSupport.mp htd
        let uval := uTriple (a₀ : ℤ) (c₀ : ℤ) (d₀ : ℤ)
        change uval ≠ 0 at hu
        change ((Task733b_aux.differencePairs P B uval).card : ℝ) ≤ T₂ * (M : ℝ) ^ ε
        have huMag : (uval.natAbs : ℝ) ^ δ ≤
            (2 * Task733b_aux.coefficientBound P) ^ δ * (M : ℝ) ^ ε :=
          Task733b_aux.rpow_natAbs_triple_diff_le P hP ε hε M a₀ c₀ d₀ hM1
            (Finset.mem_Icc.mp (hA ha₀)).2 (Finset.mem_Icc.mp (hA hc₀)).2
            (Finset.mem_Icc.mp (hA hd₀)).2
        calc
          ((Task733b_aux.differencePairs P B uval).card : ℝ)
            ≤ 2 * D * (uval.natAbs.divisors.card : ℝ) := by
              dsimp only [D]
              exact_mod_cast Task733b_aux.differencePairs_card_le P B uval hdeg2 hu
          _ ≤ 2 * D * (Cdiv * (uval.natAbs : ℝ) ^ δ) := by
              gcongr
              exact hdiv _
          _ ≤ 2 * D * (Cdiv * ((2 * Task733b_aux.coefficientBound P) ^ δ * (M : ℝ) ^ ε)) := by
              gcongr
          _ = T₂ * (M : ℝ) ^ ε := by dsimp [T₂]; ring
      have hB3nz_card : (B3nz.card : ℝ) ≤ (A.card : ℝ) ^ 3 := by
        have hnat : B3nz.card ≤ B.card * (B.card * B.card) := by
          calc B3nz.card ≤ (B ×ˢ (B ×ˢ B)).card := Finset.card_filter_le _ _
            _ = B.card * (B.card * B.card) := by simp [Finset.card_product]
        have hR : (B3nz.card : ℝ) ≤ (B.card : ℝ) * ((B.card : ℝ) * (B.card : ℝ)) := by
          exact_mod_cast hnat
        calc (B3nz.card : ℝ) ≤ (B.card : ℝ) * ((B.card : ℝ) * (B.card : ℝ)) := hR
          _ = (A.card : ℝ) ^ 3 := by rw [hBcard]; ring
      have hcast : (Rnz.card : ℝ) ≤
          ∑ t ∈ B3nz, ((Task733b_aux.differencePairs P B (u_map t)).card : ℝ) := by
        rw [← Nat.cast_sum, ← hsigma_eq]
        exact_mod_cast hnz_sub
      calc (Rnz.card : ℝ)
          ≤ ∑ t ∈ B3nz, ((Task733b_aux.differencePairs P B (u_map t)).card : ℝ) := hcast
        _ ≤ ∑ _t ∈ B3nz, T₂ * (M : ℝ) ^ ε := Finset.sum_le_sum hterm
        _ = (B3nz.card : ℝ) * (T₂ * (M : ℝ) ^ ε) := by simp [nsmul_eq_mul]
        _ ≤ (A.card : ℝ) ^ 3 * (T₂ * (M : ℝ) ^ ε) := by
            exact mul_le_mul_of_nonneg_right hB3nz_card (by positivity)
        _ = T₂ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by ring
    let B2fib := (B ×ˢ B).sigma (fun ac => B.filter (fun d => P.eval d = 2 * P.eval ac.1 - P.eval ac.2))
    let f_0 (z : (Fin 3 → ℕ) × (Fin 3 → ℕ)) : (Σ _ : ℤ × ℤ, ℤ) × (ℤ × ℤ) :=
      (⟨((z.1 (k.succAbove 0) : ℤ), (z.2 0 : ℤ)), (z.2 1 : ℤ)⟩, ((z.2 2 : ℤ), (z.1 k : ℤ)))
    have h0_maps : ∀ z ∈ R0, f_0 z ∈ B2fib ×ˢ Task733b_aux.differencePairs P B 0 := by
      intro z hz
      obtain ⟨hzRep, hz0⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzS, hw, hrep⟩ := Finset.mem_filter.mp hzRep
      obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hzS
      have hx_mem : ∀ i : Fin 3, z.1 i ∈ A := fun i => (Fintype.mem_piFinset.mp hz1) i
      have hy_mem : ∀ i : Fin 3, z.2 i ∈ A := fun i => (Fintype.mem_piFinset.mp hz2) i
      have hb1 : ∀ i : Fin 3, (z.1 i : ℤ) ∈ B := fun i =>
        Task733b_aux.mem_liftSupport.mpr ⟨z.1 i, hx_mem i, rfl⟩
      have hb2 : ∀ i : Fin 3, (z.2 i : ℤ) ∈ B := fun i =>
        Task733b_aux.mem_liftSupport.mpr ⟨z.2 i, hy_mem i, rfl⟩
      have hu0 : uTriple (z.1 (k.succAbove 0) : ℤ) (z.2 0 : ℤ) (z.2 1 : ℤ) = 0 := hz0
      dsimp only [uTriple] at hu0
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · refine Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨hb1 _, hb2 0⟩,
          Finset.mem_filter.mpr ⟨hb2 1, ?_⟩⟩
        linarith
      · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb2 2, hb1 k⟩, ?_⟩
        have hwx := Task733b_aux.fin3_sum_split k (fun i => P.eval (z.1 i : ℤ))
        have hwy := Fin.sum_univ_three (fun i => P.eval (z.2 i : ℤ))
        have hw' : w z.1 = w z.2 := hw
        dsimp only [w] at hw'
        rw [hwx, hrep, hwy] at hw'
        dsimp only [f_0]
        linarith
    have h0_inj : Set.InjOn f_0 (↑R0 : Set ((Fin 3 → ℕ) × (Fin 3 → ℕ))) := by
      intro z₁ hz₁ z₂ hz₂ hfeq
      have hrep1 : z₁.1 (k.succAbove 0) = z₁.1 (k.succAbove 1) :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hz₁).1).2.2
      have hrep2 : z₂.1 (k.succAbove 0) = z₂.1 (k.succAbove 1) :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hz₂).1).2.2
      have hleft := congrArg Prod.fst hfeq
      have hright := congrArg Prod.snd hfeq
      have hlfst := congrArg Sigma.fst hleft
      have hlsnd := eq_of_heq (Sigma.ext_iff.mp hleft).2
      have ha : z₁.1 (k.succAbove 0) = z₂.1 (k.succAbove 0) :=
        Int.ofNat.inj (congrArg Prod.fst hlfst)
      have ha1 : z₁.1 (k.succAbove 1) = z₂.1 (k.succAbove 1) := by
        rw [← hrep1, ← hrep2, ha]
      have hc : z₁.2 0 = z₂.2 0 := Int.ofNat.inj (congrArg Prod.snd hlfst)
      have hd : z₁.2 1 = z₂.2 1 := Int.ofNat.inj hlsnd
      have he : z₁.2 2 = z₂.2 2 := Int.ofNat.inj (congrArg Prod.fst hright)
      have hbk : z₁.1 k = z₂.1 k := Int.ofNat.inj (congrArg Prod.snd hright)
      have h1_eq : z₁.1 = z₂.1 := Task733b_aux.fin3_ext_succAbove k hbk ha ha1
      have h2_eq : z₁.2 = z₂.2 := by
        funext i
        fin_cases i
        · exact hc
        · exact hd
        · exact he
      exact Prod.ext h1_eq h2_eq
    have hR0_card : (R0.card : ℝ) ≤ D ^ 2 * (A.card : ℝ) ^ 3 := by
      have hfib_card : B2fib.card ≤ B.card * B.card * P.natDegree := by
        dsimp only [B2fib]
        rw [Finset.card_sigma]
        calc ∑ ac ∈ B ×ˢ B, (B.filter (fun d => P.eval d = 2 * P.eval ac.1 - P.eval ac.2)).card
            ≤ ∑ _ac ∈ B ×ˢ B, P.natDegree :=
              Finset.sum_le_sum (fun ac _ => Task733b_aux.evalFiber_card_le P B _ hP)
          _ = (B ×ˢ B).card * P.natDegree := by simp
          _ = B.card * B.card * P.natDegree := by simp [Finset.card_product]
      have hdp0 := Task733b_aux.differencePairs_zero_le P B hP
      have hnat : R0.card ≤ (B.card * B.card * P.natDegree) * (B.card * P.natDegree) := by
        calc R0.card
            ≤ (B2fib ×ˢ Task733b_aux.differencePairs P B 0).card :=
              Finset.card_le_card_of_injOn f_0 h0_maps h0_inj
          _ = B2fib.card * (Task733b_aux.differencePairs P B 0).card := Finset.card_product _ _
          _ ≤ (B.card * B.card * P.natDegree) * (B.card * P.natDegree) :=
              Nat.mul_le_mul hfib_card hdp0
      have hcast : (R0.card : ℝ) ≤
          ((B.card : ℝ) * (B.card : ℝ) * D) * ((B.card : ℝ) * D) := by
        dsimp only [D]
        exact_mod_cast hnat
      calc (R0.card : ℝ)
          ≤ ((B.card : ℝ) * (B.card : ℝ) * D) * ((B.card : ℝ) * D) := hcast
        _ = D ^ 2 * (A.card : ℝ) ^ 3 := by rw [hBcard]; ring
    have hsplitR : ((RepAt k).card : ℝ) = (R0.card : ℝ) + (Rnz.card : ℝ) := by
      exact_mod_cast hsplit
    calc ((RepAt k).card : ℝ)
        = (R0.card : ℝ) + (Rnz.card : ℝ) := hsplitR
      _ ≤ D ^ 2 * (A.card : ℝ) ^ 3 + T₂ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 :=
          (add_le_add hR0_card hRnz_card)
      _ = (D ^ 2 + T₂ * (M : ℝ) ^ ε) * (A.card : ℝ) ^ 3 := by ring
  have hRepLCard : (RepL.card : ℝ) ≤ 3 * (D ^ 2 + T₂ * (M : ℝ) ^ ε) * (A.card : ℝ) ^ 3 := by
    have hnat : RepL.card ≤ ∑ k : Fin 3, (RepAt k).card := by
      calc RepL.card
          ≤ (Finset.univ.biUnion RepAt).card := Finset.card_le_card hRepLSub
        _ ≤ ∑ k : Fin 3, (RepAt k).card := Finset.card_biUnion_le
    have hcast : (RepL.card : ℝ) ≤ ∑ k : Fin 3, ((RepAt k).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast hnat
    calc (RepL.card : ℝ)
        ≤ ∑ k : Fin 3, ((RepAt k).card : ℝ) := hcast
      _ ≤ ∑ _k : Fin 3, (D ^ 2 + T₂ * (M : ℝ) ^ ε) * (A.card : ℝ) ^ 3 :=
          Finset.sum_le_sum (fun k _ => hRepAtCard k)
      _ = 3 * (D ^ 2 + T₂ * (M : ℝ) ^ ε) * (A.card : ℝ) ^ 3 := by simp; ring
  have hRepRCard : (RepR.card : ℝ) ≤ (RepL.card : ℝ) := by
    have hmaps : ∀ z ∈ RepR, Prod.swap z ∈ RepL := by
      intro z hz
      obtain ⟨hzS, hw, hnot⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hzS
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz2, hz1⟩, hw.symm, hnot⟩
    have hnat : RepR.card ≤ RepL.card :=
      Finset.card_le_card_of_injOn Prod.swap hmaps Prod.swap_injective.injOn
    exact_mod_cast hnat
  have hTargetR : (Target.card : ℝ) ≤ (Shared.card : ℝ) + (RepL.card : ℝ) + (RepR.card : ℝ) := by
    exact_mod_cast hTargetCard
  have hD2_scaled : 15 * D ^ 2 ≤ 15 * D ^ 2 * (M : ℝ) ^ ε :=
    le_mul_of_one_le_right (by positivity) hpow
  have hA3_nonneg : (0 : ℝ) ≤ (A.card : ℝ) ^ 3 := by positivity
  calc (Target.card : ℝ)
      ≤ (Shared.card : ℝ) + (RepL.card : ℝ) + (RepR.card : ℝ) := hTargetR
    _ ≤ 9 * (D ^ 2 + T₁ * (M : ℝ) ^ ε) * (A.card : ℝ) ^ 3 +
          3 * (D ^ 2 + T₂ * (M : ℝ) ^ ε) * (A.card : ℝ) ^ 3 +
          3 * (D ^ 2 + T₂ * (M : ℝ) ^ ε) * (A.card : ℝ) ^ 3 := by
        linarith only [hSharedCard, hRepLCard, hRepRCard]
    _ = (15 * D ^ 2 + (9 * T₁ + 6 * T₂) * (M : ℝ) ^ ε) * (A.card : ℝ) ^ 3 := by ring
    _ ≤ (15 * D ^ 2 * (M : ℝ) ^ ε + (9 * T₁ + 6 * T₂) * (M : ℝ) ^ ε) * (A.card : ℝ) ^ 3 := by
        exact mul_le_mul_of_nonneg_right (add_le_add hD2_scaled le_rfl) hA3_nonneg
    _ = (15 * D ^ 2 + 9 * T₁ + 6 * T₂) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by ring
