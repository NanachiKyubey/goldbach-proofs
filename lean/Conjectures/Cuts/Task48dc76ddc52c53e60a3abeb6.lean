import Mathlib

/-!
Cut `L-goldbach-cut-48dc76ddc52c53e60a3abeb6` (route `exceptions`).
Auxiliary lemmas adapted from the accepted proof of `Conjectures.Cuts.Task733b3154d864a8789ba8886e`
(divisor bound, difference-pair count, coefficient magnitude), renamed into this aux namespace of this file.
-/

namespace Conjectures.Cuts.Task48dc76ddc52c53e60a3abeb6_aux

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


lemma fin3_ext {x y : Fin 3 → ℕ} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  funext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

theorem rpow_natAbs_quad_le (P : Polynomial ℤ) (hP : 0 < P.natDegree)
    (ε : ℝ) (hε : 0 < ε) (M a c d e : ℕ) (hM : 1 ≤ M) (ha : a ≤ M) (hc : c ≤ M)
    (hd : d ≤ M) (he : e ≤ M) :
    ((P.eval (a : ℤ) + P.eval (c : ℤ) - P.eval (d : ℤ) - P.eval (e : ℤ)).natAbs : ℝ) ^
        (ε / (P.natDegree : ℝ)) ≤
      (2 * coefficientBound P) ^ (ε / (P.natDegree : ℝ)) * (M : ℝ) ^ ε := by
  have hD : 0 < (P.natDegree : ℝ) := by exact_mod_cast hP
  let δ : ℝ := ε / (P.natDegree : ℝ)
  have hδ : 0 ≤ δ := div_nonneg hε.le hD.le
  have hmag : ((P.eval (a : ℤ) + P.eval (c : ℤ) - P.eval (d : ℤ) - P.eval (e : ℤ)).natAbs : ℝ) ≤
      2 * coefficientBound P * (M : ℝ) ^ P.natDegree := by
    have hsplit : P.eval (a : ℤ) + P.eval (c : ℤ) - P.eval (d : ℤ) - P.eval (e : ℤ) =
        (P.eval (a : ℤ) - P.eval (d : ℤ)) + (P.eval (c : ℤ) - P.eval (e : ℤ)) := by ring
    have h1 := natAbs_eval_sub_le P M a d hM ha hd
    have h2 := natAbs_eval_sub_le P M c e hM hc he
    rw [Nat.cast_natAbs, Int.cast_abs] at h1 h2 ⊢
    rw [hsplit, Int.cast_add]
    calc |((P.eval (a : ℤ) - P.eval (d : ℤ) : ℤ) : ℝ) +
          ((P.eval (c : ℤ) - P.eval (e : ℤ) : ℤ) : ℝ)|
        ≤ |((P.eval (a : ℤ) - P.eval (d : ℤ) : ℤ) : ℝ)| +
          |((P.eval (c : ℤ) - P.eval (e : ℤ) : ℤ) : ℝ)| := abs_add_le _ _
      _ ≤ coefficientBound P * (M : ℝ) ^ P.natDegree +
          coefficientBound P * (M : ℝ) ^ P.natDegree := add_le_add h1 h2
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

end Conjectures.Cuts.Task48dc76ddc52c53e60a3abeb6_aux

open Conjectures.Cuts.Task48dc76ddc52c53e60a3abeb6_aux

theorem Conjectures.Cuts.Task48dc76ddc52c53e60a3abeb6 :
    ∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     x1.natDegree ≠ (3 : ℕ) →       ∀ (x4 : ℝ),         (1 : ℝ) < x4 →           (0 : ℝ) < x4 →             ∃ (x7 : ℝ),               (0 : ℝ) < x7 ∧                 ∀ (x8 : ℕ),                   (2 : ℕ) ≤ x8 →                     ∀ x10 ⊆ Finset.Icc (1 : ℕ) x8,                       (↑x8 : ℝ) ^ (x4 / (4 : ℝ)) < (↑x10.card : ℝ) →                         have x13 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x13 : Fin (3 : ℕ)) => x10;                         have x14 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x14 : Fin (3 : ℕ) → ℕ) => ∑ x15 : Fin (3 : ℕ), Polynomial.eval (↑(x14 x15) : ℤ) x1;                         (↑{x15 ∈ x13.product x13 | x14 x15.1 = x14 x15.2 ∧ ∀ (x16 : Equiv.Perm (Fin (3 : ℕ))), x15.2 ≠ x15.1 ∘ (⇑x16 : Fin (3 : ℕ) → Fin (3 : ℕ))}.card : ℝ) ≤ x7 * (↑x8 : ℝ) ^ x4 * (↑x10.card : ℝ) ^ (3 : ℕ) := by
  classical
  intro P hdeg3 hne3 x4 hx4 _
  have hdeg2 : 2 ≤ P.natDegree := by omega
  have hP : 0 < P.natDegree := by omega
  let D : ℝ := P.natDegree
  have hD : 0 < D := by
    dsimp only [D]
    exact_mod_cast hP
  let ε : ℝ := (x4 - 1) / 2
  have hε : 0 < ε := by
    dsimp only [ε]
    linarith
  let δ : ℝ := ε / D
  have hδ : 0 < δ := div_pos hε hD
  obtain ⟨Cdiv, hCdiv, hdiv⟩ := divisor_bound δ hδ
  have hK : 0 < coefficientBound P := coefficientBound_pos P
  let T₁ : ℝ := 2 * D * Cdiv * (2 * coefficientBound P) ^ δ
  have hT₁ : 0 < T₁ := by
    dsimp only [T₁]
    positivity
  have hC : 0 < 3 * T₁ + D ^ 3 := by
    have h1 : 0 < 3 * T₁ := mul_pos (by norm_num) hT₁
    have h2 : 0 ≤ D ^ 3 := pow_nonneg hD.le 3
    linarith
  refine ⟨3 * T₁ + D ^ 3, hC, ?_⟩
  intro M hM2 A hA _hcard
  intros T w
  have hM1 : 1 ≤ M := by omega
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hAcard : A.card ≤ M := by
    have h := Finset.card_le_card hA
    rwa [Nat.card_Icc] at h
  have hAcardR : (A.card : ℝ) ≤ M := by exact_mod_cast hAcard
  have hMpow : (1 : ℝ) ≤ (M : ℝ) ^ x4 := Real.one_le_rpow hMR (by linarith)
  let B : Finset ℤ := liftSupport A
  have hBcard : (B.card : ℝ) = A.card := by exact_mod_cast liftSupport_card A
  let u : (Fin 3 → ℕ) × (Fin 3 → ℕ) → Fin 3 → ℤ :=
    fun z i => P.eval (z.2 i : ℤ) - P.eval (z.1 i : ℤ)
  let Bad : Finset ((Fin 3 → ℕ) × (Fin 3 → ℕ)) :=
    {z ∈ T.product T | w z.1 = w z.2 ∧ ∀ σ : Equiv.Perm (Fin 3), z.2 ≠ z.1 ∘ ⇑σ}
  have hBad : Bad = {z ∈ T.product T | w z.1 = w z.2 ∧ ∀ σ : Equiv.Perm (Fin 3), z.2 ≠ z.1 ∘ ⇑σ} := rfl
  let S : Fin 3 → Finset ((Fin 3 → ℕ) × (Fin 3 → ℕ)) :=
    fun i => (T.product T).filter (fun z => w z.1 = w z.2 ∧ u z i ≠ 0)
  let Z : Finset ((Fin 3 → ℕ) × (Fin 3 → ℕ)) :=
    (T.product T).filter (fun z => ∀ i : Fin 3, u z i = 0)
  have hsub : Bad ⊆ (S 0 ∪ S 1 ∪ S 2) ∪ Z := by
    intro z hz
    obtain ⟨hzT, hw, _⟩ := Finset.mem_filter.mp hz
    have hS : ∀ i : Fin 3, u z i ≠ 0 → z ∈ S i := by
      intro i hu
      dsimp only [S]
      exact Finset.mem_filter.mpr ⟨hzT, hw, hu⟩
    by_cases h0 : u z 0 = 0
    · by_cases h1 : u z 1 = 0
      · by_cases h2 : u z 2 = 0
        · refine Finset.mem_union_right (S 0 ∪ S 1 ∪ S 2) ?_
          dsimp only [Z]
          refine Finset.mem_filter.mpr ⟨hzT, ?_⟩
          intro i
          fin_cases i
          · exact h0
          · exact h1
          · exact h2
        · exact Finset.mem_union_left Z
            (Finset.mem_union_right (S 0 ∪ S 1) (hS 2 h2))
      · exact Finset.mem_union_left Z (Finset.mem_union_left (S 2)
          (Finset.mem_union_right (S 0) (hS 1 h1)))
    · exact Finset.mem_union_left Z (Finset.mem_union_left (S 2)
        (Finset.mem_union_left (S 1) (hS 0 h0)))
  have hcardsNat : Bad.card ≤ (S 0).card + (S 1).card + (S 2).card + Z.card := by
    have h1 : Bad.card ≤ ((S 0 ∪ S 1 ∪ S 2) ∪ Z).card := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (S 0 ∪ S 1 ∪ S 2) Z
    have h3 := Finset.card_union_le (S 0 ∪ S 1) (S 2)
    have h4 := Finset.card_union_le (S 0) (S 1)
    omega
  have hcards : (Bad.card : ℝ) ≤ ((S 0).card : ℝ) + ((S 1).card : ℝ) + ((S 2).card : ℝ) + (Z.card : ℝ) := by
    exact_mod_cast hcardsNat
  -- the all-zero-difference part
  have hZcard : (Z.card : ℝ) ≤ D ^ 3 * (A.card : ℝ) ^ 3 := by
    let Dp := differencePairs P B 0
    let φ : (Fin 3 → ℕ) × (Fin 3 → ℕ) → (ℤ × ℤ) × ((ℤ × ℤ) × (ℤ × ℤ)) :=
      fun z => (((z.1 0 : ℤ), (z.2 0 : ℤ)),
        (((z.1 1 : ℤ), (z.2 1 : ℤ)), ((z.1 2 : ℤ), (z.2 2 : ℤ))))
    have hmaps : ∀ z ∈ Z, φ z ∈ Dp ×ˢ (Dp ×ˢ Dp) := by
      intro z hz
      obtain ⟨hzT, hall⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hzT
      have hx : ∀ i : Fin 3, z.1 i ∈ A := fun i => (Fintype.mem_piFinset.mp hz1) i
      have hy : ∀ i : Fin 3, z.2 i ∈ A := fun i => (Fintype.mem_piFinset.mp hz2) i
      have hcomp : ∀ i : Fin 3, ((z.1 i : ℤ), (z.2 i : ℤ)) ∈ Dp := by
        intro i
        have hui : u z i = 0 := hall i
        dsimp only [u] at hui
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hui⟩
        · exact mem_liftSupport.mpr ⟨z.1 i, hx i, rfl⟩
        · exact mem_liftSupport.mpr ⟨z.2 i, hy i, rfl⟩
      exact Finset.mem_product.mpr ⟨hcomp 0, Finset.mem_product.mpr ⟨hcomp 1, hcomp 2⟩⟩
    have hinj : Set.InjOn φ (↑Z : Set ((Fin 3 → ℕ) × (Fin 3 → ℕ))) := by
      intro z₁ _ z₂ _ h
      have e0 := congrArg (fun p : (ℤ × ℤ) × ((ℤ × ℤ) × (ℤ × ℤ)) => p.1.1) h
      have e1 := congrArg (fun p : (ℤ × ℤ) × ((ℤ × ℤ) × (ℤ × ℤ)) => p.1.2) h
      have e2 := congrArg (fun p : (ℤ × ℤ) × ((ℤ × ℤ) × (ℤ × ℤ)) => p.2.1.1) h
      have e3 := congrArg (fun p : (ℤ × ℤ) × ((ℤ × ℤ) × (ℤ × ℤ)) => p.2.1.2) h
      have e4 := congrArg (fun p : (ℤ × ℤ) × ((ℤ × ℤ) × (ℤ × ℤ)) => p.2.2.1) h
      have e5 := congrArg (fun p : (ℤ × ℤ) × ((ℤ × ℤ) × (ℤ × ℤ)) => p.2.2.2) h
      have h1eq : z₁.1 = z₂.1 :=
        fin3_ext (Int.ofNat.inj e0) (Int.ofNat.inj e2) (Int.ofNat.inj e4)
      have h2eq : z₁.2 = z₂.2 :=
        fin3_ext (Int.ofNat.inj e1) (Int.ofNat.inj e3) (Int.ofNat.inj e5)
      exact Prod.ext h1eq h2eq
    have hnat : Z.card ≤ (Dp ×ˢ (Dp ×ˢ Dp)).card :=
      Finset.card_le_card_of_injOn φ hmaps hinj
    have hDp : (Dp.card : ℝ) ≤ (A.card : ℝ) * D := by
      have h := differencePairs_zero_le P B hP
      have hR : (Dp.card : ℝ) ≤ (B.card : ℝ) * D := by
        dsimp only [D, Dp]
        exact_mod_cast h
      rw [hBcard] at hR
      exact hR
    calc (Z.card : ℝ) ≤ ((Dp ×ˢ (Dp ×ˢ Dp)).card : ℝ) := by exact_mod_cast hnat
      _ = (Dp.card : ℝ) ^ 3 := by
        simp only [Finset.card_product]
        push_cast
        ring
      _ ≤ ((A.card : ℝ) * D) ^ 3 := pow_le_pow_left₀ (by positivity) hDp 3
      _ = D ^ 3 * (A.card : ℝ) ^ 3 := by ring
  -- the nonzero-difference parts
  have hScard : ∀ i : Fin 3, ((S i).card : ℝ) ≤ T₁ * (M : ℝ) ^ x4 * (A.card : ℝ) ^ 3 := by
    intro i
    let A4 := (A ×ˢ A) ×ˢ (A ×ˢ A)
    let U : (ℕ × ℕ) × (ℕ × ℕ) → ℤ := fun t =>
      -((P.eval (t.1.2 : ℤ) - P.eval (t.1.1 : ℤ)) + (P.eval (t.2.2 : ℤ) - P.eval (t.2.1 : ℤ)))
    let A4nz := A4.filter (fun t => U t ≠ 0)
    let ψ : (Fin 3 → ℕ) × (Fin 3 → ℕ) → (ℕ × ℕ) × (ℕ × ℕ) :=
      fun z => ((z.1 (i.succAbove 0), z.2 (i.succAbove 0)), (z.1 (i.succAbove 1), z.2 (i.succAbove 1)))
    let Φ : (Fin 3 → ℕ) × (Fin 3 → ℕ) → Σ _ : (ℕ × ℕ) × (ℕ × ℕ), ℤ × ℤ :=
      fun z => ⟨ψ z, ((z.1 i : ℤ), (z.2 i : ℤ))⟩
    have hmaps : ∀ z ∈ S i, Φ z ∈ A4nz.sigma (fun t => differencePairs P B (U t)) := by
      intro z hz
      obtain ⟨hzT, hw, hui⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hzT
      have hx : ∀ k : Fin 3, z.1 k ∈ A := fun k => (Fintype.mem_piFinset.mp hz1) k
      have hy : ∀ k : Fin 3, z.2 k ∈ A := fun k => (Fintype.mem_piFinset.mp hz2) k
      have hrel : u z i = U (ψ z) := by
        have hsum : (∑ k : Fin 3, u z k) = 0 := by
          have hEq : (∑ k : Fin 3, u z k) = w z.2 - w z.1 := by
            dsimp only [u, w]
            rw [Finset.sum_sub_distrib]
          rw [hEq, hw, sub_self]
        have hsp := fin3_sum_split i (u z)
        rw [hsum] at hsp
        dsimp only [u, U, ψ]
        linarith
      refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
      · dsimp only [Φ, A4nz]
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · dsimp only [A4, ψ]
          exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hx _, hy _⟩,
            Finset.mem_product.mpr ⟨hx _, hy _⟩⟩
        · rw [← hrel]
          exact hui
      · dsimp only [Φ]
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · exact mem_liftSupport.mpr ⟨z.1 i, hx i, rfl⟩
        · exact mem_liftSupport.mpr ⟨z.2 i, hy i, rfl⟩
        · exact hrel
    have hinj : Set.InjOn Φ (↑(S i) : Set ((Fin 3 → ℕ) × (Fin 3 → ℕ))) := by
      intro z₁ _ z₂ _ h
      have hψ : ψ z₁ = ψ z₂ := congrArg Sigma.fst h
      have hpair : ((z₁.1 i : ℤ), (z₁.2 i : ℤ)) = ((z₂.1 i : ℤ), (z₂.2 i : ℤ)) :=
        eq_of_heq (Sigma.ext_iff.mp h).2
      have ha : z₁.1 i = z₂.1 i := Int.ofNat.inj (congrArg Prod.fst hpair)
      have hb : z₁.2 i = z₂.2 i := Int.ofNat.inj (congrArg Prod.snd hpair)
      have c0 := congrArg (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1) hψ
      have c1 := congrArg (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.2) hψ
      have c2 := congrArg (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.1) hψ
      have c3 := congrArg (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2) hψ
      have h1eq : z₁.1 = z₂.1 := fin3_ext_succAbove i ha c0 c2
      have h2eq : z₁.2 = z₂.2 := fin3_ext_succAbove i hb c1 c3
      exact Prod.ext h1eq h2eq
    have hnat : (S i).card ≤ (A4nz.sigma (fun t => differencePairs P B (U t))).card :=
      Finset.card_le_card_of_injOn Φ hmaps hinj
    have hsigma : (A4nz.sigma (fun t => differencePairs P B (U t))).card =
        ∑ t ∈ A4nz, (differencePairs P B (U t)).card := Finset.card_sigma _ _
    have hterm : ∀ t ∈ A4nz, ((differencePairs P B (U t)).card : ℝ) ≤ T₁ * (M : ℝ) ^ ε := by
      intro t ht
      obtain ⟨ht4, hU⟩ := Finset.mem_filter.mp ht
      obtain ⟨ht1, ht2⟩ := Finset.mem_product.mp ht4
      obtain ⟨hp1, hq1⟩ := Finset.mem_product.mp ht1
      obtain ⟨hp2, hq2⟩ := Finset.mem_product.mp ht2
      have hmag : ((U t).natAbs : ℝ) ^ δ ≤ (2 * coefficientBound P) ^ δ * (M : ℝ) ^ ε := by
        have hq := rpow_natAbs_quad_le P hP ε hε M t.1.1 t.2.1 t.1.2 t.2.2 hM1
          (Finset.mem_Icc.mp (hA hp1)).2 (Finset.mem_Icc.mp (hA hp2)).2
          (Finset.mem_Icc.mp (hA hq1)).2 (Finset.mem_Icc.mp (hA hq2)).2
        have hUeq : U t = P.eval (t.1.1 : ℤ) + P.eval (t.2.1 : ℤ) -
            P.eval (t.1.2 : ℤ) - P.eval (t.2.2 : ℤ) := by
          dsimp only [U]
          ring
        rw [hUeq]
        dsimp only [δ, D] at *
        exact hq
      calc ((differencePairs P B (U t)).card : ℝ)
          ≤ 2 * D * ((U t).natAbs.divisors.card : ℝ) := by
            dsimp only [D]
            exact_mod_cast differencePairs_card_le P B (U t) hdeg2 hU
        _ ≤ 2 * D * (Cdiv * ((U t).natAbs : ℝ) ^ δ) := by
            gcongr
            exact hdiv _
        _ ≤ 2 * D * (Cdiv * ((2 * coefficientBound P) ^ δ * (M : ℝ) ^ ε)) := by
            gcongr
        _ = T₁ * (M : ℝ) ^ ε := by
            dsimp only [T₁]
            ring
    have hA4nz : (A4nz.card : ℝ) ≤ (A.card : ℝ) ^ 4 := by
      have hnat2 : A4nz.card ≤ A.card ^ 4 := by
        calc A4nz.card ≤ A4.card := Finset.card_filter_le _ _
          _ = (A.card * A.card) * (A.card * A.card) := by
            dsimp only [A4]
            simp only [Finset.card_product]
          _ = A.card ^ 4 := by ring
      exact_mod_cast hnat2
    have hsumle : (∑ t ∈ A4nz, ((differencePairs P B (U t)).card : ℝ)) ≤
        (A4nz.card : ℝ) * (T₁ * (M : ℝ) ^ ε) := by
      calc _ ≤ ∑ _t ∈ A4nz, T₁ * (M : ℝ) ^ ε := Finset.sum_le_sum hterm
        _ = _ := by simp [nsmul_eq_mul]
    have hkey : ((S i).card : ℝ) ≤ (A.card : ℝ) ^ 4 * (T₁ * (M : ℝ) ^ ε) := by
      calc ((S i).card : ℝ)
          ≤ ((A4nz.sigma (fun t => differencePairs P B (U t))).card : ℝ) := by exact_mod_cast hnat
        _ = ∑ t ∈ A4nz, ((differencePairs P B (U t)).card : ℝ) := by
            rw [hsigma, Nat.cast_sum]
        _ ≤ (A4nz.card : ℝ) * (T₁ * (M : ℝ) ^ ε) := hsumle
        _ ≤ (A.card : ℝ) ^ 4 * (T₁ * (M : ℝ) ^ ε) := by
            gcongr
    have hMeps : (M : ℝ) * (M : ℝ) ^ ε ≤ (M : ℝ) ^ x4 := by
      have h1 : (M : ℝ) * (M : ℝ) ^ ε = (M : ℝ) ^ (1 + ε) := by
        rw [Real.rpow_add (by linarith : (0 : ℝ) < M), Real.rpow_one]
      rw [h1]
      exact Real.rpow_le_rpow_of_exponent_le hMR (by dsimp only [ε]; linarith)
    have hA4le : (A.card : ℝ) ^ 4 ≤ (M : ℝ) * (A.card : ℝ) ^ 3 := by
      have h : (A.card : ℝ) ^ 4 = (A.card : ℝ) * (A.card : ℝ) ^ 3 := by ring
      rw [h]
      exact mul_le_mul_of_nonneg_right hAcardR (by positivity)
    calc ((S i).card : ℝ)
        ≤ (A.card : ℝ) ^ 4 * (T₁ * (M : ℝ) ^ ε) := hkey
      _ ≤ ((M : ℝ) * (A.card : ℝ) ^ 3) * (T₁ * (M : ℝ) ^ ε) := by
          gcongr
      _ = T₁ * ((M : ℝ) * (M : ℝ) ^ ε) * (A.card : ℝ) ^ 3 := by ring
      _ ≤ T₁ * (M : ℝ) ^ x4 * (A.card : ℝ) ^ 3 := by
          have hT₁n : 0 ≤ T₁ := le_of_lt hT₁
          have hA3 : 0 ≤ (A.card : ℝ) ^ 3 := by positivity
          have := mul_le_mul_of_nonneg_left hMeps hT₁n
          have := mul_le_mul_of_nonneg_right this hA3
          linarith
  have hZfinal : (Z.card : ℝ) ≤ D ^ 3 * (M : ℝ) ^ x4 * (A.card : ℝ) ^ 3 := by
    have h1 : D ^ 3 * (A.card : ℝ) ^ 3 ≤ D ^ 3 * ((M : ℝ) ^ x4 * (A.card : ℝ) ^ 3) := by
      have hD3 : 0 ≤ D ^ 3 := pow_nonneg hD.le 3
      have hA3 : 0 ≤ (A.card : ℝ) ^ 3 := by positivity
      have := mul_le_mul_of_nonneg_left hMpow (mul_nonneg hD3 hA3)
      linarith
    calc (Z.card : ℝ) ≤ D ^ 3 * (A.card : ℝ) ^ 3 := hZcard
      _ ≤ D ^ 3 * ((M : ℝ) ^ x4 * (A.card : ℝ) ^ 3) := h1
      _ = D ^ 3 * (M : ℝ) ^ x4 * (A.card : ℝ) ^ 3 := by ring
  calc (Bad.card : ℝ)
      ≤ ((S 0).card : ℝ) + ((S 1).card : ℝ) + ((S 2).card : ℝ) + (Z.card : ℝ) := hcards
    _ ≤ 3 * (T₁ * (M : ℝ) ^ x4 * (A.card : ℝ) ^ 3) +
          D ^ 3 * (M : ℝ) ^ x4 * (A.card : ℝ) ^ 3 := by
        have h0 := hScard 0
        have h1 := hScard 1
        have h2 := hScard 2
        linarith
    _ = (3 * T₁ + D ^ 3) * (M : ℝ) ^ x4 * (A.card : ℝ) ^ 3 := by ring
