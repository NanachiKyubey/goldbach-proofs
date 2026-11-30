import Mathlib

namespace QuarticEqualGapDivisors

noncomputable section

private lemma divisor_factor_le {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : (2 : ℝ) ^ (1 / ε) ≤ K)
    {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (a : ℝ) + 1 ≤
      (if p < K then max 1 (1 / ((2 : ℝ) ^ ε - 1)) else 1) * ((p : ℝ) ^ ε) ^ a := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  split_ifs with hpK
  · set b : ℝ := (2 : ℝ) ^ ε with hb
    have hb1 : 1 < b := Real.one_lt_rpow (by norm_num) hε
    have hbp : b ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hp2 hε.le
    set M := max 1 (1 / (b - 1)) with hM
    have hM1 : 1 ≤ M := le_max_left _ _
    have hb' : 0 < b - 1 := by linarith
    have hMb : 1 ≤ M * (b - 1) := by
      have h1 : 1 / (b - 1) ≤ M := le_max_right _ _
      calc (1 : ℝ) = 1 / (b - 1) * (b - 1) := by field_simp
        _ ≤ M * (b - 1) := by gcongr
    have hbern : 1 + (a : ℝ) * (b - 1) ≤ b ^ a := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ b - 1 by linarith) a
      simpa using h
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    calc (a : ℝ) + 1 ≤ M * (1 + a * (b - 1)) := by
          nlinarith [mul_nonneg ha (sub_nonneg.mpr hMb)]
      _ ≤ M * b ^ a := by gcongr
      _ ≤ M * ((p : ℝ) ^ ε) ^ a := by gcongr
  · have hpK' : K ≤ p := not_lt.mp hpK
    have h2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ ε := by
            apply Real.rpow_le_rpow (by positivity) _ hε.le
            exact hK.trans (by exact_mod_cast hpK')
    calc (a : ℝ) + 1 ≤ 2 ^ a := by
          have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) a
          norm_num at h
          linarith
      _ ≤ ((p : ℝ) ^ ε) ^ a := by gcongr
      _ = 1 * ((p : ℝ) ^ ε) ^ a := (one_mul _).symm

/-- The divisor bound `τ(n) ≪_ε n^ε`. -/
theorem card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set K : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  have hK : (2 : ℝ) ^ (1 / ε) ≤ K := Nat.le_ceil _
  set M : ℝ := max 1 (1 / ((2 : ℝ) ^ ε - 1)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  refine ⟨M ^ K, by positivity, fun n hn => ?_⟩
  set g : ℕ → ℝ := fun p => if p < K then M else 1 with hg
  have hτ : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn]
    push_cast
    rfl
  have hn' : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p) := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
    push_cast
    rw [← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Real.rpow_pow_comm (by positivity)]
  have hgK : ∏ p ∈ n.primeFactors, g p ≤ M ^ K := by
    have h1 : ∏ p ∈ n.primeFactors, g p = M ^ (n.primeFactors.filter (· < K)).card := by
      simp only [hg]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [h1]
    apply pow_le_pow_right₀ hM1
    calc (n.primeFactors.filter (· < K)).card ≤ (Finset.range K).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter] at hp
          simpa using hp.2
      _ = K := Finset.card_range K
  calc (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := hτ
    _ ≤ ∏ p ∈ n.primeFactors, (g p * ((p : ℝ) ^ ε) ^ (n.factorization p)) := by
        apply Finset.prod_le_prod₀ (fun p _ => by positivity)
        intro p hp
        exact divisor_factor_le hε hK (Nat.prime_of_mem_primeFactors hp) _
    _ = (∏ p ∈ n.primeFactors, g p) * (n : ℝ) ^ ε := by rw [Finset.prod_mul_distrib, hn']
    _ ≤ M ^ K * (n : ℝ) ^ ε := by gcongr


lemma int_card (z : ℤ) : z.divisors.card = 2*z.natAbs.divisors.card := by
  unfold Int.divisors
  rw [Finset.card_disjUnion, Finset.card_map, Finset.card_map, two_mul]

end
end QuarticEqualGapDivisors

namespace GoldbachPolynomialDifference

open Finset Polynomial
open scoped BigOperators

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
  have hC : ((Polynomial.C u : Polynomial ℤ).coeff k) = 0 := by
    exact Polynomial.coeff_C_of_ne_zero hk0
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
    (differencePolynomial P h u).eval x = P.eval (x+h) - P.eval x - u := by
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
  classical
  let B := signedDivisors u
  let R (h : ℤ) := (differencePolynomial P h u).roots.toFinset
  let f (x : ℤ × ℤ) : Σ _ : ℤ, ℤ := ⟨x.2-x.1, x.1⟩
  have hmaps (x : ℤ × ℤ) (hx : x ∈ differencePairs P A u) : f x ∈ B.sigma R := by
    rcases x with ⟨b,d⟩
    have hd := (mem_filter.mp hx).2
    change P.eval d - P.eval b = u at hd
    have hdvd : d-b ∣ u := hd ▸ Polynomial.sub_dvd_eval_sub d b P
    have hmem : d-b ∈ B := signedDivisors_mem hu hdvd
    have hne := differencePolynomial_ne_zero P (d-b) u hdegree (signedDivisors_ne_zero hmem)
    apply Finset.mem_sigma.mpr
    refine ⟨hmem, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr ?_)⟩
    change (differencePolynomial P (d-b) u).eval b = 0
    rw [differencePolynomial_eval, show b+(d-b)=d by omega, hd, sub_self]
  have hf : Set.InjOn f (↑(differencePairs P A u) : Set (ℤ × ℤ)) := by
    intro x _ y _ h
    have h1 := congrArg (fun z : Σ _ : ℤ, ℤ => z.2) h
    have h2 := congrArg (fun z : Σ _ : ℤ, ℤ => z.1) h
    change x.1 = y.1 at h1
    change x.2-x.1 = y.2-y.1 at h2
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
    _ ≤ (2*u.natAbs.divisors.card) * P.natDegree :=
      Nat.mul_le_mul_right _ (signedDivisors_card u)
    _ = _ := by ring

end GoldbachPolynomialDifference

namespace GoldbachPolynomialMagnitude

open Finset

noncomputable def coefficientBound (P : Polynomial ℤ) : ℝ :=
  2 * (1 + ∑ i ∈ range (P.natDegree+1), |(P.coeff i : ℝ)|)

theorem coefficientBound_pos (P : Polynomial ℤ) : 0 < coefficientBound P := by
  unfold coefficientBound
  positivity

private theorem eval_magnitude (P : Polynomial ℤ) (M a : ℕ) (hM : 1 ≤ M) (ha : a ≤ M) :
    |(((P.eval (a : ℤ) : ℤ) : ℝ))| ≤
      (∑ i ∈ range (P.natDegree+1), |(P.coeff i : ℝ)|) * (M : ℝ)^P.natDegree := by
  have hMR : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have haR : (a : ℝ) ≤ M := by exact_mod_cast ha
  rw [Polynomial.eval_eq_sum_range]
  push_cast
  calc
    |∑ i ∈ range (P.natDegree+1), (P.coeff i : ℝ) * (a : ℝ)^i|
      ≤ ∑ i ∈ range (P.natDegree+1), |(P.coeff i : ℝ) * (a : ℝ)^i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (P.natDegree+1), |(P.coeff i : ℝ)| * (M : ℝ)^P.natDegree := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (a : ℝ)^i)]
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (Nat.cast_nonneg a) haR i).trans
          (pow_le_pow_right₀ hMR (by simpa using mem_range.mp hi))) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]

theorem natAbs_eval_sub_le (P : Polynomial ℤ) (M a c : ℕ)
    (hM : 1 ≤ M) (ha : a ≤ M) (hc : c ≤ M) :
    ((P.eval (a : ℤ) - P.eval (c : ℤ)).natAbs : ℝ) ≤
      coefficientBound P * (M : ℝ)^P.natDegree := by
  let S : ℝ := ∑ i ∈ range (P.natDegree+1), |(P.coeff i : ℝ)|
  have haMag : |(((P.eval (a : ℤ) : ℤ) : ℝ))| ≤ S * (M : ℝ)^P.natDegree := eval_magnitude P M a hM ha
  have hcMag : |(((P.eval (c : ℤ) : ℤ) : ℝ))| ≤ S * (M : ℝ)^P.natDegree := eval_magnitude P M c hM hc
  rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
  calc
    _ ≤ |(((P.eval (a : ℤ) : ℤ) : ℝ))| + |(((P.eval (c : ℤ) : ℤ) : ℝ))| := abs_sub _ _
    _ ≤ S * (M : ℝ)^P.natDegree + S * (M : ℝ)^P.natDegree := add_le_add haMag hcMag
    _ ≤ _ := by
      change _ ≤ 2*(1+S) * (M : ℝ)^P.natDegree
      nlinarith only [show 0 ≤ (M : ℝ)^P.natDegree by positivity]

theorem rpow_natAbs_eval_sub_le (P : Polynomial ℤ) (hP : 0 < P.natDegree)
    (ε : ℝ) (hε : 0 < ε) (M a c : ℕ) (hM : 1 ≤ M) (ha : a ≤ M) (hc : c ≤ M) :
    ((P.eval (a : ℤ) - P.eval (c : ℤ)).natAbs : ℝ)^(ε/(P.natDegree : ℝ)) ≤
      (coefficientBound P)^(ε/(P.natDegree : ℝ)) * (M : ℝ)^ε := by
  have hD : 0 < (P.natDegree : ℝ) := by exact_mod_cast hP
  let δ : ℝ := ε / (P.natDegree : ℝ)
  have hδ : 0 ≤ δ := div_nonneg hε.le hD.le
  change _ ^ δ ≤ (coefficientBound P)^δ * (M : ℝ)^ε
  calc
    _ ≤ (coefficientBound P * (M : ℝ)^P.natDegree)^δ :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (natAbs_eval_sub_le P M a c hM ha hc) hδ
    _ = _ := by
      rw [Real.mul_rpow (coefficientBound_pos P).le (by positivity)]
      congr 1
      rw [← Real.rpow_natCast_mul (by positivity)]
      congr 1
      dsimp [δ]
      field_simp

end GoldbachPolynomialMagnitude

namespace GoldbachPolynomialDivisors

theorem divisor_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ C*(m : ℝ)^δ := by
  obtain ⟨C,hC,h⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow hδ
  exact ⟨C,hC,fun m hm => h m hm.ne'⟩

end GoldbachPolynomialDivisors

/-! A uniform pointwise bound for two-term sums of an arbitrary integer
cubic on positive indices. Depressing the cubic factors the equation into
one linear and one positive-definite quadratic expression. -/

open Finset

namespace GoldbachCubicPairFibres

def value (P : Polynomial ℤ) (x : ℕ) : ℤ := P.eval (x : ℤ)

private theorem eval_cubic (P : Polynomial ℤ) (hP : P.natDegree=3) (x : ℤ) :
    P.eval x = P.coeff 3*x^3+P.coeff 2*x^2+P.coeff 1*x+P.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range' (n := 4) (by omega)]
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,mul_one]
  ring

private def depressed (a b : ℤ) (x : ℕ) : ℤ := 3*a*(x : ℤ)+b

private def linearCoef (a b c : ℤ) := 9*a*c-3*b^2

private def constantCoef (a b c d : ℤ) := 2*b^3-9*a*b*c+27*a^2*d

private def linear (a b : ℤ) (z : ℕ × ℕ) := depressed a b z.1 + depressed a b z.2

private def quadratic (a b c : ℤ) (z : ℕ × ℕ) :=
  (depressed a b z.1)^2 - depressed a b z.1*depressed a b z.2 +
    (depressed a b z.2)^2 + linearCoef a b c

private def factorTarget (a b c d w : ℤ) := 27*a^2*w-2*constantCoef a b c d

private theorem identity (P : Polynomial ℤ) (hP : P.natDegree=3) (z : ℕ × ℕ) (w : ℤ)
    (hw : value P z.1 + value P z.2 = w) :
    let a := P.coeff 3
    let b := P.coeff 2
    let c := P.coeff 1
    let d := P.coeff 0
    linear a b z * quadratic a b c z = factorTarget a b c d w := by
  dsimp only
  rw [← hw]
  simp only [value,eval_cubic P hP,linear,quadratic,factorTarget,
    depressed,linearCoef,constantCoef]
  ring

private theorem depressed_injective (a b : ℤ) (ha : a ≠ 0) : Function.Injective (depressed a b) := by
  intro u v h
  unfold depressed at h
  have hu : (u : ℤ)=(v : ℤ) :=
    mul_left_cancel₀ (mul_ne_zero (by norm_num) ha) (add_right_cancel h)
  exact_mod_cast hu

private theorem nonzero_count (a b c K : ℤ) (ha : a ≠ 0) (hK : K ≠ 0) (F : Finset (ℕ × ℕ))
    (h : ∀ z ∈ F, linear a b z*quadratic a b c z=K) : F.card ≤ 2*K.divisors.card := by
  let B : Finset Bool := univ
  let key (z : ℕ × ℕ) := (linear a b z, decide (depressed a b z.1 ≤ depressed a b z.2))
  have h₀ : F.card ≤ (K.divisors.product B).card := by
    apply card_le_card_of_injOn key
    · intro z hz
      exact mem_product.mpr ⟨Int.mem_divisors.mpr ⟨⟨quadratic a b c z,(h z hz).symm⟩,hK⟩,mem_univ _⟩
    · intro z hz v hv he
      have he₁ : linear a b z=linear a b v := congrArg Prod.fst he
      have he₂ : decide (depressed a b z.1 ≤ depressed a b z.2)=
          decide (depressed a b v.1 ≤ depressed a b v.2) := congrArg Prod.snd he
      have hlin : linear a b z ≠ 0 := by
        intro hzero
        exact hK (by simpa [hzero] using (h z hz).symm)
      have hf : linear a b z*quadratic a b c z=linear a b z*quadratic a b c v := by
        rw [h z hz,he₁,h v hv]
      have heq := mul_left_cancel₀ hlin hf
      unfold linear at he₁
      unfold quadratic at heq
      let U := depressed a b z.1
      let V := depressed a b z.2
      let U' := depressed a b v.1
      let V' := depressed a b v.2
      change U+V=U'+V' at he₁
      change decide (U≤V)=decide (U'≤V') at he₂
      change U^2-U*V+V^2+linearCoef a b c=U'^2-U'*V'+V'^2+linearCoef a b c at heq
      have hsq := congrArg (fun n : ℤ => n^2) he₁
      have hprod : U*V=U'*V' := by nlinarith only [heq,hsq]
      have hroot : (U-U')*(U-V')=0 := by linear_combination U*he₁-hprod
      have hId : U=U' := by
        rcases mul_eq_zero.mp hroot with h₁ | h₁
        · omega
        · have hswap : V=U' := by omega
          by_cases hle : U≤V
          · have hle' : U'≤V' := of_decide_eq_true (by simpa [hle] using he₂.symm)
            omega
          · have hle' : ¬U'≤V' := of_decide_eq_false (by simpa [hle] using he₂.symm)
            omega
      have hRev : V=V' := by omega
      exact Prod.ext (depressed_injective a b ha hId) (depressed_injective a b ha hRev)
  calc
    _ ≤ (K.divisors.product B).card := h₀
    _ = K.divisors.card*B.card := card_product _ _
    _ = _ := by simp [B,mul_comm]

private theorem le_natAbs_square (x : ℤ) : x.natAbs ≤ x.natAbs^2 := by
  by_cases h : x.natAbs=0
  · simp [h]
  · have h1 : 1 ≤ x.natAbs := Nat.one_le_iff_ne_zero.mpr h
    simpa only [one_mul,pow_two] using Nat.mul_le_mul_right x.natAbs h1

private theorem zero_count (a b c : ℤ) (ha : a ≠ 0) (F : Finset (ℕ × ℕ))
    (h : ∀ z ∈ F, linear a b z*quadratic a b c z=0) :
    F.card ≤ (2*(linearCoef a b c).natAbs+3*b.natAbs+2)^2 := by
  let B := 2*(linearCoef a b c).natAbs+3*b.natAbs+1
  have haN : 1 ≤ a.natAbs := Nat.one_le_iff_ne_zero.mpr (by simpa using ha)
  have small (x : ℕ) : x ≤ (depressed a b x).natAbs+b.natAbs := by
    have hbig : x ≤ (3*a.natAbs)*x := by
      simpa using Nat.mul_le_mul_right x (show 1 ≤ 3*a.natAbs by omega)
    calc
      _ ≤ (3*a.natAbs)*x := hbig
      _ = (3*a*(x : ℤ)).natAbs := by simp only [Int.natAbs_mul,Int.natAbs_natCast]; rfl
      _ = (depressed a b x+(-b)).natAbs := by unfold depressed; ring_nf
      _ ≤ _ := by simpa only [Int.natAbs_neg] using Int.natAbs_add_le (depressed a b x) (-b)
  have hs : F ⊆ (range (B+1)).product (range (B+1)) := by
    intro z hz
    rcases mul_eq_zero.mp (h z hz) with hl | hq
    · have he : 3*a*((z.1+z.2 : ℕ) : ℤ) = -(2*b) := by
        simp only [linear,depressed] at hl
        push_cast
        linear_combination hl
      have hn := congrArg Int.natAbs he
      simp only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_neg] at hn
      change 3*a.natAbs*(z.1+z.2)=2*b.natAbs at hn
      have hb : z.1+z.2 ≤ 2*b.natAbs := by
        calc
          _ ≤ (3*a.natAbs)*(z.1+z.2) := by
            simpa using Nat.mul_le_mul_right (z.1+z.2) (show 1 ≤ 3*a.natAbs by omega)
          _ = _ := hn
      exact mem_product.mpr ⟨mem_range.mpr (by unfold B; omega),mem_range.mpr (by unfold B; omega)⟩
    · let U := depressed a b z.1
      let V := depressed a b z.2
      let L := linearCoef a b c
      change U^2-U*V+V^2+L=0 at hq
      have hL : -L ≤ (L.natAbs : ℤ) := by simpa using (Int.le_natAbs (a := -L))
      have hu : U^2 ≤ 2*(L.natAbs : ℤ) := by nlinarith only [hq,hL,sq_nonneg (U-V),sq_nonneg V]
      have hv : V^2 ≤ 2*(L.natAbs : ℤ) := by nlinarith only [hq,hL,sq_nonneg (U-V),sq_nonneg U]
      have hu₀ : U.natAbs^2 ≤ 2*L.natAbs := by
        exact_mod_cast (show ((U.natAbs^2 : ℕ) : ℤ) ≤ ((2*L.natAbs : ℕ) : ℤ) by
          simpa only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,Int.natAbs_sq] using hu)
      have hv₀ : V.natAbs^2 ≤ 2*L.natAbs := by
        exact_mod_cast (show ((V.natAbs^2 : ℕ) : ℤ) ≤ ((2*L.natAbs : ℕ) : ℤ) by
          simpa only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,Int.natAbs_sq] using hv)
      have hj₁ := (small z.1).trans (Nat.add_le_add_right ((le_natAbs_square U).trans hu₀) _)
      have hj₂ := (small z.2).trans (Nat.add_le_add_right ((le_natAbs_square V).trans hv₀) _)
      exact mem_product.mpr ⟨mem_range.mpr (by unfold B L at *; omega),
        mem_range.mpr (by unfold B L at *; omega)⟩
  calc
    _ ≤ ((range (B+1)).product (range (B+1))).card := card_le_card hs
    _ = _ := by rw [show ((range (B+1)).product (range (B+1))).card =
        (range (B+1)).card*(range (B+1)).card from card_product _ _]; simp [B,pow_two]

private def mass (a b : ℤ) : ℕ := 3*a.natAbs+b.natAbs

private theorem small (a b : ℤ) (M x : ℕ) (hM : 1 ≤ M) (hx : x ≤ M) :
    (depressed a b x).natAbs ≤ mass a b*M := by
  unfold depressed mass
  calc
    _ ≤ (3*a*(x : ℤ)).natAbs+b.natAbs := Int.natAbs_add_le _ _
    _ = 3*a.natAbs*x+b.natAbs := by simp only [Int.natAbs_mul,Int.natAbs_natCast]; rfl
    _ ≤ 3*a.natAbs*M+b.natAbs*M := Nat.add_le_add (Nat.mul_le_mul_left _ hx)
      (by simpa using Nat.mul_le_mul_left b.natAbs hM)
    _ = _ := by ring

private theorem size_bound (a b c : ℤ) (M : ℕ) (hM : 1 ≤ M) (z : ℕ × ℕ)
    (h₁ : z.1 ≤ M) (h₂ : z.2 ≤ M) :
    (linear a b z*quadratic a b c z).natAbs ≤
      (2*mass a b*(3*mass a b^2+(linearCoef a b c).natAbs))*M^3 := by
  let U := depressed a b z.1
  let V := depressed a b z.2
  let L := linearCoef a b c
  let D := mass a b
  have hu : U.natAbs ≤ D*M := small a b M z.1 hM h₁
  have hv : V.natAbs ≤ D*M := small a b M z.2 hM h₂
  have hL : L.natAbs ≤ L.natAbs*M^2 := by
    have h1 : 1 ≤ M^2 := Nat.one_le_pow 2 M (by omega)
    simpa using Nat.mul_le_mul_left L.natAbs h1
  have hSum : (linear a b z).natAbs ≤ 2*D*M := by
    change (U+V).natAbs ≤ _
    calc
      _ ≤ U.natAbs+V.natAbs := Int.natAbs_add_le _ _
      _ ≤ D*M+D*M := Nat.add_le_add hu hv
      _ = _ := by ring
  have hQ : (quadratic a b c z).natAbs ≤ (3*D^2+L.natAbs)*M^2 := by
    change (U^2-U*V+V^2+L).natAbs ≤ _
    have hU : (U^2).natAbs ≤ (D*M)^2 := by rw [Int.natAbs_pow]; exact Nat.pow_le_pow_left hu _
    have hV : (V^2).natAbs ≤ (D*M)^2 := by rw [Int.natAbs_pow]; exact Nat.pow_le_pow_left hv _
    have hUV : (U*V).natAbs ≤ (D*M)^2 := by rw [Int.natAbs_mul,pow_two]; exact Nat.mul_le_mul hu hv
    have hx : (U^2-U*V).natAbs ≤ (U^2).natAbs+(U*V).natAbs := by
      simpa only [sub_eq_add_neg,Int.natAbs_neg] using Int.natAbs_add_le (U^2) (-(U*V))
    calc
      _ ≤ (((U^2).natAbs+(U*V).natAbs)+(V^2).natAbs)+L.natAbs :=
          (Int.natAbs_add_le _ _).trans (Nat.add_le_add_right
            ((Int.natAbs_add_le _ _).trans (Nat.add_le_add_right hx _)) _)
      _ ≤ (((D*M)^2+(D*M)^2)+(D*M)^2)+L.natAbs*M^2 :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hU hUV) hV) hL
      _ = _ := by ring
  rw [Int.natAbs_mul]
  calc
    _ ≤ (2*D*M)*((3*D^2+L.natAbs)*M^2) := Nat.mul_le_mul hSum hQ
    _ = _ := by unfold D L; ring

/-- For every fixed integer cubic, the number of ordered positive pairs
representing any prescribed polynomial sum is `O_{P,ε}(M^ε)`. -/
theorem uniform_pair_fibre (P : Polynomial ℤ) (hP : P.natDegree=3) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M → ∀ w : ℤ, ∀ F : Finset (ℕ × ℕ),
      (∀ z ∈ F, 1 ≤ z.1 ∧ 1 ≤ z.2 ∧ z.1 ≤ M ∧ z.2 ≤ M ∧ value P z.1 + value P z.2 = w) →
      (F.card : ℝ) ≤ C*(M : ℝ)^ε := by
  let a := P.coeff 3
  let b := P.coeff 2
  let c := P.coeff 1
  let d := P.coeff 0
  let B := 2*mass a b*(3*mass a b^2+(linearCoef a b c).natAbs)+1
  let Z := 2*(linearCoef a b c).natAbs+3*b.natAbs+2
  have ha : a ≠ 0 := by
    have hp : P ≠ 0 := by rintro rfl; simp at hP
    have hh := Polynomial.leadingCoeff_ne_zero.mpr hp
    simpa only [Polynomial.leadingCoeff,hP,a] using hh
  let δ := ε/3
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨J,hJ,hd⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow hδ
  let C := 4*J*(B : ℝ)^δ+(Z : ℝ)^2
  refine ⟨C,by unfold C B Z; positivity,?_⟩
  intro M hM w F hF
  let K := factorTarget a b c d w
  have hid (z : ℕ × ℕ) (hz : z ∈ F) : linear a b z*quadratic a b c z=K :=
    identity P hP z w (hF z hz).2.2.2.2
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hbase : (1 : ℝ) ≤ (M : ℝ)^ε := Real.one_le_rpow hMR hε.le
  by_cases hK : K=0
  · have hzero : (F.card : ℝ) ≤ (Z : ℝ)^2 := by
      exact_mod_cast zero_count a b c ha F (fun z hz => (hid z hz).trans hK)
    calc
      _ ≤ _ := hzero
      _ ≤ C*(M : ℝ)^ε := by
        apply le_trans (b := C)
        · unfold C; exact le_add_of_nonneg_left (by positivity)
        · exact le_mul_of_one_le_right (by unfold C; positivity) hbase
  · by_cases hN : F.Nonempty
    · obtain ⟨z,hz⟩ := hN
      have hs := size_bound a b c M hM z (hF z hz).2.2.1 (hF z hz).2.2.2.1
      rw [hid z hz] at hs
      have hs' : K.natAbs ≤ B*M^3 := hs.trans (Nat.mul_le_mul_right _ (by unfold B; omega))
      have hsR : (K.natAbs : ℝ) ≤ (B : ℝ)*(M : ℝ)^3 := by exact_mod_cast hs'
      have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hsR hδ.le
      rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity),← Real.rpow_natCast_mul (Nat.cast_nonneg _)] at hpow
      have he : ((3 : ℕ) : ℝ)*δ=ε := by unfold δ; push_cast; ring
      rw [he] at hpow
      have hcard := nonzero_count a b c K ha hK F hid
      rw [QuarticEqualGapDivisors.int_card,← mul_assoc,show 2*2=4 by decide] at hcard
      have hcardR : (F.card : ℝ) ≤ 4*(K.natAbs.divisors.card : ℝ) := by exact_mod_cast hcard
      calc
        _ ≤ _ := hcardR
        _ ≤ 4*(J*(K.natAbs : ℝ)^δ) := mul_le_mul_of_nonneg_left
          (hd _ (Int.natAbs_ne_zero.mpr hK)) (by norm_num)
        _ ≤ 4*(J*((B : ℝ)^δ*(M : ℝ)^ε)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hpow hJ.le) (by norm_num)
        _ = (4*J*(B : ℝ)^δ)*(M : ℝ)^ε := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by unfold C; exact le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hN,card_empty,Nat.cast_zero]
      unfold C; positivity

end GoldbachCubicPairFibres

/-! Fixing five coordinates of an eight-term collision leaves three. Two
have the same sign, so after specifying the remaining singleton their
polynomial sum has a uniformly small fibre. This turns any fixed affine
relation on at most five coordinates into a target-scale bound. -/

open Finset GoldbachCubicPairFibres

namespace GoldbachCubicFiveRelations

noncomputable section

abbrev Octuple := Fin 8 → ℕ
abbrev Five := Fin 5 → ℕ
abbrev Selection := Fin 5 ↪ Fin 8

def sign (i : Fin 8) : ℤ := if i.val<4 then 1 else -1

def balance (P : Polynomial ℤ) (x : Octuple) : ℤ := ∑ i, sign i*value P (x i)

def affine (c : Fin 5 → ℤ) (x : Five) : ℤ := ∑ i, c i*(x i : ℤ)

private theorem complement_positions (e : Selection) : ∃ p q r : Fin 8,
    p≠q ∧ sign p=sign q ∧ ∀ i, (∃ j, e j=i) ∨ i=p ∨ i=q ∨ i=r := by
  classical
  let B := (univ : Finset (Fin 5)).map e
  let D := Bᶜ
  have hD : D.card=3 := by
    rw [show D=Bᶜ by rfl,card_compl]
    simp [B]
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := card_eq_three.mp hD
  have hcover (i : Fin 8) : (∃ j, e j=i) ∨ i=a ∨ i=b ∨ i=c := by
    by_cases hi : i ∈ B
    · obtain ⟨j,_,hj⟩ := mem_map.mp hi
      exact Or.inl ⟨j,hj⟩
    · have hh : i ∈ D := mem_compl.mpr hi
      rw [he] at hh
      exact Or.inr (by simpa only [mem_insert,mem_singleton] using hh)
  have hs (i j : Fin 8) (h : (i.val<4 ↔ j.val<4)) : sign i=sign j := by
    by_cases hi : i.val<4
    · simp [sign,hi,h.mp hi]
    · have hj : ¬j.val<4 := fun hj => hi (h.mpr hj)
      simp [sign,hi,hj]
  by_cases h₁ : a.val<4 ↔ b.val<4
  · exact ⟨a,b,c,hab,hs a b h₁,hcover⟩
  · by_cases h₂ : a.val<4 ↔ c.val<4
    · exact ⟨a,c,b,hac,hs a c h₂,fun i => by have h := hcover i; tauto⟩
    · have h₃ : b.val<4 ↔ c.val<4 := by tauto
      exact ⟨b,c,a,hbc,hs b c h₃,fun i => by have h := hcover i; tauto⟩

private theorem pair_equal_from_rest (P : Polynomial ℤ) (x y : Octuple) {p q : Fin 8}
    (hpq : p≠q) (hs : sign p=sign q) (hx : balance P x=0) (hy : balance P y=0)
    (hrest : ∀ i, i≠p → i≠q → x i=y i) :
    value P (x p)+value P (x q)=value P (y p)+value P (y q) := by
  let Δ (i : Fin 8) := sign i*(value P (x i)-value P (y i))
  have hΔ : ∑ i, Δ i = 0 := by
    simp only [Δ,mul_sub,Finset.sum_sub_distrib]
    change balance P x-balance P y=0
    rw [hx,hy,sub_self]
  have hsmall : (∑ i ∈ ({p,q} : Finset (Fin 8)), Δ i) = ∑ i, Δ i := by
    apply Finset.sum_subset (subset_univ _)
    intro i _ hi
    have hp : i≠p := fun h => hi (by simp [h])
    have hq : i≠q := fun h => hi (by simp [h])
    simp only [Δ,hrest i hp hq,sub_self,mul_zero]
  have hBoth : Δ p+Δ q=0 := by simpa [hpq] using hsmall.trans hΔ
  have hS : sign p*((value P (x p)+value P (x q))-(value P (y p)+value P (y q)))=0 := by
    change sign p*(value P (x p)-value P (y p))+sign q*(value P (x q)-value P (y q))=0 at hBoth
    rw [← hs] at hBoth
    linear_combination hBoth
  have hn : sign p≠0 := by unfold sign; split <;> norm_num
  exact sub_eq_zero.mp ((mul_eq_zero.mp hS).resolve_left hn)

/-- Projection to five selected indices leaves at most `C M^ε |A|`
completions per allowed front tuple, uniformly in the selected positions. -/
theorem completing_five_indices (P : Polynomial ℤ) (hP : P.natDegree=3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1≤M → ∀ A ⊆ Icc 1 M, ∀ e : Selection,
      ∀ F : Finset Five, ∀ G : Finset Octuple,
      (∀ z ∈ G, (∀ i, z i ∈ A) ∧ balance P z=0 ∧ z ∘ e ∈ F) →
      (G.card : ℝ) ≤ C*(M : ℝ)^ε*(F.card : ℝ)*(A.card : ℝ) := by
  classical
  obtain ⟨C,hC,hcap⟩ := uniform_pair_fibre P hP ε hε
  refine ⟨C,hC,?_⟩
  intro M hM A hA e F G hG
  obtain ⟨p,q,r,hpq,hs,hcover⟩ := complement_positions e
  let key (z : Octuple) := ((z ∘ e : Five),z r)
  let T := F.product A
  have hkey : ∀ z ∈ G, key z ∈ T := by
    intro z hz
    exact mem_product.mpr ⟨(hG z hz).2.2,(hG z hz).1 r⟩
  let rows (a : Five × ℕ) := G.filter (fun z => key z=a)
  have hrest {a : Five × ℕ} {x y : Octuple} (hx : x ∈ rows a) (hy : y ∈ rows a) :
      ∀ i, i≠p → i≠q → x i=y i := by
    intro i hpi hqi
    have h := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    rcases hcover i with (⟨j,rfl⟩ | h | h | rfl)
    · exact congrFun (congrArg Prod.fst h) j
    · exact (hpi h).elim
    · exact (hqi h).elim
    · exact congrArg Prod.snd h
  have hrow (a : Five × ℕ) : ((rows a).card : ℝ) ≤ C*(M : ℝ)^ε := by
    by_cases hN : (rows a).Nonempty
    · obtain ⟨x,hx⟩ := hN
      let enc (z : Octuple) := (z p,z q)
      have hinj : Set.InjOn enc ↑(rows a) := by
        intro y hy z hz he
        funext i
        by_cases hi : i=p
        · subst i
          exact congrArg Prod.fst he
        · by_cases hi' : i=q
          · subst i
            exact congrArg Prod.snd he
          · exact hrest hy hz i hi hi'
      rw [← card_image_of_injOn hinj]
      apply hcap M hM (value P (x p)+value P (x q))
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      have hyG := (mem_filter.mp hy).1
      have hxG := (mem_filter.mp hx).1
      obtain ⟨hp,hp'⟩ := mem_Icc.mp (hA ((hG y hyG).1 p))
      obtain ⟨hq,hq'⟩ := mem_Icc.mp (hA ((hG y hyG).1 q))
      exact ⟨hp,hq,hp',hq',pair_equal_from_rest P y x hpq hs
        (hG y hyG).2.1 (hG x hxG).2.1 (hrest hy hx)⟩
    · rw [not_nonempty_iff_eq_empty.mp hN,card_empty,Nat.cast_zero]
      positivity
  have hcount : G.card = ∑ a ∈ T, (rows a).card := card_eq_sum_card_fiberwise hkey
  calc
    _ = ∑ a ∈ T, ((rows a).card : ℝ) := by exact_mod_cast hcount
    _ ≤ ∑ _a ∈ T, C*(M : ℝ)^ε := sum_le_sum (fun a _ => hrow a)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,show T.card=F.card*A.card from card_product _ _,Nat.cast_mul]
      ring

def affineFronts (A : Finset ℕ) (c : Fin 5 → ℤ) (b : ℤ) : Finset Five :=
  (Fintype.piFinset (fun _ : Fin 5 => A)).filter (fun x => affine c x=b)

theorem affine_front_count (A : Finset ℕ) (c : Fin 5 → ℤ) (b : ℤ) (hc : ∃ j, c j≠0) :
    (affineFronts A c b).card ≤ A.card^4 := by
  obtain ⟨j,hj⟩ := hc
  let T := Fintype.piFinset (fun _ : Fin 4 => A)
  let drop (x : Five) (i : Fin 4) := x (j.succAbove i)
  have hcount : (affineFronts A c b).card ≤ T.card := by
    apply card_le_card_of_injOn drop
    · intro x hx
      exact Fintype.mem_piFinset.mpr (fun i =>
        Fintype.mem_piFinset.mp (mem_filter.mp hx).1 (j.succAbove i))
    · intro x hx y hy h
      have hOther (i : Fin 5) (hi : i≠j) : x i=y i := by
        obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hi
        exact congrFun h k
      have hX := (mem_filter.mp hx).2
      have hY := (mem_filter.mp hy).2
      let R := (univ : Finset (Fin 5)).erase j
      have heq : (∑ i ∈ R, c i*(x i : ℤ)) = ∑ i ∈ R, c i*(y i : ℤ) := by
        apply sum_congr rfl
        intro i hi
        rw [hOther i (mem_erase.mp hi).1]
      have hxS : (∑ i ∈ R, c i*(x i : ℤ))+c j*(x j : ℤ) = b :=
        (sum_erase_add _ _ (mem_univ j)).trans hX
      have hyS : (∑ i ∈ R, c i*(y i : ℤ))+c j*(y j : ℤ) = b :=
        (sum_erase_add _ _ (mem_univ j)).trans hY
      have hJ : (x j : ℤ)=(y j : ℤ) := mul_left_cancel₀ hj (by linarith only [hxS,hyS,heq])
      funext i
      by_cases hi : i=j
      · subst i
        exact_mod_cast hJ
      · exact hOther i hi
  simpa [T,Fintype.card_piFinset_const] using hcount

/-- Every fixed nontrivial affine relation on five selected coordinates
has target-scale cubic eighth energy, uniformly in its coefficients and
constant term. Zero coefficients allow fewer than five coordinates. -/
theorem fixed_affine_collision_count (P : Polynomial ℤ) (hP : P.natDegree=3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1≤M → ∀ A ⊆ Icc 1 M, ∀ e : Selection,
      ∀ c : Fin 5 → ℤ, (∃ j, c j≠0) → ∀ b : ℤ, ∀ G : Finset Octuple,
      (∀ z ∈ G, (∀ i, z i ∈ A) ∧ balance P z=0 ∧ affine c (z ∘ e)=b) →
      (G.card : ℝ) ≤ C*(M : ℝ)^ε*(A.card : ℝ)^5 := by
  obtain ⟨C,hC,hcomp⟩ := completing_five_indices P hP ε hε
  refine ⟨C,hC,?_⟩
  intro M hM A hA e c hc b G hG
  let F := affineFronts A c b
  have hG' : ∀ z ∈ G, (∀ i, z i ∈ A) ∧ balance P z=0 ∧ z ∘ e ∈ F := by
    intro z hz
    obtain ⟨hm,hw,he⟩ := hG z hz
    exact ⟨hm,hw,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => hm (e i)),he⟩⟩
  have hF : (F.card : ℝ) ≤ (A.card : ℝ)^4 := by exact_mod_cast affine_front_count A c b hc
  calc
    _ ≤ C*(M : ℝ)^ε*(F.card : ℝ)*(A.card : ℝ) := hcomp M hM A hA e F G hG'
    _ ≤ C*(M : ℝ)^ε*(A.card : ℝ)^4*(A.card : ℝ) := by gcongr
    _ = _ := by ring

abbrev Rule := Selection × (Fin 5 → ℤ) × ℤ

/-- A finite collection of affine relations costs at most its cardinality
times one slice. Bounds are uniform in the coefficients and constants. -/
theorem finite_affine_collision_count (P : Polynomial ℤ) (hP : P.natDegree=3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1≤M → ∀ A ⊆ Icc 1 M,
      ∀ H : Finset Rule, (∀ k ∈ H, ∃ j, k.2.1 j≠0) → ∀ G : Finset Octuple,
      (∀ z ∈ G, (∀ i, z i ∈ A) ∧ balance P z=0 ∧
        ∃ k ∈ H, affine k.2.1 (z ∘ k.1)=k.2.2) →
      (G.card : ℝ) ≤ C*(M : ℝ)^ε*(A.card : ℝ)^5*(H.card : ℝ) := by
  classical
  obtain ⟨C,hC,hbound⟩ := fixed_affine_collision_count P hP ε hε
  refine ⟨C,hC,?_⟩
  intro M hM A hA H hH G hG
  let F (k : Rule) := G.filter (fun z => affine k.2.1 (z ∘ k.1)=k.2.2)
  have hcover : G ⊆ H.biUnion F := by
    intro z hz
    obtain ⟨k,hk,he⟩ := (hG z hz).2.2
    exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨hz,he⟩⟩
  have hF (k : Rule) (hk : k ∈ H) : ((F k).card : ℝ) ≤ C*(M : ℝ)^ε*(A.card : ℝ)^5 := by
    apply hbound M hM A hA k.1 k.2.1 (hH k hk) k.2.2 (F k)
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    exact ⟨(hG z hz).1,(hG z hz).2.1,he⟩
  calc
    _ ≤ ∑ k ∈ H, ((F k).card : ℝ) := by
      exact_mod_cast (card_le_card hcover).trans card_biUnion_le
    _ ≤ ∑ _k ∈ H, C*(M : ℝ)^ε*(A.card : ℝ)^5 := sum_le_sum hF
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

def shortRelation (z : Octuple) : Prop :=
  ∃ e : Selection, ∃ c : Fin 5 → ℤ,
    (∀ i, -1 ≤ c i ∧ c i ≤ 1) ∧ (∃ i, c i≠0) ∧ affine c (z ∘ e)=0

private theorem rule_product_mem (E : Finset Selection) (J : Finset (Fin 5 → ℤ))
    (O : Finset ℤ) (k : Rule) :
    k ∈ E.product ((J.filter (fun c => ∃ j, c j≠0)).product O) ↔
      k.1 ∈ E ∧ (k.2.1 ∈ J ∧ (∃ j, k.2.1 j≠0)) ∧ k.2.2 ∈ O := by
  let U := J.filter (fun c => ∃ j, c j≠0)
  change k ∈ E.product (U.product O) ↔ _
  constructor
  · intro hk
    have h₁ := (mem_product (s := E) (t := U.product O) (p := k)).mp hk
    have h₂ := (mem_product (s := U) (t := O) (p := k.2)).mp h₁.2
    exact ⟨h₁.1,mem_filter.mp h₂.1,h₂.2⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact (mem_product (s := E) (t := U.product O) (p := k)).mpr
      ⟨h₁,(mem_product (s := U) (t := O) (p := k.2)).mpr ⟨mem_filter.mpr h₂,h₃⟩⟩

set_option maxHeartbeats 800000 in
/-- All nonzero homogeneous relations with coefficients in `{-1,0,1}`
on at most five positions can be removed at target scale simultaneously. -/
theorem short_relation_count (P : Polynomial ℤ) (hP : P.natDegree=3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1≤M → ∀ A ⊆ Icc 1 M, ∀ G : Finset Octuple,
      (∀ z ∈ G, (∀ i, z i ∈ A) ∧ balance P z=0 ∧ shortRelation z) →
      (G.card : ℝ) ≤ C*(M : ℝ)^ε*(A.card : ℝ)^5 := by
  let E : Finset Selection := univ
  let J : Finset (Fin 5 → ℤ) := Fintype.piFinset (fun _ : Fin 5 => Icc (-1 : ℤ) 1)
  let O : Finset ℤ := {0}
  let H : Finset Rule := E.product ((J.filter (fun c => ∃ i, c i≠0)).product O)
  have hH (k : Rule) (hk : k ∈ H) : ∃ i, k.2.1 i≠0 :=
    ((rule_product_mem E J O k).mp hk).2.1.2
  obtain ⟨C,hC,hbound⟩ := finite_affine_collision_count P hP ε hε
  refine ⟨C*((H.card : ℝ)+1),by positivity,?_⟩
  intro M hM A hA G hG
  have hG' (z : Octuple) (hz : z ∈ G) : (∀ i, z i ∈ A) ∧ balance P z=0 ∧
      ∃ k ∈ H, affine k.2.1 (z ∘ k.1)=k.2.2 := by
    obtain ⟨hm,hw,e,c,hc,hne,he⟩ := hG z hz
    have hJ : c ∈ J := Fintype.mem_piFinset.mpr (fun i => mem_Icc.mpr (hc i))
    refine ⟨hm,hw,(e,c,0),?_,he⟩
    exact (rule_product_mem E J O (e,c,0)).mpr ⟨mem_univ _,⟨hJ,hne⟩,mem_singleton_self _⟩
  calc
    _ ≤ C*(M : ℝ)^ε*(A.card : ℝ)^5*(H.card : ℝ) := hbound M hM A hA H hH G hG'
    _ ≤ C*(M : ℝ)^ε*(A.card : ℝ)^5*((H.card : ℝ)+1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

def join (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : Octuple := Fin.append z.1 z.2

theorem join_injective : Function.Injective join := by
  intro z w h
  apply Prod.ext
  · funext i
    simpa only [join,Fin.append_left] using congrFun h (Fin.castAdd 4 i)
  · funext i
    simpa only [join,Fin.append_right] using congrFun h (Fin.natAdd 4 i)

theorem join_mem {A : Finset ℕ} {z : (Fin 4 → ℕ) × (Fin 4 → ℕ)}
    (h₁ : ∀ i, z.1 i ∈ A) (h₂ : ∀ i, z.2 i ∈ A) : ∀ i, join z i ∈ A := by
  intro i
  refine Fin.addCases (m := 4) (n := 4) (fun j => ?_) (fun j => ?_) i
  · simpa [join] using h₁ j
  · simpa only [join,Fin.append_right] using h₂ j

theorem join_balance (P : Polynomial ℤ) (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) :
    balance P (join z) = (∑ i, value P (z.1 i)) - ∑ i, value P (z.2 i) := by
  unfold balance
  rw [Fin.sum_univ_add (a := 4) (b := 4)]
  have h₁ (i : Fin 4) : sign (Fin.castAdd 4 i)=1 := by
    unfold sign
    rw [ite_eq_left]
    exact i.isLt
  have h₂ (i : Fin 4) : sign (Fin.natAdd 4 i) = -1 := by
    unfold sign
    rw [ite_eq_right]
    change ¬ 4+i.val<4
    omega
  simp only [join,Fin.append_left,Fin.append_right,h₁,h₂,one_mul,neg_one_mul,Finset.sum_neg_distrib,
    sub_eq_add_neg]

end

end GoldbachCubicFiveRelations

/-! Distinct positive pairs with a specified difference of cubic values
have uniformly small fibres. The zero-difference locus is bounded solely
in terms of the coefficients. -/

open Finset GoldbachCubicPairFibres

namespace GoldbachCubicDistinctDifference

private theorem eval_cubic (P : Polynomial ℤ) (hP : P.natDegree=3) (x : ℤ) :
    P.eval x = P.coeff 3*x^3+P.coeff 2*x^2+P.coeff 1*x+P.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range' (n := 4) (by omega)]
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,mul_one]
  ring

private theorem distinct_roots_bound (P : Polynomial ℤ) (hP : P.natDegree=3)
    (x y : ℕ) (hxy : x≠y) (h : value P x=value P y) :
    x+y ≤ 2*((P.coeff 2).natAbs+(P.coeff 1).natAbs)+1 := by
  let a := P.coeff 3
  let b := P.coeff 2
  let c := P.coeff 1
  let u : ℤ := x
  let v : ℤ := y
  let s := u+v
  let F := u^2+u*v+v^2
  have ha : a≠0 := by
    have hn : P ≠ 0 := by rintro rfl; simp at hP
    simpa [a,Polynomial.leadingCoeff,hP] using Polynomial.leadingCoeff_ne_zero.mpr hn
  have ha' : 1 ≤ |a| := by have hh := abs_pos.mpr ha; omega
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have hs : 0 ≤ s := by unfold s; positivity
  have hF : 0 ≤ F := by unfold F; positivity
  have hp : (u-v)*(a*F+b*s+c)=0 := by
    change P.eval u=P.eval v at h
    rw [eval_cubic P hP,eval_cubic P hP] at h
    unfold a b c F s
    linear_combination h
  have hne : u-v ≠ 0 := sub_ne_zero.mpr (by unfold u v; exact_mod_cast hxy)
  have hq : a*F=-(b*s)+(-c) := by
    have hq := (mul_eq_zero.mp hp).resolve_left hne
    linarith only [hq]
  have habs : |a| * F ≤ |b| * s + |c| := by
    calc
      _ = |a*F| := by rw [abs_mul,abs_of_nonneg hF]
      _ = |-(b*s)+(-c)| := by rw [hq]
      _ ≤ _ := by
        simpa only [abs_neg,abs_mul,abs_of_nonneg hs] using abs_add_le (-(b*s)) (-c)
  have hbound : s^2 ≤ 2*(|b| * s + |c|) := by
    have h₁ := mul_le_mul_of_nonneg_right ha' hF
    rw [one_mul] at h₁
    unfold s F at *
    nlinarith only [h₁,habs,sq_nonneg u,sq_nonneg v]
  have hs' : s ≤ 2*((b.natAbs : ℤ)+(c.natAbs : ℤ))+1 := by
    rw [Int.natCast_natAbs,Int.natCast_natAbs]
    by_contra! hh
    have hs1 : 1 ≤ s := by have h₁ := abs_nonneg b; have h₂ := abs_nonneg c; omega
    have hmul := mul_pos (show 0 < s-2*(|b| + |c|) by omega) (show 0 < s by omega)
    have hmul' := mul_le_mul_of_nonneg_left hs1 (show 0 ≤ |c| by positivity)
    nlinarith only [hbound,hmul,hmul']
  have hh : ((x+y : ℕ) : ℤ) ≤ ((2*(b.natAbs+c.natAbs)+1 : ℕ) : ℤ) := by
    simpa only [s,u,v,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using hs'
  exact_mod_cast hh

/-- Off the equal-index diagonal, there are `O_{P,ε}(M^ε)` representations
of any prescribed difference of two cubic values. -/
theorem uniform_distinct_difference_fibre (P : Polynomial ℤ) (hP : P.natDegree=3) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1≤M → ∀ w : ℤ, ∀ F : Finset (ℕ × ℕ),
      (∀ z ∈ F, 1 ≤ z.1 ∧ 1 ≤ z.2 ∧ z.1 ≤ M ∧ z.2 ≤ M ∧ z.1≠z.2 ∧
        value P z.1-value P z.2=w) →
      (F.card : ℝ) ≤ C*(M : ℝ)^ε := by
  let δ := ε/(P.natDegree : ℝ)
  have hd : 0 < P.natDegree := by omega
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨J,hJ,hdiv⟩ := GoldbachPolynomialDivisors.divisor_bound hδ
  let B := 2*((P.coeff 2).natAbs+(P.coeff 1).natAbs)+1
  let H := 6*J*(GoldbachPolynomialMagnitude.coefficientBound P)^δ
  let C := H+((B+1 : ℕ) : ℝ)^2
  have hH : 0 < H := by
    unfold H
    have hh := GoldbachPolynomialMagnitude.coefficientBound_pos P
    positivity
  refine ⟨C,by unfold C; positivity,?_⟩
  intro M hM w F hF
  have hbase : (1 : ℝ) ≤ (M : ℝ)^ε := Real.one_le_rpow (by exact_mod_cast hM) hε.le
  by_cases hw : w=0
  · have hsub : F ⊆ (range (B+1)).product (range (B+1)) := by
      intro z hz
      obtain ⟨_,_,_,_,hne,he⟩ := hF z hz
      rw [hw] at he
      have hb : z.1+z.2 ≤ B := distinct_roots_bound P hP z.1 z.2 hne (sub_eq_zero.mp he)
      exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
    have hcnt : (F.card : ℝ) ≤ ((B+1 : ℕ) : ℝ)^2 := by
      have hb := card_le_card hsub
      rw [show ((range (B+1)).product (range (B+1))).card =
        (range (B+1)).card*(range (B+1)).card from card_product _ _, card_range, ← pow_two] at hb
      exact_mod_cast hb
    calc
      _ ≤ _ := hcnt
      _ ≤ C := by unfold C; exact le_add_of_nonneg_left hH.le
      _ ≤ _ := le_mul_of_one_le_right (by unfold C; positivity) hbase
  · by_cases hN : F.Nonempty
    · obtain ⟨z,hz⟩ := hN
      obtain ⟨_,_,hx,hy,_,he⟩ := hF z hz
      have hsize : ((w.natAbs : ℕ) : ℝ)^δ ≤
          (GoldbachPolynomialMagnitude.coefficientBound P)^δ*(M : ℝ)^ε := by
        rw [← he]
        exact GoldbachPolynomialMagnitude.rpow_natAbs_eval_sub_le P hd ε hε M z.1 z.2 hM hx hy
      let J₀ := Icc (0 : ℤ) (M : ℤ)
      have hmapped : F.card ≤ (GoldbachPolynomialDifference.differencePairs P J₀ w).card := by
        apply card_le_card_of_injOn (fun z : ℕ × ℕ => ((z.2 : ℤ),(z.1 : ℤ)))
        · intro y hy
          obtain ⟨_,_,h₁,h₂,_,hw'⟩ := hF y hy
          have h₁' : (y.1 : ℤ) ≤ M := by exact_mod_cast h₁
          have h₂' : (y.2 : ℤ) ≤ M := by exact_mod_cast h₂
          refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by positivity,h₂'⟩,
            mem_Icc.mpr ⟨by positivity,h₁'⟩⟩,hw'⟩
        · intro a _ b _ hh
          have h₁ : (a.1 : ℤ) = (b.1 : ℤ) := congrArg Prod.snd hh
          have h₂ : (a.2 : ℤ) = (b.2 : ℤ) := congrArg Prod.fst hh
          exact Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂)
      have hcard := hmapped.trans (GoldbachPolynomialDifference.differencePairs_card_le P J₀ w (by omega) hw)
      rw [hP] at hcard
      have hcardR : (F.card : ℝ) ≤ 6*(w.natAbs.divisors.card : ℝ) := by exact_mod_cast hcard
      calc
        _ ≤ _ := hcardR
        _ ≤ 6*(J*(w.natAbs : ℝ)^δ) := mul_le_mul_of_nonneg_left (hdiv _ (Int.natAbs_pos.mpr hw)) (by norm_num)
        _ ≤ 6*(J*((GoldbachPolynomialMagnitude.coefficientBound P)^δ*(M : ℝ)^ε)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsize hJ.le) (by norm_num)
        _ = H*(M : ℝ)^ε := by unfold H; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by unfold C; exact le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
    · rw [not_nonempty_iff_eq_empty.mp hN,card_empty,Nat.cast_zero]
      unfold C H
      have hh := GoldbachPolynomialMagnitude.coefficientBound_pos P
      positivity

/-- Allow both signs when completing a pair, with distinct indices. The
same bound covers sum and difference fibres. -/
theorem uniform_signed_pair_fibre (P : Polynomial ℤ) (hP : P.natDegree=3) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1≤M → ∀ a b w : ℤ, (a=1 ∨ a= -1) → (b=1 ∨ b= -1) →
      ∀ F : Finset (ℕ × ℕ),
      (∀ z ∈ F, 1 ≤ z.1 ∧ 1 ≤ z.2 ∧ z.1 ≤ M ∧ z.2 ≤ M ∧ z.1≠z.2 ∧
        a*value P z.1+b*value P z.2=w) →
      (F.card : ℝ) ≤ C*(M : ℝ)^ε := by
  obtain ⟨C,hC,hc⟩ := uniform_pair_fibre P hP ε hε
  obtain ⟨K,hK,hk⟩ := uniform_distinct_difference_fibre P hP ε hε
  refine ⟨C+K,by positivity,?_⟩
  intro M hM a b w ha hb F hF
  have hc' : C*(M : ℝ)^ε ≤ (C+K)*(M : ℝ)^ε := mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hK.le) (by positivity)
  have hk' : K*(M : ℝ)^ε ≤ (C+K)*(M : ℝ)^ε := mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left hC.le) (by positivity)
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · apply le_trans _ hc'
    apply hc M hM w F
    intro z hz
    obtain ⟨h₁,h₂,h₃,h₄,_,he⟩ := hF z hz
    exact ⟨h₁,h₂,h₃,h₄,by linarith only [he]⟩
  · apply le_trans _ hk'
    apply hk M hM w F
    intro z hz
    obtain ⟨h₁,h₂,h₃,h₄,hn,he⟩ := hF z hz
    exact ⟨h₁,h₂,h₃,h₄,hn,by linarith only [he]⟩
  · apply le_trans _ hk'
    apply hk M hM (-w) F
    intro z hz
    obtain ⟨h₁,h₂,h₃,h₄,hn,he⟩ := hF z hz
    exact ⟨h₁,h₂,h₃,h₄,hn,by linarith only [he]⟩
  · apply le_trans _ hc'
    apply hc M hM (-w) F
    intro z hz
    obtain ⟨h₁,h₂,h₃,h₄,_,he⟩ := hF z hz
    exact ⟨h₁,h₂,h₃,h₄,by linarith only [he]⟩

end GoldbachCubicDistinctDifference

/-! Quantitative projection counts for nonzero algebraic relations on
coordinates chosen from a common finite set. -/

open Finset

namespace GoldbachAlgebraicFronts

noncomputable section

def relation {n : ℕ} (Q : MvPolynomial (Fin n) ℤ) (z : Fin n → ℕ) : Prop :=
  MvPolynomial.eval (fun i => (z i : ℤ)) Q=0

def valid {n : ℕ} (A : Finset ℕ) (Q : MvPolynomial (Fin n) ℤ) : Finset (Fin n → ℕ) := by
  classical
  exact (Fintype.piFinset (fun _ : Fin n => A)).filter (relation Q)

theorem mem_valid {n : ℕ} {A : Finset ℕ} {Q : MvPolynomial (Fin n) ℤ} {z : Fin n → ℕ} :
    z ∈ valid A Q ↔ (∀ i, z i ∈ A) ∧ relation Q z := by
  classical
  simp only [valid,mem_filter,Fintype.mem_piFinset]

/-- Schwartz–Zippel in ordered positive-integer coordinates. The linear
dependence on total degree is uniform in the coefficients. -/
theorem algebraic_front_count (n : ℕ) (A : Finset ℕ) (Q : MvPolynomial (Fin (n+1)) ℤ)
    (hQ : Q≠0) : (valid A Q).card ≤ Q.totalDegree*A.card^n := by
  classical
  by_cases hA : A.Nonempty
  · let B := A.image (fun a : ℕ => (a : ℤ))
    let F := (Fintype.piFinset (fun _ : Fin (n+1) => B)).filter (fun z => MvPolynomial.eval z Q=0)
    have hBA : B.card=A.card := card_image_of_injective A Int.ofNat_injective
    have hB : (0 : ℚ≥0) < (B.card : ℚ≥0) := by
      exact_mod_cast (show 0 < B.card by rw [hBA]; exact card_pos.mpr hA)
    have hsub : (valid A Q).card ≤ F.card := by
      apply card_le_card_of_injOn (fun (z : Fin (n+1) → ℕ) i => (z i : ℤ))
      · intro z hz
        obtain ⟨hm,he⟩ := mem_valid.mp hz
        exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => mem_image_of_mem _ (hm i)),he⟩
      · intro x _ y _ h
        funext i
        exact Int.ofNat_injective (congrFun h i)
    have hSZ := MvPolynomial.schwartz_zippel_totalDegree hQ B
    change (F.card : ℚ≥0)/(B.card : ℚ≥0)^(n+1) ≤ (Q.totalDegree : ℚ≥0)/(B.card : ℚ≥0) at hSZ
    have hcnt : (F.card : ℚ≥0) ≤ (Q.totalDegree : ℚ≥0)*(B.card : ℚ≥0)^n := by
      calc
        _ ≤ (Q.totalDegree : ℚ≥0)/(B.card : ℚ≥0)*(B.card : ℚ≥0)^(n+1) :=
          (div_le_iff₀ (pow_pos hB _)).mp hSZ
        _ = _ := by
          rw [pow_succ,← mul_assoc]
          rw [mul_comm ((Q.totalDegree : ℚ≥0)/(B.card : ℚ≥0)),mul_assoc,div_mul_cancel₀ _ hB.ne']
          ring
    rw [hBA] at hcnt
    exact hsub.trans (by exact_mod_cast hcnt)
  · have hA' := not_nonempty_iff_eq_empty.mp hA
    have hzero : valid A Q = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have h := (mem_valid.mp hx).1 0
      simp [hA'] at h
    simp [hzero]

def affinePolynomial {n : ℕ} (c : Fin n → ℤ) (b : ℤ) : MvPolynomial (Fin n) ℤ :=
  (∑ i, MvPolynomial.C (c i)*MvPolynomial.X i)-MvPolynomial.C b

theorem affinePolynomial_eval {n : ℕ} (c : Fin n → ℤ) (b : ℤ) (x : Fin n → ℤ) :
    MvPolynomial.eval x (affinePolynomial c b)=(∑ i, c i*x i)-b := by
  classical
  simp only [affinePolynomial,MvPolynomial.eval_sub,MvPolynomial.eval_sum,MvPolynomial.eval_mul,
    MvPolynomial.eval_C,MvPolynomial.eval_X]

theorem affinePolynomial_ne {n : ℕ} (c : Fin n → ℤ) (b : ℤ) (h : ∃ j, c j≠0) :
    affinePolynomial c b≠0 := by
  classical
  obtain ⟨j,hj⟩ := h
  intro hz
  have h₀ := congrArg (MvPolynomial.eval (fun _ : Fin n => (0 : ℤ))) hz
  rw [affinePolynomial_eval] at h₀
  have hb : b=0 := by simpa using h₀
  have h₁ := congrArg (MvPolynomial.eval (fun i : Fin n => if i=j then (1 : ℤ) else 0)) hz
  rw [affinePolynomial_eval,hb,sub_zero] at h₁
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h₁
  exact hj h₁

theorem affinePolynomial_degree {n : ℕ} (c : Fin n → ℤ) (b : ℤ) :
    (affinePolynomial c b).totalDegree ≤ 1 := by
  unfold affinePolynomial
  apply (MvPolynomial.totalDegree_sub_C_le _ _).trans
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  have hC : (MvPolynomial.C (c i) : MvPolynomial (Fin n) ℤ).totalDegree=0 :=
    MvPolynomial.totalDegree_C _
  exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [hC,MvPolynomial.totalDegree_X])

theorem affinePolynomial_relation_iff {n : ℕ} (c : Fin n → ℤ) (b : ℤ) (x : Fin n → ℕ) :
    relation (affinePolynomial c b) x ↔ (∑ i, c i*(x i : ℤ))=b := by
  unfold relation
  rw [affinePolynomial_eval,sub_eq_zero]

end

end GoldbachAlgebraicFronts

/-! Six-coordinate constraints are enough on the distinct-index residual.
The complement contains exactly two coordinates, whose signed cubic sum
has a uniform pointwise bound, whatever their signs. -/

open Finset GoldbachCubicPairFibres GoldbachCubicFiveRelations
  GoldbachCubicDistinctDifference GoldbachAlgebraicFronts

namespace GoldbachCubicSixRelations

noncomputable section

abbrev Six := Fin 6 → ℕ
abbrev Selection := Fin 6 ↪ Fin 8

private theorem complement_positions (e : Selection) : ∃ p q : Fin 8,
    p≠q ∧ ∀ i, (∃ j, e j=i) ∨ i=p ∨ i=q := by
  classical
  let B := (univ : Finset (Fin 6)).map e
  let D := Bᶜ
  have hD : D.card=2 := by
    rw [show D=Bᶜ by rfl,card_compl]
    simp [B]
  obtain ⟨p,q,hpq,he⟩ := card_eq_two.mp hD
  refine ⟨p,q,hpq,?_⟩
  intro i
  by_cases hi : i ∈ B
  · obtain ⟨j,_,hj⟩ := mem_map.mp hi
    exact Or.inl ⟨j,hj⟩
  · have hm : i ∈ D := mem_compl.mpr hi
    rw [he] at hm
    exact Or.inr (by simpa only [mem_insert,mem_singleton] using hm)

private theorem pair_equal_from_rest (P : Polynomial ℤ) (x y : Octuple) {p q : Fin 8}
    (hpq : p≠q) (hx : balance P x=0) (hy : balance P y=0)
    (hrest : ∀ i, i≠p → i≠q → x i=y i) :
    sign p*value P (x p)+sign q*value P (x q)=sign p*value P (y p)+sign q*value P (y q) := by
  let Δ (i : Fin 8) := sign i*(value P (x i)-value P (y i))
  have hΔ : ∑ i, Δ i = 0 := by
    simp only [Δ,mul_sub,Finset.sum_sub_distrib]
    change balance P x-balance P y=0
    rw [hx,hy,sub_self]
  have hsmall : (∑ i ∈ ({p,q} : Finset (Fin 8)), Δ i) = ∑ i, Δ i := by
    apply Finset.sum_subset (subset_univ _)
    intro i _ hi
    have hp : i≠p := fun h => hi (by simp [h])
    have hq : i≠q := fun h => hi (by simp [h])
    simp only [Δ,hrest i hp hq,sub_self,mul_zero]
  have h := hsmall.trans hΔ
  simp only [sum_insert (show p ∉ ({q} : Finset (Fin 8)) by simpa), sum_singleton, Δ] at h
  linear_combination h

/-- For all-distinct cubic octuples, six selected coordinates have at most
`C M^ε` completions. The choice of positions does not affect the constant. -/
theorem completing_six_indices (P : Polynomial ℤ) (hP : P.natDegree=3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1≤M → ∀ A ⊆ Icc 1 M, ∀ e : Selection,
      ∀ F : Finset Six, ∀ G : Finset Octuple,
      (∀ z ∈ G, (∀ i, z i ∈ A) ∧ balance P z=0 ∧ Function.Injective z ∧ z ∘ e ∈ F) →
      (G.card : ℝ) ≤ C*(M : ℝ)^ε*(F.card : ℝ) := by
  classical
  obtain ⟨C,hC,hcap⟩ := uniform_signed_pair_fibre P hP ε hε
  refine ⟨C,hC,?_⟩
  intro M hM A hA e F G hG
  obtain ⟨p,q,hpq,hcover⟩ := complement_positions e
  let key (z : Octuple) : Six := z ∘ e
  have hkey : ∀ z ∈ G, key z ∈ F := fun z hz => (hG z hz).2.2.2
  let rows (a : Six) := G.filter (fun z => key z=a)
  have hrest {a : Six} {x y : Octuple} (hx : x ∈ rows a) (hy : y ∈ rows a) :
      ∀ i, i≠p → i≠q → x i=y i := by
    intro i hpi hqi
    have h := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    rcases hcover i with (⟨j,rfl⟩ | h | h)
    · exact congrFun h j
    · exact (hpi h).elim
    · exact (hqi h).elim
  have hs (i : Fin 8) : sign i=1 ∨ sign i= -1 := by
    unfold sign
    split <;> simp
  let enc (z : Octuple) := (z p,z q)
  have hrow (a : Six) : ((rows a).card : ℝ) ≤ C*(M : ℝ)^ε := by
    by_cases hN : (rows a).Nonempty
    · obtain ⟨x,hx⟩ := hN
      have hinj : Set.InjOn enc ↑(rows a) := by
        intro y hy z hz he
        funext i
        by_cases hi : i=p
        · subst i
          exact congrArg Prod.fst he
        · by_cases hi' : i=q
          · subst i
            exact congrArg Prod.snd he
          · exact hrest hy hz i hi hi'
      rw [← card_image_of_injOn hinj]
      apply hcap M hM (sign p) (sign q) (sign p*value P (x p)+sign q*value P (x q)) (hs p) (hs q)
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      have hyG := (mem_filter.mp hy).1
      have hxG := (mem_filter.mp hx).1
      obtain ⟨hp,hp'⟩ := mem_Icc.mp (hA ((hG y hyG).1 p))
      obtain ⟨hq,hq'⟩ := mem_Icc.mp (hA ((hG y hyG).1 q))
      have hne : y p≠y q := fun hh => hpq ((hG y hyG).2.2.1 hh)
      exact ⟨hp,hq,hp',hq',hne,pair_equal_from_rest P y x hpq
        (hG y hyG).2.1 (hG x hxG).2.1 (hrest hy hx)⟩
    · rw [not_nonempty_iff_eq_empty.mp hN,card_empty,Nat.cast_zero]
      positivity
  have hcount : G.card = ∑ a ∈ F, (rows a).card := card_eq_sum_card_fiberwise hkey
  calc
    _ = ∑ a ∈ F, ((rows a).card : ℝ) := by exact_mod_cast hcount
    _ ≤ ∑ _a ∈ F, C*(M : ℝ)^ε := sum_le_sum (fun a _ => hrow a)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

/-- Any nonzero algebraic relation among six positions removes a slice of
cubic collisions at the desired fifth-power scale. Its total degree is
the only loss from the choice of relation. -/
theorem fixed_algebraic_collision_count (P : Polynomial ℤ) (hP : P.natDegree=3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1≤M → ∀ A ⊆ Icc 1 M, ∀ e : Selection,
      ∀ Q : MvPolynomial (Fin 6) ℤ, Q≠0 → ∀ G : Finset Octuple,
      (∀ z ∈ G, (∀ i, z i ∈ A) ∧ balance P z=0 ∧ Function.Injective z ∧ relation Q (z ∘ e)) →
      (G.card : ℝ) ≤ C*(M : ℝ)^ε*(Q.totalDegree : ℝ)*(A.card : ℝ)^5 := by
  obtain ⟨C,hC,hbound⟩ := completing_six_indices P hP ε hε
  refine ⟨C,hC,?_⟩
  intro M hM A hA e Q hQ G hG
  let F := valid A Q
  have hG' (z : Octuple) (hz : z ∈ G) : (∀ i, z i ∈ A) ∧ balance P z=0 ∧
      Function.Injective z ∧ z ∘ e ∈ F := by
    obtain ⟨hm,hw,hi,hr⟩ := hG z hz
    exact ⟨hm,hw,hi,mem_valid.mpr ⟨fun i => hm (e i),hr⟩⟩
  have hF : (F.card : ℝ) ≤ (Q.totalDegree : ℝ)*(A.card : ℝ)^5 := by
    exact_mod_cast algebraic_front_count 5 A Q hQ
  calc
    _ ≤ C*(M : ℝ)^ε*(F.card : ℝ) := hbound M hM A hA e F G hG'
    _ ≤ C*(M : ℝ)^ε*((Q.totalDegree : ℝ)*(A.card : ℝ)^5) :=
      mul_le_mul_of_nonneg_left hF (by positivity)
    _ = _ := by ring

private theorem repeated_has_five_relation (z : Octuple) (h : ¬Function.Injective z) :
    GoldbachCubicFiveRelations.shortRelation z := by
  classical
  have hh : ∃ p q : Fin 8, p≠q ∧ z p=z q := by
    by_contra hn
    apply h
    intro p q he
    by_contra hpq
    exact hn ⟨p,q,hpq,he⟩
  obtain ⟨p,q,hpq,hz⟩ := hh
  let T := (((univ : Finset (Fin 8)).erase p).erase q)
  have hq : q ∈ (univ : Finset (Fin 8)).erase p := mem_erase.mpr ⟨hpq.symm,mem_univ _⟩
  have hcard : T.card=6 := by
    unfold T
    rw [card_erase_of_mem hq,card_erase_of_mem (mem_univ p)]
    simp
  obtain ⟨U,hUT,hU⟩ := exists_subset_card_eq (s := T) (n := 3) (by omega)
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := card_eq_three.mp hU
  have hpair (i : Fin 8) (hi : i ∈ U) : i≠p ∧ i≠q := by
    obtain ⟨hi₁,hi₂⟩ := mem_erase.mp (hUT hi)
    exact ⟨(mem_erase.mp hi₂).1,hi₁⟩
  obtain ⟨hap,haq⟩ := hpair a (by simp [he])
  obtain ⟨hbp,hbq⟩ := hpair b (by simp [he])
  obtain ⟨hcp,hcq⟩ := hpair c (by simp [he])
  let e : GoldbachCubicFiveRelations.Selection := ⟨![p,q,a,b,c],by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      norm_num at hij ⊢ <;> aesop⟩
  let coeff : Fin 5 → ℤ := ![1,-1,0,0,0]
  have hcoeff : ∀ i, -1 ≤ coeff i ∧ coeff i ≤ 1 := by decide
  refine ⟨e,coeff,hcoeff,⟨0,by decide⟩,?_⟩
  simp only [GoldbachCubicFiveRelations.affine,Fin.sum_univ_five,Function.comp_apply]
  change 1*(z p : ℤ)+(-1)*(z q : ℤ)+0*(z a : ℤ)+0*(z b : ℤ)+0*(z c : ℤ)=0
  rw [hz]
  ring

abbrev Rule := Selection × (Fin 6 → ℤ)

def shortRelation (z : Octuple) : Prop :=
  ∃ e : Selection, ∃ c : Fin 6 → ℤ,
    (∀ i, -1 ≤ c i ∧ c i ≤ 1) ∧ (∃ i, c i≠0) ∧ ∑ i, c i*(z (e i) : ℤ)=0

private theorem rule_product_mem (E : Finset Selection) (J : Finset (Fin 6 → ℤ))
    (k : Rule) :
    k ∈ E.product (J.filter (fun c => ∃ j, c j≠0)) ↔
      k.1 ∈ E ∧ k.2 ∈ J ∧ (∃ j, k.2 j≠0) := by
  constructor
  · intro hk
    obtain ⟨he,hc⟩ := mem_product.mp hk
    obtain ⟨hj,hne⟩ := mem_filter.mp hc
    exact ⟨he,hj,hne⟩
  · rintro ⟨he,hj,hne⟩
    exact mem_product.mpr ⟨he,mem_filter.mpr ⟨hj,hne⟩⟩

private theorem distinct_short_relation_count (P : Polynomial ℤ) (hP : P.natDegree=3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1≤M → ∀ A ⊆ Icc 1 M, ∀ G : Finset Octuple,
      (∀ z ∈ G, (∀ i, z i ∈ A) ∧ balance P z=0 ∧ Function.Injective z ∧ shortRelation z) →
      (G.card : ℝ) ≤ C*(M : ℝ)^ε*(A.card : ℝ)^5 := by
  let E : Finset Selection := univ
  let J : Finset (Fin 6 → ℤ) := Fintype.piFinset (fun _ : Fin 6 => Icc (-1 : ℤ) 1)
  let H : Finset Rule := E.product (J.filter (fun c => ∃ j, c j≠0))
  obtain ⟨C,hC,hbound⟩ := fixed_algebraic_collision_count P hP ε hε
  refine ⟨C*((H.card : ℝ)+1),by positivity,?_⟩
  intro M hM A hA G hG
  let F (k : Rule) := G.filter (fun z => ∑ i, k.2 i*(z (k.1 i) : ℤ)=0)
  have hcover : G ⊆ H.biUnion F := by
    intro z hz
    obtain ⟨_,_,_,e,c,hc,hne,he⟩ := hG z hz
    have hcJ : c ∈ J := Fintype.mem_piFinset.mpr (fun i => mem_Icc.mpr (hc i))
    have hk : (e,c) ∈ H := (rule_product_mem E J (e,c)).mpr ⟨mem_univ _,hcJ,hne⟩
    exact mem_biUnion.mpr ⟨(e,c),hk,mem_filter.mpr ⟨hz,he⟩⟩
  have hF (k : Rule) (hk : k ∈ H) : ((F k).card : ℝ) ≤ C*(M : ℝ)^ε*(A.card : ℝ)^5 := by
    let Q := affinePolynomial k.2 0
    have hQ : Q≠0 := affinePolynomial_ne _ _ ((rule_product_mem E J k).mp hk).2.2
    have hQt : (Q.totalDegree : ℝ) ≤ 1 := by exact_mod_cast affinePolynomial_degree k.2 0
    have hh : ((F k).card : ℝ) ≤ C*(M : ℝ)^ε*(Q.totalDegree : ℝ)*(A.card : ℝ)^5 := by
      apply hbound M hM A hA k.1 Q hQ (F k)
      intro z hz
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      obtain ⟨hm,hw,hi,_⟩ := hG z hz
      refine ⟨hm,hw,hi,(affinePolynomial_relation_iff k.2 0 (z ∘ k.1)).mpr ?_⟩
      exact he
    calc
      _ ≤ _ := hh
      _ ≤ C*(M : ℝ)^ε*1*(A.card : ℝ)^5 := by gcongr
      _ = _ := by ring
  calc
    _ ≤ ∑ k ∈ H, ((F k).card : ℝ) := by
      exact_mod_cast (card_le_card hcover).trans card_biUnion_le
    _ ≤ ∑ _k ∈ H, C*(M : ℝ)^ε*(A.card : ℝ)^5 := sum_le_sum hF
    _ = ((H.card : ℝ) * (C*(M : ℝ)^ε*(A.card : ℝ)^5)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ((H.card : ℝ)+1) * (C*(M : ℝ)^ε*(A.card : ℝ)^5) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

/-- All homogeneous ±1 relations on at most six positions may be removed
simultaneously, including the repeated-index part. -/
theorem short_relation_count (P : Polynomial ℤ) (hP : P.natDegree=3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1≤M → ∀ A ⊆ Icc 1 M, ∀ G : Finset Octuple,
      (∀ z ∈ G, (∀ i, z i ∈ A) ∧ balance P z=0 ∧ shortRelation z) →
      (G.card : ℝ) ≤ C*(M : ℝ)^ε*(A.card : ℝ)^5 := by
  classical
  obtain ⟨C,hC,hC'⟩ := distinct_short_relation_count P hP ε hε
  obtain ⟨K,hK,hK'⟩ := GoldbachCubicFiveRelations.short_relation_count P hP ε hε
  refine ⟨C+K,by positivity,?_⟩
  intro M hM A hA G hG
  let Gd := G.filter Function.Injective
  let Gr := G.filter (fun z => ¬Function.Injective z)
  have hsum : Gd.card+Gr.card=G.card := card_filter_add_card_filter_not (s := G) _
  have hGd : (Gd.card : ℝ) ≤ C*(M : ℝ)^ε*(A.card : ℝ)^5 := by
    apply hC' M hM A hA Gd
    intro z hz
    obtain ⟨hz,hinj⟩ := mem_filter.mp hz
    obtain ⟨hm,hw,hr⟩ := hG z hz
    exact ⟨hm,hw,hinj,hr⟩
  have hGr : (Gr.card : ℝ) ≤ K*(M : ℝ)^ε*(A.card : ℝ)^5 := by
    apply hK' M hM A hA Gr
    intro z hz
    obtain ⟨hz,hn⟩ := mem_filter.mp hz
    obtain ⟨hm,hw,_⟩ := hG z hz
    exact ⟨hm,hw,repeated_has_five_relation z hn⟩
  rw [← hsum,Nat.cast_add]
  calc
    _ ≤ _ := add_le_add hGd hGr
    _ = _ := by ring

end

end GoldbachCubicSixRelations

open Finset


open Finset GoldbachCubicFiveRelations

namespace GoldbachCubicSixFiniteRelation

def test (z : Octuple) : Prop :=
  ∃ e : Fin 6 → Fin 8, ∃ c : Fin 6 → Fin 3,
    Function.Injective e ∧ (∃ i, c i ≠ 1) ∧
    (∑ i, (((c i : ℕ) : ℤ)-1)*(z (e i) : ℤ))=0

/-- Finite encodings of the coefficient choices give the same height-one
relation that is counted by the algebraic completion argument. -/
theorem test_iff (z : Octuple) : test z ↔ GoldbachCubicSixRelations.shortRelation z := by
  constructor
  · rintro ⟨e,c,he,hn,h₀⟩
    let s (i : Fin 6) : ℤ := ((c i : ℕ) : ℤ)-1
    refine ⟨⟨e,he⟩,s,?_,?_,h₀⟩
    · intro i
      have hc : (c i : ℕ)<3 := (c i).isLt
      have hc' : ((c i : ℕ) : ℤ)<3 := by exact_mod_cast hc
      have hzero : 0 ≤ ((c i : ℕ) : ℤ) := by positivity
      unfold s
      omega
    · obtain ⟨j,hj⟩ := hn
      refine ⟨j,?_⟩
      intro h
      apply hj
      apply Fin.ext
      unfold s at h
      change (c j : ℕ)=1
      omega
  · rintro ⟨e,c,hc,hne,h₀⟩
    have code_lt (i : Fin 6) : (c i+1).toNat<3 := by
      obtain ⟨h₁,h₂⟩ := hc i
      omega
    let t (i : Fin 6) : Fin 3 := ⟨(c i+1).toNat,code_lt i⟩
    have ht (i : Fin 6) : ((t i : ℕ) : ℤ)-1=c i := by
      change ((c i+1).toNat : ℤ)-1=c i
      have h₁ := (hc i).1
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ c i+1)]
      omega
    refine ⟨e,t,e.injective,?_,?_⟩
    · obtain ⟨j,hj⟩ := hne
      refine ⟨j,?_⟩
      intro he
      have h := ht j
      rw [he] at h
      exact hj (by simpa using h.symm)
    · simpa only [ht] using h₀

end GoldbachCubicSixFiniteRelation


open Finset

theorem Conjectures.Cuts.Taskaff37cc2582121318628cf4b : (by
  classical
  exact (∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   have x11 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x11 : Fin (4 : ℕ) → ℕ) => ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11 x12)) x1;                   let x12 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Prop := fun (x12 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => ∃ (x13 : Fin (6 : ℕ) → Fin (8 : ℕ)) (x14 : Fin (6 : ℕ) → Fin (3 : ℕ)), (∀ (x15 x16 : Fin (6 : ℕ)), x13 x15 = x13 x16 → x15 = x16) ∧ (∃ (x15 : Fin (6 : ℕ)), x14 x15 ≠ (1 : Fin (3 : ℕ))) ∧ ∑ x15 : Fin (6 : ℕ), (↑↑(x14 x15) - (1 : ℤ)) * ↑(Fin.append x12.1 x12.2 (x13 x15)) = (0 : ℤ);                   ↑{x13 ∈ x10.product x10 | x11 x13.1 = x11 x13.2 ∧ x12 x13}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (5 : ℕ))) := by
  classical
  intro P hP ε hε
  obtain ⟨C,hC,h⟩ := GoldbachCubicSixRelations.short_relation_count P hP ε hε
  refine ⟨C,hC,?_⟩
  intro M hM A hA T w rel
  let Q := (T.product T).filter (fun z => w z.1=w z.2 ∧ rel z)
  let V := Q.image GoldbachCubicFiveRelations.join
  change (Q.card : ℝ) ≤ _
  have hc : V.card=Q.card := card_image_of_injective _ GoldbachCubicFiveRelations.join_injective
  rw [← hc]
  apply h M (by omega) A hA V
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨ht,hw,hr⟩ := mem_filter.mp hz
  obtain ⟨h₁,h₂⟩ := mem_product.mp ht
  refine ⟨GoldbachCubicFiveRelations.join_mem (Fintype.mem_piFinset.mp h₁) (Fintype.mem_piFinset.mp h₂),?_,(GoldbachCubicSixFiniteRelation.test_iff _).mp hr⟩
  rw [GoldbachCubicFiveRelations.join_balance]
  exact sub_eq_zero.mpr hw
