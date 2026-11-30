import Mathlib

namespace GoldbachHighDegTotalSum

namespace PolyDiff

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
  have hC : ((Polynomial.C u).coeff k) = 0 := by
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
    (differencePolynomial P h u).eval x = P.eval (x + h) - P.eval x - u := by
  simp [differencePolynomial, Polynomial.taylor_apply, Polynomial.eval_comp]

def differencePairs (P : Polynomial ℤ) (A : Finset ℤ) (u : ℤ) : Finset (ℤ × ℤ) :=
  (A.product A).filter fun v => P.eval v.2 - P.eval v.1 = u

def signedDivisors (u : ℤ) : Finset ℤ :=
  (u.natAbs.divisors.image fun d : ℕ => (d : ℤ)) ∪
    (u.natAbs.divisors.image fun d : ℕ => -(d : ℤ))

theorem signedDivisors_card (u : ℤ) :
    (signedDivisors u).card ≤ 2 * u.natAbs.divisors.card := by
  unfold signedDivisors
  rw [two_mul]
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

theorem signedDivisors_mem {u h : ℤ} (hu : u ≠ 0) (hd : h ∣ u) :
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
  let B := (signedDivisors u).sigma fun h =>
    A.filter fun a => (differencePolynomial P h u).eval a = 0
  have himg : differencePairs P A u ⊆ B.image fun z => (z.2, z.2 + z.1) := by
    intro v hv
    rw [differencePairs, Finset.mem_filter] at hv
    rcases hv with ⟨hv_prod, hval⟩
    rcases Finset.mem_product.mp hv_prod with ⟨hv1, hv2⟩
    have hdvd : v.2 - v.1 ∣ P.eval v.2 - P.eval v.1 := Polynomial.sub_dvd_eval_sub v.2 v.1 P
    rw [hval] at hdvd
    have hmem : v.2 - v.1 ∈ signedDivisors u := signedDivisors_mem hu hdvd
    refine mem_image.mpr ⟨⟨v.2 - v.1, v.1⟩, ?_, by ext <;> simp⟩
    refine mem_sigma.mpr ⟨hmem, mem_filter.mpr ⟨hv1, ?_⟩⟩
    rw [differencePolynomial_eval]
    simp only [add_sub_cancel]
    linarith
  have hB : B.card ≤ 2 * P.natDegree * u.natAbs.divisors.card := by
    dsimp [B]
    rw [card_sigma]
    have hsum : ∑ h ∈ signedDivisors u,
        (A.filter fun a => (differencePolynomial P h u).eval a = 0).card ≤
        ∑ _ ∈ signedDivisors u, P.natDegree := by
      refine sum_le_sum fun h hh => ?_
      have hne : differencePolynomial P h u ≠ 0 :=
        differencePolynomial_ne_zero P h u hdegree (signedDivisors_ne_zero hh)
      have hsub : (A.filter fun a => (differencePolynomial P h u).eval a = 0) ⊆
          (differencePolynomial P h u).roots.toFinset := by
        intro a ha
        rw [mem_filter] at ha
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr ha.2)
      calc
        (A.filter fun a => (differencePolynomial P h u).eval a = 0).card
          ≤ (differencePolynomial P h u).roots.toFinset.card := card_le_card hsub
        _ ≤ (differencePolynomial P h u).roots.card := Multiset.toFinset_card_le _
        _ ≤ (differencePolynomial P h u).natDegree := Polynomial.card_roots' _
        _ ≤ P.natDegree := differencePolynomial_natDegree_le P h u
    calc
      ∑ h ∈ signedDivisors u, (A.filter fun a => (differencePolynomial P h u).eval a = 0).card
        ≤ ∑ _ ∈ signedDivisors u, P.natDegree := hsum
      _ = (signedDivisors u).card * P.natDegree := by simp [sum_const]
      _ ≤ 2 * u.natAbs.divisors.card * P.natDegree :=
          Nat.mul_le_mul_right P.natDegree (signedDivisors_card u)
      _ = 2 * P.natDegree * u.natAbs.divisors.card := by ring
  exact (card_le_card himg).trans (card_image_le.trans hB)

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

end PolyDiff

namespace PolyDiv

open Finset Filter Topology
open scoped BigOperators

private theorem divisorPower (K : ℕ) (_hK : 0 < K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ^ K ≤ C * n := by
  have hl := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) K
    (by norm_num : (1 : ℝ) < 2)).bound (by norm_num : (0 : ℝ) < 1)
  obtain ⟨E, hE⟩ := Filter.eventually_atTop.mp hl
  let c : ℝ := (2 : ℝ) ^ K * ((E : ℝ) + 1) ^ K
  have hc : 1 ≤ c := by
    dsimp [c]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) E]))
  have small (e : ℕ) : ((e : ℝ) + 1) ^ K ≤ c * (2 : ℝ) ^ e := by
    by_cases h : e ≤ E
    · calc
        ((e : ℝ) + 1) ^ K ≤ ((E : ℝ) + 1) ^ K := pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast Nat.add_le_add_right h 1) K
        _ ≤ c := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
        _ ≤ c * (2 : ℝ) ^ e := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    · have he := hE e (by omega)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul] at he
      have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast (by omega : 1 ≤ e)
      have h2e : (e : ℝ) + 1 ≤ 2 * (e : ℝ) := by linarith
      have hE1 : (1 : ℝ) ≤ ((E : ℝ) + 1) ^ K :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) E])
      calc
        ((e : ℝ) + 1) ^ K ≤ (2 * (e : ℝ)) ^ K := pow_le_pow_left₀ (by positivity) h2e K
        _ = (2 : ℝ) ^ K * (e : ℝ) ^ K := by rw [mul_pow]
        _ ≤ (2 : ℝ) ^ K * (2 : ℝ) ^ e := mul_le_mul_of_nonneg_left he (by positivity)
        _ ≤ c * (2 : ℝ) ^ e := mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (by positivity) hE1) (by positivity)
  let P : ℕ := 2 ^ K
  refine ⟨c ^ P, one_le_pow₀ hc, ?_⟩
  intro n hn
  have hprod : (∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p)) = n := by
    exact_mod_cast (by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne' :
      (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) = n)
  have hlocal (p : ℕ) (hp : p ∈ n.primeFactors) :
      ((n.factorization p : ℝ) + 1) ^ K ≤ (if p < P then c else 1) * (p : ℝ) ^ (n.factorization p) := by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs with h
    · exact (small _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) h2 _) (by linarith))
    · rw [one_mul]
      have he : ∀ e : ℕ, (e : ℝ) + 1 ≤ (2 : ℝ) ^ e := by
        intro e
        induction e with
        | zero => norm_num
        | succ e ih =>
          push_cast
          rw [pow_succ]
          linarith [show (0 : ℝ) ≤ e by positivity]
      calc
        _ ≤ ((2 : ℝ) ^ n.factorization p) ^ K := pow_le_pow_left₀ (by positivity) (he _) _
        _ = ((2 : ℝ) ^ K) ^ n.factorization p := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ ≤ _ := pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast (show 2 ^ K ≤ p by omega)) _
  have hcount : ((n.primeFactors.filter (· < P)).card) ≤ P := by
    have : n.primeFactors.filter (· < P) ⊆ range P := fun _ h => mem_range.mpr (mem_filter.mp h).2
    simpa using card_le_card this
  have hfactor : (∏ p ∈ n.primeFactors, if p < P then c else 1) ≤ c ^ P := by
    rw [← prod_filter, prod_const]
    exact pow_le_pow_right₀ hc hcount
  rw [Nat.card_divisors hn.ne', Nat.cast_prod, ← prod_pow]
  simp only [Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < P then c else 1) * (p : ℝ) ^ (n.factorization p) :=
      prod_le_prod₀ (fun _ _ => by positivity) hlocal
    _ ≤ _ := by
      rw [prod_mul_distrib, hprod]
      exact mul_le_mul_of_nonneg_right hfactor (by positivity)

theorem divisor_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ C * (m : ℝ) ^ δ := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
  have hKpos : 0 < K := by
    by_contra! h0
    have hK0 : K = 0 := by omega
    rw [hK0, Nat.cast_zero] at hK
    have : 0 < 1 / δ := one_div_pos.mpr hδ
    linarith
  have hK_le : (1 : ℝ) / (K : ℝ) ≤ δ := by
    have hKR : (0 : ℝ) < K := by exact_mod_cast hKpos
    have h1 : 1 < (K : ℝ) * δ := (div_lt_iff₀ hδ).mp hK
    exact (div_le_iff₀ hKR).mpr (by linarith)
  obtain ⟨C, hC1, hpow⟩ := divisorPower K hKpos
  let p : ℝ := 1 / (K : ℝ)
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hC0 : 0 ≤ C := hCpos.le
  refine ⟨C ^ p, Real.rpow_pos_of_pos hCpos p, fun m hm => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hKR : (K : ℝ) ≠ 0 := by exact_mod_cast hKpos.ne'
  have h1 := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg m.divisors.card) K)
    (hpow m hm) hp0
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m.divisors.card),
    Real.mul_rpow hC0 (Nat.cast_nonneg m)] at h1
  have hKp : (K : ℝ) * p = 1 := by dsimp [p]; field_simp [hKR]
  rw [hKp, Real.rpow_one] at h1
  have hm_exp : (m : ℝ) ^ p ≤ (m : ℝ) ^ δ :=
    Real.rpow_le_rpow_of_exponent_le hm1 hK_le
  exact h1.trans (mul_le_mul_of_nonneg_left hm_exp (Real.rpow_nonneg hC0 p))

end PolyDiv

open Finset Polynomial
open scoped BigOperators

private def liftSupport (A : Finset ℕ) : Finset ℤ :=
  A.map ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩

private theorem mem_liftSupport {A : Finset ℕ} {z : ℤ} :
    z ∈ liftSupport A ↔ ∃ a ∈ A, (a : ℤ) = z :=
  mem_map

private theorem liftSupport_eval_le (P : Polynomial ℤ) (M : ℕ) (hM : 1 ≤ M)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 M) :
    ∀ x ∈ liftSupport A, |((P.eval x : ℤ) : ℝ)| ≤
      (∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|) * (M : ℝ) ^ P.natDegree := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := mem_liftSupport.mp hx
  have haM : a ≤ M := (Finset.mem_Icc.mp (hA ha)).2
  have hMR : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have haR : (a : ℝ) ≤ M := by exact_mod_cast haM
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

private theorem eval_nat_le (P : Polynomial ℤ) (M : ℕ) (hM : 1 ≤ M)
    (x : ℤ) (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    |((P.eval x : ℤ) : ℝ)| ≤
      (∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|) * (M : ℝ) ^ P.natDegree := by
  have hMR : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hxR0 : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx0
  have hxRM : (x : ℝ) ≤ M := by exact_mod_cast hxM
  rw [Polynomial.eval_eq_sum_range]
  push_cast
  calc
    |∑ i ∈ range (P.natDegree + 1), (P.coeff i : ℝ) * (x : ℝ) ^ i|
      ≤ ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ) * (x : ℝ) ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)| * (M : ℝ) ^ P.natDegree := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (pow_nonneg hxR0 i)]
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ hxR0 hxRM i).trans
          (pow_le_pow_right₀ hMR (by simpa using mem_range.mp hi))) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]

private theorem diffPairs_eps_bound (P : Polynomial ℤ) (hdeg : 2 ≤ P.natDegree)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      ∀ ℓ : ℤ, ℓ ≠ 0 →
        |(ℓ : ℝ)| ≤ 6 * (1 + ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|) * (M : ℝ) ^ P.natDegree →
        ((PolyDiff.differencePairs P (liftSupport A) ℓ).card : ℝ) ≤ C * (M : ℝ) ^ ε := by
  have hDpos : 0 < P.natDegree := by omega
  have hDR : 0 < (P.natDegree : ℝ) := by exact_mod_cast hDpos
  let δ : ℝ := ε / (P.natDegree : ℝ)
  have hδ : 0 < δ := div_pos hε hDR
  obtain ⟨Cd, hCd, hdiv⟩ := PolyDiv.divisor_bound hδ
  let Kcoef : ℝ := 6 * (1 + ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|)
  have hKpos : 1 ≤ Kcoef := by
    dsimp [Kcoef]
    have : 0 ≤ ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)| :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  let C : ℝ := 2 * (P.natDegree : ℝ) * Cd * Kcoef ^ δ
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun M hM A hA ℓ hℓ0 hℓbd => ?_⟩
  have hcard := PolyDiff.differencePairs_card_le P (liftSupport A) ℓ hdeg hℓ0
  have hcardR : ((PolyDiff.differencePairs P (liftSupport A) ℓ).card : ℝ) ≤
      2 * (P.natDegree : ℝ) * (ℓ.natAbs.divisors.card : ℝ) := by exact_mod_cast hcard
  have hpos : 0 < ℓ.natAbs := Int.natAbs_pos.mpr hℓ0
  have hdb := hdiv ℓ.natAbs hpos
  have hℓnat : (ℓ.natAbs : ℝ) ≤ Kcoef * (M : ℝ) ^ P.natDegree := by
    have hnatR : (ℓ.natAbs : ℝ) = |(ℓ : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs ℓ]; rfl
    rw [hnatR]; exact hℓbd
  have hexp := Real.rpow_le_rpow (Nat.cast_nonneg _) hℓnat hδ.le
  have hpowM : ((M : ℝ) ^ P.natDegree) ^ δ = (M : ℝ) ^ ε := by
    rw [← Real.rpow_natCast_mul (by positivity)]
    congr 1; dsimp [δ]; field_simp
  have hmul : (ℓ.natAbs.divisors.card : ℝ) ≤ Cd * (Kcoef ^ δ * (M : ℝ) ^ ε) := by
    calc
      (ℓ.natAbs.divisors.card : ℝ) ≤ Cd * (ℓ.natAbs : ℝ) ^ δ := hdb
      _ ≤ Cd * (Kcoef * (M : ℝ) ^ P.natDegree) ^ δ := mul_le_mul_of_nonneg_left hexp hCd.le
      _ = Cd * (Kcoef ^ δ * ((M : ℝ) ^ P.natDegree) ^ δ) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
      _ = Cd * (Kcoef ^ δ * (M : ℝ) ^ ε) := by rw [hpowM]
  calc
    ((PolyDiff.differencePairs P (liftSupport A) ℓ).card : ℝ)
      ≤ 2 * (P.natDegree : ℝ) * (ℓ.natAbs.divisors.card : ℝ) := hcardR
    _ ≤ 2 * (P.natDegree : ℝ) * (Cd * (Kcoef ^ δ * (M : ℝ) ^ ε)) :=
      mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = C * (M : ℝ) ^ ε := by dsimp [C]; ring

private theorem signedDivisors_eps_bound (P : Polynomial ℤ) (hdeg : 1 ≤ P.natDegree)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ ℓ : ℤ, ℓ ≠ 0 →
      |(ℓ : ℝ)| ≤ ((4 : ℝ) + (2 : ℝ) ^ P.natDegree) * (1 + ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|) * (M : ℝ) ^ P.natDegree →
      ((PolyDiff.signedDivisors ℓ).card : ℝ) ≤ C * (M : ℝ) ^ ε := by
  have hDpos : 0 < P.natDegree := by omega
  have hDR : 0 < (P.natDegree : ℝ) := by exact_mod_cast hDpos
  let δ : ℝ := ε / (P.natDegree : ℝ)
  have hδ : 0 < δ := div_pos hε hDR
  obtain ⟨Cd, hCd, hdiv⟩ := PolyDiv.divisor_bound hδ
  let Kcoef : ℝ := ((4 : ℝ) + (2 : ℝ) ^ P.natDegree) * (1 + ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|)
  have hKpos : 1 ≤ Kcoef := by
    dsimp [Kcoef]
    have : 0 ≤ ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)| :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ P.natDegree := by positivity
    nlinarith
  let C : ℝ := 2 * Cd * Kcoef ^ δ
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun M hM ℓ hℓ0 hℓbd => ?_⟩
  have hcardR : ((PolyDiff.signedDivisors ℓ).card : ℝ) ≤ 2 * (ℓ.natAbs.divisors.card : ℝ) := by
    exact_mod_cast PolyDiff.signedDivisors_card ℓ
  have hpos : 0 < ℓ.natAbs := Int.natAbs_pos.mpr hℓ0
  have hdb := hdiv ℓ.natAbs hpos
  have hℓnat : (ℓ.natAbs : ℝ) ≤ Kcoef * (M : ℝ) ^ P.natDegree := by
    have hnatR : (ℓ.natAbs : ℝ) = |(ℓ : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs ℓ]; rfl
    rw [hnatR]; exact hℓbd
  have hexp := Real.rpow_le_rpow (Nat.cast_nonneg _) hℓnat hδ.le
  have hpowM : ((M : ℝ) ^ P.natDegree) ^ δ = (M : ℝ) ^ ε := by
    rw [← Real.rpow_natCast_mul (by positivity)]
    congr 1; dsimp [δ]; field_simp
  have hmul : (ℓ.natAbs.divisors.card : ℝ) ≤ Cd * (Kcoef ^ δ * (M : ℝ) ^ ε) := by
    calc
      (ℓ.natAbs.divisors.card : ℝ) ≤ Cd * (ℓ.natAbs : ℝ) ^ δ := hdb
      _ ≤ Cd * (Kcoef * (M : ℝ) ^ P.natDegree) ^ δ := mul_le_mul_of_nonneg_left hexp hCd.le
      _ = Cd * (Kcoef ^ δ * ((M : ℝ) ^ P.natDegree) ^ δ) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
      _ = Cd * (Kcoef ^ δ * (M : ℝ) ^ ε) := by rw [hpowM]
  calc
    ((PolyDiff.signedDivisors ℓ).card : ℝ) ≤ 2 * (ℓ.natAbs.divisors.card : ℝ) := hcardR
    _ ≤ 2 * (Cd * (Kcoef ^ δ * (M : ℝ) ^ ε)) := mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = C * (M : ℝ) ^ ε := by dsimp [C]; ring

private noncomputable def evalFiberFin (P : Polynomial ℤ) (A : Finset ℕ) (v : ℤ) : Finset ℕ :=
  A.filter fun a => P.eval (a : ℤ) = v

private theorem evalFiberFin_card_le (P : Polynomial ℤ) (A : Finset ℕ) (v : ℤ)
    (hdeg : 0 < P.natDegree) :
    (evalFiberFin P A v).card ≤ P.natDegree := by
  let f : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩
  have hcard : (evalFiberFin P A v).card = ((evalFiberFin P A v).map f).card :=
    (Finset.card_map f).symm
  have hsub : (evalFiberFin P A v).map f ⊆ (liftSupport A).filter fun z => P.eval z = v := by
    intro z hz
    rcases Finset.mem_map.mp hz with ⟨a, ha, rfl⟩
    exact Finset.mem_filter.mpr ⟨mem_liftSupport.mpr ⟨a, (Finset.mem_filter.mp ha).1, rfl⟩,
      (Finset.mem_filter.mp ha).2⟩
  rw [hcard]
  exact (Finset.card_le_card hsub).trans (PolyDiff.evalFiber_card_le P (liftSupport A) v hdeg)

private noncomputable def taylorStep (R : Polynomial ℤ) : Polynomial ℤ := R.taylor 1 - R

private theorem taylorStep_eval (R : Polynomial ℤ) (x : ℤ) :
    (taylorStep R).eval x = R.eval (x + 1) - R.eval x := by
  simp [taylorStep, Polynomial.taylor_apply, Polynomial.eval_comp, add_comm]

private theorem taylorStep_natDegree_leadingCoeff (R : Polynomial ℤ)
    (hdeg : 1 ≤ R.natDegree) (hlc : 0 < R.leadingCoeff) :
    (taylorStep R).natDegree = R.natDegree - 1 ∧ 0 < (taylorStep R).leadingCoeff := by
  let d := R.natDegree
  let k := d - 1
  have h1k : 1 + k = d := by dsimp [k, d]; omega
  have hk_lt : k < d := by dsimp [k, d]; omega
  have hR0 : R ≠ 0 := by intro h; simp [h] at hdeg
  have hcoeff_gt : ∀ i, k < i → (taylorStep R).coeff i = 0 := by
    intro i hi
    have hi_ge : d ≤ i := by dsimp [k, d] at hi ⊢; omega
    simp only [taylorStep, Polynomial.coeff_sub, Polynomial.taylor_coeff]
    have hHdeg : (R.hasseDeriv i).natDegree = 0 := by
      have h1 := Polynomial.natDegree_hasseDeriv_le R i
      change (R.hasseDeriv i).natDegree ≤ d - i at h1
      have : d - i = 0 := Nat.sub_eq_zero_of_le hi_ge
      omega
    have hHev : (R.hasseDeriv i).eval 1 = (R.hasseDeriv i).coeff 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hHdeg, Polynomial.eval_C, Polynomial.coeff_C_zero]
    rw [hHev, Polynomial.hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul]
    exact sub_self _
  have hcoeff_k : (taylorStep R).coeff k = (d : ℤ) * R.leadingCoeff := by
    simp only [taylorStep, Polynomial.coeff_sub, Polynomial.taylor_coeff]
    have hHdeg : (R.hasseDeriv k).natDegree ≤ 1 := by
      have h1 := Polynomial.natDegree_hasseDeriv_le R k
      omega
    have hHev : (R.hasseDeriv k).eval 1 = (R.hasseDeriv k).coeff 1 * 1 + (R.hasseDeriv k).coeff 0 := by
      conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hHdeg]
      simp
    have hH0 : (R.hasseDeriv k).coeff 0 = R.coeff k := by
      rw [Polynomial.hasseDeriv_coeff]; simp
    have hH1 : (R.hasseDeriv k).coeff 1 = (d : ℤ) * R.leadingCoeff := by
      rw [Polynomial.hasseDeriv_coeff, h1k]
      change ((d.choose k : ℕ) : ℤ) * R.coeff d = (d : ℤ) * R.leadingCoeff
      have hch : d.choose k = d := by
        have hk : d - 1 = k := rfl
        rw [← hk, Nat.choose_symm (by omega : 1 ≤ d), Nat.choose_one_right]
      rw [hch, Polynomial.coeff_natDegree]
    rw [hHev, hH1, hH0]
    ring
  have hck_pos : 0 < (taylorStep R).coeff k := by
    rw [hcoeff_k]
    have hd_pos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast (by omega : 0 < d)
    exact mul_pos hd_pos hlc
  have hdeg_eq : (taylorStep R).natDegree = k := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcoeff_gt
    · exact Polynomial.le_natDegree_of_ne_zero hck_pos.ne'
  refine ⟨hdeg_eq, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg_eq]
  exact hck_pos

private theorem poly_eval_pos_of_leadingCoeff_pos (Q : Polynomial ℤ) (hlc : 0 < Q.leadingCoeff) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ x : ℤ, (L : ℤ) ≤ x → 0 < Q.eval x := by
  by_cases hm0 : Q.natDegree = 0
  · refine ⟨1, le_refl 1, fun x _ => ?_⟩
    have hQ : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hm0
    have hlc0 : Q.leadingCoeff = Q.coeff 0 := by
      rw [Polynomial.leadingCoeff, hm0]
    rw [hQ, Polynomial.eval_C]
    linarith
  · have hm_pos : 1 ≤ Q.natDegree := Nat.pos_of_ne_zero hm0
    let m := Q.natDegree
    let Bsum : ℕ := ∑ i ∈ range m, (Q.coeff i).natAbs
    refine ⟨1 + Bsum, Nat.le_add_right 1 Bsum, fun x hx => ?_⟩
    have hx1 : (1 : ℤ) ≤ x := by
      have : (1 : ℤ) ≤ (1 + Bsum : ℕ) := by exact_mod_cast Nat.le_add_right 1 Bsum
      linarith
    have hx0 : 0 ≤ x := by omega
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
    have hlow : |∑ i ∈ range m, Q.coeff i * x ^ i| ≤ (Bsum : ℤ) * x ^ (m - 1) := by
      have h1 : |∑ i ∈ range m, Q.coeff i * x ^ i| ≤ ∑ i ∈ range m, |Q.coeff i * x ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
      have h2 : ∑ i ∈ range m, |Q.coeff i * x ^ i| ≤ ∑ i ∈ range m, |Q.coeff i| * x ^ (m - 1) := by
        apply Finset.sum_le_sum
        intro i hi
        have him : i ≤ m - 1 := by
          have := Finset.mem_range.mp hi
          omega
        rw [abs_mul, abs_of_nonneg (pow_nonneg hx0 i)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 him) (abs_nonneg _)
      have h3 : ∑ i ∈ range m, |Q.coeff i| * x ^ (m - 1) = (Bsum : ℤ) * x ^ (m - 1) := by
        rw [← Finset.sum_mul]
        congr 1
        dsimp [Bsum]
        rw [Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro i _
        exact (Int.natCast_natAbs _).symm
      linarith
    have habs_lt : (Bsum : ℤ) * x ^ (m - 1) < x ^ m := by
      have hB_lt : (Bsum : ℤ) < x := by
        have : ((1 + Bsum : ℕ) : ℤ) ≤ x := hx
        omega
      have hxp : 0 < x ^ (m - 1) := pow_pos (by omega : 0 < x) _
      calc
        (Bsum : ℤ) * x ^ (m - 1) < x * x ^ (m - 1) := mul_lt_mul_of_pos_right hB_lt hxp
        _ = x ^ m := by rw [← pow_succ', show m - 1 + 1 = m by omega]
    have hlead : x ^ m ≤ Q.leadingCoeff * x ^ m := by
      have hxp0 : 0 ≤ x ^ m := pow_nonneg hx0 m
      exact le_mul_of_one_le_left hxp0 (by omega)
    have hcoeff_m : Q.coeff m = Q.leadingCoeff := Polynomial.coeff_natDegree
    have hneg_low : -(∑ i ∈ range m, Q.coeff i * x ^ i) ≤ |∑ i ∈ range m, Q.coeff i * x ^ i| :=
      neg_le_abs _
    rw [hcoeff_m]
    linarith

private theorem exists_diff2_pos_threshold (P : Polynomial ℤ)
    (hdeg : 2 ≤ P.natDegree) (hlc : 0 < P.leadingCoeff) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ x : ℤ, (L : ℤ) ≤ x →
      0 < P.eval (x + 2) - 2 * P.eval (x + 1) + P.eval x := by
  let Q₁ := taylorStep P
  obtain ⟨hdeg1, hlc1⟩ := taylorStep_natDegree_leadingCoeff P (by omega) hlc
  have h1_ge : 1 ≤ Q₁.natDegree := by dsimp [Q₁]; omega
  let Q₂ := taylorStep Q₁
  obtain ⟨_, hlc2⟩ := taylorStep_natDegree_leadingCoeff Q₁ h1_ge hlc1
  obtain ⟨L, hL1, hpos⟩ := poly_eval_pos_of_leadingCoeff_pos Q₂ hlc2
  refine ⟨L, hL1, fun x hx => ?_⟩
  have hq : Q₂.eval x = P.eval (x + 2) - 2 * P.eval (x + 1) + P.eval x := by
    dsimp [Q₂, Q₁]
    rw [taylorStep_eval, taylorStep_eval, taylorStep_eval]
    have h12 : x + 1 + 1 = x + 2 := by ring
    rw [h12]
    ring
  rw [← hq]
  exact hpos x hx

private theorem diff1_strictMono_step (P : Polynomial ℤ) (L : ℕ)
    (hdiff2 : ∀ x : ℤ, (L : ℤ) ≤ x → 0 < P.eval (x + 2) - 2 * P.eval (x + 1) + P.eval x)
    (x : ℤ) (hx : (L : ℤ) ≤ x) :
    ∀ k : ℕ, 1 ≤ k → P.eval (x + 1) - P.eval x < P.eval (x + k + 1) - P.eval (x + k) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have h0 := hdiff2 x hx
    simp only [Nat.cast_one]
    have : x + 1 + 1 = x + 2 := by ring
    rw [this]
    linarith
  | succ m hm ih =>
    have hstep := hdiff2 (x + m) (by linarith [Nat.cast_nonneg (α := ℤ) m])
    have h1 : x + ((m + 1 : ℕ) : ℤ) + 1 = x + (m : ℤ) + 2 := by push_cast; ring
    have h2 : x + ((m + 1 : ℕ) : ℤ) = x + (m : ℤ) + 1 := by push_cast; ring
    rw [h1, h2]
    linarith

private theorem diff_h_strictMono (P : Polynomial ℤ) (L : ℕ)
    (hdiff2 : ∀ x : ℤ, (L : ℤ) ≤ x → 0 < P.eval (x + 2) - 2 * P.eval (x + 1) + P.eval x)
    (u v : ℤ) (hLu : (L : ℤ) ≤ u) (huv : u < v) :
    ∀ h : ℕ, 1 ≤ h → P.eval (u + h) - P.eval u < P.eval (v + h) - P.eval v := by
  intro h hh
  induction h, hh using Nat.le_induction with
  | base =>
    simp only [Nat.cast_one]
    let k := (v - u).toNat
    have hk1 : 1 ≤ k := by dsimp [k]; omega
    have hvk : v = u + k := by dsimp [k]; omega
    rw [hvk]
    exact diff1_strictMono_step P L hdiff2 u hLu k hk1
  | succ m hm ih =>
    let k := (v - u).toNat
    have hk1 : 1 ≤ k := by dsimp [k]; omega
    have hvk : (v + m : ℤ) = (u + m : ℤ) + k := by dsimp [k]; omega
    have hstep := diff1_strictMono_step P L hdiff2 (u + m)
      (by linarith [Nat.cast_nonneg (α := ℤ) m]) k hk1
    rw [← hvk] at hstep
    have hu1 : u + ((m + 1 : ℕ) : ℤ) = u + (m : ℤ) + 1 := by push_cast; ring
    have hv1 : v + ((m + 1 : ℕ) : ℤ) = v + (m : ℤ) + 1 := by push_cast; ring
    rw [hu1, hv1]
    linarith

private theorem convex_two_roots (P : Polynomial ℤ) (L : ℕ)
    (hdiff2 : ∀ x : ℤ, (L : ℤ) ≤ x → 0 < P.eval (x + 2) - 2 * P.eval (x + 1) + P.eval x)
    (u₁ u₂ v₁ v₂ : ℤ)
    (hu₁ : (L : ℤ) ≤ u₁) (hu₂ : (L : ℤ) ≤ u₂) (hv₁ : (L : ℤ) ≤ v₁) (hv₂ : (L : ℤ) ≤ v₂)
    (hsum : u₁ + u₂ = v₁ + v₂)
    (hPsum : P.eval u₁ + P.eval u₂ = P.eval v₁ + P.eval v₂) :
    v₁ = u₁ ∨ v₁ = u₂ := by
  let um := min u₁ u₂
  let uM := max u₁ u₂
  let vm := min v₁ v₂
  let vM := max v₁ v₂
  have hu_sum : um + uM = u₁ + u₂ := min_add_max u₁ u₂
  have hv_sum : vm + vM = v₁ + v₂ := min_add_max v₁ v₂
  have hu_Psum : P.eval um + P.eval uM = P.eval u₁ + P.eval u₂ := by
    dsimp [um, uM]
    rcases le_total u₁ u₂ with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, add_comm]
  have hv_Psum : P.eval vm + P.eval vM = P.eval v₁ + P.eval v₂ := by
    dsimp [vm, vM]
    rcases le_total v₁ v₂ with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, add_comm]
  have hum_L : (L : ℤ) ≤ um := le_min hu₁ hu₂
  have hvm_L : (L : ℤ) ≤ vm := le_min hv₁ hv₂
  have hum_le : um ≤ uM := min_le_max
  have hvm_le : vm ≤ vM := min_le_max
  have hneq1 : ¬ (um < vm) := by
    intro hlt
    let h := (vm - um).toNat
    have hh1 : 1 ≤ h := by dsimp [h]; omega
    have hvm_eq : vm = um + h := by dsimp [h]; omega
    have huM_eq : uM = vM + h := by dsimp [h]; omega
    have hdiff := diff_h_strictMono P L hdiff2 um vM hum_L (by omega) h hh1
    rw [← hvm_eq, ← huM_eq] at hdiff
    linarith
  have hneq2 : ¬ (vm < um) := by
    intro hlt
    let h := (um - vm).toNat
    have hh1 : 1 ≤ h := by dsimp [h]; omega
    have hum_eq : um = vm + h := by dsimp [h]; omega
    have hvM_eq : vM = uM + h := by dsimp [h]; omega
    have hdiff := diff_h_strictMono P L hdiff2 vm uM hvm_L (by omega) h hh1
    rw [← hum_eq, ← hvM_eq] at hdiff
    linarith
  have heq_min : um = vm := by omega
  have heq_max : uM = vM := by omega
  rcases min_choice u₁ u₂ with hu_m | hu_m <;> rcases min_choice v₁ v₂ with hv_m | hv_m
  · left; linarith
  · right; linarith
  · right; linarith
  · left; linarith

private theorem mixed_diff2_dvd_left (P : Polynomial ℤ) (B u v : ℤ) :
    u ∣ P.eval (B + u + v) - P.eval (B + u) - P.eval (B + v) + P.eval B := by
  let Q : Polynomial ℤ := P.comp (X + Polynomial.C (B + v)) - P.comp (X + Polynomial.C B)
  have h := Polynomial.sub_dvd_eval_sub u 0 Q
  have hu : Q.eval u = P.eval (B + u + v) - P.eval (B + u) := by
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
    have : u + (B + v) = B + u + v := by ring
    have : u + B = B + u := by ring
    simp [add_comm, add_assoc]
    ring_nf
  have h0 : Q.eval 0 = P.eval (B + v) - P.eval B := by
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, zero_add]
  rw [sub_zero, hu, h0] at h
  have heq : P.eval (B + u + v) - P.eval (B + u) - (P.eval (B + v) - P.eval B) =
      P.eval (B + u + v) - P.eval (B + u) - P.eval (B + v) + P.eval B := by ring
  rwa [heq] at h

private theorem mixed_diff2_dvd_right (P : Polynomial ℤ) (B u v : ℤ) :
    v ∣ P.eval (B + u + v) - P.eval (B + u) - P.eval (B + v) + P.eval B := by
  have h := mixed_diff2_dvd_left P B v u
  have heq : P.eval (B + v + u) - P.eval (B + v) - P.eval (B + u) + P.eval B =
      P.eval (B + u + v) - P.eval (B + u) - P.eval (B + v) + P.eval B := by
    rw [show B + v + u = B + u + v by ring]
    ring
  rwa [heq] at h

private theorem fin3_other_two (i₀ : Fin 3) :
    ∃ i₁ i₂ : Fin 3, i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ ∧
      (∀ t : Fin 3 → ℕ, t 0 + t 1 + t 2 = t i₁ + t i₂ + t i₀) ∧
      (∀ f : Fin 3 → ℤ, f 0 + f 1 + f 2 = f i₁ + f i₂ + f i₀) := by
  fin_cases i₀
  · refine ⟨1, 2, by decide, by decide, by decide, ?_, ?_⟩ <;>
      · intro u; change u 0 + u 1 + u 2 = u 1 + u 2 + u 0; ring
  · refine ⟨0, 2, by decide, by decide, by decide, ?_, ?_⟩ <;>
      · intro u; change u 0 + u 1 + u 2 = u 0 + u 2 + u 1; ring
  · refine ⟨0, 1, by decide, by decide, by decide, ?_, ?_⟩ <;>
      · intro u; change u 0 + u 1 + u 2 = u 0 + u 1 + u 2; ring

private theorem tuple3_eq_of_vals {i₀ i₁ i₂ : Fin 3}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (t s : Fin 3 → ℕ) (h0 : t i₀ = s i₀) (h1 : t i₁ = s i₁) (h2 : t i₂ = s i₂) : t = s := by
  ext j
  fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j <;>
    first | exact h0 | exact h1 | exact h2 | exact False.elim (by omega) | contradiction

private theorem small_left_bound (P : Polynomial ℤ) (hdeg : 2 ≤ P.natDegree)
    (L : ℕ) (hL : 1 ≤ L) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M, ∀ i₀ : Fin 3,
      let T := Fintype.piFinset fun _ : Fin 3 => A
      ((T.product T).filter (fun z =>
        (∑ j : Fin 3, P.eval (z.1 j : ℤ) = ∑ j : Fin 3, P.eval (z.2 j : ℤ)) ∧
        z.1 i₀ < L)).card ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
  obtain ⟨Cd, hCd, hdiff⟩ := diffPairs_eps_bound P hdeg ε hε
  let d : ℝ := (P.natDegree : ℝ)
  let C : ℝ := (L : ℝ) * (Cd + d ^ 2)
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hdpos : 0 < d := by dsimp [d]; exact_mod_cast (by omega : 0 < P.natDegree)
  have hCpos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hCpos, fun M hM A hA i₀ => ?_⟩
  have hM1 : 1 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  have hMε : (1 : ℝ) ≤ (M : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hM1) hε.le
  obtain ⟨i₁, i₂, h01, h02, h12, _, hf_sum⟩ := fin3_other_two i₀
  let T := Fintype.piFinset fun _ : Fin 3 => A
  let S := (T.product T).filter (fun z =>
    (∑ j : Fin 3, P.eval (z.1 j : ℤ) = ∑ j : Fin 3, P.eval (z.2 j : ℤ)) ∧ z.1 i₀ < L)
  let AL := A.filter fun x => x < L
  have hAL_le : (AL.card : ℝ) ≤ (L : ℝ) := by
    have hsub : AL ⊆ range L := fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
  let Dval (q : ℕ × ℕ × ℕ × ℕ) : ℤ :=
    P.eval (q.2.2.1 : ℤ) + P.eval (q.2.2.2 : ℤ) - P.eval (q.1 : ℤ) - P.eval (q.2.1 : ℤ)
  let S_nz := S.filter fun z => Dval (z.1 i₀, z.1 i₁, z.2 0, z.2 1) ≠ 0
  let S_z := S.filter fun z => Dval (z.1 i₀, z.1 i₁, z.2 0, z.2 1) = 0
  have hsplit : S = S_nz ∪ S_z := by
    ext z; simp only [S_nz, S_z, Finset.mem_union, Finset.mem_filter]; tauto
  let Kcoef : ℝ := 6 * (1 + ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|)
  have hnz_le : (S_nz.card : ℝ) ≤ (L : ℝ) * Cd * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
    let Base := (AL ×ˢ A ×ˢ A ×ˢ A).filter fun q => Dval q ≠ 0
    let f : (Fin 3 → ℕ) × (Fin 3 → ℕ) → Σ _ : ℕ × ℕ × ℕ × ℕ, ℤ × ℤ :=
      fun z => ⟨(z.1 i₀, z.1 i₁, z.2 0, z.2 1), ((z.2 2 : ℤ), (z.1 i₂ : ℤ))⟩
    let Bset := Base.sigma fun q => PolyDiff.differencePairs P (liftSupport A) (Dval q)
    have hmaps : ∀ z ∈ S_nz, f z ∈ Bset := by
      intro z hz
      have hzS := (Finset.mem_filter.mp hz).1
      have hnz := (Finset.mem_filter.mp hz).2
      have hzTT := (Finset.mem_filter.mp hzS).1
      have hPsum := (Finset.mem_filter.mp hzS).2.1
      have hlt := (Finset.mem_filter.mp hzS).2.2
      have hxA : ∀ j, z.1 j ∈ A := fun j =>
        (Fintype.mem_piFinset.mp (Finset.mem_product.mp hzTT).1) j
      have hyA : ∀ j, z.2 j ∈ A := fun j =>
        (Fintype.mem_piFinset.mp (Finset.mem_product.mp hzTT).2) j
      have hs1 : ∑ j : Fin 3, P.eval (z.1 j : ℤ) =
          P.eval (z.1 i₁ : ℤ) + P.eval (z.1 i₂ : ℤ) + P.eval (z.1 i₀ : ℤ) := by
        simpa [Fin.sum_univ_three] using hf_sum (fun j => P.eval (z.1 j : ℤ))
      have hs2 : ∑ j : Fin 3, P.eval (z.2 j : ℤ) =
          P.eval (z.2 0 : ℤ) + P.eval (z.2 1 : ℤ) + P.eval (z.2 2 : ℤ) := by
        simp [Fin.sum_univ_three, add_assoc]
      have hd_eq : P.eval (z.1 i₂ : ℤ) - P.eval (z.2 2 : ℤ) =
          Dval (z.1 i₀, z.1 i₁, z.2 0, z.2 1) := by
        dsimp [Dval]; linarith
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hxA _, hlt⟩,
          Finset.mem_product.mpr ⟨hxA _, Finset.mem_product.mpr ⟨hyA _, hyA _⟩⟩⟩, hnz⟩,
        Finset.mem_filter.mpr ⟨?_, hd_eq⟩⟩
      exact Finset.mem_product.mpr
        ⟨mem_liftSupport.mpr ⟨z.2 2, hyA _, rfl⟩, mem_liftSupport.mpr ⟨z.1 i₂, hxA _, rfl⟩⟩
    have hinj : Set.InjOn f (↑S_nz : Set ((Fin 3 → ℕ) × (Fin 3 → ℕ))) := by
      intro z₁ _ z₂ _ h
      have h1 : (z₁.1 i₀, z₁.1 i₁, z₁.2 0, z₁.2 1) = (z₂.1 i₀, z₂.1 i₁, z₂.2 0, z₂.2 1) :=
        congrArg Sigma.fst h
      have h2 : ((z₁.2 2 : ℤ), (z₁.1 i₂ : ℤ)) = ((z₂.2 2 : ℤ), (z₂.1 i₂ : ℤ)) :=
        eq_of_heq (Sigma.ext_iff.mp h).2
      have hx0 : z₁.1 i₀ = z₂.1 i₀ := congrArg (fun u => u.1) h1
      have hx1 : z₁.1 i₁ = z₂.1 i₁ := congrArg (fun u => u.2.1) h1
      have hy0 : z₁.2 0 = z₂.2 0 := congrArg (fun u => u.2.2.1) h1
      have hy1 : z₁.2 1 = z₂.2 1 := congrArg (fun u => u.2.2.2) h1
      have hy2 : z₁.2 2 = z₂.2 2 := Int.ofNat.inj (congrArg Prod.fst h2)
      have hx2 : z₁.1 i₂ = z₂.1 i₂ := Int.ofNat.inj (congrArg Prod.snd h2)
      exact Prod.ext
        (tuple3_eq_of_vals h01 h02 h12 z₁.1 z₂.1 hx0 hx1 hx2)
        (tuple3_eq_of_vals (by decide) (by decide) (by decide) z₁.2 z₂.2 hy0 hy1 hy2)
    have hcard_le : S_nz.card ≤ Bset.card := Finset.card_le_card_of_injOn f hmaps hinj
    have hB : (Bset.card : ℝ) ≤ (L : ℝ) * Cd * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
      dsimp [Bset]
      rw [Finset.card_sigma, Nat.cast_sum]
      calc
        ∑ q ∈ Base, ((PolyDiff.differencePairs P (liftSupport A) (Dval q)).card : ℝ)
          ≤ ∑ _q ∈ Base, Cd * (M : ℝ) ^ ε := by
            apply Finset.sum_le_sum
            intro q hq
            have hqf := Finset.mem_filter.mp hq
            rcases Finset.mem_product.mp hqf.1 with ⟨hq0, hq123⟩
            rcases Finset.mem_product.mp hq123 with ⟨hq1, hq23⟩
            rcases Finset.mem_product.mp hq23 with ⟨hq2, hq3⟩
            have hq0A : q.1 ∈ A := (Finset.mem_filter.mp hq0).1
            let K1 := ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|
            have hK1_nn : 0 ≤ K1 := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
            have b1 := liftSupport_eval_le P M hM1 A hA (q.1 : ℤ) (mem_liftSupport.mpr ⟨q.1, hq0A, rfl⟩)
            have b2 := liftSupport_eval_le P M hM1 A hA (q.2.1 : ℤ) (mem_liftSupport.mpr ⟨q.2.1, hq1, rfl⟩)
            have b3 := liftSupport_eval_le P M hM1 A hA (q.2.2.1 : ℤ) (mem_liftSupport.mpr ⟨q.2.2.1, hq2, rfl⟩)
            have b4 := liftSupport_eval_le P M hM1 A hA (q.2.2.2 : ℤ) (mem_liftSupport.mpr ⟨q.2.2.2, hq3, rfl⟩)
            have hbd : |((Dval q : ℤ) : ℝ)| ≤ Kcoef * (M : ℝ) ^ P.natDegree := by
              dsimp [Dval]
              rw [Int.cast_sub, Int.cast_sub, Int.cast_add]
              set r1 : ℝ := ((P.eval (q.2.2.1 : ℤ) : ℤ) : ℝ)
              set r2 : ℝ := ((P.eval (q.2.2.2 : ℤ) : ℤ) : ℝ)
              set r3 : ℝ := ((P.eval (q.1 : ℤ) : ℤ) : ℝ)
              set r4 : ℝ := ((P.eval (q.2.1 : ℤ) : ℤ) : ℝ)
              have h123 : |r1 + r2 - r3 - r4| ≤ |r1 + r2 - r3| + |r4| := abs_sub _ _
              have h12 : |r1 + r2 - r3| ≤ |r1 + r2| + |r3| := abs_sub _ _
              have h1 : |r1 + r2| ≤ |r1| + |r2| := abs_add_le _ _
              have hM0 : 0 ≤ (M : ℝ) ^ P.natDegree := by positivity
              have h4K : 4 * K1 * (M : ℝ) ^ P.natDegree ≤ 6 * (1 + K1) * (M : ℝ) ^ P.natDegree := by
                nlinarith
              calc
                |r1 + r2 - r3 - r4| ≤ |r1| + |r2| + |r3| + |r4| := by linarith
                _ ≤ 4 * K1 * (M : ℝ) ^ P.natDegree := by linarith
                _ ≤ Kcoef * (M : ℝ) ^ P.natDegree := h4K
            exact hdiff M hM2 A hA (Dval q) hqf.2 hbd
        _ = (Base.card : ℝ) * (Cd * (M : ℝ) ^ ε) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((AL.card : ℝ) * (A.card : ℝ) ^ 3) * (Cd * (M : ℝ) ^ ε) := by
            have hb_le : (Base.card : ℝ) ≤ (AL.card : ℝ) * (A.card : ℝ) ^ 3 := by
              have h1 : Base.card ≤ (AL ×ˢ A ×ˢ A ×ˢ A).card := Finset.card_le_card (Finset.filter_subset _ _)
              have h2 : ((AL ×ˢ A ×ˢ A ×ˢ A).card : ℝ) = (AL.card : ℝ) * (A.card : ℝ) ^ 3 := by
                rw [Finset.card_product, Finset.card_product, Finset.card_product]
                push_cast; ring
              exact (Nat.cast_le.mpr h1).trans h2.le
            exact mul_le_mul_of_nonneg_right hb_le (by positivity)
        _ ≤ ((L : ℝ) * (A.card : ℝ) ^ 3) * (Cd * (M : ℝ) ^ ε) := by
            have hA3_nn : (0 : ℝ) ≤ (A.card : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg _) 3
            have hCdM_nn : (0 : ℝ) ≤ Cd * (M : ℝ) ^ ε := mul_nonneg hCd.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            have hLle : (AL.card : ℝ) * (A.card : ℝ) ^ 3 ≤ (L : ℝ) * (A.card : ℝ) ^ 3 :=
              mul_le_mul_of_nonneg_right hAL_le hA3_nn
            exact mul_le_mul_of_nonneg_right hLle hCdM_nn
        _ = (L : ℝ) * Cd * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by ring
    exact (Nat.cast_le.mpr hcard_le).trans hB
  have hz_le : (S_z.card : ℝ) ≤ (L : ℝ) * d ^ 2 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
    let fz : (Fin 3 → ℕ) × (Fin 3 → ℕ) → Σ _ : (ℕ × ℕ × ℕ) × ℕ, ℕ × ℕ :=
      fun z => ⟨((z.1 i₀, z.2 0, z.2 1), z.2 2), (z.1 i₁, z.1 i₂)⟩
    let Bz := ((AL ×ˢ A ×ˢ A) ×ˢ A).sigma fun q =>
      (evalFiberFin P A (P.eval (q.1.2.1 : ℤ) + P.eval (q.1.2.2 : ℤ) - P.eval (q.1.1 : ℤ))) ×ˢ
      (evalFiberFin P A (P.eval (q.2 : ℤ)))
    have hmaps : ∀ z ∈ S_z, fz z ∈ Bz := by
      intro z hz
      have hzS := (Finset.mem_filter.mp hz).1
      have hdz := (Finset.mem_filter.mp hz).2
      have hzTT := (Finset.mem_filter.mp hzS).1
      have hPsum := (Finset.mem_filter.mp hzS).2.1
      have hlt := (Finset.mem_filter.mp hzS).2.2
      have hxA : ∀ j, z.1 j ∈ A := fun j =>
        (Fintype.mem_piFinset.mp (Finset.mem_product.mp hzTT).1) j
      have hyA : ∀ j, z.2 j ∈ A := fun j =>
        (Fintype.mem_piFinset.mp (Finset.mem_product.mp hzTT).2) j
      have hs1 : ∑ j : Fin 3, P.eval (z.1 j : ℤ) =
          P.eval (z.1 i₁ : ℤ) + P.eval (z.1 i₂ : ℤ) + P.eval (z.1 i₀ : ℤ) := by
        simpa [Fin.sum_univ_three] using hf_sum (fun j => P.eval (z.1 j : ℤ))
      have hs2 : ∑ j : Fin 3, P.eval (z.2 j : ℤ) =
          P.eval (z.2 0 : ℤ) + P.eval (z.2 1 : ℤ) + P.eval (z.2 2 : ℤ) := by
        simp [Fin.sum_univ_three, add_assoc]
      have he1 : P.eval (z.1 i₁ : ℤ) =
          P.eval (z.2 0 : ℤ) + P.eval (z.2 1 : ℤ) - P.eval (z.1 i₀ : ℤ) := by
        dsimp [Dval] at hdz; linarith
      have he2 : P.eval (z.1 i₂ : ℤ) = P.eval (z.2 2 : ℤ) := by
        dsimp [Dval] at hdz; linarith
      refine Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hxA _, hlt⟩, Finset.mem_product.mpr ⟨hyA _, hyA _⟩⟩,
          hyA _⟩,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hxA _, he1⟩, Finset.mem_filter.mpr ⟨hxA _, he2⟩⟩⟩
    have hinj : Set.InjOn fz (↑S_z : Set ((Fin 3 → ℕ) × (Fin 3 → ℕ))) := by
      intro z₁ _ z₂ _ h
      have h1 : ((z₁.1 i₀, z₁.2 0, z₁.2 1), z₁.2 2) = ((z₂.1 i₀, z₂.2 0, z₂.2 1), z₂.2 2) :=
        congrArg Sigma.fst h
      have h2 : (z₁.1 i₁, z₁.1 i₂) = (z₂.1 i₁, z₂.1 i₂) :=
        eq_of_heq (Sigma.ext_iff.mp h).2
      have hx0 : z₁.1 i₀ = z₂.1 i₀ := congrArg (fun u => u.1.1) h1
      have hy0 : z₁.2 0 = z₂.2 0 := congrArg (fun u => u.1.2.1) h1
      have hy1 : z₁.2 1 = z₂.2 1 := congrArg (fun u => u.1.2.2) h1
      have hy2 : z₁.2 2 = z₂.2 2 := congrArg Prod.snd h1
      have hx1 : z₁.1 i₁ = z₂.1 i₁ := congrArg Prod.fst h2
      have hx2 : z₁.1 i₂ = z₂.1 i₂ := congrArg Prod.snd h2
      exact Prod.ext
        (tuple3_eq_of_vals h01 h02 h12 z₁.1 z₂.1 hx0 hx1 hx2)
        (tuple3_eq_of_vals (by decide) (by decide) (by decide) z₁.2 z₂.2 hy0 hy1 hy2)
    have hcard_le : S_z.card ≤ Bz.card := Finset.card_le_card_of_injOn fz hmaps hinj
    have hBz : (Bz.card : ℝ) ≤ (L : ℝ) * d ^ 2 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
      dsimp [Bz]
      rw [Finset.card_sigma, Nat.cast_sum]
      calc
        ∑ q ∈ (AL ×ˢ A ×ˢ A) ×ˢ A,
            (((evalFiberFin P A (P.eval (q.1.2.1 : ℤ) + P.eval (q.1.2.2 : ℤ) - P.eval (q.1.1 : ℤ))) ×ˢ
              (evalFiberFin P A (P.eval (q.2 : ℤ)))).card : ℝ)
          ≤ ∑ _q ∈ (AL ×ˢ A ×ˢ A) ×ˢ A, d ^ 2 := by
            apply Finset.sum_le_sum
            intro q _
            rw [Finset.card_product, Nat.cast_mul]
            have ha : ((evalFiberFin P A (P.eval (q.1.2.1 : ℤ) + P.eval (q.1.2.2 : ℤ) - P.eval (q.1.1 : ℤ))).card : ℝ) ≤ (P.natDegree : ℝ) := by
              exact_mod_cast evalFiberFin_card_le P A _ (by omega)
            have hb : ((evalFiberFin P A (P.eval (q.2 : ℤ))).card : ℝ) ≤ (P.natDegree : ℝ) := by
              exact_mod_cast evalFiberFin_card_le P A _ (by omega)
            change _ ≤ d at ha
            change _ ≤ d at hb
            calc
              _ ≤ d * d := mul_le_mul ha hb (Nat.cast_nonneg _) hdpos.le
              _ = d ^ 2 := by ring
        _ = (((AL ×ˢ A ×ˢ A) ×ˢ A).card : ℝ) * d ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (AL.card : ℝ) * (A.card : ℝ) ^ 3 * d ^ 2 := by
            rw [Finset.card_product, Finset.card_product, Finset.card_product]
            push_cast; ring
        _ ≤ (L : ℝ) * (A.card : ℝ) ^ 3 * d ^ 2 := by
            have hA3_nn : (0 : ℝ) ≤ (A.card : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg _) 3
            have hd2_nn : (0 : ℝ) ≤ d ^ 2 := pow_nonneg hdpos.le 2
            have hLle : (AL.card : ℝ) * (A.card : ℝ) ^ 3 ≤ (L : ℝ) * (A.card : ℝ) ^ 3 :=
              mul_le_mul_of_nonneg_right hAL_le hA3_nn
            exact mul_le_mul_of_nonneg_right hLle hd2_nn
        _ ≤ (L : ℝ) * (A.card : ℝ) ^ 3 * d ^ 2 * (M : ℝ) ^ ε := by
            have hLA_nn : (0 : ℝ) ≤ (L : ℝ) * (A.card : ℝ) ^ 3 * d ^ 2 :=
              mul_nonneg (mul_nonneg hLpos.le (pow_nonneg (Nat.cast_nonneg _) 3)) (pow_nonneg hdpos.le 2)
            exact le_mul_of_one_le_right hLA_nn hMε
        _ = (L : ℝ) * d ^ 2 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by ring
    exact (Nat.cast_le.mpr hcard_le).trans hBz
  have hS_u : (S.card : ℝ) ≤ (S_nz.card : ℝ) + (S_z.card : ℝ) := by
    rw [hsplit]; exact_mod_cast Finset.card_union_le S_nz S_z
  change (S.card : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3
  dsimp [C]; linarith

private theorem large_all_bound (P : Polynomial ℤ) (hdeg : 2 ≤ P.natDegree)
    (L : ℕ) (hL : 1 ≤ L)
    (hdiff2 : ∀ x : ℤ, (L : ℤ) ≤ x → 0 < P.eval (x + 2) - 2 * P.eval (x + 1) + P.eval x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let T := Fintype.piFinset fun _ : Fin 3 => A
      ((T.product T).filter (fun z =>
        (∑ j : Fin 3, P.eval (z.1 j : ℤ) = ∑ j : Fin 3, P.eval (z.2 j : ℤ)) ∧
        (∑ j : Fin 3, z.1 j = ∑ j : Fin 3, z.2 j) ∧
        (∀ q : Fin 3 × Fin 3, z.1 q.1 ≠ z.2 q.2) ∧
        (∀ i : Fin 3, L ≤ z.1 i) ∧ (∀ j : Fin 3, L ≤ z.2 j))).card ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
  obtain ⟨Cd, hCd, hdiv_eps⟩ := signedDivisors_eps_bound P (by omega) (ε / 2) (by linarith)
  let C : ℝ := 9 * Cd ^ 2
  have hCpos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hCpos, fun M hM A hA => ?_⟩
  have hM1 : 1 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  let T := Fintype.piFinset fun _ : Fin 3 => A
  let S_large := (T.product T).filter (fun z =>
    (∑ j : Fin 3, P.eval (z.1 j : ℤ) = ∑ j : Fin 3, P.eval (z.2 j : ℤ)) ∧
    (∑ j : Fin 3, z.1 j = ∑ j : Fin 3, z.2 j) ∧
    (∀ q : Fin 3 × Fin 3, z.1 q.1 ≠ z.2 q.2) ∧
    (∀ i : Fin 3, L ≤ z.1 i) ∧ (∀ j : Fin 3, L ≤ z.2 j))
  let pairs : Finset (Fin 3 × Fin 3) := Finset.univ
  have hpairs_le : (pairs.card : ℝ) ≤ 9 := by
    have : pairs.card = 9 := by decide
    rw [this]; norm_num
  let slice (pp : Fin 3 × Fin 3) := S_large.filter fun z =>
    (∀ i : Fin 3, z.1 pp.1 ≤ z.1 i) ∧ (∀ j : Fin 3, z.2 pp.2 ≤ z.2 j)
  have hcov : S_large ⊆ pairs.biUnion slice := by
    intro z hz
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ z.1 Finset.univ_nonempty
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ z.2 Finset.univ_nonempty
    exact Finset.mem_biUnion.mpr ⟨(i₀, j₀), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hz, fun i => hi₀ i (Finset.mem_univ _), fun j => hj₀ j (Finset.mem_univ _)⟩⟩
  have hcard_sum : (S_large.card : ℝ) ≤ ∑ pp ∈ pairs, ((slice pp).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hslice_le : ∀ pp ∈ pairs, ((slice pp).card : ℝ) ≤ Cd ^ 2 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
    intro pp _
    obtain ⟨i₁, i₂, hi01, hi02, hi12, ht_sum1, hf_sum1⟩ := fin3_other_two pp.1
    obtain ⟨j₁, j₂, hj01, hj02, hj12, ht_sum2, hf_sum2⟩ := fin3_other_two pp.2
    let Bval (t : ℕ × ℕ × ℕ) : ℤ := (t.1 : ℤ) + (t.2.1 : ℤ) - (t.2.2 : ℤ)
    let Dval (t : ℕ × ℕ × ℕ) : ℤ :=
      P.eval (t.2.2 : ℤ) + P.eval (Bval t) - P.eval (t.1 : ℤ) - P.eval (t.2.1 : ℤ)
    let Base := (A ×ˢ A ×ˢ A).filter fun t => (L : ℤ) ≤ Bval t ∧ Dval t ≠ 0
    let f : (Fin 3 → ℕ) × (Fin 3 → ℕ) → Σ _ : ℕ × ℕ × ℕ, ℤ × ℤ :=
      fun z => ⟨(z.1 i₁, z.1 i₂, z.2 pp.2),
        ((z.2 j₁ : ℤ) - Bval (z.1 i₁, z.1 i₂, z.2 pp.2),
         (z.2 j₂ : ℤ) - Bval (z.1 i₁, z.1 i₂, z.2 pp.2))⟩
    let Bset := Base.sigma fun t => (PolyDiff.signedDivisors (Dval t)) ×ˢ (PolyDiff.signedDivisors (Dval t))
    have hmaps : ∀ z ∈ slice pp, f z ∈ Bset := by
      intro z hz
      have hzS := (Finset.mem_filter.mp hz).1
      have hmin1 := (Finset.mem_filter.mp hz).2.1
      have hmin2 := (Finset.mem_filter.mp hz).2.2
      have hzTT := (Finset.mem_filter.mp hzS).1
      have hPsum := (Finset.mem_filter.mp hzS).2.1
      have hisum := (Finset.mem_filter.mp hzS).2.2.1
      have hdisj := (Finset.mem_filter.mp hzS).2.2.2.1
      have hLx := (Finset.mem_filter.mp hzS).2.2.2.2.1
      have hLy := (Finset.mem_filter.mp hzS).2.2.2.2.2
      have hxA : ∀ i, z.1 i ∈ A := fun i =>
        (Fintype.mem_piFinset.mp (Finset.mem_product.mp hzTT).1) i
      have hyA : ∀ j, z.2 j ∈ A := fun j =>
        (Fintype.mem_piFinset.mp (Finset.mem_product.mp hzTT).2) j
      have his1 : z.1 0 + z.1 1 + z.1 2 = z.1 i₁ + z.1 i₂ + z.1 pp.1 := ht_sum1 z.1
      have his2 : z.2 0 + z.2 1 + z.2 2 = z.2 j₁ + z.2 j₂ + z.2 pp.2 := ht_sum2 z.2
      have his_sum : ∑ j : Fin 3, z.1 j = z.1 0 + z.1 1 + z.1 2 := by
        simp [Fin.sum_univ_three, add_assoc]
      have his_sum2 : ∑ j : Fin 3, z.2 j = z.2 0 + z.2 1 + z.2 2 := by
        simp [Fin.sum_univ_three, add_assoc]
      have hB_ge : (L : ℤ) ≤ Bval (z.1 i₁, z.1 i₂, z.2 pp.2) := by
        have h1 := hmin1 i₁; have h2 := hmin1 i₂
        have h3 := hmin2 j₁; have h4 := hmin2 j₂
        have h5 := hLx pp.1; have h6 := hLy pp.2
        dsimp [Bval]; omega
      have hD_nz : Dval (z.1 i₁, z.1 i₂, z.2 pp.2) ≠ 0 := by
        intro hDz
        have hsum_B : (z.2 pp.2 : ℤ) + Bval (z.1 i₁, z.1 i₂, z.2 pp.2) = (z.1 i₁ : ℤ) + (z.1 i₂ : ℤ) := by
          dsimp [Bval]; ring
        have hP_B : P.eval (z.2 pp.2 : ℤ) + P.eval (Bval (z.1 i₁, z.1 i₂, z.2 pp.2)) =
            P.eval (z.1 i₁ : ℤ) + P.eval (z.1 i₂ : ℤ) := by
          dsimp [Dval] at hDz; linarith
        have hroots := convex_two_roots P L hdiff2
          (z.1 i₁ : ℤ) (z.1 i₂ : ℤ) (z.2 pp.2 : ℤ) (Bval (z.1 i₁, z.1 i₂, z.2 pp.2))
          (by exact_mod_cast hLx i₁) (by exact_mod_cast hLx i₂) (by exact_mod_cast hLy pp.2) hB_ge
          hsum_B.symm hP_B.symm
        rcases hroots with hr | hr
        · exact hdisj (i₁, pp.2) (Int.ofNat.inj hr.symm)
        · exact hdisj (i₂, pp.2) (Int.ofNat.inj hr.symm)
      let B := Bval (z.1 i₁, z.1 i₂, z.2 pp.2)
      let u := (z.2 j₁ : ℤ) - B
      let v := (z.2 j₂ : ℤ) - B
      have hx0_eq : (z.1 pp.1 : ℤ) = B + u + v := by
        dsimp [B, u, v, Bval]; omega
      have hy1_eq : (z.2 j₁ : ℤ) = B + u := by dsimp [u]; ring
      have hy2_eq : (z.2 j₂ : ℤ) = B + v := by dsimp [v]; ring
      have hsP1 : ∑ j : Fin 3, P.eval (z.1 j : ℤ) =
          P.eval (z.1 i₁ : ℤ) + P.eval (z.1 i₂ : ℤ) + P.eval (z.1 pp.1 : ℤ) := by
        simpa [Fin.sum_univ_three] using hf_sum1 (fun j => P.eval (z.1 j : ℤ))
      have hsP2 : ∑ j : Fin 3, P.eval (z.2 j : ℤ) =
          P.eval (z.2 j₁ : ℤ) + P.eval (z.2 j₂ : ℤ) + P.eval (z.2 pp.2 : ℤ) := by
        simpa [Fin.sum_univ_three] using hf_sum2 (fun j => P.eval (z.2 j : ℤ))
      have hdiff_eq : P.eval (B + u + v) - P.eval (B + u) - P.eval (B + v) + P.eval B =
          Dval (z.1 i₁, z.1 i₂, z.2 pp.2) := by
        rw [← hx0_eq, ← hy1_eq, ← hy2_eq]
        dsimp [Dval, B]; linarith
      have hu_dvd : u ∣ Dval (z.1 i₁, z.1 i₂, z.2 pp.2) := by
        rw [← hdiff_eq]; exact mixed_diff2_dvd_left P B u v
      have hv_dvd : v ∣ Dval (z.1 i₁, z.1 i₂, z.2 pp.2) := by
        rw [← hdiff_eq]; exact mixed_diff2_dvd_right P B u v
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hxA _, Finset.mem_product.mpr ⟨hxA _, hyA _⟩⟩, hB_ge, hD_nz⟩,
        Finset.mem_product.mpr ⟨PolyDiff.signedDivisors_mem hD_nz hu_dvd,
          PolyDiff.signedDivisors_mem hD_nz hv_dvd⟩⟩
    have hinj : Set.InjOn f (↑(slice pp) : Set ((Fin 3 → ℕ) × (Fin 3 → ℕ))) := by
      intro z₁ hz₁ z₂ hz₂ h
      have h1 : (z₁.1 i₁, z₁.1 i₂, z₁.2 pp.2) = (z₂.1 i₁, z₂.1 i₂, z₂.2 pp.2) :=
        congrArg Sigma.fst h
      have h2 : ((z₁.2 j₁ : ℤ) - Bval (z₁.1 i₁, z₁.1 i₂, z₁.2 pp.2),
                 (z₁.2 j₂ : ℤ) - Bval (z₁.1 i₁, z₁.1 i₂, z₁.2 pp.2)) =
                ((z₂.2 j₁ : ℤ) - Bval (z₂.1 i₁, z₂.1 i₂, z₂.2 pp.2),
                 (z₂.2 j₂ : ℤ) - Bval (z₂.1 i₁, z₂.1 i₂, z₂.2 pp.2)) :=
        eq_of_heq (Sigma.ext_iff.mp h).2
      have hx1 : z₁.1 i₁ = z₂.1 i₁ := congrArg (fun u => u.1) h1
      have hx2 : z₁.1 i₂ = z₂.1 i₂ := congrArg (fun u => u.2.1) h1
      have hy0 : z₁.2 pp.2 = z₂.2 pp.2 := congrArg (fun u => u.2.2) h1
      have hB_eq : Bval (z₁.1 i₁, z₁.1 i₂, z₁.2 pp.2) = Bval (z₂.1 i₁, z₂.1 i₂, z₂.2 pp.2) := by
        rw [hx1, hx2, hy0]
      have hy1 : z₁.2 j₁ = z₂.2 j₁ := by
        have hfst : (z₁.2 j₁ : ℤ) - Bval (z₁.1 i₁, z₁.1 i₂, z₁.2 pp.2) =
            (z₂.2 j₁ : ℤ) - Bval (z₂.1 i₁, z₂.1 i₂, z₂.2 pp.2) := congrArg Prod.fst h2
        rw [hB_eq] at hfst
        have heq : (z₁.2 j₁ : ℤ) = (z₂.2 j₁ : ℤ) := by linarith
        exact Int.ofNat.inj heq
      have hy2 : z₁.2 j₂ = z₂.2 j₂ := by
        have hsnd : (z₁.2 j₂ : ℤ) - Bval (z₁.1 i₁, z₁.1 i₂, z₁.2 pp.2) =
            (z₂.2 j₂ : ℤ) - Bval (z₂.1 i₁, z₂.1 i₂, z₂.2 pp.2) := congrArg Prod.snd h2
        rw [hB_eq] at hsnd
        have heq : (z₁.2 j₂ : ℤ) = (z₂.2 j₂ : ℤ) := by linarith
        exact Int.ofNat.inj heq
      have hisum1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hz₁)).1).2.2.1
      have hisum2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hz₂)).1).2.2.1
      have hs1_a := ht_sum1 z₁.1; have hs1_b := ht_sum1 z₂.1
      have hs2_a := ht_sum2 z₁.2; have hs2_b := ht_sum2 z₂.2
      have hx0 : z₁.1 pp.1 = z₂.1 pp.1 := by
        have hsa : ∑ j : Fin 3, z₁.1 j = z₁.1 0 + z₁.1 1 + z₁.1 2 := by simp [Fin.sum_univ_three, add_assoc]
        have hsb : ∑ j : Fin 3, z₂.1 j = z₂.1 0 + z₂.1 1 + z₂.1 2 := by simp [Fin.sum_univ_three, add_assoc]
        have hsc : ∑ j : Fin 3, z₁.2 j = z₁.2 0 + z₁.2 1 + z₁.2 2 := by simp [Fin.sum_univ_three, add_assoc]
        have hsd : ∑ j : Fin 3, z₂.2 j = z₂.2 0 + z₂.2 1 + z₂.2 2 := by simp [Fin.sum_univ_three, add_assoc]
        omega
      exact Prod.ext
        (tuple3_eq_of_vals hi01 hi02 hi12 z₁.1 z₂.1 hx0 hx1 hx2)
        (tuple3_eq_of_vals hj01 hj02 hj12 z₁.2 z₂.2 hy0 hy1 hy2)
    have hcard_le : (slice pp).card ≤ Bset.card := Finset.card_le_card_of_injOn f hmaps hinj
    let Kcoef : ℝ := ((4 : ℝ) + (2 : ℝ) ^ P.natDegree) * (1 + ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|)
    have hB : (Bset.card : ℝ) ≤ Cd ^ 2 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
      dsimp [Bset]
      rw [Finset.card_sigma, Nat.cast_sum]
      calc
        ∑ t ∈ Base, (((PolyDiff.signedDivisors (Dval t)) ×ˢ (PolyDiff.signedDivisors (Dval t))).card : ℝ)
          ≤ ∑ _t ∈ Base, (Cd * (M : ℝ) ^ (ε / 2)) ^ 2 := by
            apply Finset.sum_le_sum
            intro t ht
            have htf := Finset.mem_filter.mp ht
            rcases Finset.mem_product.mp htf.1 with ⟨ht1, ht23⟩
            rcases Finset.mem_product.mp ht23 with ⟨ht2, ht3⟩
            have ht1M : t.1 ≤ M := (Finset.mem_Icc.mp (hA ht1)).2
            have ht2M : t.2.1 ≤ M := (Finset.mem_Icc.mp (hA ht2)).2
            have ht3_pos : 1 ≤ t.2.2 := (Finset.mem_Icc.mp (hA ht3)).1
            have hB0 : 0 ≤ Bval t := by
              have hL0 : (0 : ℤ) ≤ (L : ℤ) := Int.natCast_nonneg L
              linarith [htf.2.1]
            have hBM : Bval t ≤ (2 * M : ℕ) := by dsimp [Bval]; omega
            let K1 := ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|
            have hK1_nn : 0 ≤ K1 := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
            have b1 := liftSupport_eval_le P M hM1 A hA (t.2.2 : ℤ) (mem_liftSupport.mpr ⟨t.2.2, ht3, rfl⟩)
            have b2 := eval_nat_le P (2 * M) (by omega) (Bval t) hB0 hBM
            have b3 := liftSupport_eval_le P M hM1 A hA (t.1 : ℤ) (mem_liftSupport.mpr ⟨t.1, ht1, rfl⟩)
            have b4 := liftSupport_eval_le P M hM1 A hA (t.2.1 : ℤ) (mem_liftSupport.mpr ⟨t.2.1, ht2, rfl⟩)
            have h2M_pow : ((2 * M : ℕ) : ℝ) ^ P.natDegree = (2 : ℝ) ^ P.natDegree * (M : ℝ) ^ P.natDegree := by
              push_cast; rw [mul_pow]
            rw [h2M_pow] at b2
            have hbd : |((Dval t : ℤ) : ℝ)| ≤ Kcoef * (M : ℝ) ^ P.natDegree := by
              dsimp [Dval]
              rw [Int.cast_sub, Int.cast_sub, Int.cast_add]
              set r1 : ℝ := ((P.eval (t.2.2 : ℤ) : ℤ) : ℝ)
              set r2 : ℝ := ((P.eval (Bval t) : ℤ) : ℝ)
              set r3 : ℝ := ((P.eval (t.1 : ℤ) : ℤ) : ℝ)
              set r4 : ℝ := ((P.eval (t.2.1 : ℤ) : ℤ) : ℝ)
              have h123 : |r1 + r2 - r3 - r4| ≤ |r1 + r2 - r3| + |r4| := abs_sub _ _
              have h12 : |r1 + r2 - r3| ≤ |r1 + r2| + |r3| := abs_sub _ _
              have h1 : |r1 + r2| ≤ |r1| + |r2| := abs_add_le _ _
              have hM0 : 0 ≤ (M : ℝ) ^ P.natDegree := by positivity
              have h2d0 : 0 ≤ (2 : ℝ) ^ P.natDegree := by positivity
              have h4K : (3 + (2 : ℝ) ^ P.natDegree) * K1 * (M : ℝ) ^ P.natDegree ≤
                  ((4 : ℝ) + (2 : ℝ) ^ P.natDegree) * (1 + K1) * (M : ℝ) ^ P.natDegree := by
                nlinarith
              calc
                |r1 + r2 - r3 - r4| ≤ |r1| + |r2| + |r3| + |r4| := by linarith
                _ ≤ (3 + (2 : ℝ) ^ P.natDegree) * K1 * (M : ℝ) ^ P.natDegree := by
                    calc
                      |r1| + |r2| + |r3| + |r4| ≤ K1 * (M : ℝ) ^ P.natDegree +
                          K1 * ((2 : ℝ) ^ P.natDegree * (M : ℝ) ^ P.natDegree) +
                          K1 * (M : ℝ) ^ P.natDegree + K1 * (M : ℝ) ^ P.natDegree := by linarith
                      _ = (3 + (2 : ℝ) ^ P.natDegree) * K1 * (M : ℝ) ^ P.natDegree := by ring
                _ ≤ Kcoef * (M : ℝ) ^ P.natDegree := h4K
            have hsd := hdiv_eps M hM2 (Dval t) htf.2.2 hbd
            rw [Finset.card_product, Nat.cast_mul, ← sq]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) hsd 2
        _ = (Base.card : ℝ) * (Cd * (M : ℝ) ^ (ε / 2)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((A.card : ℝ) ^ 3) * (Cd * (M : ℝ) ^ (ε / 2)) ^ 2 := by
            have hb_le : (Base.card : ℝ) ≤ (A.card : ℝ) ^ 3 := by
              have h1 : Base.card ≤ (A ×ˢ A ×ˢ A).card := Finset.card_le_card (Finset.filter_subset _ _)
              have h2 : ((A ×ˢ A ×ˢ A).card : ℝ) = (A.card : ℝ) ^ 3 := by
                rw [Finset.card_product, Finset.card_product]; push_cast; ring
              exact (Nat.cast_le.mpr h1).trans h2.le
            exact mul_le_mul_of_nonneg_right hb_le (by positivity)
        _ = Cd ^ 2 * ((M : ℝ) ^ (ε / 2) * (M : ℝ) ^ (ε / 2)) * (A.card : ℝ) ^ 3 := by ring
        _ = Cd ^ 2 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
            have hm_add : (M : ℝ) ^ (ε / 2) * (M : ℝ) ^ (ε / 2) = (M : ℝ) ^ ε := by
              rw [← Real.rpow_add (by positivity : (0 : ℝ) < M)]
              congr 1; ring
            rw [hm_add]
    exact (Nat.cast_le.mpr hcard_le).trans hB
  calc
    (S_large.card : ℝ) ≤ ∑ pp ∈ pairs, ((slice pp).card : ℝ) := hcard_sum
    _ ≤ ∑ _pp ∈ pairs, Cd ^ 2 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := Finset.sum_le_sum hslice_le
    _ = (pairs.card : ℝ) * (Cd ^ 2 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 9 * (Cd ^ 2 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_right hpairs_le (by positivity)
    _ = C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by dsimp [C]; ring

private theorem pos_lc_total_sum_bound (P : Polynomial ℤ) (hdeg : 2 ≤ P.natDegree)
    (hlc : 0 < P.leadingCoeff) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let T := Fintype.piFinset fun _ : Fin 3 => A
      ((T.product T).filter (fun z =>
        (∑ j : Fin 3, P.eval (z.1 j : ℤ) = ∑ j : Fin 3, P.eval (z.2 j : ℤ)) ∧
        (∑ j : Fin 3, z.1 j = ∑ j : Fin 3, z.2 j) ∧
        (∀ q : Fin 3 × Fin 3, z.1 q.1 ≠ z.2 q.2))).card ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
  obtain ⟨L, hL1, hdiff2⟩ := exists_diff2_pos_threshold P hdeg hlc
  obtain ⟨Cs, hCs, hs⟩ := small_left_bound P hdeg L hL1 ε hε
  obtain ⟨Cl, hCl, hl⟩ := large_all_bound P hdeg L hL1 hdiff2 ε hε
  refine ⟨6 * Cs + Cl, by positivity, fun M hM A hA => ?_⟩
  let T := Fintype.piFinset fun _ : Fin 3 => A
  let S := (T.product T).filter (fun z =>
    (∑ j : Fin 3, P.eval (z.1 j : ℤ) = ∑ j : Fin 3, P.eval (z.2 j : ℤ)) ∧
    (∑ j : Fin 3, z.1 j = ∑ j : Fin 3, z.2 j) ∧
    (∀ q : Fin 3 × Fin 3, z.1 q.1 ≠ z.2 q.2))
  let S_large := (T.product T).filter (fun z =>
    (∑ j : Fin 3, P.eval (z.1 j : ℤ) = ∑ j : Fin 3, P.eval (z.2 j : ℤ)) ∧
    (∑ j : Fin 3, z.1 j = ∑ j : Fin 3, z.2 j) ∧
    (∀ q : Fin 3 × Fin 3, z.1 q.1 ≠ z.2 q.2) ∧
    (∀ i : Fin 3, L ≤ z.1 i) ∧ (∀ j : Fin 3, L ≤ z.2 j))
  let SL (i : Fin 3) := (T.product T).filter (fun z =>
    (∑ j : Fin 3, P.eval (z.1 j : ℤ) = ∑ j : Fin 3, P.eval (z.2 j : ℤ)) ∧ z.1 i < L)
  let SR (j : Fin 3) := (T.product T).filter (fun z =>
    (∑ j : Fin 3, P.eval (z.1 j : ℤ) = ∑ j : Fin 3, P.eval (z.2 j : ℤ)) ∧ z.2 j < L)
  have hcov : S ⊆ S_large ∪ ((Finset.univ : Finset (Fin 3)).biUnion SL ∪
      (Finset.univ : Finset (Fin 3)).biUnion SR) := by
    intro z hz
    have hPsum := (Finset.mem_filter.mp hz).2.1
    have hzTT := (Finset.mem_filter.mp hz).1
    by_cases h1 : ∀ i : Fin 3, L ≤ z.1 i
    · by_cases h2 : ∀ j : Fin 3, L ≤ z.2 j
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨hzTT, hPsum, (Finset.mem_filter.mp hz).2.2.1, (Finset.mem_filter.mp hz).2.2.2, h1, h2⟩)
      · push Not at h2
        obtain ⟨j, hj⟩ := h2
        exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hzTT, hPsum, hj⟩⟩))
    · push Not at h1
      obtain ⟨i, hi⟩ := h1
      exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hzTT, hPsum, hi⟩⟩))
  have hSR_le : ∀ j : Fin 3, (SR j).card ≤ (SL j).card := by
    intro j
    refine Finset.card_le_card_of_injOn Prod.swap (fun z hz => ?_) (fun z₁ _ z₂ _ h => Prod.swap_injective h)
    have hzf := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(Finset.mem_product.mp hzf.1).2, (Finset.mem_product.mp hzf.1).1⟩, hzf.2.1.symm, hzf.2.2⟩
  have hSL_sum : (((Finset.univ : Finset (Fin 3)).biUnion SL).card : ℝ) ≤
      3 * Cs * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
    have h1 : ((Finset.univ : Finset (Fin 3)).biUnion SL).card ≤ ∑ i : Fin 3, (SL i).card :=
      Finset.card_biUnion_le
    have h2 : (∑ i : Fin 3, ((SL i).card : ℝ)) ≤ ∑ _i : Fin 3, Cs * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 :=
      Finset.sum_le_sum fun i _ => hs M hM A hA i
    have h3 : (∑ _i : Fin 3, Cs * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3) =
        3 * Cs * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by simp; ring
    have h1R : (((Finset.univ : Finset (Fin 3)).biUnion SL).card : ℝ) ≤ ∑ i : Fin 3, ((SL i).card : ℝ) := by
      exact_mod_cast h1
    exact h1R.trans (h2.trans h3.le)
  have hSR_sum : (((Finset.univ : Finset (Fin 3)).biUnion SR).card : ℝ) ≤
      3 * Cs * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
    have h1 : ((Finset.univ : Finset (Fin 3)).biUnion SR).card ≤ ∑ j : Fin 3, (SR j).card :=
      Finset.card_biUnion_le
    have h12 : ∑ j : Fin 3, (SR j).card ≤ ∑ j : Fin 3, (SL j).card :=
      Finset.sum_le_sum fun j _ => hSR_le j
    have h2 : (∑ i : Fin 3, ((SL i).card : ℝ)) ≤ ∑ _i : Fin 3, Cs * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 :=
      Finset.sum_le_sum fun i _ => hs M hM A hA i
    have h3 : (∑ _i : Fin 3, Cs * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3) =
        3 * Cs * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by simp; ring
    have h1R : (((Finset.univ : Finset (Fin 3)).biUnion SR).card : ℝ) ≤ ∑ i : Fin 3, ((SL i).card : ℝ) := by
      exact_mod_cast h1.trans h12
    exact h1R.trans (h2.trans h3.le)
  have hL_bd := hl M hM A hA
  have h_all : (S.card : ℝ) ≤ (S_large.card : ℝ) +
      (((Finset.univ : Finset (Fin 3)).biUnion SL).card : ℝ) +
      (((Finset.univ : Finset (Fin 3)).biUnion SR).card : ℝ) := by
    have ha := (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    rw [← Nat.add_assoc] at ha
    exact_mod_cast ha
  change (S.card : ℝ) ≤ (6 * Cs + Cl) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3
  linarith

theorem triple_total_sum_bound (P : Polynomial ℤ) (hdeg : 2 ≤ P.natDegree)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let T := Fintype.piFinset fun _ : Fin 3 => A
      ((T.product T).filter (fun z =>
        (∑ j : Fin 3, P.eval (z.1 j : ℤ) = ∑ j : Fin 3, P.eval (z.2 j : ℤ)) ∧
        (∑ j : Fin 3, z.1 j = ∑ j : Fin 3, z.2 j) ∧
        (∀ q : Fin 3 × Fin 3, z.1 q.1 ≠ z.2 q.2))).card ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
  by_cases hlc : 0 < P.leadingCoeff
  · exact pos_lc_total_sum_bound P hdeg hlc ε hε
  · have hP0 : P ≠ 0 := by intro h; simp [h] at hdeg
    have hlc_neg : 0 < (-P).leadingCoeff := by
      rw [Polynomial.leadingCoeff_neg]
      have hne := Polynomial.leadingCoeff_ne_zero.mpr hP0
      omega
    have hdeg_neg : 2 ≤ (-P).natDegree := by rw [Polynomial.natDegree_neg]; exact hdeg
    obtain ⟨C, hC, hbd⟩ := pos_lc_total_sum_bound (-P) hdeg_neg hlc_neg ε hε
    refine ⟨C, hC, fun M hM A hA => ?_⟩
    have hsub := hbd M hM A hA
    dsimp only at hsub ⊢
    have hcard : ({z ∈ (Fintype.piFinset fun _ : Fin 3 => A).product (Fintype.piFinset fun _ : Fin 3 => A) |
        (∑ j : Fin 3, P.eval (z.1 j : ℤ) = ∑ j : Fin 3, P.eval (z.2 j : ℤ)) ∧
        (∑ j : Fin 3, z.1 j = ∑ j : Fin 3, z.2 j) ∧
        (∀ q : Fin 3 × Fin 3, z.1 q.1 ≠ z.2 q.2)}).card =
        ({z ∈ (Fintype.piFinset fun _ : Fin 3 => A).product (Fintype.piFinset fun _ : Fin 3 => A) |
        (∑ j : Fin 3, (-P).eval (z.1 j : ℤ) = ∑ j : Fin 3, (-P).eval (z.2 j : ℤ)) ∧
        (∑ j : Fin 3, z.1 j = ∑ j : Fin 3, z.2 j) ∧
        (∀ q : Fin 3 × Fin 3, z.1 q.1 ≠ z.2 q.2)}).card := by
      congr 1
      ext z
      simp only [Finset.mem_filter, Polynomial.eval_neg, Finset.sum_neg_distrib, neg_inj]
    rw [hcard]
    exact hsub

end GoldbachHighDegTotalSum


namespace GoldbachTriplePairProof

namespace GoldbachPolyDiff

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
  have hC : ((Polynomial.C u).coeff k) = 0 := by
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

end GoldbachPolyDiff

namespace GoldbachPolyDiv

open Finset Filter Topology
open scoped BigOperators

private theorem divisorPower (K : ℕ) (_hK : 0 < K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ^ K ≤ C * n := by
  have hl := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) K
    (by norm_num : (1 : ℝ) < 2)).bound (by norm_num : (0 : ℝ) < 1)
  obtain ⟨E, hE⟩ := Filter.eventually_atTop.mp hl
  let c : ℝ := (2 : ℝ) ^ K * ((E : ℝ) + 1) ^ K
  have hc : 1 ≤ c := by
    dsimp [c]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) E]))
  have small (e : ℕ) : ((e : ℝ) + 1) ^ K ≤ c * (2 : ℝ) ^ e := by
    by_cases h : e ≤ E
    · calc
        ((e : ℝ) + 1) ^ K ≤ ((E : ℝ) + 1) ^ K := pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast Nat.add_le_add_right h 1) K
        _ ≤ c := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
        _ ≤ c * (2 : ℝ) ^ e := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    · have he := hE e (by omega)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul] at he
      have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast (by omega : 1 ≤ e)
      have h2e : (e : ℝ) + 1 ≤ 2 * (e : ℝ) := by linarith
      have hE1 : (1 : ℝ) ≤ ((E : ℝ) + 1) ^ K :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) E])
      calc
        ((e : ℝ) + 1) ^ K ≤ (2 * (e : ℝ)) ^ K := pow_le_pow_left₀ (by positivity) h2e K
        _ = (2 : ℝ) ^ K * (e : ℝ) ^ K := by rw [mul_pow]
        _ ≤ (2 : ℝ) ^ K * (2 : ℝ) ^ e := mul_le_mul_of_nonneg_left he (by positivity)
        _ ≤ c * (2 : ℝ) ^ e := mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (by positivity) hE1) (by positivity)
  let P : ℕ := 2 ^ K
  refine ⟨c ^ P, one_le_pow₀ hc, ?_⟩
  intro n hn
  have hprod : (∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p)) = n := by
    exact_mod_cast (by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne' :
      (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) = n)
  have hlocal (p : ℕ) (hp : p ∈ n.primeFactors) :
      ((n.factorization p : ℝ) + 1) ^ K ≤ (if p < P then c else 1) * (p : ℝ) ^ (n.factorization p) := by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs with h
    · exact (small _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) h2 _) (by linarith))
    · rw [one_mul]
      have he : ∀ e : ℕ, (e : ℝ) + 1 ≤ (2 : ℝ) ^ e := by
        intro e
        induction e with
        | zero => norm_num
        | succ e ih =>
          push_cast
          rw [pow_succ]
          linarith [show (0 : ℝ) ≤ e by positivity]
      calc
        _ ≤ ((2 : ℝ) ^ n.factorization p) ^ K := pow_le_pow_left₀ (by positivity) (he _) _
        _ = ((2 : ℝ) ^ K) ^ n.factorization p := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ ≤ _ := pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast (show 2 ^ K ≤ p by omega)) _
  have hcount : ((n.primeFactors.filter (· < P)).card) ≤ P := by
    have : n.primeFactors.filter (· < P) ⊆ range P := fun _ h => mem_range.mpr (mem_filter.mp h).2
    simpa using card_le_card this
  have hfactor : (∏ p ∈ n.primeFactors, if p < P then c else 1) ≤ c ^ P := by
    rw [← prod_filter, prod_const]
    exact pow_le_pow_right₀ hc hcount
  rw [Nat.card_divisors hn.ne', Nat.cast_prod, ← prod_pow]
  simp only [Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < P then c else 1) * (p : ℝ) ^ (n.factorization p) :=
      prod_le_prod₀ (fun _ _ => by positivity) hlocal
    _ ≤ _ := by
      rw [prod_mul_distrib, hprod]
      exact mul_le_mul_of_nonneg_right hfactor (by positivity)

theorem divisor_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ C * (m : ℝ) ^ δ := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
  have hKpos : 0 < K := by
    by_contra! h0
    have hK0 : K = 0 := by omega
    rw [hK0, Nat.cast_zero] at hK
    have : 0 < 1 / δ := one_div_pos.mpr hδ
    linarith
  have hK_le : (1 : ℝ) / (K : ℝ) ≤ δ := by
    have hKR : (0 : ℝ) < K := by exact_mod_cast hKpos
    have h1 : 1 < (K : ℝ) * δ := (div_lt_iff₀ hδ).mp hK
    exact (div_le_iff₀ hKR).mpr (by linarith)
  obtain ⟨C, hC1, hpow⟩ := divisorPower K hKpos
  let p : ℝ := 1 / (K : ℝ)
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hC0 : 0 ≤ C := hCpos.le
  refine ⟨C ^ p, Real.rpow_pos_of_pos hCpos p, fun m hm => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hKR : (K : ℝ) ≠ 0 := by exact_mod_cast hKpos.ne'
  have h1 := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg m.divisors.card) K)
    (hpow m hm) hp0
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m.divisors.card),
    Real.mul_rpow hC0 (Nat.cast_nonneg m)] at h1
  have hKp : (K : ℝ) * p = 1 := by dsimp [p]; field_simp [hKR]
  rw [hKp, Real.rpow_one] at h1
  have hm_exp : (m : ℝ) ^ p ≤ (m : ℝ) ^ δ :=
    Real.rpow_le_rpow_of_exponent_le hm1 hK_le
  exact h1.trans (mul_le_mul_of_nonneg_left hm_exp (Real.rpow_nonneg hC0 p))

end GoldbachPolyDiv

open Finset Polynomial
open scoped BigOperators

private def liftSupport (A : Finset ℕ) : Finset ℤ :=
  A.map ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩

private theorem mem_liftSupport {A : Finset ℕ} {z : ℤ} :
    z ∈ liftSupport A ↔ ∃ a ∈ A, (a : ℤ) = z :=
  mem_map

private theorem liftSupport_eval_le (P : Polynomial ℤ) (M : ℕ) (hM : 1 ≤ M)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 M) :
    ∀ x ∈ liftSupport A, |((P.eval x : ℤ) : ℝ)| ≤
      (∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|) * (M : ℝ) ^ P.natDegree := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := mem_liftSupport.mp hx
  have haM : a ≤ M := (Finset.mem_Icc.mp (hA ha)).2
  have hMR : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have haR : (a : ℝ) ≤ M := by exact_mod_cast haM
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

private theorem diffPairs_eps_bound (P : Polynomial ℤ) (hdeg : 2 ≤ P.natDegree)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      ∀ ℓ : ℤ, ℓ ≠ 0 →
        |(ℓ : ℝ)| ≤ 6 * (1 + ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|) * (M : ℝ) ^ P.natDegree →
        ((GoldbachPolyDiff.differencePairs P (liftSupport A) ℓ).card : ℝ) ≤ C * (M : ℝ) ^ ε := by
  have hDpos : 0 < P.natDegree := by omega
  have hDR : 0 < (P.natDegree : ℝ) := by exact_mod_cast hDpos
  let δ : ℝ := ε / (P.natDegree : ℝ)
  have hδ : 0 < δ := div_pos hε hDR
  obtain ⟨Cd, hCd, hdiv⟩ := GoldbachPolyDiv.divisor_bound hδ
  let Kcoef : ℝ := 6 * (1 + ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|)
  have hKpos : 1 ≤ Kcoef := by
    dsimp [Kcoef]
    have : 0 ≤ ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)| :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  let C : ℝ := 2 * (P.natDegree : ℝ) * Cd * Kcoef ^ δ
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun M hM A hA ℓ hℓ0 hℓbd => ?_⟩
  have hcard := GoldbachPolyDiff.differencePairs_card_le P (liftSupport A) ℓ hdeg hℓ0
  have hcardR : ((GoldbachPolyDiff.differencePairs P (liftSupport A) ℓ).card : ℝ) ≤
      2 * (P.natDegree : ℝ) * (ℓ.natAbs.divisors.card : ℝ) := by exact_mod_cast hcard
  have hpos : 0 < ℓ.natAbs := Int.natAbs_pos.mpr hℓ0
  have hdb := hdiv ℓ.natAbs hpos
  have hℓnat : (ℓ.natAbs : ℝ) ≤ Kcoef * (M : ℝ) ^ P.natDegree := by
    have hnatR : (ℓ.natAbs : ℝ) = |(ℓ : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs ℓ]; rfl
    rw [hnatR]; exact hℓbd
  have hexp := Real.rpow_le_rpow (Nat.cast_nonneg _) hℓnat hδ.le
  have hpowM : ((M : ℝ) ^ P.natDegree) ^ δ = (M : ℝ) ^ ε := by
    rw [← Real.rpow_natCast_mul (by positivity)]
    congr 1; dsimp [δ]; field_simp
  have hmul : (ℓ.natAbs.divisors.card : ℝ) ≤ Cd * (Kcoef ^ δ * (M : ℝ) ^ ε) := by
    calc
      (ℓ.natAbs.divisors.card : ℝ) ≤ Cd * (ℓ.natAbs : ℝ) ^ δ := hdb
      _ ≤ Cd * (Kcoef * (M : ℝ) ^ P.natDegree) ^ δ := mul_le_mul_of_nonneg_left hexp hCd.le
      _ = Cd * (Kcoef ^ δ * ((M : ℝ) ^ P.natDegree) ^ δ) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
      _ = Cd * (Kcoef ^ δ * (M : ℝ) ^ ε) := by rw [hpowM]
  calc
    ((GoldbachPolyDiff.differencePairs P (liftSupport A) ℓ).card : ℝ)
      ≤ 2 * (P.natDegree : ℝ) * (ℓ.natAbs.divisors.card : ℝ) := hcardR
    _ ≤ 2 * (P.natDegree : ℝ) * (Cd * (Kcoef ^ δ * (M : ℝ) ^ ε)) :=
      mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = C * (M : ℝ) ^ ε := by dsimp [C]; ring

private noncomputable def evalFiberFin (P : Polynomial ℤ) (A : Finset ℕ) (v : ℤ) : Finset ℕ :=
  A.filter fun a => P.eval (a : ℤ) = v

private theorem evalFiberFin_card_le (P : Polynomial ℤ) (A : Finset ℕ) (v : ℤ)
    (hdeg : 0 < P.natDegree) :
    (evalFiberFin P A v).card ≤ P.natDegree := by
  let f : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩
  have hcard : (evalFiberFin P A v).card = ((evalFiberFin P A v).map f).card :=
    (Finset.card_map f).symm
  have hsub : (evalFiberFin P A v).map f ⊆ (liftSupport A).filter fun z => P.eval z = v := by
    intro z hz
    rcases Finset.mem_map.mp hz with ⟨a, ha, rfl⟩
    exact Finset.mem_filter.mpr ⟨mem_liftSupport.mpr ⟨a, (Finset.mem_filter.mp ha).1, rfl⟩,
      (Finset.mem_filter.mp ha).2⟩
  rw [hcard]
  exact (Finset.card_le_card hsub).trans (GoldbachPolyDiff.evalFiber_card_le P (liftSupport A) v hdeg)

private theorem energy2_bound (P : Polynomial ℤ) (hdeg : 2 ≤ P.natDegree)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q =>
        P.eval (q.1.1 : ℤ) + P.eval (q.1.2 : ℤ) =
        P.eval (q.2.1 : ℤ) + P.eval (q.2.2 : ℤ))).card ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 := by
  obtain ⟨Cd, hCd, hdiff⟩ := diffPairs_eps_bound P hdeg ε hε
  let D : ℝ := (P.natDegree : ℝ)
  let C : ℝ := Cd + D ^ 2
  have hDpos : 0 < D := by dsimp [D]; exact_mod_cast (by omega : 0 < P.natDegree)
  have hCpos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hCpos, fun M hM A hA => ?_⟩
  have hM1 : 1 ≤ M := by omega
  have hMε : (1 : ℝ) ≤ (M : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hM1) hε.le
  let E := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q =>
    P.eval (q.1.1 : ℤ) + P.eval (q.1.2 : ℤ) = P.eval (q.2.1 : ℤ) + P.eval (q.2.2 : ℤ))
  let E_nz := E.filter fun q => P.eval (q.1.1 : ℤ) - P.eval (q.2.1 : ℤ) ≠ 0
  let E_z := E.filter fun q => P.eval (q.1.1 : ℤ) - P.eval (q.2.1 : ℤ) = 0
  have hsplit : E = E_nz ∪ E_z := by
    ext q; simp only [E_nz, E_z, Finset.mem_union, Finset.mem_filter]; tauto
  let Kcoef : ℝ := 6 * (1 + ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|)
  have hnz_le : (E_nz.card : ℝ) ≤ Cd * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 := by
    let Pnz := (A ×ˢ A).filter fun p => P.eval (p.1 : ℤ) - P.eval (p.2 : ℤ) ≠ 0
    let f : (ℕ × ℕ) × (ℕ × ℕ) → Σ _ : ℕ × ℕ, ℤ × ℤ :=
      fun q => ⟨(q.1.1, q.2.1), ((q.1.2 : ℤ), (q.2.2 : ℤ))⟩
    let B := Pnz.sigma fun p =>
      GoldbachPolyDiff.differencePairs P (liftSupport A) (P.eval (p.1 : ℤ) - P.eval (p.2 : ℤ))
    have hmaps : ∀ q ∈ E_nz, f q ∈ B := by
      intro q hq
      have hqE := (Finset.mem_filter.mp hq).1
      have hneq := (Finset.mem_filter.mp hq).2
      have hqP := (Finset.mem_filter.mp hqE).1
      have hsum := (Finset.mem_filter.mp hqE).2
      rcases Finset.mem_product.mp hqP with ⟨h1, h2⟩
      rcases Finset.mem_product.mp h1 with ⟨ha1, ha2⟩
      rcases Finset.mem_product.mp h2 with ⟨hb1, hb2⟩
      apply Finset.mem_sigma.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha1, hb1⟩, hneq⟩,
        Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_product.mpr
          ⟨mem_liftSupport.mpr ⟨q.1.2, ha2, rfl⟩, mem_liftSupport.mpr ⟨q.2.2, hb2, rfl⟩⟩
      · change P.eval (q.2.2 : ℤ) - P.eval (q.1.2 : ℤ) = P.eval (q.1.1 : ℤ) - P.eval (q.2.1 : ℤ)
        linarith
    have hinj : Set.InjOn f (↑E_nz : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
      intro q₁ _ q₂ _ h
      have hf : (q₁.1.1, q₁.2.1) = (q₂.1.1, q₂.2.1) := congrArg Sigma.fst h
      have hs : ((q₁.1.2 : ℤ), (q₁.2.2 : ℤ)) = ((q₂.1.2 : ℤ), (q₂.2.2 : ℤ)) :=
        eq_of_heq (Sigma.ext_iff.mp h).2
      obtain ⟨h11, h21⟩ := Prod.mk.inj hf
      have h12 : q₁.1.2 = q₂.1.2 := Int.ofNat.inj (congrArg Prod.fst hs)
      have h22 : q₁.2.2 = q₂.2.2 := Int.ofNat.inj (congrArg Prod.snd hs)
      exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)
    have hcard_le : E_nz.card ≤ B.card := Finset.card_le_card_of_injOn f hmaps hinj
    have hB : (B.card : ℝ) ≤ Cd * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 := by
      rw [Finset.card_sigma, Nat.cast_sum]
      calc
        ∑ p ∈ Pnz, ((GoldbachPolyDiff.differencePairs P (liftSupport A)
            (P.eval (p.1 : ℤ) - P.eval (p.2 : ℤ))).card : ℝ)
          ≤ ∑ _p ∈ Pnz, Cd * (M : ℝ) ^ ε := by
            apply Finset.sum_le_sum
            intro p hp
            have hpP := (Finset.mem_filter.mp hp).1
            have h0 := (Finset.mem_filter.mp hp).2
            have hp1 := (Finset.mem_product.mp hpP).1
            have hp2 := (Finset.mem_product.mp hpP).2
            let K1 := ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|
            have hK1_nn : 0 ≤ K1 := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
            have b1 := liftSupport_eval_le P M hM1 A hA (p.1 : ℤ) (mem_liftSupport.mpr ⟨p.1, hp1, rfl⟩)
            have b2 := liftSupport_eval_le P M hM1 A hA (p.2 : ℤ) (mem_liftSupport.mpr ⟨p.2, hp2, rfl⟩)
            have hbd : |((P.eval (p.1 : ℤ) - P.eval (p.2 : ℤ) : ℤ) : ℝ)| ≤ Kcoef * (M : ℝ) ^ P.natDegree := by
              rw [Int.cast_sub]
              have hsub := abs_sub ((P.eval (p.1 : ℤ) : ℤ) : ℝ) ((P.eval (p.2 : ℤ) : ℤ) : ℝ)
              have hM0 : 0 ≤ (M : ℝ) ^ P.natDegree := by positivity
              have h2K : 2 * K1 * (M : ℝ) ^ P.natDegree ≤ 6 * (1 + K1) * (M : ℝ) ^ P.natDegree := by
                nlinarith
              calc
                |((P.eval (p.1 : ℤ) : ℤ) : ℝ) - ((P.eval (p.2 : ℤ) : ℤ) : ℝ)|
                  ≤ |((P.eval (p.1 : ℤ) : ℤ) : ℝ)| + |((P.eval (p.2 : ℤ) : ℤ) : ℝ)| := hsub
                _ ≤ 2 * K1 * (M : ℝ) ^ P.natDegree := by linarith
                _ ≤ Kcoef * (M : ℝ) ^ P.natDegree := h2K
            exact hdiff M hM A hA (P.eval (p.1 : ℤ) - P.eval (p.2 : ℤ)) h0 hbd
        _ = (Pnz.card : ℝ) * (Cd * (M : ℝ) ^ ε) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((A ×ˢ A).card : ℝ) * (Cd * (M : ℝ) ^ ε) :=
            mul_le_mul_of_nonneg_right
              (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (by positivity)
        _ = Cd * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 := by
            rw [Finset.card_product, Nat.cast_mul]; ring
    exact (Nat.cast_le.mpr hcard_le).trans hB
  have hz_le : (E_z.card : ℝ) ≤ D ^ 2 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 := by
    let f : (ℕ × ℕ) × (ℕ × ℕ) → Σ _ : ℕ × ℕ, ℕ × ℕ :=
      fun q => ⟨(q.1.1, q.1.2), (q.2.1, q.2.2)⟩
    let B := (A ×ˢ A).sigma fun p =>
      (evalFiberFin P A (P.eval (p.1 : ℤ))) ×ˢ (evalFiberFin P A (P.eval (p.2 : ℤ)))
    have hmaps : ∀ q ∈ E_z, f q ∈ B := by
      intro q hq
      have hqE := (Finset.mem_filter.mp hq).1
      have heq1 := (Finset.mem_filter.mp hq).2
      have hqP := (Finset.mem_filter.mp hqE).1
      have hsum := (Finset.mem_filter.mp hqE).2
      rcases Finset.mem_product.mp hqP with ⟨h1, h2⟩
      rcases Finset.mem_product.mp h1 with ⟨ha1, ha2⟩
      rcases Finset.mem_product.mp h2 with ⟨hb1, hb2⟩
      have he1 : P.eval (q.2.1 : ℤ) = P.eval (q.1.1 : ℤ) := by linarith
      have he2 : P.eval (q.2.2 : ℤ) = P.eval (q.1.2 : ℤ) := by linarith
      exact Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨ha1, ha2⟩,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hb1, he1⟩, Finset.mem_filter.mpr ⟨hb2, he2⟩⟩⟩
    have hinj : Set.InjOn f (↑E_z : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
      intro q₁ _ q₂ _ h
      have hf := congrArg Sigma.fst h
      have hs : (q₁.2.1, q₁.2.2) = (q₂.2.1, q₂.2.2) := eq_of_heq (Sigma.ext_iff.mp h).2
      exact Prod.ext hf hs
    have hcard_le : E_z.card ≤ B.card := Finset.card_le_card_of_injOn f hmaps hinj
    have hB : (B.card : ℝ) ≤ D ^ 2 * (A.card : ℝ) ^ 2 := by
      rw [Finset.card_sigma, Nat.cast_sum]
      calc
        ∑ p ∈ A ×ˢ A, (((evalFiberFin P A (P.eval (p.1 : ℤ))) ×ˢ
            (evalFiberFin P A (P.eval (p.2 : ℤ)))).card : ℝ)
          ≤ ∑ _p ∈ A ×ˢ A, D ^ 2 := by
            apply Finset.sum_le_sum
            intro p _
            rw [Finset.card_product, Nat.cast_mul]
            have f1 : (evalFiberFin P A (P.eval (p.1 : ℤ))).card ≤ P.natDegree :=
              evalFiberFin_card_le P A _ (by omega)
            have f2 : (evalFiberFin P A (P.eval (p.2 : ℤ))).card ≤ P.natDegree :=
              evalFiberFin_card_le P A _ (by omega)
            have f1R : ((evalFiberFin P A (P.eval (p.1 : ℤ))).card : ℝ) ≤ (P.natDegree : ℝ) := by
              exact_mod_cast f1
            have f2R : ((evalFiberFin P A (P.eval (p.2 : ℤ))).card : ℝ) ≤ (P.natDegree : ℝ) := by
              exact_mod_cast f2
            change _ ≤ D at f1R f2R
            nlinarith
        _ = ((A ×ˢ A).card : ℝ) * D ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = D ^ 2 * (A.card : ℝ) ^ 2 := by rw [Finset.card_product, Nat.cast_mul]; ring
    have hmul := mul_le_mul_of_nonneg_left hMε (mul_nonneg (sq_nonneg D) (sq_nonneg (A.card : ℝ)))
    calc
      (E_z.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hcard_le
      _ ≤ D ^ 2 * (A.card : ℝ) ^ 2 := hB
      _ = D ^ 2 * (A.card : ℝ) ^ 2 * 1 := by ring
      _ ≤ D ^ 2 * (A.card : ℝ) ^ 2 * (M : ℝ) ^ ε := hmul
      _ = D ^ 2 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 := by ring
  have hE_union : (E.card : ℝ) ≤ (E_nz.card : ℝ) + (E_z.card : ℝ) := by
    rw [hsplit]; exact_mod_cast Finset.card_union_le E_nz E_z
  calc
    (E.card : ℝ) ≤ (E_nz.card : ℝ) + (E_z.card : ℝ) := hE_union
    _ ≤ Cd * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 + D ^ 2 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 :=
        (add_le_add hnz_le hz_le)
    _ = C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 := by dsimp [C]; ring

private def remOfPair (p : Fin 3 × Fin 3) : Fin 3 :=
  if p.1 ≠ 0 ∧ p.2 ≠ 0 then 0 else if p.1 ≠ 1 ∧ p.2 ≠ 1 then 1 else 2

private theorem sum_fin3_pair' (p : Fin 3 × Fin 3) (hp : p.1 ≠ p.2) (f : Fin 3 → ℤ) :
    ∑ j : Fin 3, f j = f p.1 + f p.2 + f (remOfPair p) := by
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp_all [remOfPair, Fin.sum_univ_three] <;> ring

private theorem tuple3_eq_of_pair' (p : Fin 3 × Fin 3) (hp : p.1 ≠ p.2) (u v : Fin 3 → ℕ)
    (h1 : u p.1 = v p.1) (h2 : u p.2 = v p.2) (h3 : u (remOfPair p) = v (remOfPair p)) : u = v := by
  funext x
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> fin_cases x <;> simp_all [remOfPair]

private theorem bounded_fiber_triple_bound (P : Polynomial ℤ) (hdeg : 3 ≤ P.natDegree)
    (ε : ℝ) (hε : 0 < ε) (B : ℕ) (hBpos : 0 < B)
    (R : ℕ × ℕ → ℕ × ℕ → Prop) [DecidableRel R]
    (hR : ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M, ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b₁ ∈ A,
      (A.filter fun b₂ => R (a₁, a₂) (b₁, b₂)).card ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let T := Fintype.piFinset fun _ : Fin 3 => A
      ((T.product T).filter (fun z =>
        (∑ j : Fin 3, P.eval (z.1 j : ℤ) = ∑ j : Fin 3, P.eval (z.2 j : ℤ)) ∧
        ∃ p₁ p₂ : Fin 3 × Fin 3, p₁.1 ≠ p₁.2 ∧ p₂.1 ≠ p₂.2 ∧
          R (z.1 p₁.1, z.1 p₁.2) (z.2 p₂.1, z.2 p₂.2))).card ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
  obtain ⟨Cd, hCd, hdiff⟩ := diffPairs_eps_bound P (by omega) ε hε
  obtain ⟨Ce, hCe, hene⟩ := energy2_bound P (by omega) ε hε
  let d : ℝ := (P.natDegree : ℝ)
  let C : ℝ := 81 * ((B : ℝ) * Cd + d * Ce)
  have hCpos : 0 < C := by
    dsimp [C, d]
    have : (0 : ℝ) < P.natDegree := by exact_mod_cast (by omega : 0 < P.natDegree)
    have : (0 : ℝ) < B := by exact_mod_cast hBpos
    positivity
  refine ⟨C, hCpos, fun M hM A hA => ?_⟩
  have hM2 : 2 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  let Kcoef : ℝ := 6 * (1 + ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|)
  let T := Fintype.piFinset fun _ : Fin 3 => A
  let S := (T.product T).filter (fun z =>
    (∑ j : Fin 3, P.eval (z.1 j : ℤ) = ∑ j : Fin 3, P.eval (z.2 j : ℤ)) ∧
    ∃ p₁ p₂ : Fin 3 × Fin 3, p₁.1 ≠ p₁.2 ∧ p₂.1 ≠ p₂.2 ∧
      R (z.1 p₁.1, z.1 p₁.2) (z.2 p₂.1, z.2 p₂.2))
  let pairs := ((Finset.univ : Finset (Fin 3 × Fin 3)) ×ˢ (Finset.univ : Finset (Fin 3 × Fin 3))).filter
    fun pp => pp.1.1 ≠ pp.1.2 ∧ pp.2.1 ≠ pp.2.2
  let slice (pp : (Fin 3 × Fin 3) × (Fin 3 × Fin 3)) :=
    S.filter fun z => R (z.1 pp.1.1, z.1 pp.1.2) (z.2 pp.2.1, z.2 pp.2.2)
  have hcov : S ⊆ pairs.biUnion slice := by
    intro z hz
    rcases (Finset.mem_filter.mp hz).2.2 with ⟨p₁, p₂, hp₁, hp₂, hr⟩
    exact Finset.mem_biUnion.mpr ⟨(p₁, p₂),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hp₁, hp₂⟩,
      Finset.mem_filter.mpr ⟨hz, hr⟩⟩
  have hcard_sum : (S.card : ℝ) ≤ ∑ pp ∈ pairs, ((slice pp).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hpairs_le : (pairs.card : ℝ) ≤ 81 := by
    have h1 : pairs.card ≤ ((Finset.univ : Finset (Fin 3 × Fin 3)) ×ˢ (Finset.univ : Finset (Fin 3 × Fin 3))).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : ((Finset.univ : Finset (Fin 3 × Fin 3)) ×ˢ (Finset.univ : Finset (Fin 3 × Fin 3))).card = 81 := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    exact_mod_cast h1.trans_eq h2
  have hene_m := hene M hM2 A hA
  have hslice_le : ∀ pp ∈ pairs, ((slice pp).card : ℝ) ≤ ((B : ℝ) * Cd + d * Ce) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
    intro pp hpp
    have hp₁ : pp.1.1 ≠ pp.1.2 := (Finset.mem_filter.mp hpp).2.1
    have hp₂ : pp.2.1 ≠ pp.2.2 := (Finset.mem_filter.mp hpp).2.2
    let rem₁ := remOfPair pp.1
    let rem₂ := remOfPair pp.2
    let diffD (z : (Fin 3 → ℕ) × (Fin 3 → ℕ)) : ℤ :=
      P.eval (z.1 pp.1.1 : ℤ) + P.eval (z.1 pp.1.2 : ℤ) -
      P.eval (z.2 pp.2.1 : ℤ) - P.eval (z.2 pp.2.2 : ℤ)
    let sl_nz := (slice pp).filter fun z => diffD z ≠ 0
    let sl_z := (slice pp).filter fun z => diffD z = 0
    have hsp : slice pp = sl_nz ∪ sl_z := by
      ext z; simp only [sl_nz, sl_z, Finset.mem_union, Finset.mem_filter]; tauto
    have hnz_bd : (sl_nz.card : ℝ) ≤ (B : ℝ) * Cd * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
      let A3 := A ×ˢ A ×ˢ A
      let Dval (t : ℕ × ℕ × ℕ) (b₂ : ℕ) : ℤ :=
        P.eval (t.1 : ℤ) + P.eval (t.2.1 : ℤ) - P.eval (t.2.2 : ℤ) - P.eval (b₂ : ℤ)
      let f : (Fin 3 → ℕ) × (Fin 3 → ℕ) → Σ _ : (ℕ × ℕ × ℕ) × ℕ, ℤ × ℤ :=
        fun z => ⟨((z.1 pp.1.1, z.1 pp.1.2, z.2 pp.2.1), z.2 pp.2.2),
          ((z.1 rem₁ : ℤ), (z.2 rem₂ : ℤ))⟩
      let Base := (A3 ×ˢ A).filter fun tb =>
        R (tb.1.1, tb.1.2.1) (tb.1.2.2, tb.2) ∧ Dval tb.1 tb.2 ≠ 0
      let Bset := Base.sigma fun tb =>
        GoldbachPolyDiff.differencePairs P (liftSupport A) (Dval tb.1 tb.2)
      have hmaps : ∀ z ∈ sl_nz, f z ∈ Bset := by
        intro z hz
        have hzSl := (Finset.mem_filter.mp hz).1
        have hnz := (Finset.mem_filter.mp hz).2
        have hzS := (Finset.mem_filter.mp hzSl).1
        have hRel := (Finset.mem_filter.mp hzSl).2
        have hzTT := (Finset.mem_filter.mp hzS).1
        have hPsum := (Finset.mem_filter.mp hzS).2.1
        have hxA : ∀ j, z.1 j ∈ A := fun j =>
          (Fintype.mem_piFinset.mp (Finset.mem_product.mp hzTT).1) j
        have hyA : ∀ j, z.2 j ∈ A := fun j =>
          (Fintype.mem_piFinset.mp (Finset.mem_product.mp hzTT).2) j
        have hs1 := sum_fin3_pair' pp.1 hp₁ (fun j => P.eval (z.1 j : ℤ))
        have hs2 := sum_fin3_pair' pp.2 hp₂ (fun j => P.eval (z.2 j : ℤ))
        have hd_eq : P.eval (z.2 rem₂ : ℤ) - P.eval (z.1 rem₁ : ℤ) =
            Dval (z.1 pp.1.1, z.1 pp.1.2, z.2 pp.2.1) (z.2 pp.2.2) := by
          dsimp [Dval]; linarith
        refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hxA _, Finset.mem_product.mpr ⟨hxA _, hyA _⟩⟩, hyA _⟩,
          hRel, hnz⟩, Finset.mem_filter.mpr ⟨?_, hd_eq⟩⟩
        exact Finset.mem_product.mpr
          ⟨mem_liftSupport.mpr ⟨z.1 rem₁, hxA _, rfl⟩, mem_liftSupport.mpr ⟨z.2 rem₂, hyA _, rfl⟩⟩
      have hinj : Set.InjOn f (↑sl_nz : Set ((Fin 3 → ℕ) × (Fin 3 → ℕ))) := by
        intro z₁ _ z₂ _ h
        have h1 : ((z₁.1 pp.1.1, z₁.1 pp.1.2, z₁.2 pp.2.1), z₁.2 pp.2.2) =
            ((z₂.1 pp.1.1, z₂.1 pp.1.2, z₂.2 pp.2.1), z₂.2 pp.2.2) := congrArg Sigma.fst h
        have h2 : ((z₁.1 rem₁ : ℤ), (z₁.2 rem₂ : ℤ)) = ((z₂.1 rem₁ : ℤ), (z₂.2 rem₂ : ℤ)) :=
          eq_of_heq (Sigma.ext_iff.mp h).2
        have hx1 : z₁.1 pp.1.1 = z₂.1 pp.1.1 := congrArg (fun u => u.1.1) h1
        have hx2 : z₁.1 pp.1.2 = z₂.1 pp.1.2 := congrArg (fun u => u.1.2.1) h1
        have hy1 : z₁.2 pp.2.1 = z₂.2 pp.2.1 := congrArg (fun u => u.1.2.2) h1
        have hy2 : z₁.2 pp.2.2 = z₂.2 pp.2.2 := congrArg Prod.snd h1
        have hxr : z₁.1 rem₁ = z₂.1 rem₁ := Int.ofNat.inj (congrArg Prod.fst h2)
        have hyr : z₁.2 rem₂ = z₂.2 rem₂ := Int.ofNat.inj (congrArg Prod.snd h2)
        exact Prod.ext
          (tuple3_eq_of_pair' pp.1 hp₁ z₁.1 z₂.1 hx1 hx2 hxr)
          (tuple3_eq_of_pair' pp.2 hp₂ z₁.2 z₂.2 hy1 hy2 hyr)
      have hcard_le : sl_nz.card ≤ Bset.card := Finset.card_le_card_of_injOn f hmaps hinj
      have hBset : (Bset.card : ℝ) ≤ (B : ℝ) * Cd * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
        rw [Finset.card_sigma, Nat.cast_sum]
        have h1 : ∑ tb ∈ Base, ((GoldbachPolyDiff.differencePairs P (liftSupport A) (Dval tb.1 tb.2)).card : ℝ) ≤
            (Base.card : ℝ) * (Cd * (M : ℝ) ^ ε) := by
          calc
            ∑ tb ∈ Base, ((GoldbachPolyDiff.differencePairs P (liftSupport A) (Dval tb.1 tb.2)).card : ℝ)
              ≤ ∑ _tb ∈ Base, Cd * (M : ℝ) ^ ε := by
                apply Finset.sum_le_sum
                intro tb htb
                have htb_flt := Finset.mem_filter.mp htb
                rcases Finset.mem_product.mp htb_flt.1 with ⟨htA, hb2⟩
                rcases Finset.mem_product.mp htA with ⟨ha1, htA'⟩
                rcases Finset.mem_product.mp htA' with ⟨ha2, hb1⟩
                have hnz : Dval tb.1 tb.2 ≠ 0 := htb_flt.2.2
                let K1 := ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|
                have hK1_nn : 0 ≤ K1 := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
                have b1 := liftSupport_eval_le P M hM1 A hA (tb.1.1 : ℤ) (mem_liftSupport.mpr ⟨tb.1.1, ha1, rfl⟩)
                have b2 := liftSupport_eval_le P M hM1 A hA (tb.1.2.1 : ℤ) (mem_liftSupport.mpr ⟨tb.1.2.1, ha2, rfl⟩)
                have b3 := liftSupport_eval_le P M hM1 A hA (tb.1.2.2 : ℤ) (mem_liftSupport.mpr ⟨tb.1.2.2, hb1, rfl⟩)
                have b4 := liftSupport_eval_le P M hM1 A hA (tb.2 : ℤ) (mem_liftSupport.mpr ⟨tb.2, hb2, rfl⟩)
                have hbd : |((Dval tb.1 tb.2 : ℤ) : ℝ)| ≤ Kcoef * (M : ℝ) ^ P.natDegree := by
                  dsimp [Dval]
                  rw [Int.cast_sub, Int.cast_sub, Int.cast_add]
                  set r1 : ℝ := ((P.eval (tb.1.1 : ℤ) : ℤ) : ℝ)
                  set r2 : ℝ := ((P.eval (tb.1.2.1 : ℤ) : ℤ) : ℝ)
                  set r3 : ℝ := ((P.eval (tb.1.2.2 : ℤ) : ℤ) : ℝ)
                  set r4 : ℝ := ((P.eval (tb.2 : ℤ) : ℤ) : ℝ)
                  have h123 : |r1 + r2 - r3 - r4| ≤ |r1 + r2 - r3| + |r4| := abs_sub _ _
                  have h12 : |r1 + r2 - r3| ≤ |r1 + r2| + |r3| := abs_sub _ _
                  have h1 : |r1 + r2| ≤ |r1| + |r2| := abs_add_le _ _
                  have hM0 : 0 ≤ (M : ℝ) ^ P.natDegree := by positivity
                  have h4K : 4 * K1 * (M : ℝ) ^ P.natDegree ≤ 6 * (1 + K1) * (M : ℝ) ^ P.natDegree := by
                    nlinarith
                  calc
                    |r1 + r2 - r3 - r4| ≤ |r1| + |r2| + |r3| + |r4| := by linarith
                    _ ≤ 4 * K1 * (M : ℝ) ^ P.natDegree := by linarith
                    _ ≤ Kcoef * (M : ℝ) ^ P.natDegree := h4K
                exact hdiff M hM2 A hA (Dval tb.1 tb.2) hnz hbd
            _ = (Base.card : ℝ) * (Cd * (M : ℝ) ^ ε) := by rw [Finset.sum_const, nsmul_eq_mul]
        have hBase : (Base.card : ℝ) ≤ (B : ℝ) * (A.card : ℝ) ^ 3 := by
          let BaseSig := A3.sigma fun t =>
            (A.filter fun b₂ => R (t.1, t.2.1) (t.2.2, b₂) ∧ Dval t b₂ ≠ 0)
          have hBase_le : Base.card ≤ BaseSig.card := by
            refine Finset.card_le_card_of_injOn (fun tb => ⟨tb.1, tb.2⟩) ?_ ?_
            · intro tb htb
              have hf := Finset.mem_filter.mp htb
              exact Finset.mem_sigma.mpr ⟨(Finset.mem_product.mp hf.1).1,
                Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hf.1).2, hf.2⟩⟩
            · intro tb₁ _ tb₂ _ h
              exact Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.ext_iff.mp h).2)
          have hSig : (BaseSig.card : ℝ) ≤ (B : ℝ) * (A.card : ℝ) ^ 3 := by
            dsimp [BaseSig]
            rw [Finset.card_sigma, Nat.cast_sum]
            calc
              ∑ t ∈ A3, ((A.filter fun b₂ => R (t.1, t.2.1) (t.2.2, b₂) ∧ Dval t b₂ ≠ 0).card : ℝ)
                ≤ ∑ _t ∈ A3, (B : ℝ) := by
                  apply Finset.sum_le_sum
                  intro t ht
                  rcases Finset.mem_product.mp ht with ⟨ha1, ht'⟩
                  rcases Finset.mem_product.mp ht' with ⟨ha2, hb1⟩
                  have hsub : (A.filter fun b₂ => R (t.1, t.2.1) (t.2.2, b₂) ∧ Dval t b₂ ≠ 0) ⊆
                      (A.filter fun b₂ => R (t.1, t.2.1) (t.2.2, b₂)) := by
                    intro x hx
                    have hx' := Finset.mem_filter.mp hx
                    exact Finset.mem_filter.mpr ⟨hx'.1, hx'.2.1⟩
                  exact_mod_cast (Finset.card_le_card hsub).trans (hR M hM A hA t.1 ha1 t.2.1 ha2 t.2.2 hb1)
              _ = (A3.card : ℝ) * (B : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ = (B : ℝ) * (A.card : ℝ) ^ 3 := by
                  dsimp [A3]; rw [Finset.card_product, Finset.card_product]; push_cast; ring
          exact (Nat.cast_le.mpr hBase_le).trans hSig
        calc
          ∑ tb ∈ Base, ((GoldbachPolyDiff.differencePairs P (liftSupport A) (Dval tb.1 tb.2)).card : ℝ)
            ≤ (Base.card : ℝ) * (Cd * (M : ℝ) ^ ε) := h1
          _ ≤ ((B : ℝ) * (A.card : ℝ) ^ 3) * (Cd * (M : ℝ) ^ ε) :=
              mul_le_mul_of_nonneg_right hBase (by positivity)
          _ = (B : ℝ) * Cd * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by ring
      exact (Nat.cast_le.mpr hcard_le).trans hBset
    have hz_bd : (sl_z.card : ℝ) ≤ d * Ce * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
      let E2 := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q =>
        P.eval (q.1.1 : ℤ) + P.eval (q.1.2 : ℤ) = P.eval (q.2.1 : ℤ) + P.eval (q.2.2 : ℤ))
      let fz : (Fin 3 → ℕ) × (Fin 3 → ℕ) → Σ _ : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ, ℕ :=
        fun z => ⟨(((z.1 pp.1.1, z.1 pp.1.2), (z.2 pp.2.1, z.2 pp.2.2)), z.1 rem₁), z.2 rem₂⟩
      let Bz := (E2 ×ˢ A).sigma fun qx => evalFiberFin P A (P.eval (qx.2 : ℤ))
      have hmaps : ∀ z ∈ sl_z, fz z ∈ Bz := by
        intro z hz
        have hzSl := (Finset.mem_filter.mp hz).1
        have hzEq0 := (Finset.mem_filter.mp hz).2
        have hzS := (Finset.mem_filter.mp hzSl).1
        have hzTT := (Finset.mem_filter.mp hzS).1
        have hPsum := (Finset.mem_filter.mp hzS).2.1
        have hxA : ∀ j, z.1 j ∈ A := fun j =>
          (Fintype.mem_piFinset.mp (Finset.mem_product.mp hzTT).1) j
        have hyA : ∀ j, z.2 j ∈ A := fun j =>
          (Fintype.mem_piFinset.mp (Finset.mem_product.mp hzTT).2) j
        have hs1 := sum_fin3_pair' pp.1 hp₁ (fun j => P.eval (z.1 j : ℤ))
        have hs2 := sum_fin3_pair' pp.2 hp₂ (fun j => P.eval (z.2 j : ℤ))
        have hD0 : P.eval (z.1 pp.1.1 : ℤ) + P.eval (z.1 pp.1.2 : ℤ) =
            P.eval (z.2 pp.2.1 : ℤ) + P.eval (z.2 pp.2.2 : ℤ) := by
          dsimp [diffD] at hzEq0; linarith
        have hrem : P.eval (z.2 rem₂ : ℤ) = P.eval (z.1 rem₁ : ℤ) := by linarith
        exact Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hxA _, hxA _⟩,
            Finset.mem_product.mpr ⟨hyA _, hyA _⟩⟩, hD0⟩, hxA _⟩,
          Finset.mem_filter.mpr ⟨hyA _, hrem⟩⟩
      have hinj : Set.InjOn fz (↑sl_z : Set ((Fin 3 → ℕ) × (Fin 3 → ℕ))) := by
        intro z₁ _ z₂ _ h
        have h1 : (((z₁.1 pp.1.1, z₁.1 pp.1.2), (z₁.2 pp.2.1, z₁.2 pp.2.2)), z₁.1 rem₁) =
            (((z₂.1 pp.1.1, z₂.1 pp.1.2), (z₂.2 pp.2.1, z₂.2 pp.2.2)), z₂.1 rem₁) := congrArg Sigma.fst h
        have h2 : z₁.2 rem₂ = z₂.2 rem₂ := eq_of_heq (Sigma.ext_iff.mp h).2
        have hx1 : z₁.1 pp.1.1 = z₂.1 pp.1.1 := congrArg (fun u => u.1.1.1) h1
        have hx2 : z₁.1 pp.1.2 = z₂.1 pp.1.2 := congrArg (fun u => u.1.1.2) h1
        have hy1 : z₁.2 pp.2.1 = z₂.2 pp.2.1 := congrArg (fun u => u.1.2.1) h1
        have hy2 : z₁.2 pp.2.2 = z₂.2 pp.2.2 := congrArg (fun u => u.1.2.2) h1
        have hxr : z₁.1 rem₁ = z₂.1 rem₁ := congrArg Prod.snd h1
        exact Prod.ext
          (tuple3_eq_of_pair' pp.1 hp₁ z₁.1 z₂.1 hx1 hx2 hxr)
          (tuple3_eq_of_pair' pp.2 hp₂ z₁.2 z₂.2 hy1 hy2 h2)
      have hcard_le : sl_z.card ≤ Bz.card := Finset.card_le_card_of_injOn fz hmaps hinj
      have hBz : (Bz.card : ℝ) ≤ d * Ce * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
        rw [Finset.card_sigma, Nat.cast_sum]
        calc
          ∑ qx ∈ E2 ×ˢ A, ((evalFiberFin P A (P.eval (qx.2 : ℤ))).card : ℝ)
            ≤ ∑ _qx ∈ E2 ×ˢ A, d := by
              apply Finset.sum_le_sum
              intro qx _
              have hle : ((evalFiberFin P A (P.eval (qx.2 : ℤ))).card : ℝ) ≤ (P.natDegree : ℝ) := by
                exact_mod_cast evalFiberFin_card_le P A _ (by omega)
              exact hle
          _ = ((E2 ×ˢ A).card : ℝ) * d := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = (E2.card : ℝ) * (A.card : ℝ) * d := by rw [Finset.card_product, Nat.cast_mul]
          _ ≤ (Ce * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2) * (A.card : ℝ) * d :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hene_m (Nat.cast_nonneg _))
                (by dsimp [d]; positivity)
          _ = d * Ce * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by ring
      exact (Nat.cast_le.mpr hcard_le).trans hBz
    have hsp_u : ((slice pp).card : ℝ) ≤ (sl_nz.card : ℝ) + (sl_z.card : ℝ) := by
      rw [hsp]; exact_mod_cast Finset.card_union_le sl_nz sl_z
    linarith
  calc
    (S.card : ℝ) ≤ ∑ pp ∈ pairs, ((slice pp).card : ℝ) := hcard_sum
    _ ≤ ∑ _pp ∈ pairs, ((B : ℝ) * Cd + d * Ce) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 :=
        Finset.sum_le_sum hslice_le
    _ = (pairs.card : ℝ) * (((B : ℝ) * Cd + d * Ce) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 81 * (((B : ℝ) * Cd + d * Ce) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_right hpairs_le (by positivity)
    _ = C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by dsimp [C]; ring


theorem triple_pair_match_bound :
  ∀ (x1 : Polynomial ℤ), (3 : ℕ) ≤ x1.natDegree → ∀ (x3 : ℝ), (0 : ℝ) < x3 →
    ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ), (2 : ℕ) ≤ x6 → ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,
      have x10 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (3 : ℕ)) => x8;
      let x11 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x11 : Fin (3 : ℕ) → ℕ) => ∑ x12 : Fin (3 : ℕ), Polynomial.eval (↑(x11 x12) : ℤ) x1;
      (↑{x12 ∈ x10.product x10 | x11 x12.1 = x11 x12.2 ∧ ∃ (x13 : Fin (3 : ℕ) × Fin (3 : ℕ)) (x14 : Fin (3 : ℕ) × Fin (3 : ℕ)), x13.1 ≠ x13.2 ∧ x14.1 ≠ x14.2 ∧ (x12.1 x13.1 + x12.1 x13.2 = x12.2 x14.1 + x12.2 x14.2 ∨ x12.1 x13.1 ^ (2 : ℕ) + x12.1 x13.2 ^ (2 : ℕ) = x12.2 x14.1 ^ (2 : ℕ) + x12.2 x14.2 ^ (2 : ℕ) ∨ x12.1 x13.1 * x12.1 x13.2 = x12.2 x14.1 * x12.2 x14.2 ∨ ((↑(x12.1 x13.1) : ℤ) - (↑(x12.1 x13.2) : ℤ)) ^ (2 : ℕ) = ((↑(x12.2 x14.1) : ℤ) - (↑(x12.2 x14.2) : ℤ)) ^ (2 : ℕ) ∨ Polynomial.eval (↑(x12.1 x13.1) : ℤ) x1 + Polynomial.eval (↑(x12.1 x13.2) : ℤ) x1 = Polynomial.eval (↑(x12.2 x14.1) : ℤ) x1 + Polynomial.eval (↑(x12.2 x14.2) : ℤ) x1)}.card : ℝ) ≤
        x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (3 : ℕ) := by
  intro P hdeg ε hε
  obtain ⟨C₁, hC₁, b1⟩ := GoldbachTriplePairProof.bounded_fiber_triple_bound P hdeg ε hε 1 (by decide)
    (fun a b => a.1 + a.2 = b.1 + b.2) (by
      intro M _ A _ a₁ _ a₂ _ b₁ _
      exact Finset.card_le_one.mpr fun x hx y hy => by
        have h1 := (Finset.mem_filter.mp hx).2
        have h2 := (Finset.mem_filter.mp hy).2
        omega)
  obtain ⟨C₂, hC₂, b2⟩ := GoldbachTriplePairProof.bounded_fiber_triple_bound P hdeg ε hε 1 (by decide)
    (fun a b => a.1 ^ 2 + a.2 ^ 2 = b.1 ^ 2 + b.2 ^ 2) (by
      intro M _ A _ a₁ _ a₂ _ b₁ _
      exact Finset.card_le_one.mpr fun x hx y hy => by
        have h1 : b₁ ^ 2 + x ^ 2 = a₁ ^ 2 + a₂ ^ 2 := (Finset.mem_filter.mp hx).2.symm
        have h2 : b₁ ^ 2 + y ^ 2 = a₁ ^ 2 + a₂ ^ 2 := (Finset.mem_filter.mp hy).2.symm
        have hxy : x ^ 2 = y ^ 2 := by omega
        nlinarith)
  obtain ⟨C₃, hC₃, b3⟩ := GoldbachTriplePairProof.bounded_fiber_triple_bound P hdeg ε hε 1 (by decide)
    (fun a b => a.1 * a.2 = b.1 * b.2) (by
      intro M _ A hA a₁ _ a₂ _ b₁ hb₁
      have hb₁_pos : 0 < b₁ := (Finset.mem_Icc.mp (hA hb₁)).1
      exact Finset.card_le_one.mpr fun x hx y hy => by
        have h1 : b₁ * x = a₁ * a₂ := (Finset.mem_filter.mp hx).2.symm
        have h2 : b₁ * y = a₁ * a₂ := (Finset.mem_filter.mp hy).2.symm
        exact Nat.eq_of_mul_eq_mul_left hb₁_pos (h1.trans h2.symm))
  obtain ⟨C₄, hC₄, b4⟩ := GoldbachTriplePairProof.bounded_fiber_triple_bound P hdeg ε hε 2 (by decide)
    (fun a b => ((a.1 : ℤ) - (a.2 : ℤ)) ^ 2 = ((b.1 : ℤ) - (b.2 : ℤ)) ^ 2) (by
      intro M _ A _ a₁ _ a₂ _ b₁ _
      let f : ℕ → ℤ := fun x => (x : ℤ)
      have hcard : (A.filter fun (b₂ : ℕ) => ((a₁ : ℤ) - (a₂ : ℤ)) ^ 2 = ((b₁ : ℤ) - (b₂ : ℤ)) ^ 2).card ≤
          ({(b₁ : ℤ) - ((a₁ : ℤ) - (a₂ : ℤ)), (b₁ : ℤ) + ((a₁ : ℤ) - (a₂ : ℤ))} : Finset ℤ).card := by
        refine Finset.card_le_card_of_injOn f (fun x hx => ?_) (fun x _ y _ h => Int.ofNat.inj h)
        have hsq := (Finset.mem_filter.mp hx).2
        have hfac : (((b₁ : ℤ) - (x : ℤ)) - ((a₁ : ℤ) - (a₂ : ℤ))) * (((b₁ : ℤ) - (x : ℤ)) + ((a₁ : ℤ) - (a₂ : ℤ))) = 0 := by
          linear_combination -hsq
        rcases mul_eq_zero.mp hfac with h | h
        · apply Finset.mem_insert.mpr; left; dsimp [f]; linarith
        · apply Finset.mem_insert.mpr; right; apply Finset.mem_singleton.mpr; dsimp [f]; linarith
      exact hcard.trans (Finset.card_le_two))
  obtain ⟨C₅, hC₅, b5⟩ := GoldbachTriplePairProof.bounded_fiber_triple_bound P hdeg ε hε P.natDegree (by omega)
    (fun a b => P.eval (a.1 : ℤ) + P.eval (a.2 : ℤ) = P.eval (b.1 : ℤ) + P.eval (b.2 : ℤ)) (by
      intro M _ A _ a₁ _ a₂ _ b₁ _
      have hsub : (A.filter fun (b₂ : ℕ) => P.eval (a₁ : ℤ) + P.eval (a₂ : ℤ) = P.eval (b₁ : ℤ) + P.eval (b₂ : ℤ)) ⊆
          GoldbachTriplePairProof.evalFiberFin P A (P.eval (a₁ : ℤ) + P.eval (a₂ : ℤ) - P.eval (b₁ : ℤ)) := by
        intro x hx
        have hx' := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hx'.1, by linarith⟩
      exact (Finset.card_le_card hsub).trans (GoldbachTriplePairProof.evalFiberFin_card_le P A _ (by omega)))
  refine ⟨C₁ + C₂ + C₃ + C₄ + C₅, by linarith, fun M hM A hA => ?_⟩
  let T := Fintype.piFinset fun _ : Fin 3 => A
  let w := fun t : Fin 3 → ℕ => ∑ j : Fin 3, P.eval (t j : ℤ)
  let S_all := (T.product T).filter (fun z =>
    w z.1 = w z.2 ∧ ∃ p₁ p₂ : Fin 3 × Fin 3, p₁.1 ≠ p₁.2 ∧ p₂.1 ≠ p₂.2 ∧
      (z.1 p₁.1 + z.1 p₁.2 = z.2 p₂.1 + z.2 p₂.2 ∨
       z.1 p₁.1 ^ 2 + z.1 p₁.2 ^ 2 = z.2 p₂.1 ^ 2 + z.2 p₂.2 ^ 2 ∨
       z.1 p₁.1 * z.1 p₁.2 = z.2 p₂.1 * z.2 p₂.2 ∨
       ((z.1 p₁.1 : ℤ) - z.1 p₁.2) ^ 2 = ((z.2 p₂.1 : ℤ) - z.2 p₂.2) ^ 2 ∨
       P.eval (z.1 p₁.1 : ℤ) + P.eval (z.1 p₁.2 : ℤ) = P.eval (z.2 p₂.1 : ℤ) + P.eval (z.2 p₂.2 : ℤ)))
  let S1 := (T.product T).filter (fun z =>
    w z.1 = w z.2 ∧ ∃ p₁ p₂ : Fin 3 × Fin 3, p₁.1 ≠ p₁.2 ∧ p₂.1 ≠ p₂.2 ∧ z.1 p₁.1 + z.1 p₁.2 = z.2 p₂.1 + z.2 p₂.2)
  let S2 := (T.product T).filter (fun z =>
    w z.1 = w z.2 ∧ ∃ p₁ p₂ : Fin 3 × Fin 3, p₁.1 ≠ p₁.2 ∧ p₂.1 ≠ p₂.2 ∧ z.1 p₁.1 ^ 2 + z.1 p₁.2 ^ 2 = z.2 p₂.1 ^ 2 + z.2 p₂.2 ^ 2)
  let S3 := (T.product T).filter (fun z =>
    w z.1 = w z.2 ∧ ∃ p₁ p₂ : Fin 3 × Fin 3, p₁.1 ≠ p₁.2 ∧ p₂.1 ≠ p₂.2 ∧ z.1 p₁.1 * z.1 p₁.2 = z.2 p₂.1 * z.2 p₂.2)
  let S4 := (T.product T).filter (fun z =>
    w z.1 = w z.2 ∧ ∃ p₁ p₂ : Fin 3 × Fin 3, p₁.1 ≠ p₁.2 ∧ p₂.1 ≠ p₂.2 ∧ ((z.1 p₁.1 : ℤ) - z.1 p₁.2) ^ 2 = ((z.2 p₂.1 : ℤ) - z.2 p₂.2) ^ 2)
  let S5 := (T.product T).filter (fun z =>
    w z.1 = w z.2 ∧ ∃ p₁ p₂ : Fin 3 × Fin 3, p₁.1 ≠ p₁.2 ∧ p₂.1 ≠ p₂.2 ∧ P.eval (z.1 p₁.1 : ℤ) + P.eval (z.1 p₁.2 : ℤ) = P.eval (z.2 p₂.1 : ℤ) + P.eval (z.2 p₂.2 : ℤ))
  have hsub : S_all ⊆ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 := by
    intro z hz
    obtain ⟨hzTT, hzw, p₁, p₂, hp₁, hp₂, hdisj⟩ := Finset.mem_filter.mp hz
    rcases hdisj with h | h | h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hzTT, hzw, p₁, p₂, hp₁, hp₂, h⟩))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hzTT, hzw, p₁, p₂, hp₁, hp₂, h⟩))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hzTT, hzw, p₁, p₂, hp₁, hp₂, h⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hzTT, hzw, p₁, p₂, hp₁, hp₂, h⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hzTT, hzw, p₁, p₂, hp₁, hp₂, h⟩)
  have hcard_le : (S_all.card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) + (S4.card : ℝ) + (S5.card : ℝ) := by
    have hnat : S_all.card ≤ S1.card + S2.card + S3.card + S4.card + S5.card := by
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have := (Finset.card_union_le (S1 ∪ S2 ∪ S3) S4)
      have := (Finset.card_union_le (S1 ∪ S2) S3)
      have := (Finset.card_union_le S1 S2)
      omega
    exact_mod_cast hnat
  have h1 := b1 M hM A hA
  have h2 := b2 M hM A hA
  have h3 := b3 M hM A hA
  have h4 := b4 M hM A hA
  have h5 := b5 M hM A hA
  change (S_all.card : ℝ) ≤ _
  linarith

end GoldbachTriplePairProof


theorem Conjectures.Cuts.Taskaeaa283e3e34589695c81ce9 :
  ∀ P : Polynomial ℤ, 3 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let w : (Fin 3 → ↥A) → ℤ := fun t => ∑ j : Fin 3, P.eval ((t j : ℕ) : ℤ)
      let U : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A)) := Finset.univ
      ((U.filter (fun z =>
        w z.1 = w z.2 ∧ (∀ i j : Fin 3, z.1 i ≠ z.2 j) ∧
        ((∑ j : Fin 3, (z.1 j : ℕ)) = (∑ j : Fin 3, (z.2 j : ℕ)) ∨
         ∃ p₁ p₂ : Fin 3 × Fin 3, p₁.1 ≠ p₁.2 ∧ p₂.1 ≠ p₂.2 ∧
           ((z.1 p₁.1 : ℕ) + (z.1 p₁.2 : ℕ) = (z.2 p₂.1 : ℕ) + (z.2 p₂.2 : ℕ) ∨
            (z.1 p₁.1 : ℕ) ^ 2 + (z.1 p₁.2 : ℕ) ^ 2 = (z.2 p₂.1 : ℕ) ^ 2 + (z.2 p₂.2 : ℕ) ^ 2 ∨
            (z.1 p₁.1 : ℕ) * (z.1 p₁.2 : ℕ) = (z.2 p₂.1 : ℕ) * (z.2 p₂.2 : ℕ) ∨
            (((z.1 p₁.1 : ℕ) : ℤ) - ((z.1 p₁.2 : ℕ) : ℤ)) ^ 2 = (((z.2 p₂.1 : ℕ) : ℤ) - ((z.2 p₂.2 : ℕ) : ℤ)) ^ 2 ∨
            P.eval ((z.1 p₁.1 : ℕ) : ℤ) + P.eval ((z.1 p₁.2 : ℕ) : ℤ) =
              P.eval ((z.2 p₂.1 : ℕ) : ℤ) + P.eval ((z.2 p₂.2 : ℕ) : ℤ))))).card : ℝ) ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
  intro P hdeg ε hε
  obtain ⟨C₁, hC₁, hsum⟩ := GoldbachHighDegTotalSum.triple_total_sum_bound P (by omega) ε hε
  obtain ⟨C₂, hC₂, hpair⟩ := GoldbachTriplePairProof.triple_pair_match_bound P hdeg ε hε
  refine ⟨C₁ + C₂, by linarith, fun M hM A hA => ?_⟩
  let w : (Fin 3 → ↥A) → ℤ := fun t => ∑ j : Fin 3, P.eval ((t j : ℕ) : ℤ)
  let U : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A)) := Finset.univ
  let S := U.filter (fun z =>
    w z.1 = w z.2 ∧ (∀ i j : Fin 3, z.1 i ≠ z.2 j) ∧
    ((∑ j : Fin 3, (z.1 j : ℕ)) = (∑ j : Fin 3, (z.2 j : ℕ)) ∨
     ∃ p₁ p₂ : Fin 3 × Fin 3, p₁.1 ≠ p₁.2 ∧ p₂.1 ≠ p₂.2 ∧
       ((z.1 p₁.1 : ℕ) + (z.1 p₁.2 : ℕ) = (z.2 p₂.1 : ℕ) + (z.2 p₂.2 : ℕ) ∨
        (z.1 p₁.1 : ℕ) ^ 2 + (z.1 p₁.2 : ℕ) ^ 2 = (z.2 p₂.1 : ℕ) ^ 2 + (z.2 p₂.2 : ℕ) ^ 2 ∨
        (z.1 p₁.1 : ℕ) * (z.1 p₁.2 : ℕ) = (z.2 p₂.1 : ℕ) * (z.2 p₂.2 : ℕ) ∨
        (((z.1 p₁.1 : ℕ) : ℤ) - ((z.1 p₁.2 : ℕ) : ℤ)) ^ 2 = (((z.2 p₂.1 : ℕ) : ℤ) - ((z.2 p₂.2 : ℕ) : ℤ)) ^ 2 ∨
        P.eval ((z.1 p₁.1 : ℕ) : ℤ) + P.eval ((z.1 p₁.2 : ℕ) : ℤ) =
          P.eval ((z.2 p₂.1 : ℕ) : ℤ) + P.eval ((z.2 p₂.2 : ℕ) : ℤ))))
  let S₁ := U.filter (fun z =>
    w z.1 = w z.2 ∧ (∀ i j : Fin 3, z.1 i ≠ z.2 j) ∧
    (∑ j : Fin 3, (z.1 j : ℕ)) = (∑ j : Fin 3, (z.2 j : ℕ)))
  let S₂ := U.filter (fun z =>
    w z.1 = w z.2 ∧
    ∃ p₁ p₂ : Fin 3 × Fin 3, p₁.1 ≠ p₁.2 ∧ p₂.1 ≠ p₂.2 ∧
      ((z.1 p₁.1 : ℕ) + (z.1 p₁.2 : ℕ) = (z.2 p₂.1 : ℕ) + (z.2 p₂.2 : ℕ) ∨
       (z.1 p₁.1 : ℕ) ^ 2 + (z.1 p₁.2 : ℕ) ^ 2 = (z.2 p₂.1 : ℕ) ^ 2 + (z.2 p₂.2 : ℕ) ^ 2 ∨
       (z.1 p₁.1 : ℕ) * (z.1 p₁.2 : ℕ) = (z.2 p₂.1 : ℕ) * (z.2 p₂.2 : ℕ) ∨
       (((z.1 p₁.1 : ℕ) : ℤ) - ((z.1 p₁.2 : ℕ) : ℤ)) ^ 2 = (((z.2 p₂.1 : ℕ) : ℤ) - ((z.2 p₂.2 : ℕ) : ℤ)) ^ 2 ∨
       P.eval ((z.1 p₁.1 : ℕ) : ℤ) + P.eval ((z.1 p₁.2 : ℕ) : ℤ) =
         P.eval ((z.2 p₂.1 : ℕ) : ℤ) + P.eval ((z.2 p₂.2 : ℕ) : ℤ)))
  have hsub : S ⊆ S₁ ∪ S₂ := by
    intro z hz
    obtain ⟨hzU, hzw, hdisj, hcond⟩ := Finset.mem_filter.mp hz
    rcases hcond with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzU, hzw, hdisj, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzU, hzw, h⟩)
  let emb : (Fin 3 → ↥A) × (Fin 3 → ↥A) → (Fin 3 → ℕ) × (Fin 3 → ℕ) :=
    fun z => (fun i => (z.1 i : ℕ), fun j => (z.2 j : ℕ))
  have hemb_inj : Set.InjOn emb (↑U : Set ((Fin 3 → ↥A) × (Fin 3 → ↥A))) := by
    intro z₁ _ z₂ _ h
    refine Prod.ext (funext fun i => Subtype.val_injective ?_) (funext fun i => Subtype.val_injective ?_)
    · exact congrFun (congrArg Prod.fst h) i
    · exact congrFun (congrArg Prod.snd h) i
  have hS1 : (S₁.card : ℝ) ≤ C₁ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
    let T := Fintype.piFinset fun _ : Fin 3 => A
    let Target1 := (T.product T).filter (fun z =>
      (∑ j : Fin 3, P.eval (z.1 j : ℤ) = ∑ j : Fin 3, P.eval (z.2 j : ℤ)) ∧
      (∑ j : Fin 3, z.1 j = ∑ j : Fin 3, z.2 j) ∧
      (∀ q : Fin 3 × Fin 3, z.1 q.1 ≠ z.2 q.2))
    have hcard : S₁.card ≤ Target1.card := by
      refine Finset.card_le_card_of_injOn emb (fun z hz => ?_) (hemb_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
      have hzf := Finset.mem_filter.mp hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => (z.1 i).2,
        Fintype.mem_piFinset.mpr fun j => (z.2 j).2⟩, hzf.2.1, hzf.2.2.2, fun q heq => hzf.2.2.1 q.1 q.2 (Subtype.val_injective heq)⟩
    exact (Nat.cast_le.mpr hcard).trans (hsum M hM A hA)
  have hS2 : (S₂.card : ℝ) ≤ C₂ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
    let T := Fintype.piFinset fun _ : Fin 3 => A
    let Target2 := (T.product T).filter (fun z =>
      (∑ j : Fin 3, P.eval (z.1 j : ℤ) = ∑ j : Fin 3, P.eval (z.2 j : ℤ)) ∧
      ∃ p₁ p₂ : Fin 3 × Fin 3, p₁.1 ≠ p₁.2 ∧ p₂.1 ≠ p₂.2 ∧
        (z.1 p₁.1 + z.1 p₁.2 = z.2 p₂.1 + z.2 p₂.2 ∨
         z.1 p₁.1 ^ 2 + z.1 p₁.2 ^ 2 = z.2 p₂.1 ^ 2 + z.2 p₂.2 ^ 2 ∨
         z.1 p₁.1 * z.1 p₁.2 = z.2 p₂.1 * z.2 p₂.2 ∨
         ((z.1 p₁.1 : ℤ) - (z.1 p₁.2 : ℤ)) ^ 2 = ((z.2 p₂.1 : ℤ) - (z.2 p₂.2 : ℤ)) ^ 2 ∨
         P.eval (z.1 p₁.1 : ℤ) + P.eval (z.1 p₁.2 : ℤ) = P.eval (z.2 p₂.1 : ℤ) + P.eval (z.2 p₂.2 : ℤ)))
    have hcard : S₂.card ≤ Target2.card := by
      refine Finset.card_le_card_of_injOn emb (fun z hz => ?_) (hemb_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
      have hzf := Finset.mem_filter.mp hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => (z.1 i).2,
        Fintype.mem_piFinset.mpr fun j => (z.2 j).2⟩, hzf.2.1, hzf.2.2⟩
    exact (Nat.cast_le.mpr hcard).trans (hpair M hM A hA)
  have hle : (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le S₁ S₂)
  change (S.card : ℝ) ≤ _
  linarith
