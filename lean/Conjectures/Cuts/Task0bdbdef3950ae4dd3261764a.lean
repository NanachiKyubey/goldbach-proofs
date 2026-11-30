import Mathlib

namespace Conjectures.Cuts.Task0bdbdef3950ae4dd3261764a_aux

open Finset Polynomial Classical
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

private def evalFiberFin (P : Polynomial ℤ) (A : Finset ℕ) (v : ℤ) : Finset ℕ :=
  A.filter fun a => P.eval (a : ℤ) = v

private theorem evalFiberFin_card_le (P : Polynomial ℤ) (A : Finset ℕ) (v : ℤ)
    (hdeg : 0 < P.natDegree) :
    (evalFiberFin P A v).card ≤ P.natDegree := by
  let f : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩
  have hcard : (evalFiberFin P A v).card = ((evalFiberFin P A v).map f).card :=
    (Finset.card_map f).symm
  let B := A.map f
  have hsub : (evalFiberFin P A v).map f ⊆ B.filter fun z => P.eval z = v := by
    intro z hz
    rcases Finset.mem_map.mp hz with ⟨a, ha, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨a, (Finset.mem_filter.mp ha).1, rfl⟩,
      (Finset.mem_filter.mp ha).2⟩
  let Q : Polynomial ℤ := P - Polynomial.C v
  have hQ0 : Q ≠ 0 := by
    intro he
    have : P = Polynomial.C v := sub_eq_zero.mp he
    rw [this, Polynomial.natDegree_C] at hdeg
    omega
  have hQdeg : Q.natDegree ≤ P.natDegree := (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have hroots : (B.filter fun z => P.eval z = v).card ≤ Q.natDegree := by
    have hsub' : B.filter (fun z => P.eval z = v) ⊆ Q.roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ0]
      simp [Q, (Finset.mem_filter.mp hz).2]
    calc
      (B.filter fun z => P.eval z = v).card ≤ Q.roots.toFinset.card := Finset.card_le_card hsub'
      _ ≤ Q.roots.card := Multiset.toFinset_card_le Q.roots
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
  exact (hcard ▸ (Finset.card_le_card hsub).trans hroots).trans hQdeg

private theorem eval_le_of_mem_Icc (P : Polynomial ℤ) (M : ℕ) (hM : 1 ≤ M)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 M) {a : ℕ} (ha : a ∈ A) :
    |((P.eval (a : ℤ) : ℤ) : ℝ)| ≤
      (∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|) * (M : ℝ) ^ P.natDegree := by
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

private theorem diff_pair_fibers_le (P : Polynomial ℤ) (hdeg : 2 ≤ P.natDegree)
    (M : ℕ) (A : Finset ℕ) (d : ℤ) (hd : d ≠ 0) :
    ((A ×ˢ A).filter (fun p => P.eval (p.2 : ℤ) - P.eval (p.1 : ℤ) = d)).card ≤
      2 * P.natDegree * d.natAbs.divisors.card := by
  let S := (A ×ˢ A).filter (fun p => P.eval (p.2 : ℤ) - P.eval (p.1 : ℤ) = d)
  let B := (signedDivisors d).sigma fun ℓ =>
    A.filter (fun w : ℕ => (differencePolynomial P ℓ d).eval (w : ℤ) = 0)
  have hmaps : ∀ p ∈ S, (⟨(p.2 : ℤ) - (p.1 : ℤ), p.1⟩ : Σ _ : ℤ, ℕ) ∈ B := by
    intro p hp
    have hpA := (Finset.mem_filter.mp hp).1
    have hpeq := (Finset.mem_filter.mp hp).2
    have h1 := (Finset.mem_product.mp hpA).1
    have hdvd : (p.2 : ℤ) - (p.1 : ℤ) ∣ d := by
      rw [← hpeq]
      exact Polynomial.sub_dvd_eval_sub (p.2 : ℤ) (p.1 : ℤ) P
    refine Finset.mem_sigma.mpr ⟨signedDivisors_mem hd hdvd, Finset.mem_filter.mpr ⟨h1, ?_⟩⟩
    rw [differencePolynomial_eval]
    have hadd : (p.1 : ℤ) + ((p.2 : ℤ) - (p.1 : ℤ)) = (p.2 : ℤ) := by ring
    rw [hadd, hpeq, sub_self]
  have hinj : Set.InjOn (fun p : ℕ × ℕ => (⟨(p.2 : ℤ) - (p.1 : ℤ), p.1⟩ : Σ _ : ℤ, ℕ))
      (↑S : Set (ℕ × ℕ)) := by
    intro p₁ _ p₂ _ h
    have hf : (p₁.2 : ℤ) - (p₁.1 : ℤ) = (p₂.2 : ℤ) - (p₂.1 : ℤ) := congrArg Sigma.fst h
    have hs : p₁.1 = p₂.1 := eq_of_heq (Sigma.ext_iff.mp h).2
    have hp2 : p₁.2 = p₂.2 := by omega
    exact Prod.ext hs hp2
  have hle : S.card ≤ B.card := Finset.card_le_card_of_injOn _ hmaps hinj
  have hB : B.card ≤ 2 * P.natDegree * d.natAbs.divisors.card := by
    rw [Finset.card_sigma]
    have hsum : ∑ ℓ ∈ signedDivisors d,
        (A.filter (fun w : ℕ => (differencePolynomial P ℓ d).eval (w : ℤ) = 0)).card ≤
        ∑ _ℓ ∈ signedDivisors d, P.natDegree := by
      apply Finset.sum_le_sum
      intro ℓ hℓ
      have hℓ0 := signedDivisors_ne_zero hℓ
      have hQ0 := differencePolynomial_ne_zero P ℓ d hdeg hℓ0
      let Q := differencePolynomial P ℓ d
      let emb : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩
      have hc : (A.filter (fun w : ℕ => Q.eval (w : ℤ) = 0)).card =
          ((A.filter (fun w : ℕ => Q.eval (w : ℤ) = 0)).map emb).card := (Finset.card_map emb).symm
      have hsub : (A.filter (fun w : ℕ => Q.eval (w : ℤ) = 0)).map emb ⊆ Q.roots.toFinset := by
        intro z hz
        rcases Finset.mem_map.mp hz with ⟨w, hw, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ0]
        exact (Finset.mem_filter.mp hw).2
      calc
        (A.filter (fun w : ℕ => Q.eval (w : ℤ) = 0)).card
          = ((A.filter (fun w : ℕ => Q.eval (w : ℤ) = 0)).map emb).card := hc
        _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ Q.roots.card := Multiset.toFinset_card_le Q.roots
        _ ≤ Q.natDegree := Polynomial.card_roots' Q
        _ ≤ P.natDegree := differencePolynomial_natDegree_le P ℓ d
    calc
      ∑ ℓ ∈ signedDivisors d, (A.filter (fun w : ℕ => (differencePolynomial P ℓ d).eval (w : ℤ) = 0)).card
        ≤ ∑ _ℓ ∈ signedDivisors d, P.natDegree := hsum
      _ = (signedDivisors d).card * P.natDegree := by simp [sum_const]
      _ ≤ 2 * d.natAbs.divisors.card * P.natDegree :=
          Nat.mul_le_mul_right P.natDegree (signedDivisors_card d)
      _ = 2 * P.natDegree * d.natAbs.divisors.card := by ring
  exact hle.trans hB

theorem q5_weight_bound (P : Polynomial ℤ) (hdeg : 2 ≤ P.natDegree)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M, ∀ t : ℤ,
      |((t : ℤ) : ℝ)| ≤ (5 * (1 + ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|)) * (M : ℝ) ^ P.natDegree →
      let T5 := Fintype.piFinset fun _ : Fin 5 => A
      (T5.filter (fun z =>
        P.eval (z 1 : ℤ) + P.eval (z 2 : ℤ) + P.eval (z 3 : ℤ) + P.eval (z 4 : ℤ) - P.eval (z 0 : ℤ) = t)).card ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
  let Kcoef : ℝ := 10 * (1 + ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|)
  let δ : ℝ := ε / (P.natDegree : ℝ)
  have hDpos : 0 < P.natDegree := by omega
  have hDR : 0 < (P.natDegree : ℝ) := by exact_mod_cast hDpos
  have hδ : 0 < δ := div_pos hε hDR
  obtain ⟨Cd, hCd, hdiv⟩ := divisor_bound hδ
  have hKpos : 1 ≤ Kcoef := by
    dsimp [Kcoef]
    have : 0 ≤ ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  let C : ℝ := 2 * (P.natDegree : ℝ) * Cd * Kcoef ^ δ + (P.natDegree : ℝ) ^ 2
  refine ⟨C, by positivity, fun M hM A hA t ht => ?_⟩
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hMε : (1 : ℝ) ≤ (M : ℝ) ^ ε := Real.one_le_rpow hM1 hε.le
  let T5 := Fintype.piFinset fun _ : Fin 5 => A
  let S := T5.filter (fun z =>
    P.eval (z 1 : ℤ) + P.eval (z 2 : ℤ) + P.eval (z 3 : ℤ) + P.eval (z 4 : ℤ) - P.eval (z 0 : ℤ) = t)
  let diffOf (u : ℕ × ℕ × ℕ) : ℤ :=
    t - P.eval (u.1 : ℤ) - P.eval (u.2.1 : ℤ) - P.eval (u.2.2 : ℤ)
  let S_nz := S.filter (fun z => diffOf (z 1, z 2, z 3) ≠ 0)
  let S_z := S.filter (fun z => diffOf (z 1, z 2, z 3) = 0)
  have hsplit : S = S_nz ∪ S_z := by
    ext z; simp only [S_nz, S_z, Finset.mem_union, Finset.mem_filter]; tauto
  have hnz_bd : (S_nz.card : ℝ) ≤ (2 * (P.natDegree : ℝ) * Cd * Kcoef ^ δ) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
    let A3 := A ×ˢ A ×ˢ A
    let A3nz := A3.filter (fun u => diffOf u ≠ 0)
    let f : (Fin 5 → ℕ) → Σ _ : ℕ × ℕ × ℕ, ℕ × ℕ :=
      fun z => ⟨(z 1, z 2, z 3), (z 0, z 4)⟩
    let B := A3nz.sigma fun u =>
      (A ×ˢ A).filter (fun p => P.eval (p.2 : ℤ) - P.eval (p.1 : ℤ) = diffOf u)
    have hmaps : ∀ z ∈ S_nz, f z ∈ B := by
      intro z hz
      have hzS := (Finset.mem_filter.mp hz).1
      have hnz := (Finset.mem_filter.mp hz).2
      have hzT := (Finset.mem_filter.mp hzS).1
      have hzeq := (Finset.mem_filter.mp hzS).2
      have hmem (k : Fin 5) : z k ∈ A := Fintype.mem_piFinset.mp hzT k
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hmem 1, Finset.mem_product.mpr ⟨hmem 2, hmem 3⟩⟩, hnz⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem 0, hmem 4⟩, ?_⟩⟩
      dsimp [diffOf]; linarith
    have hinj : Set.InjOn f (↑S_nz : Set (Fin 5 → ℕ)) := by
      intro z₁ _ z₂ _ h
      have h1 := congrArg Sigma.fst h
      have h2 : (z₁ 0, z₁ 4) = (z₂ 0, z₂ 4) := eq_of_heq (Sigma.ext_iff.mp h).2
      funext k
      fin_cases k
      · exact congrArg Prod.fst h2
      · exact congrArg (fun u => u.1) h1
      · exact congrArg (fun u => u.2.1) h1
      · exact congrArg (fun u => u.2.2) h1
      · exact congrArg Prod.snd h2
    have hle : S_nz.card ≤ B.card := Finset.card_le_card_of_injOn f hmaps hinj
    have hB : (B.card : ℝ) ≤ (2 * (P.natDegree : ℝ) * Cd * Kcoef ^ δ) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
      rw [Finset.card_sigma, Nat.cast_sum]
      calc
        ∑ u ∈ A3nz, (((A ×ˢ A).filter (fun p => P.eval (p.2 : ℤ) - P.eval (p.1 : ℤ) = diffOf u)).card : ℝ)
          ≤ ∑ _u ∈ A3nz, (2 * (P.natDegree : ℝ) * Cd * Kcoef ^ δ) * (M : ℝ) ^ ε := by
            apply Finset.sum_le_sum
            intro u hu
            have huA3 := (Finset.mem_filter.mp hu).1
            have hunz := (Finset.mem_filter.mp hu).2
            rcases Finset.mem_product.mp huA3 with ⟨hu1, hu23⟩
            rcases Finset.mem_product.mp hu23 with ⟨hu2, hu3⟩
            have hc := diff_pair_fibers_le P hdeg M A (diffOf u) hunz
            have hcR : (((A ×ˢ A).filter (fun p => P.eval (p.2 : ℤ) - P.eval (p.1 : ℤ) = diffOf u)).card : ℝ) ≤
                2 * (P.natDegree : ℝ) * ((diffOf u).natAbs.divisors.card : ℝ) := by exact_mod_cast hc
            let K1 := ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|
            have hK1_nn : 0 ≤ K1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
            have b1 := eval_le_of_mem_Icc P M (by omega) A hA hu1
            have b2 := eval_le_of_mem_Icc P M (by omega) A hA hu2
            have b3 := eval_le_of_mem_Icc P M (by omega) A hA hu3
            have hbd : |((diffOf u : ℤ) : ℝ)| ≤ Kcoef * (M : ℝ) ^ P.natDegree := by
              dsimp [diffOf]
              rw [Int.cast_sub, Int.cast_sub, Int.cast_sub]
              set rt : ℝ := (t : ℝ)
              set r1 : ℝ := ((P.eval (u.1 : ℤ) : ℤ) : ℝ)
              set r2 : ℝ := ((P.eval (u.2.1 : ℤ) : ℤ) : ℝ)
              set r3 : ℝ := ((P.eval (u.2.2 : ℤ) : ℤ) : ℝ)
              have hb1 : |r1| ≤ K1 * (M : ℝ) ^ P.natDegree := b1
              have hb2 : |r2| ≤ K1 * (M : ℝ) ^ P.natDegree := b2
              have hb3 : |r3| ≤ K1 * (M : ℝ) ^ P.natDegree := b3
              have hht : |rt| ≤ 5 * (1 + K1) * (M : ℝ) ^ P.natDegree := ht
              have h1234 : |rt - r1 - r2 - r3| ≤ |rt - r1 - r2| + |r3| := abs_sub _ _
              have h123 : |rt - r1 - r2| ≤ |rt - r1| + |r2| := abs_sub _ _
              have h12 : |rt - r1| ≤ |rt| + |r1| := abs_sub _ _
              have hM0 : 0 ≤ (M : ℝ) ^ P.natDegree := by positivity
              have h8K : (5 * (1 + K1) + 3 * K1) * (M : ℝ) ^ P.natDegree ≤ Kcoef * (M : ℝ) ^ P.natDegree := by
                dsimp [Kcoef, K1]
                nlinarith
              linarith
            have hpos : 0 < (diffOf u).natAbs := Int.natAbs_pos.mpr hunz
            have hdb := hdiv (diffOf u).natAbs hpos
            have hnatR : ((diffOf u).natAbs : ℝ) = |((diffOf u : ℤ) : ℝ)| := by
              rw [← Int.cast_abs, ← Int.natCast_natAbs _]; rfl
            rw [hnatR] at hdb
            have hexp := Real.rpow_le_rpow (abs_nonneg _) hbd hδ.le
            have hpowM : ((M : ℝ) ^ P.natDegree) ^ δ = (M : ℝ) ^ ε := by
              rw [← Real.rpow_natCast_mul (by positivity)]
              congr 1; dsimp [δ]; field_simp
            calc
              (((A ×ˢ A).filter (fun p => P.eval (p.2 : ℤ) - P.eval (p.1 : ℤ) = diffOf u)).card : ℝ)
                ≤ 2 * (P.natDegree : ℝ) * ((diffOf u).natAbs.divisors.card : ℝ) := hcR
              _ ≤ 2 * (P.natDegree : ℝ) * (Cd * (Kcoef * (M : ℝ) ^ P.natDegree) ^ δ) := by
                  refine mul_le_mul_of_nonneg_left (hdb.trans (mul_le_mul_of_nonneg_left hexp hCd.le)) (by positivity)
              _ = 2 * (P.natDegree : ℝ) * Cd * (Kcoef ^ δ * ((M : ℝ) ^ P.natDegree) ^ δ) := by
                  rw [Real.mul_rpow (by positivity) (by positivity)]; ring
              _ = (2 * (P.natDegree : ℝ) * Cd * Kcoef ^ δ) * (M : ℝ) ^ ε := by rw [hpowM]; ring
        _ = (A3nz.card : ℝ) * ((2 * (P.natDegree : ℝ) * Cd * Kcoef ^ δ) * (M : ℝ) ^ ε) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (A3.card : ℝ) * ((2 * (P.natDegree : ℝ) * Cd * Kcoef ^ δ) * (M : ℝ) ^ ε) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (by positivity)
        _ = (2 * (P.natDegree : ℝ) * Cd * Kcoef ^ δ) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
            dsimp [A3]; rw [Finset.card_product, Finset.card_product]; push_cast; ring
    exact (Nat.cast_le.mpr hle).trans hB
  have hz_bd : (S_z.card : ℝ) ≤ (P.natDegree : ℝ) ^ 2 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
    let A3 := A ×ˢ A ×ˢ A
    let f : (Fin 5 → ℕ) → Σ _ : ℕ × ℕ × ℕ, ℕ × ℕ :=
      fun z => ⟨(z 1, z 2, z 0), (z 3, z 4)⟩
    let B := A3.sigma fun u =>
      (evalFiberFin P A (t - P.eval (u.1 : ℤ) - P.eval (u.2.1 : ℤ))) ×ˢ
      (evalFiberFin P A (P.eval (u.2.2 : ℤ)))
    have hmaps : ∀ z ∈ S_z, f z ∈ B := by
      intro z hz
      have hzS := (Finset.mem_filter.mp hz).1
      have h0 := (Finset.mem_filter.mp hz).2
      have hzT := (Finset.mem_filter.mp hzS).1
      have hzeq := (Finset.mem_filter.mp hzS).2
      have hmem (k : Fin 5) : z k ∈ A := Fintype.mem_piFinset.mp hzT k
      refine Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨hmem 1, Finset.mem_product.mpr ⟨hmem 2, hmem 0⟩⟩,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hmem 3, ?_⟩, Finset.mem_filter.mpr ⟨hmem 4, ?_⟩⟩⟩
      · dsimp [diffOf] at h0; linarith
      · dsimp [diffOf] at h0; linarith
    have hinj : Set.InjOn f (↑S_z : Set (Fin 5 → ℕ)) := by
      intro z₁ _ z₂ _ h
      have h1 := congrArg Sigma.fst h
      have h2 : (z₁ 3, z₁ 4) = (z₂ 3, z₂ 4) := eq_of_heq (Sigma.ext_iff.mp h).2
      funext k
      fin_cases k
      · exact congrArg (fun u => u.2.2) h1
      · exact congrArg (fun u => u.1) h1
      · exact congrArg (fun u => u.2.1) h1
      · exact congrArg Prod.fst h2
      · exact congrArg Prod.snd h2
    have hle : S_z.card ≤ B.card := Finset.card_le_card_of_injOn f hmaps hinj
    have hB : (B.card : ℝ) ≤ (P.natDegree : ℝ) ^ 2 * (A.card : ℝ) ^ 3 := by
      rw [Finset.card_sigma, Nat.cast_sum]
      calc
        ∑ u ∈ A3, (((evalFiberFin P A (t - P.eval (u.1 : ℤ) - P.eval (u.2.1 : ℤ)) ×ˢ
            evalFiberFin P A (P.eval (u.2.2 : ℤ))).card : ℝ))
          ≤ ∑ _u ∈ A3, (P.natDegree : ℝ) ^ 2 := by
            apply Finset.sum_le_sum
            intro u _
            rw [Finset.card_product, Nat.cast_mul]
            have f1 : ((evalFiberFin P A (t - P.eval (u.1 : ℤ) - P.eval (u.2.1 : ℤ))).card : ℝ) ≤ P.natDegree := by
              exact_mod_cast evalFiberFin_card_le P A _ hDpos
            have f2 : ((evalFiberFin P A (P.eval (u.2.2 : ℤ))).card : ℝ) ≤ P.natDegree := by
              exact_mod_cast evalFiberFin_card_le P A _ hDpos
            nlinarith
        _ = (A3.card : ℝ) * (P.natDegree : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (P.natDegree : ℝ) ^ 2 * (A.card : ℝ) ^ 3 := by
            dsimp [A3]; rw [Finset.card_product, Finset.card_product]; push_cast; ring
    have hmul := mul_le_mul_of_nonneg_left hMε
      (mul_nonneg (sq_nonneg (P.natDegree : ℝ)) (pow_nonneg (Nat.cast_nonneg A.card) 3))
    calc
      (S_z.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hle
      _ ≤ (P.natDegree : ℝ) ^ 2 * (A.card : ℝ) ^ 3 := hB
      _ = (P.natDegree : ℝ) ^ 2 * (A.card : ℝ) ^ 3 * 1 := by ring
      _ ≤ (P.natDegree : ℝ) ^ 2 * (A.card : ℝ) ^ 3 * (M : ℝ) ^ ε := hmul
      _ = (P.natDegree : ℝ) ^ 2 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by ring
  have hS_union : (S.card : ℝ) ≤ (S_nz.card : ℝ) + (S_z.card : ℝ) := by
    rw [hsplit]; exact_mod_cast Finset.card_union_le S_nz S_z
  calc
    (S.card : ℝ) ≤ (S_nz.card : ℝ) + (S_z.card : ℝ) := hS_union
    _ ≤ (2 * (P.natDegree : ℝ) * Cd * Kcoef ^ δ) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 +
        (P.natDegree : ℝ) ^ 2 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := (add_le_add hnz_bd hz_bd)
    _ = C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by dsimp [C]; ring

theorem triple_poly_target_mass_bound (P : Polynomial ℤ) (hdeg : 2 ≤ P.natDegree)
    (ε : ℝ) (hε : 0 < ε) (CH : ℝ) (hCH : 0 ≤ CH) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M, ∀ h : ℤ,
      |(h : ℝ)| ≤ CH * (M : ℝ) ^ P.natDegree →
      let T3 := Fintype.piFinset fun _ : Fin 3 => A
      (T3.filter (fun u : Fin 3 → ℕ =>
        ∃ m : ℤ, P.eval (u 0 : ℤ) + P.eval (u 1 : ℤ) + P.eval (u 2 : ℤ) = P.eval m + h)).card ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 := by
  let Kcoef : ℝ := 4 * (1 + CH + ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|)
  let δ : ℝ := ε / (P.natDegree : ℝ)
  have hDpos : 0 < P.natDegree := by omega
  have hDR : 0 < (P.natDegree : ℝ) := by exact_mod_cast hDpos
  have hδ : 0 < δ := div_pos hε hDR
  obtain ⟨Cd, hCd, hdiv⟩ := divisor_bound hδ
  have hKpos : 1 ≤ Kcoef := by
    dsimp [Kcoef]
    have : 0 ≤ ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  let C : ℝ := 2 * (P.natDegree : ℝ) * Cd * Kcoef ^ δ + (P.natDegree : ℝ)
  refine ⟨C, by positivity, fun M hM A hA h hh => ?_⟩
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hMε : (1 : ℝ) ≤ (M : ℝ) ^ ε := Real.one_le_rpow hM1 hε.le
  let T3 := Fintype.piFinset fun _ : Fin 3 => A
  let R := T3.filter (fun u : Fin 3 → ℕ =>
    ∃ m : ℤ, P.eval (u 0 : ℤ) + P.eval (u 1 : ℤ) + P.eval (u 2 : ℤ) = P.eval m + h)
  let dVal (p : ℕ × ℕ) : ℤ := P.eval (p.1 : ℤ) + P.eval (p.2 : ℤ) - h
  let R_nz := R.filter (fun u => dVal (u 0, u 1) ≠ 0)
  let R_z := R.filter (fun u => dVal (u 0, u 1) = 0)
  have hsplit : R = R_nz ∪ R_z := by
    ext u; simp only [R_nz, R_z, Finset.mem_union, Finset.mem_filter]; tauto
  have hnz_bd : (R_nz.card : ℝ) ≤ (2 * (P.natDegree : ℝ) * Cd * Kcoef ^ δ) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 := by
    let A2 := A ×ˢ A
    let A2nz := A2.filter (fun p => dVal p ≠ 0)
    let f : (Fin 3 → ℕ) → Σ _ : ℕ × ℕ, ℕ := fun u => ⟨(u 0, u 1), u 2⟩
    let Fiber (p : ℕ × ℕ) : Finset ℕ :=
      (signedDivisors (dVal p)).biUnion fun ℓ =>
        A.filter (fun w : ℕ => (differencePolynomial P ℓ (dVal p)).eval (w : ℤ) = 0)
    let B := A2nz.sigma Fiber
    have hmaps : ∀ u ∈ R_nz, f u ∈ B := by
      intro u hu
      have huR := (Finset.mem_filter.mp hu).1
      have hnz := (Finset.mem_filter.mp hu).2
      have huT := (Finset.mem_filter.mp huR).1
      obtain ⟨m, hm⟩ := (Finset.mem_filter.mp huR).2
      have hmem (k : Fin 3) : u k ∈ A := Fintype.mem_piFinset.mp huT k
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem 0, hmem 1⟩, hnz⟩, ?_⟩
      have hd_eq : P.eval m - P.eval (u 2 : ℤ) = dVal (u 0, u 1) := by dsimp [dVal]; linarith
      have hdvd : m - (u 2 : ℤ) ∣ dVal (u 0, u 1) := by
        rw [← hd_eq]
        exact Polynomial.sub_dvd_eval_sub m (u 2 : ℤ) P
      refine Finset.mem_biUnion.mpr ⟨m - (u 2 : ℤ), signedDivisors_mem hnz hdvd,
        Finset.mem_filter.mpr ⟨hmem 2, ?_⟩⟩
      rw [differencePolynomial_eval]
      have hadd : (u 2 : ℤ) + (m - (u 2 : ℤ)) = m := by ring
      rw [hadd, hd_eq, sub_self]
    have hinj : Set.InjOn f (↑R_nz : Set (Fin 3 → ℕ)) := by
      intro u₁ _ u₂ _ h
      have h1 := congrArg Sigma.fst h
      have h2 : u₁ 2 = u₂ 2 := eq_of_heq (Sigma.ext_iff.mp h).2
      funext k
      fin_cases k
      · exact congrArg Prod.fst h1
      · exact congrArg Prod.snd h1
      · exact h2
    have hle : R_nz.card ≤ B.card := Finset.card_le_card_of_injOn f hmaps hinj
    have hB : (B.card : ℝ) ≤ (2 * (P.natDegree : ℝ) * Cd * Kcoef ^ δ) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 := by
      rw [Finset.card_sigma, Nat.cast_sum]
      calc
        ∑ p ∈ A2nz, ((Fiber p).card : ℝ)
          ≤ ∑ _p ∈ A2nz, (2 * (P.natDegree : ℝ) * Cd * Kcoef ^ δ) * (M : ℝ) ^ ε := by
            apply Finset.sum_le_sum
            intro p hp
            have hpA2 := (Finset.mem_filter.mp hp).1
            have hpnz := (Finset.mem_filter.mp hp).2
            rcases Finset.mem_product.mp hpA2 with ⟨hp1, hp2⟩
            have hfib : (Fiber p).card ≤ 2 * P.natDegree * (dVal p).natAbs.divisors.card := by
              dsimp [Fiber]
              refine Finset.card_biUnion_le.trans ?_
              have hsum : ∑ ℓ ∈ signedDivisors (dVal p),
                  (A.filter (fun w : ℕ => (differencePolynomial P ℓ (dVal p)).eval (w : ℤ) = 0)).card ≤
                  ∑ _ℓ ∈ signedDivisors (dVal p), P.natDegree := by
                apply Finset.sum_le_sum
                intro ℓ hℓ
                have hQ0 := differencePolynomial_ne_zero P ℓ (dVal p) hdeg (signedDivisors_ne_zero hℓ)
                let Q := differencePolynomial P ℓ (dVal p)
                let emb : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩
                have hc : (A.filter (fun w : ℕ => Q.eval (w : ℤ) = 0)).card =
                    ((A.filter (fun w : ℕ => Q.eval (w : ℤ) = 0)).map emb).card := (Finset.card_map emb).symm
                have hsub : (A.filter (fun w : ℕ => Q.eval (w : ℤ) = 0)).map emb ⊆ Q.roots.toFinset := by
                  intro z hz
                  rcases Finset.mem_map.mp hz with ⟨w, hw, rfl⟩
                  rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ0]
                  exact (Finset.mem_filter.mp hw).2
                calc
                  (A.filter (fun w : ℕ => Q.eval (w : ℤ) = 0)).card
                    = ((A.filter (fun w : ℕ => Q.eval (w : ℤ) = 0)).map emb).card := hc
                  _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
                  _ ≤ Q.roots.card := Multiset.toFinset_card_le Q.roots
                  _ ≤ Q.natDegree := Polynomial.card_roots' Q
                  _ ≤ P.natDegree := differencePolynomial_natDegree_le P ℓ (dVal p)
              calc
                ∑ ℓ ∈ signedDivisors (dVal p),
                    (A.filter (fun w : ℕ => (differencePolynomial P ℓ (dVal p)).eval (w : ℤ) = 0)).card
                  ≤ ∑ _ℓ ∈ signedDivisors (dVal p), P.natDegree := hsum
                _ = (signedDivisors (dVal p)).card * P.natDegree := by simp [sum_const]
                _ ≤ 2 * (dVal p).natAbs.divisors.card * P.natDegree :=
                    Nat.mul_le_mul_right P.natDegree (signedDivisors_card (dVal p))
                _ = 2 * P.natDegree * (dVal p).natAbs.divisors.card := by ring
            have hfibR : ((Fiber p).card : ℝ) ≤ 2 * (P.natDegree : ℝ) * ((dVal p).natAbs.divisors.card : ℝ) := by
              exact_mod_cast hfib
            let K1 := ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|
            have hK1_nn : 0 ≤ K1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
            have b1 := eval_le_of_mem_Icc P M (by omega) A hA hp1
            have b2 := eval_le_of_mem_Icc P M (by omega) A hA hp2
            have hbd : |((dVal p : ℤ) : ℝ)| ≤ Kcoef * (M : ℝ) ^ P.natDegree := by
              dsimp [dVal]
              rw [Int.cast_sub, Int.cast_add]
              set r1 : ℝ := ((P.eval (p.1 : ℤ) : ℤ) : ℝ)
              set r2 : ℝ := ((P.eval (p.2 : ℤ) : ℤ) : ℝ)
              set rh : ℝ := (h : ℝ)
              have hb1 : |r1| ≤ K1 * (M : ℝ) ^ P.natDegree := b1
              have hb2 : |r2| ≤ K1 * (M : ℝ) ^ P.natDegree := b2
              have h123 : |r1 + r2 - rh| ≤ |r1 + r2| + |rh| := abs_sub _ _
              have h12 : |r1 + r2| ≤ |r1| + |r2| := abs_add_le _ _
              have hM0 : 0 ≤ (M : ℝ) ^ P.natDegree := by positivity
              have h4K : (CH + 2 * K1) * (M : ℝ) ^ P.natDegree ≤ Kcoef * (M : ℝ) ^ P.natDegree := by
                dsimp [Kcoef, K1]; nlinarith
              linarith
            have hpos : 0 < (dVal p).natAbs := Int.natAbs_pos.mpr hpnz
            have hdb := hdiv (dVal p).natAbs hpos
            have hnatR : ((dVal p).natAbs : ℝ) = |((dVal p : ℤ) : ℝ)| := by
              rw [← Int.cast_abs, ← Int.natCast_natAbs _]; rfl
            rw [hnatR] at hdb
            have hexp := Real.rpow_le_rpow (abs_nonneg _) hbd hδ.le
            have hpowM : ((M : ℝ) ^ P.natDegree) ^ δ = (M : ℝ) ^ ε := by
              rw [← Real.rpow_natCast_mul (by positivity)]
              congr 1; dsimp [δ]; field_simp
            calc
              ((Fiber p).card : ℝ) ≤ 2 * (P.natDegree : ℝ) * ((dVal p).natAbs.divisors.card : ℝ) := hfibR
              _ ≤ 2 * (P.natDegree : ℝ) * (Cd * (Kcoef * (M : ℝ) ^ P.natDegree) ^ δ) := by
                  refine mul_le_mul_of_nonneg_left (hdb.trans (mul_le_mul_of_nonneg_left hexp hCd.le)) (by positivity)
              _ = 2 * (P.natDegree : ℝ) * Cd * (Kcoef ^ δ * ((M : ℝ) ^ P.natDegree) ^ δ) := by
                  rw [Real.mul_rpow (by positivity) (by positivity)]; ring
              _ = (2 * (P.natDegree : ℝ) * Cd * Kcoef ^ δ) * (M : ℝ) ^ ε := by rw [hpowM]; ring
        _ = (A2nz.card : ℝ) * ((2 * (P.natDegree : ℝ) * Cd * Kcoef ^ δ) * (M : ℝ) ^ ε) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (A2.card : ℝ) * ((2 * (P.natDegree : ℝ) * Cd * Kcoef ^ δ) * (M : ℝ) ^ ε) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (by positivity)
        _ = (2 * (P.natDegree : ℝ) * Cd * Kcoef ^ δ) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 := by
            dsimp [A2]; rw [Finset.card_product]; push_cast; ring
    exact (Nat.cast_le.mpr hle).trans hB
  have hz_bd : (R_z.card : ℝ) ≤ (P.natDegree : ℝ) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 := by
    let f : (Fin 3 → ℕ) → Σ _ : ℕ × ℕ, ℕ := fun u => ⟨(u 0, u 2), u 1⟩
    let B := (A ×ˢ A).sigma fun p => evalFiberFin P A (h - P.eval (p.1 : ℤ))
    have hmaps : ∀ u ∈ R_z, f u ∈ B := by
      intro u hu
      have huR := (Finset.mem_filter.mp hu).1
      have h0 := (Finset.mem_filter.mp hu).2
      have huT := (Finset.mem_filter.mp huR).1
      have hmem (k : Fin 3) : u k ∈ A := Fintype.mem_piFinset.mp huT k
      refine Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨hmem 0, hmem 2⟩,
        Finset.mem_filter.mpr ⟨hmem 1, ?_⟩⟩
      dsimp [dVal] at h0; linarith
    have hinj : Set.InjOn f (↑R_z : Set (Fin 3 → ℕ)) := by
      intro u₁ _ u₂ _ h
      have h1 := congrArg Sigma.fst h
      have h2 : u₁ 1 = u₂ 1 := eq_of_heq (Sigma.ext_iff.mp h).2
      funext k
      fin_cases k
      · exact congrArg Prod.fst h1
      · exact h2
      · exact congrArg Prod.snd h1
    have hle : R_z.card ≤ B.card := Finset.card_le_card_of_injOn f hmaps hinj
    have hB : (B.card : ℝ) ≤ (P.natDegree : ℝ) * (A.card : ℝ) ^ 2 := by
      rw [Finset.card_sigma, Nat.cast_sum]
      calc
        ∑ p ∈ A ×ˢ A, ((evalFiberFin P A (h - P.eval (p.1 : ℤ))).card : ℝ)
          ≤ ∑ _p ∈ A ×ˢ A, (P.natDegree : ℝ) := by
            apply Finset.sum_le_sum
            intro p _
            exact_mod_cast evalFiberFin_card_le P A _ hDpos
        _ = ((A ×ˢ A).card : ℝ) * (P.natDegree : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (P.natDegree : ℝ) * (A.card : ℝ) ^ 2 := by rw [Finset.card_product]; push_cast; ring
    have hmul := mul_le_mul_of_nonneg_left hMε
      (mul_nonneg (Nat.cast_nonneg P.natDegree) (pow_nonneg (Nat.cast_nonneg A.card) 2))
    calc
      (R_z.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hle
      _ ≤ (P.natDegree : ℝ) * (A.card : ℝ) ^ 2 := hB
      _ = (P.natDegree : ℝ) * (A.card : ℝ) ^ 2 * 1 := by ring
      _ ≤ (P.natDegree : ℝ) * (A.card : ℝ) ^ 2 * (M : ℝ) ^ ε := hmul
      _ = (P.natDegree : ℝ) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 := by ring
  have hR_union : (R.card : ℝ) ≤ (R_nz.card : ℝ) + (R_z.card : ℝ) := by
    rw [hsplit]; exact_mod_cast Finset.card_union_le R_nz R_z
  calc
    (R.card : ℝ) ≤ (R_nz.card : ℝ) + (R_z.card : ℝ) := hR_union
    _ ≤ (2 * (P.natDegree : ℝ) * Cd * Kcoef ^ δ) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 +
        (P.natDegree : ℝ) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 := (add_le_add hnz_bd hz_bd)
    _ = C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 := by dsimp [C]; ring

theorem cubic_eighth_polynomial_target_bound (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (ε : ℝ) (hε : 0 < ε) (CH : ℝ) (hCH : 0 ≤ CH) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M, ∀ H : Finset ℤ,
      (∀ h ∈ H, |(h : ℝ)| ≤ CH * (M : ℝ) ^ 3) →
      let T4 := Fintype.piFinset fun _ : Fin 4 => A
      ((T4.product T4).filter (fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) =>
        (∑ j : Fin 4, P.eval (z.1 j : ℤ) = ∑ j : Fin 4, P.eval (z.2 j : ℤ)) ∧
        (∃ h ∈ H, ∃ m : ℤ,
          P.eval (z.1 0 : ℤ) + P.eval (z.1 1 : ℤ) + P.eval (z.1 2 : ℤ) = P.eval m + h))).card ≤
        C * (H.card : ℝ) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨Cq, hCq, hq5⟩ := q5_weight_bound P (by omega) (ε / 2) hε2
  obtain ⟨Cr, hCr, hr3⟩ := triple_poly_target_mass_bound P (by omega) (ε / 2) hε2 CH hCH
  refine ⟨Cq * Cr, mul_pos hCq hCr, fun M hM A hA H hH => ?_⟩
  let T4 := Fintype.piFinset fun _ : Fin 4 => A
  let T3 := Fintype.piFinset fun _ : Fin 3 => A
  let T5 := Fintype.piFinset fun _ : Fin 5 => A
  let S := (T4.product T4).filter (fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) =>
    (∑ j : Fin 4, P.eval (z.1 j : ℤ) = ∑ j : Fin 4, P.eval (z.2 j : ℤ)) ∧
    (∃ h ∈ H, ∃ m : ℤ,
      P.eval (z.1 0 : ℤ) + P.eval (z.1 1 : ℤ) + P.eval (z.1 2 : ℤ) = P.eval m + h))
  let Rall := T3.filter (fun u : Fin 3 → ℕ =>
    ∃ h ∈ H, ∃ m : ℤ, P.eval (u 0 : ℤ) + P.eval (u 1 : ℤ) + P.eval (u 2 : ℤ) = P.eval m + h)
  let tOf (u : Fin 3 → ℕ) : ℤ := P.eval (u 0 : ℤ) + P.eval (u 1 : ℤ) + P.eval (u 2 : ℤ)
  let f : (Fin 4 → ℕ) × (Fin 4 → ℕ) → Σ _ : Fin 3 → ℕ, Fin 5 → ℕ :=
    fun z => ⟨fun r => z.1 ⟨r.val, by omega⟩, fun k => match k with
      | 0 => z.1 3 | 1 => z.2 0 | 2 => z.2 1 | 3 => z.2 2 | 4 => z.2 3⟩
  let B := Rall.sigma fun u =>
    T5.filter (fun v =>
      P.eval (v 1 : ℤ) + P.eval (v 2 : ℤ) + P.eval (v 3 : ℤ) + P.eval (v 4 : ℤ) - P.eval (v 0 : ℤ) = tOf u)
  have hmaps : ∀ z ∈ S, f z ∈ B := by
    intro z hz
    have hzT := (Finset.mem_filter.mp hz).1
    have hP := (Finset.mem_filter.mp hz).2.1
    have hex := (Finset.mem_filter.mp hz).2.2
    have hxA (j : Fin 4) : z.1 j ∈ A := Fintype.mem_piFinset.mp (Finset.mem_product.mp hzT).1 j
    have hyA (j : Fin 4) : z.2 j ∈ A := Fintype.mem_piFinset.mp (Finset.mem_product.mp hzT).2 j
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r => hxA _, hex⟩,
      Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k => ?_, ?_⟩⟩
    · dsimp [f]
      fin_cases k
      · exact hxA 3
      · exact hyA 0
      · exact hyA 1
      · exact hyA 2
      · exact hyA 3
    · simp only [Fin.sum_univ_four] at hP
      dsimp [f, tOf]
      linarith
  have hinj : Set.InjOn f (↑S : Set ((Fin 4 → ℕ) × (Fin 4 → ℕ))) := by
    intro z₁ _ z₂ _ h
    have h1 : (fun r : Fin 3 => z₁.1 ⟨r.val, by omega⟩) = (fun r : Fin 3 => z₂.1 ⟨r.val, by omega⟩) :=
      congrArg Sigma.fst h
    have h2 : (fun k : Fin 5 => match k with
        | 0 => z₁.1 3 | 1 => z₁.2 0 | 2 => z₁.2 1 | 3 => z₁.2 2 | 4 => z₁.2 3) =
        (fun k : Fin 5 => match k with
        | 0 => z₂.1 3 | 1 => z₂.2 0 | 2 => z₂.2 1 | 3 => z₂.2 2 | 4 => z₂.2 3) :=
      eq_of_heq (Sigma.ext_iff.mp h).2
    have hu : z₁.1 = z₂.1 := by
      funext j
      fin_cases j
      · exact congrFun h1 0
      · exact congrFun h1 1
      · exact congrFun h1 2
      · exact congrFun h2 0
    have hv : z₁.2 = z₂.2 := by
      funext j
      fin_cases j
      · exact congrFun h2 1
      · exact congrFun h2 2
      · exact congrFun h2 3
      · exact congrFun h2 4
    exact Prod.ext hu hv
  have hle : S.card ≤ B.card := Finset.card_le_card_of_injOn f hmaps hinj
  have hRall_card : (Rall.card : ℝ) ≤ Cr * (H.card : ℝ) * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 2 := by
    let R_h (h : ℤ) := T3.filter (fun u : Fin 3 → ℕ =>
      ∃ m : ℤ, P.eval (u 0 : ℤ) + P.eval (u 1 : ℤ) + P.eval (u 2 : ℤ) = P.eval m + h)
    have hcov : Rall ⊆ H.biUnion R_h := by
      intro u hu
      obtain ⟨huT, h, hh, hm⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_filter.mpr ⟨huT, hm⟩⟩
    calc
      (Rall.card : ℝ) ≤ ∑ h ∈ H, ((R_h h).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      _ ≤ ∑ _h ∈ H, Cr * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro h hh
        have hhh := hH h hh
        rw [← hdeg] at hhh
        exact hr3 M hM A hA h hhh
      _ = (H.card : ℝ) * (Cr * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ = Cr * (H.card : ℝ) * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 2 := by ring
  have hB : (B.card : ℝ) ≤ Cq * Cr * (H.card : ℝ) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
    rw [Finset.card_sigma, Nat.cast_sum]
    calc
      ∑ u ∈ Rall, ((T5.filter (fun v =>
          P.eval (v 1 : ℤ) + P.eval (v 2 : ℤ) + P.eval (v 3 : ℤ) + P.eval (v 4 : ℤ) - P.eval (v 0 : ℤ) = tOf u)).card : ℝ)
        ≤ ∑ _u ∈ Rall, Cq * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 3 := by
          apply Finset.sum_le_sum
          intro u hu
          have huT := (Finset.mem_filter.mp hu).1
          have hm (k : Fin 3) : u k ∈ A := Fintype.mem_piFinset.mp huT k
          have ht_bd : |((tOf u : ℤ) : ℝ)| ≤
              (5 * (1 + ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|)) * (M : ℝ) ^ P.natDegree := by
            dsimp [tOf]
            rw [Int.cast_add, Int.cast_add]
            have b0 := eval_le_of_mem_Icc P M (by omega) A hA (hm 0)
            have b1 := eval_le_of_mem_Icc P M (by omega) A hA (hm 1)
            have b2 := eval_le_of_mem_Icc P M (by omega) A hA (hm 2)
            set r0 : ℝ := ((P.eval (u 0 : ℤ) : ℤ) : ℝ)
            set r1 : ℝ := ((P.eval (u 1 : ℤ) : ℤ) : ℝ)
            set r2 : ℝ := ((P.eval (u 2 : ℤ) : ℤ) : ℝ)
            let K1 := ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|
            have hK1 : 0 ≤ K1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
            have hb0 : |r0| ≤ K1 * (M : ℝ) ^ P.natDegree := b0
            have hb1 : |r1| ≤ K1 * (M : ℝ) ^ P.natDegree := b1
            have hb2 : |r2| ≤ K1 * (M : ℝ) ^ P.natDegree := b2
            have h12 : |r0 + r1 + r2| ≤ |r0 + r1| + |r2| := abs_add_le _ _
            have h1 : |r0 + r1| ≤ |r0| + |r1| := abs_add_le _ _
            have hM0 : 0 ≤ (M : ℝ) ^ P.natDegree := by positivity
            change |r0 + r1 + r2| ≤ 5 * (1 + K1) * (M : ℝ) ^ P.natDegree
            have h5K : 3 * K1 * (M : ℝ) ^ P.natDegree ≤ 5 * (1 + K1) * (M : ℝ) ^ P.natDegree := by
              nlinarith
            linarith
          exact hq5 M hM A hA (tOf u) ht_bd
      _ = (Rall.card : ℝ) * (Cq * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Cr * (H.card : ℝ) * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 2) *
            (Cq * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_right hRall_card (by positivity)
      _ = Cq * Cr * (H.card : ℝ) * ((M : ℝ) ^ (ε / 2) * (M : ℝ) ^ (ε / 2)) * (A.card : ℝ) ^ 5 := by ring
      _ = Cq * Cr * (H.card : ℝ) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
          rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < M)), add_halves]
  exact (Nat.cast_le.mpr hle).trans hB

end Conjectures.Cuts.Task0bdbdef3950ae4dd3261764a_aux

theorem Conjectures.Cuts.Task0bdbdef3950ae4dd3261764a : (∀ (x1 : Polynomial ℤ), x1.natDegree = (3 : ℕ) → ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ), (2 : ℕ) ≤ x6 → ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6, (↑x6 : ℝ) ^ (x3 / (3 : ℝ)) < (↑x8.card : ℝ) → (↑{x11 ∈ {x11 ∈ {x11 ∈ {x11 ∈ (Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x8).product (Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x8) | ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.1 x12) : ℤ) x1 = ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.2 x12) : ℤ) x1 ∧ ∀ (x12 : Fin (4 : ℕ) × Fin (4 : ℕ)), x11.1 x12.1 ≠ x11.2 x12.2} | ∀ (x12 x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 ≠ x12.2 → x13.1 ≠ x13.2 → x11.1 x12.1 + x11.1 x12.2 ≠ x11.2 x13.1 + x11.2 x13.2 ∧ x11.1 x12.1 ^ (2 : ℕ) + x11.1 x12.2 ^ (2 : ℕ) ≠ x11.2 x13.1 ^ (2 : ℕ) + x11.2 x13.2 ^ (2 : ℕ)} | (Finset.image x11.1 Finset.univ ∪ Finset.image x11.2 Finset.univ).card = (8 : ℕ) ∧ ∑ x12 : Fin (4 : ℕ), x11.1 x12 ≠ ∑ x12 : Fin (4 : ℕ), x11.2 x12} | (0 : ℕ) < {x12 ∈ Finset.Icc (1 : ℤ) (Int.ofNat x6) | Polynomial.eval x12 x1 = Polynomial.eval (↑(x11.1 (0 : Fin (4 : ℕ))) : ℤ) x1 + Polynomial.eval (↑(x11.1 (1 : Fin (4 : ℕ))) : ℤ) x1 + Polynomial.eval (↑(x11.1 (2 : Fin (4 : ℕ))) : ℤ) x1}.card}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (5 : ℕ)) := by
  intro P hdeg ε hε
  obtain ⟨C, hCpos, hbound⟩ :=
    Conjectures.Cuts.Task0bdbdef3950ae4dd3261764a_aux.cubic_eighth_polynomial_target_bound
      P hdeg ε hε 0 (le_refl 0)
  refine ⟨C, hCpos, fun M hM A hA _hBig => ?_⟩
  have h0 := hbound M hM A hA ({0} : Finset ℤ) (fun h hh => by
    simp only [Finset.mem_singleton] at hh
    subst hh
    simp)
  dsimp only at h0
  simp only [Finset.card_singleton, Nat.cast_one, mul_one] at h0
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card (fun z hz => ?_))) h0
  have hz4 := (Finset.mem_filter.mp hz).1
  have hcnt := (Finset.mem_filter.mp hz).2
  have hz3 := (Finset.mem_filter.mp hz4).1
  have hz2 := (Finset.mem_filter.mp hz3).1
  have hz1 := (Finset.mem_filter.mp hz2).1
  have heq : ∑ j : Fin 4, Polynomial.eval (↑(z.1 j) : ℤ) P =
      ∑ j : Fin 4, Polynomial.eval (↑(z.2 j) : ℤ) P :=
    (Finset.mem_filter.mp hz2).2.1
  obtain ⟨m, hm⟩ := Finset.card_pos.mp hcnt
  have hm_eq : Polynomial.eval m P =
      Polynomial.eval (↑(z.1 0) : ℤ) P + Polynomial.eval (↑(z.1 1) : ℤ) P +
        Polynomial.eval (↑(z.1 2) : ℤ) P :=
    (Finset.mem_filter.mp hm).2
  classical
  refine Finset.mem_filter.mpr ⟨hz1, heq, 0, Finset.mem_singleton_self 0, m, ?_⟩
  linarith
