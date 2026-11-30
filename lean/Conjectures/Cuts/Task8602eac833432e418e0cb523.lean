import Mathlib

namespace Conjectures.Cuts.Task8602eac833432e418e0cb523_aux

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

theorem signedDivisors_ne_zero {u h : ℤ} (hh : h ∈ signedDivisors u) : h ≠ 0 := by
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

def evalFiberFin (P : Polynomial ℤ) (A : Finset ℕ) (v : ℤ) : Finset ℕ :=
  A.filter fun a => P.eval (a : ℤ) = v

theorem evalFiberFin_card_le (P : Polynomial ℤ) (A : Finset ℕ) (v : ℤ)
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

theorem diff_pair_fibers_le (P : Polynomial ℤ) (hdeg : 2 ≤ P.natDegree)
    (A : Finset ℕ) (d : ℤ) (hd : d ≠ 0) :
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

private theorem cubic_eval_eq (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (x : ℤ) :
    P.eval x = P.coeff 3 * x ^ 3 + P.coeff 2 * x ^ 2 + P.coeff 1 * x + P.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range, hdeg]
  simp [Finset.sum_range_succ]
  ring

private theorem cubic_second_diff_id (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (x0 y0 x2 y2 : ℤ) (hh : x0 - y0 = x2 - y2) :
    (P.eval x0 - P.eval y0) - (P.eval x2 - P.eval y2) =
      (x0 - y0) * (y0 - y2) * (3 * P.coeff 3 * (x0 + y2) + 2 * P.coeff 2) := by
  rw [cubic_eval_eq P hdeg x0, cubic_eval_eq P hdeg y0,
    cubic_eval_eq P hdeg x2, cubic_eval_eq P hdeg y2]
  have hx0 : x0 = y0 + (x0 - y0) := by ring
  have hx2 : x2 = y2 + (x0 - y0) := by linarith
  rw [hx0, hx2]
  ring

theorem sparse_branch_bound (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (M : ℕ) (hM : 2 ≤ M) (ε : ℝ) (_hε : 0 < ε) (A : Finset ℕ)
    (hsparse : (A.card : ℝ) ≤ (M : ℝ) ^ (ε / 2)) :
    let T := Fintype.piFinset fun _ : Fin 4 => A
    let w : (Fin 4 → ℕ) → ℤ := fun t => ∑ j : Fin 4, P.eval (t j : ℤ)
    (((T.product T).filter (fun z => w z.1 = w z.2)).card : ℝ) ≤
      3 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
  intro T w
  let E4 := (T.product T).filter (fun z => w z.1 = w z.2)
  let A7 := Fintype.piFinset fun _ : Fin 7 => A
  let B := A7.sigma fun v =>
    evalFiberFin P A (∑ j : Fin 4, P.eval (v ⟨j.val, by omega⟩ : ℤ) -
      (P.eval (v 4 : ℤ) + P.eval (v 5 : ℤ) + P.eval (v 6 : ℤ)))
  let pack : ((Fin 4 → ℕ) × (Fin 4 → ℕ)) → Σ _ : Fin 7 → ℕ, ℕ := fun z =>
    ⟨fun k => if hk : k.val < 4 then z.1 ⟨k.val, hk⟩ else z.2 ⟨k.val - 4, by omega⟩, z.2 3⟩
  have hmaps : ∀ z ∈ E4, pack z ∈ B := by
    intro z hz
    have hzT := (Finset.mem_filter.mp hz).1
    have hzw := (Finset.mem_filter.mp hz).2
    have hz1 := (Finset.mem_product.mp hzT).1
    have hz2 := (Finset.mem_product.mp hzT).2
    have hv : (pack z).1 ∈ A7 := by
      refine Fintype.mem_piFinset.mpr fun k => ?_
      dsimp [pack]
      split_ifs with hk
      · exact (Fintype.mem_piFinset.mp hz1) ⟨k.val, hk⟩
      · exact (Fintype.mem_piFinset.mp hz2) ⟨k.val - 4, by omega⟩
    refine Finset.mem_sigma.mpr ⟨hv, Finset.mem_filter.mpr ⟨(Fintype.mem_piFinset.mp hz2) 3, ?_⟩⟩
    dsimp [pack, w] at hzw ⊢
    simp only [Fin.sum_univ_four] at hzw ⊢
    norm_num
    linarith
  have hinj : Set.InjOn pack (↑E4 : Set ((Fin 4 → ℕ) × (Fin 4 → ℕ))) := by
    intro z₁ _ z₂ _ hEq
    have h1 : (pack z₁).1 = (pack z₂).1 := congrArg Sigma.fst hEq
    have h2 : (pack z₁).2 = (pack z₂).2 := eq_of_heq (Sigma.ext_iff.mp hEq).2
    have hz1 : z₁.1 = z₂.1 := by
      funext j
      have := congrFun h1 ⟨j.val, by omega⟩
      simpa [pack, j.isLt] using this
    have hz2 : z₁.2 = z₂.2 := by
      funext j
      fin_cases j
      · exact congrFun h1 4
      · exact congrFun h1 5
      · exact congrFun h1 6
      · exact h2
    exact Prod.ext hz1 hz2
  have hE4_le : E4.card ≤ 3 * A.card ^ 7 := by
    calc
      E4.card ≤ B.card := Finset.card_le_card_of_injOn pack hmaps hinj
      _ = ∑ v ∈ A7, (evalFiberFin P A _).card := Finset.card_sigma _ _
      _ ≤ ∑ _v ∈ A7, 3 := by
          apply Finset.sum_le_sum
          intro v _
          exact hdeg ▸ evalFiberFin_card_le P A _ (by omega)
      _ = A7.card * 3 := by simp [sum_const]
      _ = A.card ^ 7 * 3 := by
          have hA7 : A7.card = A.card ^ 7 := by
            rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_fin]
          rw [hA7]
      _ = 3 * A.card ^ 7 := by ring
  have hE4R : (E4.card : ℝ) ≤ 3 * (A.card : ℝ) ^ 7 := by exact_mod_cast hE4_le
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hsq : (A.card : ℝ) ^ 2 ≤ (M : ℝ) ^ ε := by
    have h2 := pow_le_pow_left₀ (by positivity) hsparse 2
    rw [← Real.rpow_natCast ((M : ℝ) ^ (ε / 2)) 2, ← Real.rpow_mul hMpos.le] at h2
    have hε2 : ε / 2 * (2 : ℕ) = ε := by ring
    simpa [hε2] using h2
  calc
    (E4.card : ℝ) ≤ 3 * (A.card : ℝ) ^ 7 := hE4R
    _ = 3 * (A.card : ℝ) ^ 2 * (A.card : ℝ) ^ 5 := by ring
    _ ≤ 3 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by gcongr

theorem fourth_moment_bound (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (M : ℕ) (hM : 1 ≤ M) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 M)
    (D : ℕ) (hD_pos : 1 ≤ D)
    (hD : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * (∑ i ∈ range 4, (P.coeff i).natAbs * M ^ 3) + 1 →
      j.divisors.card ≤ D) :
    (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q =>
      P.eval (q.1.1 : ℤ) - P.eval (q.1.2 : ℤ) =
        P.eval (q.2.1 : ℤ) - P.eval (q.2.2 : ℤ))).card ≤ 15 * D * A.card ^ 2 := by
  let E2 := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q =>
    P.eval (q.1.1 : ℤ) - P.eval (q.1.2 : ℤ) =
      P.eval (q.2.1 : ℤ) - P.eval (q.2.2 : ℤ))
  let E2_zero := E2.filter (fun q => P.eval (q.1.1 : ℤ) - P.eval (q.1.2 : ℤ) = 0)
  let E2_nz := E2.filter (fun q => P.eval (q.1.1 : ℤ) - P.eval (q.1.2 : ℤ) ≠ 0)
  have hsplit : E2.card ≤ E2_zero.card + E2_nz.card := by
    have hsub : E2 ⊆ E2_zero ∪ E2_nz := by
      intro q hq
      by_cases h0 : P.eval (q.1.1 : ℤ) - P.eval (q.1.2 : ℤ) = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, h0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, h0⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hZ : E2_zero.card ≤ 9 * A.card ^ 2 := by
    let P0 := (A ×ˢ A).filter (fun p => P.eval (p.1 : ℤ) = P.eval (p.2 : ℤ))
    have hP0 : P0.card ≤ 3 * A.card := by
      let B := A.sigma (fun x => evalFiberFin P A (P.eval (x : ℤ)))
      have hmaps : ∀ p ∈ P0, (⟨p.2, p.1⟩ : Σ _ : ℕ, ℕ) ∈ B := by
        intro p hp
        have hpA := (Finset.mem_filter.mp hp).1
        have hpeq := (Finset.mem_filter.mp hp).2
        exact Finset.mem_sigma.mpr ⟨(Finset.mem_product.mp hpA).2,
          Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hpA).1, hpeq⟩⟩
      have hinj : Set.InjOn (fun p : ℕ × ℕ => (⟨p.2, p.1⟩ : Σ _ : ℕ, ℕ)) (↑P0 : Set (ℕ × ℕ)) := by
        intro p₁ _ p₂ _ h
        exact Prod.ext (eq_of_heq (Sigma.ext_iff.mp h).2) (congrArg Sigma.fst h)
      calc
        P0.card ≤ B.card := Finset.card_le_card_of_injOn _ hmaps hinj
        _ = ∑ x ∈ A, (evalFiberFin P A (P.eval (x : ℤ))).card := Finset.card_sigma _ _
        _ ≤ ∑ _x ∈ A, 3 := Finset.sum_le_sum fun x _ => hdeg ▸ evalFiberFin_card_le P A _ (by omega)
        _ = 3 * A.card := by simp [sum_const]; ring
    have hsub : E2_zero ⊆ P0 ×ˢ P0 := by
      intro q hq
      have hqE := (Finset.mem_filter.mp hq).1
      have hq0 := (Finset.mem_filter.mp hq).2
      have hqA := (Finset.mem_filter.mp hqE).1
      have hqeq := (Finset.mem_filter.mp hqE).2
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hqA).1, by linarith⟩,
         Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hqA).2, by linarith⟩⟩
    calc
      E2_zero.card ≤ (P0 ×ˢ P0).card := Finset.card_le_card hsub
      _ = P0.card * P0.card := Finset.card_product P0 P0
      _ ≤ (3 * A.card) * (3 * A.card) := Nat.mul_le_mul hP0 hP0
      _ = 9 * A.card ^ 2 := by ring
  have hNZ : E2_nz.card ≤ 6 * D * A.card ^ 2 := by
    let Pne := (A ×ˢ A).filter (fun p => P.eval (p.1 : ℤ) - P.eval (p.2 : ℤ) ≠ 0)
    let B := Pne.sigma fun p =>
      (A ×ˢ A).filter (fun r => P.eval (r.2 : ℤ) - P.eval (r.1 : ℤ) =
        -(P.eval (p.1 : ℤ) - P.eval (p.2 : ℤ)))
    have hmaps : ∀ q ∈ E2_nz, (⟨q.1, q.2⟩ : Σ _ : ℕ × ℕ, ℕ × ℕ) ∈ B := by
      intro q hq
      have hqE := (Finset.mem_filter.mp hq).1
      have hq0 := (Finset.mem_filter.mp hq).2
      have hqA := (Finset.mem_filter.mp hqE).1
      have hqeq := (Finset.mem_filter.mp hqE).2
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hqA).1, hq0⟩,
         Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hqA).2, by linarith⟩⟩
    have hinj : Set.InjOn (fun q : (ℕ × ℕ) × (ℕ × ℕ) => (⟨q.1, q.2⟩ : Σ _ : ℕ × ℕ, ℕ × ℕ))
        (↑E2_nz : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
      intro q₁ _ q₂ _ h
      exact Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.ext_iff.mp h).2)
    have hP_bound : ∀ x ∈ A, (P.eval (x : ℤ)).natAbs ≤ ∑ i ∈ range 4, (P.coeff i).natAbs * M ^ 3 := by
      intro x hx
      have hxM : x ≤ M := (Finset.mem_Icc.mp (hA hx)).2
      rw [cubic_eval_eq P hdeg (x : ℤ)]
      have hM3_1 : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M hM
      have h3 : x ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left hxM 3
      have h2 : x ^ 2 ≤ M ^ 3 := (Nat.pow_le_pow_left hxM 2).trans (by
        calc M ^ 2 = M ^ 2 * 1 := (Nat.mul_one _).symm
        _ ≤ M ^ 2 * M := Nat.mul_le_mul_left _ hM
        _ = M ^ 3 := by ring)
      have h1 : x ≤ M ^ 3 := hxM.trans (by
        calc M = 1 * M := (Nat.one_mul _).symm
        _ ≤ M ^ 2 * M := Nat.mul_le_mul_right _ (Nat.one_le_pow 2 M hM)
        _ = M ^ 3 := by ring)
      have hsum_range : (∑ i ∈ range 4, (P.coeff i).natAbs * M ^ 3) =
          (P.coeff 0).natAbs * M ^ 3 + (P.coeff 1).natAbs * M ^ 3 +
          (P.coeff 2).natAbs * M ^ 3 + (P.coeff 3).natAbs * M ^ 3 := by
        simp [Finset.sum_range_succ, add_assoc]
      rw [hsum_range]
      have ha3 : (P.coeff 3 * (x : ℤ) ^ 3).natAbs ≤ (P.coeff 3).natAbs * M ^ 3 := by
        rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        exact Nat.mul_le_mul_left _ h3
      have ha2 : (P.coeff 2 * (x : ℤ) ^ 2).natAbs ≤ (P.coeff 2).natAbs * M ^ 3 := by
        rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        exact Nat.mul_le_mul_left _ h2
      have ha1 : (P.coeff 1 * (x : ℤ)).natAbs ≤ (P.coeff 1).natAbs * M ^ 3 := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.mul_le_mul_left _ h1
      have ha0 : (P.coeff 0).natAbs ≤ (P.coeff 0).natAbs * M ^ 3 :=
        Nat.le_mul_of_pos_right _ hM3_1
      calc
        (P.coeff 3 * (x : ℤ) ^ 3 + P.coeff 2 * (x : ℤ) ^ 2 + P.coeff 1 * (x : ℤ) + P.coeff 0).natAbs
          ≤ (P.coeff 3 * (x : ℤ) ^ 3 + P.coeff 2 * (x : ℤ) ^ 2 + P.coeff 1 * (x : ℤ)).natAbs +
              (P.coeff 0).natAbs := Int.natAbs_add_le _ _
        _ ≤ ((P.coeff 3 * (x : ℤ) ^ 3 + P.coeff 2 * (x : ℤ) ^ 2).natAbs + (P.coeff 1 * (x : ℤ)).natAbs) +
              (P.coeff 0).natAbs := Nat.add_le_add_right (Int.natAbs_add_le _ _) _
        _ ≤ ((P.coeff 3 * (x : ℤ) ^ 3).natAbs + (P.coeff 2 * (x : ℤ) ^ 2).natAbs + (P.coeff 1 * (x : ℤ)).natAbs) +
              (P.coeff 0).natAbs := Nat.add_le_add_right (Nat.add_le_add_right (Int.natAbs_add_le _ _) _) _
        _ ≤ _ := by omega
    have hsum : ∑ p ∈ Pne, ((A ×ˢ A).filter (fun r =>
        P.eval (r.2 : ℤ) - P.eval (r.1 : ℤ) = -(P.eval (p.1 : ℤ) - P.eval (p.2 : ℤ)))).card ≤
        ∑ _p ∈ Pne, 6 * D := by
      apply Finset.sum_le_sum
      intro p hp
      have hpA := (Finset.mem_filter.mp hp).1
      have hp_ne := (Finset.mem_filter.mp hp).2
      let d : ℤ := -(P.eval (p.1 : ℤ) - P.eval (p.2 : ℤ))
      have hd_ne : d ≠ 0 := neg_ne_zero.mpr hp_ne
      have hd_abs_pos : 1 ≤ d.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hd_ne)
      have hd_abs_le : d.natAbs ≤ 2 * (∑ i ∈ range 4, (P.coeff i).natAbs * M ^ 3) + 1 := by
        have h1 := hP_bound p.1 (Finset.mem_product.mp hpA).1
        have h2 := hP_bound p.2 (Finset.mem_product.mp hpA).2
        dsimp [d]
        omega
      have hfib := diff_pair_fibers_le P (by omega) A d hd_ne
      rw [hdeg] at hfib
      calc
        _ ≤ 2 * 3 * d.natAbs.divisors.card := hfib
        _ ≤ 2 * 3 * D := Nat.mul_le_mul_left 6 (hD d.natAbs hd_abs_pos hd_abs_le)
        _ = 6 * D := by ring
    calc
      E2_nz.card ≤ B.card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = ∑ p ∈ Pne, ((A ×ˢ A).filter _).card := Finset.card_sigma _ _
      _ ≤ ∑ _p ∈ Pne, 6 * D := hsum
      _ = Pne.card * (6 * D) := by simp [sum_const]
      _ ≤ (A ×ˢ A).card * (6 * D) := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      _ = 6 * D * A.card ^ 2 := by rw [Finset.card_product]; ring
  calc
    E2.card ≤ E2_zero.card + E2_nz.card := hsplit
    _ ≤ 9 * A.card ^ 2 + 6 * D * A.card ^ 2 := Nat.add_le_add hZ hNZ
    _ ≤ 9 * D * A.card ^ 2 + 6 * D * A.card ^ 2 := by
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 hD_pos)) _
    _ = 15 * D * A.card ^ 2 := by ring

private theorem eval_natAbs_le (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (M : ℕ) (hM : 1 ≤ M) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 M) :
    ∀ x ∈ A, (P.eval (x : ℤ)).natAbs ≤ ∑ i ∈ range 4, (P.coeff i).natAbs * M ^ 3 := by
  intro x hx
  have hxM : x ≤ M := (Finset.mem_Icc.mp (hA hx)).2
  rw [cubic_eval_eq P hdeg (x : ℤ)]
  have hM3_1 : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M hM
  have h3 : x ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left hxM 3
  have h2 : x ^ 2 ≤ M ^ 3 := (Nat.pow_le_pow_left hxM 2).trans (by
    calc M ^ 2 = M ^ 2 * 1 := (Nat.mul_one _).symm
    _ ≤ M ^ 2 * M := Nat.mul_le_mul_left _ hM
    _ = M ^ 3 := by ring)
  have h1 : x ≤ M ^ 3 := hxM.trans (by
    calc M = 1 * M := (Nat.one_mul _).symm
    _ ≤ M ^ 2 * M := Nat.mul_le_mul_right _ (Nat.one_le_pow 2 M hM)
    _ = M ^ 3 := by ring)
  have hsum_range : (∑ i ∈ range 4, (P.coeff i).natAbs * M ^ 3) =
      (P.coeff 0).natAbs * M ^ 3 + (P.coeff 1).natAbs * M ^ 3 +
      (P.coeff 2).natAbs * M ^ 3 + (P.coeff 3).natAbs * M ^ 3 := by
    simp [Finset.sum_range_succ, add_assoc]
  rw [hsum_range]
  have ha3 : (P.coeff 3 * (x : ℤ) ^ 3).natAbs ≤ (P.coeff 3).natAbs * M ^ 3 := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ h3
  have ha2 : (P.coeff 2 * (x : ℤ) ^ 2).natAbs ≤ (P.coeff 2).natAbs * M ^ 3 := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ h2
  have ha1 : (P.coeff 1 * (x : ℤ)).natAbs ≤ (P.coeff 1).natAbs * M ^ 3 := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ h1
  have ha0 : (P.coeff 0).natAbs ≤ (P.coeff 0).natAbs * M ^ 3 :=
    Nat.le_mul_of_pos_right _ hM3_1
  calc
    (P.coeff 3 * (x : ℤ) ^ 3 + P.coeff 2 * (x : ℤ) ^ 2 + P.coeff 1 * (x : ℤ) + P.coeff 0).natAbs
      ≤ (P.coeff 3 * (x : ℤ) ^ 3 + P.coeff 2 * (x : ℤ) ^ 2 + P.coeff 1 * (x : ℤ)).natAbs +
          (P.coeff 0).natAbs := Int.natAbs_add_le _ _
    _ ≤ ((P.coeff 3 * (x : ℤ) ^ 3 + P.coeff 2 * (x : ℤ) ^ 2).natAbs + (P.coeff 1 * (x : ℤ)).natAbs) +
          (P.coeff 0).natAbs := Nat.add_le_add_right (Int.natAbs_add_le _ _) _
    _ ≤ ((P.coeff 3 * (x : ℤ) ^ 3).natAbs + (P.coeff 2 * (x : ℤ) ^ 2).natAbs + (P.coeff 1 * (x : ℤ)).natAbs) +
          (P.coeff 0).natAbs := Nat.add_le_add_right (Nat.add_le_add_right (Int.natAbs_add_le _ _) _) _
    _ ≤ _ := by omega

private theorem w1_card_le (P : Polynomial ℤ) (A : Finset ℕ) (D : ℕ)
    (W1 : Finset (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))))
    (hW1_mem : ∀ p ∈ W1,
      p.1.1.1 ∈ A ∧ p.1.1.2 ∈ A ∧ p.1.2 ∈ A ×ˢ A ∧
      p.2.1.1 ∈ A ∧ p.2.1.2 ∈ A ∧ p.2.2 ∈ A ×ˢ A ∧
      p.1.1.1 = p.1.1.2 ∧
      (p.1.1.1 : ℤ) - (p.1.1.2 : ℤ) = (p.2.1.1 : ℤ) - (p.2.1.2 : ℤ) ∧
      (P.eval (p.1.1.1 : ℤ) - P.eval (p.1.1.2 : ℤ)) + (P.eval (p.1.2.1 : ℤ) - P.eval (p.1.2.2 : ℤ)) =
        (P.eval (p.2.1.1 : ℤ) - P.eval (p.2.1.2 : ℤ)) + (P.eval (p.2.2.1 : ℤ) - P.eval (p.2.2.2 : ℤ)))
    (E2_set : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (hE2_def : ∀ q, q ∈ E2_set ↔ q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) ∧
      P.eval (q.1.1 : ℤ) - P.eval (q.1.2 : ℤ) = P.eval (q.2.1 : ℤ) - P.eval (q.2.2 : ℤ))
    (hE2_le : E2_set.card ≤ 15 * D * A.card ^ 2) :
    W1.card ≤ 15 * D * A.card ^ 4 := by
  have hmaps : ∀ p ∈ W1, ((p.1.1.1, p.2.1.1), ((p.2.2.1, p.2.2.2), (p.1.2.1, p.1.2.2))) ∈
      (A ×ˢ A) ×ˢ E2_set := by
    intro p hp
    rcases hW1_mem p hp with ⟨h111, _, h12, h211, _, h22, hp1, hph, hpt⟩
    have h2eq : p.2.1.1 = p.2.1.2 := by omega
    have hP1 : P.eval (p.1.1.1 : ℤ) - P.eval (p.1.1.2 : ℤ) = 0 := by rw [hp1, sub_self]
    have hP2 : P.eval (p.2.1.1 : ℤ) - P.eval (p.2.1.2 : ℤ) = 0 := by rw [h2eq, sub_self]
    refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h111, h211⟩,
      (hE2_def _).mpr ⟨Finset.mem_product.mpr ⟨h22, h12⟩, by linarith⟩⟩
  have hinj : Set.InjOn (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
      ((p.1.1.1, p.2.1.1), ((p.2.2.1, p.2.2.2), (p.1.2.1, p.1.2.2))))
      (↑W1 : Set (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)))) := by
    intro p₁ hp₁ p₂ hp₂ hEq
    have h1 := (hW1_mem p₁ hp₁).2.2.2.2.2.2.1
    have h2 := (hW1_mem p₂ hp₂).2.2.2.2.2.2.1
    have hph1 := (hW1_mem p₁ hp₁).2.2.2.2.2.2.2.1
    have hph2 := (hW1_mem p₂ hp₂).2.2.2.2.2.2.2.1
    have ha : p₁.1.1.1 = p₂.1.1.1 := congrArg (fun x => x.1.1) hEq
    have hb : p₁.2.1.1 = p₂.2.1.1 := congrArg (fun x => x.1.2) hEq
    have hc : p₁.2.2 = p₂.2.2 := congrArg (fun x => x.2.1) hEq
    have hd : p₁.1.2 = p₂.1.2 := congrArg (fun x => x.2.2) hEq
    have ha2 : p₁.1.1.2 = p₂.1.1.2 := by omega
    have hb2 : p₁.2.1.2 = p₂.2.1.2 := by omega
    rcases p₁ with ⟨⟨⟨a1, a2⟩, b1⟩, ⟨⟨c1, c2⟩, d1⟩⟩
    rcases p₂ with ⟨⟨⟨a1', a2'⟩, b1'⟩, ⟨⟨c1', c2'⟩, d1'⟩⟩
    dsimp only at ha hb hc hd ha2 hb2
    subst ha; subst ha2; subst hd; subst hb; subst hb2; subst hc; rfl
  calc
    W1.card ≤ ((A ×ˢ A) ×ˢ E2_set).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = A.card ^ 2 * E2_set.card := by rw [Finset.card_product, Finset.card_product]; ring
    _ ≤ A.card ^ 2 * (15 * D * A.card ^ 2) := Nat.mul_le_mul_left _ hE2_le
    _ = 15 * D * A.card ^ 4 := by ring

private theorem w2_card_le (P : Polynomial ℤ) (A : Finset ℕ) (D : ℕ)
    (W2 : Finset (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))))
    (hW2_mem : ∀ p ∈ W2,
      p.1.1 ∈ A ×ˢ A ∧ p.1.2 ∈ A ×ˢ A ∧ p.2.2 ∈ A ×ˢ A ∧
      p.1.1.2 = p.2.1.2 ∧
      (p.1.1.1 : ℤ) - (p.1.1.2 : ℤ) = (p.2.1.1 : ℤ) - (p.2.1.2 : ℤ) ∧
      (P.eval (p.1.1.1 : ℤ) - P.eval (p.1.1.2 : ℤ)) + (P.eval (p.1.2.1 : ℤ) - P.eval (p.1.2.2 : ℤ)) =
        (P.eval (p.2.1.1 : ℤ) - P.eval (p.2.1.2 : ℤ)) + (P.eval (p.2.2.1 : ℤ) - P.eval (p.2.2.2 : ℤ)))
    (E2_set : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (hE2_def : ∀ q, q ∈ E2_set ↔ q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) ∧
      P.eval (q.1.1 : ℤ) - P.eval (q.1.2 : ℤ) = P.eval (q.2.1 : ℤ) - P.eval (q.2.2 : ℤ))
    (hE2_le : E2_set.card ≤ 15 * D * A.card ^ 2) :
    W2.card ≤ 15 * D * A.card ^ 4 := by
  have hmaps : ∀ p ∈ W2, ((p.1.1.1, p.1.1.2), ((p.2.2.1, p.2.2.2), (p.1.2.1, p.1.2.2))) ∈
      (A ×ˢ A) ×ˢ E2_set := by
    intro p hp
    rcases hW2_mem p hp with ⟨h11, h12, h22, hp2, hph, hpt⟩
    have h1eq : p.1.1.1 = p.2.1.1 := by omega
    refine Finset.mem_product.mpr ⟨h11,
      (hE2_def _).mpr ⟨Finset.mem_product.mpr ⟨h22, h12⟩, by rw [h1eq, hp2] at hpt; linarith⟩⟩
  have hinj : Set.InjOn (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
      ((p.1.1.1, p.1.1.2), ((p.2.2.1, p.2.2.2), (p.1.2.1, p.1.2.2))))
      (↑W2 : Set (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)))) := by
    intro p₁ hp₁ p₂ hp₂ hEq
    have h1 := (hW2_mem p₁ hp₁).2.2.2.1
    have h2 := (hW2_mem p₂ hp₂).2.2.2.1
    have hph1 := (hW2_mem p₁ hp₁).2.2.2.2.1
    have hph2 := (hW2_mem p₂ hp₂).2.2.2.2.1
    have ha1 : p₁.1.1.1 = p₂.1.1.1 := congrArg (fun x => x.1.1) hEq
    have ha2 : p₁.1.1.2 = p₂.1.1.2 := congrArg (fun x => x.1.2) hEq
    have hc : p₁.2.2 = p₂.2.2 := congrArg (fun x => x.2.1) hEq
    have hd : p₁.1.2 = p₂.1.2 := congrArg (fun x => x.2.2) hEq
    have hb1 : p₁.2.1.1 = p₂.2.1.1 := by omega
    have hb2 : p₁.2.1.2 = p₂.2.1.2 := by omega
    rcases p₁ with ⟨⟨⟨a1, a2⟩, b1⟩, ⟨⟨c1, c2⟩, d1⟩⟩
    rcases p₂ with ⟨⟨⟨a1', a2'⟩, b1'⟩, ⟨⟨c1', c2'⟩, d1'⟩⟩
    dsimp only at ha1 ha2 hc hd hb1 hb2
    subst ha1; subst ha2; subst hd; subst hb1; subst hb2; subst hc; rfl
  calc
    W2.card ≤ ((A ×ˢ A) ×ˢ E2_set).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = A.card ^ 2 * E2_set.card := by rw [Finset.card_product, Finset.card_product]; ring
    _ ≤ A.card ^ 2 * (15 * D * A.card ^ 2) := Nat.mul_le_mul_left _ hE2_le
    _ = 15 * D * A.card ^ 4 := by ring

private theorem w3_card_le (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (ha0 : P.coeff 3 ≠ 0)
    (M : ℕ) (hM1 : 1 ≤ M) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 M) (D Kp : ℕ)
    (hKp : Kp = 4 * (∑ i ∈ range 4, (P.coeff i).natAbs) + 1)
    (hD_le : ∀ j : ℕ, 1 ≤ j → j ≤ Kp * M ^ 3 → j.divisors.card ≤ D)
    (W3 : Finset (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))))
    (hW3_mem : ∀ p ∈ W3,
      p.1.2 ∈ A ×ˢ A ∧ p.2.2 ∈ A ×ˢ A ∧
      p.1.1.1 ≠ p.1.1.2 ∧ p.1.1.2 ≠ p.2.1.2 ∧
      (p.1.1.1 : ℤ) - (p.1.1.2 : ℤ) = (p.2.1.1 : ℤ) - (p.2.1.2 : ℤ) ∧
      (P.eval (p.1.1.1 : ℤ) - P.eval (p.1.1.2 : ℤ)) + (P.eval (p.1.2.1 : ℤ) - P.eval (p.1.2.2 : ℤ)) =
        (P.eval (p.2.1.1 : ℤ) - P.eval (p.2.1.2 : ℤ)) + (P.eval (p.2.2.1 : ℤ) - P.eval (p.2.2.2 : ℤ)) ∧
      (P.eval (p.1.1.1 : ℤ) - P.eval (p.1.1.2 : ℤ)) - (P.eval (p.2.1.1 : ℤ) - P.eval (p.2.1.2 : ℤ)) ≠ 0) :
    W3.card ≤ 4 * D ^ 2 * A.card ^ 4 := by
  let R4 := (A ×ˢ A) ×ˢ (A ×ˢ A)
  let rhs (r : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ :=
    (P.eval (r.2.1 : ℤ) - P.eval (r.2.2 : ℤ)) - (P.eval (r.1.1 : ℤ) - P.eval (r.1.2 : ℤ))
  let R4_nz := R4.filter (fun r => rhs r ≠ 0)
  let B := R4_nz.sigma fun r => signedDivisors (rhs r) ×ˢ signedDivisors (rhs r)
  have hmaps : ∀ p ∈ W3,
      (⟨(p.1.2, p.2.2), ((p.1.1.1 : ℤ) - (p.1.1.2 : ℤ), (p.1.1.2 : ℤ) - (p.2.1.2 : ℤ))⟩ :
        Σ _ : (ℕ × ℕ) × (ℕ × ℕ), ℤ × ℤ) ∈ B := by
    intro p hp
    rcases hW3_mem p hp with ⟨h12, h22, _, _, hph, hpt, hnz⟩
    have hr4 : (p.1.2, p.2.2) ∈ R4 := Finset.mem_product.mpr ⟨h12, h22⟩
    have hdiff_eq : (P.eval (p.1.1.1 : ℤ) - P.eval (p.1.1.2 : ℤ)) -
        (P.eval (p.2.1.1 : ℤ) - P.eval (p.2.1.2 : ℤ)) = rhs (p.1.2, p.2.2) := by
      dsimp [rhs]; linarith
    have hr_nz : rhs (p.1.2, p.2.2) ≠ 0 := hdiff_eq ▸ hnz
    have hid := cubic_second_diff_id P hdeg (p.1.1.1 : ℤ) (p.1.1.2 : ℤ)
      (p.2.1.1 : ℤ) (p.2.1.2 : ℤ) hph
    rw [hdiff_eq] at hid
    have hh_dvd : (p.1.1.1 : ℤ) - (p.1.1.2 : ℤ) ∣ rhs (p.1.2, p.2.2) :=
      ⟨((p.1.1.2 : ℤ) - (p.2.1.2 : ℤ)) * (3 * P.coeff 3 * ((p.1.1.1 : ℤ) + (p.2.1.2 : ℤ)) + 2 * P.coeff 2),
        by rw [hid]; ring⟩
    have hd_dvd : (p.1.1.2 : ℤ) - (p.2.1.2 : ℤ) ∣ rhs (p.1.2, p.2.2) :=
      ⟨((p.1.1.1 : ℤ) - (p.1.1.2 : ℤ)) * (3 * P.coeff 3 * ((p.1.1.1 : ℤ) + (p.2.1.2 : ℤ)) + 2 * P.coeff 2),
        by rw [hid]; ring⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hr4, hr_nz⟩,
      Finset.mem_product.mpr ⟨signedDivisors_mem hr_nz hh_dvd, signedDivisors_mem hr_nz hd_dvd⟩⟩
  have hinj : Set.InjOn (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
      (⟨(p.1.2, p.2.2), ((p.1.1.1 : ℤ) - (p.1.1.2 : ℤ), (p.1.1.2 : ℤ) - (p.2.1.2 : ℤ))⟩ :
        Σ _ : (ℕ × ℕ) × (ℕ × ℕ), ℤ × ℤ))
      (↑W3 : Set (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)))) := by
    intro p₁ hp₁ p₂ hp₂ hEq
    have hr : (p₁.1.2, p₁.2.2) = (p₂.1.2, p₂.2.2) := congrArg Sigma.fst hEq
    have hhd : ((p₁.1.1.1 : ℤ) - (p₁.1.1.2 : ℤ), (p₁.1.1.2 : ℤ) - (p₁.2.1.2 : ℤ)) =
        ((p₂.1.1.1 : ℤ) - (p₂.1.1.2 : ℤ), (p₂.1.1.2 : ℤ) - (p₂.2.1.2 : ℤ)) :=
      eq_of_heq (Sigma.ext_iff.mp hEq).2
    have hh12 : (p₁.1.1.1 : ℤ) - (p₁.1.1.2 : ℤ) = (p₂.1.1.1 : ℤ) - (p₂.1.1.2 : ℤ) :=
      congrArg Prod.fst hhd
    have hd12 : (p₁.1.1.2 : ℤ) - (p₁.2.1.2 : ℤ) = (p₂.1.1.2 : ℤ) - (p₂.2.1.2 : ℤ) :=
      congrArg Prod.snd hhd
    rcases hW3_mem p₁ hp₁ with ⟨_, _, h112₁, h122₁, hph₁, hpt₁, _⟩
    rcases hW3_mem p₂ hp₂ with ⟨_, _, _, _, hph₂, hpt₂, _⟩
    have hdiff1 : (P.eval (p₁.1.1.1 : ℤ) - P.eval (p₁.1.1.2 : ℤ)) -
        (P.eval (p₁.2.1.1 : ℤ) - P.eval (p₁.2.1.2 : ℤ)) = rhs (p₁.1.2, p₁.2.2) := by
      dsimp [rhs]; linarith
    have hdiff2 : (P.eval (p₂.1.1.1 : ℤ) - P.eval (p₂.1.1.2 : ℤ)) -
        (P.eval (p₂.2.1.1 : ℤ) - P.eval (p₂.2.1.2 : ℤ)) = rhs (p₂.1.2, p₂.2.2) := by
      dsimp [rhs]; linarith
    have hid₁ := cubic_second_diff_id P hdeg (p₁.1.1.1 : ℤ) (p₁.1.1.2 : ℤ)
      (p₁.2.1.1 : ℤ) (p₁.2.1.2 : ℤ) hph₁
    have hid₂ := cubic_second_diff_id P hdeg (p₂.1.1.1 : ℤ) (p₂.1.1.2 : ℤ)
      (p₂.2.1.1 : ℤ) (p₂.2.1.2 : ℤ) hph₂
    rw [hdiff1] at hid₁
    rw [hdiff2, ← hr] at hid₂
    have hhh_ne : (p₁.1.1.1 : ℤ) - (p₁.1.1.2 : ℤ) ≠ 0 := by omega
    have hdd_ne : (p₁.1.1.2 : ℤ) - (p₁.2.1.2 : ℤ) ≠ 0 := by omega
    have hhd_ne : ((p₁.1.1.1 : ℤ) - (p₁.1.1.2 : ℤ)) * ((p₁.1.1.2 : ℤ) - (p₁.2.1.2 : ℤ)) ≠ 0 :=
      mul_ne_zero hhh_ne hdd_ne
    have heq_mul : ((p₁.1.1.1 : ℤ) - (p₁.1.1.2 : ℤ)) * ((p₁.1.1.2 : ℤ) - (p₁.2.1.2 : ℤ)) *
        (3 * P.coeff 3 * ((p₁.1.1.1 : ℤ) + (p₁.2.1.2 : ℤ)) + 2 * P.coeff 2) =
        ((p₁.1.1.1 : ℤ) - (p₁.1.1.2 : ℤ)) * ((p₁.1.1.2 : ℤ) - (p₁.2.1.2 : ℤ)) *
        (3 * P.coeff 3 * ((p₂.1.1.1 : ℤ) + (p₂.2.1.2 : ℤ)) + 2 * P.coeff 2) := by
      rw [← hid₁, hid₂, ← hh12, ← hd12]
    have hlin := mul_left_cancel₀ hhd_ne heq_mul
    have hsum_eq : (p₁.1.1.1 : ℤ) + (p₁.2.1.2 : ℤ) = (p₂.1.1.1 : ℤ) + (p₂.2.1.2 : ℤ) :=
      mul_left_cancel₀ (mul_ne_zero (by norm_num) ha0)
        (show (3 : ℤ) * P.coeff 3 * ((p₁.1.1.1 : ℤ) + (p₁.2.1.2 : ℤ)) =
          (3 : ℤ) * P.coeff 3 * ((p₂.1.1.1 : ℤ) + (p₂.2.1.2 : ℤ)) by linarith)
    have ha1 : p₁.1.1.1 = p₂.1.1.1 := by omega
    have hb2 : p₁.2.1.2 = p₂.2.1.2 := by omega
    have ha2 : p₁.1.1.2 = p₂.1.1.2 := by omega
    have hb1 : p₁.2.1.1 = p₂.2.1.1 := by omega
    rcases p₁ with ⟨⟨⟨a1, a2⟩, b1⟩, ⟨⟨c1, c2⟩, d1⟩⟩
    rcases p₂ with ⟨⟨⟨a1', a2'⟩, b1'⟩, ⟨⟨c1', c2'⟩, d1'⟩⟩
    have h12 : b1 = b1' := congrArg Prod.fst hr
    have h22 : d1 = d1' := congrArg Prod.snd hr
    dsimp only at ha1 hb2 ha2 hb1
    subst ha1; subst ha2; subst h12; subst hb1; subst hb2; subst h22; rfl
  have hP_bound := eval_natAbs_le P hdeg M hM1 A hA
  have hB_le : B.card ≤ 4 * D ^ 2 * A.card ^ 4 := by
    dsimp [B]
    rw [Finset.card_sigma]
    have hsum : ∑ r ∈ R4_nz, (signedDivisors (rhs r) ×ˢ signedDivisors (rhs r)).card ≤
        ∑ _r ∈ R4_nz, 4 * D ^ 2 := by
      apply Finset.sum_le_sum
      intro r hr
      have hrA := (Finset.mem_filter.mp hr).1
      have hr_nz := (Finset.mem_filter.mp hr).2
      have hpos : 1 ≤ (rhs r).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hr_nz)
      have hle : (rhs r).natAbs ≤ Kp * M ^ 3 := by
        have h1 := hP_bound r.1.1 (Finset.mem_product.mp (Finset.mem_product.mp hrA).1).1
        have h2 := hP_bound r.1.2 (Finset.mem_product.mp (Finset.mem_product.mp hrA).1).2
        have h3 := hP_bound r.2.1 (Finset.mem_product.mp (Finset.mem_product.mp hrA).2).1
        have h4 := hP_bound r.2.2 (Finset.mem_product.mp (Finset.mem_product.mp hrA).2).2
        have hsum_eq : ∑ i ∈ range 4, (P.coeff i).natAbs * M ^ 3 =
            (∑ i ∈ range 4, (P.coeff i).natAbs) * M ^ 3 := by rw [← Finset.sum_mul]
        have hM3 : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M hM1
        have hrhs_le : (rhs r).natAbs ≤ 4 * (∑ i ∈ range 4, (P.coeff i).natAbs * M ^ 3) := by
          dsimp [rhs]
          omega
        calc
          (rhs r).natAbs ≤ 4 * (∑ i ∈ range 4, (P.coeff i).natAbs * M ^ 3) := hrhs_le
          _ = 4 * ((∑ i ∈ range 4, (P.coeff i).natAbs) * M ^ 3) := by rw [hsum_eq]
          _ ≤ Kp * M ^ 3 := by rw [hKp]; nlinarith [hM3]
      have hd_le := hD_le (rhs r).natAbs hpos hle
      rw [Finset.card_product]
      have hc := signedDivisors_card (rhs r)
      calc
        _ ≤ (2 * (rhs r).natAbs.divisors.card) * (2 * (rhs r).natAbs.divisors.card) :=
            Nat.mul_le_mul hc hc
        _ ≤ (2 * D) * (2 * D) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hd_le)
            (Nat.mul_le_mul_left 2 hd_le)
        _ = 4 * D ^ 2 := by ring
    calc
      _ ≤ ∑ _r ∈ R4_nz, 4 * D ^ 2 := hsum
      _ = R4_nz.card * (4 * D ^ 2) := by simp [sum_const]
      _ ≤ R4.card * (4 * D ^ 2) := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      _ = 4 * D ^ 2 * A.card ^ 4 := by
          dsimp [R4]
          simp only [Finset.card_product]
          ring
  exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans hB_le

private theorem w4_card_le (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (ha0 : P.coeff 3 ≠ 0)
    (A : Finset ℕ) (D : ℕ)
    (W4 : Finset (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))))
    (hW4_mem : ∀ p ∈ W4,
      p.1.1.2 ∈ A ∧ p.1.2 ∈ A ×ˢ A ∧ p.2.2 ∈ A ×ˢ A ∧
      p.1.1.1 ≠ p.1.1.2 ∧ p.1.1.2 ≠ p.2.1.2 ∧
      (p.1.1.1 : ℤ) - (p.1.1.2 : ℤ) = (p.2.1.1 : ℤ) - (p.2.1.2 : ℤ) ∧
      (P.eval (p.1.1.1 : ℤ) - P.eval (p.1.1.2 : ℤ)) + (P.eval (p.1.2.1 : ℤ) - P.eval (p.1.2.2 : ℤ)) =
        (P.eval (p.2.1.1 : ℤ) - P.eval (p.2.1.2 : ℤ)) + (P.eval (p.2.2.1 : ℤ) - P.eval (p.2.2.2 : ℤ)) ∧
      (P.eval (p.1.1.1 : ℤ) - P.eval (p.1.1.2 : ℤ)) - (P.eval (p.2.1.1 : ℤ) - P.eval (p.2.1.2 : ℤ)) = 0)
    (E2_set : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (hE2_def : ∀ q, q ∈ E2_set ↔ q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) ∧
      P.eval (q.1.1 : ℤ) - P.eval (q.1.2 : ℤ) = P.eval (q.2.1 : ℤ) - P.eval (q.2.2 : ℤ))
    (hE2_le : E2_set.card ≤ 15 * D * A.card ^ 2) :
    W4.card ≤ 15 * (2 * (P.coeff 2).natAbs + 1) * D * A.card ^ 4 := by
  let Ksum : ℕ := 2 * (P.coeff 2).natAbs
  let B := (Finset.range (Ksum + 1) ×ˢ A) ×ˢ E2_set
  have hmaps : ∀ p ∈ W4, ((p.1.1.1, p.1.1.2), ((p.2.2.1, p.2.2.2), (p.1.2.1, p.1.2.2))) ∈ B := by
    intro p hp
    rcases hW4_mem p hp with ⟨h112, h12, h22, h112ne, h122ne, hph, hpt, hz⟩
    have hid := cubic_second_diff_id P hdeg (p.1.1.1 : ℤ) (p.1.1.2 : ℤ)
      (p.2.1.1 : ℤ) (p.2.1.2 : ℤ) hph
    rw [hz] at hid
    have hhh_ne : (p.1.1.1 : ℤ) - (p.1.1.2 : ℤ) ≠ 0 := by omega
    have hdd_ne : (p.1.1.2 : ℤ) - (p.2.1.2 : ℤ) ≠ 0 := by omega
    have hhd_ne : ((p.1.1.1 : ℤ) - (p.1.1.2 : ℤ)) * ((p.1.1.2 : ℤ) - (p.2.1.2 : ℤ)) ≠ 0 :=
      mul_ne_zero hhh_ne hdd_ne
    have hlin : 3 * P.coeff 3 * ((p.1.1.1 : ℤ) + (p.2.1.2 : ℤ)) + 2 * P.coeff 2 = 0 := by
      rcases mul_eq_zero.mp hid.symm with h0 | hlin
      · exfalso; exact hhd_ne h0
      · exact hlin
    have hp1_le : p.1.1.1 ≤ Ksum := by
      have hsum_eq : (3 * P.coeff 3) * ((p.1.1.1 : ℤ) + (p.2.1.2 : ℤ)) = -(2 * P.coeff 2) := by
        linarith
      have habs : (3 * (P.coeff 3).natAbs) * (p.1.1.1 + p.2.1.2) ≤ 2 * (P.coeff 2).natAbs := by
        have hnat := congrArg Int.natAbs hsum_eq
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_mul] at hnat
        have h3 : (3 : ℤ).natAbs = 3 := by decide
        have h2 : (2 : ℤ).natAbs = 2 := by decide
        have hsum_nat : ((p.1.1.1 : ℤ) + (p.2.1.2 : ℤ)).natAbs = p.1.1.1 + p.2.1.2 := by omega
        rw [h3, h2, hsum_nat] at hnat
        exact hnat.le
      have ha_pos : 1 ≤ (P.coeff 3).natAbs := Int.natAbs_pos.mpr ha0
      dsimp [Ksum]
      nlinarith
    refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hp1_le), h112⟩,
      (hE2_def _).mpr ⟨Finset.mem_product.mpr ⟨h22, h12⟩, by linarith⟩⟩
  have hinj : Set.InjOn (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
      ((p.1.1.1, p.1.1.2), ((p.2.2.1, p.2.2.2), (p.1.2.1, p.1.2.2))))
      (↑W4 : Set (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)))) := by
    intro p₁ hp₁ p₂ hp₂ hEq
    rcases hW4_mem p₁ hp₁ with ⟨_, _, _, h112₁, h122₁, hph₁, _, hz₁⟩
    rcases hW4_mem p₂ hp₂ with ⟨_, _, _, h112₂, h122₂, hph₂, _, hz₂⟩
    have hp1_eq : p₁.1.1.1 = p₂.1.1.1 := congrArg (fun x => x.1.1) hEq
    have hp2_eq : p₁.1.1.2 = p₂.1.1.2 := congrArg (fun x => x.1.2) hEq
    have hc : p₁.2.2 = p₂.2.2 := congrArg (fun x => x.2.1) hEq
    have hd : p₁.1.2 = p₂.1.2 := congrArg (fun x => x.2.2) hEq
    have hid₁ := cubic_second_diff_id P hdeg (p₁.1.1.1 : ℤ) (p₁.1.1.2 : ℤ)
      (p₁.2.1.1 : ℤ) (p₁.2.1.2 : ℤ) hph₁
    have hid₂ := cubic_second_diff_id P hdeg (p₂.1.1.1 : ℤ) (p₂.1.1.2 : ℤ)
      (p₂.2.1.1 : ℤ) (p₂.2.1.2 : ℤ) hph₂
    rw [hz₁] at hid₁
    rw [hz₂] at hid₂
    have hhd1 : ((p₁.1.1.1 : ℤ) - (p₁.1.1.2 : ℤ)) * ((p₁.1.1.2 : ℤ) - (p₁.2.1.2 : ℤ)) ≠ 0 :=
      mul_ne_zero (by omega) (by omega)
    have hhd2 : ((p₂.1.1.1 : ℤ) - (p₂.1.1.2 : ℤ)) * ((p₂.1.1.2 : ℤ) - (p₂.2.1.2 : ℤ)) ≠ 0 :=
      mul_ne_zero (by omega) (by omega)
    have hlin1 : 3 * P.coeff 3 * ((p₁.1.1.1 : ℤ) + (p₁.2.1.2 : ℤ)) + 2 * P.coeff 2 = 0 := by
      rcases mul_eq_zero.mp hid₁.symm with h0 | hlin
      · exfalso; exact hhd1 h0
      · exact hlin
    have hlin2 : 3 * P.coeff 3 * ((p₂.1.1.1 : ℤ) + (p₂.2.1.2 : ℤ)) + 2 * P.coeff 2 = 0 := by
      rcases mul_eq_zero.mp hid₂.symm with h0 | hlin
      · exfalso; exact hhd2 h0
      · exact hlin
    have hsum_eq : (p₁.1.1.1 : ℤ) + (p₁.2.1.2 : ℤ) = (p₂.1.1.1 : ℤ) + (p₂.2.1.2 : ℤ) :=
      mul_left_cancel₀ (mul_ne_zero (by norm_num) ha0)
        (show (3 : ℤ) * P.coeff 3 * ((p₁.1.1.1 : ℤ) + (p₁.2.1.2 : ℤ)) =
          (3 : ℤ) * P.coeff 3 * ((p₂.1.1.1 : ℤ) + (p₂.2.1.2 : ℤ)) by linarith)
    have hb2 : p₁.2.1.2 = p₂.2.1.2 := by omega
    have hb1 : p₁.2.1.1 = p₂.2.1.1 := by omega
    rcases p₁ with ⟨⟨⟨a1, a2⟩, b1⟩, ⟨⟨c1, c2⟩, d1⟩⟩
    rcases p₂ with ⟨⟨⟨a1', a2'⟩, b1'⟩, ⟨⟨c1', c2'⟩, d1'⟩⟩
    dsimp only at hp1_eq hp2_eq hc hd hb1 hb2
    subst hp1_eq; subst hp2_eq; subst hd; subst hb1; subst hb2; subst hc; rfl
  have hB_le : B.card ≤ 15 * (Ksum + 1) * D * A.card ^ 4 := by
    dsimp [B]
    rw [Finset.card_product, Finset.card_product, Finset.card_range]
    calc
      (Ksum + 1) * A.card * E2_set.card
        ≤ (Ksum + 1) * A.card * (15 * D * A.card ^ 2) :=
          Nat.mul_le_mul_left _ hE2_le
      _ = 15 * (Ksum + 1) * D * A.card ^ 3 := by ring
      _ ≤ 15 * (Ksum + 1) * D * A.card ^ 4 := by
          by_cases hA0 : A.card = 0
          · simp [hA0]
          · have hA1 : 1 ≤ A.card := Nat.pos_of_ne_zero hA0
            have hA34 : A.card ^ 3 ≤ A.card ^ 4 := Nat.pow_le_pow_right hA1 (by decide)
            exact Nat.mul_le_mul_left _ hA34
  exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans hB_le

private theorem e4_sum_eq (P : Polynomial ℤ) (A : Finset ℕ) :
    let T := Fintype.piFinset fun _ : Fin 4 => A
    let w : (Fin 4 → ℕ) → ℤ := fun t => ∑ j : Fin 4, P.eval (t j : ℤ)
    let E4 := (T.product T).filter (fun z => w z.1 = w z.2)
    let diff2 : ((ℕ × ℕ) × (ℕ × ℕ)) → ℤ := fun q =>
      (P.eval (q.1.1 : ℤ) - P.eval (q.1.2 : ℤ)) + (P.eval (q.2.1 : ℤ) - P.eval (q.2.2 : ℤ))
    let A4 := (A ×ˢ A) ×ˢ (A ×ˢ A)
    let S4 (t : ℤ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := A4.filter (fun q => diff2 q = t)
    let Im4 : Finset ℤ := A4.image diff2
    E4.card = ∑ t ∈ Im4, (S4 t).card ^ 2 := by
  intro T w E4 diff2 A4 S4 Im4
  let split4 : ((Fin 4 → ℕ) × (Fin 4 → ℕ)) → ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) :=
    fun z => (((z.1 0, z.2 0), (z.1 1, z.2 1)), ((z.2 2, z.1 2), (z.2 3, z.1 3)))
  have hbij : E4.card = (Im4.sigma (fun t => S4 t ×ˢ S4 t)).card := by
    refine Finset.card_bij (fun z _ => ⟨diff2 (split4 z).1, split4 z⟩) ?_ ?_ ?_
    · intro z hz
      have hzT := (Finset.mem_filter.mp hz).1
      have hzw := (Finset.mem_filter.mp hz).2
      have hz1 := Fintype.mem_piFinset.mp (Finset.mem_product.mp hzT).1
      have hz2 := Fintype.mem_piFinset.mp (Finset.mem_product.mp hzT).2
      have hq1 : (split4 z).1 ∈ A4 := Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨hz1 0, hz2 0⟩, Finset.mem_product.mpr ⟨hz1 1, hz2 1⟩⟩
      have hq2 : (split4 z).2 ∈ A4 := Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨hz2 2, hz1 2⟩, Finset.mem_product.mpr ⟨hz2 3, hz1 3⟩⟩
      have hdiff_eq : diff2 (split4 z).1 = diff2 (split4 z).2 := by
        dsimp [diff2, split4, w] at hzw ⊢
        simp only [Fin.sum_univ_four] at hzw
        linarith
      exact Finset.mem_sigma.mpr ⟨Finset.mem_image.mpr ⟨_, hq1, rfl⟩,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hq1, rfl⟩,
          Finset.mem_filter.mpr ⟨hq2, hdiff_eq.symm⟩⟩⟩
    · intro z₁ _ z₂ _ hEq
      have hs : split4 z₁ = split4 z₂ := eq_of_heq (Sigma.ext_iff.mp hEq).2
      have h1 : z₁.1 = z₂.1 := by
        funext j
        fin_cases j
        · exact congrArg (fun p => p.1.1.1) hs
        · exact congrArg (fun p => p.1.2.1) hs
        · exact congrArg (fun p => p.2.1.2) hs
        · exact congrArg (fun p => p.2.2.2) hs
      have h2 : z₁.2 = z₂.2 := by
        funext j
        fin_cases j
        · exact congrArg (fun p => p.1.1.2) hs
        · exact congrArg (fun p => p.1.2.2) hs
        · exact congrArg (fun p => p.2.1.1) hs
        · exact congrArg (fun p => p.2.2.1) hs
      exact Prod.ext h1 h2
    · intro w₀ hw₀
      rcases Finset.mem_sigma.mp hw₀ with ⟨_, hprod⟩
      rcases Finset.mem_product.mp hprod with ⟨hq1, hq2⟩
      have hq1A := (Finset.mem_filter.mp hq1).1
      have hq1t := (Finset.mem_filter.mp hq1).2
      have hq2A := (Finset.mem_filter.mp hq2).1
      have hq2t := (Finset.mem_filter.mp hq2).2
      let u : Fin 4 → ℕ := fun j => match j with
        | 0 => w₀.2.1.1.1 | 1 => w₀.2.1.2.1 | 2 => w₀.2.2.1.2 | 3 => w₀.2.2.2.2
      let v : Fin 4 → ℕ := fun j => match j with
        | 0 => w₀.2.1.1.2 | 1 => w₀.2.1.2.2 | 2 => w₀.2.2.1.1 | 3 => w₀.2.2.2.1
      refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · refine Fintype.mem_piFinset.mpr fun j => by
          fin_cases j
          · exact (Finset.mem_product.mp (Finset.mem_product.mp hq1A).1).1
          · exact (Finset.mem_product.mp (Finset.mem_product.mp hq1A).2).1
          · exact (Finset.mem_product.mp (Finset.mem_product.mp hq2A).1).2
          · exact (Finset.mem_product.mp (Finset.mem_product.mp hq2A).2).2
      · refine Fintype.mem_piFinset.mpr fun j => by
          fin_cases j
          · exact (Finset.mem_product.mp (Finset.mem_product.mp hq1A).1).2
          · exact (Finset.mem_product.mp (Finset.mem_product.mp hq1A).2).2
          · exact (Finset.mem_product.mp (Finset.mem_product.mp hq2A).1).1
          · exact (Finset.mem_product.mp (Finset.mem_product.mp hq2A).2).1
      · dsimp [w, u, v]
        simp only [Fin.sum_univ_four]
        dsimp [diff2] at hq1t hq2t
        linarith
      · refine Sigma.ext hq1t (heq_of_eq (Prod.ext ?_ ?_))
        · ext <;> rfl
        · ext <;> rfl
  rw [hbij, Finset.card_sigma]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.card_product, sq]

private theorem w8_card_eq (P : Polynomial ℤ) (A : Finset ℕ) :
    let H := (A ×ˢ A).image (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))
    let diff2 : ((ℕ × ℕ) × (ℕ × ℕ)) → ℤ := fun q =>
      (P.eval (q.1.1 : ℤ) - P.eval (q.1.2 : ℤ)) + (P.eval (q.2.1 : ℤ) - P.eval (q.2.2 : ℤ))
    let A4 := (A ×ˢ A) ×ˢ (A ×ˢ A)
    let S4 (t : ℤ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := A4.filter (fun q => diff2 q = t)
    let Im4 : Finset ℤ := A4.image diff2
    let S4h (h t : ℤ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
      (S4 t).filter (fun q => (q.1.1 : ℤ) - (q.1.2 : ℤ) = h)
    let W8 := (A4 ×ˢ A4).filter (fun p =>
      (p.1.1.1 : ℤ) - (p.1.1.2 : ℤ) = (p.2.1.1 : ℤ) - (p.2.1.2 : ℤ) ∧
      diff2 p.1 = diff2 p.2)
    ∑ h ∈ H, ∑ t ∈ Im4, (S4h h t).card ^ 2 = W8.card := by
  intro H diff2 A4 S4 Im4 S4h W8
  have hbij : (H.sigma fun h => Im4.sigma fun t => S4h h t ×ˢ S4h h t).card = W8.card := by
    refine Finset.card_bij (fun x _ => x.2.2) ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨_, hxt⟩
      rcases Finset.mem_sigma.mp hxt with ⟨_, hprod⟩
      rcases Finset.mem_product.mp hprod with ⟨hq1, hq2⟩
      have hq1S := (Finset.mem_filter.mp hq1).1
      have hq1h := (Finset.mem_filter.mp hq1).2
      have hq2S := (Finset.mem_filter.mp hq2).1
      have hq2h := (Finset.mem_filter.mp hq2).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hq1S).1, (Finset.mem_filter.mp hq2S).1⟩,
         hq1h.trans hq2h.symm, (Finset.mem_filter.mp hq1S).2.trans (Finset.mem_filter.mp hq2S).2.symm⟩
    · intro x₁ hx₁ x₂ hx₂ hEq
      rcases Finset.mem_sigma.mp hx₁ with ⟨_, hxt₁⟩
      rcases Finset.mem_sigma.mp hxt₁ with ⟨_, hprod₁⟩
      rcases Finset.mem_product.mp hprod₁ with ⟨hq1₁, _⟩
      rcases Finset.mem_sigma.mp hx₂ with ⟨_, hxt₂⟩
      rcases Finset.mem_sigma.mp hxt₂ with ⟨_, hprod₂⟩
      rcases Finset.mem_product.mp hprod₂ with ⟨hq1₂, _⟩
      have hh1 : x₁.1 = (x₁.2.2.1.1.1 : ℤ) - (x₁.2.2.1.1.2 : ℤ) :=
        (Finset.mem_filter.mp hq1₁).2.symm
      have hh2 : x₂.1 = (x₂.2.2.1.1.1 : ℤ) - (x₂.2.2.1.1.2 : ℤ) :=
        (Finset.mem_filter.mp hq1₂).2.symm
      have ht1 : x₁.2.1 = diff2 x₁.2.2.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq1₁).1).2.symm
      have ht2 : x₂.2.1 = diff2 x₂.2.2.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq1₂).1).2.symm
      have hh_eq : x₁.1 = x₂.1 := by rw [hh1, hh2, hEq]
      have ht_eq : x₁.2.1 = x₂.2.1 := by rw [ht1, ht2, hEq]
      rcases x₁ with ⟨a1, b1, c1⟩
      rcases x₂ with ⟨a2, b2, c2⟩
      dsimp only at hh_eq ht_eq hEq
      subst hh_eq; subst ht_eq; subst hEq; rfl
    · intro p hp
      have hpA := (Finset.mem_filter.mp hp).1
      have hph := (Finset.mem_filter.mp hp).2.1
      have hpt := (Finset.mem_filter.mp hp).2.2
      have hp1A := (Finset.mem_product.mp hpA).1
      have hp2A := (Finset.mem_product.mp hpA).2
      refine ⟨⟨(p.1.1.1 : ℤ) - (p.1.1.2 : ℤ), diff2 p.1, p⟩, ?_, rfl⟩
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_image.mpr ⟨_, (Finset.mem_product.mp hp1A).1, rfl⟩,
         Finset.mem_sigma.mpr ⟨Finset.mem_image.mpr ⟨_, hp1A, rfl⟩,
           Finset.mem_product.mpr
             ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp1A, rfl⟩, rfl⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp2A, hpt.symm⟩, hph.symm⟩⟩⟩⟩
  rw [← hbij, Finset.card_sigma]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.card_sigma]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.card_product, sq]

noncomputable def smallDiffConst (P : Polynomial ℤ) (ε : ℝ) : ℝ :=
  2 * (49 + 30 * ((P.coeff 2).natAbs : ℝ)) *
    ((4 * (∑ i ∈ range 4, (P.coeff i).natAbs) + 1 : ℕ) : ℝ) ^ (ε / 6) + 1

theorem small_diff_branch_bound (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (M : ℕ) (hM : 2 ≤ M) (ε : ℝ) (hε : 0 < ε) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 M)
    (hdiff : (((A ×ˢ A).image (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))).card : ℝ) ≤
      2 * (M : ℝ) ^ (ε / 2) * (A.card : ℝ)) :
    ∀ (C_div : ℝ), 0 < C_div →
      (∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ C_div * (m : ℝ) ^ (ε / 12)) →
      let T := Fintype.piFinset fun _ : Fin 4 => A
      let w : (Fin 4 → ℕ) → ℤ := fun t => ∑ j : Fin 4, P.eval (t j : ℤ)
      (((T.product T).filter (fun z => w z.1 = w z.2)).card : ℝ) ≤
        smallDiffConst P ε * C_div ^ 2 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
  intro C_div hCdiv_pos hdiv T w
  let Kp : ℕ := 4 * (∑ i ∈ range 4, (P.coeff i).natAbs) + 1
  have hKp_pos : 1 ≤ Kp := by dsimp [Kp]; omega
  let C_const : ℝ := 2 * (49 + 30 * ((P.coeff 2).natAbs : ℝ)) * (Kp : ℝ) ^ (ε / 6)
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  let D_top : ℝ := C_div * (Kp : ℝ) ^ (ε / 12) * (M : ℝ) ^ (ε / 4)
  have hD_bound : ∀ j : ℕ, 1 ≤ j → j ≤ Kp * M ^ 3 → (j.divisors.card : ℝ) ≤ D_top := by
    intro j hj1 hjM
    have h1 := hdiv j hj1
    have hjR : (j : ℝ) ≤ (Kp : ℝ) * (M : ℝ) ^ 3 := by exact_mod_cast hjM
    have hexp : (j : ℝ) ^ (ε / 12) ≤ ((Kp : ℝ) * (M : ℝ) ^ 3) ^ (ε / 12) :=
      Real.rpow_le_rpow (by positivity) hjR (by positivity)
    have hpow : ((Kp : ℝ) * (M : ℝ) ^ 3) ^ (ε / 12) = (Kp : ℝ) ^ (ε / 12) * (M : ℝ) ^ (ε / 4) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (M : ℝ) 3,
        ← Real.rpow_mul hMpos.le]
      ring_nf
    calc
      (j.divisors.card : ℝ) ≤ C_div * (j : ℝ) ^ (ε / 12) := h1
      _ ≤ C_div * ((Kp : ℝ) ^ (ε / 12) * (M : ℝ) ^ (ε / 4)) :=
          mul_le_mul_of_nonneg_left (hexp.trans_eq hpow) hCdiv_pos.le
      _ = D_top := by ring
  have hD_top_ge1 : 1 ≤ D_top := by
    have h1 := hD_bound 1 (le_refl 1) (Nat.mul_pos hKp_pos (Nat.pow_pos hM1))
    simp only [Nat.divisors_one, Finset.card_singleton, Nat.cast_one] at h1
    exact h1
  let D : ℕ := Nat.floor D_top
  have hD_pos : 1 ≤ D := Nat.le_floor hD_top_ge1
  have hD_le : ∀ j : ℕ, 1 ≤ j → j ≤ Kp * M ^ 3 → j.divisors.card ≤ D := fun j hj1 hjM =>
    Nat.le_floor (hD_bound j hj1 hjM)
  have hD_fourth : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * (∑ i ∈ range 4, (P.coeff i).natAbs * M ^ 3) + 1 →
      j.divisors.card ≤ D := by
    intro j hj1 hjM
    have hsum : ∑ i ∈ range 4, (P.coeff i).natAbs * M ^ 3 =
        (∑ i ∈ range 4, (P.coeff i).natAbs) * M ^ 3 := by rw [← Finset.sum_mul]
    have hM3 : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M hM1
    have hjM' : j ≤ Kp * M ^ 3 := by
      rw [hsum] at hjM
      dsimp [Kp]
      nlinarith
    exact hD_le j hj1 hjM'
  let E4 := (T.product T).filter (fun z => w z.1 = w z.2)
  let H := (A ×ˢ A).image (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))
  let diff2 : ((ℕ × ℕ) × (ℕ × ℕ)) → ℤ := fun q =>
    (P.eval (q.1.1 : ℤ) - P.eval (q.1.2 : ℤ)) + (P.eval (q.2.1 : ℤ) - P.eval (q.2.2 : ℤ))
  let A4 := (A ×ˢ A) ×ˢ (A ×ˢ A)
  let S4 (t : ℤ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := A4.filter (fun q => diff2 q = t)
  let Im4 : Finset ℤ := A4.image diff2
  have hE4_sum : E4.card = ∑ t ∈ Im4, (S4 t).card ^ 2 := e4_sum_eq P A
  let S4h (h t : ℤ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    (S4 t).filter (fun q => (q.1.1 : ℤ) - (q.1.2 : ℤ) = h)
  have hS4_split (t : ℤ) : (S4 t).card = ∑ h ∈ H, (S4h h t).card := by
    have hdisj : (S4 t) = H.biUnion (fun h => S4h h t) := by
      ext q
      simp only [Finset.mem_biUnion, S4h, Finset.mem_filter]
      constructor
      · intro hq
        have hqA := (Finset.mem_filter.mp hq).1
        have hq1 := (Finset.mem_product.mp hqA).1
        exact ⟨_, Finset.mem_image.mpr ⟨_, hq1, rfl⟩, hq, rfl⟩
      · rintro ⟨h, _, hq, _⟩
        exact hq
    rw [hdisj, Finset.card_biUnion]
    intro h₁ _ h₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    have e1 := (Finset.mem_filter.mp hq₁).2
    have e2 := (Finset.mem_filter.mp hq₂).2
    exact hne (e1.symm.trans e2)
  have hCS : (E4.card : ℝ) ≤ (H.card : ℝ) * ∑ h ∈ H, ∑ t ∈ Im4, ((S4h h t).card : ℝ) ^ 2 := by
    have hsum1 : (E4.card : ℝ) = ∑ t ∈ Im4, (∑ h ∈ H, ((S4h h t).card : ℝ)) ^ 2 := by
      rw [hE4_sum]
      push_cast
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hS4_split t]
      push_cast
      rfl
    rw [hsum1]
    have hle_sum : ∑ t ∈ Im4, (∑ h ∈ H, ((S4h h t).card : ℝ)) ^ 2 ≤
        ∑ t ∈ Im4, (H.card : ℝ) * ∑ h ∈ H, ((S4h h t).card : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro t _
      exact sq_sum_le_card_mul_sum_sq
    calc
      _ ≤ ∑ t ∈ Im4, (H.card : ℝ) * ∑ h ∈ H, ((S4h h t).card : ℝ) ^ 2 := hle_sum
      _ = (H.card : ℝ) * ∑ t ∈ Im4, ∑ h ∈ H, ((S4h h t).card : ℝ) ^ 2 := by
          rw [← Finset.mul_sum]
      _ = (H.card : ℝ) * ∑ h ∈ H, ∑ t ∈ Im4, ((S4h h t).card : ℝ) ^ 2 := by
          rw [Finset.sum_comm]
  let W8 := (A4 ×ˢ A4).filter (fun p =>
    (p.1.1.1 : ℤ) - (p.1.1.2 : ℤ) = (p.2.1.1 : ℤ) - (p.2.1.2 : ℤ) ∧
    diff2 p.1 = diff2 p.2)
  have hW8_eq : ∑ h ∈ H, ∑ t ∈ Im4, (S4h h t).card ^ 2 = W8.card := w8_card_eq P A
  let W1 := W8.filter (fun p => p.1.1.1 = p.1.1.2)
  let W2 := W8.filter (fun p => p.1.1.1 ≠ p.1.1.2 ∧ p.1.1.2 = p.2.1.2)
  let W3 := W8.filter (fun p => p.1.1.1 ≠ p.1.1.2 ∧ p.1.1.2 ≠ p.2.1.2 ∧
    (P.eval (p.1.1.1 : ℤ) - P.eval (p.1.1.2 : ℤ)) -
      (P.eval (p.2.1.1 : ℤ) - P.eval (p.2.1.2 : ℤ)) ≠ 0)
  let W4 := W8.filter (fun p => p.1.1.1 ≠ p.1.1.2 ∧ p.1.1.2 ≠ p.2.1.2 ∧
    (P.eval (p.1.1.1 : ℤ) - P.eval (p.1.1.2 : ℤ)) -
      (P.eval (p.2.1.1 : ℤ) - P.eval (p.2.1.2 : ℤ)) = 0)
  have hW_sub : W8 ⊆ W1 ∪ W2 ∪ W3 ∪ W4 := by
    intro p hp
    by_cases h1 : p.1.1.1 = p.1.1.2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hp, h1⟩)))
    · by_cases h2 : p.1.1.2 = p.2.1.2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hp, h1, h2⟩)))
      · by_cases h3 : (P.eval (p.1.1.1 : ℤ) - P.eval (p.1.1.2 : ℤ)) -
            (P.eval (p.2.1.1 : ℤ) - P.eval (p.2.1.2 : ℤ)) ≠ 0
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hp, h1, h2, h3⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hp, h1, h2, not_ne_iff.mp h3⟩)
  let E2_set := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q =>
    P.eval (q.1.1 : ℤ) - P.eval (q.1.2 : ℤ) =
      P.eval (q.2.1 : ℤ) - P.eval (q.2.2 : ℤ))
  have hE2_le : E2_set.card ≤ 15 * D * A.card ^ 2 :=
    fourth_moment_bound P hdeg M hM1 A hA D hD_pos hD_fourth
  have ha0 : P.coeff 3 ≠ 0 := by
    have hP0 : P ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
    simpa [Polynomial.leadingCoeff, hdeg] using Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hE2_def : ∀ q, q ∈ E2_set ↔ q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) ∧
      P.eval (q.1.1 : ℤ) - P.eval (q.1.2 : ℤ) = P.eval (q.2.1 : ℤ) - P.eval (q.2.2 : ℤ) :=
    fun q => Finset.mem_filter
  have hW1 : W1.card ≤ 15 * D * A.card ^ 4 := by
    refine w1_card_le P A D W1 (fun p hp => ?_) E2_set hE2_def hE2_le
    have hpW := (Finset.mem_filter.mp hp).1
    have hp1 := (Finset.mem_filter.mp hp).2
    have hpA := (Finset.mem_filter.mp hpW).1
    have hp1A := (Finset.mem_product.mp hpA).1
    have hp2A := (Finset.mem_product.mp hpA).2
    exact ⟨(Finset.mem_product.mp (Finset.mem_product.mp hp1A).1).1,
      (Finset.mem_product.mp (Finset.mem_product.mp hp1A).1).2,
      (Finset.mem_product.mp hp1A).2,
      (Finset.mem_product.mp (Finset.mem_product.mp hp2A).1).1,
      (Finset.mem_product.mp (Finset.mem_product.mp hp2A).1).2,
      (Finset.mem_product.mp hp2A).2,
      hp1, (Finset.mem_filter.mp hpW).2.1, (Finset.mem_filter.mp hpW).2.2⟩
  have hW2 : W2.card ≤ 15 * D * A.card ^ 4 := by
    refine w2_card_le P A D W2 (fun p hp => ?_) E2_set hE2_def hE2_le
    have hpW := (Finset.mem_filter.mp hp).1
    have hp2 := (Finset.mem_filter.mp hp).2
    have hpA := (Finset.mem_filter.mp hpW).1
    have hp1A := (Finset.mem_product.mp hpA).1
    have hp2A := (Finset.mem_product.mp hpA).2
    exact ⟨(Finset.mem_product.mp hp1A).1, (Finset.mem_product.mp hp1A).2,
      (Finset.mem_product.mp hp2A).2, hp2.2,
      (Finset.mem_filter.mp hpW).2.1, (Finset.mem_filter.mp hpW).2.2⟩
  have hW3 : W3.card ≤ 4 * D ^ 2 * A.card ^ 4 := by
    refine w3_card_le P hdeg ha0 M hM1 A hA D Kp rfl hD_le W3 (fun p hp => ?_)
    have hpW := (Finset.mem_filter.mp hp).1
    have hp3 := (Finset.mem_filter.mp hp).2
    have hpA := (Finset.mem_filter.mp hpW).1
    have hp1A := (Finset.mem_product.mp hpA).1
    have hp2A := (Finset.mem_product.mp hpA).2
    exact ⟨(Finset.mem_product.mp hp1A).2, (Finset.mem_product.mp hp2A).2,
      hp3.1, hp3.2.1, (Finset.mem_filter.mp hpW).2.1, (Finset.mem_filter.mp hpW).2.2, hp3.2.2⟩
  have hW4 : W4.card ≤ 15 * (2 * (P.coeff 2).natAbs + 1) * D * A.card ^ 4 := by
    refine w4_card_le P hdeg ha0 A D W4 (fun p hp => ?_) E2_set hE2_def hE2_le
    have hpW := (Finset.mem_filter.mp hp).1
    have hp4 := (Finset.mem_filter.mp hp).2
    have hpA := (Finset.mem_filter.mp hpW).1
    have hp1A := (Finset.mem_product.mp hpA).1
    have hp2A := (Finset.mem_product.mp hpA).2
    exact ⟨(Finset.mem_product.mp (Finset.mem_product.mp hp1A).1).2,
      (Finset.mem_product.mp hp1A).2, (Finset.mem_product.mp hp2A).2,
      hp4.1, hp4.2.1, (Finset.mem_filter.mp hpW).2.1, (Finset.mem_filter.mp hpW).2.2, hp4.2.2⟩
  have hW8_le : W8.card ≤ (49 + 30 * (P.coeff 2).natAbs) * D ^ 2 * A.card ^ 4 := by
    have h15_D2 : 15 * D ≤ 15 * D ^ 2 := Nat.mul_le_mul_left 15 (by nlinarith [hD_pos])
    have h15k_D2 : 15 * (2 * (P.coeff 2).natAbs + 1) * D ≤
        (30 * (P.coeff 2).natAbs + 15) * D ^ 2 := by
      have hD2 : D ≤ D ^ 2 := by nlinarith [hD_pos]
      calc
        15 * (2 * (P.coeff 2).natAbs + 1) * D
          = (30 * (P.coeff 2).natAbs + 15) * D := by ring
        _ ≤ (30 * (P.coeff 2).natAbs + 15) * D ^ 2 := Nat.mul_le_mul_left _ hD2
    calc
      W8.card ≤ (W1 ∪ W2 ∪ W3 ∪ W4).card := Finset.card_le_card hW_sub
      _ ≤ (W1 ∪ W2 ∪ W3).card + W4.card := Finset.card_union_le _ _
      _ ≤ ((W1 ∪ W2).card + W3.card) + W4.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ (W1.card + W2.card + W3.card) + W4.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
      _ ≤ (15 * D * A.card ^ 4 + 15 * D * A.card ^ 4 + 4 * D ^ 2 * A.card ^ 4) +
          15 * (2 * (P.coeff 2).natAbs + 1) * D * A.card ^ 4 :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hW1 hW2) hW3) hW4
      _ ≤ (15 * D ^ 2 * A.card ^ 4 + 15 * D ^ 2 * A.card ^ 4 + 4 * D ^ 2 * A.card ^ 4) +
          (30 * (P.coeff 2).natAbs + 15) * D ^ 2 * A.card ^ 4 := by
          gcongr
      _ = (49 + 30 * (P.coeff 2).natAbs) * D ^ 2 * A.card ^ 4 := by ring
  have hW8_real : (W8.card : ℝ) ≤
      (49 + 30 * ((P.coeff 2).natAbs : ℝ)) * D_top ^ 2 * (A.card : ℝ) ^ 4 := by
    have h1 : (W8.card : ℝ) ≤ (49 + 30 * ((P.coeff 2).natAbs : ℝ)) * (D : ℝ) ^ 2 * (A.card : ℝ) ^ 4 := by
      exact_mod_cast hW8_le
    have hD_le_top : (D : ℝ) ≤ D_top := Nat.floor_le (by linarith : 0 ≤ D_top)
    have hD2_le : (D : ℝ) ^ 2 ≤ D_top ^ 2 := pow_le_pow_left₀ (by positivity) hD_le_top 2
    calc
      (W8.card : ℝ) ≤ (49 + 30 * ((P.coeff 2).natAbs : ℝ)) * (D : ℝ) ^ 2 * (A.card : ℝ) ^ 4 := h1
      _ ≤ (49 + 30 * ((P.coeff 2).natAbs : ℝ)) * D_top ^ 2 * (A.card : ℝ) ^ 4 := by gcongr
  have hD_top2 : D_top ^ 2 = C_div ^ 2 * (Kp : ℝ) ^ (ε / 6) * (M : ℝ) ^ (ε / 2) := by
    dsimp [D_top]
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((Kp : ℝ) ^ (ε / 12)) 2,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ Kp),
      ← Real.rpow_natCast ((M : ℝ) ^ (ε / 4)) 2,
      ← Real.rpow_mul hMpos.le]
    ring_nf
  have hsum_W8 : (∑ h ∈ H, ∑ t ∈ Im4, ((S4h h t).card : ℝ) ^ 2) = (W8.card : ℝ) := by
    exact_mod_cast hW8_eq
  calc
    (E4.card : ℝ) ≤ (H.card : ℝ) * ∑ h ∈ H, ∑ t ∈ Im4, ((S4h h t).card : ℝ) ^ 2 := hCS
    _ = (H.card : ℝ) * (W8.card : ℝ) := by rw [hsum_W8]
    _ ≤ (2 * (M : ℝ) ^ (ε / 2) * (A.card : ℝ)) *
        ((49 + 30 * ((P.coeff 2).natAbs : ℝ)) * D_top ^ 2 * (A.card : ℝ) ^ 4) := by
        gcongr
    _ = C_const * C_div ^ 2 * ((M : ℝ) ^ (ε / 2) * (M : ℝ) ^ (ε / 2)) * (A.card : ℝ) ^ 5 := by
        rw [hD_top2]
        dsimp [C_const]
        ring
    _ = C_const * C_div ^ 2 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
        rw [← Real.rpow_add hMpos, add_halves]
    _ ≤ (C_const + 1) * C_div ^ 2 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
        have hC : C_const ≤ C_const + 1 := by linarith
        gcongr

end Conjectures.Cuts.Task8602eac833432e418e0cb523_aux

theorem Conjectures.Cuts.Task8602eac833432e418e0cb523 : (∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : ℕ := (Finset.image (fun (x10 : ℕ × ℕ) => (↑x10.1 : ℤ) - (↑x10.2 : ℤ)) (x8 ×ˢ x8)).card;                   have x11 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x8;                   have x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12 x13) : ℤ) x1;                   have x13 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Fin (4 : ℕ) × Fin (4 : ℕ)), x13.1 x14.1 ≠ x13.2 x14.2};                   have x14 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x14 ∈ x13 | ∀ (x15 x16 : Fin (4 : ℕ) × Fin (4 : ℕ)), x15.1 ≠ x15.2 → x16.1 ≠ x16.2 → x14.1 x15.1 + x14.1 x15.2 ≠ x14.2 x16.1 + x14.2 x16.2 ∧ x14.1 x15.1 ^ (2 : ℕ) + x14.1 x15.2 ^ (2 : ℕ) ≠ x14.2 x16.1 ^ (2 : ℕ) + x14.2 x16.2 ^ (2 : ℕ)};                   have x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Finset ℕ := fun (x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => Finset.image x15.1 Finset.univ ∪ Finset.image x15.2 Finset.univ;                   (↑x10 : ℝ) ≤ (2 : ℝ) * (↑x6 : ℝ) ^ (x3 / (2 : ℝ)) * (↑x8.card : ℝ) ∨ (↑x8.card : ℝ) ≤ (↑x6 : ℝ) ^ (x3 / (2 : ℝ)) → (↑{x17 ∈ x14 | (7 : ℕ) ≤ (x15 x17).card}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (5 : ℕ)) := by
  intro P hdeg ε hε
  obtain ⟨Cdiv, hCdiv_pos, hdiv⟩ :=
    Conjectures.Cuts.Task8602eac833432e418e0cb523_aux.divisor_bound (show 0 < ε / 12 by linarith)
  let Kp : ℕ := 4 * (∑ i ∈ Finset.range 4, (P.coeff i).natAbs) + 1
  let C_small : ℝ := 2 * (49 + 30 * ((P.coeff 2).natAbs : ℝ)) * (Kp : ℝ) ^ (ε / 6) + 1
  let C_tot : ℝ := max 3 (C_small * Cdiv ^ 2)
  refine ⟨C_tot, by positivity, fun M hM A hA => ?_⟩
  dsimp only
  intro hcase
  let T := Fintype.piFinset fun _ : Fin 4 => A
  let w : (Fin 4 → ℕ) → ℤ := fun t => ∑ j : Fin 4, P.eval (t j : ℤ)
  let E4 := (T.product T).filter (fun z => w z.1 = w z.2)
  have hsub : {x17 ∈ {x14 ∈ {x13 ∈ T.product T | w x13.1 = w x13.2 ∧ ∀ q : Fin 4 × Fin 4, x13.1 q.1 ≠ x13.2 q.2} |
      ∀ (x15 x16 : Fin 4 × Fin 4), x15.1 ≠ x15.2 → x16.1 ≠ x16.2 →
        x14.1 x15.1 + x14.1 x15.2 ≠ x14.2 x16.1 + x14.2 x16.2 ∧
        x14.1 x15.1 ^ 2 + x14.1 x15.2 ^ 2 ≠ x14.2 x16.1 ^ 2 + x14.2 x16.2 ^ 2} |
      7 ≤ (Finset.image x17.1 Finset.univ ∪ Finset.image x17.2 Finset.univ).card} ⊆ E4 := by
    intro z hz
    have hz1 := (Finset.mem_filter.mp hz).1
    have hz2 := (Finset.mem_filter.mp hz1).1
    have hz3 := (Finset.mem_filter.mp hz2).1
    exact Finset.mem_filter.mpr ⟨hz3, (Finset.mem_filter.mp hz2).2.1⟩
  have hcard_le : ({x17 ∈ {x14 ∈ {x13 ∈ T.product T | w x13.1 = w x13.2 ∧ ∀ q : Fin 4 × Fin 4, x13.1 q.1 ≠ x13.2 q.2} |
      ∀ (x15 x16 : Fin 4 × Fin 4), x15.1 ≠ x15.2 → x16.1 ≠ x16.2 →
        x14.1 x15.1 + x14.1 x15.2 ≠ x14.2 x16.1 + x14.2 x16.2 ∧
        x14.1 x15.1 ^ 2 + x14.1 x15.2 ^ 2 ≠ x14.2 x16.1 ^ 2 + x14.2 x16.2 ^ 2} |
      7 ≤ (Finset.image x17.1 Finset.univ ∪ Finset.image x17.2 Finset.univ).card}.card : ℝ) ≤
      (E4.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  rcases hcase with hdiff | hsparse
  · have hE4 :=
      Conjectures.Cuts.Task8602eac833432e418e0cb523_aux.small_diff_branch_bound
        P hdeg M hM ε hε A hA hdiff Cdiv hCdiv_pos hdiv
    have hC_eq : Conjectures.Cuts.Task8602eac833432e418e0cb523_aux.smallDiffConst P ε = C_small := rfl
    rw [hC_eq] at hE4
    have hMpos : (0 : ℝ) ≤ (M : ℝ) ^ ε := by positivity
    have hA5 : (0 : ℝ) ≤ (A.card : ℝ) ^ 5 := by positivity
    have hle : C_small * Cdiv ^ 2 ≤ C_tot := le_max_right _ _
    exact hcard_le.trans (hE4.trans (by gcongr))
  · have hE4 :=
      Conjectures.Cuts.Task8602eac833432e418e0cb523_aux.sparse_branch_bound
        P hdeg M hM ε hε A hsparse
    have hMpos : (0 : ℝ) ≤ (M : ℝ) ^ ε := by positivity
    have hA5 : (0 : ℝ) ≤ (A.card : ℝ) ^ 5 := by positivity
    have hle : (3 : ℝ) ≤ C_tot := le_max_left _ _
    exact hcard_le.trans (hE4.trans (by gcongr))
