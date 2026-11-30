import Mathlib

namespace GoldbachCubicSigned3Proof

open Finset Polynomial
open scoped BigOperators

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

private theorem divisor_bound {δ : ℝ} (hδ : 0 < δ) :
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

private theorem cubic_depress (a b c e x : ℤ) :
    27 * a ^ 2 * (a * x ^ 3 + b * x ^ 2 + c * x + e) =
      (3 * a * x + b) ^ 3 + (9 * a * c - 3 * b ^ 2) * (3 * a * x + b) +
        (27 * a ^ 2 * e - 9 * a * b * c + 2 * b ^ 3) := by
  ring

private theorem cubic_eval_eq (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (x : ℤ) :
    P.eval x = P.coeff 3 * x ^ 3 + P.coeff 2 * x ^ 2 + P.coeff 1 * x + P.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range, hdeg]
  simp [Finset.sum_range_succ]
  ring

private theorem triple_sum_cube_id (u v w : ℤ) :
    (u + v + w) ^ 3 - (u ^ 3 + v ^ 3 + w ^ 3) = 3 * (u + v) * (v + w) * (w + u) := by
  ring

def concatFin8 (u v : Fin 4 → ℕ) (i : Fin 8) : ℕ :=
  if h : i.val < 4 then u ⟨i.val, h⟩ else v ⟨i.val - 4, by omega⟩

def sigmaFin8 (i : Fin 8) : ℤ :=
  if i.val < 4 then 1 else -1

private theorem sigmaFin8_sq (i : Fin 8) : sigmaFin8 i ^ 2 = 1 := by
  fin_cases i <;> decide

private theorem sigmaFin8_cube (i : Fin 8) : sigmaFin8 i ^ 3 = sigmaFin8 i := by
  fin_cases i <;> decide

private theorem sigmaFin8_pm (i : Fin 8) : sigmaFin8 i = 1 ∨ sigmaFin8 i = -1 := by
  fin_cases i <;> decide

private theorem sigmaFin8_ne_zero (i : Fin 8) : sigmaFin8 i ≠ 0 := by
  fin_cases i <;> decide

private theorem sigmaFin8_sum_zero : (∑ i : Fin 8, sigmaFin8 i) = 0 := by
  decide

private theorem sum_concatFin8 (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) (f : ℕ → ℤ) :
    (∑ i : Fin 8, sigmaFin8 i * f (concatFin8 z.1 z.2 i)) =
      (∑ j : Fin 4, f (z.1 j)) - (∑ j : Fin 4, f (z.2 j)) := by
  simp only [Fin.sum_univ_eight, Fin.sum_univ_four, sigmaFin8, concatFin8]
  norm_num
  ring

private theorem injective_concatFin8_of_card8 (z : (Fin 4 → ℕ) × (Fin 4 → ℕ))
    (hcard : (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card = 8) :
    Function.Injective (concatFin8 z.1 z.2) := by
  have himg : Finset.image (concatFin8 z.1 z.2) Finset.univ =
      Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨i, rfl⟩
      dsimp [concatFin8]
      split_ifs with hi
      · left; exact ⟨⟨i.val, hi⟩, rfl⟩
      · right; exact ⟨⟨i.val - 4, by omega⟩, rfl⟩
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · refine ⟨⟨j.val, by omega⟩, ?_⟩
        simp [concatFin8, j.isLt]
      · refine ⟨⟨j.val + 4, by omega⟩, ?_⟩
        simp [concatFin8]
  have h8 : (Finset.image (concatFin8 z.1 z.2) Finset.univ).card = (Finset.univ : Finset (Fin 8)).card := by
    rw [himg, hcard, Finset.card_fin]
  have hinjOn : Set.InjOn (concatFin8 z.1 z.2) (↑(Finset.univ : Finset (Fin 8)) : Set (Fin 8)) :=
    Finset.card_image_iff.mp h8
  intro i j hij
  exact hinjOn (by simp) (by simp) hij

private theorem eq_of_concatFin8_eq (z₁ z₂ : (Fin 4 → ℕ) × (Fin 4 → ℕ))
    (h : concatFin8 z₁.1 z₁.2 = concatFin8 z₂.1 z₂.2) : z₁ = z₂ := by
  have hu : z₁.1 = z₂.1 := by
    funext j
    have hij := congrFun h ⟨j.val, by omega⟩
    simpa [concatFin8, j.isLt] using hij
  have hv : z₁.2 = z₂.2 := by
    funext j
    have hij := congrFun h ⟨j.val + 4, by omega⟩
    simpa [concatFin8] using hij
  exact Prod.ext hu hv

def pick3 (π : Equiv.Perm (Fin 8)) (r : Fin 3) : Fin 8 := π (Fin.castAdd 5 r)

def rest5 (π : Equiv.Perm (Fin 8)) (m : Fin 5) : Fin 8 := π (Fin.natAdd 3 m)

private theorem sum_perm_split (π : Equiv.Perm (Fin 8)) (g : Fin 8 → ℤ) :
    (∑ i : Fin 8, g i) = (∑ r : Fin 3, g (pick3 π r)) + (∑ m : Fin 5, g (rest5 π m)) := by
  rw [← Equiv.sum_comp π g]
  exact Fin.sum_univ_add (fun t : Fin (3 + 5) => g (π t))

private theorem eq_of_pick3_rest5_eq (π : Equiv.Perm (Fin 8)) (v₁ v₂ : Fin 8 → ℕ)
    (hp : ∀ r : Fin 3, v₁ (pick3 π r) = v₂ (pick3 π r))
    (hr : ∀ m : Fin 5, v₁ (rest5 π m) = v₂ (rest5 π m)) : v₁ = v₂ := by
  funext i
  have ht_eq : π (π.symm i) = i := π.apply_symm_apply i
  rw [← ht_eq]
  set t : Fin 8 := π.symm i
  by_cases ht : t.val < 3
  · have hcast : Fin.castAdd 5 (⟨t.val, ht⟩ : Fin 3) = t := Fin.ext (by simp)
    simpa [pick3, hcast] using hp ⟨t.val, ht⟩
  · have hnat : Fin.natAdd 3 (⟨t.val - 3, by omega⟩ : Fin 5) = t := by
      apply Fin.ext
      simp only [Fin.val_natAdd]
      omega
    simpa [rest5, hnat] using hr ⟨t.val - 3, by omega⟩

private theorem pair_eq_of_u_relation (π : Equiv.Perm (Fin 8)) (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (_ha0 : P.coeff 3 ≠ 0)
    (z : (Fin 4 → ℕ) × (Fin 4 → ℕ))
    (hPsum : ∑ j : Fin 4, P.eval (z.1 j : ℤ) = ∑ j : Fin 4, P.eval (z.2 j : ℤ))
    (G : (Fin 5 → ℕ) → ℤ)
    (hG : (∑ r : Fin 3, sigmaFin8 (pick3 π r) * (concatFin8 z.1 z.2 (pick3 π r) : ℤ)) =
      G (fun m => concatFin8 z.1 z.2 (rest5 π m))) :
    let a := P.coeff 3
    let b := P.coeff 2
    let c := P.coeff 1
    let lam := 9 * a * c - 3 * b ^ 2
    let zf := fun x : ℕ => 3 * a * (x : ℤ) + b
    let v := concatFin8 z.1 z.2
    let w : Fin 5 → ℕ := fun m => v (rest5 π m)
    let S := 3 * a * G w + b * (∑ r : Fin 3, sigmaFin8 (pick3 π r))
    let T := -(∑ m : Fin 5, (sigmaFin8 (rest5 π m) * zf (w m)) ^ 3) -
      lam * (S + ∑ m : Fin 5, sigmaFin8 (rest5 π m) * zf (w m))
    ((∑ r : Fin 3, sigmaFin8 (pick3 π r) * zf (v (pick3 π r))) = S) ∧
    ((∑ r : Fin 3, (sigmaFin8 (pick3 π r) * zf (v (pick3 π r))) ^ 3) = T) := by
  intro a b c lam zf v w S T
  have hS : (∑ r : Fin 3, sigmaFin8 (pick3 π r) * zf (v (pick3 π r))) = S := by
    calc
      ∑ r : Fin 3, sigmaFin8 (pick3 π r) * zf (v (pick3 π r))
        = ∑ r : Fin 3, (3 * a * (sigmaFin8 (pick3 π r) * (v (pick3 π r) : ℤ)) +
            b * sigmaFin8 (pick3 π r)) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          dsimp [zf]; ring
      _ = 3 * a * (∑ r : Fin 3, sigmaFin8 (pick3 π r) * (v (pick3 π r) : ℤ)) +
            b * (∑ r : Fin 3, sigmaFin8 (pick3 π r)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = S := by
          dsimp [S, v, w] at hG ⊢
          rw [hG]
  refine ⟨hS, ?_⟩
  let e : ℤ := P.coeff 0
  let mu : ℤ := 27 * a ^ 2 * e - 9 * a * b * c + 2 * b ^ 3
  have hP0 : (∑ i : Fin 8, sigmaFin8 i * P.eval (v i : ℤ)) = 0 := by
    rw [sum_concatFin8 z (fun x => P.eval (x : ℤ))]
    linarith
  have hdep (i : Fin 8) :
      sigmaFin8 i * (27 * a ^ 2 * P.eval (v i : ℤ)) =
        (sigmaFin8 i * zf (v i)) ^ 3 + lam * (sigmaFin8 i * zf (v i)) + sigmaFin8 i * mu := by
    have heq := cubic_depress a b c e (v i : ℤ)
    rw [← cubic_eval_eq P hdeg (v i : ℤ)] at heq
    have hsq := sigmaFin8_sq i
    have hcu := sigmaFin8_cube i
    calc
      sigmaFin8 i * (27 * a ^ 2 * P.eval (v i : ℤ))
        = sigmaFin8 i * (zf (v i) ^ 3 + lam * zf (v i) + mu) := by
          dsimp [zf, lam, mu]; rw [heq]
      _ = (sigmaFin8 i * zf (v i) ^ 3) + lam * (sigmaFin8 i * zf (v i)) + sigmaFin8 i * mu := by ring
      _ = (sigmaFin8 i ^ 3 * zf (v i) ^ 3) + lam * (sigmaFin8 i * zf (v i)) + sigmaFin8 i * mu := by
          rw [hcu]
      _ = (sigmaFin8 i * zf (v i)) ^ 3 + lam * (sigmaFin8 i * zf (v i)) + sigmaFin8 i * mu := by ring
  have htot :
      (∑ i : Fin 8, ((sigmaFin8 i * zf (v i)) ^ 3 + lam * (sigmaFin8 i * zf (v i)))) = 0 := by
    have h27 : (∑ i : Fin 8, sigmaFin8 i * (27 * a ^ 2 * P.eval (v i : ℤ))) = 0 := by
      calc
        ∑ i : Fin 8, sigmaFin8 i * (27 * a ^ 2 * P.eval (v i : ℤ))
          = 27 * a ^ 2 * (∑ i : Fin 8, sigmaFin8 i * P.eval (v i : ℤ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hP0, mul_zero]
    have hsum_mu : (∑ i : Fin 8, sigmaFin8 i * mu) = 0 := by
      rw [← Finset.sum_mul, sigmaFin8_sum_zero, zero_mul]
    have h27' :
        (∑ i : Fin 8, ((sigmaFin8 i * zf (v i)) ^ 3 + lam * (sigmaFin8 i * zf (v i)))) +
          (∑ i : Fin 8, sigmaFin8 i * mu) = 0 := by
      calc
        _ = ∑ i : Fin 8, (((sigmaFin8 i * zf (v i)) ^ 3 + lam * (sigmaFin8 i * zf (v i))) + sigmaFin8 i * mu) := by
            rw [← Finset.sum_add_distrib]
        _ = ∑ i : Fin 8, sigmaFin8 i * (27 * a ^ 2 * P.eval (v i : ℤ)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            linarith [hdep i]
        _ = 0 := h27
    linarith
  have hsplit3 := sum_perm_split π (fun i => (sigmaFin8 i * zf (v i)) ^ 3)
  have hsplit1 := sum_perm_split π (fun i => sigmaFin8 i * zf (v i))
  have hlin_sum : (∑ i : Fin 8, (sigmaFin8 i * zf (v i)) ^ 3) +
      lam * (∑ i : Fin 8, sigmaFin8 i * zf (v i)) = 0 := by
    rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact htot
  rw [hsplit3, hsplit1, hS] at hlin_sum
  dsimp [T, w]
  linarith

theorem bounded_signed3_cubic_bound (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (π : Equiv.Perm (Fin 8)) (G : (Fin 5 → ℕ) → ℤ),
      ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
        let T := Fintype.piFinset fun _ : Fin 4 => A
        let U := fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) => Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ
        ((T.product T).filter (fun z =>
          (∑ j : Fin 4, P.eval (z.1 j : ℤ) = ∑ j : Fin 4, P.eval (z.2 j : ℤ)) ∧
          (U z).card = 8 ∧
          (∑ r : Fin 3, sigmaFin8 (pick3 π r) * (concatFin8 z.1 z.2 (pick3 π r) : ℤ)) =
            G (fun m => concatFin8 z.1 z.2 (rest5 π m)))).card ≤
          C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
  have ha0 : P.coeff 3 ≠ 0 := by
    have hp0 : P ≠ 0 := fun h => by simp [h] at hdeg
    rw [← hdeg]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp0
  let a : ℤ := P.coeff 3
  let b : ℤ := P.coeff 2
  let c : ℤ := P.coeff 1
  let lam : ℤ := 9 * a * c - 3 * b ^ 2
  let zf : ℕ → ℤ := fun x => 3 * a * (x : ℤ) + b
  let δ : ℝ := ε / 18
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨Cd, hCd, hdiv⟩ := divisor_bound hδ
  let K : ℝ := 1 + 3 * |(a : ℝ)| + |(b : ℝ)|
  let L : ℝ := 3000 * K ^ 3
  let C1 : ℝ := 4 * Cd ^ 2 * L ^ (2 * δ)
  let B0 : ℝ := 3 * (2 * (b.natAbs : ℝ) + 1)
  have hC1pos : 0 < C1 := by
    dsimp [C1, L, K]
    have hK1 : 1 ≤ 1 + 3 * |(a : ℝ)| + |(b : ℝ)| := by
      linarith [abs_nonneg (a : ℝ), abs_nonneg (b : ℝ)]
    have hL1 : 0 < 3000 * (1 + 3 * |(a : ℝ)| + |(b : ℝ)|) ^ 3 := by positivity
    positivity
  have hB0pos : 0 < B0 := by dsimp [B0]; positivity
  refine ⟨C1 + B0, by linarith, fun π G M hM A hA => ?_⟩
  let Tset := Fintype.piFinset fun _ : Fin 4 => A
  let U := fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) => Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ
  let Sol := (Tset.product Tset).filter (fun z =>
    (∑ j : Fin 4, P.eval (z.1 j : ℤ) = ∑ j : Fin 4, P.eval (z.2 j : ℤ)) ∧
    (U z).card = 8 ∧
    (∑ r : Fin 3, sigmaFin8 (pick3 π r) * (concatFin8 z.1 z.2 (pick3 π r) : ℤ)) =
      G (fun m => concatFin8 z.1 z.2 (rest5 π m)))
  let uOf (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) (r : Fin 3) : ℤ :=
    sigmaFin8 (pick3 π r) * zf (concatFin8 z.1 z.2 (pick3 π r))
  let Sval (w : Fin 5 → ℕ) : ℤ := 3 * a * G w + b * (∑ r : Fin 3, sigmaFin8 (pick3 π r))
  let Tval (w : Fin 5 → ℕ) : ℤ :=
    -(∑ m : Fin 5, (sigmaFin8 (rest5 π m) * zf (w m)) ^ 3) -
      lam * (Sval w + ∑ m : Fin 5, sigmaFin8 (rest5 π m) * zf (w m))
  let Dval (w : Fin 5 → ℕ) : ℤ := Sval w ^ 3 - Tval w
  let Sol_nz := Sol.filter fun z => Dval (fun m => concatFin8 z.1 z.2 (rest5 π m)) ≠ 0
  let Sol_z := Sol.filter fun z => Dval (fun m => concatFin8 z.1 z.2 (rest5 π m)) = 0
  have hsplit : Sol = Sol_nz ∪ Sol_z := by
    ext z; simp only [Sol_nz, Sol_z, Finset.mem_union, Finset.mem_filter]; tauto
  have hzf_inj : ∀ x y : ℕ, zf x = zf y → x = y := by
    intro x y h
    dsimp [zf] at h
    have h1 : 3 * a * ((x : ℤ) - (y : ℤ)) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h3a | hxy
    · exact absurd h3a (mul_ne_zero (by decide) ha0)
    · exact Int.ofNat.inj (sub_eq_zero.mp hxy)
  have hK1 : 1 ≤ K := by
    dsimp [K]
    linarith [abs_nonneg (a : ℝ), abs_nonneg (b : ℝ)]
  have hL1 : 1 ≤ L := by
    dsimp [L]
    have : 1 ≤ K ^ 3 := one_le_pow₀ hK1
    linarith
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hMε : (1 : ℝ) ≤ (M : ℝ) ^ ε := Real.one_le_rpow hM1 hε.le
  have hzf_le {x : ℕ} (hx : x ∈ A) : |(zf x : ℝ)| ≤ K * (M : ℝ) := by
    have hxM : (x : ℝ) ≤ M := by exact_mod_cast (Finset.mem_Icc.mp (hA hx)).2
    dsimp [zf, K]
    push_cast
    calc
      |(3 : ℝ) * (a : ℝ) * (x : ℝ) + (b : ℝ)|
        ≤ |(3 : ℝ) * (a : ℝ) * (x : ℝ)| + |(b : ℝ)| := abs_add_le _ _
      _ = 3 * |(a : ℝ)| * (x : ℝ) + |(b : ℝ)| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) x)]
      _ ≤ 3 * |(a : ℝ)| * (M : ℝ) + |(b : ℝ)| * (M : ℝ) := by
          have h1 : 3 * |(a : ℝ)| * (x : ℝ) ≤ 3 * |(a : ℝ)| * (M : ℝ) :=
            mul_le_mul_of_nonneg_left hxM (by positivity)
          have h2 : |(b : ℝ)| * 1 ≤ |(b : ℝ)| * (M : ℝ) :=
            mul_le_mul_of_nonneg_left hM1 (abs_nonneg _)
          linarith
      _ ≤ (1 + 3 * |(a : ℝ)| + |(b : ℝ)|) * (M : ℝ) := by nlinarith
  have hu_le (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) (hz : z ∈ Sol) (r : Fin 3) :
      |(uOf z r : ℝ)| ≤ K * (M : ℝ) := by
    have hzTT := (Finset.mem_filter.mp hz).1
    have hxA : ∀ j, z.1 j ∈ A := fun j =>
      (Fintype.mem_piFinset.mp (Finset.mem_product.mp hzTT).1) j
    have hyA : ∀ j, z.2 j ∈ A := fun j =>
      (Fintype.mem_piFinset.mp (Finset.mem_product.mp hzTT).2) j
    have hvA : ∀ k : Fin 8, concatFin8 z.1 z.2 k ∈ A := by
      intro k
      dsimp [concatFin8]
      split_ifs with hk
      · exact hxA ⟨k.val, hk⟩
      · exact hyA ⟨k.val - 4, by omega⟩
    dsimp [uOf]
    rw [Int.cast_mul, abs_mul]
    have hsig : |(sigmaFin8 (pick3 π r) : ℝ)| = 1 := by
      rcases sigmaFin8_pm (pick3 π r) with h | h <;> simp [h]
    rw [hsig, one_mul]
    exact hzf_le (hvA (pick3 π r))
  have hmemA {z : (Fin 4 → ℕ) × (Fin 4 → ℕ)} (hz : z ∈ Sol) (k : Fin 8) :
      concatFin8 z.1 z.2 k ∈ A := by
    have hzTT := (Finset.mem_filter.mp hz).1
    have hxA : ∀ j, z.1 j ∈ A := fun j =>
      (Fintype.mem_piFinset.mp (Finset.mem_product.mp hzTT).1) j
    have hyA : ∀ j, z.2 j ∈ A := fun j =>
      (Fintype.mem_piFinset.mp (Finset.mem_product.mp hzTT).2) j
    dsimp [concatFin8]
    split_ifs with hk
    · exact hxA ⟨k.val, hk⟩
    · exact hyA ⟨k.val - 4, by omega⟩
  let A5 : Finset (Fin 5 → ℕ) := Fintype.piFinset fun _ : Fin 5 => A
  have hA5_card : A5.card = A.card ^ 5 := by
    let P5 := A ×ˢ A ×ˢ A ×ˢ A ×ˢ A
    have hbij : A5.card = P5.card := by
      refine Finset.card_bij (fun f _ => (f 0, f 1, f 2, f 3, f 4)) ?_ ?_ ?_
      · intro f hf
        have hmem := Fintype.mem_piFinset.mp hf
        exact Finset.mem_product.mpr ⟨hmem 0, Finset.mem_product.mpr ⟨hmem 1,
          Finset.mem_product.mpr ⟨hmem 2, Finset.mem_product.mpr ⟨hmem 3, hmem 4⟩⟩⟩⟩
      · intro f₁ _ f₂ _ h
        funext m
        fin_cases m
        · exact congrArg (fun t => t.1) h
        · exact congrArg (fun t => t.2.1) h
        · exact congrArg (fun t => t.2.2.1) h
        · exact congrArg (fun t => t.2.2.2.1) h
        · exact congrArg (fun t => t.2.2.2.2) h
      · intro t ht
        rcases Finset.mem_product.mp ht with ⟨h0, h1234⟩
        rcases Finset.mem_product.mp h1234 with ⟨h1, h234⟩
        rcases Finset.mem_product.mp h234 with ⟨h2, h34⟩
        rcases Finset.mem_product.mp h34 with ⟨h3, h4⟩
        let g : Fin 5 → ℕ := fun m => match m with
          | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | 3 => t.2.2.2.1 | 4 => t.2.2.2.2
        refine ⟨g, Fintype.mem_piFinset.mpr fun m => ?_, rfl⟩
        fin_cases m <;> assumption
    rw [hbij]
    dsimp [P5]
    rw [Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_product]
    ring
  have hnz_bound : (Sol_nz.card : ℝ) ≤ C1 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
    let W_nz := Sol_nz.image (fun z => fun m : Fin 5 => concatFin8 z.1 z.2 (rest5 π m))
    let f : (Fin 4 → ℕ) × (Fin 4 → ℕ) → Σ _ : Fin 5 → ℕ, ℤ × ℤ :=
      fun z => ⟨fun m => concatFin8 z.1 z.2 (rest5 π m), (uOf z 0 + uOf z 1, uOf z 1 + uOf z 2)⟩
    let B1 := W_nz.sigma fun w => (signedDivisors (Dval w)) ×ˢ (signedDivisors (Dval w))
    have hmaps : ∀ z ∈ Sol_nz, f z ∈ B1 := by
      intro z hz
      have hzSol := (Finset.mem_filter.mp hz).1
      have hnz := (Finset.mem_filter.mp hz).2
      have hPsum := (Finset.mem_filter.mp hzSol).2.1
      have hGeq := (Finset.mem_filter.mp hzSol).2.2.2
      obtain ⟨hS, hT⟩ := pair_eq_of_u_relation π P hdeg ha0 z hPsum G hGeq
      have hsum_eq : uOf z 0 + uOf z 1 + uOf z 2 = Sval (fun m => concatFin8 z.1 z.2 (rest5 π m)) := by
        simpa [uOf, Sval, Fin.sum_univ_three] using hS
      have hcub_eq : uOf z 0 ^ 3 + uOf z 1 ^ 3 + uOf z 2 ^ 3 = Tval (fun m => concatFin8 z.1 z.2 (rest5 π m)) := by
        simpa [uOf, Tval, Sval, lam, a, b, c, zf, Fin.sum_univ_three] using hT
      have hid := triple_sum_cube_id (uOf z 0) (uOf z 1) (uOf z 2)
      rw [hsum_eq, hcub_eq] at hid
      have hd1 : uOf z 0 + uOf z 1 ∣ Dval (fun m => concatFin8 z.1 z.2 (rest5 π m)) := by
        refine ⟨3 * (uOf z 1 + uOf z 2) * (uOf z 2 + uOf z 0), ?_⟩
        dsimp [Dval]; linarith
      have hd2 : uOf z 1 + uOf z 2 ∣ Dval (fun m => concatFin8 z.1 z.2 (rest5 π m)) := by
        refine ⟨3 * (uOf z 0 + uOf z 1) * (uOf z 2 + uOf z 0), ?_⟩
        dsimp [Dval]; linarith
      exact Finset.mem_sigma.mpr ⟨Finset.mem_image.mpr ⟨z, hz, rfl⟩,
        Finset.mem_product.mpr ⟨signedDivisors_mem hnz hd1, signedDivisors_mem hnz hd2⟩⟩
    have hinj : Set.InjOn f (↑Sol_nz : Set ((Fin 4 → ℕ) × (Fin 4 → ℕ))) := by
      intro z₁ hz₁ z₂ hz₂ h
      have hzS₁ := (Finset.mem_filter.mp hz₁).1
      have hzS₂ := (Finset.mem_filter.mp hz₂).1
      have hw : (fun m : Fin 5 => concatFin8 z₁.1 z₁.2 (rest5 π m)) =
          (fun m : Fin 5 => concatFin8 z₂.1 z₂.2 (rest5 π m)) := congrArg Sigma.fst h
      have hs : (uOf z₁ 0 + uOf z₁ 1, uOf z₁ 1 + uOf z₁ 2) =
          (uOf z₂ 0 + uOf z₂ 1, uOf z₂ 1 + uOf z₂ 2) := eq_of_heq (Sigma.ext_iff.mp h).2
      have hS₁ := (pair_eq_of_u_relation π P hdeg ha0 z₁ (Finset.mem_filter.mp hzS₁).2.1 G (Finset.mem_filter.mp hzS₁).2.2.2).1
      have hS₂ := (pair_eq_of_u_relation π P hdeg ha0 z₂ (Finset.mem_filter.mp hzS₂).2.1 G (Finset.mem_filter.mp hzS₂).2.2.2).1
      have htot : uOf z₁ 0 + uOf z₁ 1 + uOf z₁ 2 = uOf z₂ 0 + uOf z₂ 1 + uOf z₂ 2 := by
        have hsum1 : uOf z₁ 0 + uOf z₁ 1 + uOf z₁ 2 = Sval (fun m => concatFin8 z₁.1 z₁.2 (rest5 π m)) := by
          simpa [uOf, Sval, Fin.sum_univ_three] using hS₁
        have hsum2 : uOf z₂ 0 + uOf z₂ 1 + uOf z₂ 2 = Sval (fun m => concatFin8 z₂.1 z₂.2 (rest5 π m)) := by
          simpa [uOf, Sval, Fin.sum_univ_three] using hS₂
        rw [hsum1, hsum2, hw]
      have hd1 : uOf z₁ 0 + uOf z₁ 1 = uOf z₂ 0 + uOf z₂ 1 := congrArg Prod.fst hs
      have hd2 : uOf z₁ 1 + uOf z₁ 2 = uOf z₂ 1 + uOf z₂ 2 := congrArg Prod.snd hs
      have hu2 : uOf z₁ 2 = uOf z₂ 2 := by linarith
      have hu0 : uOf z₁ 0 = uOf z₂ 0 := by linarith
      have hu1 : uOf z₁ 1 = uOf z₂ 1 := by linarith
      have hp_eq (r : Fin 3) : concatFin8 z₁.1 z₁.2 (pick3 π r) = concatFin8 z₂.1 z₂.2 (pick3 π r) := by
        have hur : uOf z₁ r = uOf z₂ r := by fin_cases r <;> assumption
        dsimp [uOf] at hur
        exact hzf_inj _ _ (mul_left_cancel₀ (sigmaFin8_ne_zero _) hur)
      have hr_eq (m : Fin 5) : concatFin8 z₁.1 z₁.2 (rest5 π m) = concatFin8 z₂.1 z₂.2 (rest5 π m) :=
        congrFun hw m
      exact eq_of_concatFin8_eq z₁ z₂ (eq_of_pick3_rest5_eq π _ _ hp_eq hr_eq)
    have hcard_le : Sol_nz.card ≤ B1.card := Finset.card_le_card_of_injOn f hmaps hinj
    have hW_sub : W_nz ⊆ A5 := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      exact Fintype.mem_piFinset.mpr fun m => hmemA (Finset.mem_filter.mp hz).1 (rest5 π m)
    have hB1 : (B1.card : ℝ) ≤ C1 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
      rw [Finset.card_sigma, Nat.cast_sum]
      calc
        ∑ w ∈ W_nz, (((signedDivisors (Dval w)) ×ˢ (signedDivisors (Dval w))).card : ℝ)
          ≤ ∑ _w ∈ W_nz, C1 * (M : ℝ) ^ ε := by
            apply Finset.sum_le_sum
            intro w hw
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
            have hzSol := (Finset.mem_filter.mp hz).1
            have hD0 := (Finset.mem_filter.mp hz).2
            have hPsum := (Finset.mem_filter.mp hzSol).2.1
            have hGeq := (Finset.mem_filter.mp hzSol).2.2.2
            obtain ⟨hS, hT⟩ := pair_eq_of_u_relation π P hdeg ha0 z hPsum G hGeq
            have hb0 := hu_le z hzSol 0
            have hb1 := hu_le z hzSol 1
            have hb2 := hu_le z hzSol 2
            have hKM : 0 ≤ K * (M : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg M)
            have hS_eq : Sval (fun m => concatFin8 z.1 z.2 (rest5 π m)) = uOf z 0 + uOf z 1 + uOf z 2 := by
              simpa [uOf, Sval, Fin.sum_univ_three] using hS.symm
            have hT_eq : Tval (fun m => concatFin8 z.1 z.2 (rest5 π m)) =
                uOf z 0 ^ 3 + uOf z 1 ^ 3 + uOf z 2 ^ 3 := by
              simpa [uOf, Tval, Sval, lam, a, b, c, zf, Fin.sum_univ_three] using hT.symm
            have hDabs : ((Dval (fun m => concatFin8 z.1 z.2 (rest5 π m))).natAbs : ℝ) ≤ L * (M : ℝ) ^ 3 := by
              have hnatR : ((Dval (fun m => concatFin8 z.1 z.2 (rest5 π m))).natAbs : ℝ) =
                  |((Dval (fun m => concatFin8 z.1 z.2 (rest5 π m)) : ℤ) : ℝ)| := by
                rw [← Int.cast_abs, ← Int.natCast_natAbs _]; rfl
              rw [hnatR]
              dsimp [Dval]
              rw [hS_eq, hT_eq]
              push_cast
              set u0R : ℝ := (uOf z 0 : ℝ)
              set u1R : ℝ := (uOf z 1 : ℝ)
              set u2R : ℝ := (uOf z 2 : ℝ)
              have hlin : |u0R + u1R + u2R| ≤ 3 * (K * (M : ℝ)) := by
                have h1 : |u0R + u1R + u2R| ≤ |u0R + u1R| + |u2R| := abs_add_le _ _
                have h2 : |u0R + u1R| ≤ |u0R| + |u1R| := abs_add_le _ _
                linarith
              have h1cube : |(u0R + u1R + u2R) ^ 3| ≤ 27 * (K * (M : ℝ)) ^ 3 := by
                rw [abs_pow]
                exact (pow_le_pow_left₀ (abs_nonneg _) hlin 3).trans (by ring_nf; rfl)
              have hcub (t : ℝ) (ht : |t| ≤ K * (M : ℝ)) : |t ^ 3| ≤ (K * (M : ℝ)) ^ 3 := by
                rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ht 3
              have h2cube : |u0R ^ 3 + u1R ^ 3 + u2R ^ 3| ≤ 3 * (K * (M : ℝ)) ^ 3 := by
                have h1 : |u0R ^ 3 + u1R ^ 3 + u2R ^ 3| ≤ |u0R ^ 3 + u1R ^ 3| + |u2R ^ 3| := abs_add_le _ _
                have h2 : |u0R ^ 3 + u1R ^ 3| ≤ |u0R ^ 3| + |u1R ^ 3| := abs_add_le _ _
                have c0 := hcub u0R hb0
                have c1 := hcub u1R hb1
                have c2 := hcub u2R hb2
                linarith
              have hdiff := abs_sub ((u0R + u1R + u2R) ^ 3) (u0R ^ 3 + u1R ^ 3 + u2R ^ 3)
              calc
                |(u0R + u1R + u2R) ^ 3 - (u0R ^ 3 + u1R ^ 3 + u2R ^ 3)|
                  ≤ |(u0R + u1R + u2R) ^ 3| + |u0R ^ 3 + u1R ^ 3 + u2R ^ 3| := hdiff
                _ ≤ 30 * (K * (M : ℝ)) ^ 3 := by linarith
                _ ≤ 3000 * K ^ 3 * (M : ℝ) ^ 3 := by nlinarith [pow_nonneg hKM 3]
            have hposD : 0 < (Dval (fun m => concatFin8 z.1 z.2 (rest5 π m))).natAbs := Int.natAbs_pos.mpr hD0
            have hdb := hdiv _ hposD
            have hexp : ((Dval (fun m => concatFin8 z.1 z.2 (rest5 π m))).natAbs : ℝ) ^ δ ≤ (L * (M : ℝ) ^ 3) ^ δ :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hDabs hδ.le
            have hpowM : ((M : ℝ) ^ (3 : ℕ)) ^ δ = (M : ℝ) ^ (ε / 6) := by
              rw [← Real.rpow_natCast_mul (Nat.cast_nonneg M)]
              congr 1; dsimp [δ]; ring
            have hsingle : ((signedDivisors (Dval (fun m => concatFin8 z.1 z.2 (rest5 π m)))).card : ℝ) ≤
                2 * Cd * L ^ δ * (M : ℝ) ^ (ε / 6) := by
              have hsc : ((signedDivisors (Dval (fun m => concatFin8 z.1 z.2 (rest5 π m)))).card : ℝ) ≤
                  2 * ((Dval (fun m => concatFin8 z.1 z.2 (rest5 π m))).natAbs.divisors.card : ℝ) := by
                exact_mod_cast signedDivisors_card _
              calc
                ((signedDivisors _).card : ℝ)
                  ≤ 2 * ((Dval _).natAbs.divisors.card : ℝ) := hsc
                _ ≤ 2 * (Cd * ((Dval _).natAbs : ℝ) ^ δ) := mul_le_mul_of_nonneg_left hdb (by norm_num)
                _ ≤ 2 * (Cd * (L * (M : ℝ) ^ 3) ^ δ) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hCd.le) (by norm_num)
                _ = 2 * Cd * (L ^ δ * ((M : ℝ) ^ (3 : ℕ)) ^ δ) := by
                    rw [Real.mul_rpow (by linarith) (by positivity)]; ring
                _ = 2 * Cd * L ^ δ * (M : ℝ) ^ (ε / 6) := by rw [hpowM]; ring
            rw [Finset.card_product, Nat.cast_mul]
            have hsq := mul_le_mul hsingle hsingle (Nat.cast_nonneg _) (by positivity)
            have hMε3 : (M : ℝ) ^ (ε / 6) * (M : ℝ) ^ (ε / 6) ≤ (M : ℝ) ^ ε := by
              rw [← Real.rpow_add (by positivity : (0 : ℝ) < M)]
              exact Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
            calc
              ((signedDivisors _).card : ℝ) * ((signedDivisors _).card : ℝ)
                ≤ (2 * Cd * L ^ δ * (M : ℝ) ^ (ε / 6)) * (2 * Cd * L ^ δ * (M : ℝ) ^ (ε / 6)) := hsq
              _ = (4 * Cd ^ 2 * (L ^ δ * L ^ δ)) * ((M : ℝ) ^ (ε / 6) * (M : ℝ) ^ (ε / 6)) := by ring
              _ = (4 * Cd ^ 2 * L ^ (2 * δ)) * ((M : ℝ) ^ (ε / 6) * (M : ℝ) ^ (ε / 6)) := by
                  rw [← Real.rpow_add (by linarith : (0 : ℝ) < L), two_mul]
              _ ≤ C1 * (M : ℝ) ^ ε := mul_le_mul_of_nonneg_left hMε3 (by positivity)
        _ = (W_nz.card : ℝ) * (C1 * (M : ℝ) ^ ε) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (A5.card : ℝ) * (C1 * (M : ℝ) ^ ε) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hW_sub) (by positivity)
        _ = C1 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
            rw [hA5_card]; push_cast; ring
    exact (Nat.cast_le.mpr hcard_le).trans hB1
  have hz_bound : (Sol_z.card : ℝ) ≤ B0 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
    have hz_finite (x y : ℕ) (hx : 1 ≤ x) (hpz : zf x + zf y = 0) : x ≤ 2 * b.natAbs := by
      dsimp [zf] at hpz
      have h3a : 3 * a * ((x : ℤ) + (y : ℤ)) = -2 * b := by linarith
      have habs : (3 : ℤ) * (a.natAbs : ℤ) * ((x : ℤ) + (y : ℤ)) = 2 * (b.natAbs : ℤ) := by
        have h1 : (3 * a * ((x : ℤ) + (y : ℤ))).natAbs = (-2 * b).natAbs := congrArg Int.natAbs h3a
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul] at h1
        have hypos : ((x : ℤ) + (y : ℤ)).natAbs = x + y := by omega
        rw [hypos] at h1
        norm_num at h1
        exact_mod_cast h1
      have ha1 : (1 : ℤ) ≤ a.natAbs := by exact_mod_cast Int.natAbs_pos.mpr ha0
      have hxZ : (1 : ℤ) ≤ x := by exact_mod_cast hx
      have hyZ : (0 : ℤ) ≤ y := by positivity
      have hle : (x : ℤ) ≤ 2 * (b.natAbs : ℤ) := by nlinarith
      exact_mod_cast hle
    have hcontra_opp {z : (Fin 4 → ℕ) × (Fin 4 → ℕ)} (hz : z ∈ Sol) {r s : Fin 3} (hrs : r ≠ s)
        (hsum0 : uOf z r + uOf z s = 0) :
        sigmaFin8 (pick3 π r) = sigmaFin8 (pick3 π s) ∧
        zf (concatFin8 z.1 z.2 (pick3 π r)) + zf (concatFin8 z.1 z.2 (pick3 π s)) = 0 := by
      have hcard8 := (Finset.mem_filter.mp hz).2.2.1
      have hinj8 := injective_concatFin8_of_card8 z hcard8
      have hneq_idx : pick3 π r ≠ pick3 π s := by
        intro heq
        apply hrs
        have := π.injective heq
        ext; simpa [Fin.castAdd] using congrArg Fin.val this
      have hneq_val : concatFin8 z.1 z.2 (pick3 π r) ≠ concatFin8 z.1 z.2 (pick3 π s) :=
        fun h => hneq_idx (hinj8 h)
      have hsigs : (sigmaFin8 (pick3 π r) = 1 ∨ sigmaFin8 (pick3 π r) = -1) ∧
          (sigmaFin8 (pick3 π s) = 1 ∨ sigmaFin8 (pick3 π s) = -1) :=
        ⟨sigmaFin8_pm _, sigmaFin8_pm _⟩
      by_cases hsame : sigmaFin8 (pick3 π r) = sigmaFin8 (pick3 π s)
      · refine ⟨hsame, ?_⟩
        dsimp [uOf] at hsum0
        rw [hsame] at hsum0
        have hfac : sigmaFin8 (pick3 π s) *
            (zf (concatFin8 z.1 z.2 (pick3 π r)) + zf (concatFin8 z.1 z.2 (pick3 π s))) = 0 := by
          linear_combination hsum0
        have hne0 : sigmaFin8 (pick3 π s) ≠ 0 := by
          rcases hsigs.2 with h | h <;> simp [h]
        exact (mul_eq_zero.mp hfac).resolve_left hne0
      · exfalso
        have hopp : sigmaFin8 (pick3 π r) = -sigmaFin8 (pick3 π s) := by
          rcases hsigs.1 with h1 | h1 <;> rcases hsigs.2 with h2 | h2 <;> simp_all
        dsimp [uOf] at hsum0
        rw [hopp] at hsum0
        have hfac : sigmaFin8 (pick3 π s) *
            (zf (concatFin8 z.1 z.2 (pick3 π s)) - zf (concatFin8 z.1 z.2 (pick3 π r))) = 0 := by
          linear_combination hsum0
        have hne0 : sigmaFin8 (pick3 π s) ≠ 0 := by
          rcases hsigs.2 with h | h <;> simp [h]
        have hzeq := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne0)
        exact hneq_val (hzf_inj _ _ hzeq.symm)
    have get_prod0 : ∀ z ∈ Sol_z,
        (uOf z 0 + uOf z 1) * (uOf z 1 + uOf z 2) * (uOf z 2 + uOf z 0) = 0 := by
      intro z hz
      have hzSol := (Finset.mem_filter.mp hz).1
      have hZ0 := (Finset.mem_filter.mp hz).2
      have hPsum := (Finset.mem_filter.mp hzSol).2.1
      have hGeq := (Finset.mem_filter.mp hzSol).2.2.2
      obtain ⟨hS, hT⟩ := pair_eq_of_u_relation π P hdeg ha0 z hPsum G hGeq
      have hsum_eq : uOf z 0 + uOf z 1 + uOf z 2 = Sval (fun m => concatFin8 z.1 z.2 (rest5 π m)) := by
        simpa [uOf, Sval, Fin.sum_univ_three] using hS
      have hcub_eq : uOf z 0 ^ 3 + uOf z 1 ^ 3 + uOf z 2 ^ 3 = Tval (fun m => concatFin8 z.1 z.2 (rest5 π m)) := by
        simpa [uOf, Tval, Sval, lam, a, b, c, zf, Fin.sum_univ_three] using hT
      have hid := triple_sum_cube_id (uOf z 0) (uOf z 1) (uOf z 2)
      rw [hsum_eq, hcub_eq] at hid
      have hD0' : Sval (fun m => concatFin8 z.1 z.2 (rest5 π m)) ^ 3 -
          Tval (fun m => concatFin8 z.1 z.2 (rest5 π m)) = 0 := hZ0
      rw [hD0'] at hid
      have h3 : 3 * ((uOf z 0 + uOf z 1) * (uOf z 1 + uOf z 2) * (uOf z 2 + uOf z 0)) = 0 := by
        linear_combination -hid
      exact (mul_eq_zero.mp h3).resolve_left (by decide)
    let I := Finset.Icc 1 (2 * b.natAbs)
    let fz (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : ℕ × (Fin 5 → ℕ) × ℕ :=
      if uOf z 0 + uOf z 1 = 0 then (0, (fun m => concatFin8 z.1 z.2 (rest5 π m)), concatFin8 z.1 z.2 (pick3 π 0))
      else if uOf z 1 + uOf z 2 = 0 then (1, (fun m => concatFin8 z.1 z.2 (rest5 π m)), concatFin8 z.1 z.2 (pick3 π 1))
      else (2, (fun m => concatFin8 z.1 z.2 (rest5 π m)), concatFin8 z.1 z.2 (pick3 π 2))
    let B2 := (Finset.range 3) ×ˢ A5 ×ˢ I
    have hmaps : ∀ z ∈ Sol_z, fz z ∈ B2 := by
      intro z hz
      have hzSol := (Finset.mem_filter.mp hz).1
      have hprod0 := get_prod0 z hz
      have hA5mem : (fun m => concatFin8 z.1 z.2 (rest5 π m)) ∈ A5 :=
        Fintype.mem_piFinset.mpr fun m => hmemA hzSol (rest5 π m)
      have hv_ge (r : Fin 3) : 1 ≤ concatFin8 z.1 z.2 (pick3 π r) :=
        (Finset.mem_Icc.mp (hA (hmemA hzSol (pick3 π r)))).1
      dsimp [fz]
      split_ifs with h01 h12
      · obtain ⟨_, hz01⟩ := hcontra_opp hzSol (by decide : (0 : Fin 3) ≠ 1) h01
        refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_product.mpr
          ⟨hA5mem, Finset.mem_Icc.mpr ⟨hv_ge 0, hz_finite _ _ (hv_ge 0) hz01⟩⟩⟩
      · obtain ⟨_, hz12⟩ := hcontra_opp hzSol (by decide : (1 : Fin 3) ≠ 2) h12
        refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_product.mpr
          ⟨hA5mem, Finset.mem_Icc.mpr ⟨hv_ge 1, hz_finite _ _ (hv_ge 1) hz12⟩⟩⟩
      · have h20 : uOf z 2 + uOf z 0 = 0 := by
          rcases mul_eq_zero.mp hprod0 with h | h
          · rcases mul_eq_zero.mp h with h' | h'
            · exact absurd h' h01
            · exact absurd h' h12
          · exact h
        obtain ⟨_, hz20⟩ := hcontra_opp hzSol (by decide : (2 : Fin 3) ≠ 0) h20
        refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_product.mpr
          ⟨hA5mem, Finset.mem_Icc.mpr ⟨hv_ge 2, hz_finite _ _ (hv_ge 2) hz20⟩⟩⟩
    have hinj : Set.InjOn fz (↑Sol_z : Set ((Fin 4 → ℕ) × (Fin 4 → ℕ))) := by
      intro z₁ hz₁ z₂ hz₂ h
      have hzS₁ := (Finset.mem_filter.mp hz₁).1
      have hzS₂ := (Finset.mem_filter.mp hz₂).1
      have hw : (fun m => concatFin8 z₁.1 z₁.2 (rest5 π m)) =
          (fun m => concatFin8 z₂.1 z₂.2 (rest5 π m)) := by
        have h' := congrArg (fun t => t.2.1) h
        dsimp [fz] at h'
        split_ifs at h' <;> exact h'
      have hS₁ := (pair_eq_of_u_relation π P hdeg ha0 z₁ (Finset.mem_filter.mp hzS₁).2.1 G (Finset.mem_filter.mp hzS₁).2.2.2).1
      have hS₂ := (pair_eq_of_u_relation π P hdeg ha0 z₂ (Finset.mem_filter.mp hzS₂).2.1 G (Finset.mem_filter.mp hzS₂).2.2.2).1
      have htot : uOf z₁ 0 + uOf z₁ 1 + uOf z₁ 2 = uOf z₂ 0 + uOf z₂ 1 + uOf z₂ 2 := by
        have hsum1 : uOf z₁ 0 + uOf z₁ 1 + uOf z₁ 2 = Sval (fun m => concatFin8 z₁.1 z₁.2 (rest5 π m)) := by
          simpa [uOf, Sval, Fin.sum_univ_three] using hS₁
        have hsum2 : uOf z₂ 0 + uOf z₂ 1 + uOf z₂ 2 = Sval (fun m => concatFin8 z₂.1 z₂.2 (rest5 π m)) := by
          simpa [uOf, Sval, Fin.sum_univ_three] using hS₂
        rw [hsum1, hsum2, hw]
      have get20 : ∀ z ∈ Sol_z, uOf z 0 + uOf z 1 ≠ 0 → uOf z 1 + uOf z 2 ≠ 0 →
          uOf z 2 + uOf z 0 = 0 := by
        intro z hz h01 h12
        rcases mul_eq_zero.mp (get_prod0 z hz) with h' | h'
        · rcases mul_eq_zero.mp h' with ha | hb
          · exact absurd ha h01
          · exact absurd hb h12
        · exact h'
      have recover (hu0 : uOf z₁ 0 = uOf z₂ 0) (hu1 : uOf z₁ 1 = uOf z₂ 1) (hu2 : uOf z₁ 2 = uOf z₂ 2) :
          z₁ = z₂ := by
        have hp_eq (r : Fin 3) : concatFin8 z₁.1 z₁.2 (pick3 π r) = concatFin8 z₂.1 z₂.2 (pick3 π r) := by
          have hur : uOf z₁ r = uOf z₂ r := by fin_cases r <;> assumption
          dsimp [uOf] at hur
          exact hzf_inj _ _ (mul_left_cancel₀ (sigmaFin8_ne_zero _) hur)
        exact eq_of_concatFin8_eq z₁ z₂ (eq_of_pick3_rest5_eq π _ _ hp_eq (congrFun hw))
      dsimp [fz] at h
      split_ifs at h with a01 a12 b01 b12 <;>
        try (exfalso; have hf := congrArg Prod.fst h; dsimp at hf; omega)
      · have hv0 : concatFin8 z₁.1 z₁.2 (pick3 π 0) = concatFin8 z₂.1 z₂.2 (pick3 π 0) :=
          congrArg (fun t => t.2.2) h
        have hu0 : uOf z₁ 0 = uOf z₂ 0 := by dsimp [uOf]; rw [hv0]
        have hu1 : uOf z₁ 1 = uOf z₂ 1 := by linarith
        have hu2 : uOf z₁ 2 = uOf z₂ 2 := by linarith
        exact recover hu0 hu1 hu2
      · have hv1 : concatFin8 z₁.1 z₁.2 (pick3 π 1) = concatFin8 z₂.1 z₂.2 (pick3 π 1) :=
          congrArg (fun t => t.2.2) h
        have hu1 : uOf z₁ 1 = uOf z₂ 1 := by dsimp [uOf]; rw [hv1]
        have hu2 : uOf z₁ 2 = uOf z₂ 2 := by linarith
        have hu0 : uOf z₁ 0 = uOf z₂ 0 := by linarith
        exact recover hu0 hu1 hu2
      · have hv2 : concatFin8 z₁.1 z₁.2 (pick3 π 2) = concatFin8 z₂.1 z₂.2 (pick3 π 2) :=
          congrArg (fun t => t.2.2) h
        have ha20 : uOf z₁ 2 + uOf z₁ 0 = 0 := get20 z₁ hz₁ (by assumption) (by assumption)
        have hb20 : uOf z₂ 2 + uOf z₂ 0 = 0 := get20 z₂ hz₂ (by assumption) (by assumption)
        have hu2 : uOf z₁ 2 = uOf z₂ 2 := by dsimp [uOf]; rw [hv2]
        have hu0 : uOf z₁ 0 = uOf z₂ 0 := by linarith
        have hu1 : uOf z₁ 1 = uOf z₂ 1 := by linarith
        exact recover hu0 hu1 hu2
    have hcard_le : Sol_z.card ≤ B2.card := Finset.card_le_card_of_injOn fz hmaps hinj
    have hB2 : (B2.card : ℝ) ≤ B0 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
      have hcard : B2.card ≤ 3 * A.card ^ 5 * (2 * b.natAbs + 1) := by
        dsimp [B2, I]
        rw [Finset.card_product, Finset.card_product, Finset.card_range 3, hA5_card]
        have hI : (Finset.Icc 1 (2 * b.natAbs)).card ≤ 2 * b.natAbs + 1 := by
          rw [Nat.card_Icc]; omega
        calc
          3 * (A.card ^ 5 * (Finset.Icc 1 (2 * b.natAbs)).card)
            ≤ 3 * (A.card ^ 5 * (2 * b.natAbs + 1)) :=
              Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ hI)
          _ = 3 * A.card ^ 5 * (2 * b.natAbs + 1) := by ring
      have hcardR : (B2.card : ℝ) ≤ B0 * (A.card : ℝ) ^ 5 := by
        have h1 : (B2.card : ℝ) ≤ (3 * A.card ^ 5 * (2 * b.natAbs + 1) : ℕ) := by exact_mod_cast hcard
        push_cast at h1
        dsimp [B0]
        linarith
      have hle : B0 * (A.card : ℝ) ^ 5 * 1 ≤ B0 * (A.card : ℝ) ^ 5 * (M : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_left hMε (mul_nonneg (by dsimp [B0]; positivity) (pow_nonneg (Nat.cast_nonneg _) 5))
      linarith
    exact (Nat.cast_le.mpr hcard_le).trans hB2
  have hSol_union : (Sol.card : ℝ) ≤ (Sol_nz.card : ℝ) + (Sol_z.card : ℝ) := by
    rw [hsplit]; exact_mod_cast Finset.card_union_le Sol_nz Sol_z
  calc
    (Sol.card : ℝ) ≤ (Sol_nz.card : ℝ) + (Sol_z.card : ℝ) := hSol_union
    _ ≤ C1 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 + B0 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 :=
        (add_le_add hnz_bound hz_bound)
    _ = (C1 + B0) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by ring

private def permAvoidLeft (i : Fin 4) : Equiv.Perm (Fin 8) :=
  Equiv.swap ⟨i.val, by omega⟩ (3 : Fin 8)

private def flipSides : Equiv.Perm (Fin 8) where
  toFun k := if h : k.val < 4 then ⟨k.val + 4, by omega⟩ else ⟨k.val - 4, by omega⟩
  invFun k := if h : k.val < 4 then ⟨k.val + 4, by omega⟩ else ⟨k.val - 4, by omega⟩
  left_inv k := by fin_cases k <;> decide
  right_inv k := by fin_cases k <;> decide

private def permAvoidRight (j : Fin 4) : Equiv.Perm (Fin 8) :=
  (permAvoidLeft j).trans flipSides

private theorem sum_pick3_avoidLeft (i : Fin 4) (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) :
    (∑ r : Fin 3, sigmaFin8 (pick3 (permAvoidLeft i) r) *
      (concatFin8 z.1 z.2 (pick3 (permAvoidLeft i) r) : ℤ)) =
      (∑ k : Fin 4, (z.1 k : ℤ)) - (z.1 i : ℤ) := by
  fin_cases i <;>
    simp [pick3, permAvoidLeft, Equiv.swap_apply_def, sigmaFin8, concatFin8,
      Fin.sum_univ_three, Fin.sum_univ_four] <;> ring

private theorem rest5_avoidLeft_succ (i a : Fin 4) (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) :
    concatFin8 z.1 z.2 (rest5 (permAvoidLeft i) ⟨a.val + 1, by omega⟩) = z.2 a := by
  fin_cases i <;> fin_cases a <;>
    simp [rest5, permAvoidLeft, Equiv.swap_apply_def, concatFin8]

private theorem sum_pick3_avoidRight (j : Fin 4) (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) :
    (∑ r : Fin 3, sigmaFin8 (pick3 (permAvoidRight j) r) *
      (concatFin8 z.1 z.2 (pick3 (permAvoidRight j) r) : ℤ)) =
      -((∑ k : Fin 4, (z.2 k : ℤ)) - (z.2 j : ℤ)) := by
  fin_cases j <;>
    simp [pick3, permAvoidRight, permAvoidLeft, flipSides, Equiv.swap_apply_def, sigmaFin8, concatFin8,
      Fin.sum_univ_three, Fin.sum_univ_four] <;> ring

private theorem rest5_avoidRight_succ (j a : Fin 4) (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) :
    concatFin8 z.1 z.2 (rest5 (permAvoidRight j) ⟨a.val + 1, by omega⟩) = z.1 a := by
  fin_cases j <;> fin_cases a <;>
    simp [rest5, permAvoidRight, permAvoidLeft, flipSides, Equiv.swap_apply_def, concatFin8]

private theorem sum_diff_bound_of_h (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (ε : ℝ) (hε : 0 < ε) (h : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let T := Fintype.piFinset fun _ : Fin 4 => A
      let U := fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) => Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ
      ((T.product T).filter (fun z =>
        (∑ j : Fin 4, P.eval (z.1 j : ℤ) = ∑ j : Fin 4, P.eval (z.2 j : ℤ)) ∧
        (U z).card = 8 ∧
        (∑ j : Fin 4, (z.1 j : ℤ)) - (∑ j : Fin 4, (z.2 j : ℤ)) = h)).card ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
  obtain ⟨C, hC, hbd⟩ := bounded_signed3_cubic_bound P hdeg ε hε
  refine ⟨C, hC, fun M hM A hA => ?_⟩
  let G : (Fin 5 → ℕ) → ℤ := fun w => h + (w 1 : ℤ) + (w 2 : ℤ) + (w 3 : ℤ) + (w 4 : ℤ) - (w 0 : ℤ)
  have hsub :
      ((Fintype.piFinset fun _ : Fin 4 => A).product (Fintype.piFinset fun _ : Fin 4 => A)).filter (fun z =>
        (∑ j : Fin 4, P.eval (z.1 j : ℤ) = ∑ j : Fin 4, P.eval (z.2 j : ℤ)) ∧
        (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card = 8 ∧
        (∑ j : Fin 4, (z.1 j : ℤ)) - (∑ j : Fin 4, (z.2 j : ℤ)) = h) ⊆
      ((Fintype.piFinset fun _ : Fin 4 => A).product (Fintype.piFinset fun _ : Fin 4 => A)).filter (fun z =>
        (∑ j : Fin 4, P.eval (z.1 j : ℤ) = ∑ j : Fin 4, P.eval (z.2 j : ℤ)) ∧
        (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card = 8 ∧
        (∑ r : Fin 3, sigmaFin8 (pick3 (Equiv.refl (Fin 8)) r) *
          (concatFin8 z.1 z.2 (pick3 (Equiv.refl (Fin 8)) r) : ℤ)) =
          G (fun m => concatFin8 z.1 z.2 (rest5 (Equiv.refl (Fin 8)) m))) := by
    intro z hz
    obtain ⟨hzTT, hP, h8, hsum⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨hzTT, hP, h8, ?_⟩
    simp only [G, pick3, rest5, Equiv.refl_apply, sigmaFin8, concatFin8, Fin.sum_univ_three]
    norm_num
    simp only [Fin.sum_univ_four] at hsum
    linarith
  exact (by exact_mod_cast Finset.card_le_card hsub : (_ : ℝ) ≤ _).trans (hbd (Equiv.refl (Fin 8)) G M hM A hA)

private theorem left3_eq_right3_bound (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (ε : ℝ) (hε : 0 < ε) (i j : Fin 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let T := Fintype.piFinset fun _ : Fin 4 => A
      let U := fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) => Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ
      ((T.product T).filter (fun z =>
        (∑ k : Fin 4, P.eval (z.1 k : ℤ) = ∑ k : Fin 4, P.eval (z.2 k : ℤ)) ∧
        (U z).card = 8 ∧
        (∑ k : Fin 4, (z.1 k : ℤ)) - (z.1 i : ℤ) = (∑ k : Fin 4, (z.2 k : ℤ)) - (z.2 j : ℤ))).card ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
  obtain ⟨C, hC, hbd⟩ := bounded_signed3_cubic_bound P hdeg ε hε
  refine ⟨C, hC, fun M hM A hA => ?_⟩
  let G : (Fin 5 → ℕ) → ℤ := fun w =>
    (w 1 : ℤ) + (w 2 : ℤ) + (w 3 : ℤ) + (w 4 : ℤ) - (w ⟨j.val + 1, by omega⟩ : ℤ)
  have hsub :
      ((Fintype.piFinset fun _ : Fin 4 => A).product (Fintype.piFinset fun _ : Fin 4 => A)).filter (fun z =>
        (∑ k : Fin 4, P.eval (z.1 k : ℤ) = ∑ k : Fin 4, P.eval (z.2 k : ℤ)) ∧
        (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card = 8 ∧
        (∑ k : Fin 4, (z.1 k : ℤ)) - (z.1 i : ℤ) = (∑ k : Fin 4, (z.2 k : ℤ)) - (z.2 j : ℤ)) ⊆
      ((Fintype.piFinset fun _ : Fin 4 => A).product (Fintype.piFinset fun _ : Fin 4 => A)).filter (fun z =>
        (∑ k : Fin 4, P.eval (z.1 k : ℤ) = ∑ k : Fin 4, P.eval (z.2 k : ℤ)) ∧
        (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card = 8 ∧
        (∑ r : Fin 3, sigmaFin8 (pick3 (permAvoidLeft i) r) *
          (concatFin8 z.1 z.2 (pick3 (permAvoidLeft i) r) : ℤ)) =
          G (fun m => concatFin8 z.1 z.2 (rest5 (permAvoidLeft i) m))) := by
    intro z hz
    obtain ⟨hzTT, hP, h8, hsum⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨hzTT, hP, h8, ?_⟩
    rw [sum_pick3_avoidLeft]
    dsimp [G]
    have h0 : (1 : Fin 5) = ⟨(0 : Fin 4).val + 1, by omega⟩ := rfl
    have h1 : (2 : Fin 5) = ⟨(1 : Fin 4).val + 1, by omega⟩ := rfl
    have h2 : (3 : Fin 5) = ⟨(2 : Fin 4).val + 1, by omega⟩ := rfl
    have h3 : (4 : Fin 5) = ⟨(3 : Fin 4).val + 1, by omega⟩ := rfl
    rw [h0, h1, h2, h3, rest5_avoidLeft_succ i 0, rest5_avoidLeft_succ i 1,
      rest5_avoidLeft_succ i 2, rest5_avoidLeft_succ i 3, rest5_avoidLeft_succ i j]
    simp only [Fin.sum_univ_four] at hsum ⊢
    linarith
  exact (by exact_mod_cast Finset.card_le_card hsub : (_ : ℝ) ≤ _).trans (hbd (permAvoidLeft i) G M hM A hA)

private theorem left3_eq_right21_bound (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (ε : ℝ) (hε : 0 < ε) (i a b : Fin 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let T := Fintype.piFinset fun _ : Fin 4 => A
      let U := fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) => Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ
      ((T.product T).filter (fun z =>
        (∑ k : Fin 4, P.eval (z.1 k : ℤ) = ∑ k : Fin 4, P.eval (z.2 k : ℤ)) ∧
        (U z).card = 8 ∧
        (∑ k : Fin 4, (z.1 k : ℤ)) - (z.1 i : ℤ) = 2 * (z.2 a : ℤ) + (z.2 b : ℤ))).card ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
  obtain ⟨C, hC, hbd⟩ := bounded_signed3_cubic_bound P hdeg ε hε
  refine ⟨C, hC, fun M hM A hA => ?_⟩
  let G : (Fin 5 → ℕ) → ℤ := fun w =>
    2 * (w ⟨a.val + 1, by omega⟩ : ℤ) + (w ⟨b.val + 1, by omega⟩ : ℤ)
  have hsub :
      ((Fintype.piFinset fun _ : Fin 4 => A).product (Fintype.piFinset fun _ : Fin 4 => A)).filter (fun z =>
        (∑ k : Fin 4, P.eval (z.1 k : ℤ) = ∑ k : Fin 4, P.eval (z.2 k : ℤ)) ∧
        (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card = 8 ∧
        (∑ k : Fin 4, (z.1 k : ℤ)) - (z.1 i : ℤ) = 2 * (z.2 a : ℤ) + (z.2 b : ℤ)) ⊆
      ((Fintype.piFinset fun _ : Fin 4 => A).product (Fintype.piFinset fun _ : Fin 4 => A)).filter (fun z =>
        (∑ k : Fin 4, P.eval (z.1 k : ℤ) = ∑ k : Fin 4, P.eval (z.2 k : ℤ)) ∧
        (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card = 8 ∧
        (∑ r : Fin 3, sigmaFin8 (pick3 (permAvoidLeft i) r) *
          (concatFin8 z.1 z.2 (pick3 (permAvoidLeft i) r) : ℤ)) =
          G (fun m => concatFin8 z.1 z.2 (rest5 (permAvoidLeft i) m))) := by
    intro z hz
    obtain ⟨hzTT, hP, h8, hsum⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨hzTT, hP, h8, ?_⟩
    rw [sum_pick3_avoidLeft]
    dsimp [G]
    rw [rest5_avoidLeft_succ i a, rest5_avoidLeft_succ i b]
    exact hsum
  exact (by exact_mod_cast Finset.card_le_card hsub : (_ : ℝ) ≤ _).trans (hbd (permAvoidLeft i) G M hM A hA)

private theorem right3_eq_left21_bound (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (ε : ℝ) (hε : 0 < ε) (j a b : Fin 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let T := Fintype.piFinset fun _ : Fin 4 => A
      let U := fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) => Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ
      ((T.product T).filter (fun z =>
        (∑ k : Fin 4, P.eval (z.1 k : ℤ) = ∑ k : Fin 4, P.eval (z.2 k : ℤ)) ∧
        (U z).card = 8 ∧
        (∑ k : Fin 4, (z.2 k : ℤ)) - (z.2 j : ℤ) = 2 * (z.1 a : ℤ) + (z.1 b : ℤ))).card ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
  obtain ⟨C, hC, hbd⟩ := bounded_signed3_cubic_bound P hdeg ε hε
  refine ⟨C, hC, fun M hM A hA => ?_⟩
  let G : (Fin 5 → ℕ) → ℤ := fun w =>
    -(2 * (w ⟨a.val + 1, by omega⟩ : ℤ) + (w ⟨b.val + 1, by omega⟩ : ℤ))
  have hsub :
      ((Fintype.piFinset fun _ : Fin 4 => A).product (Fintype.piFinset fun _ : Fin 4 => A)).filter (fun z =>
        (∑ k : Fin 4, P.eval (z.1 k : ℤ) = ∑ k : Fin 4, P.eval (z.2 k : ℤ)) ∧
        (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card = 8 ∧
        (∑ k : Fin 4, (z.2 k : ℤ)) - (z.2 j : ℤ) = 2 * (z.1 a : ℤ) + (z.1 b : ℤ)) ⊆
      ((Fintype.piFinset fun _ : Fin 4 => A).product (Fintype.piFinset fun _ : Fin 4 => A)).filter (fun z =>
        (∑ k : Fin 4, P.eval (z.1 k : ℤ) = ∑ k : Fin 4, P.eval (z.2 k : ℤ)) ∧
        (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card = 8 ∧
        (∑ r : Fin 3, sigmaFin8 (pick3 (permAvoidRight j) r) *
          (concatFin8 z.1 z.2 (pick3 (permAvoidRight j) r) : ℤ)) =
          G (fun m => concatFin8 z.1 z.2 (rest5 (permAvoidRight j) m))) := by
    intro z hz
    obtain ⟨hzTT, hP, h8, hsum⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨hzTT, hP, h8, ?_⟩
    rw [sum_pick3_avoidRight]
    dsimp [G]
    rw [rest5_avoidRight_succ j a, rest5_avoidRight_succ j b, hsum]
  exact (by exact_mod_cast Finset.card_le_card hsub : (_ : ℝ) ≤ _).trans (hbd (permAvoidRight j) G M hM A hA)

end GoldbachCubicSigned3Proof

theorem Conjectures.Cuts.Taskb05654e7434f6327f2f38bbd :
  ∀ P : Polynomial ℤ, P.natDegree = 3 → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let T := Fintype.piFinset fun _ : Fin 4 => A
      let w : (Fin 4 → ℕ) → ℤ := fun t => ∑ j : Fin 4, P.eval (t j : ℤ)
      let U := fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) => Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ
      ((T.product T).filter (fun z =>
        w z.1 = w z.2 ∧ (U z).card = 8 ∧
        (|(∑ j : Fin 4, (z.1 j : ℤ)) - (∑ j : Fin 4, (z.2 j : ℤ))| ≤ 2 ∨
         (∃ i j : Fin 4, (∑ k : Fin 4, (z.1 k : ℤ)) - (z.1 i : ℤ) = (∑ k : Fin 4, (z.2 k : ℤ)) - (z.2 j : ℤ)) ∨
         (∃ i a b : Fin 4, (∑ k : Fin 4, (z.1 k : ℤ)) - (z.1 i : ℤ) = 2 * (z.2 a : ℤ) + (z.2 b : ℤ)) ∨
         (∃ j a b : Fin 4, (∑ k : Fin 4, (z.2 k : ℤ)) - (z.2 j : ℤ) = 2 * (z.1 a : ℤ) + (z.1 b : ℤ))))).card ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
  intro P hdeg ε hε
  obtain ⟨Ch0, hCh0, bh0⟩ := GoldbachCubicSigned3Proof.sum_diff_bound_of_h P hdeg ε hε (-2)
  obtain ⟨Ch1, hCh1, bh1⟩ := GoldbachCubicSigned3Proof.sum_diff_bound_of_h P hdeg ε hε (-1)
  obtain ⟨Ch2, hCh2, bh2⟩ := GoldbachCubicSigned3Proof.sum_diff_bound_of_h P hdeg ε hε 0
  obtain ⟨Ch3, hCh3, bh3⟩ := GoldbachCubicSigned3Proof.sum_diff_bound_of_h P hdeg ε hε 1
  obtain ⟨Ch4, hCh4, bh4⟩ := GoldbachCubicSigned3Proof.sum_diff_bound_of_h P hdeg ε hε 2
  have h1 : ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let T := Fintype.piFinset fun _ : Fin 4 => A
      let U := fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) => Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ
      ((T.product T).filter (fun z =>
        (∑ k : Fin 4, P.eval (z.1 k : ℤ) = ∑ k : Fin 4, P.eval (z.2 k : ℤ)) ∧ (U z).card = 8 ∧
        |(∑ k : Fin 4, (z.1 k : ℤ)) - (∑ k : Fin 4, (z.2 k : ℤ))| ≤ 2)).card ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
    refine ⟨Ch0 + Ch1 + Ch2 + Ch3 + Ch4, by linarith, fun M hM A hA => ?_⟩
    let T := Fintype.piFinset fun _ : Fin 4 => A
    let U := fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) => Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ
    let F (h : ℤ) := (T.product T).filter (fun z =>
      (∑ k : Fin 4, P.eval (z.1 k : ℤ) = ∑ k : Fin 4, P.eval (z.2 k : ℤ)) ∧ (U z).card = 8 ∧
      (∑ k : Fin 4, (z.1 k : ℤ)) - (∑ k : Fin 4, (z.2 k : ℤ)) = h)
    let S := (T.product T).filter (fun z =>
      (∑ k : Fin 4, P.eval (z.1 k : ℤ) = ∑ k : Fin 4, P.eval (z.2 k : ℤ)) ∧ (U z).card = 8 ∧
      |(∑ k : Fin 4, (z.1 k : ℤ)) - (∑ k : Fin 4, (z.2 k : ℤ))| ≤ 2)
    have hsub : S ⊆ F (-2) ∪ F (-1) ∪ F 0 ∪ F 1 ∪ F 2 := by
      intro z hz
      obtain ⟨hzTT, hP, h8, habs⟩ := Finset.mem_filter.mp hz
      have hcases : (∑ k : Fin 4, (z.1 k : ℤ)) - (∑ k : Fin 4, (z.2 k : ℤ)) = -2 ∨
          (∑ k : Fin 4, (z.1 k : ℤ)) - (∑ k : Fin 4, (z.2 k : ℤ)) = -1 ∨
          (∑ k : Fin 4, (z.1 k : ℤ)) - (∑ k : Fin 4, (z.2 k : ℤ)) = 0 ∨
          (∑ k : Fin 4, (z.1 k : ℤ)) - (∑ k : Fin 4, (z.2 k : ℤ)) = 1 ∨
          (∑ k : Fin 4, (z.1 k : ℤ)) - (∑ k : Fin 4, (z.2 k : ℤ)) = 2 := by
        rw [abs_le] at habs; omega
      rcases hcases with h | h | h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzTT, hP, h8, h⟩))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzTT, hP, h8, h⟩))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzTT, hP, h8, h⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzTT, hP, h8, h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzTT, hP, h8, h⟩)
    have hcard : S.card ≤ (F (-2)).card + (F (-1)).card + (F 0).card + (F 1).card + (F 2).card := by
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have := Finset.card_union_le (F (-2) ∪ F (-1) ∪ F 0) (F 1)
      have := Finset.card_union_le (F (-2) ∪ F (-1)) (F 0)
      have := Finset.card_union_le (F (-2)) (F (-1))
      omega
    have h0' := bh0 M hM A hA
    have h1' := bh1 M hM A hA
    have h2' := bh2 M hM A hA
    have h3' := bh3 M hM A hA
    have h4' := bh4 M hM A hA
    have hcR : (S.card : ℝ) ≤ (F (-2)).card + (F (-1)).card + (F 0).card + (F 1).card + (F 2).card := by exact_mod_cast hcard
    change (S.card : ℝ) ≤ _
    linarith
  have h2 : ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let T := Fintype.piFinset fun _ : Fin 4 => A
      let U := fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) => Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ
      ((T.product T).filter (fun z =>
        (∑ k : Fin 4, P.eval (z.1 k : ℤ) = ∑ k : Fin 4, P.eval (z.2 k : ℤ)) ∧ (U z).card = 8 ∧
        ∃ i j : Fin 4, (∑ k : Fin 4, (z.1 k : ℤ)) - (z.1 i : ℤ) = (∑ k : Fin 4, (z.2 k : ℤ)) - (z.2 j : ℤ))).card ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
    have hall : ∀ p : Fin 4 × Fin 4, ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
        let T := Fintype.piFinset fun _ : Fin 4 => A
        let U := fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) => Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ
        ((T.product T).filter (fun z =>
          (∑ k : Fin 4, P.eval (z.1 k : ℤ) = ∑ k : Fin 4, P.eval (z.2 k : ℤ)) ∧ (U z).card = 8 ∧
          (∑ k : Fin 4, (z.1 k : ℤ)) - (z.1 p.1 : ℤ) = (∑ k : Fin 4, (z.2 k : ℤ)) - (z.2 p.2 : ℤ))).card ≤
          C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := fun p => GoldbachCubicSigned3Proof.left3_eq_right3_bound P hdeg ε hε p.1 p.2
    choose Cf hCfpos hCf using hall
    refine ⟨∑ p : Fin 4 × Fin 4, Cf p, Finset.sum_pos (fun p _ => hCfpos p) Finset.univ_nonempty, fun M hM A hA => ?_⟩
    let T := Fintype.piFinset fun _ : Fin 4 => A
    let U := fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) => Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ
    let S := (T.product T).filter (fun z =>
      (∑ k : Fin 4, P.eval (z.1 k : ℤ) = ∑ k : Fin 4, P.eval (z.2 k : ℤ)) ∧ (U z).card = 8 ∧
      ∃ i j : Fin 4, (∑ k : Fin 4, (z.1 k : ℤ)) - (z.1 i : ℤ) = (∑ k : Fin 4, (z.2 k : ℤ)) - (z.2 j : ℤ))
    let sl (p : Fin 4 × Fin 4) := (T.product T).filter (fun z =>
      (∑ k : Fin 4, P.eval (z.1 k : ℤ) = ∑ k : Fin 4, P.eval (z.2 k : ℤ)) ∧ (U z).card = 8 ∧
      (∑ k : Fin 4, (z.1 k : ℤ)) - (z.1 p.1 : ℤ) = (∑ k : Fin 4, (z.2 k : ℤ)) - (z.2 p.2 : ℤ))
    have hcov : S ⊆ Finset.univ.biUnion sl := by
      intro z hz
      obtain ⟨hzTT, hP, h8, i, j, hij⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, Finset.mem_filter.mpr ⟨hzTT, hP, h8, hij⟩⟩
    calc
      (S.card : ℝ) ≤ ∑ p : Fin 4 × Fin 4, ((sl p).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      _ ≤ ∑ p : Fin 4 × Fin 4, Cf p * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 :=
        Finset.sum_le_sum fun p _ => hCf p M hM A hA
      _ = (∑ p : Fin 4 × Fin 4, Cf p) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
        simp_rw [← Finset.sum_mul]
  have h3 : ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let T := Fintype.piFinset fun _ : Fin 4 => A
      let U := fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) => Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ
      ((T.product T).filter (fun z =>
        (∑ k : Fin 4, P.eval (z.1 k : ℤ) = ∑ k : Fin 4, P.eval (z.2 k : ℤ)) ∧ (U z).card = 8 ∧
        ∃ i a b : Fin 4, (∑ k : Fin 4, (z.1 k : ℤ)) - (z.1 i : ℤ) = 2 * (z.2 a : ℤ) + (z.2 b : ℤ))).card ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
    have hall : ∀ p : Fin 4 × Fin 4 × Fin 4, ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
        let T := Fintype.piFinset fun _ : Fin 4 => A
        let U := fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) => Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ
        ((T.product T).filter (fun z =>
          (∑ k : Fin 4, P.eval (z.1 k : ℤ) = ∑ k : Fin 4, P.eval (z.2 k : ℤ)) ∧ (U z).card = 8 ∧
          (∑ k : Fin 4, (z.1 k : ℤ)) - (z.1 p.1 : ℤ) = 2 * (z.2 p.2.1 : ℤ) + (z.2 p.2.2 : ℤ))).card ≤
          C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := fun p => GoldbachCubicSigned3Proof.left3_eq_right21_bound P hdeg ε hε p.1 p.2.1 p.2.2
    choose Cf hCfpos hCf using hall
    refine ⟨∑ p : Fin 4 × Fin 4 × Fin 4, Cf p, Finset.sum_pos (fun p _ => hCfpos p) Finset.univ_nonempty, fun M hM A hA => ?_⟩
    let T := Fintype.piFinset fun _ : Fin 4 => A
    let U := fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) => Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ
    let S := (T.product T).filter (fun z =>
      (∑ k : Fin 4, P.eval (z.1 k : ℤ) = ∑ k : Fin 4, P.eval (z.2 k : ℤ)) ∧ (U z).card = 8 ∧
      ∃ i a b : Fin 4, (∑ k : Fin 4, (z.1 k : ℤ)) - (z.1 i : ℤ) = 2 * (z.2 a : ℤ) + (z.2 b : ℤ))
    let sl (p : Fin 4 × Fin 4 × Fin 4) := (T.product T).filter (fun z =>
      (∑ k : Fin 4, P.eval (z.1 k : ℤ) = ∑ k : Fin 4, P.eval (z.2 k : ℤ)) ∧ (U z).card = 8 ∧
      (∑ k : Fin 4, (z.1 k : ℤ)) - (z.1 p.1 : ℤ) = 2 * (z.2 p.2.1 : ℤ) + (z.2 p.2.2 : ℤ))
    have hcov : S ⊆ Finset.univ.biUnion sl := by
      intro z hz
      obtain ⟨hzTT, hP, h8, i, a, b, hij⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_biUnion.mpr ⟨(i, a, b), Finset.mem_univ _, Finset.mem_filter.mpr ⟨hzTT, hP, h8, hij⟩⟩
    calc
      (S.card : ℝ) ≤ ∑ p : Fin 4 × Fin 4 × Fin 4, ((sl p).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      _ ≤ ∑ p : Fin 4 × Fin 4 × Fin 4, Cf p * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 :=
        Finset.sum_le_sum fun p _ => hCf p M hM A hA
      _ = (∑ p : Fin 4 × Fin 4 × Fin 4, Cf p) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
        simp_rw [← Finset.sum_mul]
  have h4 : ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let T := Fintype.piFinset fun _ : Fin 4 => A
      let U := fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) => Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ
      ((T.product T).filter (fun z =>
        (∑ k : Fin 4, P.eval (z.1 k : ℤ) = ∑ k : Fin 4, P.eval (z.2 k : ℤ)) ∧ (U z).card = 8 ∧
        ∃ j a b : Fin 4, (∑ k : Fin 4, (z.2 k : ℤ)) - (z.2 j : ℤ) = 2 * (z.1 a : ℤ) + (z.1 b : ℤ))).card ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
    have hall : ∀ p : Fin 4 × Fin 4 × Fin 4, ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
        let T := Fintype.piFinset fun _ : Fin 4 => A
        let U := fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) => Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ
        ((T.product T).filter (fun z =>
          (∑ k : Fin 4, P.eval (z.1 k : ℤ) = ∑ k : Fin 4, P.eval (z.2 k : ℤ)) ∧ (U z).card = 8 ∧
          (∑ k : Fin 4, (z.2 k : ℤ)) - (z.2 p.1 : ℤ) = 2 * (z.1 p.2.1 : ℤ) + (z.1 p.2.2 : ℤ))).card ≤
          C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := fun p => GoldbachCubicSigned3Proof.right3_eq_left21_bound P hdeg ε hε p.1 p.2.1 p.2.2
    choose Cf hCfpos hCf using hall
    refine ⟨∑ p : Fin 4 × Fin 4 × Fin 4, Cf p, Finset.sum_pos (fun p _ => hCfpos p) Finset.univ_nonempty, fun M hM A hA => ?_⟩
    let T := Fintype.piFinset fun _ : Fin 4 => A
    let U := fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) => Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ
    let S := (T.product T).filter (fun z =>
      (∑ k : Fin 4, P.eval (z.1 k : ℤ) = ∑ k : Fin 4, P.eval (z.2 k : ℤ)) ∧ (U z).card = 8 ∧
      ∃ j a b : Fin 4, (∑ k : Fin 4, (z.2 k : ℤ)) - (z.2 j : ℤ) = 2 * (z.1 a : ℤ) + (z.1 b : ℤ))
    let sl (p : Fin 4 × Fin 4 × Fin 4) := (T.product T).filter (fun z =>
      (∑ k : Fin 4, P.eval (z.1 k : ℤ) = ∑ k : Fin 4, P.eval (z.2 k : ℤ)) ∧ (U z).card = 8 ∧
      (∑ k : Fin 4, (z.2 k : ℤ)) - (z.2 p.1 : ℤ) = 2 * (z.1 p.2.1 : ℤ) + (z.1 p.2.2 : ℤ))
    have hcov : S ⊆ Finset.univ.biUnion sl := by
      intro z hz
      obtain ⟨hzTT, hP, h8, j, a, b, hij⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_biUnion.mpr ⟨(j, a, b), Finset.mem_univ _, Finset.mem_filter.mpr ⟨hzTT, hP, h8, hij⟩⟩
    calc
      (S.card : ℝ) ≤ ∑ p : Fin 4 × Fin 4 × Fin 4, ((sl p).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      _ ≤ ∑ p : Fin 4 × Fin 4 × Fin 4, Cf p * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 :=
        Finset.sum_le_sum fun p _ => hCf p M hM A hA
      _ = (∑ p : Fin 4 × Fin 4 × Fin 4, Cf p) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
        simp_rw [← Finset.sum_mul]
  obtain ⟨C₁, hC₁, b1⟩ := h1
  obtain ⟨C₂, hC₂, b2⟩ := h2
  obtain ⟨C₃, hC₃, b3⟩ := h3
  obtain ⟨C₄, hC₄, b4⟩ := h4
  refine ⟨C₁ + C₂ + C₃ + C₄, by linarith, fun M hM A hA => ?_⟩
  let T := Fintype.piFinset fun _ : Fin 4 => A
  let w : (Fin 4 → ℕ) → ℤ := fun t => ∑ j : Fin 4, P.eval (t j : ℤ)
  let U := fun z : (Fin 4 → ℕ) × (Fin 4 → ℕ) => Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ
  let S := (T.product T).filter (fun z =>
    w z.1 = w z.2 ∧ (U z).card = 8 ∧
    (|(∑ j : Fin 4, (z.1 j : ℤ)) - (∑ j : Fin 4, (z.2 j : ℤ))| ≤ 2 ∨
     (∃ i j : Fin 4, (∑ k : Fin 4, (z.1 k : ℤ)) - (z.1 i : ℤ) = (∑ k : Fin 4, (z.2 k : ℤ)) - (z.2 j : ℤ)) ∨
     (∃ i a b : Fin 4, (∑ k : Fin 4, (z.1 k : ℤ)) - (z.1 i : ℤ) = 2 * (z.2 a : ℤ) + (z.2 b : ℤ)) ∨
     (∃ j a b : Fin 4, (∑ k : Fin 4, (z.2 k : ℤ)) - (z.2 j : ℤ) = 2 * (z.1 a : ℤ) + (z.1 b : ℤ))))
  let S₁ := (T.product T).filter (fun z => w z.1 = w z.2 ∧ (U z).card = 8 ∧ |(∑ k : Fin 4, (z.1 k : ℤ)) - (∑ k : Fin 4, (z.2 k : ℤ))| ≤ 2)
  let S₂ := (T.product T).filter (fun z => w z.1 = w z.2 ∧ (U z).card = 8 ∧ ∃ i j : Fin 4, (∑ k : Fin 4, (z.1 k : ℤ)) - (z.1 i : ℤ) = (∑ k : Fin 4, (z.2 k : ℤ)) - (z.2 j : ℤ))
  let S₃ := (T.product T).filter (fun z => w z.1 = w z.2 ∧ (U z).card = 8 ∧ ∃ i a b : Fin 4, (∑ k : Fin 4, (z.1 k : ℤ)) - (z.1 i : ℤ) = 2 * (z.2 a : ℤ) + (z.2 b : ℤ))
  let S₄ := (T.product T).filter (fun z => w z.1 = w z.2 ∧ (U z).card = 8 ∧ ∃ j a b : Fin 4, (∑ k : Fin 4, (z.2 k : ℤ)) - (z.2 j : ℤ) = 2 * (z.1 a : ℤ) + (z.1 b : ℤ))
  have hsub : S ⊆ S₁ ∪ S₂ ∪ S₃ ∪ S₄ := by
    intro z hz
    obtain ⟨hzTT, hw, h8, hdisj⟩ := Finset.mem_filter.mp hz
    rcases hdisj with h | h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzTT, hw, h8, h⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzTT, hw, h8, h⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzTT, hw, h8, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzTT, hw, h8, h⟩)
  have hcard : S.card ≤ S₁.card + S₂.card + S₃.card + S₄.card := by
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have := Finset.card_union_le (S₁ ∪ S₂) S₃
    have := Finset.card_union_le S₁ S₂
    omega
  have hb1' := b1 M hM A hA
  have hb2' := b2 M hM A hA
  have hb3' := b3 M hM A hA
  have hb4' := b4 M hM A hA
  have hcR : (S.card : ℝ) ≤ S₁.card + S₂.card + S₃.card + S₄.card := by exact_mod_cast hcard
  change (S.card : ℝ) ≤ _
  linarith
