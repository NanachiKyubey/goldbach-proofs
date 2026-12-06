import GoldbachBridge.ReciprocalCofactors

namespace GoldbachBridge.RoughReflection
open Finset
open scoped Classical

/-- A zero difference contributes once per modulus. A nonzero difference
contributes at most once per positive divisor of its absolute value. -/
theorem divisor_collision_average {ι : Type*} (T : Finset ι) (M : Finset ℕ)
    (f : ι → ℕ) :
    ∑ q ∈ M, (T.filter (fun i => q ∣ f i)).card ≤
      ∑ i ∈ T, if f i = 0 then M.card else (f i).divisors.card := by
  classical
  have he : (∑ q ∈ M, (T.filter (fun i => q ∣ f i)).card) =
      ∑ i ∈ T, (M.filter (fun q => q ∣ f i)).card := by
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
  rw [he]
  apply sum_le_sum
  intro i _
  split_ifs with h
  · exact card_le_card (filter_subset ..)
  · apply card_le_card
    intro q hq
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hq).2, h⟩

/-- If just one denominator contains a prime, clearing all denominators of
a zero sum forces that prime to divide the corresponding numerator. -/
theorem isolated_denominator_prime {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (d : ι → ℕ) (w : ι → ℤ) {i : ι} (hi : i ∈ S) {p : ℕ} (hp : p.Prime)
    (hd : p ∣ d i) (hother : ∀ j ∈ S.erase i, ¬p ∣ d j)
    (hs : ∑ j ∈ S, w j * ∏ l ∈ S.erase j, (d l : ℤ) = 0) :
    (p : ℤ) ∣ w i := by
  have hprime := Nat.prime_iff_prime_int.mp hp
  have hrest : (p : ℤ) ∣ ∑ j ∈ S.erase i, w j * ∏ l ∈ S.erase j, (d l : ℤ) := by
    apply dvd_sum
    intro j hj
    have hj' : i ∈ S.erase j := mem_erase.mpr ⟨(mem_erase.mp hj).1.symm, hi⟩
    have hd' : (p : ℤ) ∣ d i := by exact_mod_cast hd
    exact dvd_mul_of_dvd_right (hd'.trans (dvd_prod_of_mem (fun l => (d l : ℤ)) hj')) _
  have he := sum_erase_add (s := S) (fun j => w j * ∏ l ∈ S.erase j, (d l : ℤ)) hi
  rw [hs] at he
  have hterm : (p : ℤ) ∣ w i * ∏ l ∈ S.erase i, (d l : ℤ) :=
    (dvd_add_right hrest).mp (he ▸ dvd_zero _)
  apply (hprime.dvd_mul.mp hterm).resolve_right
  intro h
  obtain ⟨j, hj, hj'⟩ := (hprime.dvd_finsetProd_iff _).mp h
  exact hother j hj (by exact_mod_cast hj')

/-- Clearing a rational relation among reciprocal primes determines every
multiplicity difference as soon as its absolute value is below its prime. -/
theorem reciprocal_prime_multiplicities (S : Finset ℕ) (w : ℕ → ℤ)
    (hp : ∀ p ∈ S, p.Prime) (hw : ∀ p ∈ S, |w p| < (p : ℤ))
    (hs : ∑ p ∈ S, w p * ∏ l ∈ S.erase p, (l : ℤ) = 0) :
    ∀ p ∈ S, w p = 0 := by
  intro p hmem
  apply small_multiple_zero (by exact_mod_cast (hp p hmem).pos) _ (hw p hmem)
  apply isolated_denominator_prime S id w hmem (hp p hmem) (dvd_refl p) _ hs
  intro l hl hd
  have hh := mem_erase.mp hl
  exact hh.1 ((Nat.prime_dvd_prime_iff_eq (hp p hmem) (hp l hh.2)).mp hd).symm

/-- Orthogonality for any two residues, including at composite modulus. -/
theorem complete_residue_gram {q : ℕ} [NeZero q] (a b : ZMod q) :
    ∑ t : ZMod q, ZMod.stdAddChar (a*t) * star (ZMod.stdAddChar (b*t)) =
      if a=b then (q : ℂ) else 0 := by
  have he (t : ZMod q) : ZMod.stdAddChar (a*t) * star (ZMod.stdAddChar (b*t)) =
      ZMod.stdAddChar ((a-b)*t) := by
    rw [sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
    rfl
  simp only [he]
  by_cases h : a=b
  · simp [h]
  · simp only [if_neg h]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q (sub_ne_zero.mpr h))

/-- Complete second moment of arbitrary weighted residues, bounded by
the number of equal pairs. The residues can themselves be sums of primes' inverses. -/
theorem complete_residue_energy {ι : Type*} {q : ℕ} [NeZero q] (S : Finset ι)
    (f : ι → ZMod q) (c : ι → ℂ) (hc : ∀ i ∈ S, ‖c i‖ ≤ 1) :
    ∑ t : ZMod q, ‖∑ i ∈ S, c i * ZMod.stdAddChar (f i*t)‖^2 ≤
      (q : ℝ) * ∑ i ∈ S, ((S.filter (fun j => f i=f j)).card : ℝ) := by
  classical
  let E i (t : ZMod q) := ZMod.stdAddChar (f i*t)
  have he (i j : ι) : (∑ t : ZMod q, E i t * star (E j t)) =
      if f i=f j then (q : ℂ) else 0 := complete_residue_gram _ _
  have hpos : 0 ≤ ∑ t : ZMod q, ‖∑ i ∈ S, c i * E i t‖^2 :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  calc
    _ = ‖((∑ t : ZMod q, ‖∑ i ∈ S, c i * E i t‖^2 : ℝ) : ℂ)‖ :=
      (Complex.norm_of_nonneg hpos).symm
    _ = _ := congrArg (fun v : ℂ => ‖v‖) (complex_gram_sum S univ E c)
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, (if f i=f j then (q : ℝ) else 0) := by
      apply (norm_sum_le ..).trans
      apply sum_le_sum
      intro i hi
      apply (norm_sum_le ..).trans
      apply sum_le_sum
      intro j hj
      rw [he]
      split_ifs
      · simp only [norm_mul, norm_star, Complex.norm_natCast]
        exact mul_le_of_le_one_left (by positivity)
          (mul_le_one₀ (hc i hi) (norm_nonneg _) (hc j hj))
      · simp
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- Complete even moments of a weighted Fourier sum are bounded by the
number of congruences between two ordered k-tuples of its frequencies. -/
theorem complete_even_residue_moment {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q]
    (f : ι → ZMod q) (c : ι → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) (k : ℕ) :
    ∑ t : ZMod q, ‖∑ i, c i * ZMod.stdAddChar (f i*t)‖^(2*k) ≤ (q : ℝ) *
      ∑ u : Fin k → ι, ((univ.filter (fun v : Fin k → ι =>
        (∑ j, f (u j)) = ∑ j, f (v j))).card : ℝ) := by
  classical
  let A (u : Fin k → ι) := ∏ j, c (u j)
  let B (u : Fin k → ι) := ∑ j, f (u j)
  have he (t : ZMod q) : (∑ i, c i * ZMod.stdAddChar (f i*t))^k =
      ∑ u, A u * ZMod.stdAddChar (B u * t) := by
    rw [Fintype.sum_pow]
    apply sum_congr rfl
    intro u _
    have hsum (S : Finset (Fin k)) : ZMod.stdAddChar (∑ j ∈ S, f (u j)*t) =
        ∏ j ∈ S, ZMod.stdAddChar (f (u j)*t) := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert j S hj ih => rw [sum_insert hj, prod_insert hj, AddChar.map_add_eq_mul, ih]
    simp only [A, B, prod_mul_distrib, sum_mul, hsum]
  have ha (u : Fin k → ι) : ‖A u‖ ≤ 1 := by
    rw [show A u = ∏ j, c (u j) from rfl, norm_prod]
    exact prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => hc (u j))
  calc
    _ = ∑ t : ZMod q, ‖(∑ i, c i * ZMod.stdAddChar (f i*t))^k‖^2 := by
      simp only [norm_pow, ← pow_mul, Nat.mul_comm k 2]
    _ = ∑ t : ZMod q, ‖∑ u, A u * ZMod.stdAddChar (B u*t)‖^2 := by simp_rw [he]
    _ ≤ _ := complete_residue_energy univ B A (fun u _ => ha u)

/-- The algebra in Vaughan's identity. In the Dirichlet convolution ring,
m is Möbius, z is zeta and v is von Mangoldt. -/
theorem two_cut_convolution_identity {A : Type*} [CommRing A] (m z v mLo vLo : A)
    (hm : m*z = 1) :
    v = vLo + mLo*(v*z) - mLo*vLo*z + (m-mLo)*(v-vLo)*z := by
  linear_combination (vLo-v)*hm

/-- On the thin band the product of marked-prime and opposite-divisor
scales is below P squared for an upper-window P. This supplies both
the Type I completion margin and the Type II fourth-tuple moment. -/
theorem upper_anchor_moment_margins {p h l d x y : ℚ}
    (hp : 3335/10000 ≤ p) (hl : l ≤ 1/100000) (hh : h ≤ 1+l-p)
    (hd : d ≤ 1/5000) (hxy : p ≤ 2*x) (hy : 1/5000 ≤ y) :
    p-d-h/2-l > 1/100000 ∧ h < 4*x ∧ y/8-l > 1/100000 := by
  exact ⟨by linarith, by linarith, by linarith⟩

/-- A loss in this particular upper bound on the balanced long-product
example persists for every moment order and every splitting exponent. -/
theorem balanced_moment_loss (k : ℕ) (hk : 1 ≤ k) (x : ℚ) :
    3/25 ≤ 1/5 - (68/100-x-max 0 (72/100-k*x))/(2*(k : ℚ)) := by
  have hk' : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have hkpos : 0 < (k : ℚ) := by linarith
  let M := max 0 (72/100-(k : ℚ)*x)
  have hM : 0 ≤ M := le_max_left ..
  have hM' : 72/100-(k : ℚ)*x ≤ M := le_max_right ..
  have hprod : (0 : ℚ) ≤ ((k : ℚ)-2)*(4*k-9) := by
    by_cases hsmall : k ≤ 2
    · interval_cases k <;> norm_num
    · have h3 : (3 : ℚ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
      exact mul_nonneg (by linarith) (by linarith)
  have hb : (68/100-x-M)/(2*(k : ℚ)) ≤ 8/100 := by
    apply (div_le_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_left _ hkpos
    nlinarith [mul_nonneg (sub_nonneg.mpr hk') hM]
  change 3/25 ≤ 1/5 - (68/100-x-M)/(2*(k : ℚ))
  linarith

end GoldbachBridge.RoughReflection
