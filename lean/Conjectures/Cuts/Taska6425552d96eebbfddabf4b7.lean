import Mathlib
import Conjectures.Goldbach.AnalyticLargeSieve
import Conjectures.Goldbach.FrontierMedcoreGallagherBand
import Conjectures.Goldbach.MajorArcAbelApproximation

open Finset

namespace RoadmapBrun

theorem partialChoose (n r : ℕ) :
    (∑ j ∈ range (r + 1), (-1 : ℤ) ^ j * ((n + 1).choose j : ℤ)) =
      (-1 : ℤ) ^ r * (n.choose r : ℤ) :=
  Int.alternating_sum_range_choose_eq_choose

theorem truncatedChoose (n r : ℕ) :
    (∑ j ∈ range (n + 1), if j ≤ r then (-1 : ℤ) ^ j * (n.choose j : ℤ) else 0) =
      ∑ j ∈ range (r + 1), (-1 : ℤ) ^ j * (n.choose j : ℤ) := by
  classical
  rw [← sum_filter]
  refine sum_subset ?_ ?_
  · intro j hj
    exact mem_range.mpr (by have h := (mem_filter.mp hj).2; omega)
  · intro j hj hj'
    have hjr : j ≤ r := by have h := mem_range.mp hj; omega
    have hjn : n < j := by
      by_contra hn
      exact hj' (mem_filter.mpr ⟨mem_range.mpr (by omega), hjr⟩)
    simp [Nat.choose_eq_zero_of_lt hjn]

theorem truncated_nonneg (s : Finset ℕ) (k : ℕ) :
    0 ≤ ∑ u ∈ s.powerset with u.card ≤ 2 * k, (-1 : ℤ) ^ u.card := by
  classical
  rw [sum_filter]
  rw [sum_powerset_apply_card (fun j => if j ≤ 2 * k then (-1 : ℤ) ^ j else 0)]
  simp only [nsmul_eq_mul]
  simp_rw [mul_ite, mul_zero, mul_comm ((↑(s.card.choose _) : ℤ))]
  rw [truncatedChoose]
  cases h : s.card with
  | zero =>
      rw [sum_eq_single 0]
      · simp
      · intro j hj hj0
        rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj0)]
        simp
      · simp
  | succ n =>
      rw [partialChoose, pow_mul]
      norm_num

theorem omitted_weight (s : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ s, 0 ≤ w p) (k : ℕ) :
    (∑ u ∈ s.powerset with k < u.card, ∏ p ∈ u, w p) ≤
      (∏ p ∈ s, (1 + 2 * w p)) / 2 ^ k := by
  classical
  rw [le_div_iff₀ (by positivity), prod_one_add, sum_mul]
  calc
    (∑ u ∈ s.powerset with k < u.card, (∏ p ∈ u, w p) * 2 ^ k)
      ≤ ∑ u ∈ s.powerset with k < u.card, ∏ p ∈ u, 2 * w p := by
        refine sum_le_sum fun u hu => ?_
        have hs : u ⊆ s := mem_powerset.mp (mem_filter.mp hu).1
        rw [prod_mul_distrib, prod_const, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (mem_filter.mp hu).2.le)
          (prod_nonneg fun p hp => hw p (hs hp))
    _ ≤ ∑ u ∈ s.powerset, ∏ p ∈ u, 2 * w p := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u hu _ => ?_
        exact prod_nonneg fun p hp => mul_nonneg (by norm_num) (hw p (mem_powerset.mp hu hp))

def primeProduct (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

noncomputable def vol (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1 - (p : ℝ)⁻¹)

def primes (Q : ℕ) : Finset ℕ := (Icc 2 Q).filter Nat.Prime

noncomputable def sieve (P : Finset ℕ) (k n : ℕ) : ℝ :=
  (∑ s ∈ (P.filter (· ∣ n)).powerset with s.card ≤ 2 * k, (-1 : ℝ) ^ s.card) / vol P

theorem vol_pos (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) : 0 < vol P := by
  apply prod_pos
  intro p hp
  have h : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by have := hP p hp; omega)
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ h)

theorem sieve_nonneg (P : Finset ℕ) (k n : ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    0 ≤ sieve P k n := by
  have h := truncated_nonneg (P.filter (· ∣ n)) k
  have h' : 0 ≤ ∑ s ∈ (P.filter (· ∣ n)).powerset with s.card ≤ 2 * k,
      (-1 : ℝ) ^ s.card := by exact_mod_cast h
  exact div_nonneg h' (vol_pos P hP).le

theorem primeProduct_dvd (P : Finset ℕ) (n : ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    primeProduct P ∣ n ↔ ∀ p ∈ P, p ∣ n := by
  constructor
  · intro h p hp
    exact (dvd_prod_of_mem (fun x => x) hp).trans h
  · intro h
    exact prod_primes_dvd n (fun p hp => Nat.prime_iff.mp (hP p hp)) h

theorem sieve_sum (P : Finset ℕ) (k n : ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    sieve P k n =
      ∑ s ∈ P.powerset with s.card ≤ 2 * k,
        if primeProduct s ∣ n then (-1 : ℝ) ^ s.card / vol P else 0 := by
  unfold sieve
  rw [sum_div, ← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext s
  simp only [mem_filter, mem_powerset]
  constructor
  · rintro ⟨hsub, hcard⟩
    have hmem : s ⊆ P := fun p hp => (mem_filter.mp (hsub hp)).1
    exact ⟨⟨hmem, hcard⟩, (primeProduct_dvd s n (fun p hp => hP p (hmem hp))).2
      (fun p hp => (mem_filter.mp (hsub hp)).2)⟩
  · rintro ⟨⟨hsub, hcard⟩, hdvd⟩
    exact ⟨fun p hp => mem_filter.mpr ⟨hsub hp,
      (primeProduct_dvd s n (fun p hp => hP p (hsub hp))).1 hdvd p hp⟩, hcard⟩

theorem primeProduct_pos (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    0 < primeProduct s :=
  prod_pos fun p hp => by have := hs p hp; omega

theorem primeProduct_bounds (Q : ℕ) (s : Finset ℕ) (hs : s ⊆ Icc 2 Q) :
    2 ^ s.card ≤ primeProduct s ∧ primeProduct s ≤ Q ^ s.card := by
  constructor
  · rw [← prod_const]
    exact prod_le_prod' fun p hp => (mem_Icc.mp (hs hp)).1
  · rw [← prod_const]
    exact prod_le_prod' fun p hp => (mem_Icc.mp (hs hp)).2

theorem nat_ratio_product (Q : ℕ) (hQ : 1 ≤ Q) :
    ∏ p ∈ Icc 2 Q, ((p : ℝ) - 1) / p = (Q : ℝ)⁻¹ := by
  induction Q, hQ using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      rw [show Icc 2 (n + 1) = insert (n + 1) (Icc 2 n) by
        ext p
        simp only [mem_Icc, mem_insert]
        omega]
      rw [prod_insert (by simp)]
      rw [ih, Nat.cast_succ]
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp
      <;> ring

theorem inv_vol_le (P : Finset ℕ) {Q : ℕ} (hQ : 1 ≤ Q) (hP : P ⊆ Icc 2 Q) :
    (vol P)⁻¹ ≤ Q := by
  have hpos : 0 < vol P := vol_pos P (fun p hp => (mem_Icc.mp (hP hp)).1)
  have hall : ∏ p ∈ Icc 2 Q, (1 - (p : ℝ)⁻¹) = (Q : ℝ)⁻¹ := by
    rw [← nat_ratio_product Q hQ]
    refine prod_congr rfl fun p hp => ?_
    have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast (by have := (mem_Icc.mp hp).1; omega : p ≠ 0)
    field_simp
  have hprod : (Q : ℝ)⁻¹ ≤ vol P := by
    rw [← hall]
    refine prod_le_prod_of_subset_of_le_one₀ hP ?_ ?_
    · intro p hp
      have h : (1 : ℝ) < p := by
        exact_mod_cast (by have := (mem_Icc.mp hp).1; omega : 1 < p)
      exact sub_nonneg.mpr (inv_lt_one_of_one_lt₀ h).le
    · intro p hp _
      have hp' : (0 : ℝ) ≤ p := by positivity
      exact sub_le_self _ (inv_nonneg.mpr hp')
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  simpa only [inv_inv] using (inv_le_inv₀ hpos (inv_pos.mpr hQ')).mpr hprod

theorem bumped_inverse_product (P : Finset ℕ) {Q : ℕ} (hQ : 1 ≤ Q)
    (hP : P ⊆ Icc 2 Q) :
    ∏ p ∈ P, (1 + 2 * (p : ℝ)⁻¹) ≤ (Q : ℝ)^2 := by
  have hp0 : ∀ p ∈ P, 0 < 1 - (p : ℝ)⁻¹ := by
    intro p hp
    have h : (1 : ℝ) < p := by
      exact_mod_cast (by have := (mem_Icc.mp (hP hp)).1; omega : 1 < p)
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ h)
  calc
    (∏ p ∈ P, (1 + 2 * (p : ℝ)⁻¹))
        ≤ ∏ p ∈ P, ((1 - (p : ℝ)⁻¹)⁻¹)^2 := by
      refine prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
      let a := (p : ℝ)⁻¹
      have ha : 0 ≤ a := by positivity
      have ha1 : 0 < 1 - a := hp0 p hp
      change 1 + 2 * a ≤ ((1 - a)⁻¹)^2
      rw [inv_pow, inv_eq_one_div, le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sq_nonneg a) (show 0 ≤ 3 - 2 * a by linarith)]
    _ = (vol P)⁻¹ ^ 2 := by simp only [vol, prod_inv_distrib, prod_pow]
    _ ≤ (Q : ℝ)^2 := by
      gcongr
      · exact inv_nonneg.mpr (vol_pos P (fun p hp => (mem_Icc.mp (hP hp)).1)).le
      · exact inv_vol_le P hQ hP

noncomputable def weight (s : Finset ℕ) : ℝ := ∏ p ∈ s, -(p : ℝ)⁻¹

theorem weight_eq (s : Finset ℕ) :
    weight s = (-1 : ℝ)^s.card / (primeProduct s : ℝ) := by
  simp only [weight, primeProduct, prod_neg, Nat.cast_prod, div_eq_mul_inv, prod_inv_distrib]

theorem abs_weight (s : Finset ℕ) :
    |weight s| = ∏ p ∈ s, (p : ℝ)⁻¹ := by
  rw [weight, abs_prod]
  apply prod_congr rfl
  intro p hp
  rw [abs_neg, abs_of_nonneg (by positivity)]

noncomputable def sieveTerm (q : ℕ) (s : Finset ℕ) : ℝ :=
  if q ∣ primeProduct s then weight s else 0

noncomputable def coeff (P : Finset ℕ) (k q : ℕ) : ℝ :=
  (∑ s ∈ P.powerset with s.card ≤ 2 * k, sieveTerm q s) / vol P

noncomputable def fullCoeff (P : Finset ℕ) (q : ℕ) : ℝ :=
  (∑ s ∈ P.powerset, sieveTerm q s) / vol P

theorem coeff_error (P : Finset ℕ) (k q : ℕ) {Q : ℕ} (hQ : 1 ≤ Q)
    (hP : P ⊆ Icc 2 Q) (hcut : (Q : ℝ)^4 ≤ 2 ^ (2 * k)) :
    |coeff P k q - fullCoeff P q| ≤ 1 / (Q : ℝ) := by
  classical
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hv : 0 < vol P := vol_pos P fun p hp => (mem_Icc.mp (hP hp)).1
  have he :
      coeff P k q - fullCoeff P q =
        -(∑ s ∈ P.powerset with 2 * k < s.card, sieveTerm q s) / vol P := by
    unfold coeff fullCoeff
    conv_lhs =>
      congr
      · skip
      · congr
        · rw [← sum_filter_add_sum_filter_not _ (fun s : Finset ℕ => s.card ≤ 2 * k)
                (sieveTerm q)]
    simp only [not_le]
    ring
  rw [he, abs_div, abs_neg, abs_of_pos hv, div_eq_mul_inv]
  have hs :
      |∑ s ∈ P.powerset with 2 * k < s.card, sieveTerm q s| ≤
        (Q : ℝ)^2 / 2^(2*k) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      (∑ s ∈ P.powerset with 2 * k < s.card, |sieveTerm q s|)
          ≤ ∑ s ∈ P.powerset with 2 * k < s.card, ∏ p ∈ s, (p : ℝ)⁻¹ := by
        refine sum_le_sum fun s hs => ?_
        unfold sieveTerm
        split_ifs with h
        · exact (abs_weight s).le
        · simp only [abs_zero]; positivity
      _ ≤ (∏ p ∈ P, (1 + 2 * (p : ℝ)⁻¹)) / 2 ^ (2 * k) :=
        omitted_weight P (fun p => (p : ℝ)⁻¹) (fun _ _ => by positivity) (2 * k)
      _ ≤ (Q : ℝ)^2 / 2 ^ (2 * k) :=
        div_le_div_of_nonneg_right (bumped_inverse_product P hQ hP) (by positivity)
  calc
    |∑ s ∈ P.powerset with 2 * k < s.card, sieveTerm q s| * (vol P)⁻¹
        ≤ ((Q : ℝ)^2 / 2^(2*k)) * Q :=
      mul_le_mul hs (inv_vol_le P hQ hP) (by positivity) (by positivity)
    _ ≤ 1 / (Q : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hQ0]
      calc ((Q : ℝ)^2 * Q) * Q = (Q : ℝ)^4 := by ring
           _ ≤ 1 * 2 ^ (2 * k) := by simpa only [one_mul] using hcut

theorem sum_subsets_containing (P U : Finset ℕ) (hU : U ⊆ P) (f : ℕ → ℝ) :
    (∑ s ∈ P.powerset with U ⊆ s, ∏ p ∈ s, f p) =
      (∏ p ∈ U, f p) * ∏ p ∈ P \ U, (1 + f p) := by
  classical
  rw [prod_one_add, mul_sum]
  refine sum_bij (fun s _ => s \ U) ?_ ?_ ?_ ?_
  · intro s hs
    have hsub := mem_powerset.mp (mem_filter.mp hs).1
    exact mem_powerset.mpr (fun p hp => mem_sdiff.mpr
      ⟨hsub (mem_sdiff.mp hp).1, (mem_sdiff.mp hp).2⟩)
  · intro s hs t ht he
    have hs' := sdiff_union_of_subset (mem_filter.mp hs).2
    have ht' := sdiff_union_of_subset (mem_filter.mp ht).2
    rw [← hs', ← ht', he]
  · intro s hs
    have ht := mem_powerset.mp hs
    refine ⟨U ∪ s, mem_filter.mpr ⟨mem_powerset.mpr (union_subset hU
      (ht.trans sdiff_subset)), subset_union_left⟩, ?_⟩
    exact union_sdiff_cancel_left (disjoint_sdiff.mono_right ht)
  · intro s hs
    rw [mul_comm, ← prod_union sdiff_disjoint, sdiff_union_of_subset (mem_filter.mp hs).2]

theorem squarefree_product (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    Squarefree (primeProduct s) := by
  have he : (primeProduct s).primeFactors = s := Nat.primeFactors_prod hs
  have h := Nat.squarefree_prod_primeFactors (primeProduct s)
  rw [he] at h
  exact h

theorem divisibility_subset (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (q : ℕ) (hq : Squarefree q) : q ∣ primeProduct s ↔ q.primeFactors ⊆ s := by
  have hsf := squarefree_product s hs
  have hf : (primeProduct s).primeFactors = s := Nat.primeFactors_prod hs
  constructor
  · intro h
    rw [← hf]
    exact Nat.primeFactors_mono h hsf.ne_zero
  · intro h
    rw [← Nat.prod_primeFactors_of_squarefree hq]
    exact prod_dvd_prod_of_subset _ _ _ h

open scoped ArithmeticFunction.Moebius

theorem fullCoeff_value (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (q : ℕ) :
    fullCoeff P q =
      if q.primeFactors ⊆ P then (ArithmeticFunction.moebius q : ℝ) / q.totient else 0 := by
  classical
  by_cases hq : Squarefree q
  · unfold fullCoeff
    by_cases hsub : q.primeFactors ⊆ P
    · rw [if_pos hsub]
      have hsum :
          (∑ s ∈ P.powerset, sieveTerm q s) =
            ∑ s ∈ P.powerset with q.primeFactors ⊆ s, weight s := by
        rw [sum_filter]
        refine sum_congr rfl fun s hs => ?_
        unfold sieveTerm
        simp only [divisibility_subset s (fun p hp => hP p (mem_powerset.mp hs hp)) q hq]
      rw [hsum]
      simp only [weight]
      rw [sum_subsets_containing P q.primeFactors hsub, ← weight, weight_eq]
      rw [show primeProduct q.primeFactors = q from Nat.prod_primeFactors_of_squarefree hq]
      have hvol : vol P = vol (P \ q.primeFactors) * vol q.primeFactors := by
        unfold vol
        rw [prod_sdiff hsub]
      rw [hvol]
      change ((-1:ℝ)^q.primeFactors.card / (q:ℝ) * vol (P \ q.primeFactors)) /
        (vol (P \ q.primeFactors) * vol q.primeFactors) = _
      have hmo : (ArithmeticFunction.moebius q : ℝ) = (-1 : ℝ)^q.primeFactors.card := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hq, Int.cast_pow, Int.cast_neg,
          Int.cast_one]
        unfold ArithmeticFunction.cardFactors
        congr 1
        exact (List.toFinset_card_of_nodup hq.nodup_primeFactorsList).symm
      have ht : (q.totient : ℝ) = (q : ℝ) * vol q.primeFactors := by
        unfold vol
        have h := congrArg (fun r : ℚ => (r : ℝ)) (Nat.totient_eq_mul_prod_factors q)
        simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
          Rat.cast_inv] using h
      rw [hmo, ht]
      have hV1 : 0 < vol (P \ q.primeFactors) :=
        vol_pos _ (fun p hp => (hP p (mem_sdiff.mp hp).1).two_le)
      have hV2 : 0 < vol q.primeFactors :=
        vol_pos _ (fun p hp => (hP p (hsub hp)).two_le)
      have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
      field_simp
    · rw [if_neg hsub]
      refine (congrArg (fun u : ℝ => u / vol P) ?_).trans (zero_div _)
      refine sum_eq_zero fun s hs => if_neg ?_
      intro hd
      exact hsub ((divisibility_subset s (fun p hp => hP p (mem_powerset.mp hs hp)) q hq).1
        hd |>.trans (mem_powerset.mp hs))
  · simp only [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq, Int.cast_zero, zero_div,
      ite_self, fullCoeff]
    refine (congrArg (fun u : ℝ => u / vol P) ?_).trans (zero_div _)
    refine sum_eq_zero fun s hs => if_neg ?_
    exact fun hd => hq ((squarefree_product s
      (fun p hp => hP p (mem_powerset.mp hs hp))).squarefree_of_dvd hd)

theorem totient_square (q : ℕ) (hq : Squarefree q) : q ≤ 2 * q.totient ^ 2 := by
  let s := q.primeFactors.erase 2
  have hp : ∀ p ∈ s, p ≤ (p - 1) ^ 2 := by
    intro p hp
    have h := mem_erase.mp hp
    have hprime := Nat.prime_of_mem_primeFactors h.2
    have h3 : 3 ≤ p := by have := hprime.two_le; omega
    have hp' : p - 1 + 1 = p := by omega
    have h2 : 2 ≤ p - 1 := by omega
    nlinarith
  have hprod : (∏ p ∈ s, p) ≤ (∏ p ∈ s, (p - 1)) ^ 2 := by
    rw [← prod_pow]
    exact prod_le_prod' hp
  have ht : q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hq,
      Nat.div_self (Nat.pos_of_ne_zero hq.ne_zero), one_mul]
  have hrep : (∏ p ∈ q.primeFactors, p) = q := Nat.prod_primeFactors_of_squarefree hq
  by_cases h2 : 2 ∈ q.primeFactors
  · have h := insert_erase h2
    rw [← h] at ht hrep
    rw [prod_insert (notMem_erase 2 _)] at ht hrep
    norm_num at ht
    rw [ht]
    calc
      q = 2 * (∏ p ∈ s, p) := hrep.symm
      _ ≤ _ := Nat.mul_le_mul_left 2 hprod
  · have h := erase_eq_of_notMem h2
    simpa only [s, h, hrep, ← ht] using hprod.trans (by omega :
      (∏ p ∈ s, (p - 1)) ^ 2 ≤ 2 * (∏ p ∈ s, (p - 1)) ^ 2)

noncomputable def modelCoeff (Q q : ℕ) : ℝ :=
  if q ≤ Q then (ArithmeticFunction.moebius q : ℝ) / q.totient else 0

theorem full_model (Q q : ℕ) (hq : q ≤ Q) :
    fullCoeff (primes Q) q = modelCoeff Q q := by
  have hp : ∀ p ∈ primes Q, Nat.Prime p := fun p hp => (mem_filter.mp hp).2
  rw [fullCoeff_value _ hp, modelCoeff, if_pos hq]
  by_cases hs : Squarefree q
  · have hsub : q.primeFactors ⊆ primes Q := by
      intro p hp
      have h := Nat.mem_primeFactors.mp hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h.1.two_le, (Nat.le_of_dvd
        (Nat.pos_of_ne_zero hs.ne_zero) h.2.1).trans hq⟩, h.1⟩
    simp only [hsub, if_true]
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]

theorem fullCoeff_small (Q q : ℕ) (hq : 0 < q) :
    |fullCoeff (primes Q) q| ≤ 1 ∧ |fullCoeff (primes Q) q| ^ 2 ≤ 2 / (q : ℝ) := by
  have hp : ∀ p ∈ primes Q, Nat.Prime p := fun p hp => (mem_filter.mp hp).2
  have ht : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have ht1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [fullCoeff_value _ hp]
  split_ifs
  · by_cases hs : Squarefree q
    · have hm : |(ArithmeticFunction.moebius q : ℝ)| = 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hs
      rw [abs_div, hm, abs_of_pos ht]
      constructor
      · exact (div_le_iff₀ ht).mpr (by simpa using ht1)
      · have hsq : (q : ℝ) ≤ 2 * (q.totient : ℝ)^2 := by exact_mod_cast totient_square q hs
        rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        simpa using hsq
    · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs, div_nonneg]
  · simp [div_nonneg]

theorem error_bounds (Q k q : ℕ) (hQ : 1 ≤ Q) (hq : 0 < q)
    (hcut : (Q : ℝ)^4 ≤ 2 ^ (2 * k)) :
    |coeff (primes Q) k q - modelCoeff Q q| ≤ 2 ∧
    |coeff (primes Q) k q - modelCoeff Q q| ^ 2 ≤ 6 / (Q : ℝ) := by
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hr := coeff_error (primes Q) k q hQ (filter_subset _ _) hcut
  have hb := fullCoeff_small Q q hq
  have hinv : 1 / (Q : ℝ) ≤ 1 := (div_le_iff₀ hQ0).mpr (by simpa using hQ1)
  have hinv0 : 0 ≤ 1 / (Q : ℝ) := by positivity
  have ha : (1 / (Q : ℝ)) ^ 2 ≤ 1 / (Q : ℝ) := by
    nlinarith [mul_nonneg hinv0 (show 0 ≤ 1 - 1 / (Q : ℝ) by linarith)]
  by_cases h : q ≤ Q
  · rw [full_model Q q h] at hr
    refine ⟨by linarith, ?_⟩
    calc
      _ ≤ (1 / (Q : ℝ)) ^ 2 := by gcongr
      _ ≤ 1 / (Q : ℝ) := ha
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) hQ0.le
  · rw [modelCoeff, if_neg h, sub_zero]
    have hsum : |coeff (primes Q) k q| ≤
        |coeff (primes Q) k q - fullCoeff (primes Q) q| + |fullCoeff (primes Q) q| := by
      conv_lhs => rw [show coeff (primes Q) k q =
        (coeff (primes Q) k q - fullCoeff (primes Q) q) + fullCoeff (primes Q) q by ring]
      exact abs_add_le ..
    have hdiv : 2 / (q : ℝ) ≤ 2 / (Q : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hQ0 (by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge h)))
    refine ⟨by linarith [hb.1], ?_⟩
    calc
      _ ≤ (|coeff (primes Q) k q - fullCoeff (primes Q) q| + |fullCoeff (primes Q) q|)^2 := by
        gcongr
      _ ≤ 2 * |coeff (primes Q) k q - fullCoeff (primes Q) q|^2 +
          2 * |fullCoeff (primes Q) q|^2 := by
        nlinarith [sq_nonneg (|coeff (primes Q) k q - fullCoeff (primes Q) q| -
          |fullCoeff (primes Q) q|)]
      _ ≤ 2 * (1 / (Q : ℝ)) ^ 2 + 2 * (2 / (Q : ℝ)) := by gcongr; exact hb.2.trans hdiv
      _ ≤ 2 * (1 / (Q : ℝ)) + 2 * (2 / (Q : ℝ)) := by gcongr
      _ = _ := by ring

end RoadmapBrun

open Finset MeasureTheory
open Conjectures.Goldbach.AnalyticLargeSieve_aux

namespace RoadmapWindow

def frequencies (D : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 D).product (range D)).filter (fun a => a.2 < a.1 ∧ a.2.Coprime a.1)

noncomputable def frequency (a : ℕ × ℕ) : ℝ := (a.2 : ℝ) / a.1

theorem frequency_spec {D : ℕ} {a : ℕ × ℕ} (ha : a ∈ frequencies D) :
    1 ≤ a.1 ∧ a.1 ≤ D ∧ a.2 < a.1 ∧ a.2.Coprime a.1 := by
  obtain ⟨hab, hac⟩ := mem_filter.mp ha
  exact ⟨(mem_Icc.mp (mem_product.mp hab).1).1,
    (mem_Icc.mp (mem_product.mp hab).1).2, hac.1, hac.2⟩

theorem sep {D : ℕ} {a b : ℕ × ℕ} (ha : a ∈ frequencies D)
    (hb : b ∈ frequencies D) (hab : a ≠ b) (m : ℤ) :
    1 / (D : ℝ)^2 ≤ |frequency a - frequency b - (m : ℝ)| := by
  obtain ⟨ha₀, haD, ha₁, ha₂⟩ := frequency_spec ha
  obtain ⟨hb₀, hbD, hb₁, hb₂⟩ := frequency_spec hb
  apply GoldbachBDH.farey_sep D a.2 b.2 a.1 b.1 ha₀ haD hb₀ hbD ha₂ hb₂ ?_ m
  by_cases he : a.1 = b.1
  · right
    rw [Nat.mod_eq_of_lt ha₁, Nat.mod_eq_of_lt hb₁]
    exact fun h => hab (Prod.ext he h)
  · exact Or.inl he

theorem freq_card (D : ℕ) : (frequencies D).card ≤ D^2 := by
  have hl := card_filter_le ((Icc 1 D).product (range D))
    (fun a => a.2 < a.1 ∧ a.2.Coprime a.1)
  refine hl.trans ?_
  change #((Icc 1 D) ×ˢ range D) ≤ D^2
  rw [card_product, card_range, Nat.card_Icc, show D + 1 - 1 = D by omega, pow_two]

noncomputable def kernel (Y : ℕ) (u : ℝ) : ℂ :=
  ∑ n ∈ Ioc Y (2*Y), Ex ((n : ℝ)*u)

theorem continuous_kernel (Y : ℕ) : Continuous (kernel Y) :=
  continuous_finsetSum _ fun n _ => continuous_Ex.comp (by fun_prop)

theorem exponential_pow (u : ℝ) (n : ℕ) : Ex ((n:ℝ)*u) = Ex u ^ n := by
  induction n with
  | zero => simp [Ex]
  | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, Ex_add, ih, pow_succ]

theorem exp_sub_int (u : ℝ) (j : ℤ) : Ex (u - (j : ℝ)) = Ex u := by
  have h : u - (j:ℝ) + (j:ℝ) = u := by ring
  have he := Ex_add (u - (j:ℝ)) (j:ℝ)
  rw [h, Ex_int j, mul_one] at he
  exact he.symm

theorem chord_lower (u : ℝ) (h : |u| ≤ 1/2) : 4*|u| ≤ ‖Ex u - 1‖ := by
  unfold Ex
  rw [show ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I =
            Complex.I * ((2 * Real.pi * u : ℝ) : ℂ) by ring,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show (2 * Real.pi * u) / 2 = Real.pi * u by ring,
    abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have ha : (2 / Real.pi) * |Real.pi * u| ≤ |Real.sin (Real.pi * u)| := by
    apply Real.mul_abs_le_abs_sin
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc,
    div_mul_cancel₀ _ Real.pi_ne_zero] at ha
  linarith

theorem far_kernel (Y : ℕ) (u T : ℝ) (hT : 0 < T)
    (hu : ∀ m : ℤ, 1 / (8*T^2) ≤ |u - (m : ℝ)|) :
    ‖kernel Y u‖ ≤ 4 * T^2 := by
  let j : ℤ := ⌊u + 1 / 2⌋
  have hj₁ : (j : ℝ) ≤ u + 1/2 := Int.floor_le _
  have hj₂ : u + 1/2 < (j : ℝ) + 1 := Int.lt_floor_add_one _
  have hj : |u - (j : ℝ)| ≤ 1/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hchord := chord_lower (u - (j : ℝ)) hj
  rw [exp_sub_int u j] at hchord
  have ht : 0 < T^2 := by positivity
  have hden : 1 / (2 * T^2) ≤ ‖Ex u - 1‖ := by
    calc
      _ = 4 * (1 / (8 * T^2)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hu j) (by norm_num)).trans hchord
  have hpos : 0 < ‖Ex u - 1‖ := (by positivity : 0 < (1:ℝ)/(2*T^2)).trans_le hden
  have hne : Ex u ≠ 1 := sub_ne_zero.mp (norm_pos_iff.mp hpos)
  have hs : Ioc Y (2*Y) = Ico (Y+1) (2*Y+1) := by
    ext k
    simp only [mem_Ioc, mem_Ico]
    omega
  unfold kernel
  simp_rw [exponential_pow]
  rw [hs, geom_sum_Ico hne (by omega), norm_div]
  have hh : ‖Ex u ^ (2 * Y + 1) - Ex u ^ (Y + 1)‖ ≤ 2 := by
    refine (norm_sub_le ..).trans ?_
    simp [norm_pow, norm_Ex]
    norm_num
  refine (div_le_div_of_nonneg_right hh hpos.le).trans ?_
  refine (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden).trans ?_
  field_simp
  norm_num

set_option maxHeartbeats 2000000 in
theorem kernel_energy (Y : ℕ) (a h : ℝ) (hh : 0 ≤ h) (h₁ : 2*h ≤ 1) :
    ∫ t in -h..h, ‖kernel Y (a+t)‖^2 ≤ Y := by
  let f := fun t : ℝ => ‖kernel Y (a+t)‖^2
  have hc : Continuous f := ((continuous_kernel Y).comp (continuous_const.add continuous_id)).norm.pow 2
  calc
    (∫ t in -h..h, f t) ≤ ∫ t in -h..(-h+1), f t :=
      intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hc.intervalIntegrable _ _)
    _ = Y := by
      have eqf (t : ℝ) : f t =
          ‖∑ n ∈ Ioc Y (2*Y), Ex ((n:ℝ)*a) * Ex ((n:ℝ)*t)‖^2 := by
        have he : kernel Y (a+t) =
            ∑ n ∈ Ioc Y (2*Y), Ex ((n:ℝ)*a) * Ex ((n:ℝ)*t) := by
          unfold kernel
          refine sum_congr rfl fun n _ => ?_
          rw [mul_add, Ex_add]
        change ‖kernel Y (a+t)‖^2 = _
        rw [he]
      simp_rw [eqf]
      rw [parseval]
      simp only [norm_Ex, one_pow, sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
      congr 1
      omega

noncomputable def fieldSum (S : Finset (ℕ × ℕ)) (Y : ℕ)
    (c : ℕ × ℕ → ℝ) (a t : ℝ) : ℂ :=
  ∑ r ∈ S, (c r : ℂ) * kernel Y (a + frequency r + t)

theorem field_continuous (S : Finset (ℕ × ℕ)) (Y : ℕ)
    (c : ℕ × ℕ → ℝ) (a : ℝ) : Continuous (fieldSum S Y c a) :=
  continuous_finsetSum _ fun r _ =>
    continuous_const.mul ((continuous_kernel Y).comp (continuous_const.add continuous_id))

set_option maxHeartbeats 2000000 in
theorem window_bound (D Y : ℕ) (hD : 1 ≤ D) (h a b : ℝ)
    (hh : 0 ≤ h) (hh₁ : 2*h ≤ 1) (hsmall : h ≤ 1/(8*(D:ℝ)^2)) (hb : 0 ≤ b)
    (c : ℕ × ℕ → ℝ)
    (hc : ∀ r ∈ frequencies D, |c r| ≤ 2 ∧ |c r|^2 ≤ b) :
    ∫ t in -h..h, ‖fieldSum (frequencies D) Y c a t‖^2 ≤
      2*b*Y + 128*(D:ℝ)^8 := by
  classical
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  let δ : ℝ := 1/(4*(D:ℝ)^2)
  let S := frequencies D
  let nearP : (ℕ × ℕ) → Prop := fun r =>
    ∃ m : ℤ, |a + frequency r - (m : ℝ)| < δ
  let N := S.filter nearP
  let F := S.filter (fun r => ¬ nearP r)
  have hncard : N.card ≤ 1 := by
    apply card_le_one.mpr
    intro r hr s hs
    by_contra hne
    obtain ⟨hrS, m, hm⟩ := mem_filter.mp hr
    obtain ⟨hsS, n, hn⟩ := mem_filter.mp hs
    have hsep := sep hrS hsS hne (m-n)
    have he : frequency r-frequency s-((m-n : ℤ) : ℝ) =
        (a + frequency r - (m : ℝ)) - (a + frequency s - (n : ℝ)) := by
      push_cast
      ring
    rw [he] at hsep
    have hbnd := abs_sub_le (a+frequency r-(m:ℝ)) 0 (a+frequency s-(n:ℝ))
    simp only [sub_zero, zero_sub, abs_neg] at hbnd
    have hbnd' := hbnd.trans_lt (add_lt_add hm hn)
    have : 2*δ < 1/(D:ℝ)^2 := by
      dsimp [δ]
      have he : 2 * (1 / (4 * (D:ℝ)^2)) = 1 / (2 * (D:ℝ)^2) := by ring
      rw [he]
      exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith [sq_pos_of_pos hD0])
    have hδ : δ + δ < 1 / (D:ℝ)^2 := by simpa only [two_mul] using this
    exact (not_lt_of_ge hsep) (hbnd'.trans hδ)
  have hfar (t : ℝ) (ht : t ∈ Set.Icc (-h) h) :
      ‖fieldSum F Y c a t‖ ≤ 8*(D:ℝ)^4 := by
    have ht' : |t| ≤ h := abs_le.mpr ht
    unfold fieldSum
    refine (norm_sum_le _ _).trans ?_
    calc
      (∑ r ∈ F, ‖(c r : ℂ) * kernel Y (a+frequency r+t)‖)
          ≤ ∑ r ∈ F, 8*(D:ℝ)^2 := by
        refine sum_le_sum fun r hr => ?_
        obtain ⟨hrs, hrn⟩ := mem_filter.mp hr
        have hfar' (m : ℤ) : δ ≤ |a+frequency r-(m:ℝ)| :=
          le_of_not_gt fun hm => hrn ⟨m, hm⟩
        have htfar (m : ℤ) : 1/(8*(D:ℝ)^2) ≤ |a+frequency r+t-(m:ℝ)| := by
          have he : a+frequency r-(m:ℝ) = (a+frequency r+t-(m:ℝ)) - t := by ring
          have ht1 := hfar' m
          rw [he] at ht1
          have ht2 := abs_sub_le (a+frequency r+t-(m:ℝ)) 0 t
          simp only [sub_zero, zero_sub, abs_neg] at ht2
          have he' : δ = 2 * (1/(8*(D:ℝ)^2)) := by dsimp [δ]; ring
          linarith
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine (mul_le_mul (hc r hrs).1 (far_kernel Y _ _ hD0 htfar)
          (norm_nonneg _) (by norm_num : (0:ℝ)≤2)).trans_eq ?_
        ring
      _ = (F.card : ℝ)*(8*(D:ℝ)^2) := by simp [nsmul_eq_mul]
      _ ≤ (D:ℝ)^2 * (8*(D:ℝ)^2) := by
        have hf : F.card ≤ D^2 := (card_filter_le _ _).trans (freq_card D)
        gcongr
        exact_mod_cast hf
      _ = _ := by ring
  let near := fun t => ‖fieldSum N Y c a t‖ ^ 2
  let full := fun t => ‖fieldSum S Y c a t‖ ^ 2
  let cap := (8*(D:ℝ)^4)^2
  have hnenergy : (∫ t in -h..h, near t) ≤ b * Y := by
    by_cases hN : N.Nonempty
    · obtain ⟨r, hr⟩ := hN
      have hNr : N = {r} := by
        ext x
        simp only [mem_singleton]
        exact ⟨fun h => card_le_one.mp hncard x h r hr, fun he => he.symm ▸ hr⟩
      have hrS := (mem_filter.mp hr).1
      have he (t : ℝ) : near t = |c r|^2 * ‖kernel Y (a + frequency r + t)‖^2 := by
        simp only [near, fieldSum, hNr, sum_singleton, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow]
      simp_rw [he]
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul (hc r hrS).2 (kernel_energy Y (a+frequency r) h hh hh₁)
        (intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)) hb
    · rw [not_nonempty_iff_eq_empty] at hN
      simp only [near, fieldSum, hN, sum_empty, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
        intervalIntegral.integral_zero]
      positivity
  have hsplit (t : ℝ) : fieldSum S Y c a t =
      fieldSum N Y c a t + fieldSum F Y c a t := by
    unfold fieldSum
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc (-h) h) : full t ≤ 2*near t+2*cap := by
    dsimp [full, near, cap]
    rw [hsplit]
    have hsum := norm_add_le (fieldSum N Y c a t) (fieldSum F Y c a t)
    have hsq : ‖fieldSum N Y c a t + fieldSum F Y c a t‖^2 ≤
        (‖fieldSum N Y c a t‖ + 8*(D:ℝ)^4)^2 := by
      gcongr
      exact hsum.trans (add_le_add_right (hfar t ht) _)
    exact hsq.trans (by nlinarith [sq_nonneg (‖fieldSum N Y c a t‖ - 8*(D:ℝ)^4)])
  have hfC : Continuous full := (field_continuous S Y c a).norm.pow 2
  have hnC : Continuous near := (field_continuous N Y c a).norm.pow 2
  have huC : Continuous (fun t => 2*near t + 2*cap) :=
    (continuous_const.mul hnC).add continuous_const
  calc
    (∫ t in -h..h, full t) ≤ ∫ t in -h..h, 2*near t + 2*cap :=
      intervalIntegral.integral_mono_on (by linarith) (hfC.intervalIntegrable _ _)
        (huC.intervalIntegrable _ _) hpoint
    _ = 2*(∫ t in -h..h, near t) + (2*h)*(2*cap) := by
      have hi : IntervalIntegrable (fun t : ℝ => 2*near t) volume (-h) h :=
        (continuous_const.mul hnC).intervalIntegrable _ _
      have hj : IntervalIntegrable (fun _ : ℝ => 2*cap) volume (-h) h :=
        continuous_const.intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi hj,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      rw [smul_eq_mul]
      ring
    _ ≤ 2*b*Y + 128*(D:ℝ)^8 := by
      have h2 := mul_le_mul_of_nonneg_right hh₁ (by dsimp [cap]; positivity : 0 ≤ 2*cap)
      have h3 := mul_le_mul_of_nonneg_left hnenergy (by norm_num : (0:ℝ)≤2)
      dsimp [cap] at h2
      nlinarith only [h2, h3]

end RoadmapWindow

open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open Conjectures.Goldbach.AnalyticLargeSieve_aux
open RoadmapBrun RoadmapWindow

namespace RoadmapSpectral

noncomputable def ram (q n : ℕ) : ℂ :=
  ∑ r ∈ range q with r.Coprime q, Ex ((n:ℝ)*(r:ℝ)/q)

noncomputable def ramReal (q n : ℕ) : ℝ :=
  ∑ r ∈ range q with r.Coprime q, Real.cos (2*Real.pi*r*n/q)

theorem ram_eq_divisor (q n : ℕ) (hq : 0 < q) :
    ram q n = ∑ d ∈ q.divisors, if d ∣ n then (d : ℂ) * (μ (q/d) : ℂ) else 0 :=
  class_split_aux_ramanujan_divisor_formula q n hq

theorem ramReal_eq (q n : ℕ) (hq : 0 < q) : (ramReal q n : ℂ) = ram q n := by
  have hre : (ram q n).re = ramReal q n := by
    unfold ram ramReal
    rw [Complex.re_sum]
    refine sum_congr rfl fun r _ => ?_
    unfold Ex
    rw [Complex.exp_ofReal_mul_I_re]
    congr 1
    ring
  have him : (ram q n).im = 0 := by
    rw [ram_eq_divisor q n hq, Complex.im_sum]
    refine sum_eq_zero fun d _ => ?_
    split_ifs <;> simp
  apply Complex.ext
  · simpa using hre.symm
  · simpa using him.symm

theorem ram_divsum (d n : ℕ) :
    ∑ q ∈ d.divisors, ram q n = if d ∣ n then (d : ℂ) else 0 := by
  let f : ArithmeticFunction ℂ := ⟨fun t => if t ∣ n then (t : ℂ) else 0, by simp⟩
  have hram (q : ℕ) (hq : 0 < q) : ram q n = (f * μ) q := by
    rw [ram_eq_divisor q n hq, ArithmeticFunction.mul_apply]
    simp only [ArithmeticFunction.intCoe_apply]
    rw [Nat.sum_divisorsAntidiagonal (fun a b => f a * (μ b : ℂ))]
    refine sum_congr rfl fun r hr => ?_
    change (if r ∣ n then (r:ℂ) * (μ (q/r) : ℂ) else 0) =
      (if r ∣ n then (r : ℂ) else 0) * (μ (q/r) : ℂ)
    by_cases h : r ∣ n <;> simp [h]
  calc
    _ = ∑ q ∈ d.divisors, (f * μ) q := sum_congr rfl fun q hq =>
      hram q (Nat.pos_of_mem_divisors hq)
    _ = ((f * μ) * ζ) d := coe_mul_zeta_apply.symm
    _ = _ := by rw [mul_assoc, coe_moebius_mul_coe_zeta, mul_one]; rfl

theorem sieve_spectral (P : Finset ℕ) (k n D Q : ℕ) (hQ : 1 ≤ Q)
    (hPQ : P ⊆ Icc 2 Q) (hPD : ∀ s ∈ P.powerset.filter (fun v => v.card ≤ 2*k), primeProduct s ≤ D)
    (hP : ∀ p ∈ P, Nat.Prime p) :
    (sieve P k n : ℂ) = ∑ q ∈ Icc 1 D, (coeff P k q : ℂ) * ram q n := by
  classical
  rw [sieve_sum P k n hP, Complex.ofReal_sum]
  let S := P.powerset.filter (fun s => s.card ≤ 2*k)
  have hsingle (s : Finset ℕ) (hs : s ∈ S) :
      ((if primeProduct s ∣ n then (-1:ℝ)^s.card / vol P else 0 : ℝ) : ℂ) =
        ∑ q ∈ Icc 1 D, ((sieveTerm q s : ℝ) : ℂ) / (vol P : ℂ) * ram q n := by
    have hsP : s ⊆ P := mem_powerset.mp (mem_filter.mp hs).1
    have hpos := primeProduct_pos s (fun p hp => (mem_Icc.mp (hPQ (hsP hp))).1)
    have hdiv : ((Icc 1 D).filter (fun q => q ∣ primeProduct s)) =
        (primeProduct s).divisors := by
      ext q
      constructor
      · intro h
        exact Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2, hpos.ne'⟩
      · intro h
        have h' := Nat.mem_divisors.mp h
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h,
          (Nat.le_of_dvd hpos h'.1).trans (hPD s hs)⟩, h'.1⟩
    calc
      _ = ((weight s : ℝ) : ℂ) / (vol P : ℂ) *
          (if primeProduct s ∣ n then (primeProduct s : ℂ) else 0) := by
        rw [weight_eq]
        have hdn : (primeProduct s : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
        by_cases hd : primeProduct s ∣ n
        · simp only [hd, ite_true]
          push_cast
          field_simp
        · simp [hd]
      _ = ((weight s : ℝ) : ℂ) / (vol P : ℂ) * ∑ q ∈ (primeProduct s).divisors, ram q n := by
         rw [ram_divsum]
      _ = _ := by
        rw [← hdiv, mul_sum, sum_filter]
        refine sum_congr rfl fun q _ => ?_
        unfold sieveTerm
        by_cases hq : q ∣ primeProduct s <;> simp [hq]
  calc
    _ = ∑ s ∈ S, ∑ q ∈ Icc 1 D, ((sieveTerm q s : ℝ) : ℂ) / (vol P : ℂ) * ram q n :=
      sum_congr rfl hsingle
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [← sum_mul, ← sum_div]
      simp only [coeff, Complex.ofReal_div, Complex.ofReal_sum]
      rfl

noncomputable def model (Q n : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, (μ q : ℝ) / (q.totient : ℝ) * ramReal q n

theorem model_spectral (Q D n : ℕ) (hQD : Q ≤ D) :
    (model Q n : ℂ) = ∑ q ∈ Icc 1 D, (modelCoeff Q q : ℂ) * ram q n := by
  classical
  unfold model
  rw [Complex.ofReal_sum]
  have hsub : Icc 1 Q ⊆ Icc 1 D := fun q hq =>
    mem_Icc.mpr ⟨(mem_Icc.mp hq).1, (mem_Icc.mp hq).2.trans hQD⟩
  calc
    _ = ∑ q ∈ Icc 1 Q, (modelCoeff Q q : ℂ) * ram q n := by
      refine sum_congr rfl fun q hq => ?_
      rw [Complex.ofReal_mul, ramReal_eq q n (mem_Icc.mp hq).1, modelCoeff,
        if_pos (mem_Icc.mp hq).2]
    _ = _ := by
      refine sum_subset hsub fun q hqD hqQ => ?_
      have hh : ¬ q ≤ Q := fun h => hqQ (mem_Icc.mpr ⟨(mem_Icc.mp hqD).1,h⟩)
      simp [modelCoeff, hh]

theorem frequency_sum (D : ℕ) (f : ℕ × ℕ → ℂ) :
    ∑ r ∈ frequencies D, f r = ∑ q ∈ Icc 1 D, ∑ r ∈ range q with r.Coprime q, f (q,r) := by
  classical
  unfold frequencies
  rw [sum_filter]
  change (∑ a ∈ (Icc 1 D) ×ˢ range D, if a.2 < a.1 ∧ a.2.Coprime a.1 then f a else 0) = _
  rw [sum_product]
  refine sum_congr rfl fun q hq => ?_
  rw [← sum_filter]
  have he : ((range D).filter (fun r => r < q ∧ r.Coprime q)) =
      (range q).filter (fun r => r.Coprime q) := by
    ext r
    simp only [mem_filter, mem_range]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨h.1.trans_le (mem_Icc.mp hq).2, h⟩
  rw [he]

theorem spectral_identity (Q k Y D : ℕ) (hQ : 1 ≤ Q) (hQD : Q ≤ D) (hk : 0 < k)
    (hD : Q^(2*k) ≤ D) (a t : ℝ) :
    (∑ n ∈ Ioc Y (2*Y), ((sieve (primes Q) k n - model Q n : ℝ) : ℂ) *
      Ex ((a+t)*(n:ℝ))) =
    fieldSum (frequencies D) Y (fun r => coeff (primes Q) k r.1 - modelCoeff Q r.1) a t := by
  classical
  let P := primes Q
  let c : ℕ × ℕ → ℝ := fun r => coeff P k r.1 - modelCoeff Q r.1
  have hPQ : P ⊆ Icc 2 Q := filter_subset _ _
  have hPD (s : Finset ℕ) (hs : s ∈ P.powerset.filter (fun s => s.card ≤ 2*k)) :
      primeProduct s ≤ D :=
    (primeProduct_bounds Q s ((mem_powerset.mp (mem_filter.mp hs).1).trans hPQ)).2.trans
      ((Nat.pow_le_pow_right hQ (mem_filter.mp hs).2).trans hD)
  have hP (p : ℕ) (hp : p ∈ P) : Nat.Prime p := (mem_filter.mp hp).2
  have hfreq (n : ℕ) : ((sieve P k n - model Q n : ℝ) : ℂ) =
      ∑ r ∈ frequencies D, (c r : ℂ) * Ex ((n:ℝ)*frequency r) := by
    rw [Complex.ofReal_sub, sieve_spectral P k n D Q hQ hPQ hPD hP,
      model_spectral Q D n hQD, ← sum_sub_distrib, frequency_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [← sub_mul]
    unfold ram
    rw [mul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [show (n:ℝ)*(r:ℝ)/q = (n:ℝ)*frequency (q,r) by unfold frequency; ring]
    simp [c]
  change (∑ n ∈ Ioc Y (2*Y), ((sieve P k n - model Q n : ℝ) : ℂ) * Ex ((a+t)*(n:ℝ))) =
    fieldSum (frequencies D) Y c a t
  simp_rw [hfreq, sum_mul]
  rw [sum_comm]
  unfold fieldSum kernel
  refine sum_congr rfl fun r hr => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [mul_assoc, ← Ex_add]
  congr 1
  congr 1
  ring

end RoadmapSpectral

open Filter

namespace RoadmapParameters

def logCut (Q : ℕ) : ℕ := 2*(Nat.log 2 Q+1)

theorem cut_pos (Q : ℕ) : 0 < logCut Q := by
  unfold logCut
  omega

theorem cut_quality (Q : ℕ) : (Q:ℝ)^4 ≤ 2^(2*logCut Q) := by
  have h := Nat.lt_pow_succ_log_self (b := 2) (by decide) Q
  have hc : Q^4 ≤ (2^(Nat.log 2 Q+1))^4 := Nat.pow_le_pow_left h.le 4
  rw [← pow_mul, show (Nat.log 2 Q+1)*4 = 2*logCut Q by unfold logCut; omega] at hc
  exact_mod_cast hc

theorem floor_log_pow (A Y : ℕ) (h : 2 ≤ Real.log (Y:ℝ)) (hA : 2 ≤ A) :
    let Q := ⌊Real.log (Y:ℝ)^A⌋₊
    1 ≤ Q ∧ (Real.log (Y:ℝ))^A / 2 ≤ (Q:ℝ) ∧ (Q:ℝ) ≤ (Real.log (Y:ℝ))^A := by
  dsimp only
  have hbase : 1 ≤ Real.log (Y:ℝ) := by linarith
  have hp : 2 ≤ (Real.log (Y:ℝ))^A := by
    have he := pow_le_pow_right₀ hbase (show 1 ≤ A by omega)
    exact h.trans (by simpa only [pow_one] using he)
  have hr := Nat.lt_floor_add_one ((Real.log (Y:ℝ))^A)
  have hl : (1:ℝ) ≤ (⌊Real.log (Y:ℝ)^A⌋₊ : ℕ) := by linarith
  exact ⟨by exact_mod_cast hl, by linarith,
    Nat.floor_le (by positivity)⟩

theorem eventual (A : ℕ) (hA : 2 ≤ A) :
    ∀ᶠ Y : ℕ in atTop,
      let Q := ⌊Real.log (Y:ℝ)^A⌋₊
      let k := logCut Q
      let D := Q^(2*k)
      1 ≤ Q ∧ Q ≤ D ∧ (Real.log (Y:ℝ))^A / 2 ≤ (Q:ℝ) ∧
      (D:ℝ)^8 * Q ≤ Y ∧ 8*(D:ℝ)^2 ≤ (Y:ℝ)^(1/10:ℝ) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hY : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  let C : ℝ := 4*((A:ℝ)/Real.log 2+1)*A
  have hC : 0 < C := by
    dsimp [C]
    have h : (0:ℝ) < A := by exact_mod_cast (by omega : 0 < A)
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hsmall := isLittleO_log_rpow_rpow_atTop (s := 1) 2 (by norm_num)
  have hthin := (hsmall.comp_tendsto hlog).bound (show 0 < 1/(100*C) by positivity)
  have h8 : ∀ᶠ Y : ℕ in atTop, 8 ≤ (Y:ℝ)^(2/25:ℝ) :=
    ((tendsto_rpow_atTop (show (0:ℝ)<2/25 by norm_num)).comp hY).eventually_ge_atTop 8
  filter_upwards [hlog.eventually_ge_atTop (max 2 (Real.exp 1)), hY.eventually_ge_atTop 1, hthin, h8]
    with Y hL' hY1 hthinY h8Y
  let L := Real.log (Y:ℝ)
  let Q := ⌊L^A⌋₊
  let k := logCut Q
  let D := Q^(2*k)
  change 1 ≤ Q ∧ Q ≤ D ∧ L^A/2 ≤ (Q:ℝ) ∧
    (D:ℝ)^8 * Q ≤ Y ∧ 8*(D:ℝ)^2 ≤ (Y:ℝ)^(1/10:ℝ)
  have hL2 : 2 ≤ L := (le_max_left _ _).trans hL'
  have hL0 : 0 < L := by linarith
  have hl1 : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hL')
  obtain ⟨hQ, hQL, hQle⟩ := floor_log_pow A Y hL2 hA
  have hQ0n : 0 < Q := hQ
  have hQ0 : (0:ℝ) < Q := by exact_mod_cast hQ0n
  have hQ1' : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hQD : Q ≤ D := by
    dsimp [D]
    have hpow := Nat.pow_le_pow_right hQ (show 1 ≤ 2*k by have := cut_pos Q; omega)
    simpa only [pow_one] using hpow
  have hD0n : 0 < D := hQ0n.trans_le hQD
  have hD0 : (0:ℝ) < D := by exact_mod_cast hD0n
  have hlgQ0 : 0 ≤ Real.log (Q:ℝ) := Real.log_nonneg hQ1'
  have hlgQ : Real.log (Q:ℝ) ≤ (A:ℝ)*Real.log L := by
    have hh := Real.log_le_log hQ0 hQle
    rwa [Real.log_pow] at hh
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlgNat : (Nat.log 2 Q:ℝ) ≤ Real.log (Q:ℝ) / Real.log 2 := by
    have hn : (2:ℝ)^(Nat.log 2 Q) ≤ (Q:ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hQ0n.ne'
    apply (le_div_iff₀ hlog2).mpr
    have hh := Real.log_le_log (by positivity : 0 < (2:ℝ)^(Nat.log 2 Q)) hn
    rwa [Real.log_pow] at hh
  have hk : (2*(k:ℝ)) ≤ 4*((A:ℝ)/Real.log 2+1)*Real.log L := by
    have h := hlgNat.trans (div_le_div_of_nonneg_right hlgQ hlog2.le)
    have he : (2*(k:ℝ)) = 4*((Nat.log 2 Q:ℝ)+1) := by
      dsimp [k, logCut]
      push_cast
      ring
    rw [he]
    have he' : ((A:ℝ)*Real.log L)/Real.log 2 = ((A:ℝ)/Real.log 2)*Real.log L := by ring
    rw [he'] at h
    linarith only [h, hl1]
  have hlogD : Real.log (D:ℝ) ≤ C*(Real.log L)^2 := by
    have he : Real.log (D:ℝ) = (2*(k:ℝ))*Real.log (Q:ℝ) := by
      dsimp [D]
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      ring
    rw [he]
    calc
      _ ≤ (4*((A:ℝ)/Real.log 2+1)*Real.log L) * ((A:ℝ)*Real.log L) :=
        mul_le_mul hk hlgQ hlgQ0 (by positivity)
      _ = _ := by dsimp [C]; ring
  have hlim : (Real.log L)^2 ≤ (1/(100*C))*L := by
    change ‖Real.log L ^ (2:ℝ)‖ ≤ (1/(100*C)) * ‖L ^ (1:ℝ)‖ at hthinY
    simpa only [Real.rpow_two, Real.rpow_one, Real.norm_eq_abs,
      abs_of_pos hL0, abs_of_nonneg (sq_nonneg (Real.log L))] using hthinY
  have hDY : (D:ℝ) ≤ (Y:ℝ)^(1/100:ℝ) := by
    apply (Real.log_le_log_iff hD0 (by positivity)).mp
    rw [Real.log_rpow (by linarith : (0:ℝ)<Y)]
    calc
      _ ≤ C*((1/(100*C))*L) := hlogD.trans (mul_le_mul_of_nonneg_left hlim hC.le)
      _ = (1/100:ℝ) * Real.log (Y:ℝ) := by dsimp [L]; field_simp
  have hDY8 : (D:ℝ)^8 * Q ≤ Y := by
    have hQD' : (Q:ℝ) ≤ D := by exact_mod_cast hQD
    calc
      (D:ℝ)^8 * Q ≤ (D:ℝ)^8 * D := mul_le_mul_of_nonneg_left hQD' (by positivity)
      _ = (D:ℝ)^9 := by ring
      _ ≤ ((Y:ℝ)^(1/100:ℝ))^9 := by gcongr
      _ = (Y:ℝ)^(9/100:ℝ) := by
        rw [← Real.rpow_mul_natCast (by positivity)]
        norm_num
      _ ≤ Y := by
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le hY1 (show (9/100:ℝ) ≤ 1 by norm_num))
  have hDY2 : 8*(D:ℝ)^2 ≤ (Y:ℝ)^(1/10:ℝ) := by
    calc
      _ ≤ (Y:ℝ)^(2/25:ℝ) * ((Y:ℝ)^(1/100:ℝ))^2 := by
        exact mul_le_mul h8Y (by gcongr) (by positivity) (by positivity)
      _ = (Y:ℝ)^(1/10:ℝ) := by
        rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_add (by positivity)]
        norm_num
  exact ⟨hQ, hQD, hQL, hDY8, hDY2⟩

end RoadmapParameters

open Finset MeasureTheory

set_option maxHeartbeats 2000000 in
theorem Conjectures.Cuts.Taska6425552d96eebbfddabf4b7 : (∀ (x1 : ℕ),   (2 : ℕ) ≤ x1 →     ∃ (x3 : ℝ),       (0 : ℝ) < x3 ∧         ∃ (x4 : ℕ),           ∀ (x5 : ℕ),             x4 ≤ x5 →               have x7 : ℕ := ⌊Real.log ↑x5 ^ x1⌋₊;               have x8 : ℕ → ℝ := fun (x8 : ℕ) => ∑ x9 ∈ Finset.Icc (1 : ℕ) x7, ↑(ArithmeticFunction.moebius x9) / ↑x9.totient * ∑ x10 ∈ Finset.range x9 with x10.Coprime x9, Real.cos ((2 : ℝ) * Real.pi * ↑x10 * ↑x8 / ↑x9);               ∃ (x9 : ℕ → ℝ), (∀ x10 ∈ Finset.Ioc x5 ((2 : ℕ) * x5), (0 : ℝ) ≤ x9 x10) ∧ ∀ (x10 : ℝ), ∫ (x11 : ℝ) in -((1 : ℝ) / ↑x5 ^ (1 / 10 : ℝ))..(1 : ℝ) / ↑x5 ^ (1 / 10 : ℝ), ‖∑ x12 ∈ Finset.Ioc x5 ((2 : ℕ) * x5), ↑(x9 x12 - x8 x12) * Complex.exp (↑((2 : ℝ) * Real.pi * (x10 + x11) * ↑x12) * Complex.I)‖ ^ (2 : ℕ) ≤ x3 * ↑x5 / Real.log ↑x5 ^ x1) := by
  classical
  intro A hA
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp (RoadmapParameters.eventual A hA)
  refine ⟨280, by norm_num, max Y₀ 2, ?_⟩
  intro Y hY
  let L := Real.log (Y:ℝ)
  let Q := ⌊L^A⌋₊
  let k := RoadmapParameters.logCut Q
  let D := Q^(2*k)
  have hY2 : 2 ≤ Y := (le_max_right _ _).trans hY
  have hYP : (0:ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  obtain ⟨hQ, hQD, hf, hDsize, hDfreq⟩ := hY₀ Y ((le_max_left _ _).trans hY)
  have hQ0 : (0:ℝ) < Q := by exact_mod_cast (show 0 < Q from hQ)
  have hD1 : 1 ≤ D := hQ.trans hQD
  have hD1r : (1:ℝ) ≤ D := by exact_mod_cast hD1
  let h : ℝ := 1/(Y:ℝ)^(1/10:ℝ)
  have hh : 0 ≤ h := by positivity
  have hhD : h ≤ 1/(8*(D:ℝ)^2) :=
    one_div_le_one_div_of_le (by positivity) hDfreq
  have h1 : 2*h ≤ 1 := by
    have hs : (1:ℝ) ≤ (D:ℝ)^2 := by nlinarith [sq_nonneg ((D:ℝ)-1)]
    have ht : 1/(8*(D:ℝ)^2) ≤ 1/8 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith [hhD.trans ht]
  refine ⟨RoadmapBrun.sieve (RoadmapBrun.primes Q) k, ?_, ?_⟩
  · intro n _
    exact RoadmapBrun.sieve_nonneg _ _ _ (fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1)
  · intro a
    change (∫ t in -h..h, ‖∑ n ∈ Finset.Ioc Y (2*Y),
      ((RoadmapBrun.sieve (RoadmapBrun.primes Q) k n - RoadmapSpectral.model Q n : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (a+t) * (n:ℝ) : ℝ) : ℂ) * Complex.I)‖^2)
      ≤ 280*(Y:ℝ)/L^A
    have hex (t : ℝ) (n : ℕ) :
        Complex.exp (((2 * Real.pi * (a+t) * (n:ℝ) : ℝ) : ℂ) * Complex.I) =
          Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex ((a+t)*(n:ℝ)) := by
      unfold Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex
      rw [mul_assoc (2 * Real.pi)]
    let c : ℕ × ℕ → ℝ := fun r =>
      RoadmapBrun.coeff (RoadmapBrun.primes Q) k r.1 - RoadmapBrun.modelCoeff Q r.1
    have hspec (t : ℝ) :
        (∑ n ∈ Finset.Ioc Y (2*Y),
          ((RoadmapBrun.sieve (RoadmapBrun.primes Q) k n - RoadmapSpectral.model Q n : ℝ) : ℂ) *
            Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex ((a+t)*(n:ℝ))) =
          RoadmapWindow.fieldSum (RoadmapWindow.frequencies D) Y c a t :=
      RoadmapSpectral.spectral_identity Q k Y D hQ hQD (RoadmapParameters.cut_pos Q) le_rfl a t
    simp only [hex, hspec]
    have hc (r : ℕ × ℕ) (hr : r ∈ RoadmapWindow.frequencies D) : |c r| ≤ 2 ∧ |c r|^2 ≤ 6/(Q:ℝ) :=
      RoadmapBrun.error_bounds Q k r.1 hQ (RoadmapWindow.frequency_spec hr).1
        (RoadmapParameters.cut_quality Q)
    have he := RoadmapWindow.window_bound D Y hD1 h a (6/(Q:ℝ)) hh h1 hhD
      (by positivity) c hc
    refine he.trans ?_
    have hD8 : (D:ℝ)^8 ≤ (Y:ℝ)/Q := (le_div_iff₀ hQ0).mpr hDsize
    have hb : (Y:ℝ)/Q ≤ 2*(Y:ℝ)/L^A := by
      apply (div_le_div_iff₀ hQ0 (by positivity)).mpr
      have ht := mul_le_mul_of_nonneg_right hf hYP.le
      linarith only [ht]
    calc
      _ ≤ 140*((Y:ℝ)/Q) := by
        have ht : 2*(6/(Q:ℝ))*(Y:ℝ) = 12*((Y:ℝ)/Q) := by ring
        rw [ht]
        linarith only [hD8]
      _ ≤ 140*(2*(Y:ℝ)/L^A) := mul_le_mul_of_nonneg_left hb (by norm_num)
      _ = _ := by ring

