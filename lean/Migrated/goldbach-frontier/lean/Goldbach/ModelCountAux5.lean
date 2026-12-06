import Goldbach.ModelCountAux3

/-!
# Goldbach.ModelCount, part 5: `G(Q) ≤ 3 (1 + log Q)`

For squarefree `q`, `q/φ(q) = ∑_{d ∣ q} 1/φ(d)`, so
`G(Q) = ∑_{q ≤ Q squarefree} (1/q) ∑_{d ∣ q} 1/φ(d)
      ≤ ∑_{d ≤ Q squarefree} (1/(dφ(d))) ∑_{j ≤ Q/d} 1/j ≤ 3 (1 + log Q)`.
-/

namespace Goldbach.ModelCount

open Finset

/-- `∑_{j ≤ m} 1/j ≤ 1 + log m`. -/
lemma harm_le (m : ℕ) : ∑ j ∈ Icc 1 m, ((j : ℝ))⁻¹ ≤ 1 + Real.log m := by
  have h := harmonic_le_one_add_log m
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  exact h

/-- `∑_{q ≤ Q, d ∣ q} 1/q ≤ (1/d)(1 + log Q)`. -/
lemma sum_inv_multiples_le (Q d : ℕ) (hd : 0 < d) (hdQ : d ≤ Q) :
    ∑ q ∈ (Icc 1 Q).filter (fun q => d ∣ q), ((q : ℝ))⁻¹
      ≤ ((d : ℝ))⁻¹ * (1 + Real.log Q) := by
  have hset : (Icc 1 Q).filter (fun q => d ∣ q) = (Icc 1 (Q / d)).image (fun j => d * j) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨j, rfl⟩⟩
      refine ⟨j, ⟨?_, ?_⟩, rfl⟩
      · exact Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
      · exact (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact h2)
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hd h1, (Nat.mul_le_mul_left d h2).trans (Nat.mul_div_le Q d)⟩,
        dvd_mul_right d j⟩
  rw [hset, Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hd hxy)]
  have h1 : ∀ j ∈ Icc 1 (Q / d), (((d * j : ℕ) : ℝ))⁻¹ = ((d : ℝ))⁻¹ * ((j : ℝ))⁻¹ := by
    intro j _
    rw [Nat.cast_mul, mul_inv]
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  have hdpos : (0 : ℝ) ≤ ((d : ℝ))⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg d)
  refine mul_le_mul_of_nonneg_left ?_ hdpos
  have h2 := harm_le (Q / d)
  have h3 : Real.log ((Q / d : ℕ) : ℝ) ≤ Real.log (Q : ℝ) := by
    apply Real.log_le_log
    · exact_mod_cast Nat.div_pos hdQ hd
    · exact_mod_cast Nat.div_le_self Q d
  linarith

/-- `q/φ(q) = ∑_{d ∣ q} 1/φ(d)` for squarefree `q`. -/
lemma sum_inv_totient_divisors (q : ℕ) (hq : Squarefree q) :
    ∑ d ∈ q.divisors, ((Nat.totient d : ℝ))⁻¹ = (q : ℝ) / (Nat.totient q : ℝ) := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero hq.ne_zero
  have h1 : ∀ d ∈ q.divisors,
      ((Nat.totient d : ℝ))⁻¹ = (Nat.totient (q / d) : ℝ) / (Nat.totient q : ℝ) := by
    intro d hd
    have hdq : d ∣ q := (Nat.mem_divisors.mp hd).1
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdq hq0
    have hqd0 : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq0 hdq) hd0
    have hmul : d * (q / d) = q := Nat.mul_div_cancel' hdq
    have hcop : Nat.Coprime d (q / d) :=
      Nat.coprime_of_squarefree_mul (by rw [hmul]; exact hq)
    have hφ : Nat.totient q = Nat.totient d * Nat.totient (q / d) := by
      rw [← Nat.totient_mul hcop, hmul]
    have hφd : (Nat.totient d : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd0).ne'
    have hφqd : (Nat.totient (q / d) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr hqd0).ne'
    rw [hφ, Nat.cast_mul, mul_comm, div_mul_eq_div_div, div_self hφqd, one_div]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_div]
  congr 1
  rw [Nat.sum_div_divisors q (fun d => (Nat.totient d : ℝ))]
  exact_mod_cast Nat.sum_totient q

/-- `G(Q) ≤ 3 (1 + log Q)`. -/
theorem selbergG_le (Q : ℕ) (hQ : 1 ≤ Q) : selbergG Q ≤ 3 * (1 + Real.log Q) := by
  unfold selbergG
  have hlog : 0 ≤ 1 + Real.log (Q : ℝ) := by
    have : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ)
    linarith
  have hterm : ∀ q ∈ Icc 1 Q,
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ)
        ≤ ∑ d ∈ Icc 1 Q, if Squarefree d ∧ d ∣ q then
            ((q : ℝ))⁻¹ * ((Nat.totient d : ℝ))⁻¹ else 0 := by
    intro q hq
    have hq' := Finset.mem_Icc.mp hq
    by_cases hsq : Squarefree q
    · have hμ : (((ArithmeticFunction.moebius q : ℤ) : ℝ)) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      have hdiv : q.divisors = (Icc 1 Q).filter (fun d => Squarefree d ∧ d ∣ q) := by
        ext d
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hdq, _⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos hdq hq'.1, (Nat.le_of_dvd hq'.1 hdq).trans hq'.2⟩,
            Squarefree.squarefree_of_dvd hdq hsq, hdq⟩
        · rintro ⟨_, _, hdq⟩
          exact ⟨hdq, by omega⟩
      rw [← Finset.sum_filter, ← hdiv, ← Finset.mul_sum, sum_inv_totient_divisors q hsq, hμ]
      apply le_of_eq
      rw [← mul_div_assoc, inv_mul_cancel₀ hq0]
    · have h0 : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ) = 0 := by
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
        simp
      rw [h0]
      refine Finset.sum_nonneg fun d _ => ?_
      split_ifs
      · positivity
      · exact le_refl 0
  calc ∑ q ∈ Icc 1 Q, ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ)
      ≤ ∑ q ∈ Icc 1 Q, ∑ d ∈ Icc 1 Q, (if Squarefree d ∧ d ∣ q then
            ((q : ℝ))⁻¹ * ((Nat.totient d : ℝ))⁻¹ else 0) :=
        Finset.sum_le_sum hterm
    _ = ∑ d ∈ Icc 1 Q, ∑ q ∈ Icc 1 Q, (if Squarefree d ∧ d ∣ q then
            ((q : ℝ))⁻¹ * ((Nat.totient d : ℝ))⁻¹ else 0) :=
        Finset.sum_comm
    _ ≤ ∑ d ∈ Icc 1 Q, (if Squarefree d then ((d : ℝ) * (Nat.totient d : ℝ))⁻¹ else 0)
          * (1 + Real.log Q) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd' := Finset.mem_Icc.mp hd
        by_cases hsq : Squarefree d
        · rw [if_pos hsq]
          have h1 : ∀ q ∈ Icc 1 Q, (if Squarefree d ∧ d ∣ q then
                ((q : ℝ))⁻¹ * ((Nat.totient d : ℝ))⁻¹ else 0)
              = if d ∣ q then ((q : ℝ))⁻¹ * ((Nat.totient d : ℝ))⁻¹ else 0 := by
            intro q _
            by_cases hdq : d ∣ q
            · rw [if_pos (⟨hsq, hdq⟩ : Squarefree d ∧ d ∣ q), if_pos hdq]
            · rw [if_neg (fun h : Squarefree d ∧ d ∣ q => hdq h.2), if_neg hdq]
          rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, ← Finset.sum_mul]
          have h2 := sum_inv_multiples_le Q d hd'.1 hd'.2
          have hφ : (0 : ℝ) ≤ ((Nat.totient d : ℝ))⁻¹ := by positivity
          calc (∑ q ∈ (Icc 1 Q).filter (fun q => d ∣ q), ((q : ℝ))⁻¹)
                * ((Nat.totient d : ℝ))⁻¹
              ≤ (((d : ℝ))⁻¹ * (1 + Real.log Q)) * ((Nat.totient d : ℝ))⁻¹ :=
                mul_le_mul_of_nonneg_right h2 hφ
            _ = ((d : ℝ) * (Nat.totient d : ℝ))⁻¹ * (1 + Real.log Q) := by
                rw [mul_inv]; ring
        · rw [if_neg hsq, zero_mul]
          exact le_of_eq (Finset.sum_eq_zero fun q _ =>
            if_neg (fun h : Squarefree d ∧ d ∣ q => hsq h.1))
    _ = (∑ d ∈ (Icc 1 Q).filter (fun d => Squarefree d),
          ((d : ℝ) * (Nat.totient d : ℝ))⁻¹) * (1 + Real.log Q) := by
        rw [← Finset.sum_mul, Finset.sum_filter]
    _ ≤ 3 * (1 + Real.log Q) :=
        mul_le_mul_of_nonneg_right (sum_inv_mul_totient_sqfree_le Q) hlog

end Goldbach.ModelCount
