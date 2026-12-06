import Goldbach.ModelCountAux1

/-!
# Goldbach.ModelCount, part 2: the singular series

The quadratic form `sing Q0 a` of part 1 is evaluated with the weight identity (K1),
`∑_{d ≤ Q0, q ∣ d} w_d / d = μ(q)/φ(q)` for `q ≤ Q0`, and with Ramanujan sums:
`sing Q0 a = ∑_{q ≤ Q0} (μ(q)/φ(q))² c_q(a)`.  For `a = 0` this is `selbergG Q0`.
-/

namespace Goldbach.ModelCount

open Finset

/-! ## Möbius sums -/

lemma sum_moebius_divisors (t : ℕ) :
    ∑ e ∈ t.divisors, ArithmeticFunction.moebius e = if t = 1 then 1 else 0 := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]

lemma sum_moebius_divisors_real (t : ℕ) :
    ∑ e ∈ t.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℝ) = if t = 1 then 1 else 0 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (sum_moebius_divisors t)
  rw [Int.cast_sum] at h
  rw [h]
  split_ifs <;> simp

/-- `∑_{d : q ∣ d ∣ q'} μ(q'/d) = [q' = q]`. -/
lemma inner_moebius_sum (Q0 q q' : ℕ) (hq : 0 < q) (hq' : q' ∈ Icc 1 Q0) :
    ∑ d ∈ (Icc 1 Q0).filter (fun d => q ∣ d ∧ d ∣ q'),
        ((ArithmeticFunction.moebius (q' / d) : ℤ) : ℝ)
      = if q' = q then 1 else 0 := by
  rw [Finset.mem_Icc] at hq'
  by_cases hqq : q ∣ q'
  · obtain ⟨t, rfl⟩ := hqq
    have ht : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hq')
    have hset : (Icc 1 Q0).filter (fun d => q ∣ d ∧ d ∣ q * t)
        = t.divisors.image (fun e => q * e) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Nat.mem_divisors]
      constructor
      · rintro ⟨_, ⟨e, rfl⟩, hd⟩
        exact ⟨e, ⟨(Nat.mul_dvd_mul_iff_left hq).mp hd, ht.ne'⟩, rfl⟩
      · rintro ⟨e, ⟨he, _⟩, rfl⟩
        have he0 : 0 < e := Nat.pos_of_dvd_of_pos he ht
        have hle : q * e ≤ q * t := Nat.mul_le_mul_left q (Nat.le_of_dvd ht he)
        exact ⟨⟨Nat.mul_pos hq he0, hle.trans hq'.2⟩, dvd_mul_right q e,
          Nat.mul_dvd_mul_left q he⟩
    rw [hset, Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hq hxy)]
    have h3 : ∀ e ∈ t.divisors, ((ArithmeticFunction.moebius (q * t / (q * e)) : ℤ) : ℝ)
        = ((ArithmeticFunction.moebius (t / e) : ℤ) : ℝ) := by
      intro e _
      rw [Nat.mul_div_mul_left _ _ hq]
    rw [Finset.sum_congr rfl h3,
      Nat.sum_div_divisors t (fun e => ((ArithmeticFunction.moebius e : ℤ) : ℝ)),
      sum_moebius_divisors_real t]
    by_cases ht1 : t = 1
    · rw [if_pos ht1, if_pos (by rw [ht1, Nat.mul_one])]
    · have hne : q * t ≠ q := fun h =>
        ht1 (Nat.eq_of_mul_eq_mul_left hq (h.trans (Nat.mul_one q).symm))
      rw [if_neg ht1, if_neg hne]
  · have hset : (Icc 1 Q0).filter (fun d => q ∣ d ∧ d ∣ q') = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun d _ hd => hqq (hd.1.trans hd.2)
    have hne : q' ≠ q := fun h => hqq (h ▸ dvd_refl q)
    rw [hset, Finset.sum_empty, if_neg hne]

/-! ## The weight identity (K1) -/

lemma weight_div (Q0 d : ℕ) (hd : 0 < d) :
    modelWeight Q0 d / (d : ℝ) = ∑ q' ∈ (Icc 1 Q0).filter (fun q' => d ∣ q'),
      ((ArithmeticFunction.moebius q' : ℤ) : ℝ) *
        ((ArithmeticFunction.moebius (q' / d) : ℤ) : ℝ) / (Nat.totient q' : ℝ) := by
  unfold modelWeight
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hd.ne')

/-- (K1): `∑_{d ≤ Q0, q ∣ d} w_d / d = μ(q)/φ(q)` for `1 ≤ q ≤ Q0`. -/
theorem weight_key (Q0 q : ℕ) (hq : q ∈ Icc 1 Q0) :
    ∑ d ∈ (Icc 1 Q0).filter (fun d => q ∣ d), modelWeight Q0 d / (d : ℝ)
      = ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) := by
  have hq0 : 0 < q := (Finset.mem_Icc.mp hq).1
  have h1 : ∀ d ∈ Icc 1 Q0, (if q ∣ d then modelWeight Q0 d / (d : ℝ) else 0)
      = ∑ q' ∈ Icc 1 Q0, if q ∣ d ∧ d ∣ q' then
          ((ArithmeticFunction.moebius q' : ℤ) : ℝ) / (Nat.totient q' : ℝ) *
            ((ArithmeticFunction.moebius (q' / d) : ℤ) : ℝ) else 0 := by
    intro d hd
    by_cases hqd : q ∣ d
    · rw [if_pos hqd, weight_div Q0 d (Finset.mem_Icc.mp hd).1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun q' _ => ?_
      by_cases hdq : d ∣ q'
      · rw [if_pos hdq, if_pos ⟨hqd, hdq⟩]
        ring
      · rw [if_neg hdq, if_neg (fun h : q ∣ d ∧ d ∣ q' => hdq h.2)]
    · rw [if_neg hqd]
      exact (Finset.sum_eq_zero fun q' _ => if_neg (fun h : q ∣ d ∧ d ∣ q' => hqd h.1)).symm
  have h2 : ∀ q' ∈ Icc 1 Q0, (∑ d ∈ Icc 1 Q0, if q ∣ d ∧ d ∣ q' then
          ((ArithmeticFunction.moebius q' : ℤ) : ℝ) / (Nat.totient q' : ℝ) *
            ((ArithmeticFunction.moebius (q' / d) : ℤ) : ℝ) else 0)
      = if q' = q then ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)
          else 0 := by
    intro q' hq'
    rw [← Finset.sum_filter, ← Finset.mul_sum, inner_moebius_sum Q0 q q' hq0 hq']
    by_cases h : q' = q
    · rw [if_pos h, if_pos h, mul_one, h]
    · rw [if_neg h, if_neg h, mul_zero]
  rw [Finset.sum_filter, Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl h2,
    Finset.sum_ite_eq', if_pos hq]

/-! ## Ramanujan sums -/

/-- The Ramanujan sum `c_q(a) = ∑_{d ∣ q, d ∣ a} d μ(q/d)`, as a real number. -/
noncomputable def ram (q a : ℕ) : ℝ :=
  ∑ x ∈ q.divisorsAntidiagonal,
    ((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) * (if x.2 ∣ a then (x.2 : ℝ) else 0)

/-- `∑_{q ∣ g} c_q(a) = g·[g ∣ a]`. -/
lemma sum_ram_divisors (a g : ℕ) (hg : 0 < g) :
    ∑ q ∈ g.divisors, ram q a = if g ∣ a then (g : ℝ) else 0 := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ)
    (f := fun q => ram q a) (g := fun g => if g ∣ a then (g : ℝ) else 0)).mpr
    (fun n _ => rfl)
  exact h g hg

/-- `φ = μ * id`. -/
lemma totient_moebius (n : ℕ) (hn : 0 < n) :
    ∑ x ∈ n.divisorsAntidiagonal, ((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) * (x.2 : ℝ)
      = (Nat.totient n : ℝ) := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ)
    (f := fun q => (Nat.totient q : ℝ)) (g := fun n => (n : ℝ))).mp
    (fun n _ => by exact_mod_cast Nat.sum_totient n)
  exact h n hn

lemma ram_zero (q : ℕ) (hq : 0 < q) : ram q 0 = (Nat.totient q : ℝ) := by
  unfold ram
  rw [← totient_moebius q hq]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [if_pos (dvd_zero _)]

/-! ## Evaluation of the quadratic form -/

/-- `sing Q0 a = ∑_{q ≤ Q0} (μ(q)/φ(q))² c_q(a)`. -/
theorem sing_eq (Q0 a : ℕ) :
    sing Q0 a = ∑ q ∈ Icc 1 Q0,
      (((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) ^ 2 * ram q a := by
  unfold sing
  have h1 : ∀ d1 ∈ Icc 1 Q0, ∀ d2 ∈ Icc 1 Q0,
      modelWeight Q0 d1 * modelWeight Q0 d2 * gterm d1 d2 a
        = ∑ q ∈ Icc 1 Q0, (if q ∣ d1 then modelWeight Q0 d1 / (d1 : ℝ) else 0) *
            (if q ∣ d2 then modelWeight Q0 d2 / (d2 : ℝ) else 0) * ram q a := by
    intro d1 hd1 d2 hd2
    have hd1' := Finset.mem_Icc.mp hd1
    have hd2' := Finset.mem_Icc.mp hd2
    have hg : 0 < Nat.gcd d1 d2 := Nat.gcd_pos_of_pos_left d2 hd1'.1
    have hdiv : (Nat.gcd d1 d2).divisors = (Icc 1 Q0).filter (fun q => q ∣ d1 ∧ q ∣ d2) := by
      ext q
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨hq1, hq2⟩, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hq1 hd1'.1, (Nat.le_of_dvd hd1'.1 hq1).trans hd1'.2⟩,
          hq1, hq2⟩
      · rintro ⟨_, hq1, hq2⟩
        exact ⟨⟨hq1, hq2⟩, hg.ne'⟩
    unfold gterm
    rw [← sum_ram_divisors a _ hg, hdiv, Finset.sum_filter, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq1 : q ∣ d1
    · by_cases hq2 : q ∣ d2
      · rw [if_pos ⟨hq1, hq2⟩, if_pos hq1, if_pos hq2]
        ring
      · rw [if_neg (fun h : q ∣ d1 ∧ q ∣ d2 => hq2 h.2), if_neg hq2]
        ring
    · rw [if_neg (fun h : q ∣ d1 ∧ q ∣ d2 => hq1 h.1), if_neg hq1]
      ring
  calc ∑ d1 ∈ Icc 1 Q0, ∑ d2 ∈ Icc 1 Q0, modelWeight Q0 d1 * modelWeight Q0 d2 * gterm d1 d2 a
      = ∑ d1 ∈ Icc 1 Q0, ∑ d2 ∈ Icc 1 Q0, ∑ q ∈ Icc 1 Q0,
          (if q ∣ d1 then modelWeight Q0 d1 / (d1 : ℝ) else 0) *
            (if q ∣ d2 then modelWeight Q0 d2 / (d2 : ℝ) else 0) * ram q a :=
        Finset.sum_congr rfl fun d1 hd1 => Finset.sum_congr rfl fun d2 hd2 => h1 d1 hd1 d2 hd2
    _ = ∑ d1 ∈ Icc 1 Q0, ∑ q ∈ Icc 1 Q0, ∑ d2 ∈ Icc 1 Q0,
          (if q ∣ d1 then modelWeight Q0 d1 / (d1 : ℝ) else 0) *
            (if q ∣ d2 then modelWeight Q0 d2 / (d2 : ℝ) else 0) * ram q a :=
        Finset.sum_congr rfl fun d1 _ => Finset.sum_comm
    _ = ∑ q ∈ Icc 1 Q0, ∑ d1 ∈ Icc 1 Q0, ∑ d2 ∈ Icc 1 Q0,
          (if q ∣ d1 then modelWeight Q0 d1 / (d1 : ℝ) else 0) *
            (if q ∣ d2 then modelWeight Q0 d2 / (d2 : ℝ) else 0) * ram q a :=
        Finset.sum_comm
    _ = ∑ q ∈ Icc 1 Q0,
          (((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) ^ 2 * ram q a := by
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [← weight_key Q0 q hq, Finset.sum_filter, pow_two, Finset.sum_mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun d1 _ => ?_
        rw [Finset.sum_mul]

/-- For `a = 0` the quadratic form is Selberg's `G(Q0)`. -/
theorem sing_zero (Q0 : ℕ) : sing Q0 0 = selbergG Q0 := by
  rw [sing_eq]
  unfold selbergG
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq0 : 0 < q := (Finset.mem_Icc.mp hq).1
  have hφ : (Nat.totient q : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hq0).ne'
  rw [ram_zero q hq0, div_pow, pow_two (Nat.totient q : ℝ), div_mul_eq_mul_div,
    mul_div_mul_right _ _ hφ]

end Goldbach.ModelCount
