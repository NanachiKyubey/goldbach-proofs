import Mathlib

open scoped BigOperators

/-!
# Premise 3/3 of the cut of L-goldbach-prime-square-denominator-cancellation

The shift-reindexing lemmas in the first section are adapted from the fleet proof of
`Conjectures.Cuts.Task99950cab5c8977334dbea5e5` (worker w158), which proves the same
residue-class expansion for a real weight.
-/

namespace Conjectures.Cuts.Taskcab19b21547737fdf3abcde8_aux

section

variable (f : ℕ → ℝ) (N q : ℕ)

private lemma residue_indicator (hq : 0 < q) (n n' : ℕ) :
    (∑ r ∈ Finset.range q, (if n % q = r then f n else 0) * (if n' % q = r then f n' else 0))
      = if n % q = n' % q then f n * f n' else 0 := by
  by_cases h : n % q = n' % q
  · rw [if_pos h, Finset.sum_eq_single (n % q)]
    · rw [if_pos rfl, if_pos h.symm]
    · intro r _ hr
      rw [if_neg hr.symm, zero_mul]
    · intro hmem
      exact absurd (Nat.mod_lt n hq) (Finset.mem_range.not.mp hmem)
  · rw [if_neg h]
    refine Finset.sum_eq_zero (fun r _ => ?_)
    by_cases h1 : n % q = r
    · have h2 : n' % q ≠ r := fun h2 => h (h1.trans h2.symm)
      rw [if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

private lemma expand_sq (hq : 0 < q) :
    (∑ r ∈ Finset.range q, (∑ n ∈ Finset.range N with n % q = r, f n) ^ (2 : ℕ))
      = ∑ n ∈ Finset.range N, ∑ n' ∈ Finset.range N,
          if n % q = n' % q then f n * f n' else 0 := by
  have hfilter : ∀ r : ℕ,
      (∑ n ∈ Finset.range N with n % q = r, f n)
        = ∑ n ∈ Finset.range N, if n % q = r then f n else 0 :=
    fun r => by rw [Finset.sum_filter]
  simp_rw [hfilter, sq]
  have hmul : ∀ r : ℕ,
      (∑ n ∈ Finset.range N, if n % q = r then f n else 0)
        * (∑ n' ∈ Finset.range N, if n' % q = r then f n' else 0)
      = ∑ n ∈ Finset.range N, ∑ n' ∈ Finset.range N,
          (if n % q = r then f n else 0) * (if n' % q = r then f n' else 0) := by
    intro r
    rw [Finset.sum_mul_sum]
  simp_rw [hmul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun n' _ => ?_)
  exact residue_indicator f q hq n n'

private lemma indicator_split (n n' : ℕ) :
    (if n % q = n' % q then f n * f n' else 0)
      = (if n = n' then f n * f n' else 0)
        + (if n % q = n' % q ∧ n < n' then f n * f n' else 0)
        + (if n % q = n' % q ∧ n' < n then f n * f n' else 0) := by
  rcases Nat.lt_trichotomy n n' with h | rfl | h
  · by_cases hm : n % q = n' % q
    · simp [hm, h, h.ne, h.ne', not_lt_of_ge (le_of_lt h)]
    · simp [hm, h, h.ne, h.ne', not_lt_of_ge (le_of_lt h)]
  · simp
  · by_cases hm : n % q = n' % q
    · simp [hm, h, h.ne, h.ne', not_lt_of_ge (le_of_lt h)]
    · simp [hm, h, h.ne, h.ne', not_lt_of_ge (le_of_lt h)]

private lemma diag_sum :
    (∑ n ∈ Finset.range N, ∑ n' ∈ Finset.range N, if n = n' then f n * f n' else 0)
      = ∑ n ∈ Finset.range N, f n ^ (2 : ℕ) := by
  refine Finset.sum_congr rfl (fun n hn => ?_)
  rw [Finset.sum_ite_eq, if_pos hn, sq]

private lemma upper_lower_point (a b : ℕ) :
    (if a % q = b % q ∧ b < a then f a * f b else 0)
      = if b % q = a % q ∧ b < a then f b * f a else 0 := by
  by_cases hm : a % q = b % q
  · by_cases hlt : b < a
    · simp [hm, hlt, mul_comm]
    · simp [hm, hlt]
  · have hm' : b % q ≠ a % q := fun h => hm h.symm
    simp [hm, hm']

private lemma upper_eq_lower :
    (∑ n ∈ Finset.range N, ∑ n' ∈ Finset.range N,
        if n % q = n' % q ∧ n' < n then f n * f n' else 0)
      = ∑ n ∈ Finset.range N, ∑ n' ∈ Finset.range N,
          if n % q = n' % q ∧ n < n' then f n * f n' else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun n' _ => ?_))
  exact upper_lower_point f q n' n

private lemma dvd_sub (n n' q : ℕ) (hmod : n % q = n' % q) : q ∣ n' - n :=
  Nat.dvd_iff_mod_eq_zero.mpr (Nat.sub_mod_eq_zero_of_mod_eq hmod.symm)

private lemma div_mul_sub (n n' q : ℕ) (hmod : n % q = n' % q) :
    q * ((n' - n) / q) = n' - n := by
  rw [mul_comm, Nat.div_mul_cancel (dvd_sub n n' q hmod)]

private lemma shift_reindex (hq : 0 < q) (n : ℕ) :
    (∑ n' ∈ Finset.range N, if n % q = n' % q ∧ n < n' then f n * f n' else 0)
      = ∑ d ∈ Finset.Icc (1 : ℕ) ((N - 1) / q),
          if n + q * d < N then f n * f (n + q * d) else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun n' _ => (n' - n) / q) (fun d _ => n + q * d) ?_ ?_ ?_ ?_ ?_
  · intro n' hn'
    obtain ⟨hn'range, hmod, hlt⟩ := Finset.mem_filter.mp hn'
    have hn'N : n' < N := Finset.mem_range.mp hn'range
    have hmul : q * ((n' - n) / q) = n' - n := div_mul_sub n n' q hmod
    have hpos : 0 < n' - n := by omega
    have hd1 : 1 ≤ (n' - n) / q := by
      by_contra h0
      have hz : (n' - n) / q = 0 := Nat.lt_one_iff.mp (not_le.mp h0)
      rw [hz, mul_zero] at hmul
      omega
    have hqle : q ≤ n' - n := by
      calc q = 1 * q := by ring
        _ ≤ (n' - n) / q * q := Nat.mul_le_mul_right q hd1
        _ = n' - n := by rw [mul_comm, hmul]
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos hqle hq, ?_⟩, ?_⟩
    · refine (Nat.le_div_iff_mul_le hq).mpr ?_
      have hle : q * ((n' - n) / q) ≤ N - 1 := by omega
      rwa [mul_comm] at hle
    · omega
  · intro d hd
    obtain ⟨hdIcc, hdN⟩ := Finset.mem_filter.mp hd
    obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hdIcc
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hdN, ?_, ?_⟩
    · rw [Nat.add_mul_mod_self_left]
    · have hqd : 0 < q * d := Nat.mul_pos hq (by omega)
      omega
  · intro n' hn'
    obtain ⟨hn'range, hmod, hlt⟩ := Finset.mem_filter.mp hn'
    have hmul : q * ((n' - n) / q) = n' - n := div_mul_sub n n' q hmod
    omega
  · intro d hd
    obtain ⟨hdIcc, hdN⟩ := Finset.mem_filter.mp hd
    have hqd : (n + q * d - n) / q = d := by
      have : n + q * d - n = q * d := by omega
      rw [this, Nat.mul_div_cancel_left _ hq]
    exact hqd
  · intro n' hn'
    obtain ⟨hn'range, hmod, hlt⟩ := Finset.mem_filter.mp hn'
    have hmul : q * ((n' - n) / q) = n' - n := div_mul_sub n n' q hmod
    have heq : n + q * ((n' - n) / q) = n' := by omega
    rw [heq]

private lemma range_filter_shift (d : ℕ) (g : ℕ → ℝ) :
    (∑ n ∈ Finset.range N, if n + q * d < N then g n else 0)
      = ∑ n ∈ Finset.range (N - q * d), g n := by
  rw [← Finset.sum_filter]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

private lemma lower_eq_shift (hq : 0 < q) :
    (∑ n ∈ Finset.range N, ∑ n' ∈ Finset.range N,
        if n % q = n' % q ∧ n < n' then f n * f n' else 0)
      = ∑ d ∈ Finset.Icc (1 : ℕ) ((N - 1) / q),
          ∑ n ∈ Finset.range (N - q * d), f n * f (n + q * d) := by
  have h1 : (∑ n ∈ Finset.range N, ∑ n' ∈ Finset.range N,
        if n % q = n' % q ∧ n < n' then f n * f n' else 0)
      = ∑ n ∈ Finset.range N, ∑ d ∈ Finset.Icc (1 : ℕ) ((N - 1) / q),
          if n + q * d < N then f n * f (n + q * d) else 0 := by
    refine Finset.sum_congr rfl (fun n _ => shift_reindex f N q hq n)
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  exact range_filter_shift N q d (fun n => f n * f (n + q * d))

theorem main (hq : 0 < q) :
    (∑ r ∈ Finset.range q, (∑ n ∈ Finset.range N with n % q = r, f n) ^ (2 : ℕ))
      = (∑ n ∈ Finset.range N, f n ^ (2 : ℕ))
        + 2 * (∑ d ∈ Finset.Icc (1 : ℕ) ((N - 1) / q),
            ∑ n ∈ Finset.range (N - q * d), f n * f (n + q * d)) := by
  rw [expand_sq f N q hq]
  have hsplit : (∑ n ∈ Finset.range N, ∑ n' ∈ Finset.range N,
        if n % q = n' % q then f n * f n' else 0)
      = (∑ n ∈ Finset.range N, ∑ n' ∈ Finset.range N, if n = n' then f n * f n' else 0)
        + (∑ n ∈ Finset.range N, ∑ n' ∈ Finset.range N,
            if n % q = n' % q ∧ n < n' then f n * f n' else 0)
        + (∑ n ∈ Finset.range N, ∑ n' ∈ Finset.range N,
            if n % q = n' % q ∧ n' < n then f n * f n' else 0) := by
    simp_rw [indicator_split f q]
    simp only [Finset.sum_add_distrib]
  rw [hsplit, diag_sum f N, upper_eq_lower f N q, lower_eq_shift f N q hq]
  ring

private lemma re_sum (s : Finset ℕ) (w : ℕ → ℝ) (c : ℝ) :
    (∑ n ∈ s, ((w n : ℂ) * Complex.exp (((c * (n : ℝ) : ℝ) : ℂ) * Complex.I))).re
      = ∑ n ∈ s, w n * Real.cos (c * (n : ℝ)) := by
  rw [← Complex.reCLM_apply, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Complex.reCLM_apply, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  simp

private lemma im_sum (s : Finset ℕ) (w : ℕ → ℝ) (c : ℝ) :
    (∑ n ∈ s, ((w n : ℂ) * Complex.exp (((c * (n : ℝ) : ℝ) : ℂ) * Complex.I))).im
      = ∑ n ∈ s, w n * Real.sin (c * (n : ℝ)) := by
  rw [← Complex.imCLM_apply, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Complex.imCLM_apply, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  simp

/-- The energy of a real weight in the residue classes mod `q`, expanded along the shifts. -/
theorem energy (w : ℕ → ℝ) (c : ℝ) (hq : 0 < q) :
    (∑ r ∈ Finset.range q,
        ‖∑ n ∈ Finset.range N with n % q = r,
          ((w n : ℂ) * Complex.exp (((c * (n : ℝ) : ℝ) : ℂ) * Complex.I))‖ ^ (2 : ℕ))
      = (∑ n ∈ Finset.range N, (w n) ^ (2 : ℕ))
        + 2 * ∑ d ∈ Finset.Icc (1 : ℕ) ((N - 1) / q),
            Real.cos (c * (q : ℝ) * (d : ℝ)) *
              (∑ n ∈ Finset.range (N - q * d), w n * w (n + q * d)) := by
  have hnorm : ∀ r : ℕ,
      ‖∑ n ∈ Finset.range N with n % q = r,
          ((w n : ℂ) * Complex.exp (((c * (n : ℝ) : ℝ) : ℂ) * Complex.I))‖ ^ (2 : ℕ)
        = (∑ n ∈ Finset.range N with n % q = r, w n * Real.cos (c * (n : ℝ))) ^ (2 : ℕ)
          + (∑ n ∈ Finset.range N with n % q = r, w n * Real.sin (c * (n : ℝ))) ^ (2 : ℕ) := by
    intro r
    have h1 : ‖∑ n ∈ Finset.range N with n % q = r,
          ((w n : ℂ) * Complex.exp (((c * (n : ℝ) : ℝ) : ℂ) * Complex.I))‖ ^ (2 : ℕ)
        = (∑ n ∈ Finset.range N with n % q = r,
            ((w n : ℂ) * Complex.exp (((c * (n : ℝ) : ℝ) : ℂ) * Complex.I))).re ^ (2 : ℕ)
          + (∑ n ∈ Finset.range N with n % q = r,
            ((w n : ℂ) * Complex.exp (((c * (n : ℝ) : ℝ) : ℂ) * Complex.I))).im ^ (2 : ℕ) := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [h1, re_sum, im_sum]
  simp_rw [hnorm]
  rw [Finset.sum_add_distrib]
  have hcos := main (fun n => w n * Real.cos (c * (n : ℝ))) N q hq
  have hsin := main (fun n => w n * Real.sin (c * (n : ℝ))) N q hq
  rw [hcos, hsin]
  have hdiag : (∑ n ∈ Finset.range N, (w n * Real.cos (c * (n : ℝ))) ^ (2 : ℕ))
      + (∑ n ∈ Finset.range N, (w n * Real.sin (c * (n : ℝ))) ^ (2 : ℕ))
      = ∑ n ∈ Finset.range N, (w n) ^ (2 : ℕ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    calc (w n * Real.cos (c * (n : ℝ))) ^ (2 : ℕ) + (w n * Real.sin (c * (n : ℝ))) ^ (2 : ℕ)
        = (w n) ^ (2 : ℕ) * (Real.cos (c * (n : ℝ)) ^ 2 + Real.sin (c * (n : ℝ)) ^ 2) := by ring
      _ = (w n) ^ (2 : ℕ) := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hpt : ∀ n d : ℕ,
      w n * Real.cos (c * (n : ℝ)) * (w (n + q * d) * Real.cos (c * ((n + q * d : ℕ) : ℝ)))
        + w n * Real.sin (c * (n : ℝ)) * (w (n + q * d) * Real.sin (c * ((n + q * d : ℕ) : ℝ)))
      = Real.cos (c * (q : ℝ) * (d : ℝ)) * (w n * w (n + q * d)) := by
    intro n d
    have h3 : c * (n : ℝ) - c * ((n + q * d : ℕ) : ℝ) = -(c * (q : ℝ) * (d : ℝ)) := by
      push_cast; ring
    have h2 : w n * Real.cos (c * (n : ℝ)) * (w (n + q * d) * Real.cos (c * ((n + q * d : ℕ) : ℝ)))
        + w n * Real.sin (c * (n : ℝ)) * (w (n + q * d) * Real.sin (c * ((n + q * d : ℕ) : ℝ)))
      = w n * w (n + q * d) * (Real.cos (c * (n : ℝ)) * Real.cos (c * ((n + q * d : ℕ) : ℝ))
          + Real.sin (c * (n : ℝ)) * Real.sin (c * ((n + q * d : ℕ) : ℝ))) := by ring
    rw [h2, ← Real.cos_sub, h3, Real.cos_neg]
    ring
  have hshift : (∑ d ∈ Finset.Icc (1 : ℕ) ((N - 1) / q),
        ∑ n ∈ Finset.range (N - q * d),
          (w n * Real.cos (c * (n : ℝ))) * (w (n + q * d) * Real.cos (c * ((n + q * d : ℕ) : ℝ))))
      + (∑ d ∈ Finset.Icc (1 : ℕ) ((N - 1) / q),
        ∑ n ∈ Finset.range (N - q * d),
          (w n * Real.sin (c * (n : ℝ))) * (w (n + q * d) * Real.sin (c * ((n + q * d : ℕ) : ℝ))))
      = ∑ d ∈ Finset.Icc (1 : ℕ) ((N - 1) / q),
          Real.cos (c * (q : ℝ) * (d : ℝ)) * (∑ n ∈ Finset.range (N - q * d), w n * w (n + q * d)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    exact hpt n d
  have hcomb : ((∑ n ∈ Finset.range N, (w n * Real.cos (c * (n : ℝ))) ^ (2 : ℕ))
        + 2 * ∑ d ∈ Finset.Icc (1 : ℕ) ((N - 1) / q),
            ∑ n ∈ Finset.range (N - q * d),
              (w n * Real.cos (c * (n : ℝ))) * (w (n + q * d) * Real.cos (c * ((n + q * d : ℕ) : ℝ))))
      + ((∑ n ∈ Finset.range N, (w n * Real.sin (c * (n : ℝ))) ^ (2 : ℕ))
        + 2 * ∑ d ∈ Finset.Icc (1 : ℕ) ((N - 1) / q),
            ∑ n ∈ Finset.range (N - q * d),
              (w n * Real.sin (c * (n : ℝ))) * (w (n + q * d) * Real.sin (c * ((n + q * d : ℕ) : ℝ))))
      = ((∑ n ∈ Finset.range N, (w n * Real.cos (c * (n : ℝ))) ^ (2 : ℕ))
          + (∑ n ∈ Finset.range N, (w n * Real.sin (c * (n : ℝ))) ^ (2 : ℕ)))
        + 2 * ((∑ d ∈ Finset.Icc (1 : ℕ) ((N - 1) / q),
            ∑ n ∈ Finset.range (N - q * d),
              (w n * Real.cos (c * (n : ℝ))) * (w (n + q * d) * Real.cos (c * ((n + q * d : ℕ) : ℝ))))
          + (∑ d ∈ Finset.Icc (1 : ℕ) ((N - 1) / q),
            ∑ n ∈ Finset.range (N - q * d),
              (w n * Real.sin (c * (n : ℝ))) * (w (n + q * d) * Real.sin (c * ((n + q * d : ℕ) : ℝ))))) := by
    ring
  rw [hcomb, hdiag, hshift]

end

end Conjectures.Cuts.Taskcab19b21547737fdf3abcde8_aux

namespace Conjectures.Cuts.Taskcab19b21547737fdf3abcde8_aux

/-- Splitting a sum over `Finset.range N` into residue classes mod `q`. -/
lemma sum_residue_split {M : Type*} [AddCommMonoid M] (F : ℕ → M) (N q : ℕ) (hq : 0 < q) :
    (∑ n ∈ Finset.range N, F n)
      = ∑ r ∈ Finset.range q, ∑ n ∈ Finset.range N with n % q = r, F n := by
  symm
  have hh : (∑ r ∈ Finset.range q, ∑ n ∈ Finset.range N with n % q = r, F n)
      = ∑ r ∈ Finset.range q, ∑ n ∈ Finset.range N, if n % q = r then F n else 0 := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_filter]
  rw [hh, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_eq_single (n % q)]
  · rw [if_pos rfl]
  · intro r _ hr
    rw [if_neg hr.symm]
  · intro hmem
    exact absurd (Nat.mod_lt n hq) (Finset.mem_range.not.mp hmem)

/-- Splitting the shift range at `q`. -/
lemma icc_split (g : ℕ → ℝ) (N q : ℕ) (hq : 1 ≤ q) (hz : ∀ d, (N - 1) / q < d → g d = 0) :
    (∑ d ∈ Finset.Icc 1 ((N - 1) / q), g d)
      = (∑ d ∈ Finset.Icc 1 (q - 1), g d) + (∑ d ∈ Finset.Icc q ((N - 1) / q), g d) := by
  have hsub : Finset.Icc 1 ((N - 1) / q) ⊆
      Finset.Icc 1 (q - 1) ∪ Finset.Icc q ((N - 1) / q) := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (q - 1)) (Finset.Icc q ((N - 1) / q)) := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    rw [Finset.mem_Icc] at h1 h2
    omega
  rw [← Finset.sum_union hdisj]
  refine Finset.sum_subset hsub ?_
  intro d hd hdnot
  rcases Finset.mem_union.mp hd with h1 | h2
  · rw [Finset.mem_Icc] at h1
    have hdn : ¬ (1 ≤ d ∧ d ≤ (N - 1) / q) := fun h => hdnot (Finset.mem_Icc.mpr h)
    exact hz d (by omega)
  · exfalso
    apply hdnot
    rw [Finset.mem_Icc] at h2 ⊢
    omega

/-- The total mass of the proper prime powers below `N` is at most `2 √N log N`. -/
lemma primePow_sum_le (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.range N, (if IsPrimePow n ∧ ¬Nat.Prime n then Real.log (n.minFac : ℝ) else 0))
      ≤ 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  set Q := (Finset.range N).filter (fun n => IsPrimePow n ∧ ¬Nat.Prime n)
  have hsum : (∑ n ∈ Finset.range N,
        (if IsPrimePow n ∧ ¬Nat.Prime n then Real.log (n.minFac : ℝ) else 0))
      = ∑ n ∈ Q, Real.log (n.minFac : ℝ) := by
    dsimp [Q]
    rw [Finset.sum_filter]
  rw [hsum]
  have hfib : (∑ n ∈ Q, Real.log (n.minFac : ℝ))
      = ∑ p ∈ Q.image Nat.minFac,
          ∑ n ∈ Q with Nat.minFac n = p, Real.log (n.minFac : ℝ) :=
    (Finset.sum_fiberwise_of_maps_to (g := Nat.minFac)
      (fun _ h => Finset.mem_image_of_mem _ h) (fun n => Real.log (n.minFac : ℝ))).symm
  rw [hfib]
  have hexp : ∀ n ∈ Q, ∃ p k : ℕ, Nat.Prime p ∧ 0 < k ∧ p ^ k = n ∧ 2 ≤ k ∧ n.minFac = p := by
    intro n hn
    obtain ⟨hnR, hpp, hnpr⟩ := Finset.mem_filter.mp hn
    obtain ⟨p', k, hp', hk, hnk⟩ := hpp
    have hp'N : Nat.Prime p' := Nat.prime_iff.mpr hp'
    have hmin : Nat.minFac (p' ^ k) = p' := by
      rw [Nat.pow_minFac hk.ne', Nat.Prime.minFac_eq hp'N]
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_trichotomy k 1 with h | rfl | h
      · omega
      · exfalso; apply hnpr; rw [← hnk, pow_one]; exact hp'N
      · omega
    exact ⟨p', k, hp'N, hk, hnk, hk2, by rw [← hnk, hmin]⟩
  have hinner : ∀ p ∈ Q.image Nat.minFac,
      (∑ n ∈ Q with Nat.minFac n = p, Real.log (n.minFac : ℝ)) ≤ Real.log (N : ℝ) := by
    intro p hp
    obtain ⟨m, hmQ, hmp⟩ := Finset.mem_image.mp hp
    have hm1 : m ≠ 1 := by
      obtain ⟨_, hnp⟩ := Finset.mem_filter.mp hmQ
      intro h1
      rw [h1] at hnp
      obtain ⟨p, k, hp, hk, hnk⟩ := hnp.1
      have hlt : 1 < p ^ k := Nat.one_lt_pow hk.ne' (Nat.prime_iff.mpr hp).one_lt
      omega
    have hpm : Nat.Prime p := by rw [← hmp]; exact Nat.minFac_prime hm1
    have hfib_eq : (∑ n ∈ Q with Nat.minFac n = p, Real.log (n.minFac : ℝ))
        = ((Q.filter (fun n => Nat.minFac n = p)).card : ℝ) * Real.log (p : ℝ) := by
      rw [Finset.sum_congr rfl (fun n hn => by rw [(Finset.mem_filter.mp hn).2]),
        Finset.sum_const, nsmul_eq_mul]
    rw [hfib_eq]
    have hsub : Q.filter (fun n => Nat.minFac n = p) ⊆
        (Finset.Icc 2 (Nat.log p N)).image (fun k => p ^ k) := by
      intro n hn
      obtain ⟨hnQ, hnp⟩ := Finset.mem_filter.mp hn
      obtain ⟨p', k, hp', hk, hnk, hk2, hmin⟩ := hexp n hnQ
      have hpeq : p' = p := by rw [← hnp, hmin]
      have hnk' : p ^ k = n := by rw [← hpeq]; exact hnk
      have hnN : n < N := Finset.mem_range.mp (Finset.mem_filter.mp hnQ).1
      have hklog : k ≤ Nat.log p N := by
        refine Nat.le_log_of_pow_le hpm.two_le ?_
        omega
      exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk2, hklog⟩, hnk'⟩
    have hcard : (Q.filter (fun n => Nat.minFac n = p)).card ≤ Nat.log p N := by
      calc (Q.filter (fun n => Nat.minFac n = p)).card
          ≤ ((Finset.Icc 2 (Nat.log p N)).image (fun k => p ^ k)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 2 (Nat.log p N)).card := Finset.card_image_le
        _ = Nat.log p N + 1 - 2 := Nat.card_Icc 2 (Nat.log p N)
        _ ≤ Nat.log p N := by omega
    have hpow : p ^ Nat.log p N ≤ N := Nat.pow_log_le_self p (by omega)
    have h1 : ((Q.filter (fun n => Nat.minFac n = p)).card : ℝ) ≤ (Nat.log p N : ℝ) := by
      exact_mod_cast hcard
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpm.pos)
    calc ((Q.filter (fun n => Nat.minFac n = p)).card : ℝ) * Real.log (p : ℝ)
        ≤ (Nat.log p N : ℝ) * Real.log (p : ℝ) := mul_le_mul_of_nonneg_right h1 hlogp
      _ = Real.log ((p : ℝ) ^ Nat.log p N) := by rw [Real.log_pow]
      _ = Real.log ((p ^ Nat.log p N : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ Real.log (N : ℝ) :=
          Real.log_le_log (by exact_mod_cast Nat.pow_pos (Nat.zero_lt_of_lt hpm.two_le))
            (by exact_mod_cast hpow)
  have htot : (∑ p ∈ Q.image Nat.minFac,
        ∑ n ∈ Q with Nat.minFac n = p, Real.log (n.minFac : ℝ))
      ≤ ((Q.image Nat.minFac).card : ℝ) * Real.log (N : ℝ) := by
    calc (∑ p ∈ Q.image Nat.minFac,
          ∑ n ∈ Q with Nat.minFac n = p, Real.log (n.minFac : ℝ))
        ≤ ∑ _p ∈ Q.image Nat.minFac, Real.log (N : ℝ) := Finset.sum_le_sum hinner
      _ = ((Q.image Nat.minFac).card : ℝ) * Real.log (N : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcardimage : (Q.image Nat.minFac).card ≤ Nat.sqrt N + 1 := by
    have hsub : Q.image Nat.minFac ⊆ Finset.Icc 0 (Nat.sqrt N) := by
      intro p hp
      obtain ⟨n, hnQ, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨p', k, hp', hk, hnk, hk2, hmin⟩ := hexp n hnQ
      have hnN : n < N := Finset.mem_range.mp (Finset.mem_filter.mp hnQ).1
      rw [Finset.mem_Icc]
      refine ⟨Nat.zero_le _, Nat.le_sqrt.mpr ?_⟩
      calc n.minFac * n.minFac = p' * p' := by rw [hmin]
        _ ≤ p' ^ k := by
            calc p' * p' = p' ^ 2 := by ring
              _ ≤ p' ^ k := Nat.pow_le_pow_right hp'.pos hk2
        _ = n := hnk
        _ ≤ N := by omega
    calc (Q.image Nat.minFac).card ≤ (Finset.Icc 0 (Nat.sqrt N)).card := Finset.card_le_card hsub
      _ = Nat.sqrt N + 1 := Nat.card_Icc 0 (Nat.sqrt N)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hsqrt : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := Real.nat_sqrt_le_real_sqrt
  have hsq1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
  calc (∑ p ∈ Q.image Nat.minFac,
        ∑ n ∈ Q with Nat.minFac n = p, Real.log (n.minFac : ℝ))
      ≤ ((Q.image Nat.minFac).card : ℝ) * Real.log (N : ℝ) := htot
    _ ≤ ((Nat.sqrt N : ℝ) + 1) * Real.log (N : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hlogN
        exact_mod_cast hcardimage
    _ ≤ (Real.sqrt (N : ℝ) + 1) * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hlogN
    _ ≤ 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
        have h : Real.sqrt (N : ℝ) + 1 ≤ 2 * Real.sqrt (N : ℝ) := by linarith
        calc (Real.sqrt (N : ℝ) + 1) * Real.log (N : ℝ)
            ≤ (2 * Real.sqrt (N : ℝ)) * Real.log (N : ℝ) := mul_le_mul_of_nonneg_right h hlogN
          _ = 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by ring

end Conjectures.Cuts.Taskcab19b21547737fdf3abcde8_aux

open Conjectures.Cuts.Taskcab19b21547737fdf3abcde8_aux

theorem Conjectures.Cuts.Taskcab19b21547737fdf3abcde8 :
    have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range x1, ↑(ArithmeticFunction.vonMangoldt x3) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x3 * x2) * Complex.I); have x2 : ℕ → ℝ := fun (x2 : ℕ) => if Nat.Prime x2 then Real.log ↑x2 else (0 : ℝ); ∀ (x3 x4 x5 : ℕ),   (1 : ℕ) ≤ x3 →     x4 ≤ x3 →       Nat.Prime x5 →         ∀ (x9 : ℤ),           x9.natAbs.Coprime (x5 ^ (2 : ℕ)) →             have x11 : ℕ := x9.natAbs.mod x5;             ‖x1 x4 (↑x9 / ↑(x5 ^ (2 : ℕ)))‖ ^ (2 : ℕ) ≤ ↑x5 * ((4 : ℝ) * ∑ x12 ∈ Finset.Icc x5 ((x4 - (1 : ℕ)) / x5), (∑ x13 ∈ Finset.range (x4 - x5 * x12), x2 x13 * x2 (x13 + x5 * x12)) * Real.cos ((2 : ℝ) * Real.pi * (↑x11 * ↑x12 / ↑x5)) + (14 : ℝ) * ↑x3 * ↑x5 * Real.log ↑x3 ^ (2 : ℕ)) := by
  intro x1 x2 x3 x4 x5 hx3 hx4 hq x9 hcop x11
  rcases Nat.eq_zero_or_pos x4 with hx4z | hx4p
  · -- the empty range
    have hempty : Finset.Icc x5 ((0 - 1) / x5) = ∅ := by
      rw [Nat.zero_sub, Nat.zero_div]
      exact Finset.Icc_eq_empty (by have := hq.pos; omega)
    have hx1z : x1 0 (↑x9 / ↑(x5 ^ (2 : ℕ))) = 0 := by simp [x1]
    rw [hx4z, hempty, Finset.sum_empty, hx1z, norm_zero, zero_pow two_ne_zero]
    have hL0 : 0 ≤ Real.log (x3 : ℝ) := Real.log_nonneg (by exact_mod_cast hx3)
    positivity
  · -- the main case
    set N := x4
    set q := x5
    set a := x9
    set wL : ℕ → ℝ := fun n => (ArithmeticFunction.vonMangoldt n : ℝ)
    set wP : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0
    set wQ : ℕ → ℝ := fun n => wL n - wP n
    set c : ℝ := 2 * Real.pi * ((a : ℝ) / ((q ^ (2 : ℕ) : ℕ) : ℝ))
    set L : ℝ := Real.log (x3 : ℝ)
    set K : ℕ := (N - 1) / q
    set A : (ℕ → ℝ) → ℕ → ℂ := fun w r =>
      ∑ n ∈ Finset.range N with n % q = r,
        ((w n : ℂ) * Complex.exp (((c * (n : ℝ) : ℝ) : ℂ) * Complex.I))
    set Ew : (ℕ → ℝ) → ℝ := fun w => ∑ r ∈ Finset.range q, ‖A w r‖ ^ (2 : ℕ)
    set Cw : (ℕ → ℝ) → ℕ → ℝ := fun w d =>
      ∑ n ∈ Finset.range (N - q * d), w n * w (n + q * d)
    set cosd : ℕ → ℝ := fun d => Real.cos (c * (q : ℝ) * (d : ℝ))
    have hqpos : 0 < q := hq.pos
    have hq2 : 2 ≤ q := hq.two_le
    have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hq.pos
    have hqne : (q : ℝ) ≠ 0 := by positivity
    have hN1 : 1 ≤ N := hx4p
    have hN3 : N ≤ x3 := hx4
    have hL0 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hx3)
    have hwP0 : ∀ n : ℕ, 0 ≤ wP n := by
      intro n
      dsimp [wP]
      split_ifs with hp
      · exact Real.log_nonneg (by exact_mod_cast hp.pos)
      · exact le_rfl
    have hwPle : ∀ n : ℕ, n < N → wP n ≤ L := by
      intro n hn
      dsimp [wP]
      split_ifs with hp
      · exact Real.log_le_log (by exact_mod_cast hp.pos)
          (by exact_mod_cast le_trans (le_of_lt hn) hN3)
      · exact hL0
    -- the exponential sum split into residue classes
    have hx1 : x1 N ((a : ℝ) / ((q ^ (2 : ℕ) : ℕ) : ℝ)) = ∑ r ∈ Finset.range q, A wL r := by
      have hexp : ∀ n : ℕ, ((2 : ℝ) * Real.pi * (n : ℝ) * ((a : ℝ) / ((q ^ (2 : ℕ) : ℕ) : ℝ)))
          = c * (n : ℝ) := by
        intro n
        dsimp [c]
        ring
      have h1 : x1 N ((a : ℝ) / ((q ^ (2 : ℕ) : ℕ) : ℝ))
          = ∑ n ∈ Finset.range N,
            ((wL n : ℂ) * Complex.exp (((c * (n : ℝ) : ℝ) : ℂ) * Complex.I)) := by
        simp only [x1]
        refine Finset.sum_congr rfl fun n _ => ?_
        dsimp [wL]
        rw [hexp n]
      rw [h1]
      exact sum_residue_split _ N q hqpos
    -- Cauchy--Schwarz over the residue classes
    have hcs : ‖x1 N ((a : ℝ) / ((q ^ (2 : ℕ) : ℕ) : ℝ))‖ ^ (2 : ℕ) ≤ (q : ℝ) * Ew wL := by
      rw [hx1]
      have h1 : ‖∑ r ∈ Finset.range q, A wL r‖ ≤ ∑ r ∈ Finset.range q, ‖A wL r‖ :=
        norm_sum_le _ _
      have h2 : (∑ r ∈ Finset.range q, ‖A wL r‖) ^ (2 : ℕ)
          ≤ (Finset.range q).card * ∑ r ∈ Finset.range q, ‖A wL r‖ ^ (2 : ℕ) :=
        sq_sum_le_card_mul_sum_sq
      calc ‖∑ r ∈ Finset.range q, A wL r‖ ^ (2 : ℕ)
          ≤ (∑ r ∈ Finset.range q, ‖A wL r‖) ^ (2 : ℕ) :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ (Finset.range q).card * ∑ r ∈ Finset.range q, ‖A wL r‖ ^ (2 : ℕ) := h2
        _ = (q : ℝ) * Ew wL := by rw [Finset.card_range]
    -- splitting the von Mangoldt weight into primes and proper prime powers
    have hAadd : ∀ r : ℕ, A wL r = A wP r + A wQ r := by
      intro r
      dsimp [A]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hw : wL n = wP n + wQ n := by dsimp [wQ]; ring
      rw [hw, Complex.ofReal_add, add_mul]
    have hnorm2 : ∀ x y : ℂ, ‖x + y‖ ^ (2 : ℕ) ≤ 2 * ‖x‖ ^ (2 : ℕ) + 2 * ‖y‖ ^ (2 : ℕ) := by
      intro x y
      have h1 : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
      have h2 : (‖x‖ + ‖y‖) ^ (2 : ℕ) ≤ 2 * ‖x‖ ^ (2 : ℕ) + 2 * ‖y‖ ^ (2 : ℕ) := by
        nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
      exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2) h2
    have hE : Ew wL ≤ 2 * Ew wP + 2 * Ew wQ := by
      calc Ew wL = ∑ r ∈ Finset.range q, ‖A wL r‖ ^ (2 : ℕ) := rfl
        _ ≤ ∑ r ∈ Finset.range q, (2 * ‖A wP r‖ ^ (2 : ℕ) + 2 * ‖A wQ r‖ ^ (2 : ℕ)) :=
            Finset.sum_le_sum fun r _ => by rw [hAadd r]; exact hnorm2 _ _
        _ = 2 * Ew wP + 2 * Ew wQ := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    -- the energy of the prime weight along the shifts
    have hEP : Ew wP = (∑ n ∈ Finset.range N, (wP n) ^ (2 : ℕ))
        + 2 * ∑ d ∈ Finset.Icc 1 K, cosd d * Cw wP d :=
      energy N q wP c hqpos
    -- shifts past `q` do not contribute
    have hz : ∀ d : ℕ, K < d → cosd d * Cw wP d = 0 := by
      intro d hd
      have hqd : N ≤ q * d := by
        have h1 : q * ((N - 1) / q) + (N - 1) % q = N - 1 := Nat.div_add_mod _ _
        have h2 : (N - 1) % q < q := Nat.mod_lt _ hqpos
        have h3 : q * ((N - 1) / q) ≥ N - q := by omega
        have h4 : (N - 1) / q + 1 ≤ d := by omega
        have h5 : q * ((N - 1) / q + 1) ≤ q * d := Nat.mul_le_mul_left q h4
        have h6 : q * ((N - 1) / q + 1) = q * ((N - 1) / q) + q := by ring
        omega
      have hC : Cw wP d = 0 := by
        dsimp [Cw]
        rw [Nat.sub_eq_zero_of_le hqd]
        simp
      rw [hC, mul_zero]
    have hsplit : (∑ d ∈ Finset.Icc 1 K, cosd d * Cw wP d)
        = (∑ d ∈ Finset.Icc 1 (q - 1), cosd d * Cw wP d)
          + (∑ d ∈ Finset.Icc q K, cosd d * Cw wP d) :=
      icc_split _ N q (by omega) hz
    -- the cosine of the shift is the cosine of the reduced numerator
    have hcos : ∀ d : ℕ, cosd d
        = Real.cos ((2 : ℝ) * Real.pi * (((a.natAbs % q : ℕ) : ℝ) * (d : ℝ) / (q : ℝ))) := by
      intro d
      dsimp [cosd, c]
      have hc : 2 * Real.pi * ((a : ℝ) / ((q ^ (2 : ℕ) : ℕ) : ℝ)) * (q : ℝ) * (d : ℝ)
          = 2 * Real.pi * ((a : ℝ) * (d : ℝ) / (q : ℝ)) := by
        push_cast
        field_simp
      rw [hc]
      have hnat : ((a.natAbs : ℕ) : ℝ)
          = (q : ℝ) * ((a.natAbs / q : ℕ) : ℝ) + ((a.natAbs % q : ℕ) : ℝ) := by
        have h := Nat.div_add_mod a.natAbs q
        exact_mod_cast h.symm
      have hcast : (((a.natAbs / q * d : ℕ) : ℤ) : ℝ)
          = ((a.natAbs / q : ℕ) : ℝ) * (d : ℝ) := by
        rw [Int.cast_natCast, Nat.cast_mul]
      have hkey : ((q : ℝ) * ((a.natAbs / q : ℕ) : ℝ) + ((a.natAbs % q : ℕ) : ℝ)) * (d : ℝ)
            / (q : ℝ)
          = ((a.natAbs / q : ℕ) : ℝ) * (d : ℝ)
            + ((a.natAbs % q : ℕ) : ℝ) * (d : ℝ) / (q : ℝ) := by
        calc ((q : ℝ) * ((a.natAbs / q : ℕ) : ℝ) + ((a.natAbs % q : ℕ) : ℝ)) * (d : ℝ)
              / (q : ℝ)
            = ((q : ℝ) * (((a.natAbs / q : ℕ) : ℝ) * (d : ℝ))
                + ((a.natAbs % q : ℕ) : ℝ) * (d : ℝ)) / (q : ℝ) := by ring
          _ = (q : ℝ) * (((a.natAbs / q : ℕ) : ℝ) * (d : ℝ)) / (q : ℝ)
                + ((a.natAbs % q : ℕ) : ℝ) * (d : ℝ) / (q : ℝ) := add_div _ _ _
          _ = ((a.natAbs / q : ℕ) : ℝ) * (d : ℝ)
                + ((a.natAbs % q : ℕ) : ℝ) * (d : ℝ) / (q : ℝ) := by
              rw [mul_div_cancel_left₀ _ hqne]
      have hpos : (2 : ℝ) * Real.pi * ((a.natAbs : ℝ) * (d : ℝ) / (q : ℝ))
          = (2 : ℝ) * Real.pi * (((a.natAbs % q : ℕ) : ℝ) * (d : ℝ) / (q : ℝ))
            + (((a.natAbs / q * d : ℕ) : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hnat, hcast, hkey]
        ring
      have habs : (a : ℝ) = (a.natAbs : ℝ) ∨ (a : ℝ) = -(a.natAbs : ℝ) := by
        rcases le_total (0 : ℤ) a with ha | ha
        · left
          have h1 : ((a.natAbs : ℕ) : ℤ) = a := Int.natAbs_of_nonneg ha
          have h2 : ((a.natAbs : ℕ) : ℝ) = (a : ℝ) := by
            rw [← Int.cast_natCast, h1]
          linarith
        · right
          have h1 : ((a.natAbs : ℕ) : ℤ) = -a := Int.ofNat_natAbs_of_nonpos ha
          have h2 : ((a.natAbs : ℕ) : ℝ) = -(a : ℝ) := by
            rw [← Int.cast_natCast, h1, Int.cast_neg]
          linarith
      rcases habs with ha | ha
      · rw [ha, hpos, Real.cos_add_int_mul_two_pi]
      · rw [ha, show (2 : ℝ) * Real.pi * (-(a.natAbs : ℝ) * (d : ℝ) / (q : ℝ))
            = -((2 : ℝ) * Real.pi * ((a.natAbs : ℝ) * (d : ℝ) / (q : ℝ))) by ring,
          hpos, Real.cos_neg, Real.cos_add_int_mul_two_pi]
    have hS : (∑ d ∈ Finset.Icc q K,
          Cw wP d * Real.cos ((2 : ℝ) * Real.pi * (((a.natAbs % q : ℕ) : ℝ) * (d : ℝ) / (q : ℝ))))
        = ∑ d ∈ Finset.Icc q K, cosd d * Cw wP d := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [hcos d, mul_comm]
    -- bounds
    have hDP : (∑ n ∈ Finset.range N, (wP n) ^ (2 : ℕ)) ≤ (x3 : ℝ) * L ^ (2 : ℕ) := by
      calc (∑ n ∈ Finset.range N, (wP n) ^ (2 : ℕ))
          ≤ ∑ _n ∈ Finset.range N, L ^ (2 : ℕ) := Finset.sum_le_sum fun n hn =>
            pow_le_pow_left₀ (hwP0 n) (hwPle n (Finset.mem_range.mp hn)) 2
        _ = (N : ℝ) * L ^ (2 : ℕ) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
        _ ≤ (x3 : ℝ) * L ^ (2 : ℕ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hN3) (sq_nonneg L)
    have hCw : ∀ d : ℕ, Cw wP d ≤ (x3 : ℝ) * L ^ (2 : ℕ) := by
      intro d
      have h1 : ∀ n ∈ Finset.range (N - q * d), wP n * wP (n + q * d) ≤ L ^ (2 : ℕ) := by
        intro n hn
        have hn' : n < N - q * d := Finset.mem_range.mp hn
        have hnN : n < N := by omega
        have h2 : n + q * d < N := by omega
        calc wP n * wP (n + q * d) ≤ L * L :=
              mul_le_mul (hwPle n hnN) (hwPle (n + q * d) h2) (hwP0 _) hL0
          _ = L ^ (2 : ℕ) := by ring
      calc Cw wP d ≤ ∑ _n ∈ Finset.range (N - q * d), L ^ (2 : ℕ) := Finset.sum_le_sum h1
        _ = ((N - q * d : ℕ) : ℝ) * L ^ (2 : ℕ) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
        _ ≤ (x3 : ℝ) * L ^ (2 : ℕ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : N - q * d ≤ x3)) (sq_nonneg L)
    have hsmall : (∑ d ∈ Finset.Icc 1 (q - 1), cosd d * Cw wP d)
        ≤ ((q : ℝ) - 1) * ((x3 : ℝ) * L ^ (2 : ℕ)) := by
      have hterm : ∀ d ∈ Finset.Icc 1 (q - 1), cosd d * Cw wP d ≤ (x3 : ℝ) * L ^ (2 : ℕ) := by
        intro d _
        have hC0 : 0 ≤ Cw wP d := Finset.sum_nonneg fun n _ => mul_nonneg (hwP0 n) (hwP0 _)
        calc cosd d * Cw wP d ≤ 1 * Cw wP d :=
              mul_le_mul_of_nonneg_right (Real.cos_le_one _) hC0
          _ = Cw wP d := one_mul _
          _ ≤ (x3 : ℝ) * L ^ (2 : ℕ) := hCw d
      calc (∑ d ∈ Finset.Icc 1 (q - 1), cosd d * Cw wP d)
          ≤ ∑ _d ∈ Finset.Icc 1 (q - 1), (x3 : ℝ) * L ^ (2 : ℕ) := Finset.sum_le_sum hterm
        _ = ((Finset.Icc 1 (q - 1)).card : ℝ) * ((x3 : ℝ) * L ^ (2 : ℕ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((q : ℝ) - 1) * ((x3 : ℝ) * L ^ (2 : ℕ)) := by
            rw [Nat.card_Icc]
            have hq' : q - 1 + 1 - 1 = q - 1 := by omega
            rw [hq', Nat.cast_sub (by omega : 1 ≤ q)]
            push_cast
            ring
    -- the prime-power part
    have hwQ : ∀ n : ℕ, wQ n
        = if IsPrimePow n ∧ ¬Nat.Prime n then Real.log (n.minFac : ℝ) else 0 := by
      intro n
      dsimp [wQ, wL, wP]
      rw [ArithmeticFunction.vonMangoldt_apply]
      by_cases hp : Nat.Prime n
      · have hpp : IsPrimePow n := hp.prime.isPrimePow
        simp [hp, hpp]
      · by_cases hpp : IsPrimePow n
        · simp [hp, hpp]
        · simp [hp, hpp]
    have hwQ0 : ∀ n : ℕ, 0 ≤ wQ n := by
      intro n
      rw [hwQ n]
      split_ifs with h
      · obtain ⟨p, k, hp, hk, hnk⟩ := h.1
        have hpN : Nat.Prime p := Nat.prime_iff.mpr hp
        have hn1 : n ≠ 1 := by
          rw [← hnk]
          exact (Nat.one_lt_pow hk.ne' hpN.one_lt).ne'
        have h2 : 1 ≤ n.minFac := (Nat.minFac_prime hn1).pos
        exact Real.log_nonneg (by exact_mod_cast h2)
      · exact le_rfl
    have hPsum : (∑ n ∈ Finset.range N, wQ n)
        ≤ 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
      have h1 : (∑ n ∈ Finset.range N, wQ n)
          = ∑ n ∈ Finset.range N,
            (if IsPrimePow n ∧ ¬Nat.Prime n then Real.log (n.minFac : ℝ) else 0) :=
        Finset.sum_congr rfl fun n _ => hwQ n
      rw [h1]
      exact primePow_sum_le N hN1
    have hEQ : Ew wQ ≤ 4 * ((x3 : ℝ) * L ^ (2 : ℕ)) := by
      have h1 : ∀ r : ℕ, ‖A wQ r‖ ≤ ∑ n ∈ Finset.range N with n % q = r, wQ n := by
        intro r
        calc ‖A wQ r‖
            ≤ ∑ n ∈ Finset.range N with n % q = r,
              ‖((wQ n : ℂ) * Complex.exp (((c * (n : ℝ) : ℝ) : ℂ) * Complex.I))‖ :=
              norm_sum_le _ _
          _ = ∑ n ∈ Finset.range N with n % q = r, wQ n := by
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hwQ0 n),
                Complex.norm_exp_ofReal_mul_I, mul_one]
      have h2 : Ew wQ
          ≤ ∑ r ∈ Finset.range q, (∑ n ∈ Finset.range N with n % q = r, wQ n) ^ (2 : ℕ) := by
        refine Finset.sum_le_sum fun r _ => ?_
        exact pow_le_pow_left₀ (norm_nonneg _) (h1 r) 2
      have h3 : (∑ r ∈ Finset.range q, (∑ n ∈ Finset.range N with n % q = r, wQ n) ^ (2 : ℕ))
          ≤ (∑ n ∈ Finset.range N, wQ n) ^ (2 : ℕ) := by
        have hX : (∑ r ∈ Finset.range q, ∑ n ∈ Finset.range N with n % q = r, wQ n)
            = ∑ n ∈ Finset.range N, wQ n := (sum_residue_split wQ N q hqpos).symm
        rw [← hX]
        exact Finset.sum_sq_le_sq_sum_of_nonneg (fun r _ => Finset.sum_nonneg fun n _ => hwQ0 n)
      have hlogN : Real.log (N : ℝ) ≤ L :=
        Real.log_le_log (by exact_mod_cast hN1) (by exact_mod_cast hN3)
      have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
      calc Ew wQ ≤ (∑ n ∈ Finset.range N, wQ n) ^ (2 : ℕ) := le_trans h2 h3
        _ ≤ (2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) ^ (2 : ℕ) :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun n _ => hwQ0 n) hPsum 2
        _ = 4 * (N : ℝ) * (Real.log (N : ℝ)) ^ (2 : ℕ) := by
            have hs : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (by positivity)
            rw [show (2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) ^ (2 : ℕ)
              = 4 * (Real.sqrt (N : ℝ) ^ 2) * (Real.log (N : ℝ)) ^ (2 : ℕ) by ring, hs]
        _ ≤ 4 * ((x3 : ℝ) * L ^ (2 : ℕ)) := by
            have hm : (N : ℝ) * (Real.log (N : ℝ)) ^ (2 : ℕ) ≤ (x3 : ℝ) * L ^ (2 : ℕ) :=
              mul_le_mul (by exact_mod_cast hN3) (pow_le_pow_left₀ hlogN0 hlogN 2)
                (sq_nonneg _) (by positivity)
            linarith
    -- final assembly
    have hfinal : 2 * (∑ n ∈ Finset.range N, (wP n) ^ (2 : ℕ))
        + 4 * (∑ d ∈ Finset.Icc 1 (q - 1), cosd d * Cw wP d) + 2 * Ew wQ
        ≤ 14 * (x3 : ℝ) * (q : ℝ) * L ^ (2 : ℕ) := by
      have hx3L : 0 ≤ (x3 : ℝ) * L ^ (2 : ℕ) := mul_nonneg (Nat.cast_nonneg x3) (sq_nonneg L)
      calc 2 * (∑ n ∈ Finset.range N, (wP n) ^ (2 : ℕ))
            + 4 * (∑ d ∈ Finset.Icc 1 (q - 1), cosd d * Cw wP d) + 2 * Ew wQ
          ≤ 2 * ((x3 : ℝ) * L ^ (2 : ℕ)) + 4 * (((q : ℝ) - 1) * ((x3 : ℝ) * L ^ (2 : ℕ)))
              + 2 * (4 * ((x3 : ℝ) * L ^ (2 : ℕ))) := by linarith [hDP, hsmall, hEQ]
        _ = (4 * (q : ℝ) + 6) * ((x3 : ℝ) * L ^ (2 : ℕ)) := by ring
        _ ≤ 14 * (q : ℝ) * ((x3 : ℝ) * L ^ (2 : ℕ)) :=
            mul_le_mul_of_nonneg_right (by linarith) hx3L
        _ = 14 * (x3 : ℝ) * (q : ℝ) * L ^ (2 : ℕ) := by ring
    simp only [x2, x11]
    calc ‖x1 N ((a : ℝ) / ((q ^ (2 : ℕ) : ℕ) : ℝ))‖ ^ (2 : ℕ)
        ≤ (q : ℝ) * Ew wL := hcs
      _ ≤ (q : ℝ) * (2 * Ew wP + 2 * Ew wQ) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ = (q : ℝ) * (2 * (∑ n ∈ Finset.range N, (wP n) ^ (2 : ℕ))
            + 4 * (∑ d ∈ Finset.Icc 1 (q - 1), cosd d * Cw wP d)
            + 4 * (∑ d ∈ Finset.Icc q K, cosd d * Cw wP d) + 2 * Ew wQ) := by
          rw [hEP, hsplit]
          ring
      _ ≤ (q : ℝ) * (4 * (∑ d ∈ Finset.Icc q K, cosd d * Cw wP d)
            + 14 * (x3 : ℝ) * (q : ℝ) * L ^ (2 : ℕ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [hfinal]
      _ = (q : ℝ) * ((4 : ℝ) * (∑ d ∈ Finset.Icc q K,
            Cw wP d * Real.cos ((2 : ℝ) * Real.pi * (((a.natAbs % q : ℕ) : ℝ) * (d : ℝ) / (q : ℝ))))
            + 14 * (x3 : ℝ) * (q : ℝ) * L ^ (2 : ℕ)) := by
          rw [hS]
