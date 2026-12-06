import Goldbach.ModelCountAux2
import Goldbach.ModelCountAux3

/-!
# Goldbach.ModelCount, part 4: the truncated singular series is at least 1

For even `n ≥ 1` and `Q0 ≥ 2`,
`𝔖_{Q0}(n) = ∑_{q ≤ Q0} (μ(q)/φ(q))² c_q(n) ≥ 1`.

Only squarefree `q` contribute.  Writing `q = d·r` with `d = gcd(q, n)` one has
`c_q(n) = φ(d) μ(r)`, hence
`𝔖_{Q0}(n) = ∑_{d ∣ n, d ≤ Q0, d squarefree} (1/φ(d)) · A(Q0/d)` with
`A(y) = ∑_{r ≤ y, r squarefree, gcd(r,n)=1} μ(r)/φ(r)² ≥ 2 - ∑_{r odd squarefree} 1/φ(r)² ≥ 1/2`,
and the terms `d = 1`, `d = 2` already give `1`.
-/

namespace Goldbach.ModelCount

open Finset

/-- Ramanujan sum at a squarefree modulus `d·r` with `gcd(d·r, n) = d`:
`c_{dr}(n) = φ(d) μ(r)`. -/
lemma ram_mul (d r n : ℕ) (hsq : Squarefree (d * r)) (hgcd : Nat.gcd (d * r) n = d) :
    ram (d * r) n = (Nat.totient d : ℝ) * ((ArithmeticFunction.moebius r : ℤ) : ℝ) := by
  have hcop : Nat.Coprime d r := Nat.coprime_of_squarefree_mul hsq
  have hq0 : d * r ≠ 0 := hsq.ne_zero
  have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h => hq0 (by rw [h, zero_mul]))
  unfold ram
  rw [Nat.sum_divisorsAntidiagonal'
    (fun a b => ((ArithmeticFunction.moebius a : ℤ) : ℝ) * (if b ∣ n then (b : ℝ) else 0))]
  have hfilter : (d * r).divisors.filter (fun e => e ∣ n) = d.divisors := by
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      have h3 := Nat.dvd_gcd h1 h2
      rw [hgcd] at h3
      exact ⟨h3, hd0.ne'⟩
    · rintro ⟨h1, _⟩
      have h2 : e ∣ Nat.gcd (d * r) n := by rw [hgcd]; exact h1
      exact ⟨⟨h1.trans (dvd_mul_right d r), hq0⟩, h2.trans (Nat.gcd_dvd_right _ _)⟩
  have hterm : ∀ e ∈ (d * r).divisors,
      ((ArithmeticFunction.moebius (d * r / e) : ℤ) : ℝ) * (if e ∣ n then (e : ℝ) else 0)
        = if e ∣ n then ((ArithmeticFunction.moebius (d * r / e) : ℤ) : ℝ) * (e : ℝ)
            else 0 := by
    intro e _
    by_cases h : e ∣ n
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, hfilter]
  have hterm2 : ∀ e ∈ d.divisors,
      ((ArithmeticFunction.moebius (d * r / e) : ℤ) : ℝ) * (e : ℝ)
        = ((ArithmeticFunction.moebius r : ℤ) : ℝ) *
            (((ArithmeticFunction.moebius (d / e) : ℤ) : ℝ) * (e : ℝ)) := by
    intro e he
    have hed : e ∣ d := (Nat.mem_divisors.mp he).1
    have h1 : d * r / e = r * (d / e) := by
      rw [mul_comm d r]
      exact Nat.mul_div_assoc r hed
    have h2 : Nat.Coprime r (d / e) :=
      (Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hed) hcop).symm
    rw [h1, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h2]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm2, ← Finset.mul_sum]
  have h3 : ∑ e ∈ d.divisors, ((ArithmeticFunction.moebius (d / e) : ℤ) : ℝ) * (e : ℝ)
      = (Nat.totient d : ℝ) := by
    rw [← totient_moebius d hd0, Nat.sum_divisorsAntidiagonal'
      (fun a b => ((ArithmeticFunction.moebius a : ℤ) : ℝ) * (b : ℝ))]
  rw [h3, mul_comm]

/-- The summand of the singular series at a squarefree modulus `d·r`, `gcd(d·r, n) = d`. -/
lemma term_mul (d r n : ℕ) (hsq : Squarefree (d * r)) (hgcd : Nat.gcd (d * r) n = d) :
    (((ArithmeticFunction.moebius (d * r) : ℤ) : ℝ) / (Nat.totient (d * r) : ℝ)) ^ 2
        * ram (d * r) n
      = ((Nat.totient d : ℝ))⁻¹ *
          (((ArithmeticFunction.moebius r : ℤ) : ℝ) * (((Nat.totient r : ℝ)) ^ 2)⁻¹) := by
  have hcop : Nat.Coprime d r := Nat.coprime_of_squarefree_mul hsq
  have hq0 : d * r ≠ 0 := hsq.ne_zero
  have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h => hq0 (by rw [h, zero_mul]))
  have hr0 : 0 < r := Nat.pos_of_ne_zero (fun h => hq0 (by rw [h, mul_zero]))
  have hφd : (Nat.totient d : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd0).ne'
  have hφr : (Nat.totient r : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hr0).ne'
  have hμ : (((ArithmeticFunction.moebius (d * r) : ℤ) : ℝ)) ^ 2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
  rw [ram_mul d r n hsq hgcd, Nat.totient_mul hcop, div_pow, hμ, Nat.cast_mul]
  field_simp

lemma mul_mem_facts (n d r : ℕ) (hdn : d ∣ n) (hd : Squarefree d) (hr : Squarefree r)
    (hrn : Nat.Coprime r n) :
    Squarefree (d * r) ∧ Nat.gcd (d * r) n = d :=
  ⟨Nat.squarefree_mul_iff.mpr ⟨(Nat.Coprime.coprime_dvd_right hdn hrn).symm, hd, hr⟩,
    (Nat.Coprime.gcd_mul_right_cancel d hrn).trans (Nat.gcd_eq_left hdn)⟩

/-- Regrouping of the squarefree moduli as `q = d·r` with `d = gcd(q, n)`. -/
lemma sum_sqfree_regroup (Q0 n : ℕ) (hn1 : 1 ≤ n) :
    ∑ q ∈ (Icc 1 Q0).filter (fun q => Squarefree q),
        (((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) ^ 2 * ram q n
      = ∑ d ∈ (Icc 1 Q0).filter (fun d => d ∣ n ∧ Squarefree d),
          ((Nat.totient d : ℝ))⁻¹ *
            ∑ r ∈ (Icc 1 (Q0 / d)).filter (fun r => Squarefree r ∧ Nat.Coprime r n),
              ((ArithmeticFunction.moebius r : ℤ) : ℝ) * (((Nat.totient r : ℝ)) ^ 2)⁻¹ := by
  have hRHS : ∑ d ∈ (Icc 1 Q0).filter (fun d => d ∣ n ∧ Squarefree d),
          ((Nat.totient d : ℝ))⁻¹ *
            ∑ r ∈ (Icc 1 (Q0 / d)).filter (fun r => Squarefree r ∧ Nat.Coprime r n),
              ((ArithmeticFunction.moebius r : ℤ) : ℝ) * (((Nat.totient r : ℝ)) ^ 2)⁻¹
      = ∑ x ∈ ((Icc 1 Q0).filter (fun d => d ∣ n ∧ Squarefree d)).sigma
            (fun d => (Icc 1 (Q0 / d)).filter (fun r => Squarefree r ∧ Nat.Coprime r n)),
          ((Nat.totient x.1 : ℝ))⁻¹ *
            (((ArithmeticFunction.moebius x.2 : ℤ) : ℝ) * (((Nat.totient x.2 : ℝ)) ^ 2)⁻¹) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_sigma' _ _ (fun d r => ((Nat.totient d : ℝ))⁻¹ *
      (((ArithmeticFunction.moebius r : ℤ) : ℝ) * (((Nat.totient r : ℝ)) ^ 2)⁻¹))
  rw [hRHS]
  refine Finset.sum_nbij' (fun q => (⟨Nat.gcd q n, q / Nat.gcd q n⟩ : (_ : ℕ) × ℕ))
    (fun x => x.1 * x.2) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hqI := Finset.mem_Icc.mp hq'.1
    have hsq : Squarefree q := hq'.2
    have hg0 : 0 < Nat.gcd q n := Nat.gcd_pos_of_pos_left n hqI.1
    have hgle : Nat.gcd q n ≤ q := Nat.gcd_le_left n hqI.1
    have h1 : Nat.gcd q n ∈ (Icc 1 Q0).filter (fun d => d ∣ n ∧ Squarefree d) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hg0, hgle.trans hqI.2⟩,
        Nat.gcd_dvd_right q n, Squarefree.squarefree_of_dvd (Nat.gcd_dvd_left q n) hsq⟩
    have h2 : q / Nat.gcd q n ∈ (Icc 1 (Q0 / Nat.gcd q n)).filter
        (fun r => Squarefree r ∧ Nat.Coprime r n) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨Nat.div_pos hgle hg0, Nat.div_le_div_right hqI.2⟩,
        Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q n)) hsq,
        Nat.coprime_div_gcd_of_squarefree hsq (by omega)⟩
    exact Finset.mem_sigma.mpr ⟨h1, h2⟩
  · rintro ⟨d, r⟩ hx
    obtain ⟨hxd, hxr⟩ := Finset.mem_sigma.mp hx
    have hd : d ∈ (Icc 1 Q0).filter (fun d => d ∣ n ∧ Squarefree d) := hxd
    have hr : r ∈ (Icc 1 (Q0 / d)).filter (fun r => Squarefree r ∧ Nat.Coprime r n) := hxr
    have hd' := Finset.mem_filter.mp hd
    have hr' := Finset.mem_filter.mp hr
    have hdI := Finset.mem_Icc.mp hd'.1
    have hrI := Finset.mem_Icc.mp hr'.1
    have hfacts := mul_mem_facts n d r hd'.2.1 hd'.2.2 hr'.2.1 hr'.2.2
    show d * r ∈ (Icc 1 Q0).filter (fun q => Squarefree q)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hdI.1 hrI.1,
      (Nat.mul_le_mul_left d hrI.2).trans (Nat.mul_div_le Q0 d)⟩, hfacts.1⟩
  · intro q _
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left q n)
  · rintro ⟨d, r⟩ hx
    obtain ⟨hxd, hxr⟩ := Finset.mem_sigma.mp hx
    have hd : d ∈ (Icc 1 Q0).filter (fun d => d ∣ n ∧ Squarefree d) := hxd
    have hr : r ∈ (Icc 1 (Q0 / d)).filter (fun r => Squarefree r ∧ Nat.Coprime r n) := hxr
    have hd' := Finset.mem_filter.mp hd
    have hr' := Finset.mem_filter.mp hr
    have hd0 : 0 < d := (Finset.mem_Icc.mp hd'.1).1
    have hg : Nat.gcd (d * r) n = d := (mul_mem_facts n d r hd'.2.1 hd'.2.2 hr'.2.1 hr'.2.2).2
    show (⟨Nat.gcd (d * r) n, d * r / Nat.gcd (d * r) n⟩ : (_ : ℕ) × ℕ) = ⟨d, r⟩
    rw [hg, Nat.mul_div_cancel_left r hd0]
  · intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hsq : Squarefree q := hq'.2
    have hqdr : Nat.gcd q n * (q / Nat.gcd q n) = q :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left q n)
    have hsq' : Squarefree (Nat.gcd q n * (q / Nat.gcd q n)) := by rw [hqdr]; exact hsq
    have hg' : Nat.gcd (Nat.gcd q n * (q / Nat.gcd q n)) n = Nat.gcd q n := by rw [hqdr]
    have key := term_mul (Nat.gcd q n) (q / Nat.gcd q n) n hsq' hg'
    rw [hqdr] at key
    exact key

/-- `A(y) = ∑_{r ≤ y, r squarefree, gcd(r,n)=1} μ(r)/φ(r)² ≥ 1/2` for even `n`. -/
lemma inner_sum_ge_half (n y : ℕ) (hn : 2 ∣ n) (hy : 1 ≤ y) :
    (1 : ℝ) / 2 ≤ ∑ r ∈ (Icc 1 y).filter (fun r => Squarefree r ∧ Nat.Coprime r n),
      ((ArithmeticFunction.moebius r : ℤ) : ℝ) * (((Nat.totient r : ℝ)) ^ 2)⁻¹ := by
  have h1mem : 1 ∈ (Icc 1 y).filter (fun r => Squarefree r ∧ Nat.Coprime r n) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl 1, hy⟩, squarefree_one,
      Nat.coprime_one_left n⟩
  have hnn : ∀ r ∈ (Icc 1 y).filter (fun r => Squarefree r ∧ Nat.Coprime r n),
      0 ≤ (((ArithmeticFunction.moebius r : ℤ) : ℝ) + 1) * (((Nat.totient r : ℝ)) ^ 2)⁻¹ := by
    intro r _
    have hμ : (-1 : ℝ) ≤ ((ArithmeticFunction.moebius r : ℤ) : ℝ) := by
      have h' : (-1 : ℤ) ≤ ArithmeticFunction.moebius r :=
        (abs_le.mp (ArithmeticFunction.abs_moebius_le_one (n := r))).1
      exact_mod_cast h'
    have h2 : (0 : ℝ) ≤ (((Nat.totient r : ℝ)) ^ 2)⁻¹ := by positivity
    exact mul_nonneg (by linarith) h2
  have h1val : (((ArithmeticFunction.moebius 1 : ℤ) : ℝ) + 1) * (((Nat.totient 1 : ℝ)) ^ 2)⁻¹
      = 2 := by
    rw [ArithmeticFunction.moebius_apply_one, Nat.totient_one]
    norm_num
  have ha : (2 : ℝ) ≤ ∑ r ∈ (Icc 1 y).filter (fun r => Squarefree r ∧ Nat.Coprime r n),
      (((ArithmeticFunction.moebius r : ℤ) : ℝ) + 1) * (((Nat.totient r : ℝ)) ^ 2)⁻¹ :=
    le_of_eq_of_le h1val.symm (Finset.single_le_sum hnn h1mem)
  have hb : ∑ r ∈ (Icc 1 y).filter (fun r => Squarefree r ∧ Nat.Coprime r n),
      (((Nat.totient r : ℝ)) ^ 2)⁻¹ ≤ 3 / 2 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ => by positivity))
      (sum_inv_totient_sq_odd_le y)
    intro r hr
    have hr' := Finset.mem_filter.mp hr
    refine Finset.mem_filter.mpr ⟨hr'.1, hr'.2.1, ?_⟩
    intro h2
    have h3 : 2 ∣ Nat.gcd r n := Nat.dvd_gcd h2 hn
    rw [Nat.Coprime.gcd_eq_one hr'.2.2] at h3
    omega
  have hsplit : ∑ r ∈ (Icc 1 y).filter (fun r => Squarefree r ∧ Nat.Coprime r n),
        ((ArithmeticFunction.moebius r : ℤ) : ℝ) * (((Nat.totient r : ℝ)) ^ 2)⁻¹
      = ∑ r ∈ (Icc 1 y).filter (fun r => Squarefree r ∧ Nat.Coprime r n),
          (((ArithmeticFunction.moebius r : ℤ) : ℝ) + 1) * (((Nat.totient r : ℝ)) ^ 2)⁻¹
        - ∑ r ∈ (Icc 1 y).filter (fun r => Squarefree r ∧ Nat.Coprime r n),
          (((Nat.totient r : ℝ)) ^ 2)⁻¹ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  rw [hsplit]
  linarith

/-- The truncated singular series is at least `1` at even `n ≥ 1`, for every `Q0 ≥ 2`. -/
theorem singSeries_ge_one (Q0 n : ℕ) (hQ : 2 ≤ Q0) (hn1 : 1 ≤ n) (hn : 2 ∣ n) :
    (1 : ℝ) ≤ ∑ q ∈ Icc 1 Q0,
      (((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) ^ 2 * ram q n := by
  have hstep1 : ∑ q ∈ Icc 1 Q0,
        (((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) ^ 2 * ram q n
      = ∑ q ∈ (Icc 1 Q0).filter (fun q => Squarefree q),
          (((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) ^ 2 * ram q n := by
    refine (Finset.sum_filter_of_ne fun q _ hne => ?_).symm
    by_contra hsq
    apply hne
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp
  rw [hstep1, sum_sqfree_regroup Q0 n hn1]
  have hA : ∀ d ∈ (Icc 1 Q0).filter (fun d => d ∣ n ∧ Squarefree d),
      ((Nat.totient d : ℝ))⁻¹ * (1 / 2) ≤ ((Nat.totient d : ℝ))⁻¹ *
        ∑ r ∈ (Icc 1 (Q0 / d)).filter (fun r => Squarefree r ∧ Nat.Coprime r n),
          ((ArithmeticFunction.moebius r : ℤ) : ℝ) * (((Nat.totient r : ℝ)) ^ 2)⁻¹ := by
    intro d hd
    have hd' := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    have hy : 1 ≤ Q0 / d := Nat.div_pos hd'.2 hd'.1
    exact mul_le_mul_of_nonneg_left (inner_sum_ge_half n (Q0 / d) hn hy) (by positivity)
  have hsub : ({1, 2} : Finset ℕ) ⊆ (Icc 1 Q0).filter (fun d => d ∣ n ∧ Squarefree d) := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩, one_dvd n,
        squarefree_one⟩
    · have hd2 : d = 2 := Finset.mem_singleton.mp hd
      subst hd2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hQ⟩, hn,
        Nat.prime_two.squarefree⟩
  calc (1 : ℝ) = ∑ d ∈ ({1, 2} : Finset ℕ), ((Nat.totient d : ℝ))⁻¹ * (1 / 2) := by
        rw [Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2), Nat.totient_one, Nat.totient_two]
        norm_num
    _ ≤ ∑ d ∈ (Icc 1 Q0).filter (fun d => d ∣ n ∧ Squarefree d),
          ((Nat.totient d : ℝ))⁻¹ * (1 / 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)
    _ ≤ _ := Finset.sum_le_sum hA

end Goldbach.ModelCount
