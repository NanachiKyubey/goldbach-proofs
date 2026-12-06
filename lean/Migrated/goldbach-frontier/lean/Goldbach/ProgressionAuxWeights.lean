import Goldbach.ModelCount
import Goldbach.ProgressionAuxReduction

namespace Goldbach.Progression

open Finset
open scoped Classical

noncomputable abbrev muR (n : ℕ) : ℝ := ((ArithmeticFunction.moebius n : ℤ) : ℝ)

noncomputable def rowScale (d : ℕ) : ℝ := (d : ℝ) / d.totient

lemma abs_muR_le_one (n : ℕ) : |muR n| ≤ 1 := by
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

lemma rowScale_nonneg (d : ℕ) : 0 ≤ rowScale d := by unfold rowScale; positivity

/-- The ratio between the modulus and its totient depends only on its radical. -/
lemma rowScale_le (d : ℕ) (hd : 0 < d) : rowScale d ≤ 3 * (1 + Real.log d) := by
  let r : ℕ := UniqueFactorizationMonoid.radical d
  have hr := Nat.radical_pos d
  have hrd : r ≤ d := (Nat.radical_le_self_iff).mpr hd.ne'
  have hr' : Squarefree r := UniqueFactorizationMonoid.squarefree_radical
  have hprod : d.totient * r = d * r.totient := by
    rw [ModelCount.totient_eq_prod_of_squarefree r hr', Nat.primeFactors_radical]
    have h := Nat.totient_mul_prod_primeFactors d
    rwa [← Nat.radical_eq_prod_primeFactors] at h
  have hrφ : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr hr
  have hdφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hratio : rowScale d = rowScale r := by
    unfold rowScale
    rw [div_eq_div_iff hdφ.ne' hrφ.ne']
    exact_mod_cast hprod.symm.trans (Nat.mul_comm _ _)
  have hpart : ∑ a ∈ r.divisors, ((a.totient : ℝ))⁻¹ ≤ selbergG r := by
    unfold selbergG
    refine (sum_le_sum (s := r.divisors) (fun j hj => ?_)).trans
      (sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => by positivity))
    · have hsq := Squarefree.squarefree_of_dvd (Nat.mem_divisors.mp hj).1 hr'
      have hμ : (muR j) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
      change _ ≤ (muR j) ^ 2 / _
      rw [hμ, one_div]
    · intro j hj
      obtain ⟨hjd, _⟩ := Nat.mem_divisors.mp hj
      exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hjd hr, Nat.le_of_dvd hr hjd⟩
  rw [hratio, rowScale, ← ModelCount.sum_inv_totient_divisors r hr']
  have hl := Real.log_le_log (Nat.cast_pos.mpr hr) (Nat.cast_le.mpr hrd)
  linarith [hpart.trans (ModelCount.selbergG_le r hr)]

def modelDivisors (R d : ℕ) : Finset ℕ :=
  (Icc 1 R).filter (fun r => r.Coprime d)

lemma mem_modelDivisors {R d r : ℕ} :
    r ∈ modelDivisors R d ↔ 1 ≤ r ∧ r ≤ R ∧ r.Coprime d := by
  simp only [modelDivisors, mem_filter, mem_Icc, and_assoc]

noncomputable def progressionWeight (R d l : ℕ) : ℝ :=
  (l : ℝ) * ∑ r ∈ (modelDivisors R d).filter (fun r => l ∣ r),
    muR r / (r.totient : ℝ) * muR (r / l)

noncomputable def progressionModel (R d x : ℕ) : ℝ :=
  ∑ l ∈ (modelDivisors R d).filter (fun l => l ∣ x), progressionWeight R d l

/-- Von Mangoldt's model on the physical integers, normalized for a fixed step. -/
noncomputable def rowModel (R d x : ℕ) : ℝ :=
  if x.Coprime d then rowScale d * progressionModel R d x else 0

noncomputable def weightMass (R d : ℕ) : ℝ :=
  ∑ l ∈ modelDivisors R d, |progressionWeight R d l|

lemma weightMass_nonneg (R d : ℕ) : 0 ≤ weightMass R d :=
  sum_nonneg fun _ _ => abs_nonneg _

/-- Möbius inversion on the moduli coprime to the step. -/
theorem progression_weight_key (R d q : ℕ) (hq : 0 < q) :
    ∑ l ∈ (modelDivisors R d).filter (fun l => q ∣ l),
      progressionWeight R d l / (l : ℝ) =
      if q ∈ modelDivisors R d then muR q / (q.totient : ℝ) else 0 := by
  let D := modelDivisors R d
  let a := fun r => muR r / (r.totient : ℝ)
  have hl (l : ℕ) (hl : l ∈ D) :
      (if q ∣ l then progressionWeight R d l / (l : ℝ) else 0) =
        ∑ r ∈ D, if q ∣ l ∧ l ∣ r then a r * muR (r / l) else 0 := by
    by_cases hql : q ∣ l
    · rw [if_pos hql, progressionWeight,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by
          have := (mem_modelDivisors.mp hl).1
          omega)).ne'),
        sum_filter]
      simp only [hql, true_and]
      rfl
    · rw [if_neg hql]
      simp [hql]
  have hr (r : ℕ) (hr : r ∈ D) :
      (∑ l ∈ D, if q ∣ l ∧ l ∣ r then a r * muR (r / l) else 0) =
        if r = q then a q else 0 := by
    have hset : D.filter (fun l => q ∣ l ∧ l ∣ r) =
        (Icc 1 R).filter (fun l => q ∣ l ∧ l ∣ r) := by
      ext l
      simp only [D, mem_modelDivisors, mem_filter, mem_Icc]
      constructor
      · tauto
      · rintro ⟨⟨hl, hlR⟩, hq', hdiv⟩
        exact ⟨⟨hl, hlR, Nat.Coprime.coprime_dvd_left hdiv (mem_modelDivisors.mp hr).2.2⟩,
          hq', hdiv⟩
    rw [← sum_filter, ← mul_sum, hset, ModelCount.inner_moebius_sum R q r hq
      (mem_Icc.mpr ⟨(mem_modelDivisors.mp hr).1, (mem_modelDivisors.mp hr).2.1⟩)]
    split_ifs with h
    · subst r
      simp
    · simp
  change (∑ l ∈ D.filter (fun l => q ∣ l), progressionWeight R d l / (l : ℝ)) =
    if q ∈ D then a q else 0
  rw [sum_filter, sum_congr rfl hl, sum_comm, sum_congr rfl hr, sum_ite_eq']

private lemma sum_divisors_le (r : ℕ) (hr : 0 < r) :
    ∑ l ∈ r.divisors, (l : ℝ) ≤ (r : ℝ) * (1 + Real.log r) := by
  have he (l : ℕ) (hl : l ∈ r.divisors) : (l : ℝ) = (r : ℝ) * ((r / l : ℕ) : ℝ)⁻¹ := by
    have hd := (Nat.mem_divisors.mp hl).1
    have hmul : (l : ℝ) * ((r / l : ℕ) : ℝ) = (r : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hd
    have hpos : 0 < r / l := Nat.div_pos (Nat.le_of_dvd hr hd) (Nat.pos_of_dvd_of_pos hd hr)
    rw [← hmul, mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne'), mul_one]
  rw [sum_congr rfl he, ← mul_sum, Nat.sum_div_divisors r (fun l => ((l : ℝ))⁻¹)]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)).trans
    (ModelCount.harm_le r)) (Nat.cast_nonneg _)
  intro l hl
  have hd := (Nat.mem_divisors.mp hl).1
  exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hr, Nat.le_of_dvd hr hd⟩

/-- The total variation of the divisor weights has size at most
`3 R (1 + log R)^2`, uniformly in the step. -/
theorem weight_mass_le (R d : ℕ) :
    weightMass R d ≤ 3 * (R : ℝ) * (1 + Real.log R) ^ 2 := by
  let D := modelDivisors R d
  let f := fun l r : ℕ => (l : ℝ) / (r.totient : ℝ)
  have hw (l : ℕ) (_hl : l ∈ D) :
      |progressionWeight R d l| ≤ ∑ r ∈ D, if l ∣ r then f l r else 0 := by
    simp only [f, div_eq_mul_inv]
    rw [progressionWeight, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), ← sum_filter, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_))
      (Nat.cast_nonneg _)
    have ht : 0 ≤ (r.totient : ℝ) := Nat.cast_nonneg _
    simp only [abs_mul, abs_div, abs_of_nonneg ht]
    have h₁ := div_le_div_of_nonneg_right (abs_muR_le_one r) ht
    calc
      _ ≤ (1 / (r.totient : ℝ)) * 1 :=
        mul_le_mul h₁ (abs_muR_le_one (r / l)) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hinner (r : ℕ) (hr : r ∈ D) :
      (∑ l ∈ D, if l ∣ r then f l r else 0) ≤ 3 * (1 + Real.log R) ^ 2 := by
    have hr0 : 0 < r := (mem_modelDivisors.mp hr).1
    rw [← sum_filter]
    have hsubset : D.filter (fun l => l ∣ r) ⊆ r.divisors :=
      fun l hl => Nat.mem_divisors.mpr ⟨(mem_filter.mp hl).2, hr0.ne'⟩
    have hlog : 1 + Real.log r ≤ 1 + Real.log R :=
      add_le_add_right (Real.log_le_log (Nat.cast_pos.mpr hr0)
        (Nat.cast_le.mpr (mem_modelDivisors.mp hr).2.1)) _
    have hlog0 : 0 ≤ 1 + Real.log r := by linarith [Real.log_natCast_nonneg r]
    calc
      _ ≤ ∑ l ∈ r.divisors, f l r := sum_le_sum_of_subset_of_nonneg hsubset (by
        intro i _ _
        dsimp [f]
        positivity)
      _ = (∑ l ∈ r.divisors, (l : ℝ)) / (r.totient : ℝ) := by dsimp [f]; rw [sum_div]
      _ ≤ ((r : ℝ) * (1 + Real.log r)) / (r.totient : ℝ) :=
        div_le_div_of_nonneg_right (sum_divisors_le r hr0) (Nat.cast_nonneg _)
      _ = rowScale r * (1 + Real.log r) := by unfold rowScale; ring
      _ ≤ (3 * (1 + Real.log R)) * (1 + Real.log R) := mul_le_mul
        ((rowScale_le r hr0).trans (mul_le_mul_of_nonneg_left hlog (by norm_num))) hlog hlog0
        (by linarith [Real.log_natCast_nonneg R])
      _ = _ := by ring
  have hcard : D.card ≤ R := by
    refine (card_le_card (filter_subset _ _)).trans ?_
    simp
  calc
    weightMass R d ≤ ∑ l ∈ D, ∑ r ∈ D, if l ∣ r then f l r else 0 := sum_le_sum hw
    _ = ∑ r ∈ D, ∑ l ∈ D, if l ∣ r then f l r else 0 := sum_comm
    _ ≤ ∑ _r ∈ D, 3 * (1 + Real.log R) ^ 2 := sum_le_sum hinner
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      calc
        _ ≤ (R : ℝ) * (3 * (1 + Real.log R) ^ 2) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
        _ = _ := by ring

lemma weight_mass_coarse (R d : ℕ) (hR : 1 ≤ R) : weightMass R d ≤ 12 * (R : ℝ) ^ 2 := by
  have hlog : 1 + Real.log R ≤ 2 * Real.sqrt R := by
    have hR0 : (0 : ℝ) < R := Nat.cast_pos.mpr hR
    have hr := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (R : ℝ) by positivity)
    have he : Real.log (R : ℝ) = 2 * Real.log (Real.sqrt R) := by
      rw [Real.log_sqrt (Nat.cast_nonneg _)]
      ring
    linarith
  refine (weight_mass_le R d).trans ?_
  have hs := pow_le_pow_left₀ (show 0 ≤ 1 + Real.log (R : ℝ) by
    linarith [Real.log_natCast_nonneg R]) hlog 2
  have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ 3 * (R : ℝ) by positivity)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hm
  linarith

end Goldbach.Progression
