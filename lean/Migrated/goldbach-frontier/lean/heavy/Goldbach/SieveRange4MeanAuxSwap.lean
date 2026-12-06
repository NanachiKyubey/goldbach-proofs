import Goldbach.SieveRange4MeanAuxCells

/-! Exchanging the interval sum with a divisor sum, and the rough cofactor counts. -/

namespace Goldbach.SieveRange4Mean

open Finset
open SieveRangeMean (phi_eq_one_iff)
open scoped Classical

noncomputable section

lemma phi_mul {z d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    srPhi z (d * m) = srPhi z d * srPhi z m := by
  have hdm : 0 < d * m := Nat.mul_pos hd hm
  have key : (0 < d * m ∧ ∀ q ∈ (d * m).primeFactors, z ≤ q) ↔
      (0 < d ∧ ∀ q ∈ d.primeFactors, z ≤ q) ∧ (0 < m ∧ ∀ q ∈ m.primeFactors, z ≤ q) := by
    rw [Nat.primeFactors_mul hd.ne' hm.ne', Finset.forall_mem_union]
    tauto
  unfold srPhi
  by_cases h1 : 0 < d ∧ ∀ q ∈ d.primeFactors, z ≤ q <;>
    by_cases h2 : 0 < m ∧ ∀ q ∈ m.primeFactors, z ≤ q
  · rw [if_pos (key.mpr ⟨h1, h2⟩), if_pos h1, if_pos h2, mul_one]
  · rw [if_neg (fun h => h2 (key.mp h).2), if_neg h2, mul_zero]
  · rw [if_neg (fun h => h1 (key.mp h).1), if_neg h1, zero_mul]
  · rw [if_neg (fun h => h1 (key.mp h).1), if_neg h1, zero_mul]

lemma phi_nonneg (z n : ℕ) : 0 ≤ srPhi z n := by
  unfold srPhi
  split_ifs <;> norm_num

lemma phi_le_one (z n : ℕ) : srPhi z n ≤ 1 := by
  unfold srPhi
  split_ifs <;> norm_num

lemma cofactor_interval (X q : ℕ) :
    sr2Interval (x X / (q : ℝ)) (1 / 4) (1 / 2) = Ioc (X / 4 / q) (X / 2 / q) := by
  have hfloor (d : ℕ) : ⌊(1 / (d : ℝ)) * (x X / (q : ℝ))⌋₊ = X / d / q := by
    rw [show (1 / (d : ℝ)) * (x X / (q : ℝ)) = (x X / (d : ℝ)) / (q : ℝ) by ring,
      Nat.floor_div_natCast, x, Nat.floor_div_eq_div]
  simpa only [sr2Interval, Nat.cast_ofNat] using congrArg₂ Ioc (hfloor 4) (hfloor 2)

/-- The rough cofactor count of a divisor. -/
def rc (X d : ℕ) : ℝ := sr2RoughCount X sr4Theta (x X / d) (1 / 4) (1 / 2)

lemma rc_nonneg (X d : ℕ) : 0 ≤ rc X d := by
  unfold rc sr2RoughCount
  exact sum_nonneg fun _ _ => phi_nonneg _ _

lemma rc_le (X d : ℕ) (hd : 0 < d) : rc X d ≤ x X / (4 * d) + 1 := by
  unfold rc sr2RoughCount
  rw [cofactor_interval]
  refine (sum_le_sum fun _ _ => phi_le_one _ _).trans ?_
  rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
  have h1 : ((X / 2 / d : ℕ) : ℝ) ≤ x X / (2 * d) := by
    rw [Nat.div_div_eq_div_mul]
    unfold x
    have := Nat.cast_div_le (m := X) (n := 2 * d) (α := ℝ)
    simpa using this
  have h2 : x X / (4 * d) - 1 ≤ ((X / 4 / d : ℕ) : ℝ) := by
    rw [Nat.div_div_eq_div_mul]
    unfold x
    have hd' : (0 : ℝ) < 4 * d := by positivity
    have := Nat.lt_div_mul_add (a := X) (b := 4 * d) (by positivity)
    rw [sub_le_iff_le_add, div_le_iff₀ hd']
    have : (X : ℝ) < ((X / (4 * d) : ℕ) : ℝ) * (4 * d) + 4 * d := by exact_mod_cast this
    linarith
  have hsub : ((X / 2 / d - X / 4 / d : ℕ) : ℝ) ≤ ((X / 2 / d : ℕ) : ℝ) - ((X / 4 / d : ℕ) : ℝ) := by
    have hle : X / 4 / d ≤ X / 2 / d := Nat.div_le_div_right (Nat.div_le_div_left (by norm_num) (by norm_num))
    rw [Nat.cast_sub hle]
  have hx : x X / (2 * d) = x X / (4 * d) + x X / (4 * d) := by
    field_simp
    ring
  linarith

/-- Multiples of `d` in `srI X`, with a weight depending on the multiple, against the
cofactor interval. -/
lemma sum_multiples_phi_weight (X d : ℕ) (hd : 0 < d) (w : ℕ → ℝ) :
    ∑ n ∈ (srI X).filter (d ∣ ·), srPhi (sr2Z X sr4Theta) n * w n =
      srPhi (sr2Z X sr4Theta) d *
        ∑ m ∈ Ioc (X / 4 / d) (X / 2 / d), srPhi (sr2Z X sr4Theta) m * w (d * m) := by
  rw [mul_sum]
  refine sum_nbij' (fun n => n / d) (fun k => d * k) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hnI, hdiv⟩ := mem_filter.mp hn
    apply (SieveRangePieces.mem_prod_I hd).mp
    rwa [Nat.mul_div_cancel' hdiv]
  · intro k hk
    exact mem_filter.mpr ⟨(SieveRangePieces.mem_prod_I hd).mpr hk, dvd_mul_right _ _⟩
  · exact fun n hn => Nat.mul_div_cancel' (mem_filter.mp hn).2
  · exact fun k _ => Nat.mul_div_cancel_left k hd
  · intro n hn
    obtain ⟨hnI, hdiv⟩ := mem_filter.mp hn
    have hn0 : 0 < n := by
      have := (mem_Ioc.mp hnI).1
      omega
    have hq0 : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn0 hdiv) hd
    conv_lhs => rw [← Nat.mul_div_cancel' hdiv]
    rw [phi_mul hd hq0]
    ring

lemma sum_multiples_phi (X d : ℕ) (hd : 0 < d) :
    ∑ n ∈ (srI X).filter (d ∣ ·), srPhi (sr2Z X sr4Theta) n =
      srPhi (sr2Z X sr4Theta) d * rc X d := by
  have h := sum_multiples_phi_weight X d hd (fun _ => 1)
  simp only [mul_one] at h
  rw [h, rc, sr2RoughCount, cofactor_interval]

/-- The divisor swap: an interval sum of rough weights against a divisor sum. -/
lemma divisor_swap (X : ℕ) (Q : ℕ → Prop) [DecidablePred Q] (F : ℕ → ℝ) :
    ∑ n ∈ srI X, srPhi (sr2Z X sr4Theta) n * ∑ d ∈ n.divisors.filter Q, F d =
      ∑ d ∈ (Icc 1 (X / 2)).filter Q, F d * (srPhi (sr2Z X sr4Theta) d * rc X d) := by
  simp_rw [mul_sum]
  rw [sum_comm' (t' := (Icc 1 (X / 2)).filter Q) (s' := fun d => (srI X).filter (d ∣ ·))]
  · refine sum_congr rfl fun d hd => ?_
    have hd0 : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
    rw [← sum_multiples_phi X d hd0, mul_sum]
    exact sum_congr rfl fun n _ => by ring
  · intro n d
    simp only [mem_filter, Nat.mem_divisors, mem_Icc]
    constructor
    · rintro ⟨hn, ⟨hdn, hn0⟩, hQ⟩
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdn
      have hpos := Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn0)
      exact ⟨⟨hn, hdn⟩, ⟨hpos, hle.trans (mem_Ioc.mp hn).2⟩, hQ⟩
    · rintro ⟨⟨hn, hdn⟩, -, hQ⟩
      have hn0 : n ≠ 0 := by
        have := (mem_Ioc.mp hn).1
        omega
      exact ⟨hn, ⟨hdn, hn0⟩, hQ⟩

/-- The eligible rough cofactor count of a divisor `d`: the rough cofactors `m` of the interval
with `d ^ 1001 ≤ (d m) ^ 572`, i.e. `d ≤ (d m) ^ (572 / 1001)`. -/
def rcE (X d : ℕ) : ℝ :=
  ∑ m ∈ Ioc (X / 4 / d) (X / 2 / d),
    srPhi (sr2Z X sr4Theta) m * (if d ^ 1001 ≤ (d * m) ^ 572 then 1 else 0)

lemma rcE_nonneg (X d : ℕ) : 0 ≤ rcE X d := by
  unfold rcE
  refine sum_nonneg fun m _ => mul_nonneg (phi_nonneg _ _) ?_
  split_ifs <;> norm_num

lemma rcE_le_rc (X d : ℕ) : rcE X d ≤ rc X d := by
  unfold rcE rc sr2RoughCount
  rw [cofactor_interval]
  refine sum_le_sum fun m _ => ?_
  split_ifs
  · rw [mul_one]
  · rw [mul_zero]
    exact phi_nonneg _ _

/-- The divisor swap with the eligibility `d ^ 1001 ≤ n ^ 572` of the divisor in the multiple. -/
lemma divisor_swap_elig (X : ℕ) (Q : ℕ → Prop) [DecidablePred Q] (F : ℕ → ℝ) :
    ∑ n ∈ srI X, srPhi (sr2Z X sr4Theta) n *
        ∑ d ∈ n.divisors.filter (fun d => Q d ∧ d ^ 1001 ≤ n ^ 572), F d =
      ∑ d ∈ (Icc 1 (X / 2)).filter Q, F d * (srPhi (sr2Z X sr4Theta) d * rcE X d) := by
  simp_rw [mul_sum]
  rw [sum_comm' (t' := (Icc 1 (X / 2)).filter Q)
    (s' := fun d => ((srI X).filter (d ∣ ·)).filter (fun n => d ^ 1001 ≤ n ^ 572))]
  · refine sum_congr rfl fun d hd => ?_
    have hd0 : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
    have h := sum_multiples_phi_weight X d hd0 (fun n => if d ^ 1001 ≤ n ^ 572 then 1 else 0)
    have h' : srPhi (sr2Z X sr4Theta) d * rcE X d =
        ∑ n ∈ (srI X).filter (d ∣ ·),
          srPhi (sr2Z X sr4Theta) n * (if d ^ 1001 ≤ n ^ 572 then 1 else 0) := by
      rw [h, rcE]
    rw [h', mul_sum, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    split_ifs <;> ring
  · intro n d
    simp only [mem_filter, Nat.mem_divisors, mem_Icc]
    constructor
    · rintro ⟨hn, ⟨hdn, hn0⟩, hQ, hel⟩
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdn
      have hpos := Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn0)
      exact ⟨⟨⟨hn, hdn⟩, hel⟩, ⟨hpos, hle.trans (mem_Ioc.mp hn).2⟩, hQ⟩
    · rintro ⟨⟨⟨hn, hdn⟩, hel⟩, -, hQ⟩
      have hn0 : n ≠ 0 := by
        have := (mem_Ioc.mp hn).1
        omega
      exact ⟨hn, ⟨hdn, hn0⟩, hQ, hel⟩

end
end Goldbach.SieveRange4Mean
