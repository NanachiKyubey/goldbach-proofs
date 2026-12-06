import Goldbach.DoubleSieve5TypeI2ShellRetainedMoments

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset DS5Plan
open scoped Classical

noncomputable section

def shellDivisorTuples (q : ℕ) : Finset ShellDivisorTuple :=
  (divisorTriples q ×ˢ (q.divisors ×ˢ q.divisors)).filter fun i =>
    i.2.1 ∣ q / i.1.2.1 ∧ i.2.2 ∣ q / i.1.2.2

def shellMultiples (i : ShellDivisorTuple) : DivisorTriple :=
  (i.1.1, i.1.2.1 * i.2.1, i.1.2.2 * i.2.2)

def shellShortMask (q : ℕ) (i : ShellDivisorTuple) : DivisorTriple :=
  (q / i.1.1, 1, 1)

def shellMobius (i : ShellDivisorTuple) : ℂ := (srMu i.2.1 : ℂ) * (srMu i.2.2 : ℂ)

theorem shellMobius_norm_le (i : ShellDivisorTuple) : ‖shellMobius i‖ ≤ 1 := by
  unfold shellMobius
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (mul_le_mul (SieveRangePieces.abs_mu_le_one _) (SieveRangePieces.abs_mu_le_one _)
    (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem shellDivisorTuples_card (q : ℕ) :
    (shellDivisorTuples q).card ≤ q.divisors.card ^ 5 := by
  refine (Finset.card_filter_le _ _).trans_eq ?_
  rw [Finset.card_product, Finset.card_product, card_divisorTriples]
  ring

theorem smallDivisorTuples_eq_filter (X q : ℕ) (r : ℝ) :
    smallDivisorTuples X q r =
      (shellDivisorTuples q).filter fun i => (tripleProduct (shellMultiples i) : ℝ) < x X ^ r := by
  ext i
  simp only [smallDivisorTuples, shellDivisorTuples, Finset.mem_filter, tripleProduct,
    shellMultiples, Nat.cast_mul]
  have h : (i.1.1 : ℝ) * i.1.2.1 * i.1.2.2 * i.2.1 * i.2.2 =
      (i.1.1 : ℝ) * ((i.1.2.1 : ℝ) * i.2.1) * ((i.1.2.2 : ℝ) * i.2.2) := by ring
  rw [h]
  tauto

theorem shell_masks_dvd {q : ℕ} [NeZero q] {i : ShellDivisorTuple}
    (hi : i ∈ shellDivisorTuples q) :
    shellMultiples i ∈ divisorTriples q ∧ shellShortMask q i ∈ divisorTriples q := by
  obtain ⟨hp, ht₁, ht₂⟩ := Finset.mem_filter.mp hi
  obtain ⟨h₀, h₁, h₂⟩ := mem_divisorTriples.mp (Finset.mem_product.mp hp).1
  refine ⟨mem_divisorTriples.mpr ⟨h₀, ?_, ?_⟩, mem_divisorTriples.mpr ⟨?_, one_dvd q, one_dvd q⟩⟩
  · simpa [shellMultiples, mul_comm] using (Nat.dvd_div_iff_mul_dvd h₁).mp ht₁
  · simpa [shellMultiples, mul_comm] using (Nat.dvd_div_iff_mul_dvd h₂).mp ht₂
  · exact ⟨i.1.1, (Nat.div_mul_cancel h₀).symm⟩

private theorem sum_shellDivisorTuples {q : ℕ} [NeZero q] (F : ShellDivisorTuple → ℂ) :
    (∑ i ∈ shellDivisorTuples q, F i) =
      ∑ d ∈ divisorTriples q, ∑ t₁ ∈ (q / d.2.1).divisors, ∑ t₂ ∈ (q / d.2.2).divisors,
        F (d, t₁, t₂) := by
  unfold shellDivisorTuples
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.sum_product]
  obtain ⟨_, hd₁, hd₂⟩ := mem_divisorTriples.mp hd
  have hsub (k : ℕ) (hk : k ∣ q) :
      q.divisors.filter (fun t => t ∣ q / k) = (q / k).divisors := by
    have hq := NeZero.pos q
    have hk₀ := Nat.pos_of_dvd_of_pos hk hq
    have hqk : q / k ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hq hk) hk₀).ne'
    have hd : q / k ∣ q := ⟨k, (Nat.div_mul_cancel hk).symm⟩
    ext t
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨fun ht => ⟨ht.2, hqk⟩, fun ht => ⟨⟨ht.1.trans hd, NeZero.ne q⟩, ht.1⟩⟩
  have hsplit (t₁ t₂ : ℕ) :
      (if t₁ ∣ q / d.2.1 ∧ t₂ ∣ q / d.2.2 then F (d, t₁, t₂) else 0) =
      if t₁ ∣ q / d.2.1 then (if t₂ ∣ q / d.2.2 then F (d, t₁, t₂) else 0) else 0 := by
    by_cases h₁ : t₁ ∣ q / d.2.1 <;> by_cases h₂ : t₂ ∣ q / d.2.2 <;> simp [h₁, h₂]
  simp_rw [hsplit]
  have hp (t₁ : ℕ) :
      (∑ t₂ ∈ q.divisors,
        if t₁ ∣ q / d.2.1 then (if t₂ ∣ q / d.2.2 then F (d, t₁, t₂) else 0) else 0) =
      if t₁ ∣ q / d.2.1 then (∑ t₂ ∈ (q / d.2.2).divisors, F (d, t₁, t₂)) else 0 := by
    by_cases ht : t₁ ∣ q / d.2.1
    · simp only [if_pos ht]
      rw [← Finset.sum_filter, hsub _ hd₂]
    · simp [ht]
  simp_rw [hp]
  rw [← Finset.sum_filter, hsub _ hd₁]

private theorem mobius_one_side (n d z : ℕ) (hz : z ≠ 0) :
    (∑ t ∈ z.divisors, if d * t ∣ n then (srMu t : ℂ) else 0) =
      if d ∣ n ∧ (n / d).Coprime z then 1 else 0 := by
  by_cases hd : d ∣ n
  · simpa only [hd, true_and] using sum_smooth_mask hd hz
  · have h (t : ℕ) : ¬d * t ∣ n := fun ht => hd ((dvd_mul_right _ _).trans ht)
    simp [hd, h]

def shellMask (q : ℕ) (i : ShellDivisorTuple) (n v w : ℕ) : Prop :=
  i.1.1 ∣ n ∧ (n / i.1.1).Coprime (q / i.1.1) ∧
    i.1.2.1 * i.2.1 ∣ v ∧ i.1.2.2 * i.2.2 ∣ w

/-- The exact-gcd splitting and both Möbius expansions at one atom. -/
theorem mobius_atom_expansion {q : ℕ} [NeZero q] (n v w : ℕ) (z : ℂ) :
    (∑ i ∈ shellDivisorTuples q, shellMobius i * (if shellMask q i n v w then z else 0)) = z := by
  rw [sum_shellDivisorTuples]
  have hq := NeZero.pos q
  calc
    _ = ∑ d ∈ divisorTriples q,
        if n.gcd q = d.1 ∧ v.gcd q = d.2.1 ∧ w.gcd q = d.2.2 then z else 0 := by
      refine Finset.sum_congr rfl fun d hd => ?_
      obtain ⟨hd₀, hd₁, hd₂⟩ := mem_divisorTriples.mp hd
      have h₁ := Nat.pos_of_dvd_of_pos hd₁ hq
      have h₂ := Nat.pos_of_dvd_of_pos hd₂ hq
      have hz₁ : q / d.2.1 ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hq hd₁) h₁).ne'
      have hz₂ : q / d.2.2 ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hq hd₂) h₂).ne'
      let P := d.1 ∣ n ∧ (n / d.1).Coprime (q / d.1)
      let F (t : ℕ) := if d.2.1 * t ∣ v then (srMu t : ℂ) else 0
      let G (t : ℕ) := if d.2.2 * t ∣ w then (srMu t : ℂ) else 0
      let V := (q / d.2.1).divisors
      let W := (q / d.2.2).divisors
      have hm : (n.gcd q = d.1 ∧ v.gcd q = d.2.1 ∧ w.gcd q = d.2.2) ↔
          P ∧ (d.2.1 ∣ v ∧ (v / d.2.1).Coprime (q / d.2.1)) ∧
              (d.2.2 ∣ w ∧ (w / d.2.2).Coprime (q / d.2.2)) := by
        simp only [gcd_eq_iff_divided_coprime hd₀, gcd_eq_iff_divided_coprime hd₁,
          gcd_eq_iff_divided_coprime hd₂, P]
      simp only [hm]
      by_cases hp : P
      · have he (t₁ t₂ : ℕ) :
            shellMobius (d, t₁, t₂) * (if shellMask q (d, t₁, t₂) n v w then z else 0) = F t₁ * G t₂ * z := by
          by_cases hv : d.2.1 * t₁ ∣ v <;> by_cases hw : d.2.2 * t₂ ∣ w <;>
            simp [shellMobius, shellMask, F, G, hp.1, hp.2, hv, hw]
        simp_rw [he]
        change (∑ t₁ ∈ V, ∑ t₂ ∈ W, F t₁ * G t₂ * z) =
          (if P ∧ _ ∧ _ then z else 0)
        calc
          _ = ((∑ t₁ ∈ V, F t₁) * (∑ t₂ ∈ W, G t₂)) * z := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_comm
          _ = _ := by
            rw [show (∑ t₁ ∈ V, F t₁) = _ from mobius_one_side v _ _ hz₁,
              show (∑ t₂ ∈ W, G t₂) = _ from mobius_one_side w _ _ hz₂]
            split_ifs <;> simp_all
      · have hn (t₁ t₂ : ℕ) : ¬ shellMask q (d, t₁, t₂) n v w := fun h => hp ⟨h.1, h.2.1⟩
        simp [P, hp, hn, and_assoc]
    _ = z := sum_exact_gcd n v w z

end

end Goldbach.DoubleSieve5TypeI2Shell
