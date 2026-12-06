import Goldbach.SemiprimeSetup
import Goldbach.SieveRangePiecesAuxBasic

/-! Support, unique factorization, and reindexing by the ordered prime factors. -/

namespace Goldbach.Semiprime

open Finset Filter
open scoped Classical

noncomputable section

lemma z_bounds {X : ℕ} (hX : 1 ≤ X) {γ : ℝ} (hγ : 0 ≤ γ) :
    x X ^ γ ≤ (semiprimeZ γ X : ℝ) ∧ (semiprimeZ γ X : ℝ) ≤ 2 * x X ^ γ := by
  have h : 1 ≤ x X ^ γ := Real.one_le_rpow (Nat.one_le_cast.mpr hX) hγ
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (zero_le_one.trans h)).le.trans (by linarith)⟩

lemma z_pos {X : ℕ} (hX : 1 ≤ X) {γ : ℝ} (hγ : 0 ≤ γ) : 0 < semiprimeZ γ X :=
  Nat.cast_pos.mp ((zero_lt_one.trans_le (Real.one_le_rpow (Nat.one_le_cast.mpr hX) hγ)).trans_le
    (z_bounds hX hγ).1)

lemma eventually_z_square (p : SemiprimeParams) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X ≥ X₁, 16 * (semiprimeZ p.γ X : ℝ) ^ 2 ≤ x X := by
  obtain ⟨X₁, hX₁, hbudget⟩ := ps_log_budget_of 64 (1 - 2 * p.γ) 0
    (by linarith only [gamma_lt_half p])
  refine ⟨X₁, hX₁, fun X hX => ?_⟩
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hpow : (x X ^ p.γ) ^ 2 = x X ^ (2 * p.γ) := by
    rw [← Real.rpow_mul_natCast hx.le]
    congr 1
    push_cast
    ring
  calc
    _ ≤ 16 * (2 * x X ^ p.γ) ^ 2 := by
      gcongr
      exact (z_bounds (by omega) p.γ_pos.le).2
    _ = 64 * x X ^ (2 * p.γ) := by rw [mul_pow, hpow]; ring
    _ ≤ x X ^ (1 - 2 * p.γ) * x X ^ (2 * p.γ) := by
      exact mul_le_mul_of_nonneg_right (by simpa using hbudget X hX) (by positivity)
    _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]

lemma mem_short {X s : ℕ} {γ : ℝ} :
    s ∈ spShort X γ ↔ s.Prime ∧ semiprimeZ γ X ≤ s ∧ s < 2 * semiprimeZ γ X := by
  simp only [spShort, mem_filter, mem_Ico]
  tauto

lemma mem_slice {X s q : ℕ} (hs : 0 < s) :
    q ∈ spSlice X s ↔ q.Prime ∧ s * q ∈ srI X := by
  rw [SieveRangePieces.mem_prod_I hs]
  simp [spSlice, and_comm]

lemma slice_ranges {X s q : ℕ} {γ : ℝ} (hs : s ∈ spShort X γ) (hq : q ∈ spSlice X s) :
    x X / (8 * (semiprimeZ γ X : ℝ)) < (q : ℝ) ∧
      (q : ℝ) ≤ x X / (2 * (semiprimeZ γ X : ℝ)) := by
  obtain ⟨hsp, hslo, hshi⟩ := mem_short.mp hs
  have hs₀ : (0 : ℝ) < s := Nat.cast_pos.mpr hsp.pos
  have hq₀ : (0 : ℝ) < q := Nat.cast_pos.mpr ((mem_slice hsp.pos).mp hq).1.pos
  have hZ : (0 : ℝ) < semiprimeZ γ X := Nat.cast_pos.mpr (by omega)
  obtain ⟨hi₀, hi₁⟩ := mem_Ioc.mp ((mem_slice hsp.pos).mp hq).2
  have hlo : x X < 4 * ((s : ℝ) * q) := by
    unfold x
    exact_mod_cast (show X < 4 * (s * q) by
      simpa only [Nat.mul_comm 4] using (Nat.div_lt_iff_lt_mul (by decide : 0 < (4 : ℕ))).mp hi₀)
  have hhi : 2 * ((s : ℝ) * q) ≤ x X := by
    unfold x
    exact_mod_cast (show 2 * (s * q) ≤ X by
      simpa only [Nat.mul_comm 2] using (Nat.le_div_iff_mul_le (by decide : 0 < (2 : ℕ))).mp hi₁)
  have hsl : (semiprimeZ γ X : ℝ) ≤ s := Nat.cast_le.mpr hslo
  have hsh : (s : ℝ) < 2 * (semiprimeZ γ X : ℝ) := by exact_mod_cast hshi
  constructor
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith only [hlo, mul_lt_mul_of_pos_right hsh hq₀]
  · rw [le_div_iff₀ (by positivity)]
    nlinarith only [hhi, mul_le_mul_of_nonneg_right hsl hq₀.le]

lemma long_gt_band {X s q : ℕ} {γ : ℝ} (hZ : 16 * (semiprimeZ γ X : ℝ) ^ 2 ≤ x X)
    (hs : s ∈ spShort X γ) (hq : q ∈ spSlice X s) : 2 * semiprimeZ γ X < q := by
  have hZ₀ : (0 : ℝ) < semiprimeZ γ X := Nat.cast_pos.mpr (by have := (mem_short.mp hs).2.2; omega)
  have h : 2 * (semiprimeZ γ X : ℝ) ≤ x X / (8 * (semiprimeZ γ X : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hZ]
  exact_mod_cast h.trans_lt (slice_ranges hs hq).1

lemma pair_bounds {X s q : ℕ} {γ : ℝ} (hs : s ∈ spShort X γ) (hq : q ∈ spSlice X s) :
    s ≤ X ∧ q ≤ X := by
  have hs' := (mem_short.mp hs).1.pos
  obtain ⟨hqp, hi⟩ := (mem_slice hs').mp hq
  have hmul := (mem_Ioc.mp hi).2.trans (Nat.div_le_self X 2)
  exact ⟨(Nat.le_mul_of_pos_right _ hqp.pos).trans hmul,
    (Nat.le_mul_of_pos_left _ hs').trans hmul⟩

private lemma filtered_factor {X s k : ℕ} {γ : ℝ} (hk : k ∈ srI X)
    (hs : s ∈ (spShort X γ).filter (fun s => s ∣ k ∧ (k / s).Prime)) :
    s ∈ spShort X γ ∧ k / s ∈ spSlice X s ∧ s * (k / s) = k := by
  obtain ⟨hs, hd, hp⟩ := mem_filter.mp hs
  have he := Nat.mul_div_cancel' hd
  exact ⟨hs, (mem_slice (mem_short.mp hs).1.pos).mpr ⟨hp, by rwa [he]⟩, he⟩

lemma weight_support {X k : ℕ} {γ : ℝ} (h : spWeight X γ k ≠ 0) :
    ∃ s ∈ spShort X γ, ∃ q ∈ spSlice X s, s * q = k := by
  by_cases hk : k ∈ srI X
  · rw [spWeight, if_pos hk] at h
    have hn : ((spShort X γ).filter (fun s => s ∣ k ∧ (k / s).Prime)).Nonempty := by
      by_contra hn
      exact h (by rw [not_nonempty_iff_eq_empty.mp hn, sum_empty])
    obtain ⟨s, hs⟩ := hn
    obtain ⟨hs', hq, he⟩ := filtered_factor hk hs
    exact ⟨s, hs', k / s, hq, he⟩
  · exact (h (by simp [spWeight, hk])).elim

lemma ordered_pair_unique {X s s' q q' : ℕ} {γ : ℝ}
    (hZ : 16 * (semiprimeZ γ X : ℝ) ^ 2 ≤ x X) (hs : s ∈ spShort X γ)
    (hs' : s' ∈ spShort X γ) (_hq : q ∈ spSlice X s) (hq' : q' ∈ spSlice X s')
    (he : s * q = s' * q') : s = s' ∧ q = q' := by
  have hsp := (mem_short.mp hs).1
  have hd : s ∣ s' * q' := he ▸ dvd_mul_right s q
  have hsame : s = s' := by
    rcases hsp.dvd_mul.mp hd with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hsp (mem_short.mp hs').1).mp h
    · have heq := (Nat.prime_dvd_prime_iff_eq hsp ((mem_slice (mem_short.mp hs').1.pos).mp hq').1).mp h
      have := long_gt_band hZ hs' hq'
      have := (mem_short.mp hs).2.2
      omega
  exact ⟨hsame, Nat.eq_of_mul_eq_mul_left hsp.pos (by simpa only [← hsame] using he)⟩

lemma weight_nonneg (X : ℕ) (γ : ℝ) (k : ℕ) : 0 ≤ spWeight X γ k := by
  unfold spWeight
  split_ifs
  · exact sum_nonneg fun s _ => mul_nonneg (Real.log_natCast_nonneg s) (Real.log_natCast_nonneg (k / s))
  · exact le_rfl

lemma weight_le {X : ℕ} {γ : ℝ} (hX : 3 ≤ X)
    (hZ : 16 * (semiprimeZ γ X : ℝ) ^ 2 ≤ x X) (k : ℕ) : spWeight X γ k ≤ L X ^ 2 := by
  by_cases hk : k ∈ srI X
  · rw [spWeight, if_pos hk]
    by_cases hn : ((spShort X γ).filter (fun s => s ∣ k ∧ (k / s).Prime)).Nonempty
    · obtain ⟨s, hs⟩ := hn
      obtain ⟨hs', hq, he⟩ := filtered_factor hk hs
      rw [sum_eq_single_of_mem s hs]
      · obtain ⟨hsX, hqX⟩ := pair_bounds hs' hq
        rw [sq]
        refine mul_le_mul ?_ ?_ (Real.log_natCast_nonneg _)
          (zero_le_one.trans (SieveRangePieces.one_le_L hX))
        · exact (Real.log_le_log (Nat.cast_pos.mpr (mem_short.mp hs').1.pos) (Nat.cast_le.mpr hsX)).trans
            (SieveRangePieces.log_x_le_L hX)
        · exact (Real.log_le_log (Nat.cast_pos.mpr ((mem_slice (mem_short.mp hs').1.pos).mp hq).1.pos)
            (Nat.cast_le.mpr hqX)).trans (SieveRangePieces.log_x_le_L hX)
      · intro t ht hne
        obtain ⟨ht', hqt, het⟩ := filtered_factor hk ht
        exact (hne (ordered_pair_unique hZ ht' hs' hqt hq (het.trans he.symm)).1).elim
    · rw [not_nonempty_iff_eq_empty.mp hn, sum_empty]
      positivity
  · rw [spWeight, if_neg hk]
    positivity

lemma weight_support_coprime {X d k : ℕ} {γ : ℝ} (hd : 0 < d) (hdZ : d < semiprimeZ γ X)
    (hZ : 16 * (semiprimeZ γ X : ℝ) ^ 2 ≤ x X) (h : spWeight X γ k ≠ 0) : k.Coprime d := by
  obtain ⟨s, hs, q, hq, rfl⟩ := weight_support h
  obtain ⟨hsp, hsZ, _⟩ := mem_short.mp hs
  have hqp := ((mem_slice hsp.pos).mp hq).1
  have hqZ := long_gt_band hZ hs hq
  exact (hsp.coprime_iff_not_dvd.mpr (fun hs => (not_le_of_gt (hdZ.trans_le hsZ)) (Nat.le_of_dvd hd hs))).mul_left
    (hqp.coprime_iff_not_dvd.mpr (fun hq => (not_le_of_gt (show d < q by omega)) (Nat.le_of_dvd hd hq)))

/-- The ordered-pair sum retains multiplicity even at scales before uniqueness holds. -/
lemma sum_weight_mul (X : ℕ) (γ : ℝ) (f : ℕ → ℂ) :
    (∑ k ∈ srI X, spWeightC X γ k * f k) =
      ∑ s ∈ spShort X γ, (Real.log s : ℂ) *
        ∑ q ∈ spSlice X s, (Real.log q : ℂ) * f (s * q) := by
  calc
    _ = ∑ k ∈ srI X, ∑ s ∈ (spShort X γ).filter (fun s => s ∣ k ∧ (k / s).Prime),
        ((Real.log s : ℂ) * Real.log (k / s : ℕ)) * f k := by
      refine sum_congr rfl fun k hk => ?_
      rw [spWeightC, spWeight, if_pos hk, Complex.ofReal_sum, sum_mul]
      simp only [Complex.ofReal_mul]
    _ = ∑ s ∈ spShort X γ, ∑ k ∈ (srI X).filter (fun k => s ∣ k ∧ (k / s).Prime),
        ((Real.log s : ℂ) * Real.log (k / s : ℕ)) * f k := by
      exact sum_comm' (by intro k s; simp only [mem_filter]; tauto)
    _ = _ := by
      refine sum_congr rfl fun s hs => ?_
      have hs₀ := (mem_short.mp hs).1.pos
      rw [mul_sum]
      symm
      refine sum_bij (fun q _ => s * q) (fun q hq => ?_) (fun q _ q' _ he => ?_)
        (fun k hk => ?_) (fun q _ => ?_)
      · obtain ⟨hqp, hi⟩ := (mem_slice hs₀).mp hq
        exact mem_filter.mpr ⟨hi, dvd_mul_right _ _, by simpa [Nat.mul_comm s q, hs₀] using hqp⟩
      · exact Nat.eq_of_mul_eq_mul_left hs₀ he
      · obtain ⟨hi, hd, hp⟩ := mem_filter.mp hk
        have he := Nat.mul_div_cancel' hd
        exact ⟨k / s, (mem_slice hs₀).mpr ⟨hp, by rwa [he]⟩, he⟩
      · rw [show s * q / s = q by simp [Nat.mul_comm s q, hs₀], mul_assoc]

lemma mass_by_slices (X : ℕ) (γ : ℝ) :
    spMass X γ = ∑ s ∈ spShort X γ, Real.log s * ∑ q ∈ spSlice X s, Real.log q := by
  have h := congrArg Complex.re (sum_weight_mul X γ (fun _ => 1))
  simpa only [spMass, spWeightC, mul_one, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re] using h

end

end Goldbach.Semiprime
