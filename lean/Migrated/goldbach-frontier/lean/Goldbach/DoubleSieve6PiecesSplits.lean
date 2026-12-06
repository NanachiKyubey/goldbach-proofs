import Goldbach.DoubleSieve6PiecesColumns

/-! The half-weighted ordered J sum counts each unordered split once. -/

namespace Goldbach.DS6.Pieces

open Finset
open scoped Classical

noncomputable section

private theorem side_complement {l u : ℕ} (hu : u ∈ orderedSides l) :
    l / u ∈ orderedSides l ∧ l / (l / u) = u := by
  obtain ⟨hd, hu1, hv1⟩ := mem_filter.mp hu
  obtain ⟨hdvd, hn⟩ := Nat.mem_divisors.mp hd
  have hprod := Nat.div_mul_cancel hdvd
  have he : l / (l / u) = u := calc
    _ = (l / u * u) / (l / u) := congrArg (fun n => n / (l / u)) hprod.symm
    _ = _ := Nat.mul_div_cancel_left _ (zero_lt_one.trans hv1)
  exact ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hn⟩, hv1,
    by simpa only [he] using hu1⟩, he⟩

private theorem sides_ne {l u : ℕ} (hl : Squarefree l) (hu : u ∈ orderedSides l) :
    u ≠ l / u := by
  intro he
  obtain ⟨hd, hu1, _⟩ := mem_filter.mp hu
  have hprod := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  rw [← he] at hprod
  have hprime := Nat.minFac_prime (ne_of_gt hu1)
  have hdiv := Nat.minFac_dvd u
  have hsq : u.minFac * u.minFac ∣ l := hprod ▸ mul_dvd_mul hdiv hdiv
  exact Nat.squarefree_iff_prime_squarefree.mp hl u.minFac hprime hsq

theorem unorderedSplit_sum {l : ℕ} (hl : Squarefree l) (F : ℕ → ℕ → ℝ)
    (hF : ∀ u v, F u v = F v u) :
    (∑ u ∈ orderedSides l, F u (l / u)) / 2 =
      ∑ u ∈ (orderedSides l).filter (fun u => u < l / u), F u (l / u) := by
  let S := (orderedSides l).filter (fun u => u < l / u)
  let T := (orderedSides l).filter (fun u => l / u < u)
  have he : (∑ u ∈ T, F u (l / u)) = ∑ u ∈ S, F u (l / u) := by
    apply sum_nbij' (fun u => l / u) (fun u => l / u)
    · intro u hu
      have h := mem_filter.mp hu
      obtain ⟨hm, hc⟩ := side_complement h.1
      exact mem_filter.mpr ⟨hm, show l / u < l / (l / u) by rw [hc]; exact h.2⟩
    · intro u hu
      have h := mem_filter.mp hu
      obtain ⟨hm, hc⟩ := side_complement h.1
      exact mem_filter.mpr ⟨hm, show l / (l / u) < l / u by rw [hc]; exact h.2⟩
    · exact fun _ hu => (side_complement (mem_filter.mp hu).1).2
    · exact fun _ hu => (side_complement (mem_filter.mp hu).1).2
    · intro u hu
      rw [(side_complement (mem_filter.mp hu).1).2]
      exact hF _ _
  have hadd : (∑ u ∈ S, F u (l / u)) + (∑ u ∈ T, F u (l / u)) =
      ∑ u ∈ orderedSides l, F u (l / u) := by
    simp only [S, T, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun u hu => ?_
    rcases lt_or_gt_of_ne (sides_ne hl hu) with h | h
    · simp only [h, h.not_gt, if_true, if_false, add_zero]
    · simp only [h, h.not_gt, if_true, if_false, zero_add]
  rw [← hadd, he]
  ring

theorem splitMark_counts_unordered (g : Grid) (D : Table) (n : ℝ) (p : ℕ)
    {l : ℕ} (hl : Squarefree l) :
    (∑ u ∈ orderedSides l, (splitMark g D n p u (l / u) : ℝ)) / 2 =
      ∑ u ∈ (orderedSides l).filter (fun u => u < l / u), (splitMark g D n p u (l / u) : ℝ) :=
  unorderedSplit_sum hl _ (fun u v => congrArg (fun z : ℤ => (z : ℝ)) (splitMark_swap g D n p u v))

end

end Goldbach.DS6.Pieces
