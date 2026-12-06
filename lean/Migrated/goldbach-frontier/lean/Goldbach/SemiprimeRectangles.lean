import Goldbach.SemiprimeArithmetic

/-! The exact rectangle decomposition and the bound of six occupied rectangles. -/

namespace Goldbach.Semiprime

open Finset SieveRangePieces
open scoped Classical

noncomputable section

private def pairTerm (X : ℕ) (γ α : ℝ) (q s : ℕ) : ℂ :=
  if s ∈ spShort X γ ∧ q ∈ spSlice X s then (Real.log q * Real.log s : ℝ) * e ((q : ℝ) * s * α)
  else 0

private lemma pair_in_range {X s q : ℕ} {γ : ℝ} (hs : s ∈ spShort X γ) (hq : q ∈ spSlice X s) :
    s ∈ Icc 1 (Y X) ∧ q ∈ Icc 1 (Y X) := by
  have hsp := (mem_short.mp hs).1.pos
  have hqp := ((mem_slice hsp).mp hq).1.pos
  obtain ⟨hsX, hqX⟩ := pair_bounds hs hq
  exact ⟨mem_Icc.mpr ⟨hsp, by unfold Y; omega⟩, mem_Icc.mpr ⟨hqp, by unfold Y; omega⟩⟩

theorem decomposition (X : ℕ) (γ α : ℝ) :
    spWhat X γ α = ∑ b ∈ spRects X γ, spRect X γ b α := by
  let T := Icc 1 (Y X)
  let F := pairTerm X γ α
  have hpair : (∑ s ∈ spShort X γ, ∑ q ∈ spSlice X s, F q s) = ∑ q ∈ T, ∑ s ∈ T, F q s := by
    rw [sum_comm' (t' := T)
      (s' := fun q => T.filter (fun s => s ∈ spShort X γ ∧ q ∈ spSlice X s)) (h := by
        intro s q
        simp only [mem_filter]
        exact ⟨fun ⟨hs, hq⟩ => ⟨⟨(pair_in_range hs hq).1, hs, hq⟩, (pair_in_range hs hq).2⟩,
          fun ⟨⟨_, hs, hq⟩, _⟩ => ⟨hs, hq⟩⟩)]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_filter]
    exact sum_congr rfl fun s _ => by by_cases h : s ∈ spShort X γ ∧ q ∈ spSlice X s <;> simp [F, pairTerm, h]
  calc
    _ = ∑ k ∈ srI X, spWeightC X γ k * e ((k : ℝ) * α) := by
      unfold spWhat expSum
      symm
      exact sum_subset (fun _ hk => mem_Icc.mpr (mem_I_bounds hk))
        (fun k _ hk => by simp [spWeightC, spWeight, hk])
    _ = ∑ s ∈ spShort X γ, ∑ q ∈ spSlice X s, F q s := by
      rw [sum_weight_mul]
      refine sum_congr rfl fun s hs => ?_
      rw [mul_sum]
      refine sum_congr rfl fun q hq => ?_
      simp only [F, pairTerm, hs, hq, and_self, if_true, Complex.ofReal_mul, Nat.cast_mul]
      ring_nf
    _ = ∑ q ∈ T, ∑ s ∈ T, F q s := hpair
    _ = ∑ M ∈ srSides X, ∑ N ∈ srSides X, ∑ q ∈ J_N M, ∑ s ∈ J_N N, F q s := by
      rw [sum_dyadic X (fun q => ∑ s ∈ T, F q s) (fun q hq => by
        refine sum_eq_zero fun s _ => ?_
        exact if_neg (fun h => hq (pair_in_range h.1 h.2).2))]
      refine sum_congr rfl fun M _ => ?_
      calc
        _ = ∑ q ∈ J_N M, ∑ N ∈ srSides X, ∑ s ∈ J_N N, F q s := by
          refine sum_congr rfl fun q _ => sum_dyadic X _ fun s hs => ?_
          exact if_neg (fun h => hs (pair_in_range h.1 h.2).1)
        _ = _ := sum_comm
    _ = ∑ b ∈ srSides X ×ˢ srSides X, spRect X γ b α := by
      rw [sum_product]
      rfl
    _ = _ := by
      symm
      refine sum_subset (filter_subset _ _) fun b hb hnot => ?_
      refine sum_eq_zero fun q hq => sum_eq_zero fun s hs => ?_
      exact if_neg fun h => hnot (mem_filter.mpr ⟨hb, q, hq, s, hs, h⟩)

private lemma card_dyadic_le {X : ℕ} {S : Finset ℕ} {k : ℕ} (hS : S ⊆ srSides X)
    (hspan : ∀ i ∈ S, ∀ j ∈ S, j < 2 ^ k * i) : S.card ≤ k := by
  let indices := (range (dyadicLevels (Y X))).filter fun i => 2 ^ i ∈ S
  have hset : indices.image (fun i => 2 ^ i) = S := by
    ext u
    constructor
    · rintro hu
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
      exact (mem_filter.mp hi).2
    · intro hu
      obtain ⟨i, hi, rfl⟩ := mem_image.mp (hS hu)
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, hu⟩, rfl⟩
  by_cases hne : indices.Nonempty
  · obtain ⟨i, hi, hmin⟩ := exists_min_image indices (fun i => i) hne
    have hsubset : indices ⊆ Ico i (i + k) := by
      intro j hj
      refine mem_Ico.mpr ⟨hmin j hj, ?_⟩
      have h := hspan (2 ^ i) (mem_filter.mp hi).2 (2 ^ j) (mem_filter.mp hj).2
      rw [mul_comm, ← pow_add] at h
      exact lt_of_not_ge fun hij => (not_le_of_gt h) (Nat.pow_le_pow_right (by decide) hij)
    rw [← hset]
    exact card_image_le.trans ((card_le_card hsubset).trans_eq (by simp [Nat.card_Ico]))
  · rw [← hset, not_nonempty_iff_eq_empty.mp hne, image_empty, card_empty]
    exact Nat.zero_le _

private lemma rectangle_short {X : ℕ} {γ : ℝ} {b : ℕ × ℕ} (hb : b ∈ spRects X γ) :
    (semiprimeZ γ X : ℝ) / 2 < (b.2 : ℝ) ∧ b.2 < 2 * semiprimeZ γ X := by
  obtain ⟨_, q, _, s, hs, hshort, _⟩ := mem_filter.mp hb
  have ⟨hlo, hhi⟩ := (mem_short.mp hshort).2
  have ⟨hNlo, hNhi⟩ := mem_Ico.mp hs
  refine ⟨(div_lt_iff₀ (by norm_num)).mpr ?_, by omega⟩
  rw [mul_comm]
  exact_mod_cast hlo.trans_lt hNhi

private lemma rectangle_long {X : ℕ} {γ : ℝ} {b : ℕ × ℕ} (hb : b ∈ spRects X γ) :
    x X / (16 * (semiprimeZ γ X : ℝ)) < (b.1 : ℝ) ∧
      (b.1 : ℝ) ≤ x X / (2 * (semiprimeZ γ X : ℝ)) := by
  obtain ⟨_, q, hq, s, _, hshort, hslice⟩ := mem_filter.mp hb
  obtain ⟨hlo, hhi⟩ := slice_ranges hshort hslice
  obtain ⟨hMlo, hMhi⟩ := mem_Ico.mp hq
  have hq' : (q : ℝ) < 2 * (b.1 : ℝ) := by exact_mod_cast hMhi
  refine ⟨?_, (Nat.cast_le.mpr hMlo).trans hhi⟩
  rw [show x X / (16 * (semiprimeZ γ X : ℝ)) = x X / (8 * (semiprimeZ γ X : ℝ)) / 2 by
    rw [div_div]; congr 1; ring, div_lt_iff₀ (by norm_num)]
  simpa only [mul_comm (2 : ℝ) (b.1 : ℝ)] using hlo.trans hq'

theorem rectangles_card (X : ℕ) (γ : ℝ) : (spRects X γ).card ≤ 6 := by
  let M := (spRects X γ).image Prod.fst
  let N := (spRects X γ).image Prod.snd
  have hM : M.card ≤ 3 := by
    apply card_dyadic_le (X := X)
    · intro i hi
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hi
      exact (mem_product.mp (mem_filter.mp hb).1).1
    · intro i hi j hj
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hi
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hj
      have h := (rectangle_long hb).1
      have h' := (rectangle_long hc).2
      have he : x X / (2 * (semiprimeZ γ X : ℝ)) = 8 * (x X / (16 * (semiprimeZ γ X : ℝ))) := by ring
      rw [he] at h'
      have hc' : (c.1 : ℝ) < 8 * (b.1 : ℝ) := by linarith only [h, h']
      norm_num
      exact_mod_cast hc'
  have hN : N.card ≤ 2 := by
    apply card_dyadic_le (X := X)
    · intro i hi
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hi
      exact (mem_product.mp (mem_filter.mp hb).1).2
    · intro i hi j hj
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hi
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hj
      have h := (rectangle_short hb).1
      have h' : (c.2 : ℝ) < 2 * (semiprimeZ γ X : ℝ) := by exact_mod_cast (rectangle_short hc).2
      have hc' : (c.2 : ℝ) < 4 * (b.2 : ℝ) := by linarith only [h, h']
      norm_num
      exact_mod_cast hc'
  have hMN : spRects X γ ⊆ M ×ˢ N := fun b hb =>
    mem_product.mpr ⟨mem_image_of_mem _ hb, mem_image_of_mem _ hb⟩
  exact (card_le_card hMN).trans (by rw [card_product]; exact Nat.mul_le_mul hM hN)

theorem rectangle_lengths {X : ℕ} {γ : ℝ} {b : ℕ × ℕ} (hZ : 16 * (semiprimeZ γ X : ℝ) ^ 2 ≤ x X)
    (hb : b ∈ spRects X γ) :
    2 ≤ b.1 ∧ 1 ≤ b.2 ∧ b.1 * b.2 ≤ X / 2 ∧
      (semiprimeZ γ X : ℝ) / 2 < (b.2 : ℝ) ∧ b.2 < 2 * semiprimeZ γ X := by
  obtain ⟨hb', q, hq, s, hs, hshort, hslice⟩ := mem_filter.mp hb
  have hqbig := long_gt_band hZ hshort hslice
  have hZpos : 0 < semiprimeZ γ X := by have := (mem_short.mp hshort).2.2; omega
  have hM := mem_Ico.mp hq
  have hN := mem_Ico.mp hs
  have hprod := (mem_Ioc.mp ((mem_slice (mem_short.mp hshort).1.pos).mp hslice).2).2
  exact ⟨by omega, (mem_sides_bounds (mem_product.mp hb').2).1,
    (Nat.mul_le_mul hM.1 hN.1).trans (by rwa [Nat.mul_comm]), rectangle_short hb⟩

end

end Goldbach.Semiprime
