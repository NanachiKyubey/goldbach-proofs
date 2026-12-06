import Goldbach.DoubleSieve5Chambers
import Mathlib.Data.Fin.Tuple.Sort
import Goldbach.DoubleSieve5ChambersAuxGeometryCompute

/-! Ordering simplices for a cube slice. The integer vertices use the
thresholds of the ranks of the fractional prefix sums. -/

namespace Goldbach.DS5Chambers

open Finset DS5Plan

open scoped Classical
noncomputable section

private def prefixSum {k : ℕ} (u : Fin k → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ univ.filter (fun i : Fin k => i.val < j), u i

private theorem prefix_zero {k : ℕ} (u : Fin k → ℝ) : prefixSum u 0 = 0 := by simp [prefixSum]

private theorem prefix_all {k : ℕ} (u : Fin k → ℝ) : prefixSum u k = ∑ i, u i := by
  simp [prefixSum]

private theorem prefix_succ {k : ℕ} (u : Fin k → ℝ) {i : ℕ} (hi : i < k) :
    prefixSum u (i + 1) = prefixSum u i + u ⟨i, hi⟩ := by
  have he : univ.filter (fun j : Fin k => j.val < i + 1) =
      insert (⟨i, hi⟩ : Fin k) (univ.filter fun j : Fin k => j.val < i) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [prefixSum, he, sum_insert (by simp)]
  simp [prefixSum, add_comm]

private theorem prefix_diff {k : ℕ} (f : ℕ → ℝ) {m : ℕ} (hm : m ≤ k) :
    prefixSum (fun i : Fin k => f (i.val + 1) - f i.val) m = f m - f 0 := by
  induction m with
  | zero => simp [prefix_zero]
  | succ m ih =>
    rw [prefix_succ _ (by omega), ih (by omega)]
    simp

theorem cast_orderVertex (order : List ℕ) (t i : ℕ) :
    (orderVertex order t i : ℝ) =
      (orderBit order t (i + 1) : ℝ) - orderBit order t i + orderDescent order i := by
  have h : orderBit order t i ≤ orderBit order t (i + 1) + orderDescent order i := by
    unfold orderBit orderDescent
    split_ifs <;> omega
  unfold orderVertex
  rw [Nat.cast_sub h, Nat.cast_add]
  ring

theorem sum_prefix_differences {k : ℕ} (f : ℕ → ℝ) {m : ℕ} (hm : m ≤ k) :
    (∑ i ∈ univ.filter (fun i : Fin k => i.val < m), (f (i.val + 1) - f i.val)) =
      f m - f 0 :=
  prefix_diff f hm

theorem orderVertex_le_one (order : List ℕ) (t i : ℕ) :
    orderVertex order t i ≤ 1 := by
  unfold orderVertex orderBit orderDescent
  split_ifs <;> omega

private theorem prefix_fraction_step {k : ℕ} {u : Fin k → ℝ}
    (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) (i : Fin k) :
    let z := fun j => prefixSum u j - ⌊prefixSum u j⌋₊
    u i = z (i.val + 1) - z i.val + (if z (i.val + 1) < z i.val then 1 else 0) ∧
      z (i.val + 1) ≠ z i.val := by
  let z := fun j => prefixSum u j - ⌊prefixSum u j⌋₊
  let a := ⌊prefixSum u i.val⌋₊
  let b := ⌊prefixSum u (i.val + 1)⌋₊
  have hn (j : ℕ) : 0 ≤ prefixSum u j := sum_nonneg fun i _ => (hu i).1.le
  have hp := prefix_succ u i.isLt
  have hlo : a ≤ b := Nat.floor_mono (by linarith [(hu i).1])
  have hb : (b : ℝ) ≤ prefixSum u (i.val + 1) := Nat.floor_le (hn _)
  have ha : prefixSum u i.val < (a : ℝ) + 1 := Nat.lt_floor_add_one _
  have hhi : b < a + 2 := by
    exact_mod_cast (show (b : ℝ) < (a : ℝ) + 2 by linarith [(hu i).2])
  have he : u i = z (i.val + 1) - z i.val + ((b : ℝ) - a) := by
    dsimp [z, a, b]
    linarith
  change u i = z (i.val + 1) - z i.val + (if z (i.val + 1) < z i.val then 1 else 0) ∧
    z (i.val + 1) ≠ z i.val
  rcases (show b = a ∨ b = a + 1 by omega) with hb' | hb'
  · rw [hb'] at he
    have h : z i.val < z (i.val + 1) := by linarith [(hu i).1]
    exact ⟨by rw [if_neg h.not_gt]; linarith, h.ne.symm⟩
  · rw [hb', Nat.cast_add, Nat.cast_one] at he
    have h : z (i.val + 1) < z i.val := by linarith [(hu i).2]
    exact ⟨by rw [if_pos h]; linarith, h.ne⟩

/-- Every point of the open cube slice belongs to a listed closed ordering
simplex. Weakly sorted prefix fractions suffice because adjacent fractions
are distinct. This also covers points on artificial internal faces. -/
theorem ordering_cover {n r : ℕ} {u : Fin (n + 1) → ℝ}
    (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) (hr : ∑ i, u i = (r : ℝ)) :
    ∃ order ∈ orderingSimplices n r, ∃ w : Fin (n + 1) → ℝ,
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
      ∀ i, u i = ∑ j, w j * (orderVertex order (j.val + 1) i.val : ℝ) := by
  let z := fun j => prefixSum u j - ⌊prefixSum u j⌋₊
  have hz (j : ℕ) : 0 ≤ z j ∧ z j < 1 := by
    refine ⟨sub_nonneg.mpr (Nat.floor_le (sum_nonneg fun i _ => (hu i).1.le)), ?_⟩
    have h := Nat.lt_floor_add_one (prefixSum u j)
    dsimp [z]
    linarith
  have hz0 : z 0 = 0 := by simp [z, prefix_zero]
  have hzn : z (n + 1) = 0 := by simp [z, prefix_all, hr]
  let f := fun j : Fin n => z (j.val + 1)
  let σ := Tuple.sort f
  have hs : Monotone (f ∘ σ) := Tuple.monotone_sort f
  let order := List.ofFn fun j => (σ j).val
  have hlen : order.length = n := by simp [order]
  have hnodup : order.Nodup := List.nodup_ofFn_ofInjective (Fin.val_injective.comp σ.injective)
  have hid (j : Fin n) : order.idxOf (σ j).val = j.val := by
    have h := hnodup.idxOf_getElem (i := j.val) (by simp [hlen])
    simpa [order] using h
  have hp : order.Perm (List.range n) := by
    apply List.perm_of_nodup_nodup_toFinset_eq hnodup List.nodup_range
    ext j
    simp only [List.mem_toFinset, order, List.mem_ofFn, List.mem_range]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (σ i).isLt,
      fun hj => ⟨σ.symm ⟨j, hj⟩, by simp⟩⟩
  let F := fun t : ℕ =>
    if h : 0 < t ∧ t ≤ n then f (σ ⟨t - 1, by omega⟩) else if t = 0 then 0 else 1
  have hF0 : F 0 = 0 := by simp [F]
  have hF1 : F (n + 1) = 1 := by
    simp [F]
  have hFmono : Monotone F := by
    intro a b hab
    by_cases hb : 0 < b ∧ b ≤ n
    · by_cases ha : 0 < a ∧ a ≤ n
      · rw [show F a = f (σ ⟨a - 1, by omega⟩) by simp [F, ha],
            show F b = f (σ ⟨b - 1, by omega⟩) by simp [F, hb]]
        exact hs (show (⟨a - 1, by omega⟩ : Fin n) ≤ ⟨b - 1, by omega⟩ from Nat.sub_le_sub_right hab 1)
      · have ha0 : a = 0 := by omega
        simp [F, ha0, hb, f, (hz _).1]
    · by_cases hb0 : b = 0
      · have ha0 : a = 0 := by omega
        simp [ha0, hb0]
      · rw [show F b = 1 by simp [F, hb, hb0]]
        by_cases ha : 0 < a ∧ a ≤ n
        · simpa [F, ha, f] using (hz ((σ ⟨a - 1, by omega⟩).val + 1)).2.le
        · simp [F, ha]
          split_ifs <;> norm_num
  have hrank (j : ℕ) (hj : j ≤ n + 1) : orderRank order j ≤ n ∧ F (orderRank order j) = z j := by
    by_cases h : 0 < j ∧ j ≤ n
    · let t : Fin n := ⟨j - 1, by omega⟩
      let i := σ.symm t
      have he : (σ i).val = j - 1 := by simp [i, t]
      have hidx := hid i
      rw [he] at hidx
      have hR : orderRank order j = i.val + 1 := by simp [orderRank, hlen, h, hidx]
      have hi : 0 < i.val + 1 ∧ i.val + 1 ≤ n := ⟨by omega, i.isLt⟩
      rw [hR]
      refine ⟨hi.2, ?_⟩
      rw [show F (i.val + 1) = f (σ i) by
        unfold F
        rw [dif_pos hi]
        exact congrArg (f ∘ σ) (Fin.ext (show i.val + 1 - 1 = i.val by simp))]
      change z ((σ i).val + 1) = z j
      rw [he]
      congr 1
      omega
    · have hR : orderRank order j = 0 := by simp [orderRank, hlen, h]
      rw [hR, hF0]
      rcases (show j = 0 ∨ j = n + 1 by omega) with rfl | rfl <;> simp [hz0, hzn]
  have hstep (i : Fin (n + 1)) :
      u i = z (i.val + 1) - z i.val + (orderDescent order i.val : ℝ) := by
    have ha := (hrank i.val (by omega)).2
    have hb := (hrank (i.val + 1) i.isLt).2
    have hh := prefix_fraction_step hu i
    change u i = _ ∧ _ at hh
    have hcmp : orderRank order (i.val + 1) < orderRank order i.val ↔ z (i.val + 1) < z i.val := by
      constructor
      · intro hl
        have h := hFmono hl.le
        rw [ha, hb] at h
        exact lt_of_le_of_ne h hh.2
      · intro hl
        by_contra! hc
        exact (le_of_eq ha.symm |>.trans (hFmono hc) |>.trans (le_of_eq hb)).not_gt hl
    simpa only [orderDescent, hcmp, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hh.1
  have hdesc : (∑ i : Fin (n + 1), orderDescent order i.val) = r := by
    have he := Finset.sum_congr rfl fun i (_ : i ∈ (univ : Finset (Fin (n + 1)))) => hstep i
    rw [hr, sum_add_distrib, ← prefix_all (fun i : Fin (n + 1) => z (i.val + 1) - z i.val),
      prefix_diff z le_rfl, hzn, hz0, sub_self, zero_add, ← Nat.cast_sum] at he
    exact_mod_cast he.symm
  let w := fun j : Fin (n + 1) => F (j.val + 1) - F j.val
  have hw : ∑ j, w j = 1 := by
    rw [← prefix_all, prefix_diff F le_rfl, hF1, hF0, sub_zero]
  have hbit (i : ℕ) (hi : i ≤ n + 1) :
      (∑ j, w j * (orderBit order (j.val + 1) i : ℝ)) = z i := by
    have hR := hrank i hi
    calc
      _ = prefixSum w (orderRank order i) := by
        unfold prefixSum orderBit
        rw [sum_filter]
        apply sum_congr rfl
        intro j _
        by_cases hj : j.val < orderRank order i
        · simp [hj, Nat.succ_le_of_lt hj]
        · simp [hj, show ¬j.val + 1 ≤ orderRank order i by omega]
      _ = F (orderRank order i) - F 0 := prefix_diff F (by omega)
      _ = z i := by rw [hR.2, hF0, sub_zero]
  refine ⟨order, List.mem_filter.mpr ⟨List.mem_permutations'.mpr hp, beq_iff_eq.mpr ?_⟩,
    w, fun j => sub_nonneg.mpr (hFmono (Nat.le_succ _)), hw, fun i => ?_⟩
  · rw [List.sum_ofFn]
    exact hdesc
  · simp only [cast_orderVertex, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib,
      ← sum_mul _ _ (orderDescent order i.val : ℝ), hw, one_mul]
    rw [hbit _ i.isLt, hbit _ i.isLt.le]
    exact hstep i

/-- A tested integer bound on each vertex sum is valid for every point of
the ordering simplex off its proper-subset walls. -/
theorem ordering_vertex_enclosure {n : ℕ} {u : Fin (n + 1) → ℝ} (order : List ℕ)
    (w : Fin (n + 1) → ℝ) (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j = 1)
    (hu : ∀ i, u i = ∑ j, w j * (orderVertex order (j.val + 1) i.val : ℝ))
    (s : Finset (Fin (n + 1))) (lo hi : ℕ)
    (hb : ∀ j : Fin (n + 1), lo ≤ ∑ i ∈ s, orderVertex order (j.val + 1) i.val ∧
      (∑ i ∈ s, orderVertex order (j.val + 1) i.val) ≤ hi)
    (hn : (⌊∑ i ∈ s, u i⌋₊ : ℝ) ≠ ∑ i ∈ s, u i) :
    lo ≤ ⌊∑ i ∈ s, u i⌋₊ ∧ ⌊∑ i ∈ s, u i⌋₊ < hi := by
  apply floor_between_of_weighted_sum w
    (fun j => ((∑ i ∈ s, orderVertex order (j.val + 1) i.val : ℕ) : ℝ)) hw hsum _ _ hn
  · intro j
    exact ⟨Nat.cast_le.mpr (hb j).1, Nat.cast_le.mpr (hb j).2⟩
  · simp only [hu, Nat.cast_sum, mul_sum]
    exact sum_comm

end

end Goldbach.DS5Chambers
