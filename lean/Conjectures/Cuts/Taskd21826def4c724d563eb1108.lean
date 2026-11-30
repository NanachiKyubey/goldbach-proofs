import Mathlib

private theorem round20SumDifference {ι : Type*} (s : Finset ι) (c F G : ι → ℝ)
    (E : ℝ) (herr : ∀ i ∈ s, |F i - G i| ≤ E) :
    |(∑ i ∈ s, c i * F i) - (∑ i ∈ s, c i * G i)| ≤
      (∑ i ∈ s, |c i|) * E := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  simp only [← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (herr i hi) (abs_nonneg _)

private theorem round20CoefficientBound (d : ℕ) (h7 : 7 ≤ d) (h10 : d ≤ 10) :
    (∑ r ∈ Finset.range (d+1),
      |(Nat.choose d r : ℝ) * (-1/5 : ℝ)^r / (4/5 : ℝ)^d|) ≤ 58 := by
  interval_cases d <;> norm_num [Finset.sum_range_succ, Nat.choose]

private theorem round20TensorBound (L N d : ℕ) (h7 : 7 ≤ d) (h10 : d ≤ 10)
    (a : Fin L → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1)
    (f g : ℕ → ℝ) (E : ℝ) (herr : ∀ M ≤ N, |f M - g M| ≤ E) :
    let c : ℕ → ℝ := fun r => (Nat.choose d r : ℝ) * (-1/5 : ℝ)^r / (4/5 : ℝ)^d
    let W : (ℕ → ℝ) → ℝ := fun h => ∑ r ∈ Finset.range (d+1), c r *
      ∑ m : Fin (12-r) → Fin L, (∏ i, a (m i)) *
        (let s := ∑ i : Fin (12-r), 2 ^ ((m i : ℕ)+1)
         if s < N then h (N-s) else 0)
    |W f - W g| ≤ 58*E := by
  classical
  let c : ℕ → ℝ := fun r => (Nat.choose d r : ℝ) * (-1/5 : ℝ)^r / (4/5 : ℝ)^d
  let μ (r : ℕ) (m : Fin (12-r) → Fin L) : ℝ := ∏ i, a (m i)
  let s (r : ℕ) (m : Fin (12-r) → Fin L) : ℕ := ∑ i, 2 ^ ((m i : ℕ)+1)
  let shifted (h : ℕ → ℝ) (r : ℕ) (m : Fin (12-r) → Fin L) : ℝ :=
    if s r m < N then h (N-s r m) else 0
  let layer (h : ℕ → ℝ) (r : ℕ) : ℝ := ∑ m, μ r m * shifted h r m
  change |(∑ r ∈ Finset.range (d+1), c r * layer f r) -
    (∑ r ∈ Finset.range (d+1), c r * layer g r)| ≤ 58 * E
  have hE : 0 ≤ E := (abs_nonneg _).trans (herr 0 (Nat.zero_le N))
  have hmass (r : ℕ) : ∑ m, |μ r m| = 1 := by
    have hpos (m : Fin (12-r) → Fin L) : 0 ≤ μ r m :=
      Finset.prod_nonneg (fun i _ => ha (m i))
    simp only [abs_of_nonneg (hpos _)]
    change (∑ m : Fin (12-r) → Fin L, ∏ i, a (m i)) = 1
    rw [← Fintype.sum_pow, hs, one_pow]
  have hlayer (r : ℕ) : |layer f r - layer g r| ≤ E := by
    have hpoint (m : Fin (12-r) → Fin L) :
        |shifted f r m - shifted g r m| ≤ E := by
      by_cases h : s r m < N
      · simpa only [shifted, if_pos h] using herr (N-s r m) (Nat.sub_le _ _)
      · simpa only [shifted, if_neg h, sub_self, abs_zero] using hE
    have h := round20SumDifference Finset.univ (μ r) (shifted f r) (shifted g r) E
      (fun m _ => hpoint m)
    simpa only [layer, hmass, one_mul] using h
  exact (round20SumDifference _ c (layer f) (layer g) E (fun r _ => hlayer r)).trans
    (mul_le_mul_of_nonneg_right (round20CoefficientBound d h7 h10) hE)

private theorem round20WeightMass (L : ℕ) (hL : 4 ≤ L) :
    let wf : ℕ → ℝ := fun m => if m = 1 ∨ m = L then 1/3 else
      if m = 2 ∨ m+1 = L then 2/3 else 1
    (∑ j : Fin L, wf ((j:ℕ)+1)/((L-2:ℕ):ℝ)) = 1 := by
  classical
  let wf : ℕ → ℝ := fun m => if m = 1 ∨ m = L then 1/3 else
    if m = 2 ∨ m+1 = L then 2/3 else 1
  let a : Fin L := ⟨0, by omega⟩
  let b : Fin L := ⟨1, by omega⟩
  let c : Fin L := ⟨L-2, by omega⟩
  let d : Fin L := ⟨L-1, by omega⟩
  have point (j : Fin L) : wf (j.val+1) = 1 -
      (if j=a then 2/3 else 0) - (if j=b then 1/3 else 0) -
      (if j=c then 1/3 else 0) - (if j=d then 2/3 else 0) := by
    have hj := j.isLt
    simp only [wf, Fin.ext_iff, a, b, c, d]
    split_ifs <;> norm_num <;> omega
  change (∑ j : Fin L, wf (j.val+1)/((L-2:ℕ):ℝ)) = 1
  rw [← Finset.sum_div]
  have hn : (0:ℝ) < ((L-2:ℕ):ℝ) := by exact_mod_cast (show 0 < L-2 by omega)
  apply (div_eq_iff hn.ne').mpr
  simp_rw [point]
  simp [Finset.sum_sub_distrib, Nat.cast_sub (show 2 ≤ L by omega)]
  <;> ring

theorem Conjectures.Cuts.Taskd21826def4c724d563eb1108 : (∀ (x1 x2 : ℕ),   ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x1 →     (7 : ℕ) ≤ x2 →       x2 ≤ (10 : ℕ) →         ∀ (x6 x7 : ℕ → ℝ) (x8 : ℝ),           (∀ x9 ≤ x1, |x6 x9 - x7 x9| ≤ x8) →             have x10 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x1 / (800 : ℕ));             have x11 : ℝ := ↑(x10 - (2 : ℕ));             have x12 : ℕ → ℝ := fun (x12 : ℕ) => if x12 = (1 : ℕ) ∨ x12 = x10 then (1 / 3 : ℝ) else if x12 = (2 : ℕ) ∨ x12 + (1 : ℕ) = x10 then (2 / 3 : ℝ) else (1 : ℝ);             have x13 : ℕ → ℝ := fun (x13 : ℕ) => ↑(x2.choose x13) * (-1 / 5 : ℝ) ^ x13 / (4 / 5 : ℝ) ^ x2;             have x14 : (ℕ → ℝ) → ℝ := fun (x14 : ℕ → ℝ) =>               ∑ x15 ∈ Finset.range (x2 + (1 : ℕ)),                 x13 x15 *                   ∑ x16 : Fin ((12 : ℕ) - x15) → Fin x10,                     (∏ x17 : Fin ((12 : ℕ) - x15), x12 (↑(x16 x17) + (1 : ℕ)) / x11) *                       have x17 : ℕ := ∑ x17 : Fin ((12 : ℕ) - x15), (2 : ℕ) ^ (↑(x16 x17) + (1 : ℕ));                       if x17 < x1 then x14 (x1 - x17) else (0 : ℝ);             |x14 x6 - x14 x7| ≤ (58 : ℝ) * x8) := by
  intro N d hN h7 h10 f g E herr
  let L := Nat.log 2 (101*N/800)
  let wf : ℕ → ℝ := fun m => if m=1 ∨ m=L then 1/3 else if m=2 ∨ m+1=L then 2/3 else 1
  let a : Fin L → ℝ := fun j => wf ((j : ℕ)+1) / ((L-2 : ℕ) : ℝ)
  have hL : 4 ≤ L := by
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    norm_num at hN ⊢
    omega
  have hpos (j : Fin L) : 0 ≤ a j := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    dsimp [wf]
    split
    · norm_num
    · split <;> norm_num
  exact round20TensorBound L N d h7 h10 a hpos (round20WeightMass L hL) f g E herr
