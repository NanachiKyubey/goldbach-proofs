import Goldbach.Barrier2Prefix

/-! # The variance bound for the independent block choices -/

namespace Goldbach.Barrier2

open Finset BarrierWeightAux

noncomputable section

private def endpoint {N : ℕ} (j : Edge N × Bool) : ℕ := if j.2 then right j.1 else left j.1

private lemma endpoint_mem {N : ℕ} (j : Edge N × Bool) :
    endpoint j ∈ Icc (left j.1) (right j.1) := by
  obtain ⟨e, b⟩ := j
  have h := (left_lt_right e).le
  cases b <;> simp [endpoint, h]

private lemma endpoint_injective (N : ℕ) : Function.Injective (@endpoint N) := by
  intro ⟨e, b⟩ ⟨f, c⟩ heq
  have h : e = f := by
    by_contra hne
    have hmem : endpoint (e, b) ∈ Icc (left f) (right f) := heq ▸ endpoint_mem (f, c)
    exact Finset.disjoint_left.mp (intervals_disjoint hne) (endpoint_mem (e, b)) hmem
  subst f
  have hlt := left_lt_right e
  cases b <;> cases c <;> simp [endpoint] at heq ⊢ <;> omega

private lemma endpoint_rand {N : ℕ} (j : Edge N × Bool) : BarrierDec.IsRand N (endpoint j) := by
  obtain ⟨e, b⟩ := j
  have h := endpoints e
  cases b
  · exact ⟨(left_lt_right e).trans h.2.2.2, h.1, fun he => endpoint_not_boundary (e := e)
      (Or.inl rfl) (Or.inr he)⟩
  · exact ⟨h.2.2.2, h.2.1, fun he => endpoint_not_boundary (e := e) (Or.inr rfl) (Or.inr he)⟩

private def marked {N : ℕ} (j : Edge N × Bool) (y : ℕ) : ℝ :=
  if endpoint j ≤ y then primeLog (endpoint j) else 0

private def blockBound {N : ℕ} (i : Block N) (y : ℕ) : ℝ :=
  ∑ p : Bool × Bool, marked ((i, p.1), p.2) y

private lemma edgeTest_abs {N : ℕ} (e : Edge N) (y : ℕ) {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 1) :
    |edgeTest e y c| ≤ marked (e, false) y + marked (e, true) y := by
  have h0 := primeLog_nonneg (left e)
  have hmark (p : Bool) (h : primeLog (left e) ≤ primeLog (endpoint (e, p))) :
      primeLog (left e) * |truncate y c (endpoint (e, p))| ≤ marked (e, p) y := by
    by_cases hp : endpoint (e, p) ≤ y
    · rw [marked, if_pos hp]
      exact ((mul_le_mul_of_nonneg_left (abs_truncate hc y _) h0).trans_eq (mul_one _)).trans h
    · simp [marked, truncate, hp]
  have hr : primeLog (left e) ≤ primeLog (endpoint (e, true)) :=
    primeLog_mono (endpoints e).1 (endpoints e).2.1 (left_lt_right e).le
  rw [edgeTest, abs_mul, abs_of_nonneg h0]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) h0).trans ?_
  rw [mul_add]
  exact add_le_add (hmark false le_rfl) (hmark true hr)

private lemma blockTest_abs {N : ℕ} (i : Block N) (y : ℕ) {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 1) :
    |∑ b : Bool, edgeTest (i, b) y c| ≤ blockBound i y := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [blockBound, Fintype.sum_prod_type]
  apply sum_le_sum
  intro b _
  simpa only [Fintype.sum_bool, add_comm] using edgeTest_abs (i, b) y hc

private lemma blockBound_sq {N : ℕ} (i : Block N) (y : ℕ) :
    blockBound i y ^ 2 ≤ 4 * ∑ p : Bool × Bool, marked ((i, p.1), p.2) y ^ 2 := by
  simpa [blockBound, Fintype.card_prod] using
    (sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Bool × Bool)))
      (f := fun p => marked ((i, p.1), p.2) y))

private lemma sum_marked_sq {N y : ℕ} :
    ∑ j : Edge N × Bool, marked j y ^ 2 ≤ Real.log N * (Real.log 4 * y) := by
  let S : Finset (Edge N × Bool) := univ.filter fun j => endpoint j ≤ y
  have hsub : S.image endpoint ⊆ BarrierDec.randSet N y := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hn
    have hr := endpoint_rand j
    exact BarrierDec.mem_randSet.mpr ⟨⟨hr.2.1.pos, (mem_filter.mp hj).2⟩, hr⟩
  calc ∑ j : Edge N × Bool, marked j y ^ 2 = ∑ j ∈ S, primeLog (endpoint j) ^ 2 := by
        rw [sum_filter]
        refine sum_congr rfl fun j _ => ?_
        by_cases h : endpoint j ≤ y <;> simp [marked, h]
    _ = ∑ n ∈ S.image endpoint, primeLog n ^ 2 :=
        (sum_image (f := fun n => primeLog n ^ 2) (endpoint_injective N).injOn).symm
    _ ≤ ∑ n ∈ BarrierDec.randSet N y, primeLog n ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    _ = ∑ n ∈ BarrierDec.randSet N y, Real.log (n : ℝ) ^ 2 := by
        refine sum_congr rfl fun n hn => ?_
        rw [primeLog_of_prime (BarrierDec.mem_randSet.mp hn).2.2.1]
    _ ≤ _ := BarrierDec.sum_sq_randSet_le N y

private lemma sum_blockBound_sq (N y : ℕ) :
    ∑ i : Block N, blockBound i y ^ 2 ≤ 12 * ((y : ℝ) + 1) * Real.log N := by
  have hsum : (∑ i : Block N, ∑ p : Bool × Bool, marked ((i, p.1), p.2) y ^ 2) =
      ∑ j : Edge N × Bool, marked j y ^ 2 := by simp only [Fintype.sum_prod_type]
  have hL := Real.log_natCast_nonneg N
  calc ∑ i : Block N, blockBound i y ^ 2
      ≤ ∑ i : Block N, 4 * ∑ p : Bool × Bool, marked ((i, p.1), p.2) y ^ 2 :=
        sum_le_sum fun i _ => blockBound_sq i y
    _ = 4 * ∑ j : Edge N × Bool, marked j y ^ 2 := by rw [← mul_sum, hsum]
    _ ≤ 4 * (Real.log N * (Real.log 4 * y)) :=
        mul_le_mul_of_nonneg_left sum_marked_sq (by norm_num)
    _ ≤ 12 * ((y : ℝ) + 1) * Real.log N := by
        have h := mul_le_mul_of_nonneg_right BarrierDec.log_four_le
          (mul_nonneg (Nat.cast_nonneg (α := ℝ) y) hL)
        have hy := mul_nonneg (Nat.cast_nonneg (α := ℝ) y) hL
        nlinarith

private lemma sum_choiceIndex {N : ℕ} (f : Fin N → ℝ)
    (h : ∀ i : Fin N, blockCount N ≤ (i : ℕ) → f i = 0) :
    ∑ i : Fin N, f i = ∑ i : Block N, f (choiceIndex i) := by
  symm
  rw [← sum_image (choiceIndex_injective N).injOn]
  refine sum_subset (subset_univ _) fun i _ hi => h i ?_
  by_contra! hlt
  exact hi (mem_image.mpr ⟨⟨i.val, hlt⟩, mem_univ _, Fin.ext rfl⟩)

/-- A bounded real test splits into centered block contributions and a bounded deterministic loss. -/
lemma decompose (N y : ℕ) (hy : y ≤ N) (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1) :
    ∃ (X : Fin N → Fin 6 → ℝ) (b : Fin N → ℝ) (d : ℝ),
      (∀ i, ∑ k, X i k = 0) ∧ (∀ i k, |X i k| ≤ b i) ∧
      (∑ i, b i ^ 2 ≤ 12 * ((y : ℝ) + 1) * Real.log N) ∧ |d| ≤ 6 * Real.log N ∧
      ∀ σ : Fin N → Fin 6,
        ∑ n ∈ Icc 1 y, (weight N σ n - primeLog n) * c n = ∑ i, X i (σ i) + d := by
  let X : Fin N → Fin 6 → ℝ := fun i k => if hi : i.val < blockCount N then
    sign k * ∑ side : Bool, edgeTest (⟨i.val, hi⟩, side) y c else 0
  let b : Fin N → ℝ := fun i => if hi : i.val < blockCount N then blockBound ⟨i.val, hi⟩ y else 0
  refine ⟨X, b, -lossTest N y c, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i.val < blockCount N
    · simp only [X, dif_pos hi, ← sum_mul, sum_sign, zero_mul]
    · simp [X, hi]
  · intro i k
    by_cases hi : i.val < blockCount N
    · simp only [X, b, dif_pos hi, abs_mul, abs_sign, one_mul]
      exact blockTest_abs _ y hc
    · simp [X, b, hi]
  · rw [sum_choiceIndex (fun i => b i ^ 2) (fun i hi => by simp [b, not_lt.mpr hi])]
    have he (i : Block N) : b (choiceIndex i) = blockBound i y := by
      simp only [b, choiceIndex, Fin.val_castLE, dif_pos i.isLt]
    simp only [he]
    exact sum_blockBound_sq N y
  · rw [abs_neg]
    exact lossTest_abs hy hc
  · intro σ
    rw [sum_deviation, Fintype.sum_prod_type, sum_choiceIndex (fun i => X i (σ i))
      (fun i hi => by simp [X, not_lt.mpr hi]), sub_eq_add_neg]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have hi : (choiceIndex i).val < blockCount N := i.isLt
    simp only [X, dif_pos hi, ← mul_sum]
    rfl

end
end Goldbach.Barrier2
