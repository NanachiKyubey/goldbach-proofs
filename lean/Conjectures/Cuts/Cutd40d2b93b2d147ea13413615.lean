import Mathlib

-- child 1 zh: 对任意自然数集，若在每个相邻平方数之间都满足长度除以对数平方的计数上界，则此上界乘以四十后覆盖每个规定的滑动短窗。
-- child 1 en: Transfer a square-logarithmic exceptional-count bound on consecutive square blocks to every sliding window of length between the square root of its start and the start itself, with factor forty.
-- child 2 zh: 构造一个满足原用量限制的固定素数集，只在不相交的相邻平方数区间上控制例外数；每个目标用其自身的双对数设定表示数门槛。
-- child 2 en: Construct one sparse prime reservoir with the original size budget and control exceptions only on disjoint consecutive square blocks, using each target's own iterated logarithm.

theorem Conjectures.Cuts.Cutd40d2b93b2d147ea13413615
  (hCover : ∀ (E : ℕ → Bool) (C : ℝ) (K : ℕ), 0 < C →
      (∀ k : ℕ, K ≤ k →
        (((Finset.Ioc (k^2) ((k+1)^2)).filter (fun n => E n = true)).card : ℝ) ≤
        C * (2*(k:ℝ)+1) / (Real.log ((k^2:ℕ):ℝ))^2) →
      ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → X ≤ H^2 → H ≤ X →
        (((Finset.Ioc X (X+H)).filter (fun n => E n = true)).card : ℝ) ≤
          (40*C)*(H:ℝ)/(Real.log (X:ℝ))^2)
  (hReservoir : ∃ b : ℕ → Bool, (∀ p : ℕ, b p = true → Nat.Prime p) ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∃ K : ℕ, (∀ X : ℕ, K ≤ X →
        (((Finset.Icc 1 X).filter (fun p => b p = true)).card : ℝ) ≤
          C*Real.log (X:ℝ)*Real.log (Real.log (X:ℝ))) ∧
      (∀ k : ℕ, K ≤ k →
        (((Finset.Ioc (k^2) ((k+1)^2)).filter (fun n => Even n ∧
           ((((Finset.Icc 1 n).filter (fun p => b p = true ∧ Nat.Prime (n-p))).card : ℝ) <
             c*Real.log (Real.log (n:ℝ))))).card : ℝ) ≤
          C*(2*(k:ℝ)+1)/(Real.log ((k^2:ℕ):ℝ))^2)) : (
by
  classical
  exact ∃ B : Set ℕ, (∀ p ∈ B, Nat.Prime p) ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
    (((Finset.Icc 1 X).filter (fun p => p ∈ B)).card : ℝ) ≤ C*Real.log (X : ℝ)*Real.log (Real.log (X : ℝ)) ∧
    ∀ H : ℕ, X ≤ H^2 → H ≤ X →
      let small := fun n : ℕ => (((Finset.Icc 1 n).filter (fun p => p ∈ B ∧ Nat.Prime (n-p))).card : ℝ) < c*Real.log (Real.log (X : ℝ))
      (((Finset.Ioc X (X+H)).filter (fun n => Even n ∧ small n)).card : ℝ) ≤ C*(H : ℝ)/(Real.log (X : ℝ))^2
) := by
  classical
  obtain ⟨b, hprime, C, c, hC, hc, K, hbudget, hblock⟩ := hReservoir
  obtain ⟨B,hB⟩ : ∃ B : Set ℕ, ∀ p : ℕ, p ∈ B ↔ b p = true :=
    ⟨{p | b p = true}, fun _ => Iff.rfl⟩
  let count (n : ℕ) : ℝ :=
    ((Finset.Icc 1 n).filter (fun p => b p = true ∧ Nat.Prime (n-p))).card
  let E (n : ℕ) : Bool := decide (Even n ∧ count n < c*Real.log (Real.log (n:ℝ)))
  have blocks (k : ℕ) (hk : K ≤ k) :
      (((Finset.Ioc (k^2) ((k+1)^2)).filter (fun n => E n = true)).card : ℝ) ≤
        C*(2*(k:ℝ)+1)/(Real.log ((k^2:ℕ):ℝ))^2 := by
    simpa only [E, decide_eq_true_eq, count] using hblock k hk
  obtain ⟨T,hT⟩ := hCover E C K hC blocks
  refine ⟨B,fun p hp => hprime p ((hB p).mp hp),40*C,c,by positivity,hc,max 2 (max K T),?_⟩
  intro X hX
  have hsize := hbudget X (by omega)
  constructor
  · have hnon : 0 ≤ C*Real.log (X:ℝ)*Real.log (Real.log (X:ℝ)) :=
      le_trans (Nat.cast_nonneg _) hsize
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card (t :=
      (Finset.Icc 1 X).filter (fun p => b p = true)) ?_)) ?_
    · intro p hp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (hB p).mp (Finset.mem_filter.mp hp).2⟩
    · linarith
  · intro H hH hHX
    dsimp only
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card (t :=
      (Finset.Ioc X (X+H)).filter (fun n => E n = true)) ?_)) (hT X H (by omega) hH hHX)
    intro n hn
    obtain ⟨hn,he,hs⟩ := Finset.mem_filter.mp hn
    apply Finset.mem_filter.mpr
    refine ⟨hn, ?_⟩
    apply decide_eq_true
    refine ⟨he,lt_of_lt_of_le (lt_of_le_of_lt ?_ hs) ?_⟩
    · apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro p hm
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, (hB p).mpr (Finset.mem_filter.mp hm).2.1, (Finset.mem_filter.mp hm).2.2⟩
    have hxR : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
    have hxn : (X:ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ioc.mp hn).1.le
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (Real.log_pos hxR) (Real.log_le_log (by linarith) hxn)) hc.le
