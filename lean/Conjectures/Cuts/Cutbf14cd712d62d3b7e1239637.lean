import Mathlib

-- child 1 zh: 在与平方根尺度对齐的单个区块上，存在正下界主模型使得双陈素数表示数与模型的方差和呈现幂次节省。
-- child 1 en: Short-block two-Chen variance saving against a positive lower-bounded model on targets congruent to 4 mod 6.
-- child 2 zh: 对任意有限集与正下界模型，切比雪夫二阶矩不等式给出零表示数元素个数的上界。
-- child 2 en: Chebyshev second-moment inequality bounding zero-count elements against any positive lower-bounded model.

theorem Conjectures.Cuts.Cutbf14cd712d62d3b7e1239637
    (h₁ : ∃ (δ : ℝ), (0 : ℝ) < δ ∧ δ < (1 : ℝ) ∧ ∃ (T : ℕ), ∀ (w : ℕ), T ≤ w → ∀ (j : ℕ), w ≤ j → j ≤ (8 : ℕ) * w →
      ∃ (L : ℝ) (M : ℕ → ℝ), (0 : ℝ) < L ∧
        (∀ n ∈ (Finset.Ico (j * w) ((j + (1 : ℕ)) * w)).filter (fun n : ℕ => n % (6 : ℕ) = (4 : ℕ)), L ≤ M n) ∧
        (∑ n ∈ (Finset.Ico (j * w) ((j + (1 : ℕ)) * w)).filter (fun n : ℕ => n % (6 : ℕ) = (4 : ℕ)),
          ((((Finset.range (n + (1 : ℕ))).filter (fun p : ℕ =>
            (Nat.Prime p ∧ (p + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧
            (Nat.Prime (n - p) ∧ (n - p + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)))).card : ℝ) - M n) ^ (2 : ℕ)) ≤
          L ^ (2 : ℕ) * (w : ℝ) ^ ((1 : ℝ) - δ))
    (h₂ : ∀ (E : Finset ℕ) (r : ℕ → ℕ) (M : ℕ → ℝ) (L : ℝ), (0 : ℝ) < L →
      (∀ n ∈ E, L ≤ M n) →
      (((E.filter (fun n : ℕ => r n = (0 : ℕ))).card : ℝ) * L ^ (2 : ℕ)) ≤
        ∑ n ∈ E, ((r n : ℝ) - M n) ^ (2 : ℕ)) :
    (let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); let x2 : ℕ → Prop := fun (x2 : ℕ) => x2 % (6 : ℕ) = (4 : ℕ) ∧ {x3 ∈ Finset.range (x2 + (1 : ℕ)) | x1 x3 ∧ x1 (x2 - x3)}.card = (0 : ℕ); ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, ∀ (x7 : ℕ), x5 ≤ x7 → x7 ≤ (8 : ℕ) * x5 → (↑(Finset.filter x2 (Finset.Ico (x7 * x5) ((x7 + (1 : ℕ)) * x5))).card : ℝ) ≤ (↑x5 : ℝ) ^ ((1 : ℝ) - x3)) := by
  dsimp only
  obtain ⟨δ, hδ0, hδ1, T, hT⟩ := h₁
  refine ⟨δ, hδ0, hδ1, T, ?_⟩
  intro w hw j hjl hju
  obtain ⟨L, M, hLpos, hMmin, hVar⟩ := hT w hw j hjl hju
  let r : ℕ → ℕ := fun n =>
    ((Finset.range (n + (1 : ℕ))).filter (fun p : ℕ =>
      (Nat.Prime p ∧ (p + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧
      (Nat.Prime (n - p) ∧ (n - p + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)))).card
  let E : Finset ℕ :=
    (Finset.Ico (j * w) ((j + (1 : ℕ)) * w)).filter (fun n : ℕ => n % (6 : ℕ) = (4 : ℕ))
  have hcheb :
      ((E.filter (fun n : ℕ => r n = (0 : ℕ))).card : ℝ) * L ^ (2 : ℕ) ≤
        ∑ n ∈ E, ((r n : ℝ) - M n) ^ (2 : ℕ) :=
    h₂ E r M L hLpos hMmin
  have hle :
      ((E.filter (fun n : ℕ => r n = (0 : ℕ))).card : ℝ) * L ^ (2 : ℕ) ≤
        (w : ℝ) ^ ((1 : ℝ) - δ) * L ^ (2 : ℕ) := by
    calc
      ((E.filter (fun n : ℕ => r n = (0 : ℕ))).card : ℝ) * L ^ (2 : ℕ)
          ≤ ∑ n ∈ E, ((r n : ℝ) - M n) ^ (2 : ℕ) := hcheb
      _ ≤ L ^ (2 : ℕ) * (w : ℝ) ^ ((1 : ℝ) - δ) := hVar
      _ = (w : ℝ) ^ ((1 : ℝ) - δ) * L ^ (2 : ℕ) := mul_comm _ _
  have hbound :
      ((E.filter (fun n : ℕ => r n = (0 : ℕ))).card : ℝ) ≤ (w : ℝ) ^ ((1 : ℝ) - δ) :=
    le_of_mul_le_mul_right hle (pow_pos hLpos 2)
  have hcard :
      (Finset.filter (fun (x2 : ℕ) => x2 % (6 : ℕ) = (4 : ℕ) ∧
        {x3 ∈ Finset.range (x2 + (1 : ℕ)) |
          (Nat.Prime x3 ∧ (x3 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧
          (Nat.Prime (x2 - x3) ∧ (x2 - x3 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ))}.card = (0 : ℕ))
        (Finset.Ico (j * w) ((j + (1 : ℕ)) * w))).card =
      (E.filter (fun n : ℕ => r n = (0 : ℕ))).card := by
    congr 1
    ext n
    simp only [E, r, Finset.mem_filter, and_assoc]
  exact (congrArg (fun k : ℕ => (k : ℝ)) hcard).trans_le hbound
