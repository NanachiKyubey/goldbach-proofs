import Mathlib

-- child 1 zh: 子命题①：分离指数带右半段的左半 Ico (X+X/2) (X+3X/4) 上，c·X 下界成立；右半 Ico (X+3X/4) (2X) 上同样成立。
-- child 1 en: Child 1: the c*X lower bound holds on Ico (X+X/2) (X+3X/4); likewise on Ico (X+3X/4) (2X).
-- child 2 zh: 两半下界相加即得父命题在 Ico (X+X/2) (2X) 上的下界。
-- child 2 en: Adding the two half-bounds gives the parent bound on Ico (X+X/2) (2X).

theorem Conjectures.Cuts.Cut02ba7400193d5fb5ad0a9d81
    (h₁ : ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → c*(X:ℝ) ≤ (((Finset.Ico (X + X/2) (X + 3*X/4)).filter (fun m : ℕ => Odd m ∧ 0 < ((((Finset.Icc 1 ((Nat.log 2 X / 2)/2)).filter (fun e => Nat.Prime (m-2^e))).card)) ∧ 0 < ((((Finset.Icc ((Nat.log 2 X / 2)/2 + 1) ((Nat.log 2 X / 2))).filter (fun e => Nat.Prime (m-2^e))).card)))).card:ℝ))
    (h₂ : ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → c*(X:ℝ) ≤ (((Finset.Ico (X + 3*X/4) (2*X)).filter (fun m : ℕ => Odd m ∧ 0 < ((((Finset.Icc 1 ((Nat.log 2 X / 2)/2)).filter (fun e => Nat.Prime (m-2^e))).card)) ∧ 0 < ((((Finset.Icc ((Nat.log 2 X / 2)/2 + 1) ((Nat.log 2 X / 2))).filter (fun e => Nat.Prime (m-2^e))).card)))).card:ℝ)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → x1 * ↑x3 ≤ ↑{x5 ∈ Finset.Ico (x3 + x3 / (2 : ℕ)) ((2 : ℕ) * x3) | Odd x5 ∧ (0 : ℕ) < {x6 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ)) | Nat.Prime (x5 - (2 : ℕ) ^ x6)}.card ∧ (0 : ℕ) < {x6 ∈ Finset.Icc (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ) + (1 : ℕ)) (Nat.log (2 : ℕ) x3 / (2 : ℕ)) | Nat.Prime (x5 - (2 : ℕ) ^ x6)}.card}.card) := by
  classical
  obtain ⟨c₁, hc₁, T₁, hT₁⟩ := h₁
  obtain ⟨c₂, hc₂, T₂, hT₂⟩ := h₂
  refine ⟨c₁ + c₂, by linarith, max T₁ T₂, ?_⟩
  intro X hX
  have hXt1 : T₁ ≤ X := le_trans (le_max_left T₁ T₂) hX
  have hXt2 : T₂ ≤ X := le_trans (le_max_right T₁ T₂) hX
  have b1 := hT₁ X hXt1
  have b2 := hT₂ X hXt2
  have hunion : Finset.Ico (X + X/2) (2*X) = Finset.Ico (X + X/2) (X + 3*X/4) ∪ Finset.Ico (X + 3*X/4) (2*X) := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_union]
    omega
  have hsplit : (Finset.Ico (X + X/2) (2*X)).filter (fun m : ℕ => Odd m ∧ 0 < ((((Finset.Icc 1 ((Nat.log 2 X / 2)/2)).filter (fun e => Nat.Prime (m-2^e))).card)) ∧ 0 < ((((Finset.Icc ((Nat.log 2 X / 2)/2 + 1) ((Nat.log 2 X / 2))).filter (fun e => Nat.Prime (m-2^e))).card))) = (Finset.Ico (X + X/2) (X + 3*X/4)).filter (fun m : ℕ => Odd m ∧ 0 < ((((Finset.Icc 1 ((Nat.log 2 X / 2)/2)).filter (fun e => Nat.Prime (m-2^e))).card)) ∧ 0 < ((((Finset.Icc ((Nat.log 2 X / 2)/2 + 1) ((Nat.log 2 X / 2))).filter (fun e => Nat.Prime (m-2^e))).card))) ∪ (Finset.Ico (X + 3*X/4) (2*X)).filter (fun m : ℕ => Odd m ∧ 0 < ((((Finset.Icc 1 ((Nat.log 2 X / 2)/2)).filter (fun e => Nat.Prime (m-2^e))).card)) ∧ 0 < ((((Finset.Icc ((Nat.log 2 X / 2)/2 + 1) ((Nat.log 2 X / 2))).filter (fun e => Nat.Prime (m-2^e))).card))) := by
    rw [hunion, Finset.filter_union]
  have hdisj : Disjoint ((Finset.Ico (X + X/2) (X + 3*X/4)).filter (fun m : ℕ => Odd m ∧ 0 < ((((Finset.Icc 1 ((Nat.log 2 X / 2)/2)).filter (fun e => Nat.Prime (m-2^e))).card)) ∧ 0 < ((((Finset.Icc ((Nat.log 2 X / 2)/2 + 1) ((Nat.log 2 X / 2))).filter (fun e => Nat.Prime (m-2^e))).card)))) ((Finset.Ico (X + 3*X/4) (2*X)).filter (fun m : ℕ => Odd m ∧ 0 < ((((Finset.Icc 1 ((Nat.log 2 X / 2)/2)).filter (fun e => Nat.Prime (m-2^e))).card)) ∧ 0 < ((((Finset.Icc ((Nat.log 2 X / 2)/2 + 1) ((Nat.log 2 X / 2))).filter (fun e => Nat.Prime (m-2^e))).card)))) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn1 hn2
    omega
  have hcard : (((Finset.Ico (X + X/2) (2*X)).filter (fun m : ℕ => Odd m ∧ 0 < ((((Finset.Icc 1 ((Nat.log 2 X / 2)/2)).filter (fun e => Nat.Prime (m-2^e))).card)) ∧ 0 < ((((Finset.Icc ((Nat.log 2 X / 2)/2 + 1) ((Nat.log 2 X / 2))).filter (fun e => Nat.Prime (m-2^e))).card)))).card : ℝ) = (((Finset.Ico (X + X/2) (X + 3*X/4)).filter (fun m : ℕ => Odd m ∧ 0 < ((((Finset.Icc 1 ((Nat.log 2 X / 2)/2)).filter (fun e => Nat.Prime (m-2^e))).card)) ∧ 0 < ((((Finset.Icc ((Nat.log 2 X / 2)/2 + 1) ((Nat.log 2 X / 2))).filter (fun e => Nat.Prime (m-2^e))).card)))).card : ℝ) + (((Finset.Ico (X + 3*X/4) (2*X)).filter (fun m : ℕ => Odd m ∧ 0 < ((((Finset.Icc 1 ((Nat.log 2 X / 2)/2)).filter (fun e => Nat.Prime (m-2^e))).card)) ∧ 0 < ((((Finset.Icc ((Nat.log 2 X / 2)/2 + 1) ((Nat.log 2 X / 2))).filter (fun e => Nat.Prime (m-2^e))).card)))).card : ℝ) := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    push_cast
    ring
  linarith [hcard, b1, b2]
