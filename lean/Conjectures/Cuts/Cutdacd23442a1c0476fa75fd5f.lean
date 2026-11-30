import Mathlib

-- child 1 zh: 子命题①：唯一表示短窗右半段的左半 Ico (X+H/2) (X+3H/4) 上，c·H 下界成立；右半 Ico (X+3H/4) (X+H) 上同样成立。
-- child 1 en: Child 1: the c*H lower bound holds on Ico (X+H/2) (X+3H/4); likewise on Ico (X+3H/4) (X+H).
-- child 2 zh: 两半下界相加即得父命题在 Ico (X+H/2) (X+H) 上的下界。
-- child 2 en: Adding the two half-bounds gives the parent bound on Ico (X+H/2) (X+H).

theorem Conjectures.Cuts.Cutdacd23442a1c0476fa75fd5f
    (h₁ : ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → X ≤ H^2 → H ≤ X → c*(H:ℝ) ≤ (((Finset.Ico (X + H/2) (X + 3*H/4)).filter (fun n : ℕ => Odd n ∧ (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card)=1)).card:ℝ))
    (h₂ : ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → X ≤ H^2 → H ≤ X → c*(H:ℝ) ≤ (((Finset.Ico (X + 3*H/4) (X+H)).filter (fun n : ℕ => Odd n ∧ (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card)=1)).card:ℝ)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 x4 : ℕ), x2 ≤ x3 → x3 ≤ x4 ^ (2 : ℕ) → x4 ≤ x3 → x1 * ↑x4 ≤ ↑{x8 ∈ Finset.Ico (x3 + x4 / (2 : ℕ)) (x3 + x4) | Odd x8 ∧ {x9 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x8) | Nat.Prime (x8 - (2 : ℕ) ^ x9)}.card = (1 : ℕ)}.card) := by
  classical
  obtain ⟨c₁, hc₁, T₁, hT₁⟩ := h₁
  obtain ⟨c₂, hc₂, T₂, hT₂⟩ := h₂
  refine ⟨c₁ + c₂, by linarith, max T₁ T₂, ?_⟩
  intro X H hT hXH hHX
  have hXt1 : T₁ ≤ X := le_trans (le_max_left T₁ T₂) hT
  have hXt2 : T₂ ≤ X := le_trans (le_max_right T₁ T₂) hT
  have b1 := hT₁ X H hXt1 hXH hHX
  have b2 := hT₂ X H hXt2 hXH hHX
  have hunion : Finset.Ico (X + H/2) (X+H) = Finset.Ico (X + H/2) (X + 3*H/4) ∪ Finset.Ico (X + 3*H/4) (X+H) := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_union]
    omega
  have hsplit : (Finset.Ico (X + H/2) (X+H)).filter (fun n : ℕ => Odd n ∧ (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card)=1) = (Finset.Ico (X + H/2) (X + 3*H/4)).filter (fun n : ℕ => Odd n ∧ (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card)=1) ∪ (Finset.Ico (X + 3*H/4) (X+H)).filter (fun n : ℕ => Odd n ∧ (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card)=1) := by
    rw [hunion, Finset.filter_union]
  have hdisj : Disjoint ((Finset.Ico (X + H/2) (X + 3*H/4)).filter (fun n : ℕ => Odd n ∧ (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card)=1)) ((Finset.Ico (X + 3*H/4) (X+H)).filter (fun n : ℕ => Odd n ∧ (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card)=1)) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn1 hn2
    omega
  have hcard : (((Finset.Ico (X + H/2) (X+H)).filter (fun n : ℕ => Odd n ∧ (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card)=1)).card : ℝ) = (((Finset.Ico (X + H/2) (X + 3*H/4)).filter (fun n : ℕ => Odd n ∧ (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card)=1)).card : ℝ) + (((Finset.Ico (X + 3*H/4) (X+H)).filter (fun n : ℕ => Odd n ∧ (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card)=1)).card : ℝ) := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    push_cast
    ring
  linarith [hcard, b1, b2]
