import Mathlib

-- child 1 zh: 子命题①：罗马诺夫短窗右半段的左四分之一 Ico (X+H/2) (X+3H/4) 上，13H ≤ 100·计数；右四分之一 Ico (X+3H/4) (X+H) 上同样成立。
-- child 1 en: Child 1: on Ico (X+H/2) (X+3H/4) of the short-window right half, 13H ≤ 100*count; likewise on Ico (X+3H/4) (X+H).
-- child 2 zh: 合并两半回到父命题 Ico (X+H/2) (X+H) 的同一界。
-- child 2 en: Combining both quarters returns the parent bound on Ico (X+H/2) (X+H).

theorem Conjectures.Cuts.Cutf9ad5aa98cea621a9564055c
    (h₁ : ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → X ≤ H^2 → H ≤ X → 13*H ≤ 100*((Finset.Ico (X + H/2) (X + 3*H/4)).filter (fun n : ℕ => Odd n ∧ 0 < (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card))).card)
    (h₂ : ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → X ≤ H^2 → H ≤ X → 13*H ≤ 100*((Finset.Ico (X + 3*H/4) (X+H)).filter (fun n : ℕ => Odd n ∧ 0 < (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card))).card) :
    (∃ (x1 : ℕ), ∀ (x2 x3 : ℕ), x1 ≤ x2 → x2 ≤ x3 ^ (2 : ℕ) → x3 ≤ x2 → (13 : ℕ) * x3 ≤ (100 : ℕ) * {x7 ∈ Finset.Ico (x2 + x3 / (2 : ℕ)) (x2 + x3) | Odd x7 ∧ (0 : ℕ) < {x8 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x7) | Nat.Prime (x7 - (2 : ℕ) ^ x8)}.card}.card) := by
  classical
  obtain ⟨T₁, hT₁⟩ := h₁
  obtain ⟨T₂, hT₂⟩ := h₂
  refine ⟨max T₁ T₂, ?_⟩
  intro X H hT hXH hHX
  have hXt1 : T₁ ≤ X := le_trans (le_max_left T₁ T₂) hT
  have hXt2 : T₂ ≤ X := le_trans (le_max_right T₁ T₂) hT
  have b1 := hT₁ X H hXt1 hXH hHX
  have b2 := hT₂ X H hXt2 hXH hHX
  have hunion : Finset.Ico (X + H/2) (X+H) = Finset.Ico (X + H/2) (X + 3*H/4) ∪ Finset.Ico (X + 3*H/4) (X+H) := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_union]
    omega
  have hsplit : (Finset.Ico (X + H/2) (X+H)).filter (fun n : ℕ => Odd n ∧ 0 < (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card)) = (Finset.Ico (X + H/2) (X + 3*H/4)).filter (fun n : ℕ => Odd n ∧ 0 < (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card)) ∪ (Finset.Ico (X + 3*H/4) (X+H)).filter (fun n : ℕ => Odd n ∧ 0 < (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card)) := by
    rw [hunion, Finset.filter_union]
  have hdisj : Disjoint ((Finset.Ico (X + H/2) (X + 3*H/4)).filter (fun n : ℕ => Odd n ∧ 0 < (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card))) ((Finset.Ico (X + 3*H/4) (X+H)).filter (fun n : ℕ => Odd n ∧ 0 < (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card))) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn1 hn2
    omega
  have hcard : ((Finset.Ico (X + H/2) (X+H)).filter (fun n : ℕ => Odd n ∧ 0 < (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card))).card = ((Finset.Ico (X + H/2) (X + 3*H/4)).filter (fun n : ℕ => Odd n ∧ 0 < (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card))).card + ((Finset.Ico (X + 3*H/4) (X+H)).filter (fun n : ℕ => Odd n ∧ 0 < (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card))).card := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
  omega
