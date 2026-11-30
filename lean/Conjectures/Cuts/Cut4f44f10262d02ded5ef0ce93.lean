import Mathlib

-- child 1 zh: 子命题①：罗马诺夫短窗左半段的左四分之一 Ico X (X+H/4) 上，13H ≤ 100·计数。子命题②：右四分之一 Ico (X+H/4) (X+H/2) 上同样成立。
-- child 1 en: Child 1: on the left quarter Ico X (X+H/4) of the short-window left half, 13H ≤ 100*count. Child 2: same on Ico (X+H/4) (X+H/2).
-- child 2 zh: 合并两半即得父命题 Ico X (X+H/2) 上的 13H ≤ 100·计数。
-- child 2 en: Combining both quarters yields the parent bound on Ico X (X+H/2).

theorem Conjectures.Cuts.Cut4f44f10262d02ded5ef0ce93
    (h₁ : ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → X ≤ H^2 → H ≤ X → 13*H ≤ 100*((Finset.Ico X (X + H/4)).filter (fun n : ℕ => Odd n ∧ 0 < (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card))).card)
    (h₂ : ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → X ≤ H^2 → H ≤ X → 13*H ≤ 100*((Finset.Ico (X + H/4) (X + H/2)).filter (fun n : ℕ => Odd n ∧ 0 < (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card))).card) :
    (∃ (x1 : ℕ), ∀ (x2 x3 : ℕ), x1 ≤ x2 → x2 ≤ x3 ^ (2 : ℕ) → x3 ≤ x2 → (13 : ℕ) * x3 ≤ (100 : ℕ) * {x7 ∈ Finset.Ico x2 (x2 + x3 / (2 : ℕ)) | Odd x7 ∧ (0 : ℕ) < {x8 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x7) | Nat.Prime (x7 - (2 : ℕ) ^ x8)}.card}.card) := by
  classical
  obtain ⟨T₁, hT₁⟩ := h₁
  obtain ⟨T₂, hT₂⟩ := h₂
  refine ⟨max T₁ T₂, ?_⟩
  intro X H hT hXH hHX
  have hXt1 : T₁ ≤ X := le_trans (le_max_left T₁ T₂) hT
  have hXt2 : T₂ ≤ X := le_trans (le_max_right T₁ T₂) hT
  have b1 := hT₁ X H hXt1 hXH hHX
  have b2 := hT₂ X H hXt2 hXH hHX
  have hunion : Finset.Ico X (X + H/2) = Finset.Ico X (X + H/4) ∪ Finset.Ico (X + H/4) (X + H/2) := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_union]
    omega
  have hsplit : (Finset.Ico X (X + H/2)).filter (fun n : ℕ => Odd n ∧ 0 < (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card)) = (Finset.Ico X (X + H/4)).filter (fun n : ℕ => Odd n ∧ 0 < (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card)) ∪ (Finset.Ico (X + H/4) (X + H/2)).filter (fun n : ℕ => Odd n ∧ 0 < (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card)) := by
    rw [hunion, Finset.filter_union]
  have hdisj : Disjoint ((Finset.Ico X (X + H/4)).filter (fun n : ℕ => Odd n ∧ 0 < (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card))) ((Finset.Ico (X + H/4) (X + H/2)).filter (fun n : ℕ => Odd n ∧ 0 < (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card))) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn1 hn2
    omega
  have hcard : ((Finset.Ico X (X + H/2)).filter (fun n : ℕ => Odd n ∧ 0 < (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card))).card = ((Finset.Ico X (X + H/4)).filter (fun n : ℕ => Odd n ∧ 0 < (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card))).card + ((Finset.Ico (X + H/4) (X + H/2)).filter (fun n : ℕ => Odd n ∧ 0 < (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card))).card := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
  omega
