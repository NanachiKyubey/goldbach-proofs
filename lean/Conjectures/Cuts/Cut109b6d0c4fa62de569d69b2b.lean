import Mathlib

-- child 1 zh: 短窗左半段中唯一素数加二幂表示的正比例下界。
-- child 1 en: Positive proportion of uniquely represented odd integers on the left half of each short window.
-- child 2 zh: 短窗右半段中唯一素数加二幂表示的正比例下界。
-- child 2 en: Positive proportion of uniquely represented odd integers on the right half of each short window.

theorem Conjectures.Cuts.Cut109b6d0c4fa62de569d69b2b
    (h₁ : ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → X ≤ H^2 → H ≤ X → c*(H:ℝ) ≤ (((Finset.Ico X (X + H/2)).filter (fun n : ℕ => Odd n ∧ (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card)=1)).card:ℝ))
    (h₂ : ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → X ≤ H^2 → H ≤ X → c*(H:ℝ) ≤ (((Finset.Ico (X + H/2) (X+H)).filter (fun n : ℕ => Odd n ∧ (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card)=1)).card:ℝ)) :
    (by
  classical
  exact let R := fun n : ℕ => ((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card; ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → X ≤ H^2 → H ≤ X → c*(H:ℝ) ≤ (((Finset.Ico X (X+H)).filter (fun n => Odd n ∧ R n=1)).card:ℝ)) := by
  classical
  intro R
  obtain ⟨c₁, hc₁, T₁, hT₁⟩ := h₁
  obtain ⟨c₂, hc₂, T₂, hT₂⟩ := h₂
  refine ⟨c₁ + c₂, by linarith, max T₁ T₂, ?_⟩
  intro X H hT hXH hHX
  have hXt1 : T₁ ≤ X := le_trans (le_max_left T₁ T₂) hT
  have hXt2 : T₂ ≤ X := le_trans (le_max_right T₁ T₂) hT
  have b1 := hT₁ X H hXt1 hXH hHX
  have b2 := hT₂ X H hXt2 hXH hHX
  have hR : ∀ n : ℕ, R n = (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card) := fun n => rfl
  simp only [hR]
  have hunion : Finset.Ico X (X+H) = Finset.Ico X (X + H/2) ∪ Finset.Ico (X + H/2) (X+H) := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_union]
    omega
  have hsplit : (Finset.Ico X (X+H)).filter (fun n : ℕ => Odd n ∧ (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card)=1) = (Finset.Ico X (X + H/2)).filter (fun n : ℕ => Odd n ∧ (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card)=1) ∪ (Finset.Ico (X + H/2) (X+H)).filter (fun n : ℕ => Odd n ∧ (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card)=1) := by
    rw [hunion, Finset.filter_union]
  have hdisj : Disjoint ((Finset.Ico X (X + H/2)).filter (fun n : ℕ => Odd n ∧ (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card)=1)) ((Finset.Ico (X + H/2) (X+H)).filter (fun n : ℕ => Odd n ∧ (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card)=1)) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn1 hn2
    omega
  have hcard : (((Finset.Ico X (X+H)).filter (fun n : ℕ => Odd n ∧ (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card)=1)).card : ℝ) = (((Finset.Ico X (X + H/2)).filter (fun n : ℕ => Odd n ∧ (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card)=1)).card : ℝ) + (((Finset.Ico (X + H/2) (X+H)).filter (fun n : ℕ => Odd n ∧ (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card)=1)).card : ℝ) := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    push_cast
    ring
  linarith [hcard, b1, b2]
