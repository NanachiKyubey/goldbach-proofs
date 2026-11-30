import Mathlib

-- child 1 zh: 短窗左半段中素数加二幂表示的正密度下界。
-- child 1 en: Positive density of prime plus power of two representations on the left half of each short window.
-- child 2 zh: 短窗右半段中素数加二幂表示的正密度下界。
-- child 2 en: Positive density of prime plus power of two representations on the right half of each short window.

theorem Conjectures.Cuts.Cut2d5347170d67abb84079127e
    (h₁ : ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → X ≤ H^2 → H ≤ X → 13*H ≤ 100*((Finset.Ico X (X + H/2)).filter (fun n : ℕ => Odd n ∧ 0 < (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card))).card)
    (h₂ : ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → X ≤ H^2 → H ≤ X → 13*H ≤ 100*((Finset.Ico (X + H/2) (X+H)).filter (fun n : ℕ => Odd n ∧ 0 < (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card))).card) :
    (by
  classical
  exact let R := fun n : ℕ => ((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card; ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → X ≤ H^2 → H ≤ X → 13*H ≤ 100*((Finset.Ico X (X+H)).filter (fun n => Odd n ∧ 0 < R n)).card) := by
  classical
  intro R
  obtain ⟨T₁, hT₁⟩ := h₁
  obtain ⟨T₂, hT₂⟩ := h₂
  refine ⟨max T₁ T₂, ?_⟩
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
  have hsplit : (Finset.Ico X (X+H)).filter (fun n : ℕ => Odd n ∧ 0 < (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card)) = (Finset.Ico X (X + H/2)).filter (fun n : ℕ => Odd n ∧ 0 < (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card)) ∪ (Finset.Ico (X + H/2) (X+H)).filter (fun n : ℕ => Odd n ∧ 0 < (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card)) := by
    rw [hunion, Finset.filter_union]
  have hdisj : Disjoint ((Finset.Ico X (X + H/2)).filter (fun n : ℕ => Odd n ∧ 0 < (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card))) ((Finset.Ico (X + H/2) (X+H)).filter (fun n : ℕ => Odd n ∧ 0 < (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card))) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn1 hn2
    omega
  have hcard : ((Finset.Ico X (X+H)).filter (fun n : ℕ => Odd n ∧ 0 < (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card))).card = ((Finset.Ico X (X + H/2)).filter (fun n : ℕ => Odd n ∧ 0 < (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card))).card + ((Finset.Ico (X + H/2) (X+H)).filter (fun n : ℕ => Odd n ∧ 0 < (((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card))).card := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
  omega
