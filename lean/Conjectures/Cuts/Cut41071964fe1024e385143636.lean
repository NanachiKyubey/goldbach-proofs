import Mathlib

-- child 1 zh: 倍增区间左半段中分离指数带素数加二幂表示的正比例下界。
-- child 1 en: Positive proportion of separated-band prime-plus-two-power representations on the left half of each dyadic interval.
-- child 2 zh: 倍增区间右半段中分离指数带素数加二幂表示的正比例下界。
-- child 2 en: Positive proportion of separated-band prime-plus-two-power representations on the right half of each dyadic interval.

theorem Conjectures.Cuts.Cut41071964fe1024e385143636
    (h₁ : ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → c*(X:ℝ) ≤ (((Finset.Ico X (X + X/2)).filter (fun m : ℕ => Odd m ∧ 0 < ((((Finset.Icc 1 ((Nat.log 2 X / 2)/2)).filter (fun e => Nat.Prime (m-2^e))).card)) ∧ 0 < ((((Finset.Icc ((Nat.log 2 X / 2)/2 + 1) ((Nat.log 2 X / 2))).filter (fun e => Nat.Prime (m-2^e))).card)))).card:ℝ))
    (h₂ : ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → c*(X:ℝ) ≤ (((Finset.Ico (X + X/2) (2*X)).filter (fun m : ℕ => Odd m ∧ 0 < ((((Finset.Icc 1 ((Nat.log 2 X / 2)/2)).filter (fun e => Nat.Prime (m-2^e))).card)) ∧ 0 < ((((Finset.Icc ((Nat.log 2 X / 2)/2 + 1) ((Nat.log 2 X / 2))).filter (fun e => Nat.Prime (m-2^e))).card)))).card:ℝ)) :
    (by
  classical
  exact let J := fun a b m : ℕ => ((Finset.Icc a b).filter (fun e => Nat.Prime (m-2^e))).card; ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ X ≥ T, let L := Nat.log 2 X / 2; c*(X:ℝ) ≤ (((Finset.Ico X (2*X)).filter (fun m => Odd m ∧ 0<J 1 (L/2) m ∧ 0<J (L/2+1) L m)).card:ℝ)) := by
  classical
  intro J
  obtain ⟨c₁, hc₁, T₁, hT₁⟩ := h₁
  obtain ⟨c₂, hc₂, T₂, hT₂⟩ := h₂
  refine ⟨c₁ + c₂, by linarith, max T₁ T₂, ?_⟩
  intro X hX
  have hXt1 : T₁ ≤ X := le_trans (le_max_left T₁ T₂) hX
  have hXt2 : T₂ ≤ X := le_trans (le_max_right T₁ T₂) hX
  have b1 := hT₁ X hXt1
  have b2 := hT₂ X hXt2
  dsimp only
  have hJ : ∀ a b m : ℕ, J a b m = ((Finset.Icc a b).filter (fun e => Nat.Prime (m-2^e))).card := fun a b m => rfl
  simp only [hJ]
  have hunion : Finset.Ico X (2*X) = Finset.Ico X (X + X/2) ∪ Finset.Ico (X + X/2) (2*X) := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_union]
    omega
  have hsplit : (Finset.Ico X (2*X)).filter (fun m : ℕ => Odd m ∧ 0 < ((((Finset.Icc 1 ((Nat.log 2 X / 2)/2)).filter (fun e => Nat.Prime (m-2^e))).card)) ∧ 0 < ((((Finset.Icc ((Nat.log 2 X / 2)/2 + 1) ((Nat.log 2 X / 2))).filter (fun e => Nat.Prime (m-2^e))).card))) = (Finset.Ico X (X + X/2)).filter (fun m : ℕ => Odd m ∧ 0 < ((((Finset.Icc 1 ((Nat.log 2 X / 2)/2)).filter (fun e => Nat.Prime (m-2^e))).card)) ∧ 0 < ((((Finset.Icc ((Nat.log 2 X / 2)/2 + 1) ((Nat.log 2 X / 2))).filter (fun e => Nat.Prime (m-2^e))).card))) ∪ (Finset.Ico (X + X/2) (2*X)).filter (fun m : ℕ => Odd m ∧ 0 < ((((Finset.Icc 1 ((Nat.log 2 X / 2)/2)).filter (fun e => Nat.Prime (m-2^e))).card)) ∧ 0 < ((((Finset.Icc ((Nat.log 2 X / 2)/2 + 1) ((Nat.log 2 X / 2))).filter (fun e => Nat.Prime (m-2^e))).card))) := by
    rw [hunion, Finset.filter_union]
  have hdisj : Disjoint ((Finset.Ico X (X + X/2)).filter (fun m : ℕ => Odd m ∧ 0 < ((((Finset.Icc 1 ((Nat.log 2 X / 2)/2)).filter (fun e => Nat.Prime (m-2^e))).card)) ∧ 0 < ((((Finset.Icc ((Nat.log 2 X / 2)/2 + 1) ((Nat.log 2 X / 2))).filter (fun e => Nat.Prime (m-2^e))).card)))) ((Finset.Ico (X + X/2) (2*X)).filter (fun m : ℕ => Odd m ∧ 0 < ((((Finset.Icc 1 ((Nat.log 2 X / 2)/2)).filter (fun e => Nat.Prime (m-2^e))).card)) ∧ 0 < ((((Finset.Icc ((Nat.log 2 X / 2)/2 + 1) ((Nat.log 2 X / 2))).filter (fun e => Nat.Prime (m-2^e))).card)))) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn1 hn2
    omega
  have hcard : (((Finset.Ico X (2*X)).filter (fun m : ℕ => Odd m ∧ 0 < ((((Finset.Icc 1 ((Nat.log 2 X / 2)/2)).filter (fun e => Nat.Prime (m-2^e))).card)) ∧ 0 < ((((Finset.Icc ((Nat.log 2 X / 2)/2 + 1) ((Nat.log 2 X / 2))).filter (fun e => Nat.Prime (m-2^e))).card)))).card : ℝ) = (((Finset.Ico X (X + X/2)).filter (fun m : ℕ => Odd m ∧ 0 < ((((Finset.Icc 1 ((Nat.log 2 X / 2)/2)).filter (fun e => Nat.Prime (m-2^e))).card)) ∧ 0 < ((((Finset.Icc ((Nat.log 2 X / 2)/2 + 1) ((Nat.log 2 X / 2))).filter (fun e => Nat.Prime (m-2^e))).card)))).card : ℝ) + (((Finset.Ico (X + X/2) (2*X)).filter (fun m : ℕ => Odd m ∧ 0 < ((((Finset.Icc 1 ((Nat.log 2 X / 2)/2)).filter (fun e => Nat.Prime (m-2^e))).card)) ∧ 0 < ((((Finset.Icc ((Nat.log 2 X / 2)/2 + 1) ((Nat.log 2 X / 2))).filter (fun e => Nat.Prime (m-2^e))).card)))).card : ℝ) := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    push_cast
    ring
  linarith [hcard, b1, b2]
