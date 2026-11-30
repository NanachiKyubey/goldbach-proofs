import Mathlib

-- child 1 zh: 在窗口左半段上，带中心素数对约束的哥猜例外个数不超过 C 乘以 H 再除以 (1+log X)^A。
-- child 1 en: On the left half-window the centred prime-pair exceptional count is at most C H over (1+log X)^A.
-- child 2 zh: 在窗口右半段上，同类例外个数有同样的界。
-- child 2 en: On the right half-window the same exceptional count obeys the same bound.

theorem Conjectures.Cuts.Cutcc8632ebca8d4fcf233ac1f7
    (h₁ : ∀ ε : ℝ, 0<ε → ∀ A : ℕ, ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X:ℝ)^((7:ℝ)/120+ε) ≤ (H:ℝ) → ((((Finset.Icc (X-H) (X - H/2)).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (Nat.dist p (n-p))^4 ≤ n^3))).card:ℝ)) ≤ C*(H:ℝ)/(1+Real.log (X:ℝ))^A)
    (h₂ : ∀ ε : ℝ, 0<ε → ∀ A : ℕ, ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X:ℝ)^((7:ℝ)/120+ε) ≤ (H:ℝ) → ((((Finset.Icc (X - H/2 + 1) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (Nat.dist p (n-p))^4 ≤ n^3))).card:ℝ)) ≤ C*(H:ℝ)/(1+Real.log (X:ℝ))^A) :
    (by
  classical
  exact ∀ ε : ℝ, 0<ε → ∀ A : ℕ, ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X:ℝ)^((7:ℝ)/120+ε) ≤ (H:ℝ) → (((Finset.Icc (X-H) X).filter (fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ (Nat.dist p q)^4≤n^3)).card:ℝ) ≤ C*(H:ℝ)/(1+Real.log (X:ℝ))^A) := by
  classical
  intro ε hε A
  obtain ⟨C₁, hC₁, T₁, hT₁⟩ := h₁ ε hε A
  obtain ⟨C₂, hC₂, T₂, hT₂⟩ := h₂ ε hε A
  refine ⟨C₁ + C₂, by linarith, max T₁ T₂, ?_⟩
  intro X H hX hH hXH
  have hXt1 : T₁ ≤ X := le_trans (le_max_left T₁ T₂) hX
  have hXt2 : T₂ ≤ X := le_trans (le_max_right T₁ T₂) hX
  have b1 := hT₁ X H hXt1 hH hXH
  have b2 := hT₂ X H hXt2 hH hXH
  have hex : ∀ n : ℕ, (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ (Nat.dist p q)^4 ≤ n^3) ↔
      (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (Nat.dist p (n-p))^4 ≤ n^3) := by
    intro n
    constructor
    · rintro ⟨p, q, hp, hq, hpq, hd⟩
      have hle : p ≤ n := by omega
      have hnp : n - p = q := by omega
      refine ⟨p, Finset.mem_range.mpr (by omega), hp, ?_, ?_⟩
      · rw [hnp]; exact hq
      · rw [hnp]; exact hd
    · rintro ⟨p, hp, hpp, hnp, hd⟩
      have hple : p ≤ n := by
        have := Finset.mem_range.mp hp
        omega
      exact ⟨p, n - p, hpp, hnp, by omega, hd⟩
  have hsub : ((Finset.Icc (X-H) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ (Nat.dist p q)^4≤n^3))) ⊆
      ((Finset.Icc (X-H) (X - H/2)).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (Nat.dist p (n-p))^4 ≤ n^3))) ∪ ((Finset.Icc (X - H/2 + 1) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (Nat.dist p (n-p))^4 ≤ n^3))) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
    obtain ⟨hmem, heven, hno⟩ := hn
    have hb : ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (Nat.dist p (n-p))^4 ≤ n^3) := fun hx => hno ((hex n).mpr hx)
    rcases Finset.mem_Icc.mp hmem with ⟨hlo, hhi⟩
    by_cases h : n ≤ X - H/2
    · exact Or.inl ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, heven, hb⟩
    · have hgt : X - H/2 < n := by omega
      exact Or.inr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, heven, hb⟩
  have hcard := Finset.card_le_card hsub
  have hcu := Finset.card_union_le ((Finset.Icc (X-H) (X - H/2)).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (Nat.dist p (n-p))^4 ≤ n^3))) ((Finset.Icc (X - H/2 + 1) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (Nat.dist p (n-p))^4 ≤ n^3)))
  have hnat : ((Finset.Icc (X-H) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ (Nat.dist p q)^4≤n^3))).card
      ≤ ((Finset.Icc (X-H) (X - H/2)).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (Nat.dist p (n-p))^4 ≤ n^3))).card + ((Finset.Icc (X - H/2 + 1) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (Nat.dist p (n-p))^4 ≤ n^3))).card := le_trans hcard hcu
  have hR : (((Finset.Icc (X-H) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ (Nat.dist p q)^4≤n^3))).card : ℝ)
      ≤ (((Finset.Icc (X-H) (X - H/2)).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (Nat.dist p (n-p))^4 ≤ n^3))).card : ℝ) + (((Finset.Icc (X - H/2 + 1) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (Nat.dist p (n-p))^4 ≤ n^3))).card : ℝ) := by
    exact_mod_cast hnat
  have b1' : (((Finset.Icc (X-H) (X - H/2)).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (Nat.dist p (n-p))^4 ≤ n^3))).card : ℝ) ≤ C₁ * ((H:ℝ)/(1+Real.log (X:ℝ))^A) := by
    convert b1 using 2
    ring
  have b2' : (((Finset.Icc (X - H/2 + 1) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (Nat.dist p (n-p))^4 ≤ n^3))).card : ℝ) ≤ C₂ * ((H:ℝ)/(1+Real.log (X:ℝ))^A) := by
    convert b2 using 2
    ring
  have hid : (C₁ + C₂) * ((H:ℝ)/(1+Real.log (X:ℝ))^A) = C₁ * ((H:ℝ)/(1+Real.log (X:ℝ))^A) + C₂ * ((H:ℝ)/(1+Real.log (X:ℝ))^A) := by ring
  have hkey : (((Finset.Icc (X-H) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ (Nat.dist p q)^4≤n^3))).card : ℝ) ≤ (C₁ + C₂) * ((H:ℝ)/(1+Real.log (X:ℝ))^A) := by
    linarith [hR, b1', b2', hid]
  calc (((Finset.Icc (X-H) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ (Nat.dist p q)^4≤n^3))).card : ℝ) ≤ (C₁ + C₂) * ((H:ℝ)/(1+Real.log (X:ℝ))^A) := hkey
    _ = (C₁ + C₂) * (H:ℝ) / (1+Real.log (X:ℝ))^A := by ring
