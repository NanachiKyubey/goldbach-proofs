import Mathlib

-- child 1 zh: 在窗口左半段上，落在给定同余类且缺少指定素数组的偶数个数不超过 C 乘以 H 再除以 (1+log X)^A。
-- child 1 en: On the left half-window the count of even n in the given class that miss the prescribed prime pair is at most C H over (1+log X)^A.
-- child 2 zh: 在窗口右半段上，同类例外个数有同样的界。
-- child 2 en: On the right half-window the same exceptional count obeys the same bound.

theorem Conjectures.Cuts.Cut3c4dfb2eb6ee7f70269cc6bb
    (h₁ : ∀ k : ℕ, ∀ ε : ℝ, 0<ε → ∀ A : ℕ, ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X:ℝ)^((7:ℝ)/120+ε) ≤ (H:ℝ) → ∀ a b d : ℕ, 1≤d → (d:ℝ)≤(1+Real.log (X:ℝ))^k → a<d → b<d → a.Coprime d → b.Coprime d → ((((Finset.Icc (X-H) (X - H/2)).filter (fun n : ℕ => Even n ∧ n % d = (a + b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ p % d = a ∧ (n-p) % d = b))).card:ℝ)) ≤ C*(H:ℝ)/(1+Real.log (X:ℝ))^A)
    (h₂ : ∀ k : ℕ, ∀ ε : ℝ, 0<ε → ∀ A : ℕ, ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X:ℝ)^((7:ℝ)/120+ε) ≤ (H:ℝ) → ∀ a b d : ℕ, 1≤d → (d:ℝ)≤(1+Real.log (X:ℝ))^k → a<d → b<d → a.Coprime d → b.Coprime d → ((((Finset.Icc (X - H/2 + 1) X).filter (fun n : ℕ => Even n ∧ n % d = (a + b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ p % d = a ∧ (n-p) % d = b))).card:ℝ)) ≤ C*(H:ℝ)/(1+Real.log (X:ℝ))^A) :
    (by
  classical
  exact ∀ k : ℕ, ∀ ε : ℝ, 0<ε → ∀ A : ℕ, ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X:ℝ)^((7:ℝ)/120+ε) ≤ (H:ℝ) → ∀ a b d : ℕ, 1≤d → (d:ℝ)≤(1+Real.log (X:ℝ))^k → a<d → b<d → a.Coprime d → b.Coprime d → (((Finset.Icc (X-H) X).filter (fun n : ℕ => Even n ∧ n % d = (a + b) % d ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ p % d = a ∧ q % d = b)).card:ℝ) ≤ C*(H:ℝ)/(1+Real.log (X:ℝ))^A) := by
  classical
  intro k ε hε A
  obtain ⟨C₁, hC₁, T₁, hT₁⟩ := h₁ k ε hε A
  obtain ⟨C₂, hC₂, T₂, hT₂⟩ := h₂ k ε hε A
  refine ⟨C₁ + C₂, by linarith, max T₁ T₂, ?_⟩
  intro X H hX hH hXH a b d hd hdk had hbd hca hcb
  have hXt1 : T₁ ≤ X := le_trans (le_max_left T₁ T₂) hX
  have hXt2 : T₂ ≤ X := le_trans (le_max_right T₁ T₂) hX
  have b1 := hT₁ X H hXt1 hH hXH a b d hd hdk had hbd hca hcb
  have b2 := hT₂ X H hXt2 hH hXH a b d hd hdk had hbd hca hcb
  have hex : ∀ n : ℕ, (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ p % d = a ∧ q % d = b) ↔
      (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ p % d = a ∧ (n-p) % d = b) := by
    intro n
    constructor
    · rintro ⟨p, q, hp, hq, hpq, hpa, hqb⟩
      have hle : p ≤ n := by omega
      have hnp : n - p = q := by omega
      refine ⟨p, Finset.mem_range.mpr (by omega), hp, ?_, hpa, ?_⟩
      · rw [hnp]; exact hq
      · rw [hnp]; exact hqb
    · rintro ⟨p, hp, hpp, hnp, hpa, hnpb⟩
      have hple : p ≤ n := by
        have := Finset.mem_range.mp hp
        omega
      exact ⟨p, n - p, hpp, hnp, by omega, hpa, hnpb⟩
  have hsub : ((Finset.Icc (X-H) X).filter (fun n : ℕ => Even n ∧ n % d = (a + b) % d ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ p % d = a ∧ q % d = b))) ⊆
      ((Finset.Icc (X-H) (X - H/2)).filter (fun n : ℕ => Even n ∧ n % d = (a + b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ p % d = a ∧ (n-p) % d = b))) ∪ ((Finset.Icc (X - H/2 + 1) X).filter (fun n : ℕ => Even n ∧ n % d = (a + b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ p % d = a ∧ (n-p) % d = b))) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
    obtain ⟨hmem, heven, hmod, hno⟩ := hn
    have hb : ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ p % d = a ∧ (n-p) % d = b) := fun hx => hno ((hex n).mpr hx)
    rcases Finset.mem_Icc.mp hmem with ⟨hlo, hhi⟩
    by_cases h : n ≤ X - H/2
    · exact Or.inl ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, heven, hmod, hb⟩
    · have hgt : X - H/2 < n := by omega
      exact Or.inr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, heven, hmod, hb⟩
  have hcard := Finset.card_le_card hsub
  have hcu := Finset.card_union_le ((Finset.Icc (X-H) (X - H/2)).filter (fun n : ℕ => Even n ∧ n % d = (a + b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ p % d = a ∧ (n-p) % d = b))) ((Finset.Icc (X - H/2 + 1) X).filter (fun n : ℕ => Even n ∧ n % d = (a + b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ p % d = a ∧ (n-p) % d = b)))
  have hnat : ((Finset.Icc (X-H) X).filter (fun n : ℕ => Even n ∧ n % d = (a + b) % d ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ p % d = a ∧ q % d = b))).card
      ≤ ((Finset.Icc (X-H) (X - H/2)).filter (fun n : ℕ => Even n ∧ n % d = (a + b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ p % d = a ∧ (n-p) % d = b))).card + ((Finset.Icc (X - H/2 + 1) X).filter (fun n : ℕ => Even n ∧ n % d = (a + b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ p % d = a ∧ (n-p) % d = b))).card := le_trans hcard hcu
  have hR : (((Finset.Icc (X-H) X).filter (fun n : ℕ => Even n ∧ n % d = (a + b) % d ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ p % d = a ∧ q % d = b))).card : ℝ)
      ≤ (((Finset.Icc (X-H) (X - H/2)).filter (fun n : ℕ => Even n ∧ n % d = (a + b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ p % d = a ∧ (n-p) % d = b))).card : ℝ) + (((Finset.Icc (X - H/2 + 1) X).filter (fun n : ℕ => Even n ∧ n % d = (a + b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ p % d = a ∧ (n-p) % d = b))).card : ℝ) := by
    exact_mod_cast hnat
  have b1' : (((Finset.Icc (X-H) (X - H/2)).filter (fun n : ℕ => Even n ∧ n % d = (a + b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ p % d = a ∧ (n-p) % d = b))).card : ℝ) ≤ C₁ * ((H:ℝ)/(1+Real.log (X:ℝ))^A) := by
    convert b1 using 2
    ring
  have b2' : (((Finset.Icc (X - H/2 + 1) X).filter (fun n : ℕ => Even n ∧ n % d = (a + b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ p % d = a ∧ (n-p) % d = b))).card : ℝ) ≤ C₂ * ((H:ℝ)/(1+Real.log (X:ℝ))^A) := by
    convert b2 using 2
    ring
  have hid : (C₁ + C₂) * ((H:ℝ)/(1+Real.log (X:ℝ))^A) = C₁ * ((H:ℝ)/(1+Real.log (X:ℝ))^A) + C₂ * ((H:ℝ)/(1+Real.log (X:ℝ))^A) := by ring
  have hkey : (((Finset.Icc (X-H) X).filter (fun n : ℕ => Even n ∧ n % d = (a + b) % d ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ p % d = a ∧ q % d = b))).card : ℝ) ≤ (C₁ + C₂) * ((H:ℝ)/(1+Real.log (X:ℝ))^A) := by
    linarith [hR, b1', b2', hid]
  calc (((Finset.Icc (X-H) X).filter (fun n : ℕ => Even n ∧ n % d = (a + b) % d ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ p % d = a ∧ q % d = b))).card : ℝ) ≤ (C₁ + C₂) * ((H:ℝ)/(1+Real.log (X:ℝ))^A) := hkey
    _ = (C₁ + C₂) * (H:ℝ) / (1+Real.log (X:ℝ))^A := by ring
