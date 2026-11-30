import Mathlib

-- child 1 zh: 区间左半段中指定剩余类的双陈表示例外数为幂节省。
-- child 1 en: On the left half, exceptions for two-Chen representations in prescribed residue classes stay power-sparse.
-- child 2 zh: 区间右半段中指定剩余类的双陈表示例外数为幂节省。
-- child 2 en: On the right half, exceptions for two-Chen representations in prescribed residue classes stay power-sparse.

theorem Conjectures.Cuts.Cutb20f070a6ed3d398672f49af
    (h₁ : ∀ k : ℕ, ∃ T : ℕ, ∀ X : ℕ, T ≤ X → ∀ d a b : ℕ, 1 ≤ d → d.Coprime 6 → (d:ℝ) ≤ (Real.log (X:ℝ))^k → a < d → b < d → Nat.Coprime (a*(a+2)*b*(b+2)) d → (((Finset.Icc X (X + X/2)).filter (fun n : ℕ => n % 6 = 4 ∧ n % d = (a+b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ p % d = a ∧ (n-p) % d = b))).card : ℝ) ≤ (1/2)*((X:ℝ)/(d:ℝ))^((1:ℝ)-1/2))
    (h₂ : ∀ k : ℕ, ∃ T : ℕ, ∀ X : ℕ, T ≤ X → ∀ d a b : ℕ, 1 ≤ d → d.Coprime 6 → (d:ℝ) ≤ (Real.log (X:ℝ))^k → a < d → b < d → Nat.Coprime (a*(a+2)*b*(b+2)) d → (((Finset.Icc (X + X/2 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ n % d = (a+b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ p % d = a ∧ (n-p) % d = b))).card : ℝ) ≤ (1/2)*((X:ℝ)/(d:ℝ))^((1:ℝ)-1/2)) :
    (by
  classical
  let chen := fun p : ℕ => Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2
  exact ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → ∀ d a b : ℕ, 1 ≤ d → d.Coprime 6 → (d:ℝ) ≤ (Real.log (X:ℝ))^k → a < d → b < d → Nat.Coprime (a*(a+2)*b*(b+2)) d →
    let bad := fun n : ℕ => n % 6=4 ∧ n % d=(a+b)%d ∧ ¬ ∃ p q : ℕ, chen p ∧ chen q ∧ p+q=n ∧ p % d=a ∧ q % d=b
    (((Finset.Icc X (2*X)).filter bad).card:ℝ) ≤ ((X:ℝ)/(d:ℝ))^(1-δ)) := by
  classical
  intro chen k
  obtain ⟨T₁, hT₁⟩ := h₁ k
  obtain ⟨T₂, hT₂⟩ := h₂ k
  refine ⟨1/2, by norm_num, by norm_num, max T₁ T₂, ?_⟩
  intro X hX d a b hd hdc hdlog ha hb hcop
  dsimp only
  have hXt1 : T₁ ≤ X := le_trans (le_max_left T₁ T₂) hX
  have hXt2 : T₂ ≤ X := le_trans (le_max_right T₁ T₂) hX
  have b1 := hT₁ X hXt1 d a b hd hdc hdlog ha hb hcop
  have b2 := hT₂ X hXt2 d a b hd hdc hdlog ha hb hcop
  have hchp : ∀ p : ℕ, chen p ↔ (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) := fun p => Iff.rfl
  have hex2 : ∀ n : ℕ, (∃ p q : ℕ, chen p ∧ chen q ∧ p+q=n ∧ p % d = a ∧ q % d = b) ↔ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ p % d = a ∧ (n-p) % d = b) := by
    intro n
    constructor
    · rintro ⟨p, q, hp, hq, hpq, hpa, hqb⟩
      have hq2 : 2 ≤ q := ((hchp q).mp hq).1.two_le
      have hnp : n - p = q := by omega
      refine ⟨p, Finset.mem_range.mpr (by omega), (hchp p).mp hp, ?_, hpa, ?_⟩
      · rw [hnp]; exact (hchp q).mp hq
      · rw [hnp]; exact hqb
    · rintro ⟨p, hp, hpp, hqq, hpa, hqb⟩
      have hple := Finset.mem_range.mp hp
      exact ⟨p, n - p, (hchp p).mpr hpp, (hchp (n-p)).mpr hqq, by omega, hpa, hqb⟩
  have hch : ∀ n : ℕ, (n % 6 = 4 ∧ n % d = (a+b) % d ∧ ¬ (∃ p q : ℕ, chen p ∧ chen q ∧ p+q=n ∧ p % d = a ∧ q % d = b)) ↔
      (n % 6 = 4 ∧ n % d = (a+b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ p % d = a ∧ (n-p) % d = b)) := by
    intro n
    constructor
    · rintro ⟨h6, hnd, hc⟩
      exact ⟨h6, hnd, fun hx => hc ((hex2 n).mpr hx)⟩
    · rintro ⟨h6, hnd, hc⟩
      exact ⟨h6, hnd, fun hx => hc ((hex2 n).mp hx)⟩
  have hff : (Finset.Icc X (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ n % d = (a+b) % d ∧ ¬ (∃ p q : ℕ, chen p ∧ chen q ∧ p+q=n ∧ p % d = a ∧ q % d = b)) = (Finset.Icc X (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ n % d = (a+b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ p % d = a ∧ (n-p) % d = b)) := by
    ext n
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, (hch n).mp h.2⟩, fun h => ⟨h.1, (hch n).mpr h.2⟩⟩
  rw [hff]
  have hunion : Finset.Icc X (2*X) = Finset.Icc X (X + X/2) ∪ Finset.Icc (X + X/2 + 1) (2*X) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hsplit : (Finset.Icc X (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ n % d = (a+b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ p % d = a ∧ (n-p) % d = b))
      = (Finset.Icc X (X + X/2)).filter (fun n : ℕ => n % 6 = 4 ∧ n % d = (a+b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ p % d = a ∧ (n-p) % d = b)) ∪ (Finset.Icc (X + X/2 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ n % d = (a+b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ p % d = a ∧ (n-p) % d = b)) := by
    rw [hunion, Finset.filter_union]
  have hcard : ((Finset.Icc X (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ n % d = (a+b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ p % d = a ∧ (n-p) % d = b))).card
      ≤ ((Finset.Icc X (X + X/2)).filter (fun n : ℕ => n % 6 = 4 ∧ n % d = (a+b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ p % d = a ∧ (n-p) % d = b))).card + ((Finset.Icc (X + X/2 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ n % d = (a+b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ p % d = a ∧ (n-p) % d = b))).card := by
    rw [hsplit]
    exact Finset.card_union_le _ _
  have hR : (((Finset.Icc X (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ n % d = (a+b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ p % d = a ∧ (n-p) % d = b))).card : ℝ)
      ≤ (((Finset.Icc X (X + X/2)).filter (fun n : ℕ => n % 6 = 4 ∧ n % d = (a+b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ p % d = a ∧ (n-p) % d = b))).card : ℝ) + (((Finset.Icc (X + X/2 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ n % d = (a+b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ p % d = a ∧ (n-p) % d = b))).card : ℝ) := by
    exact_mod_cast hcard
  have h2E : (1/2)*((X:ℝ)/(d:ℝ))^((1:ℝ)-1/2) + (1/2)*((X:ℝ)/(d:ℝ))^((1:ℝ)-1/2) = ((X:ℝ)/(d:ℝ))^((1:ℝ)-1/2) := by ring
  have hsum : (((Finset.Icc X (X + X/2)).filter (fun n : ℕ => n % 6 = 4 ∧ n % d = (a+b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ p % d = a ∧ (n-p) % d = b))).card : ℝ) + (((Finset.Icc (X + X/2 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ n % d = (a+b) % d ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ p % d = a ∧ (n-p) % d = b))).card : ℝ) ≤ ((X:ℝ)/(d:ℝ))^((1:ℝ)-1/2) := by
    linarith [b1, b2, h2E]
  exact le_trans hR hsum
