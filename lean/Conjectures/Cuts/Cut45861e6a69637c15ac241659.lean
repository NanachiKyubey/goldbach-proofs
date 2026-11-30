import Mathlib
import Conjectures.Goldbach.FrontierUncondDeepSecondMoment

-- child 1 zh: 二进区间左半 Icc X (X + X/2) 上，偶数目标的次弧负贡献平方和至多为 C 乘以 X 的 18/7 加 e 次幂。
-- child 1 en: On the left half Icc X (X + X/2) of the dyadic block, the squared negative minor-arc contributions of the even targets are at most C times X to the power 18/7 plus e.
-- child 2 zh: 二进区间右半 Icc (X + X/2 + 1) (2X) 上，同一估计成立。
-- child 2 en: On the right half Icc (X + X/2 + 1) (2X) of the dyadic block, the same bound holds.

theorem Conjectures.Cuts.Cut45861e6a69637c15ac241659
    (h₁ : have w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k:ℝ) else 0; have E : ℝ → ℂ := fun x => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); have S : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun n w t => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); have Q : ℕ → ℕ := fun n => (Nat.log 2 (n+2))^2; have arcs : ℕ → Set ℝ := fun n => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; have f : ℕ → ℝ → ℂ := fun n t => (S n w t)^2*E (-(n:ℝ)*t); have major : ℕ → ℂ := fun n => intervalIntegral (fun t => (arcs n).indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume; have minor : ℕ → ℝ := fun n => (intervalIntegral (fun t => (arcs n)ᶜ.indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume).re; ∀ e : ℝ, 0 < e → ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ X : ℕ, N ≤ X → (Finset.sum ((Finset.Icc X (X + X/2)).filter Even) (fun n => (max 0 (-minor n))^2)) ≤ C * (X:ℝ) ^ (18/7 + e))
    (h₂ : have w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k:ℝ) else 0; have E : ℝ → ℂ := fun x => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); have S : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun n w t => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); have Q : ℕ → ℕ := fun n => (Nat.log 2 (n+2))^2; have arcs : ℕ → Set ℝ := fun n => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; have f : ℕ → ℝ → ℂ := fun n t => (S n w t)^2*E (-(n:ℝ)*t); have major : ℕ → ℂ := fun n => intervalIntegral (fun t => (arcs n).indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume; have minor : ℕ → ℝ := fun n => (intervalIntegral (fun t => (arcs n)ᶜ.indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume).re; ∀ e : ℝ, 0 < e → ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ X : ℕ, N ≤ X → (Finset.sum ((Finset.Icc (X + X/2 + 1) (2*X)).filter Even) (fun n => (max 0 (-minor n))^2)) ≤ C * (X:ℝ) ^ (18/7 + e))
    : (let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let f := fun (n : ℕ) (t : ℝ) => (S n w t)^2*E (-(n:ℝ)*t); let major := fun n : ℕ => intervalIntegral (fun t => (arcs n).indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume; let minor := fun n : ℕ => (intervalIntegral (fun t => (arcs n)ᶜ.indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume).re; ∀ e : ℝ, 0 < e → ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ X : ℕ, N ≤ X → (Finset.sum ((Finset.Icc X (2*X)).filter Even) (fun n => (max 0 (-minor n))^2)) ≤ C * (X:ℝ) ^ (18/7 + e)) := by
  intro w E S Q arcs f major minor
  intro e he
  obtain ⟨C₁, N₁, hC₁, h₁⟩ := h₁ e he
  obtain ⟨C₂, N₂, hC₂, h₂⟩ := h₂ e he
  refine ⟨C₁ + C₂, max (max N₁ N₂) 2, add_pos hC₁ hC₂, ?_⟩
  intro X hX
  have hX₁ : N₁ ≤ X := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left (max N₁ N₂) 2)) hX
  have hX₂ : N₂ ≤ X := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left (max N₁ N₂) 2)) hX
  have b1 := h₁ X hX₁
  have b2 := h₂ X hX₂
  have hdisj : Disjoint ((Finset.Icc X (X + X/2)).filter Even) ((Finset.Icc (X + X/2 + 1) (2*X)).filter Even) := by
    rw [Finset.disjoint_left]
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha ⊢
    intro hb
    obtain ⟨⟨_, h2⟩, _⟩ := ha
    obtain ⟨⟨h4, _⟩, _⟩ := hb
    omega
  have hunion : ((Finset.Icc X (2*X)).filter Even) = ((Finset.Icc X (X + X/2)).filter Even) ∪ ((Finset.Icc (X + X/2 + 1) (2*X)).filter Even) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc]
    constructor
    · intro hA
      obtain ⟨⟨h1, h2⟩, h3⟩ := hA
      by_cases hc : n ≤ X + X/2
      · exact Or.inl ⟨⟨h1, hc⟩, h3⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, h3⟩
    · intro h
      rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
      · exact ⟨⟨h1, by omega⟩, h3⟩
      · exact ⟨⟨by omega, h2⟩, h3⟩
  have key : (Finset.sum ((Finset.Icc X (2*X)).filter Even) (fun n => (max 0 (-minor n))^2))
      = (Finset.sum ((Finset.Icc X (X + X/2)).filter Even) (fun n => (max 0 (-minor n))^2))
        + (Finset.sum ((Finset.Icc (X + X/2 + 1) (2*X)).filter Even) (fun n => (max 0 (-minor n))^2)) := by
    rw [hunion, Finset.sum_union hdisj]
  rw [key]
  calc (Finset.sum ((Finset.Icc X (X + X/2)).filter Even) (fun n => (max 0 (-minor n))^2))
          + (Finset.sum ((Finset.Icc (X + X/2 + 1) (2*X)).filter Even) (fun n => (max 0 (-minor n))^2))
      ≤ C₁ * (X:ℝ) ^ (18/7 + e) + C₂ * (X:ℝ) ^ (18/7 + e) := add_le_add b1 b2
    _ = (C₁ + C₂) * (X:ℝ) ^ (18/7 + e) := (add_mul C₁ C₂ ((X:ℝ) ^ (18/7 + e))).symm
