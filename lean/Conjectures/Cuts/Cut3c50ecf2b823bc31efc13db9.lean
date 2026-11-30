import Mathlib

/- child 1 zh: Type I 频段：曼戈尔特和对 k ≤ √n 的截断部分在深次弧上逐点不超过目标界的一半。
   child 1 en: Type I range: the truncation of the von Mangoldt sum to k at most sqrt n meets half the target pointwise bound on the deep minor arcs.
   child 2 zh: Type II 频段：同一和对 √n < k ≤ n 的余下部分在深次弧上逐点不超过目标界的一半。
   child 2 en: Type II range: the complementary part over sqrt n below k at most n meets the other half of the target pointwise bound.
   Source: the frequency split at sqrt n is the standard Type I and Type II decomposition used by the type2 matrix route in goldbach-proofs. -/

theorem Conjectures.Cuts.Cut3c50ecf2b823bc31efc13db9
    (hType1 : let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ wideArcs n → ‖(∑ k ∈ (Finset.range (n+1)).filter (fun k => k ≤ Nat.sqrt n), (w k:ℂ)*E ((k:ℝ)*t))‖ ≤ (1/2) * (n : ℝ) ^ (3 / 4 + η))
    (hType2 : let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ wideArcs n → ‖(∑ k ∈ (Finset.range (n+1)).filter (fun k => ¬ k ≤ Nat.sqrt n), (w k:ℂ)*E ((k:ℝ)*t))‖ ≤ (1/2) * (n : ℝ) ^ (3 / 4 + η)) :
    (let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ wideArcs n → ‖S n w t‖ ≤ (n : ℝ) ^ (3 / 4 + η)) := by
  intro w E S Q Q₁ H wideArcs
  intro η hη
  obtain ⟨N₁, h₁⟩ := hType1 η hη
  obtain ⟨N₂, h₂⟩ := hType2 η hη
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn t ht hnot
  have e1 := h₁ n (le_trans (le_max_left _ _) hn) t ht hnot
  have e2 := h₂ n (le_trans (le_max_right _ _) hn) t ht hnot
  have hsplit : (∑ k ∈ Finset.range (n+1), (w k:ℂ)*E ((k:ℝ)*t)) =
      (∑ k ∈ (Finset.range (n+1)).filter (fun k => k ≤ Nat.sqrt n), (w k:ℂ)*E ((k:ℝ)*t)) +
      (∑ k ∈ (Finset.range (n+1)).filter (fun k => ¬ k ≤ Nat.sqrt n), (w k:ℂ)*E ((k:ℝ)*t)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n+1)) (fun k => k ≤ Nat.sqrt n)
      (fun k => (w k:ℂ)*E ((k:ℝ)*t))]
  have hS : S n w t = (∑ k ∈ (Finset.range (n+1)).filter (fun k => k ≤ Nat.sqrt n), (w k:ℂ)*E ((k:ℝ)*t)) +
      (∑ k ∈ (Finset.range (n+1)).filter (fun k => ¬ k ≤ Nat.sqrt n), (w k:ℂ)*E ((k:ℝ)*t)) := hsplit
  rw [hS]
  have htri : ‖(∑ k ∈ (Finset.range (n+1)).filter (fun k => k ≤ Nat.sqrt n), (w k:ℂ)*E ((k:ℝ)*t)) +
      (∑ k ∈ (Finset.range (n+1)).filter (fun k => ¬ k ≤ Nat.sqrt n), (w k:ℂ)*E ((k:ℝ)*t))‖ ≤
      ‖(∑ k ∈ (Finset.range (n+1)).filter (fun k => k ≤ Nat.sqrt n), (w k:ℂ)*E ((k:ℝ)*t))‖ +
      ‖(∑ k ∈ (Finset.range (n+1)).filter (fun k => ¬ k ≤ Nat.sqrt n), (w k:ℂ)*E ((k:ℝ)*t))‖ :=
    norm_add_le _ _
  linarith only [htri, e1, e2]
