import Mathlib

-- child 1 zh: 长位移中段：对充分大的偶数 n，位移 h 满足 (L n)^2 < h 且 h 至多 n 除以 2 的那一部分带符号超额至多为 n 除以 2304。
-- child 1 en: Middle part of the long lags: for all sufficiently large even n, the signed excess over the wheel model restricted to the lags with (L n)^2 < h and h at most n over 2 is at most n over 2304.
-- child 2 zh: 长位移尾段：对充分大的偶数 n，位移 h 大于 n 除以 2 的那一部分带符号超额至多为 n 除以 2304。
-- child 2 en: Tail part of the long lags: for all sufficiently large even n, the signed excess over the wheel model restricted to the lags above n over 2 is at most n over 2304.

theorem Conjectures.Cuts.Cut9994dfd3f2196c7541411f49
    (h₁ : have w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k:ℝ) else 0; have Q : ℕ → ℕ := fun n => (Nat.log 2 (n+2))^2; have arcs : ℕ → Set ℝ := fun n => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; have low : ℕ → ℕ → ℝ := fun n k => if k^3≤n then w k else 0; have high : ℕ → ℕ → ℝ := fun n k => w k-low n k; have L : ℕ → ℕ := fun n => max 1 (Nat.log 2 n / 2); have K : ℕ → ℝ → ℝ := fun n t => (∑ j ∈ Finset.range (L n), Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t))/(L n:ℝ); have B : ℕ → Set ℝ := fun n => {t : ℝ | t ∉ arcs n ∧ (1:ℝ)/2 < K n t}; have V : ℕ → ℕ → ℝ := fun n h => intervalIntegral ((B n).indicator (fun t => Real.cos (2*Real.pi*(h:ℝ)*t))) (0:ℝ) 1 MeasureTheory.volume; have A : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun n h a => ∑ k ∈ Finset.range (n+1-h), a k * a (k+h); have model : ℕ → ℝ := fun k => if Nat.Coprime k 30 then (30:ℝ)/8 else 0; ∃ N : ℕ, ∀ n ≥ N, Even n → 2*(∑ h ∈ Finset.Icc ((L n)^2+1) (n/2), (A n h (high n) - A n h model) * V n h) ≤ (n:ℝ)/2304)
    (h₂ : have w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k:ℝ) else 0; have Q : ℕ → ℕ := fun n => (Nat.log 2 (n+2))^2; have arcs : ℕ → Set ℝ := fun n => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; have low : ℕ → ℕ → ℝ := fun n k => if k^3≤n then w k else 0; have high : ℕ → ℕ → ℝ := fun n k => w k-low n k; have L : ℕ → ℕ := fun n => max 1 (Nat.log 2 n / 2); have K : ℕ → ℝ → ℝ := fun n t => (∑ j ∈ Finset.range (L n), Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t))/(L n:ℝ); have B : ℕ → Set ℝ := fun n => {t : ℝ | t ∉ arcs n ∧ (1:ℝ)/2 < K n t}; have V : ℕ → ℕ → ℝ := fun n h => intervalIntegral ((B n).indicator (fun t => Real.cos (2*Real.pi*(h:ℝ)*t))) (0:ℝ) 1 MeasureTheory.volume; have A : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun n h a => ∑ k ∈ Finset.range (n+1-h), a k * a (k+h); have model : ℕ → ℝ := fun k => if Nat.Coprime k 30 then (30:ℝ)/8 else 0; ∃ N : ℕ, ∀ n ≥ N, Even n → 2*(∑ h ∈ Finset.Icc (max ((L n)^2+1) (n/2+1)) n, (A n h (high n) - A n h model) * V n h) ≤ (n:ℝ)/2304)
    : (let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let low := fun (n k : ℕ) => if k^3≤n then w k else 0; let high := fun (n k : ℕ) => w k-low n k; let I := fun (n:ℕ) (a b:ℕ→ℝ) => intervalIntegral (fun t => (arcs n)ᶜ.indicator (fun u => S n a u*S n b u*E (-(n:ℝ)*u)) t) (0:ℝ) 1 MeasureTheory.volume; let L := fun n : ℕ => max 1 (Nat.log 2 n / 2); let K := fun (n : ℕ) (t : ℝ) => (∑ j ∈ Finset.range (L n), Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t))/(L n:ℝ); let B := fun n : ℕ => {t : ℝ | t ∉ arcs n ∧ (1:ℝ)/2 < K n t}; let U := fun (n : ℕ) (a : ℕ → ℝ) => intervalIntegral ((B n).indicator (fun t => ‖S n a t‖^2)) (0:ℝ) 1 MeasureTheory.volume; let V := fun (n h : ℕ) => intervalIntegral ((B n).indicator (fun t => Real.cos (2*Real.pi*(h:ℝ)*t))) (0:ℝ) 1 MeasureTheory.volume; let A := fun (n h : ℕ) (a : ℕ → ℝ) => ∑ k ∈ Finset.range (n+1-h), a k * a (k+h); let model := fun k : ℕ => if Nat.Coprime k 30 then (30:ℝ)/8 else 0; let short := fun (n : ℕ) (a : ℕ → ℝ) => A n 0 a * V n 0 + 2*(∑ h ∈ Finset.Icc 1 (min n ((L n)^2)), A n h a * V n h); let long := fun (n : ℕ) (a : ℕ → ℝ) => 2*(∑ h ∈ Finset.Icc ((L n)^2+1) n, A n h a * V n h); ∃ N : ℕ, ∀ n ≥ N, Even n → long n (high n) - long n model ≤ (n:ℝ)/1152) := by
  intro w E S Q arcs low high I L K B U V A model short long
  obtain ⟨N₁, h₁⟩ := h₁
  obtain ⟨N₂, h₂⟩ := h₂
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn he
  have n₁ : N₁ ≤ n := le_trans (le_max_left N₁ N₂) hn
  have n₂ : N₂ ≤ n := le_trans (le_max_right N₁ N₂) hn
  have b1 : 2*(∑ h ∈ Finset.Icc ((L n)^2+1) (n/2), (A n h (high n) - A n h model) * V n h) ≤ (n:ℝ)/2304 := h₁ n n₁ he
  have b2 : 2*(∑ h ∈ Finset.Icc (max ((L n)^2+1) (n/2+1)) n, (A n h (high n) - A n h model) * V n h) ≤ (n:ℝ)/2304 := h₂ n n₂ he
  generalize hL : (L n)^2 = m at b1 b2
  have hunion : (Finset.Icc (m+1) n : Finset ℕ) = (Finset.Icc (m+1) (n/2)) ∪ (Finset.Icc (max (m+1) (n/2+1)) n) := by
    ext h
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc (m+1) (n/2) : Finset ℕ) (Finset.Icc (max (m+1) (n/2+1)) n) := by
    rw [Finset.disjoint_left]
    intro h hh
    simp only [Finset.mem_Icc] at hh ⊢
    omega
  have key : long n (high n) - long n model
      = 2*(∑ h ∈ Finset.Icc (m+1) (n/2), (A n h (high n) - A n h model) * V n h)
        + 2*(∑ h ∈ Finset.Icc (max (m+1) (n/2+1)) n, (A n h (high n) - A n h model) * V n h) := by
    dsimp only [long]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl (fun h _ => (sub_mul (A n h (high n)) (A n h model) (V n h)).symm)]
    rw [hL, hunion, Finset.sum_union hdisj, mul_add]
  rw [key]
  linarith [b1, b2]
