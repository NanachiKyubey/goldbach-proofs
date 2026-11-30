import Mathlib

-- child 1 zh: 用平方网格采样高段素数谱，将任意区域上单层面积控制为附近命中扩张高度带的网格数除以网格大小。
-- child 1 en: Control the area of a prime-spectrum bin in any region by counting nearby mesh points in a wider bin.
-- child 2 zh: 对深次弧共振区附近的网格点，证明落入扩张高度带的离散素数谱计数满足逐层预算。
-- child 2 en: Bound the number of mesh samples in the widened height bin near the deep resonant mask.
set_option maxHeartbeats 800000 in
theorem Conjectures.Cuts.Cutfcbd43eb77ae303b8b9062f2
    (sampling : ∃ N : ℕ, ∀ n ≥ N, ∀ (D : Set ℝ) (y : ℝ), (n : ℝ) ≤ y →
      let w := fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0
      let F := fun t : ℝ => ‖∑ k ∈ Finset.range (n+1),
        ((w k - (if k^3 ≤ n then w k else 0) : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * ((k : ℝ)*t) : ℝ) : ℂ) * Complex.I)‖^2
      let M : ℕ := (n+1)^2
      let g := fun i : ℕ => (i : ℝ)/(M : ℝ)
      let C := {i : ℕ | i < M ∧ (∃ t ∈ D, |t - g i| ≤ 1/(M : ℝ)) ∧
        y/4 < F (g i) ∧ F (g i) ≤ 4*y}
      (∫ t in (0 : ℝ)..1, (D ∩ {x : ℝ | y < F x ∧ F x ≤ 2*y}).indicator
        (fun _ => (1 : ℝ)) t) ≤ (C.ncard : ℝ)/(M : ℝ))
    (counting : ∃ N : ℕ, ∀ n ≥ N, Even n →
      let L := max 1 (Nat.log 2 n / 2)
      let Q := (Nat.log 2 (n+2))^2
      let A := fun r : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ r ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |t - (a : ℝ)/q| ≤ (r : ℝ)/((q : ℝ)*n)}
      let D := {t : ℝ | t ∉ A Q ∧ (1/2 : ℝ) <
        (∑ i ∈ Finset.range L, Real.cos (2*Real.pi*(2 : ℝ)^(i+1)*t))/(L : ℝ)} \ A (Q^2)
      ∀ j : ℕ, L/16 ≤ j → j < Nat.log 2 n+3 →
      let y := (2 : ℝ)^j * ((n : ℝ)*(1+Real.log (n : ℝ))^4)
      let w := fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0
      let F := fun t : ℝ => ‖∑ k ∈ Finset.range (n+1),
        ((w k - (if k^3 ≤ n then w k else 0) : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * ((k : ℝ)*t) : ℝ) : ℂ) * Complex.I)‖^2
      let M : ℕ := (n+1)^2
      let g := fun i : ℕ => (i : ℝ)/(M : ℝ)
      let C := {i : ℕ | i < M ∧ (∃ t ∈ D, |t - g i| ≤ 1/(M : ℝ)) ∧
        y/4 < F (g i) ∧ F (g i) ≤ 4*y}
      y*((C.ncard : ℝ)/(M : ℝ)) ≤ (n : ℝ)/(100000*(1+Real.log (n : ℝ))^2)) :
    (let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let low := fun (n k : ℕ) => if k^3≤n then w k else 0; let high := fun (n k : ℕ) => w k-low n k; let L := fun n : ℕ => max 1 (Nat.log 2 n / 2); let K := fun (n : ℕ) (t : ℝ) => (∑ j ∈ Finset.range (L n), Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t))/(L n:ℝ); let B := fun n : ℕ => {t : ℝ | t ∉ arcs n ∧ (1:ℝ)/2 < K n t}; let W := fun (n : ℕ) (p : ℕ → Prop) => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ (Q n)^2 ∧ a ≤ q ∧ Nat.Coprime a q ∧ p q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ ((Q n:ℝ)^2)/((q:ℝ)*(n:ℝ))}; let F := fun (n : ℕ) (t : ℝ) => ‖S n (high n) t‖^2; let T := fun n : ℕ => (n:ℝ)*(1+Real.log (n:ℝ))^4; let m := fun (s : Set ℝ) (f : ℝ → ℝ) => intervalIntegral (s.indicator f) (0:ℝ) 1 MeasureTheory.volume; ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ j : ℕ, L n / 16 ≤ j → j < Nat.log 2 n + 3 → let y := (2:ℝ)^j*T n; y * m ((B n \ (W n (fun _ => True))) ∩ {t : ℝ | y < F n t ∧ F n t ≤ 2*y}) (fun _ => (1:ℝ)) ≤ (n:ℝ)/(100000*(1+Real.log (n:ℝ))^2)) := by
  obtain ⟨N, hs⟩ := sampling
  obtain ⟨K, hc⟩ := counting
  intro w E S Q arcs low high L packet B W F T m
  refine ⟨max 1 (max N K), ?_⟩
  intro n hn he j hj₁ hj₂
  let y := (2 : ℝ)^j * T n
  let A (r : ℕ) := {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ r ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ)/q| ≤ (r : ℝ)/((q : ℝ)*n)}
  have hm : W n (fun _ => True) = A ((Q n)^2) := by
    ext t
    simp only [W, A, Set.mem_ofPred_eq, true_and, Nat.cast_pow]
  have hlog : 1 ≤ 1+Real.log (n : ℝ) := by
    linarith [Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega) : (1 : ℝ) ≤ n)]
  have hy : (n : ℝ) ≤ y := by
    change _ ≤ (2 : ℝ)^j*((n : ℝ)*(1+Real.log (n : ℝ))^4)
    have h₁ := one_le_pow₀ hlog (n := 4)
    have h₂ := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)
    calc
      _ = 1*((n : ℝ)*1) := by ring
      _ ≤ _ := by gcongr
  have h := hs n (by omega) (B n \ A ((Q n)^2)) y hy
  have h' := hc n (by omega) he j hj₁ hj₂
  dsimp only
  rw [hm]
  exact (mul_le_mul_of_nonneg_left h ((Nat.cast_nonneg n).trans hy)).trans h'
