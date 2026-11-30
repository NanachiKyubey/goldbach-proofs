import Mathlib

section
open Real Complex intervalIntegral

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem Conjectures.Cuts.Cut96f438f0ffa4719bbd89cebf
    (h₁ : (let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let wA := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ ((256 * Q₁ n * Q n : ℕ) : ℝ)/((q:ℝ)*(n:ℝ))}; let lW := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ ((256 * Q₁ n * Q n : ℕ) : ℝ)/((q:ℝ)*(n:ℝ))}; let rm := fun n : ℕ => (wA n \ arcs n) \ (lW n \ arcs n); let inner := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ ((Q n : ℝ) * (n : ℝ)^(1/6 : ℝ))/((q:ℝ)*(n:ℝ))}; let J := fun (n : ℕ) (A : Set ℝ) => (∫ t in (0:ℝ)..1, A.indicator (fun τ => (∑ k ∈ Finset.range (n+1), (w k:ℂ)*E ((k:ℝ)*τ))^2 * E (-(n:ℝ)*τ)) t).re; let G := fun n : ℕ => ∑ i ∈ Finset.range (n+1), w i * w (n - i); ∀ (n : ℕ), Even n → ∀ (e : ℝ), 0 < e → 2 ^ (60 + 12 * Nat.ceil (1 / e)) ≤ n → G n * ((∫ t in (0:ℝ)..1, (rm n \ inner n).indicator (fun t' => E ((0:ℝ)*t')) t)).re - (e / 3) * n ≤ J n (rm n \ inner n)))
    (h₂ : (let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let wA := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ ((256 * Q₁ n * Q n : ℕ) : ℝ)/((q:ℝ)*(n:ℝ))}; let lW := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ ((256 * Q₁ n * Q n : ℕ) : ℝ)/((q:ℝ)*(n:ℝ))}; let rm := fun n : ℕ => (wA n \ arcs n) \ (lW n \ arcs n); let inner := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ ((Q n : ℝ) * (n : ℝ)^(1/6 : ℝ))/((q:ℝ)*(n:ℝ))}; let J := fun (n : ℕ) (A : Set ℝ) => (∫ t in (0:ℝ)..1, A.indicator (fun τ => (∑ k ∈ Finset.range (n+1), (w k:ℂ)*E ((k:ℝ)*τ))^2 * E (-(n:ℝ)*τ)) t).re; let G := fun n : ℕ => ∑ i ∈ Finset.range (n+1), w i * w (n - i); ∀ (n : ℕ), Even n → ∀ (e : ℝ), 0 < e → 2 ^ (60 + 12 * Nat.ceil (1 / e)) ≤ n → G n * ((∫ t in (0:ℝ)..1, (rm n \ inner n).indicator (fun t' => E ((0:ℝ)*t')) t)).re - (e / 3) * n ≤ J n ({t : ℝ | t + 1 / 2 ∈ rm n \ inner n} ∪ {t : ℝ | t - 1 / 2 ∈ rm n \ inner n}))) :
        let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let f := fun (n : ℕ) (t : ℝ) => (S n w t)^2*E (-(n:ℝ)*t); let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let lowWideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let lowPart := fun n : ℕ => lowWideArcs n \ arcs n; let remainder := fun n : ℕ => (wideArcs n \ arcs n) \ lowPart n; let inner := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n : ℝ) * (n : ℝ)^(1/6 : ℝ) / ((q:ℝ)*(n:ℝ))}; let J := fun (n : ℕ) (A : Set ℝ) => (intervalIntegral (fun t => A.indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume).re; let floor := fun (A : ℕ → Set ℝ) => ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n:ℝ)) ≤ J n (A n); floor (fun n => remainder n \ inner n) := by
  intro w E S Q arcs f Q₁ H wideArcs lowWideArcs lowPart remainder inner J floor
  intro e hε
  refine ⟨2 ^ (60 + 12 * Nat.ceil (1 / e)), fun n hn heven => ?_⟩
  let G : ℕ → ℝ := fun n =>
    ∑ i ∈ Finset.range (n + 1), w i * w (n - i)
  let ann : ℤ → Set ℝ → ℂ := fun j A =>
    ∫ t in (0:ℝ)..1, A.indicator (fun t' => E ((j:ℝ)*t')) t
  have key : G n * (ann 0 (remainder n \ inner n)).re - (e / 3) * (n:ℝ)
      ≤ J n (remainder n \ inner n) := h₁ n heven e hε hn
  have hw : ∀ k : ℕ, 0 ≤ w k := by
    intro k
    show 0 ≤ if Nat.Prime k then Real.log (k:ℝ) else 0
    by_cases hp : Nat.Prime k
    · rw [if_pos hp]
      have hk1 : (1:ℝ) < (k:ℝ) := by exact_mod_cast Nat.Prime.one_lt hp
      exact Real.log_nonneg (le_of_lt hk1)
    · rw [if_neg hp]
  have hG : 0 ≤ G n := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hw (n - i))
  have hAnn : 0 ≤ (ann 0 (remainder n \ inner n)).re := by
    have h1 : ann 0 (remainder n \ inner n)
        = ∫ t in (0:ℝ)..1, (remainder n \ inner n).indicator (fun _ => (1:ℂ)) t := by
      show (∫ t in (0:ℝ)..1, (remainder n \ inner n).indicator (fun t' => E ((0:ℝ)*t')) t) = _
      refine intervalIntegral.integral_congr fun t _ => ?_
      by_cases hB : t ∈ remainder n \ inner n
      · rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB]
        show Complex.exp (((2 * Real.pi * ((0:ℝ)*t):ℝ):ℂ) * Complex.I) = 1
        simp
      · rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem hB]
    have h2 : (∫ t in (0:ℝ)..1, (remainder n \ inner n).indicator (fun _ => (1:ℂ)) t)
        = ∫ t in (0:ℝ)..1, (((remainder n \ inner n).indicator (fun _ => (1:ℝ)) t : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      by_cases hB : t ∈ remainder n \ inner n
      · rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB]; rfl
      · rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem hB]; rfl
    rw [h1, h2, intervalIntegral.integral_ofReal]
    simp only [Complex.ofReal_re]
    exact intervalIntegral.integral_nonneg (by norm_num : (0:ℝ) ≤ 1)
      (fun u _ => by
        by_cases hB : u ∈ remainder n \ inner n
        · rw [Set.indicator_of_mem hB]; norm_num
        · rw [Set.indicator_of_notMem hB])
  have hmul : 0 ≤ G n * (ann 0 (remainder n \ inner n)).re := mul_nonneg hG hAnn
  have hediv : (e / 3) * (n:ℝ) ≤ e * (n:ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  linarith

end
