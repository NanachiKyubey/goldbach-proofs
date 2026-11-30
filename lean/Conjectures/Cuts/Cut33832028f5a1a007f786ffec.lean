import Mathlib

-- child 1 zh: 对任意非负实权和可测掩模，删除 p+q=n 的零频项后，单位区间上的实部积分不增。
-- child 1 en: For any nonnegative real weights and measurable mask, deleting the zero-frequency terms p+q=n can only decrease the real part of the integral over the unit interval.
-- child 2 zh: 在冻结的平方根分母弧与立方根分母弧之差上，素数对数权的非零频率总和的实部积分对所有充分大的偶数 n 都至少为 −εn。
-- child 2 en: On the difference of the prescribed square-root and cube-root arc masks, the real integral of the nonzero modes with log-prime weights is at least −εn for all sufficiently large even n.
-- child 3 zh: 对任意自然数 n、分母上限 C、宽度参数 H，以既约分数 a/q 为中心、半径 H/(qn) 的弧之并是可测集。
-- child 3 en: For all natural n, denominator caps C and width parameters H, the union of the reduced rational arcs of radius H/(qn) is measurable.

theorem Conjectures.Cuts.Cut33832028f5a1a007f786ffec
    (hDiagonal : ∀ (n : ℕ) (w : ℕ → ℝ), (∀ k, 0 ≤ w k) → ∀ M : Set ℝ, MeasurableSet M →
      let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let R := Finset.range (n+1)
      let off := fun t : ℝ => ∑ p ∈ (R.product R).filter (fun p => p.1+p.2 ≠ n),
        ((w p.1 * w p.2 : ℝ) : ℂ) * E (((p.1 : ℝ) + p.2 - n) * t)
      (∫ t in (0 : ℝ)..1, M.indicator off t).re ≤
        (∫ t in (0 : ℝ)..1, M.indicator (fun t =>
          (∑ j ∈ R, (w j : ℂ) * E ((j : ℝ)*t))^2 * E (-(n : ℝ)*t)) t).re)
    (hOff : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, Even n →
      let L := Nat.log 2 (n+2)
      let C₁ := ⌊(n : ℝ)^(1/3 : ℝ)⌋₊
      let C₂ := ⌊Real.sqrt (n : ℝ) / (L : ℝ)^4⌋₊
      let width := fun C : ℕ => 256*C*L^2
      let cap := fun C H : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ C ∧ a ≤ q ∧ a.Coprime q ∧
        |t - (a : ℝ)/q| ≤ (H : ℝ)/((q : ℝ)*n)}
      let w := fun j : ℕ => if j.Prime then Real.log (j : ℝ) else 0
      let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let R := Finset.range (n+1)
      let off := fun t : ℝ => ∑ p ∈ (R.product R).filter (fun p => p.1+p.2 ≠ n),
        ((w p.1 * w p.2 : ℝ) : ℂ) * E (((p.1 : ℝ) + p.2 - n) * t);
      -(ε * (n : ℝ)) ≤ (∫ t in (0 : ℝ)..1,
        (cap C₂ (width C₂) \ cap C₁ (width C₁)).indicator off t).re)
    (hCap : ∀ n C H : ℕ, MeasurableSet {t : ℝ | ∃ q a : ℕ,
      1 ≤ q ∧ q ≤ C ∧ a ≤ q ∧ a.Coprime q ∧ |t - (a : ℝ)/q| ≤ (H : ℝ)/((q : ℝ)*n)}) : (let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let f := fun (n : ℕ) (t : ℝ) => (S n w t)^2*E (-(n:ℝ)*t); let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let Q₂ := fun n : ℕ => ⌊Real.sqrt (n : ℝ) / ((Nat.log 2 (n + 2) : ℝ) ^ 4)⌋₊; let sqrtArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q₂ n ∧ a ≤ q ∧ Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ ((256 * Q₂ n * Q n : ℕ) : ℝ) / ((q : ℝ) * (n : ℝ))}; ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n : ℝ)) ≤ (intervalIntegral (fun t => (sqrtArcs n \ wideArcs n).indicator (f n) t) (0 : ℝ) 1 MeasureTheory.volume).re) := by
  intro w E S Q f C₁ H wideArcs C₂ sqrtArcs ε hε
  obtain ⟨N, hN⟩ := hOff ε hε
  refine ⟨N, ?_⟩
  intro n hn he
  have hw (j : ℕ) : 0 ≤ w j := by
    change 0 ≤ if j.Prime then Real.log (j : ℝ) else 0
    split
    · exact Real.log_natCast_nonneg j
    · exact le_rfl
  have hm : MeasurableSet (sqrtArcs n \ wideArcs n) :=
    (hCap n (C₂ n) (256 * C₂ n * Q n)).diff (hCap n (C₁ n) (H n))
  exact (hN n hn he).trans (hDiagonal n w hw _ hm)
