import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Totient
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- child 1 zh: 对充分大的 n，将连续函数在目标弧并集上的积分精确写成各既约分数弧的积分之和。
-- child 1 en: For all sufficiently large n, integrate any continuous function over the arc union by summing its integrals over the reduced fractions.
-- child 2 zh: 在充分大的偶数上，模型乘以素数和偏差的两倍，经扭转后逐弧积分求和，其实部为 o(n)。
-- child 2 en: Along even n, the real part of the summed twisted arc integrals of twice the model times the prime sum discrepancy is o(n).
-- child 3 zh: 在充分大的偶数上，素数和偏差的平方经扭转后逐弧积分求和，其实部为 o(n)。
-- child 3 en: Along even n, the real part of the summed twisted arc integrals of the squared prime sum discrepancy is o(n).

theorem Conjectures.Cuts.Cut0ba33ae8197f912fe03f63e3
    (hGeometry :
      let cutoff (n : ℕ) := Nat.log 2 (n + 2) ^ 2
      let top (n : ℕ) := ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊
      let center (q a : ℕ) := (a : ℝ) / q
      let radius (n q : ℕ) := ((cutoff n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)) / ((q : ℝ) * n)
      let arcs (n : ℕ) := {t : ℝ | ∃ q a : ℕ, cutoff n < q ∧ q ≤ top n ∧
        1 ≤ q ∧ a ≤ q ∧ a.Coprime q ∧ |t - center q a| ≤ radius n q}
      let pieces (n : ℕ) (g : ℕ → ℕ → ℝ → ℂ) :=
        ∑ q ∈ Finset.Ioc (cutoff n) (top n),
          ∑ a ∈ Finset.range (q + 1) with a.Coprime q,
            ∫ t in center q a - radius n q..center q a + radius n q, g q a t
      ∃ N : ℕ, ∀ n ≥ N, ∀ f : ℝ → ℂ, Continuous f →
        (∫ t in (0 : ℝ)..1, (arcs n).indicator f t) = pieces n (fun _ _ => f))
    (hLinear :
      let cutoff (n : ℕ) := Nat.log 2 (n + 2) ^ 2
      let top (n : ℕ) := ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊
      let center (q a : ℕ) := (a : ℝ) / q
      let radius (n q : ℕ) := ((cutoff n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)) / ((q : ℝ) * n)
      let pieces (n : ℕ) (g : ℕ → ℕ → ℝ → ℂ) :=
        ∑ q ∈ Finset.Ioc (cutoff n) (top n),
          ∑ a ∈ Finset.range (q + 1) with a.Coprime q,
            ∫ t in center q a - radius n q..center q a + radius n q, g q a t
      let phase (x : ℝ) := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let primeSum (n : ℕ) (t : ℝ) := ∑ k ∈ Finset.range (n + 1),
        ((if Nat.Prime k then Real.log (k : ℝ) else 0 : ℝ) : ℂ) * phase ((k : ℝ) * t)
      let model (n q a : ℕ) (t : ℝ) :=
        ((∑ r ∈ Finset.range q with r.Coprime q, phase ((1 : ℝ) * r / q)) / (q.totient : ℂ)) *
          ∑ k ∈ Finset.range (n + 1), phase ((k : ℝ) * (t - center q a))
      let err (n q a : ℕ) (t : ℝ) := primeSum n t - model n q a t
      let linear (n q a : ℕ) (t : ℝ) :=
        (2 * model n q a t * err n q a t) * phase (-(n : ℝ) * t)
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, Even n →
        |(pieces n (linear n)).re| ≤ ε * (n : ℝ))
    (hQuadratic :
      let cutoff (n : ℕ) := Nat.log 2 (n + 2) ^ 2
      let top (n : ℕ) := ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊
      let center (q a : ℕ) := (a : ℝ) / q
      let radius (n q : ℕ) := ((cutoff n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)) / ((q : ℝ) * n)
      let pieces (n : ℕ) (g : ℕ → ℕ → ℝ → ℂ) :=
        ∑ q ∈ Finset.Ioc (cutoff n) (top n),
          ∑ a ∈ Finset.range (q + 1) with a.Coprime q,
            ∫ t in center q a - radius n q..center q a + radius n q, g q a t
      let phase (x : ℝ) := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let primeSum (n : ℕ) (t : ℝ) := ∑ k ∈ Finset.range (n + 1),
        ((if Nat.Prime k then Real.log (k : ℝ) else 0 : ℝ) : ℂ) * phase ((k : ℝ) * t)
      let model (n q a : ℕ) (t : ℝ) :=
        ((∑ r ∈ Finset.range q with r.Coprime q, phase ((1 : ℝ) * r / q)) / (q.totient : ℂ)) *
          ∑ k ∈ Finset.range (n + 1), phase ((k : ℝ) * (t - center q a))
      let err (n q a : ℕ) (t : ℝ) := primeSum n t - model n q a t
      let quadratic (n q a : ℕ) (t : ℝ) :=
        err n q a t ^ 2 * phase (-(n : ℝ) * t)
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, Even n →
        |(pieces n (quadratic n)).re| ≤ ε * (n : ℝ))
    : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → ℝ → ℂ := fun (x5 : ℕ) (x6 : ℝ) => x3 x5 x1 x6 ^ (2 : ℕ) * x2 (-(↑x5 : ℝ) * x6); have x6 : ℕ → ℝ := fun (x6 : ℕ) => (↑(x4 x6) : ℝ) * (↑x6 : ℝ) ^ (1 / 6 : ℝ); have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), x4 x7 < x9 ∧ x9 ≤ ⌊(↑x7 : ℝ) ^ (1 / 5 : ℝ)⌋₊ ∧ (1 : ℕ) ≤ x9 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ x6 x7 / ((↑x9 : ℝ) * (↑x7 : ℝ))}; have x8 : ℕ → ℕ → ℂ := fun (x8 x9 : ℕ) => ∑ x10 ∈ Finset.range x8 with x10.Coprime x8, x2 ((↑x9 : ℝ) * (↑x10 : ℝ) / (↑x8 : ℝ)); have x9 : ℕ → ℝ → ℂ := fun (x9 : ℕ) (x10 : ℝ) => ∑ x11 ∈ Finset.range (x9 + (1 : ℕ)), x2 ((↑x11 : ℝ) * x10); have x10 : ℕ → ℕ → ℕ → ℂ := fun (x10 x11 x12 : ℕ) => ∑ x13 ∈ Finset.Ioc x11 x12, ∑ x14 ∈ Finset.range (x13 + (1 : ℕ)) with x14.Coprime x13, ∫ (x15 : ℝ) in (↑x14 : ℝ) / (↑x13 : ℝ) - x6 x10 / ((↑x13 : ℝ) * (↑x10 : ℝ))..(↑x14 : ℝ) / (↑x13 : ℝ) + x6 x10 / ((↑x13 : ℝ) * (↑x10 : ℝ)), (x8 x13 (1 : ℕ) / (↑x13.totient : ℂ) * x9 x10 (x15 - (↑x14 : ℝ) / (↑x13 : ℝ))) ^ (2 : ℕ) * x2 (-(↑x10 : ℝ) * x15); have x11 : ℕ → Set ℝ → ℝ := fun (x11 : ℕ) (x12 : Set ℝ) => (∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), x12.indicator (x5 x11) x13).re; ∀ (x12 : ℝ), (0 : ℝ) < x12 → ∃ (x14 : ℕ), ∀ (x15 : ℕ), x14 ≤ x15 → Even x15 → |x11 x15 (x7 x15) - (x10 x15 (x4 x15) ⌊(↑x15 : ℝ) ^ (1 / 5 : ℝ)⌋₊).re| ≤ x12 * (↑x15 : ℝ)) := by
  classical
  let cutoff (n : ℕ) := Nat.log 2 (n + 2) ^ 2
  let top (n : ℕ) := ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊
  let center (q a : ℕ) := (a : ℝ) / q
  let radius (n q : ℕ) := ((cutoff n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)) / ((q : ℝ) * n)
  let arcs (n : ℕ) := {t : ℝ | ∃ q a : ℕ, cutoff n < q ∧ q ≤ top n ∧
    1 ≤ q ∧ a ≤ q ∧ a.Coprime q ∧ |t - center q a| ≤ radius n q}
  let pieces (n : ℕ) (g : ℕ → ℕ → ℝ → ℂ) :=
    ∑ q ∈ Finset.Ioc (cutoff n) (top n),
      ∑ a ∈ Finset.range (q + 1) with a.Coprime q,
        ∫ t in center q a - radius n q..center q a + radius n q, g q a t
  let phase (x : ℝ) := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
  let primeSum (n : ℕ) (t : ℝ) := ∑ k ∈ Finset.range (n + 1),
    ((if Nat.Prime k then Real.log (k : ℝ) else 0 : ℝ) : ℂ) * phase ((k : ℝ) * t)
  let model (n q a : ℕ) (t : ℝ) :=
    ((∑ r ∈ Finset.range q with r.Coprime q, phase ((1 : ℝ) * r / q)) / (q.totient : ℂ)) *
      ∑ k ∈ Finset.range (n + 1), phase ((k : ℝ) * (t - center q a))
  let err (n q a : ℕ) (t : ℝ) := primeSum n t - model n q a t
  let linear (n q a : ℕ) (t : ℝ) :=
    (2 * model n q a t * err n q a t) * phase (-(n : ℝ) * t)
  let quadratic (n q a : ℕ) (t : ℝ) :=
    err n q a t ^ 2 * phase (-(n : ℝ) * t)
  let actual (n : ℕ) (t : ℝ) := primeSum n t ^ 2 * phase (-(n : ℝ) * t)
  let mainTerm (n q a : ℕ) (t : ℝ) := model n q a t ^ 2 * phase (-(n : ℝ) * t)
  change ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, Even n →
    |(∫ t in (0 : ℝ)..1, (arcs n).indicator (actual n) t).re -
      (pieces n (mainTerm n)).re| ≤ ε * (n : ℝ)
  intro ε hε
  obtain ⟨G, hG⟩ := hGeometry
  obtain ⟨L, hL⟩ := hLinear (ε / 2) (half_pos hε)
  obtain ⟨Q, hQ⟩ := hQuadratic (ε / 2) (half_pos hε)
  refine ⟨max G (max L Q), ?_⟩
  intro n hn heven
  have hlin := hL n (by omega) heven
  have hquad := hQ n (by omega) heven
  change |(pieces n (linear n)).re| ≤ ε / 2 * (n : ℝ) at hlin
  change |(pieces n (quadratic n)).re| ≤ ε / 2 * (n : ℝ) at hquad
  have hPhase : Continuous phase := by dsimp [phase]; fun_prop
  have hPrime : Continuous (primeSum n) := by dsimp [primeSum]; fun_prop
  have hModel (q a : ℕ) : Continuous (model n q a) := by dsimp [model]; fun_prop
  have hErr (q a : ℕ) : Continuous (err n q a) := (hPrime.sub (hModel q a))
  have hAct : Continuous (actual n) := by dsimp [actual]; fun_prop
  have hMain (q a : ℕ) : Continuous (mainTerm n q a) := by dsimp [mainTerm]; fun_prop
  have hLin (q a : ℕ) : Continuous (linear n q a) := by dsimp [linear]; fun_prop
  have hQuad (q a : ℕ) : Continuous (quadratic n q a) := by dsimp [quadratic]; fun_prop
  have hg := hG n (by omega) (actual n) hAct
  change (∫ t in (0 : ℝ)..1, (arcs n).indicator (actual n) t) =
    pieces n (fun _ _ => actual n) at hg
  have decompose (q a : ℕ) :
      actual n = fun t => (mainTerm n q a t + linear n q a t) + quadratic n q a t := by
    funext t
    dsimp only [actual, mainTerm, linear, quadratic, err]
    ring
  have pieces_eq : pieces n (fun _ _ => actual n) =
      pieces n (mainTerm n) + pieces n (linear n) + pieces n (quadratic n) := by
    dsimp only [pieces]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro a _
    let integrate (g : ℝ → ℂ) := ∫ t in center q a - radius n q..center q a + radius n q, g t
    have add (u v : ℝ → ℂ) (hu : Continuous u) (hv : Continuous v) :
        integrate (fun t => u t + v t) = integrate u + integrate v :=
      intervalIntegral.integral_add (hu.intervalIntegrable ..) (hv.intervalIntegrable ..)
    change integrate (actual n) = integrate (mainTerm n q a) + integrate (linear n q a) +
      integrate (quadratic n q a)
    rw [← add _ _ (hMain q a) (hLin q a)]
    rw [← add (fun t => mainTerm n q a t + linear n q a t) _ ((hMain q a).add (hLin q a))
      (hQuad q a)]
    exact congrArg integrate (decompose q a)
  rw [hg, pieces_eq]
  simp only [Complex.add_re]
  rw [show (pieces n (mainTerm n)).re + (pieces n (linear n)).re +
      (pieces n (quadratic n)).re - (pieces n (mainTerm n)).re =
      (pieces n (linear n)).re + (pieces n (quadratic n)).re by ring]
  exact (abs_add_le ..).trans (by linarith only [hlin, hquad])
