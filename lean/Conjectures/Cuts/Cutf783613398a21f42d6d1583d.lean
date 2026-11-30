import Mathlib

open Finset MeasureTheory

-- child 1 zh: 在原弧带上，对非零偶频 0 < |p+q−n| ≤ C₂L² 的全部有序素数对证明实部积分下界 −εn。
-- child 1 en: On the prescribed band, bound the real integral of all nonzero even modes of absolute frequency at most C₂L² below by −εn.
-- child 2 zh: 在同一弧带上，对非零偶频 |p+q−n| > C₂L² 的全部有序素数对证明实部积分下界 −εn。
-- child 2 en: On the same band, bound the real integral of all nonzero even modes of absolute frequency strictly above C₂L² below by −εn.

set_option maxHeartbeats 2000000 in
theorem Conjectures.Cuts.Cutf783613398a21f42d6d1583d
    (hShort : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, Even n →
      let L := Nat.log 2 (n+2)
      let B := ⌊(n:ℝ)^(1/3:ℝ)⌋₊
      let C := ⌊Real.sqrt n / (L:ℝ)^4⌋₊
      let H := fun A : ℕ => 256*A*L^2
      let arc := fun A h : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ A ∧ a ≤ q ∧ a.Coprime q ∧
        |t-(a:ℝ)/q| ≤ (h:ℝ)/((q:ℝ)*n)}
      let w := fun k : ℕ => if k.Prime then Real.log (k:ℝ) else 0
      let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
      let R := Finset.range (n+1)
      let d := fun p : ℕ × ℕ => (p.1:ℤ)+(p.2:ℤ)-(n:ℤ)
      let P := (R.product R).filter (fun p => d p ≠ 0 ∧ Even (d p));
      -(ε*n) ≤ (∫ t in (0:ℝ)..1, (arc C (H C) \ arc B (H B)).indicator (fun u =>
        ∑ p ∈ P.filter (fun p => (d p).natAbs ≤ C*L^2),
          ((w p.1 * w p.2 : ℝ):ℂ) * E (((p.1:ℝ)+(p.2:ℝ)-(n:ℝ))*u)) t).re)
    (hLong : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, Even n →
      let L := Nat.log 2 (n+2)
      let B := ⌊(n:ℝ)^(1/3:ℝ)⌋₊
      let C := ⌊Real.sqrt n / (L:ℝ)^4⌋₊
      let H := fun A : ℕ => 256*A*L^2
      let arc := fun A h : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ A ∧ a ≤ q ∧ a.Coprime q ∧
        |t-(a:ℝ)/q| ≤ (h:ℝ)/((q:ℝ)*n)}
      let w := fun k : ℕ => if k.Prime then Real.log (k:ℝ) else 0
      let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
      let R := Finset.range (n+1)
      let d := fun p : ℕ × ℕ => (p.1:ℤ)+(p.2:ℤ)-(n:ℤ)
      let P := (R.product R).filter (fun p => d p ≠ 0 ∧ Even (d p));
      -(ε*n) ≤ (∫ t in (0:ℝ)..1, (arc C (H C) \ arc B (H B)).indicator (fun u =>
        ∑ p ∈ P.filter (fun p => C*L^2 < (d p).natAbs),
          ((w p.1 * w p.2 : ℝ):ℂ) * E (((p.1:ℝ)+(p.2:ℝ)-(n:ℝ))*u)) t).re) : (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ x4 ≥ x3,         Even x4 →           have x7 : ℕ := Nat.log (2 : ℕ) (x4 + (2 : ℕ));           have x8 : ℕ := ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊;           have x9 : ℕ := ⌊√(↑x4 : ℝ) / (↑x7 : ℝ) ^ (4 : ℕ)⌋₊;           have x10 : ℕ → ℕ := fun (x10 : ℕ) => (256 : ℕ) * x10 * x7 ^ (2 : ℕ);           have x11 : ℕ → ℕ → Set ℝ := fun (x11 x12 : ℕ) => {x13 : ℝ | ∃ (x14 : ℕ) (x15 : ℕ), (1 : ℕ) ≤ x14 ∧ x14 ≤ x11 ∧ x15 ≤ x14 ∧ x15.Coprime x14 ∧ |x13 - (↑x15 : ℝ) / (↑x14 : ℝ)| ≤ (↑x12 : ℝ) / ((↑x14 : ℝ) * (↑x4 : ℝ))};           have x12 : ℕ → ℝ := fun (x12 : ℕ) => if Nat.Prime x12 then Real.log (↑x12 : ℝ) else (0 : ℝ);           have x13 : ℝ → ℂ := fun (x13 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x13) : ℂ) * Complex.I);           have x14 : Finset ℕ := Finset.range (x4 + (1 : ℕ));           -(x1 * (↑x4 : ℝ)) ≤             (∫ (x15 : ℝ) in (0 : ℝ)..(1 : ℝ),                 (x11 x9 (x10 x9) \ x11 x8 (x10 x8)).indicator                   (fun (x16 : ℝ) =>                     ∑ x17 ∈ x14.product x14 with                       have x18 : ℤ := (↑x17.1 : ℤ) + (↑x17.2 : ℤ) - (↑x4 : ℤ);                       x18 ≠ (0 : ℤ) ∧ Even x18,                       (↑(x12 x17.1 * x12 x17.2) : ℂ) * x13 (((↑x17.1 : ℝ) + (↑x17.2 : ℝ) - (↑x4 : ℝ)) * x16))                   x15).re) := by
  intro ε hε
  obtain ⟨N₁, short⟩ := hShort (ε/2) (half_pos hε)
  obtain ⟨N₂, long⟩ := hLong (ε/2) (half_pos hε)
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn he
  let L := Nat.log 2 (n+2)
  let B := ⌊(n:ℝ)^(1/3:ℝ)⌋₊
  let C := ⌊Real.sqrt n / (L:ℝ)^4⌋₊
  let D := C*L^2
  let H := fun A : ℕ => 256*A*L^2
  let arc := fun A h : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ A ∧ a ≤ q ∧ a.Coprime q ∧
    |t-(a:ℝ)/q| ≤ (h:ℝ)/((q:ℝ)*n)}
  let M := arc C (H C) \ arc B (H B)
  have hmArc (A h : ℕ) : MeasurableSet (arc A h) := by
    dsimp only [arc]
    simp only [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
    simp only [← and_assoc]
    rw [Set.ofPred_and]
    exact (MeasurableSet.const _).inter
      ((isClosed_le (continuous_id.sub continuous_const).abs continuous_const).measurableSet)
  have hm : MeasurableSet M := (hmArc _ _).diff (hmArc _ _)
  let d := fun p : ℕ × ℕ => (p.1:ℤ)+(p.2:ℤ)-(n:ℤ)
  let R := range (n+1)
  let P := (R.product R).filter (fun p => d p ≠ 0 ∧ Even (d p))
  let S := P.filter (fun p => (d p).natAbs ≤ D)
  let T := P.filter (fun p => D < (d p).natAbs)
  let w := fun k : ℕ => if k.Prime then Real.log (k:ℝ) else 0
  let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
  let f := fun (p : ℕ × ℕ) (t : ℝ) =>
    ((w p.1 * w p.2 : ℝ):ℂ) * E (((p.1:ℝ)+(p.2:ℝ)-(n:ℝ))*t)
  let F := fun (s : Finset (ℕ × ℕ)) (t : ℝ) => ∑ p ∈ s, f p t
  let J := fun (s : Finset (ℕ × ℕ)) => ∫ t in (0:ℝ)..1, M.indicator (F s) t
  have hs : -(ε/2*n) ≤ (J S).re := short n ((le_max_left _ _).trans hn) he
  have ht : -(ε/2*n) ≤ (J T).re := long n ((le_max_right _ _).trans hn) he
  have hi (s : Finset (ℕ × ℕ)) : IntervalIntegrable (M.indicator (F s)) volume 0 1 := by
    have hc : Continuous (F s) := continuous_finsetSum _ fun p _ => by dsimp only [f,E]; fun_prop
    exact ⟨(hc.intervalIntegrable 0 1).1.indicator hm, (hc.intervalIntegrable 0 1).2.indicator hm⟩
  have hj : J P = J S + J T := by
    dsimp only [J]
    rw [← intervalIntegral.integral_add (hi S) (hi T)]
    apply intervalIntegral.integral_congr
    intro t _
    by_cases h : t ∈ M
    · simp only [Set.indicator_of_mem h, F, S, T]
      simpa only [Nat.not_le] using
        (Finset.sum_filter_add_sum_filter_not P (fun p => (d p).natAbs ≤ D) (fun p => f p t)).symm
    · simp only [Set.indicator_of_notMem h, add_zero]
  change -(ε*n) ≤ (J P).re
  rw [hj, Complex.add_re]
  linarith only [hs, ht]
