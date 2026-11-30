import Mathlib

open Finset MeasureTheory

-- child 1 zh: 对距离超过原低频截点且不超过 n 减去四分之三幂窗口的偶数频率，证明原弧带上的实部积分下界。
-- child 1 en: Prove the prescribed signed lower bound on the middle even frequencies above the original short cutoff and below the terminal window.
-- child 2 zh: 对剩下的不超过 n 的终端偶数频率窗口，证明同一弧带上的实部积分下界。
-- child 2 en: Prove the same signed lower bound on the remaining terminal window of even frequencies.
set_option maxHeartbeats 1500000 in
theorem Conjectures.Cuts.Cut19f4b2c0b84b2d20623207d1
  (hMid : (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ x4 ≥ x3,         Even x4 →           have x7 : ℕ := Nat.log (2 : ℕ) (x4 + (2 : ℕ));           have x8 : ℕ := ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊;           have x9 : ℕ := ⌊√(↑x4 : ℝ) / (↑x7 : ℝ) ^ (4 : ℕ)⌋₊;           have x10 : ℕ → ℕ := fun (x10 : ℕ) => (256 : ℕ) * x10 * x7 ^ (2 : ℕ);           have x11 : ℕ → ℕ → Set ℝ := fun (x11 x12 : ℕ) => {x13 : ℝ | ∃ (x14 : ℕ) (x15 : ℕ), (1 : ℕ) ≤ x14 ∧ x14 ≤ x11 ∧ x15 ≤ x14 ∧ x15.Coprime x14 ∧ |x13 - (↑x15 : ℝ) / (↑x14 : ℝ)| ≤ (↑x12 : ℝ) / ((↑x14 : ℝ) * (↑x4 : ℝ))};           have x12 : ℕ → ℝ := fun (x12 : ℕ) => if Nat.Prime x12 then Real.log (↑x12 : ℝ) else (0 : ℝ);           have x13 : ℝ → ℂ := fun (x13 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x13) : ℂ) * Complex.I);           have x14 : Finset ℕ := Finset.range (x4 + (1 : ℕ));           have x15 : ℕ × ℕ → ℤ := fun (x15 : ℕ × ℕ) => (↑x15.1 : ℤ) + (↑x15.2 : ℤ) - (↑x4 : ℤ);           have x16 : Finset (ℕ × ℕ) := {x16 ∈ x14.product x14 | x15 x16 ≠ (0 : ℤ) ∧ Even (x15 x16)};           -(x1 * (↑x4 : ℝ)) ≤ (∫ (x17 : ℝ) in (0 : ℝ)..(1 : ℝ), (x11 x9 (x10 x9) \ x11 x8 (x10 x8)).indicator (fun (x18 : ℝ) => ∑ x19 ∈ x16 with x9 * x7 ^ (2 : ℕ) < (x15 x19).natAbs ∧ (x15 x19).natAbs ≤ x4 - ⌊(x4 : ℝ) ^ (3/4 : ℝ) / 2⌋₊, (↑(x12 x19.1 * x12 x19.2) : ℂ) * x13 (((↑x19.1 : ℝ) + (↑x19.2 : ℝ) - (↑x4 : ℝ)) * x18)) x17).re))
  (hEnd : (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ x4 ≥ x3,         Even x4 →           have x7 : ℕ := Nat.log (2 : ℕ) (x4 + (2 : ℕ));           have x8 : ℕ := ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊;           have x9 : ℕ := ⌊√(↑x4 : ℝ) / (↑x7 : ℝ) ^ (4 : ℕ)⌋₊;           have x10 : ℕ → ℕ := fun (x10 : ℕ) => (256 : ℕ) * x10 * x7 ^ (2 : ℕ);           have x11 : ℕ → ℕ → Set ℝ := fun (x11 x12 : ℕ) => {x13 : ℝ | ∃ (x14 : ℕ) (x15 : ℕ), (1 : ℕ) ≤ x14 ∧ x14 ≤ x11 ∧ x15 ≤ x14 ∧ x15.Coprime x14 ∧ |x13 - (↑x15 : ℝ) / (↑x14 : ℝ)| ≤ (↑x12 : ℝ) / ((↑x14 : ℝ) * (↑x4 : ℝ))};           have x12 : ℕ → ℝ := fun (x12 : ℕ) => if Nat.Prime x12 then Real.log (↑x12 : ℝ) else (0 : ℝ);           have x13 : ℝ → ℂ := fun (x13 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x13) : ℂ) * Complex.I);           have x14 : Finset ℕ := Finset.range (x4 + (1 : ℕ));           have x15 : ℕ × ℕ → ℤ := fun (x15 : ℕ × ℕ) => (↑x15.1 : ℤ) + (↑x15.2 : ℤ) - (↑x4 : ℤ);           have x16 : Finset (ℕ × ℕ) := {x16 ∈ x14.product x14 | x15 x16 ≠ (0 : ℤ) ∧ Even (x15 x16)};           -(x1 * (↑x4 : ℝ)) ≤ (∫ (x17 : ℝ) in (0 : ℝ)..(1 : ℝ), (x11 x9 (x10 x9) \ x11 x8 (x10 x8)).indicator (fun (x18 : ℝ) => ∑ x19 ∈ x16 with x9 * x7 ^ (2 : ℕ) < (x15 x19).natAbs ∧ x4 - ⌊(x4 : ℝ) ^ (3/4 : ℝ) / 2⌋₊ < (x15 x19).natAbs, (↑(x12 x19.1 * x12 x19.2) : ℂ) * x13 (((↑x19.1 : ℝ) + (↑x19.2 : ℝ) - (↑x4 : ℝ)) * x18)) x17).re)) : (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ x4 ≥ x3,         Even x4 →           have x7 : ℕ := Nat.log (2 : ℕ) (x4 + (2 : ℕ));           have x8 : ℕ := ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊;           have x9 : ℕ := ⌊√(↑x4 : ℝ) / (↑x7 : ℝ) ^ (4 : ℕ)⌋₊;           have x10 : ℕ → ℕ := fun (x10 : ℕ) => (256 : ℕ) * x10 * x7 ^ (2 : ℕ);           have x11 : ℕ → ℕ → Set ℝ := fun (x11 x12 : ℕ) => {x13 : ℝ | ∃ (x14 : ℕ) (x15 : ℕ), (1 : ℕ) ≤ x14 ∧ x14 ≤ x11 ∧ x15 ≤ x14 ∧ x15.Coprime x14 ∧ |x13 - (↑x15 : ℝ) / (↑x14 : ℝ)| ≤ (↑x12 : ℝ) / ((↑x14 : ℝ) * (↑x4 : ℝ))};           have x12 : ℕ → ℝ := fun (x12 : ℕ) => if Nat.Prime x12 then Real.log (↑x12 : ℝ) else (0 : ℝ);           have x13 : ℝ → ℂ := fun (x13 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x13) : ℂ) * Complex.I);           have x14 : Finset ℕ := Finset.range (x4 + (1 : ℕ));           have x15 : ℕ × ℕ → ℤ := fun (x15 : ℕ × ℕ) => (↑x15.1 : ℤ) + (↑x15.2 : ℤ) - (↑x4 : ℤ);           have x16 : Finset (ℕ × ℕ) := {x16 ∈ x14.product x14 | x15 x16 ≠ (0 : ℤ) ∧ Even (x15 x16)};           -(x1 * (↑x4 : ℝ)) ≤ (∫ (x17 : ℝ) in (0 : ℝ)..(1 : ℝ), (x11 x9 (x10 x9) \ x11 x8 (x10 x8)).indicator (fun (x18 : ℝ) => ∑ x19 ∈ x16 with x9 * x7 ^ (2 : ℕ) < (x15 x19).natAbs, (↑(x12 x19.1 * x12 x19.2) : ℂ) * x13 (((↑x19.1 : ℝ) + (↑x19.2 : ℝ) - (↑x4 : ℝ)) * x18)) x17).re) := by
  let cap (n C H : ℕ) : Set ℝ :=
    {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ C ∧ a ≤ q ∧ a.Coprime q ∧ |t - (a : ℝ)/q| ≤ (H : ℝ)/((q : ℝ)*n)}
  let mask (n : ℕ) : Set ℝ :=
    let L := Nat.log 2 (n+2)
    let B := ⌊(n:ℝ)^(1/3:ℝ)⌋₊
    let C := ⌊Real.sqrt (n:ℝ)/(L:ℝ)^4⌋₊
    let H := fun A : ℕ => 256*A*L^2
    cap n C (H C) \ cap n B (H B)
  let D (n : ℕ) : ℕ :=
    let L := Nat.log 2 (n+2)
    (⌊Real.sqrt (n:ℝ)/(L:ℝ)^4⌋₊ : ℕ) * L^2
  let E (n : ℕ) : ℕ := n - ⌊(n:ℝ)^(3/4:ℝ)/2⌋₊
  let weight (k : ℕ) : ℝ := if k.Prime then Real.log k else 0
  let phase (x : ℝ) : ℂ := Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
  let offset (n : ℕ) (p : ℕ × ℕ) : ℤ := (p.1:ℤ)+p.2-n
  let dist (n : ℕ) (p : ℕ × ℕ) : ℕ := (offset n p).natAbs
  let base (n : ℕ) := ((range (n+1)).product (range (n+1))).filter (fun p => offset n p ≠ 0 ∧ Even (offset n p))
  let term (n : ℕ) (p : ℕ × ℕ) (t : ℝ) : ℂ :=
    ((weight p.1 * weight p.2 : ℝ):ℂ)*phase (((p.1:ℝ)+p.2-n)*t)
  let integralFor (n : ℕ) (P : (ℕ × ℕ) → Prop) [DecidablePred P] : ℝ :=
    (∫ t in (0:ℝ)..1, (mask n).indicator (fun u => ∑ p ∈ (base n).filter P, term n p u) t).re

  have capMeasurable (n C H : ℕ) : MeasurableSet (cap n C H) := by
    unfold cap
    simp only [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
    simp only [← and_assoc]
    rw [Set.ofPred_and]
    exact (MeasurableSet.const _).inter
      ((isClosed_le (continuous_id.sub continuous_const).abs continuous_const).measurableSet)

  have joinIntegral (n : ℕ) :
      integralFor n (fun p => D n < dist n p) =
        integralFor n (fun p => D n < dist n p ∧ dist n p ≤ E n) +
        integralFor n (fun p => D n < dist n p ∧ E n < dist n p) := by
    let A := (base n).filter (fun p => D n < dist n p ∧ dist n p ≤ E n)
    let B := (base n).filter (fun p => D n < dist n p ∧ E n < dist n p)
    have disj : Disjoint A B := by
      apply disjoint_left.mpr
      intro p hp hq
      exact (not_lt_of_ge (mem_filter.mp hp).2.2) (mem_filter.mp hq).2.2
    have full : (base n).filter (fun p => D n < dist n p) = A ∪ B := by
      ext p
      simp only [A,B,mem_filter,mem_union]
      constructor
      · rintro ⟨ha,hp⟩
        rcases le_or_gt (dist n p) (E n) with h | h
        · exact .inl ⟨ha,hp,h⟩
        · exact .inr ⟨ha,hp,h⟩
      · rintro (⟨ha,hp,_⟩ | ⟨ha,hp,_⟩) <;> exact ⟨ha,hp⟩
    let F (s : Finset (ℕ × ℕ)) (t : ℝ) := (mask n).indicator (fun u => ∑ p ∈ s, term n p u) t
    have int (s : Finset (ℕ × ℕ)) : IntervalIntegrable (F s) volume 0 1 := by
      have hc : Continuous (fun t => ∑ p ∈ s, term n p t) := continuous_finsetSum _ (fun p _ => by unfold term phase; fun_prop)
      have hm : MeasurableSet (mask n) := (capMeasurable ..).diff (capMeasurable ..)
      exact ⟨(hc.intervalIntegrable 0 1).1.indicator hm, (hc.intervalIntegrable 0 1).2.indicator hm⟩
    change (∫ t in (0:ℝ)..1, F _ t).re = (∫ t in (0:ℝ)..1, F A t).re + (∫ t in (0:ℝ)..1, F B t).re
    rw [full, ← Complex.add_re, ← intervalIntegral.integral_add (int A) (int B)]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    by_cases ht : t ∈ mask n
    · simp only [F, Set.indicator_of_mem ht, sum_union disj]
    · simp [F, Set.indicator_of_notMem ht]

  change (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, Even n → -(ε*(n:ℝ)) ≤ integralFor n (fun p => D n < dist n p ∧ dist n p ≤ E n)) at hMid
  change (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, Even n → -(ε*(n:ℝ)) ≤ integralFor n (fun p => D n < dist n p ∧ E n < dist n p)) at hEnd
  intro ε hε
  obtain ⟨a,ha⟩ := hMid (ε/2) (half_pos hε)
  obtain ⟨b,hb⟩ := hEnd (ε/2) (half_pos hε)
  refine ⟨max a b, fun n hn he => ?_⟩
  change -(ε*(n:ℝ)) ≤ integralFor n (fun p => D n < dist n p)
  rw [joinIntegral n]
  linarith only [ha n ((le_max_left ..).trans hn) he, hb n ((le_max_right ..).trans hn) he]

