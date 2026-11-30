import Mathlib

-- child 1 zh: 用不超过包长度的额外素数修正模三十模型后，真实素数对与细模型之差的块内加权二倍和最终至多为 n/147456。
-- child 1 en: After refining the wheel by primes from seven through the packet length, the weighted doubled correlation discrepancy is eventually at most n/147456.
-- child 2 zh: 细模型相对模三十模型的局部修正乘以配对长度后，其块内加权二倍和最终至多为 n/147456。
-- child 2 en: The local correction from the coarse to the refined wheel, scaled by the pair count and centered cosine weights, has doubled sum eventually at most n/147456.
theorem Conjectures.Cuts.Cutdce85b4395ecd2b9a464076f (h₁ : (have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - ↑x6 / ↑x5| ≤ ↑(x2 x3) / (↑x5 * ↑x3)}; have x6 : ℕ → ℕ := fun (x6 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x6 / (2 : ℕ)); have x7 : ℕ → ℝ → ℝ := fun (x7 : ℕ) (x8 : ℝ) => (∑ x9 ∈ Finset.range (x6 x7), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑(x6 x7); have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | x9 ∉ x3 x8 ∧ (1 / 2 : ℝ) < x7 x8 x9}; have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => intervalIntegral ((x8 x9).indicator fun (x11 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x10 * x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x10 : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun (x10 x11 : ℕ) (x12 : ℕ → ℝ) => ∑ x13 ∈ Finset.range (x10 + (1 : ℕ) - x11), x12 x13 * x12 (x13 + x11); have x11 : ℕ → ℝ := fun (x11 : ℕ) => if (2 : ℕ) ∣ x11 then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ x11 then (2 : ℝ) else (1 : ℝ)) * if (5 : ℕ) ∣ x11 then (4 : ℝ) else (3 : ℝ) else (0 : ℝ); let x13 (n : ℕ) := (Finset.Icc (max (x6 n ^ 2 + 1) ⌊Real.exp ((x6 n : ℝ)/16)⌋₊) n.sqrt.sqrt).filter Even; have x15 : ℕ → ℕ → ℝ := fun (x15 x16 : ℕ) =>   have x17 : Finset ℕ := {x17 ∈ x13 x15 | Nat.log (2 : ℕ) x17 = Nat.log (2 : ℕ) x16};   (∑ x18 ∈ x17, x9 x15 x18) / ↑x17.card; let M (n h : ℕ) : ℝ := x11 h * ∏ p ∈ (Finset.Icc 7 (x6 n)).filter Nat.Prime,
      ((p:ℝ) * ((p:ℝ) - (if p ∣ h then 1 else 2))) / ((p:ℝ)-1)^2;
    ∃ N : ℕ, ∀ n ≥ N, Even n → 2 * (∑ h ∈ x13 n, (x10 n h (fun k => if Nat.Prime k ∧ n < k^3 then Real.log k else 0) - (↑(n+1-h):ℝ) * M n h) * (x9 n h - x15 n h)) ≤ (n:ℝ)/147456)) (h₂ : (have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - ↑x6 / ↑x5| ≤ ↑(x2 x3) / (↑x5 * ↑x3)}; have x6 : ℕ → ℕ := fun (x6 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x6 / (2 : ℕ)); have x7 : ℕ → ℝ → ℝ := fun (x7 : ℕ) (x8 : ℝ) => (∑ x9 ∈ Finset.range (x6 x7), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑(x6 x7); have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | x9 ∉ x3 x8 ∧ (1 / 2 : ℝ) < x7 x8 x9}; have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => intervalIntegral ((x8 x9).indicator fun (x11 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x10 * x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x11 : ℕ → ℝ := fun (x11 : ℕ) => if (2 : ℕ) ∣ x11 then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ x11 then (2 : ℝ) else (1 : ℝ)) * if (5 : ℕ) ∣ x11 then (4 : ℝ) else (3 : ℝ) else (0 : ℝ); let x13 (n : ℕ) := (Finset.Icc (max (x6 n ^ 2 + 1) ⌊Real.exp ((x6 n : ℝ)/16)⌋₊) n.sqrt.sqrt).filter Even; have x15 : ℕ → ℕ → ℝ := fun (x15 x16 : ℕ) =>   have x17 : Finset ℕ := {x17 ∈ x13 x15 | Nat.log (2 : ℕ) x17 = Nat.log (2 : ℕ) x16};   (∑ x18 ∈ x17, x9 x15 x18) / ↑x17.card; let M (n h : ℕ) : ℝ := x11 h * ∏ p ∈ (Finset.Icc 7 (x6 n)).filter Nat.Prime,
      ((p:ℝ) * ((p:ℝ) - (if p ∣ h then 1 else 2))) / ((p:ℝ)-1)^2;
    ∃ N : ℕ, ∀ n ≥ N, Even n → 2 * (∑ h ∈ x13 n, ((↑(n+1-h):ℝ) * (M n h - x11 h)) * (x9 n h - x15 n h)) ≤ (n:ℝ)/147456)) : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - ↑x6 / ↑x5| ≤ ↑(x2 x3) / (↑x5 * ↑x3)}; have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => if x5 ^ (3 : ℕ) ≤ x4 then x1 x5 else (0 : ℝ); have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => x1 x6 - x4 x5 x6; have x6 : ℕ → ℕ := fun (x6 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x6 / (2 : ℕ)); have x7 : ℕ → ℝ → ℝ := fun (x7 : ℕ) (x8 : ℝ) => (∑ x9 ∈ Finset.range (x6 x7), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑(x6 x7); have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | x9 ∉ x3 x8 ∧ (1 / 2 : ℝ) < x7 x8 x9}; have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => intervalIntegral ((x8 x9).indicator fun (x11 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x10 * x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x10 : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun (x10 x11 : ℕ) (x12 : ℕ → ℝ) => ∑ x13 ∈ Finset.range (x10 + (1 : ℕ) - x11), x12 x13 * x12 (x13 + x11); have x11 : ℕ → ℝ := fun (x11 : ℕ) => if (2 : ℕ) ∣ x11 then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ x11 then (2 : ℝ) else (1 : ℝ)) * if (5 : ℕ) ∣ x11 then (4 : ℝ) else (3 : ℝ) else (0 : ℝ); have x12 : ℕ → Finset ℕ := fun (x12 : ℕ) => {x13 ∈ Finset.Icc (x6 x12 ^ (2 : ℕ) + (1 : ℕ)) x12 | Even x13 ∧ x13 ≤ x12.sqrt.sqrt}; have x13 : ℕ → Finset ℕ := fun (x13 : ℕ) => x12 x13 \ {x14 ∈ x12 x13 | x14 < ⌊Real.exp (↑(x6 x13) / (16 : ℝ))⌋₊}; have x14 : ℕ → ℕ → ℝ := fun (x14 x15 : ℕ) => x10 x14 x15 (x5 x14) - ↑(x14 + (1 : ℕ) - x15) * x11 x15; have x15 : ℕ → ℕ → ℝ := fun (x15 x16 : ℕ) =>   have x17 : Finset ℕ := {x17 ∈ x13 x15 | Nat.log (2 : ℕ) x17 = Nat.log (2 : ℕ) x16};   (∑ x18 ∈ x17, x9 x15 x18) / ↑x17.card; ∃ (x16 : ℕ), ∀ x17 ≥ x16, Even x17 → (2 : ℝ) * ∑ x20 ∈ x13 x17, x14 x17 x20 * (x9 x17 x20 - x15 x17 x20) ≤ ↑x17 / (73728 : ℝ)) := by
  intro w Q arcs low high L K B V A W F R D avg
  let M (n h : ℕ) : ℝ := W h * ∏ p ∈ (Finset.Icc 7 (L n)).filter Nat.Prime,
    ((p:ℝ) * ((p:ℝ) - (if p ∣ h then 1 else 2))) / ((p:ℝ)-1)^2
  let R' (n : ℕ) := (Finset.Icc (max (L n ^ 2 + 1) ⌊Real.exp ((L n : ℝ)/16)⌋₊) n.sqrt.sqrt).filter Even
  have sets (n : ℕ) : R' n = R n := by
    ext h
    have hroot : n.sqrt.sqrt ≤ n := (Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _)
    by_cases hev : Even h <;> simp [R', R, F, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, max_le_iff, hev] <;> omega
  have weights (n : ℕ) : (fun k : ℕ => if Nat.Prime k ∧ n < k^3 then Real.log k else 0) = high n := by
    funext k
    by_cases hp : Nat.Prime k <;> by_cases hb : k^3 ≤ n <;>
      simp [w, high, low, hp, hb, Nat.lt_of_not_ge, *]
  obtain ⟨N₁, H₁⟩ := h₁
  obtain ⟨N₂, H₂⟩ := h₂
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn he
  specialize H₁ n (by omega) he
  specialize H₂ n (by omega) he
  let t (h : ℕ) := V n h - avg n h
  let k (h : ℕ) : ℝ := ↑(n+1-h)
  let avg' (n h : ℕ) := let J := (R' n).filter (fun k => Nat.log 2 k = Nat.log 2 h);
                           (∑ k ∈ J, V n k) / (J.card : ℝ)
  have avgeq (n h : ℕ) : avg' n h = avg n h := by simp only [avg', sets, avg]
  change 2 * (∑ h ∈ R' n, (A n h (fun k => if Nat.Prime k ∧ n < k^3 then Real.log k else 0) - k h * M n h) * (V n h - avg' n h)) ≤ _ at H₁
  change 2 * (∑ h ∈ R' n, (k h * (M n h - W h)) * (V n h - avg' n h)) ≤ _ at H₂
  simp only [sets, weights, avgeq] at H₁ H₂
  change 2 * (∑ h ∈ R n, (A n h (high n) - k h * M n h) * t h) ≤ (n:ℝ)/147456 at H₁
  change 2 * (∑ h ∈ R n, (k h * (M n h - W h)) * t h) ≤ (n:ℝ)/147456 at H₂
  have decompose (h : ℕ) : D n h * t h =
      (A n h (high n) - k h * M n h) * t h + (k h * (M n h - W h)) * t h := by
    change (A n h (high n) - k h * W h) * t h = _
    ring
  change 2 * (∑ h ∈ R n, D n h * t h) ≤ (n:ℝ)/73728
  simp only [decompose, Finset.sum_add_distrib]
  linarith
