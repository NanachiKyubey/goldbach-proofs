import Mathlib
import Conjectures.Goldbach.Type2FixedTargetReciprocalError

-- child 1 zh: 对充分大的目标，宽弧上每个整数模式的积分等于各分母的拉马努金和乘以相应的正弦积分因子之和。
-- child 1 en: For sufficiently large targets the wide-arc integral of each integer mode is the sum of Ramanujan sums weighted by the centered interval sinc factors.
-- child 2 zh: 对偶数目标，远素数对的精确共振和与全体素数对的显式有限核加权和之差为次线性。
-- child 2 en: Along even targets the exact resonance sum over distant prime pairs and the finite kernel sum over all pairs differ by a sublinear error.

open Finset MeasureTheory GoldbachTransitionSquare DyadicMixedB4Fourier

set_option maxHeartbeats 800000 in
theorem Conjectures.Cuts.Cutd303ce8085ab236bedc37894
  (h₁ :
    let K := fun (n : ℕ) (k : ℤ) =>
    let Q : ℕ := ⌊(n:ℝ)^(1/3:ℝ)⌋₊
    let r := fun q : ℕ => ((256*Q*(Nat.log 2 (n+2))^2 : ℕ):ℝ)/((q:ℝ)*n)
    ∑ q ∈ Finset.Icc 1 Q,
      (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        Complex.exp ((k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*(((a:ℝ)/q:ℝ):ℂ))) *
      ((2*r q*Real.sinc (2*Real.pi*(k:ℝ)*r q) : ℝ):ℂ)
    let W := fun n : ℕ =>
    let Q : ℕ := ⌊(n:ℝ)^(1/3:ℝ)⌋₊
    let H : ℕ := 256*Q*(Nat.log 2 (n+2))^2
    {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q ∧ a≤q ∧ a.Coprime q ∧ |t-(a:ℝ)/q|≤(H:ℝ)/((q:ℝ)*n)}
    ∃ T : ℕ, ∀ n ≥ T, ∀ k : ℤ,
      (∫ t in Set.Icc (0:ℝ) 1 ∩ W n, Complex.exp ((k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*(t:ℂ))) = K n k)
  (h₂ :
    let K := fun (n : ℕ) (k : ℤ) =>
    let Q : ℕ := ⌊(n:ℝ)^(1/3:ℝ)⌋₊
    let r := fun q : ℕ => ((256*Q*(Nat.log 2 (n+2))^2 : ℕ):ℝ)/((q:ℝ)*n)
    ∑ q ∈ Finset.Icc 1 Q,
      (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        Complex.exp ((k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*(((a:ℝ)/q:ℝ):ℂ))) *
      ((2*r q*Real.sinc (2*Real.pi*(k:ℝ)*r q) : ℝ):ℂ)
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ n ≥ M, Even n →
    let U : ℕ := ⌊(n:ℝ)^(1/16:ℝ)⌋₊
    let B : ℕ := ⌊(n:ℝ)^(1/4:ℝ)⌋₊
    let P := (Finset.range (n+1)).filter fun p => n.sqrt < p ∧ p.Prime
    let A := P.product P
    let V := (Finset.range (B+1)).product (Finset.range (B+1))
    let D : ℕ := ⌊(n:ℝ)^(5/8:ℝ)⌋₊
    let far := A \ A.filter (fun i => |(i.1:ℤ)-i.2| ≤ D)
    let c := fun (p a : ℕ) => if (p,a) ∈ (P.product (Finset.range (B+1))).filter
      (fun i => U < i.2 ∧ U < i.1 ∧ i.2 * i.1 ≤ n) then
      (((∑ d ∈ a.divisors.filter (fun d => U < d), (ArithmeticFunction.moebius d:ℝ))*Real.log p:ℝ):ℂ) else 0
    let m := fun i : (ℕ×ℕ)×(ℕ×ℕ) => i.2.1*i.1.1+i.2.2*i.1.2
    let w := fun i : (ℕ×ℕ)×(ℕ×ℕ) => c i.1.1 i.2.1*c i.1.2 i.2.2
    ‖(∑ i ∈ (far.product V).filter (fun i => m i=n), w i) -
      ∑ i ∈ A.product V, w i*K n ((m i:ℤ)-n)‖ ≤ ε*(n:ℝ)) :
  (have x1 : ℤ → ℝ → ℂ := fun (x1 : ℤ) (x2 : ℝ) => Complex.exp ((↑x1 : ℂ) * ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I) * (↑x2 : ℂ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 16 : ℝ)⌋₊; have x3 : ℕ → ℕ := fun (x3 : ℕ) => ⌊(↑x3 : ℝ) ^ (1 / 4 : ℝ)⌋₊; have x4 : ℕ → Finset ℕ := fun (x4 : ℕ) => {x5 ∈ Finset.range (x4 + (1 : ℕ)) | x4.sqrt < x5 ∧ Nat.Prime x5}; have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (5 / 8 : ℝ)⌋₊; have x6 : ℕ → ℕ → ℕ → ℂ := fun (x6 x7 x8 : ℕ) => if (x7, x8) ∈ {x9 ∈ (x4 x6).product (Finset.range (x3 x6 + (1 : ℕ))) | x2 x6 < x9.2 ∧ x2 x6 < x9.1 ∧ x9.2 * x9.1 ≤ x6} then (↑((∑ x9 ∈ x8.divisors with x2 x6 < x9, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x9) : ℝ)) * Real.log (↑x7 : ℝ)) : ℂ) else (0 : ℂ); have x7 : ℕ → ℕ → ℝ → ℂ := fun (x7 x8 : ℕ) (x9 : ℝ) => ∑ x10 ∈ Finset.range (x3 x7 + (1 : ℕ)), x6 x7 x8 x10 * x1 (↑x10 : ℤ) ((↑x8 : ℝ) * x9); have x8 : ℕ → Finset (ℕ × ℕ) := fun (x8 : ℕ) => (x4 x8).product (x4 x8); have x9 : ℕ → Finset (ℕ × ℕ) := fun (x9 : ℕ) => {x10 ∈ x8 x9 | |(↑x10.1 : ℤ) - (↑x10.2 : ℤ)| ≤ (↑(x5 x9) : ℤ)}; have x10 : ℕ → Finset (ℕ × ℕ) → ℝ → ℂ := fun (x10 : ℕ) (x11 : Finset (ℕ × ℕ)) (x12 : ℝ) => (∑ x13 ∈ x11, x7 x10 x13.1 x12 * x7 x10 x13.2 x12) * x1 (-(↑x10 : ℤ)) x12; have x11 : ℕ → Set ℝ := fun (x11 : ℕ) =>   have x12 : ℕ := ⌊(↑x11 : ℝ) ^ (1 / 3 : ℝ)⌋₊;   have x13 : ℕ := (256 : ℕ) * x12 * Nat.log (2 : ℕ) (x11 + (2 : ℕ)) ^ (2 : ℕ);   {x14 : ℝ | ∃ (x15 : ℕ) (x16 : ℕ), (1 : ℕ) ≤ x15 ∧ x15 ≤ x12 ∧ x16 ≤ x15 ∧ x16.Coprime x15 ∧ |x14 - (↑x16 : ℝ) / (↑x15 : ℝ)| ≤ (↑x13 : ℝ) / ((↑x15 : ℝ) * (↑x11 : ℝ))}; ∀ (x12 : ℝ), (0 : ℝ) < x12 → ∃ (x14 : ℕ), ∀ x15 ≥ x14, Even x15 → ‖intervalIntegral (x10 x15 (x8 x15 \ x9 x15)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume - ∫ (x18 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ) ∩ x11 x15, x10 x15 (x8 x15) x18‖ ≤ x12 * (↑x15 : ℝ)) := by
  classical
  let K := fun (n : ℕ) (k : ℤ) =>
    let Q : ℕ := ⌊(n:ℝ)^(1/3:ℝ)⌋₊
    let r := fun q : ℕ => ((256*Q*(Nat.log 2 (n+2))^2 : ℕ):ℝ)/((q:ℝ)*n)
    ∑ q ∈ Finset.Icc 1 Q,
      (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        Complex.exp ((k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*(((a:ℝ)/q:ℝ):ℂ))) *
      ((2*r q*Real.sinc (2*Real.pi*(k:ℝ)*r q) : ℝ):ℂ)
  let W := fun n => wide n (cutoffB n) (arcHeight n)
  let N := fun n => cutoffL n + 1
  let c := fun n => primeRowCoeff n (cutoffU n) (cutoffU n) (cutoffL n)
  let A := fun n => (bigPrimes n) ×ˢ (bigPrimes n)
  let D := fun n : ℕ => ⌊(n:ℝ)^(5/8:ℝ)⌋₊
  let F := fun n => farPairs (bigPrimes n) (D n)
  let V := fun n => (range (N n)) ×ˢ (range (N n))
  let m := fun i : (ℕ×ℕ)×(ℕ×ℕ) => i.2.1*i.1.1+i.2.2*i.1.2
  let w := fun n (i : (ℕ×ℕ)×(ℕ×ℕ)) => c n i.1.1 i.2.1*c n i.1.2 i.2.2
  change ∃ T : ℕ, ∀ n ≥ T, ∀ k : ℤ, (∫ t in Set.Icc (0:ℝ) 1 ∩ W n, mode k t) = K n k at h₁
  change ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ n ≥ M, Even n →
    ‖(∑ i ∈ ((F n) ×ˢ (V n)).filter (fun i => m i=n), w n i) -
      ∑ i ∈ (A n) ×ˢ (V n), w n i*K n ((m i:ℤ)-n)‖ ≤ ε*(n:ℝ) at h₂
  change ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ n ≥ M, Even n →
    ‖(∫ t in (0:ℝ)..1, pairRows (F n) (N n) n (c n) t) -
      ∫ t in Set.Icc (0:ℝ) 1 ∩ W n, pairRows (A n) (N n) n (c n) t‖ ≤ ε*(n:ℝ)
  obtain ⟨T,hT⟩ := h₁
  intro ε hε
  obtain ⟨M,hM⟩ := h₂ ε hε
  refine ⟨max M T, ?_⟩
  intro n hn he
  have hfull : (∫ t in (0:ℝ)..1, pairRows (F n) (N n) n (c n) t) =
      ∑ i ∈ ((F n) ×ˢ (V n)).filter (fun i => m i=n), w n i :=
    full_pairRows (F n) (N n) n (c n)
  have wide_expand (S : Set ℝ) (hS : S ⊆ Set.Icc 0 1) (edges : Finset (ℕ × ℕ)) (N n : ℕ)
      (c : ℕ → ℕ → ℂ) :
      (∫ t in S, pairRows edges N n c t) =
      ∑ i ∈ edges ×ˢ (range N ×ˢ range N),
        (c i.1.1 i.2.1 * c i.1.2 i.2.2) *
        (∫ t in S, mode (((i.2.1 * i.1.1 + i.2.2 * i.1.2 : ℕ) : ℤ) - n) t) := by
    classical
    let I := edges ×ˢ (range N ×ˢ range N)
    let z := fun i : (ℕ × ℕ) × (ℕ × ℕ) => c i.1.1 i.2.1 * c i.1.2 i.2.2
    let k := fun i : (ℕ × ℕ) × (ℕ × ℕ) =>
      (((i.2.1 * i.1.1 + i.2.2 * i.1.2 : ℕ) : ℤ) - n)
    have point (t : ℝ) : pairRows edges N n c t = ∑ i ∈ I, z i * mode (k i) t := by
      dsimp only [pairRows, I]
      rw [sum_mul, sum_product]
      refine sum_congr rfl fun i _ => ?_
      unfold row
      rw [sum_mul, sum_mul, sum_product]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum, sum_mul]
      refine sum_congr rfl fun b _ => ?_
      dsimp only [k, z, Prod.fst, Prod.snd]
      have phase : mode (a : ℤ) ((i.1 : ℝ)*t) * mode (b : ℤ) ((i.2 : ℝ)*t) *
          mode (-(n : ℤ)) t = mode (((a*i.1+b*i.2 : ℕ):ℤ)-n) t := by
        unfold mode frequency
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [← phase]
      ring
    have integrable (i : (ℕ × ℕ) × (ℕ × ℕ)) :
        IntegrableOn (fun t => z i * mode (k i) t) S :=
      ((continuous_const.mul (continuous_mode (k i))).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set hS
    change _ = ∑ i ∈ I, z i * ∫ t in S, mode (k i) t
    simp_rw [point]
    rw [integral_finsetSum I (fun i _ => integrable i)]
    exact sum_congr rfl fun i _ => integral_const_mul _ _
  have hwide := wide_expand (Set.Icc (0:ℝ) 1 ∩ W n) Set.inter_subset_left (A n) (N n) n (c n)
  change (∫ t in Set.Icc (0:ℝ) 1 ∩ W n, pairRows (A n) (N n) n (c n) t) =
    ∑ i ∈ (A n) ×ˢ (V n), w n i * ∫ t in Set.Icc (0:ℝ) 1 ∩ W n, mode ((m i:ℤ)-n) t at hwide
  simp_rw [hT n (le_trans (le_max_right M T) hn)] at hwide
  rw [hfull, hwide]
  exact hM n (le_trans (le_max_left M T) hn) he
