import Goldbach.Linnik4
import Goldbach.Linnik5

/-! Linnik representations and the full quantitative estimates, including the signed form. -/

namespace Goldbach.Canonical

open Finset Filter
open scoped BigOperators Classical

theorem linnik_four_powers_grh (H : DirichletLZerosOnLine) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      ∃ p q ν₁ ν₂ ν₃ ν₄ : ℕ, p.Prime ∧ q.Prime ∧
        1 ≤ ν₁ ∧ 1 ≤ ν₂ ∧ 1 ≤ ν₃ ∧ 1 ≤ ν₄ ∧
        p + q + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ + 2 ^ ν₄ = N :=
  Goldbach.linnik_four_powers_grh H

theorem linnik_five_powers (H : DirichletLZerosOnLine) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      ∃ p q ν₁ ν₂ ν₃ ν₄ ν₅ : ℕ, p.Prime ∧ q.Prime ∧
        1 ≤ ν₁ ∧ 1 ≤ ν₂ ∧ 1 ≤ ν₃ ∧ 1 ≤ ν₄ ∧ 1 ≤ ν₅ ∧
        p + q + 2 ^ ν₁ + 2 ^ ν₂ + 2 ^ ν₃ + 2 ^ ν₄ + 2 ^ ν₅ = N :=
  Goldbach.linnik_five_powers H

private theorem squarefreeWeight_eq (d : ℕ) :
    Goldbach.Linnik.hWeight d =
      if Odd d ∧ Squarefree d then ∏ p ∈ d.primeFactors, 1 / ((p : ℝ) - 2) else 0 := by
  by_cases hd : Odd d ∧ Squarefree d
  · simp only [Goldbach.Linnik.hWeight, if_pos (show Goldbach.Linnik.eligible d from hd), if_pos hd]
  · simp only [Goldbach.Linnik.hWeight, if_neg (show ¬ Goldbach.Linnik.eligible d from hd), if_neg hd]

private theorem order_mass_eq :
    Goldbach.Linnik.sigma = ∑' d : ℕ,
      (if Odd d ∧ Squarefree d then ∏ p ∈ d.primeFactors, 1 / ((p : ℝ) - 2) else (0 : ℝ)) /
        (if d = 1 then 1 else orderOf (2 : ZMod d) : ℕ) := by
  unfold Goldbach.Linnik.sigma
  apply tsum_congr
  intro d
  rw [Goldbach.Linnik.orderTerm, squarefreeWeight_eq, Goldbach.Linnik.ord]

private theorem odd_order_mass_eq :
    Goldbach.Linnik4.sigmaOdd = ∑' d : ℕ,
      let o := if d = 1 then 1 else orderOf (2 : ZMod d)
      if (Odd d ∧ Squarefree d) ∧ ¬ 3 ∣ d ∧ Odd o then
        (if Odd d ∧ Squarefree d then ∏ p ∈ d.primeFactors, 1 / ((p : ℝ) - 2) else (0 : ℝ)) /
          (2 * (o : ℝ))
      else 0 := by
  unfold Goldbach.Linnik4.sigmaOdd
  apply tsum_congr
  intro d
  by_cases hd : Goldbach.Linnik.eligible d ∧ ¬ 3 ∣ d ∧ Odd (Goldbach.Linnik.ord d)
  · rw [if_pos hd]
    have h : (Odd d ∧ Squarefree d) ∧ ¬ 3 ∣ d ∧
        Odd (if d = 1 then 1 else orderOf (2 : ZMod d)) := hd
    rw [if_pos h, squarefreeWeight_eq, Goldbach.Linnik.ord]
  · rw [if_neg hd]
    have h : ¬ ((Odd d ∧ Squarefree d) ∧ ¬ 3 ∣ d ∧
        Odd (if d = 1 then 1 else orderOf (2 : ZMod d))) := hd
    rw [if_neg h]

set_option maxHeartbeats 1600000 in
theorem linnik_four_powers_grh_weighted (H : DirichletLZerosOnLine) :
    let ell := fun N : ℕ => ⌊Real.log ((N : ℝ) / (16 * Real.log N ^ 2)) / Real.log 2⌋₊
    let C₂ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else (1 : ℝ)
    let w := fun d : ℕ =>
      if Odd d ∧ Squarefree d then ∏ p ∈ d.primeFactors, 1 / ((p : ℝ) - 2) else (0 : ℝ)
    let ord := fun d : ℕ => if d = 1 then 1 else orderOf (2 : ZMod d)
    let σ := ∑' d : ℕ, w d / (ord d : ℝ)
    let σodd := ∑' d : ℕ,
      if (Odd d ∧ Squarefree d) ∧ ¬ 3 ∣ d ∧ Odd (ord d) then w d / (2 * (ord d : ℝ)) else 0
    let same := (1 + (1 / 5 : ℝ) ^ 2) *
      ((1 - 4999 / 10000 : ℝ) * Real.log 2 + (8 / 2 - 1 : ℝ) * 2 * C₂ * (σ - σodd))
    let mixed := (1 - (1 / 5 : ℝ) ^ 2) * ((8 / 2 - 1 : ℝ) * 2 * C₂ * σodd)
    let margin := fun N : ℕ =>
      let c := if N % 3 = 0 then (241300793487 / 250000000000 : ℝ) else 121262154483 / 125000000000
      let b := if N % 3 = 0 then (2671851 / 12500000 : ℝ) else 693987 / 3125000
      2 * C₂ * (c - b * (σ - 964728963181 / 500000000000)) -
        (389 / 2500 * same + 5703 / 40000 * mixed)
    let design : List ((ℕ × ℕ × ℕ × ℕ) × ℝ) :=
      [((0, 4, 0, 0), 1), ((1, 3, 0, 0), 529031 / 250000), ((2, 2, 0, 0), 219937 / 50000),
       ((3, 1, 0, 0), 191671 / 50000), ((4, 0, 0, 0), 140199 / 200000),
       ((3, 0, 0, 0), -(152351 / 1000000)), ((2, 1, 0, 0), -(41547 / 100000)),
       ((1, 2, 0, 0), -(5529 / 12500)), ((0, 3, 0, 0), -(144383 / 1000000)),
       ((2, 0, 0, 0), -(27197 / 1000000)), ((1, 1, 0, 0), -(30407 / 1000000)),
       ((0, 2, 0, 0), -(6171 / 1000000)), ((1, 0, 1, 0), -(1571 / 500000)),
       ((1, 0, 0, 1), -(5017 / 1000000)), ((0, 1, 0, 1), -(103 / 50000))]
    let signedCount := fun N : ℕ =>
      let κ := if N % 3 = 2 then (1 / 5 : ℝ) else -(1 / 5)
      let weight := fun n : ℕ => if n % 3 = 1 then 1 + κ else if n % 3 = 2 then 1 - κ else 0
      let f := fun n : ℕ => (weight n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ)
      let evens := (Icc 1 (ell N)).filter Even
      let odds := (Icc 1 (ell N)).filter Odd
      let terms := if N % 3 = 1 then
        design.map (fun ((a, b, c, d), v) => ((b, a, d, c), v))
      else design
      (terms.map fun ((a, b, c, d), v) =>
        v * (ell N : ℝ) ^ (4 - (a + b + c + d)) *
          ∑ pe : Fin a → ↥evens, ∑ po : Fin b → ↥odds,
            ∑ qe : Fin c → ↥evens, ∑ qo : Fin d → ↥odds,
              let n : ℕ := N + (∑ i, 2 ^ (qe i : ℕ)) + (∑ i, 2 ^ (qo i : ℕ)) -
                ((∑ i, 2 ^ (pe i : ℕ)) + (∑ i, 2 ^ (po i : ℕ)))
              (∑ p ∈ (Icc 1 N).filter (fun p => p < n ∧ n - p ≤ N), f p * f (n - p)).re).sum
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      (margin N - ε) * ((N : ℝ) * (ell N : ℝ) ^ 4) ≤ signedCount N) ∧
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      (5 / 1000 : ℝ) * ((N : ℝ) * (ell N : ℝ) ^ 4) ≤
        ∑ t : Fin 4 → Fin (ell N),
          let n : ℕ := N - ∑ i, 2 ^ ((t i).val + 1)
          ∑ p ∈ (Icc 1 (n - 1)).filter (fun p => p.Prime ∧ (n - p).Prime),
            Real.log p * Real.log (n - p : ℕ) := by
  have h := Goldbach.linnik_four_powers_grh_weighted H
  refine ⟨?_, h.2⟩
  intro ε hε
  filter_upwards [h.1 ε hε] with N hN heven
  convert hN heven using 1
  · have hclass : Goldbach.Linnik4.cls N = 0 ↔ N % 3 = 0 := by
      unfold Goldbach.Linnik4.cls
      split <;> omega
    simp only [Goldbach.Linnik4.margin4, Goldbach.Linnik4.mainFloor4, Goldbach.Linnik4.certMain,
      Goldbach.Linnik4.tailCoef, Goldbach.Linnik4.retained4, Goldbach.Linnik4.pairCost4,
      Goldbach.Linnik4.sameConstant, Goldbach.Linnik4.mixConstant, Goldbach.Linnik4.majA,
      Goldbach.Linnik4.majB, Goldbach.Linnik4.kap, Goldbach.Linnik4.beta4, Goldbach.Linnik5.selbergCs,
      Goldbach.Linnik5.selbergC₁, Goldbach.Linnik.C₂, Goldbach.Linnik.twinFactor, order_mass_eq,
      odd_order_mass_eq, Goldbach.Linnik.scale, Goldbach.Linnik.ell, hclass]
  · let encode : Goldbach.Linnik4.Mono × ℝ → (ℕ × ℕ × ℕ × ℕ) × ℝ :=
      fun (m, v) => ((m.a, m.b, m.c, m.d), v)
    unfold Goldbach.Linnik4.TW Goldbach.Linnik4.signedPat
    apply congrArg List.sum
    dsimp only
    conv_lhs =>
      arg 2
      equals (Goldbach.Linnik4.designOf N).map encode =>
        by_cases hm : N % 3 = 1 <;>
          simp only [Goldbach.Linnik4.designOf, hm, if_true, if_false] <;> rfl
    rw [List.map_map]
    apply congrArg (fun f => (Goldbach.Linnik4.designOf N).map f)
    funext mc
    obtain ⟨⟨a, b, c, d⟩, v⟩ := mc
    rfl

theorem linnik_five_powers_weighted (H : DirichletLZerosOnLine) :
    let ell := fun N : ℕ => ⌊Real.log ((N : ℝ) / (16 * Real.log N ^ 2)) / Real.log 2⌋₊
    let C₂ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else (1 : ℝ)
    let σ := ∑' d : ℕ,
      (if Odd d ∧ Squarefree d then ∏ p ∈ d.primeFactors, 1 / ((p : ℝ) - 2) else (0 : ℝ)) /
        (if d = 1 then 1 else orderOf (2 : ZMod d) : ℕ)
    let margin := 2 * C₂ * (19953401 / 15552000 - 43 / 400 * (σ - 16 / 9)) -
      7 / 50 * ((1 - 1 / 3 : ℝ) * Real.log 2 + (8 / 2 - 1 : ℝ) * 2 * C₂ * σ)
    let count := fun N : ℕ =>
      ∑ t : Fin 5 → Fin (ell N),
        let n : ℕ := N - ∑ i, 2 ^ ((t i).val + 1)
        ∑ p ∈ (Icc 1 (n - 1)).filter (fun p => p.Prime ∧ (n - p).Prime),
          Real.log p * Real.log (n - p : ℕ)
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      (margin - ε) * ((N : ℝ) * (ell N : ℝ) ^ 5) ≤ count N) ∧
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      (1 / 2 : ℝ) * ((N : ℝ) * (ell N : ℝ) ^ 5) ≤ count N :=
  by
  have h := Goldbach.linnik_five_powers_weighted H
  refine ⟨?_, h.2⟩
  intro ε hε
  filter_upwards [h.1 ε hε] with N hn heven
  convert hn heven using 1
  · simp only [Goldbach.Linnik5.margin5, Goldbach.Linnik5.mainFloor5, Goldbach.Linnik5.jointMin5,
      Goldbach.Linnik5.coeff3, Goldbach.Linnik5.height5, Goldbach.Linnik5.pairConstant5,
      Goldbach.Linnik5.selbergCs, Goldbach.Linnik5.selbergC₁, Goldbach.Linnik5.scale5, Goldbach.Linnik.ell,
      Goldbach.Linnik.C₂, Goldbach.Linnik.twinFactor, order_mass_eq]
  · rfl

end Goldbach.Canonical
