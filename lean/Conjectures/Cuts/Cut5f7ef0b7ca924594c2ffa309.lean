import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

-- child 1 zh: 在全部原始有理逼近参数下，控制 Vaughan 短除数项的指数和。
-- child 1 en: Bound the short-divisor Vaughan contribution throughout the original parameter range.
-- child 2 zh: 在全部原始有理逼近参数下，控制 Vaughan 双长因子项的指数和。
-- child 2 en: Bound the double-long-factor Vaughan contribution throughout the original parameter range.

theorem Conjectures.Cuts.Cut5f7ef0b7ca924594c2ffa309
    (h₁ :
      let cut (h : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
        ⟨fun k => if k ≤ h then f k else 0, (ite_eq_left (Nat.zero_le h)).trans f.map_zero⟩
      let L := ArithmeticFunction.vonMangoldt
      let mu : ArithmeticFunction ℝ := ArithmeticFunction.moebius
      let z : ArithmeticFunction ℝ := ArithmeticFunction.zeta
      ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N q : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℤ, ∀ x : ℝ,
        0 < q → q^2 ≤ N → Nat.Coprime a.natAbs q →
        let e := |x - (a : ℝ)/(q : ℝ)|
        e ≤ 1/((q : ℝ)*Real.sqrt (N : ℝ)) →
        let B := max (q : ℝ) ((q : ℝ)*(N : ℝ)*e)
        let U : ℕ := Nat.floor ((N : ℝ)^(1/16 : ℝ))
        let aN : ArithmeticFunction ℝ := cut U mu
        let bN : ArithmeticFunction ℝ := cut U L
        let I_N : ArithmeticFunction ℝ := bN + aN * ArithmeticFunction.log - aN * bN * z
        let T : ℂ := ∑ m ∈ Finset.range N,
          ((I_N m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I)
        2 * ‖T‖ ≤ (N : ℝ)^η * (N : ℝ)/Real.sqrt B)
    (h₂ :
      let cut (h : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
        ⟨fun k => if k ≤ h then f k else 0, (ite_eq_left (Nat.zero_le h)).trans f.map_zero⟩
      let L := ArithmeticFunction.vonMangoldt
      let mu : ArithmeticFunction ℝ := ArithmeticFunction.moebius
      let z : ArithmeticFunction ℝ := ArithmeticFunction.zeta
      ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N q : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℤ, ∀ x : ℝ,
        0 < q → q^2 ≤ N → Nat.Coprime a.natAbs q →
        let e := |x - (a : ℝ)/(q : ℝ)|
        e ≤ 1/((q : ℝ)*Real.sqrt (N : ℝ)) →
        let B := max (q : ℝ) ((q : ℝ)*(N : ℝ)*e)
        let U : ℕ := Nat.floor ((N : ℝ)^(1/16 : ℝ))
        let aN : ArithmeticFunction ℝ := cut U mu
        let bN : ArithmeticFunction ℝ := cut U L
        let II_N : ArithmeticFunction ℝ := (mu - aN) * ((L - bN) * z)
        let T : ℂ := ∑ m ∈ Finset.range N,
          ((II_N m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I)
        2 * ‖T‖ ≤ (N : ℝ)^η * (N : ℝ)/Real.sqrt B) :
    (let S := fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I); ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N q : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℤ, ∀ x : ℝ, 0 < q → q^2 ≤ N → Nat.Coprime a.natAbs q → let e := |x - (a : ℝ)/(q : ℝ)|; e ≤ 1/((q : ℝ)*Real.sqrt (N : ℝ)) → let B := max (q : ℝ) ((q : ℝ)*(N : ℝ)*e); ‖S N x‖ ≤ (N : ℝ)^η * (N : ℝ)/Real.sqrt B) := by
  dsimp only
  intro η hη
  rcases h₁ η hη with ⟨N₁, hN₁⟩
  rcases h₂ η hη with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, ?_⟩
  intro N q hN hN2 a x hq hqN hcop he
  have hN₁' : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN₂' : N₂ ≤ N := le_trans (le_max_right _ _) hN
  let cut (h : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
    ⟨fun k => if k ≤ h then f k else 0, (ite_eq_left (Nat.zero_le h)).trans f.map_zero⟩
  let L := ArithmeticFunction.vonMangoldt
  let mu : ArithmeticFunction ℝ := ArithmeticFunction.moebius
  let z : ArithmeticFunction ℝ := ArithmeticFunction.zeta
  let U : ℕ := Nat.floor ((N : ℝ)^(1/16 : ℝ))
  let aN : ArithmeticFunction ℝ := cut U mu
  let bN : ArithmeticFunction ℝ := cut U L
  let I_N : ArithmeticFunction ℝ := bN + aN * ArithmeticFunction.log - aN * bN * z
  let II_N : ArithmeticFunction ℝ := (mu - aN) * ((L - bN) * z)
  let B : ℝ := max (q : ℝ) ((q : ℝ)*(N : ℝ)*|x - (a : ℝ)/(q : ℝ)|)
  have hI :
      2 * ‖∑ m ∈ Finset.range N,
        ((I_N m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I)‖ ≤
      (N : ℝ)^η * (N : ℝ)/Real.sqrt B := by
    simpa [cut, L, mu, z, U, aN, bN, I_N, B] using hN₁ N q hN₁' hN2 a x hq hqN hcop he
  have hII :
      2 * ‖∑ m ∈ Finset.range N,
        ((II_N m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I)‖ ≤
      (N : ℝ)^η * (N : ℝ)/Real.sqrt B := by
    simpa [cut, L, mu, z, U, aN, bN, II_N, B] using hN₂ N q hN₂' hN2 a x hq hqN hcop he
  have hpoint : ∀ m : ℕ, L m = I_N m + II_N m := by
    intro m
    have hfun : L = I_N + II_N := by
      have hinv : mu * z = 1 := ArithmeticFunction.coe_moebius_mul_coe_zeta
      have hlog : L * z = ArithmeticFunction.log := ArithmeticFunction.vonMangoldt_mul_zeta
      dsimp only [I_N, II_N]
      calc
        L = bN + (mu * z) * (L - bN) := by rw [hinv, one_mul]; abel
        _ = bN + aN * ArithmeticFunction.log - aN * bN * z +
            (mu - aN) * ((L - bN) * z) := by
          rw [← hlog]
          ring
    exact congrArg (fun f : ArithmeticFunction ℝ => f m) hfun
  have hsum :
      (∑ m ∈ Finset.range N,
        ((L m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I)) =
      (∑ m ∈ Finset.range N,
        ((I_N m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I)) +
      (∑ m ∈ Finset.range N,
        ((II_N m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro m hm
    rw [hpoint m]
    rw [Complex.ofReal_add, add_mul]
  change ‖∑ m ∈ Finset.range N,
      ((L m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I)‖ ≤
    (N : ℝ)^η * (N : ℝ)/Real.sqrt B
  rw [hsum]
  have htri :
      ‖(∑ m ∈ Finset.range N,
        ((I_N m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I)) +
      (∑ m ∈ Finset.range N,
        ((II_N m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I))‖ ≤
      ‖∑ m ∈ Finset.range N,
        ((I_N m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I)‖ +
      ‖∑ m ∈ Finset.range N,
        ((II_N m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I)‖ :=
    norm_add_le _ _
  linarith
