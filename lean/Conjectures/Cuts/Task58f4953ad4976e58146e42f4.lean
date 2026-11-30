import Mathlib

/-!
Adapted from the fleet proof of L-goldbach-cut-7dc161bd3d49b5e0c45c1623
(Conjectures.Cuts.Task7dc161bd3d49b5e0c45c1623), itself adapted from the accepted
Conjectures.Cuts.Task8681b110dfc0625ae26222ac.

The deep-minor self-pairing integral is invariant under the reflection `t ↦ 1 - t`
combined with complex conjugation: the coefficient family is real, so both
exponential sums and the phase are conjugated, and the Farey arc set is symmetric
about `1/2` (`a/q ↦ (q-a)/q`, coprimality by `Nat.coprime_self_sub_left`).  Hence
the integral equals its own conjugate and its imaginary part vanishes identically,
which makes the required `o(n)` bound immediate for every `n` (even or not) and
every `ε > 0`, with threshold `N = 0`.  No analytic input is used.
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Conjectures.Cuts.Task58f4953ad4976e58146e42f4_aux

noncomputable def phase (x : ℝ) : ℂ := Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)

noncomputable def exponentialSum (n : ℕ) (u : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (n+1), (u k:ℂ)*phase ((k:ℝ)*t)

private theorem phase_reflect (k : ℤ) (t : ℝ) :
    phase ((k:ℝ)*(1-t)) = conj (phase ((k:ℝ)*t)) := by
  unfold phase
  rw [← Complex.exp_conj]
  push_cast
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat]
  rw [show (2*(Real.pi:ℂ)*((k:ℂ)*(1-(t:ℂ))))*Complex.I =
    (k:ℂ)*(2*Real.pi*Complex.I) + 2*Real.pi*((k:ℂ)*t)*(-Complex.I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

private theorem sum_reflect (n : ℕ) (u : ℕ → ℝ) (t : ℝ) :
    exponentialSum n u (1-t) = conj (exponentialSum n u t) := by
  unfold exponentialSum
  rw [map_sum]
  apply sum_congr rfl
  intro k _
  simpa using congrArg (fun z : ℂ => (u k:ℂ)*z) (phase_reflect (k:ℤ) t)

theorem imaginary_part_zero (A : Set ℝ) (hA : ∀ t : ℝ, t ∈ A → 1 - t ∈ A)
    (n : ℕ) (u v : ℕ → ℝ) :
    (∫ t in (0:ℝ)..1, Aᶜ.indicator
      (fun x => exponentialSum n u x * exponentialSum n v x * phase (-(n:ℝ)*x)) t).im = 0 := by
  let F := Aᶜ.indicator
      (fun x => exponentialSum n u x * exponentialSum n v x * phase (-(n:ℝ)*x))
  have hf (t : ℝ) : F (1-t) = conj (F t) := by
    have hm : 1-t ∈ A ↔ t ∈ A :=
      ⟨fun h => by have h' := hA (1-t) h; simpa using h', hA t⟩
    by_cases ht : t ∈ A
    · simp [F, ht, hm]
    · have hn := phase_reflect (-(n:ℤ)) t
      push_cast at hn
      simpa [F, ht, hm, sum_reflect] using congrArg
        (fun z : ℂ => conj (exponentialSum n u t) * conj (exponentialSum n v t) * z) hn
  let J := ∫ t in (0:ℝ)..1, F t
  have hJ : J = conj J := by
    calc
      J = ∫ t in (0:ℝ)..1, F (1-t) := by
        simp [J, intervalIntegral.integral_comp_sub_left]
      _ = ∫ t in (0:ℝ)..1, conj (F t) := by simp_rw [hf]
      _ = conj J := by simp [J, intervalIntegral, integral_conj]
  change J.im = 0
  have hh := congrArg Complex.im hJ
  simpa using (show J.im = 0 by simp at hh; linarith)

end Conjectures.Cuts.Task58f4953ad4976e58146e42f4_aux

theorem Conjectures.Cuts.Task58f4953ad4976e58146e42f4 :
    have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x1) : ℂ) * Complex.I); have x2 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℕ → ℝ) (x4 : ℝ) => ∑ x5 ∈ Finset.range (x2 + (1 : ℕ)), (↑(x3 x5) : ℂ) * x1 ((↑x5 : ℝ) * x4); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → ℕ := fun (x4 : ℕ) => ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x5 : ℕ → ℕ := fun (x5 : ℕ) => (256 : ℕ) * x4 x5 * x3 x5; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x4 x6 ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑(x5 x6) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x7 : ℕ → ℝ := fun (x7 : ℕ) => (↑((ArithmeticFunction.moebius : ℕ → ℤ) x7) : ℝ); have x8 : ℕ → ℕ := fun (x8 : ℕ) => ⌊(↑x8 : ℝ) ^ (1 / 16 : ℝ)⌋₊; have x9 : ℕ → ℕ := fun (x9 : ℕ) => ⌊(↑x9 : ℝ) ^ (1 / 4 : ℝ)⌋₊; have x10 : ℕ → ℕ := fun (x10 : ℕ) => ⌊(↑x10 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x11 : ℕ → ℕ → ℝ := fun (x11 x12 : ℕ) => ∑ x13 ∈ x12.divisors with x9 x11 < x13 ∧ x13 ≤ x10 x11 ∧ x8 x11 < x12 / x13, (∑ x14 ∈ x13.divisors with x8 x11 < x14, x7 x14) * if x11.sqrt < x12 / x13 then if Nat.Prime (x12 / x13) then Real.log (↑(x12 / x13) : ℝ) else (0 : ℝ) else (0 : ℝ); have x12 : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℂ := fun (x12 : ℕ) (x13 x14 : ℕ → ℝ) => ∫ (x15 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x12)ᶜ.indicator (fun (x16 : ℝ) => x2 x12 x13 x16 * x2 x12 x14 x16 * x1 (-(↑x12 : ℝ) * x16)) x15; ∀ (x13 : ℝ), (0 : ℝ) < x13 → ∃ (x15 : ℕ), ∀ (x16 : ℕ), x15 ≤ x16 → Even x16 → |(x12 x16 (x11 x16) (x11 x16)).im| ≤ x13 * (↑x16 : ℝ) / (2 : ℝ) := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 ε hε
  refine ⟨0, fun n _ _ => ?_⟩
  have hsym : ∀ t : ℝ, t ∈ x6 n → 1 - t ∈ x6 n := by
    rintro t ⟨q, a, hq, hQ, ha, hc, hr⟩
    refine ⟨q, q - a, hq, hQ, Nat.sub_le _ _, (Nat.coprime_self_sub_left ha).2 hc, ?_⟩
    rw [Nat.cast_sub ha]
    have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    rw [show 1 - t - ((q:ℝ) - a) / q = -(t - (a:ℝ)/q) by field_simp; ring, abs_neg]
    exact hr
  have hz : (x12 n (x11 n) (x11 n)).im = 0 :=
    Conjectures.Cuts.Task58f4953ad4976e58146e42f4_aux.imaginary_part_zero (x6 n) hsym n
      (x11 n) (x11 n)
  rw [hz, abs_zero]
  positivity
