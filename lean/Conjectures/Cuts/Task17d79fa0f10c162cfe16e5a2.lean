import Mathlib

/-!
# Cut `L-goldbach-cut-17d79fa0f10c162cfe16e5a2`

Premise 1/2 of `L-goldbach-cut-91bc15b62d7349cc9ea2a30e`: the sixth-moment large-sieve bound for a
polynomial exponential sum over a sparse subset of `[1, N]`.

The exponential sum is `S_P(A, t) = ∑_{n ∈ A} e(α(n) t)` with `α(n) = P.eval n` and
`A ⊆ {1, …, N}` of size `|A| ≤ N^(ε/3)`.  Each summand is a complex number of modulus one, so the
triangle inequality gives the pointwise bound `‖S_P(A, t)‖ ≤ |A|` for **every** `t` and **every**
polynomial; the degree hypothesis is not needed.  Hence

  `max 0 (‖S‖^6 − |A|^2 ‖S‖^2) ≤ ‖S‖^6 ≤ |A|^6 = |A|^3 · |A|^3 ≤ |A|^3 · N^ε`,

the last step because `|A| ≤ N^(ε/3)` gives `|A|^3 ≤ (N^(ε/3))^3 = N^ε` (`Real.rpow_mul`,
`N ≥ 2 > 0`).  Integrating the constant majorant over `[0, 1]` costs a factor `1`, so the constant
`C = 1` works, uniformly in `N`, in `A` and in the polynomial.

Self-contained: Mathlib only, no imported community module, no auxiliary estimate beyond the
triangle inequality.
-/

namespace Conjectures.Cuts.Task17d79fa0f10c162cfe16e5a2_aux

/-- The polynomial exponential sum over a finite set of frequencies. -/
noncomputable def S (P : Polynomial ℤ) (A : Finset ℕ) (t : ℝ) : ℂ :=
  ∑ a : ↥A, Complex.exp ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I *
    (↑(Polynomial.eval (↑(↑a : ℕ) : ℤ) P) : ℂ) * (↑t : ℂ))

/-- The triangle inequality: the sum of `|A|` unimodular terms has modulus at most `|A|`. -/
theorem norm_S_le (P : Polynomial ℤ) (A : Finset ℕ) (t : ℝ) :
    ‖S P A t‖ ≤ (A.card : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simp [Complex.norm_exp]

/-- The sum is a continuous function of the real variable. -/
theorem continuous_S (P : Polynomial ℤ) (A : Finset ℕ) : Continuous (fun t => S P A t) := by
  unfold S
  fun_prop

/-- The pointwise majorant: the trimmed sixth moment is at most `|A|^6`. -/
theorem integrand_le (P : Polynomial ℤ) (A : Finset ℕ) (t : ℝ) :
    max 0 (‖S P A t‖ ^ (6 : ℕ) - (A.card : ℝ) ^ (2 : ℕ) * ‖S P A t‖ ^ (2 : ℕ))
      ≤ (A.card : ℝ) ^ (6 : ℕ) := by
  have hn := norm_S_le P A t
  have h0 : (0 : ℝ) ≤ ‖S P A t‖ := norm_nonneg _
  have hpow : ‖S P A t‖ ^ (6 : ℕ) ≤ (A.card : ℝ) ^ (6 : ℕ) := pow_le_pow_left₀ h0 hn 6
  have hc : (0 : ℝ) ≤ (A.card : ℝ) ^ (2 : ℕ) * ‖S P A t‖ ^ (2 : ℕ) := by positivity
  exact max_le (by positivity) (by linarith)

/-- Cubing the sparsity condition turns `N^(ε/3)` into `N^ε`. -/
theorem card_cube_le (A : Finset ℕ) (N : ℕ) (ε : ℝ) (hN : 0 < (N : ℝ))
    (hcard : (A.card : ℝ) ≤ (N : ℝ) ^ (ε / 3)) :
    (A.card : ℝ) ^ (3 : ℕ) ≤ (N : ℝ) ^ ε := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := le_of_lt hN
  calc (A.card : ℝ) ^ (3 : ℕ) ≤ ((N : ℝ) ^ (ε / 3)) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hcard 3
    _ = ((N : ℝ) ^ (ε / 3)) ^ ((3 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
    _ = (N : ℝ) ^ ((ε / 3) * 3) := (Real.rpow_mul hN0 (ε / 3) 3).symm
    _ = (N : ℝ) ^ ε := by ring_nf

theorem main (P : Polynomial ℤ) (ε : ℝ) (_hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 2 ≤ N → 2 + 1 ≤ N → ∀ A ⊆ Finset.Icc 1 N,
      (A.card : ℝ) ≤ (N : ℝ) ^ (ε / 3) →
      (∫ t in (0 : ℝ)..(1 : ℝ),
          max 0 (‖S P A t‖ ^ (6 : ℕ) - (A.card : ℝ) ^ (2 : ℕ) * ‖S P A t‖ ^ (2 : ℕ)))
        ≤ C * (N : ℝ) ^ ε * (A.card : ℝ) ^ (3 : ℕ) := by
  refine ⟨1, by norm_num, ?_⟩
  intro N hN2 hN3 A hA hcard
  have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hN2)
  have hcard3 : (A.card : ℝ) ^ (3 : ℕ) ≤ (N : ℝ) ^ ε := card_cube_le A N ε hN hcard
  have hcont : Continuous (fun t : ℝ =>
      max 0 (‖S P A t‖ ^ (6 : ℕ) - (A.card : ℝ) ^ (2 : ℕ) * ‖S P A t‖ ^ (2 : ℕ))) := by
    have hS := continuous_S P A
    fun_prop
  have hii : IntervalIntegrable (fun t : ℝ =>
      max 0 (‖S P A t‖ ^ (6 : ℕ) - (A.card : ℝ) ^ (2 : ℕ) * ‖S P A t‖ ^ (2 : ℕ)))
      MeasureTheory.volume 0 1 :=
    hcont.intervalIntegrable 0 1
  calc (∫ t in (0 : ℝ)..(1 : ℝ),
          max 0 (‖S P A t‖ ^ (6 : ℕ) - (A.card : ℝ) ^ (2 : ℕ) * ‖S P A t‖ ^ (2 : ℕ)))
      ≤ ∫ _ in (0 : ℝ)..(1 : ℝ), (A.card : ℝ) ^ (6 : ℕ) :=
        intervalIntegral.integral_mono (by norm_num) hii intervalIntegrable_const
          (fun t => integrand_le P A t)
    _ = (A.card : ℝ) ^ (6 : ℕ) := by simp
    _ = (A.card : ℝ) ^ (3 : ℕ) * (A.card : ℝ) ^ (3 : ℕ) := by ring
    _ ≤ (A.card : ℝ) ^ (3 : ℕ) * (N : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_left hcard3 (by positivity)
    _ = 1 * (N : ℝ) ^ ε * (A.card : ℝ) ^ (3 : ℕ) := by ring

end Conjectures.Cuts.Task17d79fa0f10c162cfe16e5a2_aux

theorem Conjectures.Cuts.Task17d79fa0f10c162cfe16e5a2 :
    have x1 : Polynomial ℤ → Finset ℕ → ℝ → ℂ := fun (x1 : Polynomial ℤ) (x2 : Finset ℕ) (x3 : ℝ) => ∑ x4 : ↥x2, Complex.exp ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I * (↑(Polynomial.eval (↑(↑x4 : ℕ) : ℤ) x1) : ℂ) * (↑x3 : ℂ)); ∀ (x2 : Polynomial ℤ), (3 : ℕ) ≤ x2.natDegree → ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → (2 : ℕ) + (1 : ℕ) ≤ x7 → ∀ x10 ⊆ Finset.Icc (1 : ℕ) x7, (↑x10.card : ℝ) ≤ (↑x7 : ℝ) ^ (x4 / (3 : ℝ)) → ∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), Max.max (0 : ℝ) (‖x1 x2 x10 x13‖ ^ (6 : ℕ) - (↑x10.card : ℝ) ^ (2 : ℕ) * ‖x1 x2 x10 x13‖ ^ (2 : ℕ)) ≤ x6 * (↑x7 : ℝ) ^ x4 * (↑x10.card : ℝ) ^ (3 : ℕ) := by
  change ∀ (x2 : Polynomial ℤ), (3 : ℕ) ≤ x2.natDegree → ∀ (x4 : ℝ), (0 : ℝ) < x4 →
    ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → (2 : ℕ) + (1 : ℕ) ≤ x7 →
      ∀ x10 ⊆ Finset.Icc (1 : ℕ) x7, (↑x10.card : ℝ) ≤ (↑x7 : ℝ) ^ (x4 / (3 : ℝ)) →
        ∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), Max.max (0 : ℝ)
          (‖Conjectures.Cuts.Task17d79fa0f10c162cfe16e5a2_aux.S x2 x10 x13‖ ^ (6 : ℕ) -
            (↑x10.card : ℝ) ^ (2 : ℕ) *
              ‖Conjectures.Cuts.Task17d79fa0f10c162cfe16e5a2_aux.S x2 x10 x13‖ ^ (2 : ℕ))
          ≤ x6 * (↑x7 : ℝ) ^ x4 * (↑x10.card : ℝ) ^ (3 : ℕ)
  intro x2 hdeg x4 hx4
  exact Conjectures.Cuts.Task17d79fa0f10c162cfe16e5a2_aux.main x2 x4 hx4
