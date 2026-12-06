import Goldbach.DigitsDefs
import Goldbach.ModelMajor

/-!
# Goldbach.DigitsMainAuxSplit: the split of `Icc 1 Q0` and the Kluyver bound (module M7)

Namespace `Goldbach.DigitsMain`.  Mathlib and the frozen `Goldbach.DigitsDefs` only.

* `Tq g b k q = ∑*_{h mod q} ‖S_A(h/q)‖` is the inner sum of `fracMass`;
  `fracMass_eq : fracMass g b k Q = ∑_{q ∈ Q} Tq g b k q / φ(q)` is `rfl`.
* `sum_Icc_split`: for `g ≤ Q0` and `F` vanishing off squarefree `q`,
  `∑_{q ≤ Q0} F q = ∑_{q ∣ g} F q + ∑_{q ∈ badModuli g Q0} F q`.
* `kluyver_bound`: from `dg_kluyver`, `|∑_{a ∈ A} c_q(N - a)| ≤ Tq g b k q` when `A ⊆ [0, N]`.
-/

namespace Goldbach

open Finset Filter
open scoped Classical
open Goldbach.Digits

namespace DigitsMain

noncomputable section

/-- `Tq g b k q = ∑*_{h mod q} ‖S_A(h/q)‖`, the inner sum of `fracMass`. -/
def Tq (g b k q : ℕ) : ℝ :=
  ∑ h ∈ (range q).filter (fun h => Nat.Coprime h q), ‖digitSum g b k ((h : ℝ) / q)‖

theorem fracMass_eq (g b k : ℕ) (Q : Finset ℕ) :
    fracMass g b k Q = ∑ q ∈ Q, Tq g b k q / (Nat.totient q : ℝ) := rfl

theorem Tq_nonneg (g b k q : ℕ) : 0 ≤ Tq g b k q :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

/-- The split of `Icc 1 Q0` into the divisors of `g`, the error moduli, and the rest, on which
`F` vanishes (non-squarefree `q ∤ g`). -/
theorem sum_Icc_split {g Q0 : ℕ} (hg : 0 < g) (hgQ : g ≤ Q0) (F : ℕ → ℝ)
    (hF : ∀ q, ¬ Squarefree q → F q = 0) :
    ∑ q ∈ Icc 1 Q0, F q = ∑ q ∈ g.divisors, F q + ∑ q ∈ badModuli g Q0, F q := by
  have hdisj : Disjoint g.divisors (badModuli g Q0) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    have h1 : q ∣ g := (Nat.mem_divisors.1 hq1).1
    have h2 : ¬ q ∣ g := (Finset.mem_filter.1 hq2).2.2
    exact h2 h1
  rw [← Finset.sum_union hdisj]
  symm
  apply Finset.sum_subset
  · intro q hq
    rcases Finset.mem_union.1 hq with h | h
    · have h1 := Nat.mem_divisors.1 h
      exact Finset.mem_Icc.2 ⟨Nat.pos_of_dvd_of_pos h1.1 hg, (Nat.le_of_dvd hg h1.1).trans hgQ⟩
    · exact (Finset.mem_filter.1 h).1
  · intro q hq hq'
    apply hF
    intro hsq
    apply hq'
    by_cases hdvd : q ∣ g
    · exact Finset.mem_union_left _ (Nat.mem_divisors.2 ⟨hdvd, hg.ne'⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hq, hsq, hdvd⟩)

/-- Kluyver: `∑_{a ∈ A} c_q(N - a) = ∑*_h e(hN/q) · conj S_A(h/q)`, as complex numbers. -/
theorem kluyver_sum (hk : dg_kluyver) (g b k N q : ℕ) (hq : 0 < q)
    (hA : ∀ a ∈ digitSet g b k, a ≤ N) :
    (((∑ a ∈ digitSet g b k, ModelCount.ram q (N - a) : ℝ)) : ℂ) =
      ∑ h ∈ (range q).filter (fun h => Nat.Coprime h q),
        e ((h : ℝ) * N / q) * (starRingEnd ℂ) (digitSum g b k ((h : ℝ) / q)) := by
  rw [Complex.ofReal_sum]
  rw [Finset.sum_congr rfl (fun a _ => hk q (N - a) hq)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  unfold digitSum
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [Fourier.conj_e, ← Fourier.e_add]
  congr 1
  have h1 := hA a ha
  rw [Nat.cast_sub h1]
  ring

/-- `|∑_{a ∈ A} c_q(N - a)| ≤ ∑*_h ‖S_A(h/q)‖`. -/
theorem kluyver_bound (hk : dg_kluyver) (g b k N q : ℕ) (hq : 0 < q)
    (hA : ∀ a ∈ digitSet g b k, a ≤ N) :
    |∑ a ∈ digitSet g b k, ModelCount.ram q (N - a)| ≤ Tq g b k q := by
  have h := kluyver_sum hk g b k N q hq hA
  have h1 : |∑ a ∈ digitSet g b k, ModelCount.ram q (N - a)| =
      ‖(((∑ a ∈ digitSet g b k, ModelCount.ram q (N - a) : ℝ)) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [h1, h]
  refine (norm_sum_le _ _).trans ?_
  unfold Tq
  refine Finset.sum_le_sum (fun h _ => ?_)
  rw [norm_mul, ModelMajor.norm_e, one_mul, Complex.norm_conj]

end

end DigitsMain

end Goldbach
