import Mathlib

/-!
Cut `L-goldbach-cut-8bd4b62ba6281d1377549dcc` (route `linnik-all-range`).

The cut asks: under the Dirichlet GRH hypothesis, every even `N` with
`(2^13 − 2)·2^61 + 4·10^18 < N ≤ 10^40` and tail parameter `L = Nat.log 2 (101·N/800) ≥ 140`
is two primes plus twelve positive powers of two.

The two hypotheses `N ≤ 10^40` and `140 ≤ Nat.log 2 (101·N/800)` are inconsistent:
`Nat.log 2 m ≥ 140` forces `2^140 ≤ m`, while `m = 101·N/800 ≤ 101·10^40/800 < 2^140`
(`800·2^140 = 1.115·10^45 > 101·10^40 = 1.01·10^42`).  The statement is therefore vacuously
true; neither the GRH premise, nor the lower bound on `N`, nor evenness is needed.

The numeric comparison is the same style of argument as the accepted fleet proof of
`Conjectures.Cuts.Task39fd6b5a926f4243efaaaf86`.
-/

namespace Conjectures.Cuts.Task8bd4b62ba6281d1377549dcc_aux

/-- The tail parameter cannot reach `140` inside the range `N ≤ 10^40`. -/
private lemma log_bound (N : ℕ) (hN : N ≤ (10 : ℕ) ^ (40 : ℕ)) :
    Nat.log (2 : ℕ) ((101 : ℕ) * N / (800 : ℕ)) < (140 : ℕ) := by
  have hnum : (2 : ℕ) ^ (140 : ℕ) = 1393796574908163946345982392040522594123776 := by norm_num
  have hlt : (101 : ℕ) * N / (800 : ℕ) < (2 : ℕ) ^ (140 : ℕ) := by omega
  exact Nat.log_lt_of_lt_pow' (by norm_num) hlt

end Conjectures.Cuts.Task8bd4b62ba6281d1377549dcc_aux

theorem Conjectures.Cuts.Task8bd4b62ba6281d1377549dcc :
    (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℕ), ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 → x2 ≤ (10 : ℕ) ^ (40 : ℕ) → Even x2 → (140 : ℕ) ≤ Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ)) → ∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧ ∃ (x9 : Fin (12 : ℕ) → ℕ), x2 = x7 + x8 + ∑ x10 : Fin (12 : ℕ), (2 : ℕ) ^ (x9 x10 + (1 : ℕ)) := by
  intro _hGRH x2 _hgt hle _hEven hlog
  exfalso
  have h := Conjectures.Cuts.Task8bd4b62ba6281d1377549dcc_aux.log_bound x2 hle
  omega
