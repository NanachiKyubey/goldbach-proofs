import Goldbach.DigitsSet
import Goldbach.DigitsMoment
import Goldbach.DigitsError
import Goldbach.DigitsRamanujan
import Goldbach.DigitsPointwise
import Goldbach.DigitsSieve
import Goldbach.DigitsMain
import Goldbach.DigitsAssembly

/-!
# Theorem D_g: every large integer is a prime plus a number free of one base-`g` digit

Final assembly of modules M1–M8 proved against the interface statements in `Goldbach.DigitsDefs`.

For every base `g ≥ 10⁵` and digit `b < g`, every sufficiently large `N` is `p + a` with `p` prime and
no base-`g` digit of `a` equal to `b`; quantitatively, `Σ_{a ∈ A} Λ(N − a) = 𝔖_A(N)·(g−1)^k (1 + o(1))`
where `A` is the set of `k`-digit numbers (`k = ⌊log_g N⌋`) avoiding the digit `b`. The only hypothesis is
`DirichletLZerosOnLine` (GRH for Dirichlet L-functions), entering through `Exc.sup_bound_half`.
-/

namespace Goldbach

/-- The GRH error term `|Σ_{a∈A} (Λ − model)(N − a)|`, with every module hypothesis discharged. -/
theorem dg_inputs_error : dg_error :=
  dg_error_of (dg_moment_of dg_split_of) dg_local_l1_of dg_digits_of

/-- The model main term `Σ_{a∈A} model(N − a) = 𝔖_A(N)(g−1)^k + o(·)`, every hypothesis discharged. -/
theorem dg_inputs_main : dg_main :=
  dg_main_of dg_digits_of dg_model_ramanujan_of dg_kluyver_of (dg_local_main_of dg_digits_of)
    (dg_pointwise_of dg_split_of dg_digits_of)
    (dg_large_sieve_of dg_split_of dg_digits_of (dg_moment_of dg_split_of))
    dg_local_l1_of dg_threshold_of

/-- Under GRH, for `g ≥ 10⁵` and `b < g`: `Σ_{a ∈ A} Λ(N − a) = 𝔖_A(N)·(g−1)^k·(1 + o(1))`. -/
theorem goldbach_digit_restricted_count : dg_quantitative :=
  dg_quantitative_of dg_inputs_error dg_inputs_main dg_threshold_of

/-- Under GRH for Dirichlet L-functions: for every base `g ≥ 10⁵` and every digit `b < g`, every
sufficiently large `N` is `p + a` with `p` prime and `b` not among the base-`g` digits of `a`. -/
theorem goldbach_digit_restricted : DirichletLZerosOnLine → ∀ g b : ℕ, 10 ^ 5 ≤ g → b < g →
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ p a : ℕ, p.Prime ∧ b ∉ Nat.digits g a ∧ p + a = N :=
  dg_target_of dg_digits_of dg_inputs_error dg_inputs_main dg_threshold_of dg_singular_pos_of

end Goldbach
