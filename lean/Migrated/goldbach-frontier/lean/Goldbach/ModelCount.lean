import Goldbach.ModelCountAux4
import Goldbach.ModelCountAux5

/-!
# Goldbach.ModelCount

The elementary theory of the truncated Ramanujan model `Λ*(m) = ∑_{d ∣ m, d ≤ Q0} w_d`
(`Goldbach.model`).  Mathlib only.

Deliverables (interface statements of `Goldbach.Defs`):

* `Goldbach.modelSumLower : ModelSumLower`
* `Goldbach.modelL2Bound : ModelL2Bound`
* `Goldbach.modelDiffLower : ModelDiffLower`
* `Goldbach.selbergGLog : SelbergGLog`   (with the explicit constant `C = 3`)

Structure of the proof (helper lemmas live in the namespace `Goldbach.ModelCount`):

* `ModelCountAux1`: each correlation of the model is `T · sing Q0 a + θ (Q0·Wm)²`, `|θ| ≤ 2`,
  where `sing Q0 a = ∑_{d₁,d₂ ≤ Q0} w_{d₁} w_{d₂} gcd(d₁,d₂)[gcd(d₁,d₂) ∣ a]/(d₁d₂)`
  (`addCount_model_approx`, `subCount_model_approx`, `model_l2_approx`);
* `ModelCountAux2`: the weight identity (K1) (`weight_key`) and
  `sing Q0 a = ∑_{q ≤ Q0} (μ(q)/φ(q))² c_q(a)` (`sing_eq`), `sing Q0 0 = selbergG Q0`;
* `ModelCountAux3`: `∑_{r odd squarefree} 1/φ(r)² ≤ 3/2` and `∑_{d squarefree} 1/(dφ(d)) ≤ 3`
  by Euler products (no totient estimate is used);
* `ModelCountAux4`: `∑_{q ≤ Q0} (μ(q)/φ(q))² c_q(n) ≥ 1` for even `n ≥ 1`, `Q0 ≥ 2`
  (`singSeries_ge_one`);
* `ModelCountAux5`: `selbergG Q ≤ 3 (1 + log Q)` (`selbergG_le`).
-/

namespace Goldbach

/-- I3a: the model's Goldbach count is at least `n - 2 (Q0·Wm)²` for even `n ≤ N`. -/
theorem modelSumLower : ModelSumLower := by
  intro Q0 N n Wm hQ hW hn1 hnN hev
  have happ := ModelCount.addCount_model_approx Q0 N n Wm hW hn1 hnN
  have hsing : (1 : ℝ) ≤ ModelCount.sing Q0 n := by
    rw [ModelCount.sing_eq]
    exact ModelCount.singSeries_ge_one Q0 n hQ hn1 (even_iff_two_dvd.mp hev)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 := (abs_le.mp happ).1
  have h2 : (n : ℝ) * 1 ≤ (n : ℝ) * ModelCount.sing Q0 n :=
    mul_le_mul_of_nonneg_left hsing hn0
  linarith

/-- I3c: the mean square of the model is at most `N·G(Q0) + 2 (Q0·Wm)²`. -/
theorem modelL2Bound : ModelL2Bound := by
  intro Q0 N Wm _ hW
  have happ := ModelCount.model_l2_approx Q0 N Wm hW
  rw [ModelCount.sing_zero] at happ
  have h1 := (abs_le.mp happ).2
  have h2 : (0 : ℝ) ≤ ((Q0 : ℝ) * Wm) ^ 2 := sq_nonneg _
  linarith

/-- I3b: the model's pair count at an even shift `h ≤ N` is at least
`(N - h) - 2 (Q0·Wm)²`. -/
theorem modelDiffLower : ModelDiffLower := by
  intro Q0 N h Wm hQ hW hh1 hhN hev
  have happ := ModelCount.subCount_model_approx Q0 N h Wm hW hhN
  have hsing : (1 : ℝ) ≤ ModelCount.sing Q0 h := by
    rw [ModelCount.sing_eq]
    exact ModelCount.singSeries_ge_one Q0 h hQ hh1 (even_iff_two_dvd.mp hev)
  have hT : (0 : ℝ) ≤ (N : ℝ) - h := sub_nonneg.mpr (by exact_mod_cast hhN)
  have h1 := (abs_le.mp happ).1
  have h2 : ((N : ℝ) - h) * 1 ≤ ((N : ℝ) - h) * ModelCount.sing Q0 h :=
    mul_le_mul_of_nonneg_left hsing hT
  have h3 : (0 : ℝ) ≤ ((Q0 : ℝ) * Wm) ^ 2 := sq_nonneg _
  linarith

/-- I3d: `G(Q0) ≤ 3 (1 + log Q0)`. -/
theorem selbergGLog : SelbergGLog :=
  ⟨3, by norm_num, fun Q0 hQ => ModelCount.selbergG_le Q0 hQ⟩

end Goldbach
