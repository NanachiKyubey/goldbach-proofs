import Goldbach.DoubleSieve3Defs
import Goldbach.DoubleSieveRough
import Batteries.Tactic.OpenPrivate

/-! Double sieve 3, module R2: rough-product layers of lengths 1 through 7 and the rough count at the
frozen exponent `θ = 17/131`, against `ds3F`.

A wrapper of the generic lemmas of `DoubleSieveRough` (import, unchanged): `layer_uniform8` and
`roughCount_eq_layers8` hold for every `t` with `1/8 < t ≤ 1`, and `17/131 > 1/8` (`88 > 84`). Hence every rough
integer up to `x X` has at most seven prime factors, all upper endpoints lie below `z^8`, and the proofs of
`ds_rough_layers_of` and `ds_rough_count_of` of the `2/15` module go through with `dsTheta`, `dsF` replaced by
`ds3Theta`, `ds3F` (`dsOmega` and the layers `sr2Layer` do not depend on the exponent). The delay identities
`ds_delay` are reused as proved (`DoubleSieveRough.ds_delay_of`). -/

namespace Goldbach

open Finset Filter SieveRange2Rough DoubleSieveRough
open scoped Classical Topology

open private sr2Eventually_iff_atTop from Goldbach.SieveRange2Rough

noncomputable section

namespace DoubleSieve3Rough

lemma ds3Theta_lower : 1 / 8 < ds3Theta := by norm_num [ds3Theta]

lemma ds3Theta_le_one : ds3Theta ≤ 1 := by norm_num [ds3Theta]

end DoubleSieve3Rough

open DoubleSieve3Rough

/-- GRH rough-product counts for all seven lengths at `t = 17/131`, uniformly across the full
range of scales and at the tuple junctions. -/
theorem ds3_rough_layers_of : ds3_rough_layers := by
  intro H b c s₀ hb hbc hc hts _hs₀
  let J := Icc (1 : ℕ) 7
  have hEach (j : J) := layer_uniform8 H ds3Theta_lower ds3Theta_le_one hb hbc hc hts (j : ℕ)
    (mem_Icc.mp j.property).1
  choose C hC hEv using hEach
  let K := ∑ j : J, C j
  have hOne : (1 : ℕ) ∈ J := by simp [J]
  have hK : 0 < K := (hC ⟨1, hOne⟩).trans_le
    (single_le_sum (f := C) (fun j _ => (hC j).le) (mem_univ (⟨1, hOne⟩ : J)))
  refine ⟨K, hK, sr2Eventually_iff_atTop.mpr ?_⟩
  filter_upwards [eventually_all.mpr hEv, eventually_ge_atTop (3 : ℕ)] with X hX hX₃
  intro s hs j hj
  have hx : 1 < x X := Nat.one_lt_cast.mpr (by omega)
  have hL : 0 ≤ L X := by
    have h := Real.log_nonneg (show 1 ≤ 2 * x X by linarith)
    unfold L
    linarith
  exact (hX ⟨j, hj⟩ s hs).trans (div_le_div_of_nonneg_right
    (single_le_sum (f := C) (fun i _ => (hC i).le) (mem_univ (⟨j, hj⟩ : J))) hL)

/-- Summing the seven layers gives the frozen density `ds3F` with one uniform error on every
scale of the range. -/
theorem ds3_rough_count_of : ds3_rough_count := by
  intro H b c s₀ hb hbc hc hts hs₀
  obtain ⟨C, hC, hEv⟩ := ds3_rough_layers_of H b c s₀ hb hbc hc hts hs₀
  refine ⟨7 * C, by positivity, sr2Eventually_iff_atTop.mpr ?_⟩
  have hs₀pos : 0 < s₀ := by linarith [ds3Theta_lower]
  have htend : Tendsto (fun X : ℕ => x X ^ s₀) atTop atTop :=
    (tendsto_rpow_atTop hs₀pos).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [sr2Eventually_iff_atTop.mp hEv, eventually_ge_atTop (3 : ℕ),
    htend.eventually_ge_atTop b⁻¹] with X hX hX₃ hXb
  intro s hs
  let y := x X ^ s
  have hx : 1 < x X := Nat.one_lt_cast.mpr (by omega)
  have hy : 0 < y := Real.rpow_pos_of_pos (zero_lt_one.trans hx) _
  have hc₀ : 0 ≤ c * y := mul_nonneg (hb.trans hbc).le hy.le
  have hcy : c * y ≤ x X :=
    (by simpa using mul_le_mul_of_nonneg_right hc hy.le : c * y ≤ y).trans
      ((Real.rpow_le_rpow_of_exponent_le hx.le hs.2).trans_eq (Real.rpow_one _))
  have hby : 1 ≤ b * y := calc
    _ = b * b⁻¹ := (mul_inv_cancel₀ hb.ne').symm
    _ ≤ b * x X ^ s₀ := mul_le_mul_of_nonneg_left hXb hb.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx.le hs.1) hb.le
  change |Real.log (x X) * sr2RoughCount X ds3Theta y b c / ((c - b) * y) -
    ds3F s| ≤ 7 * C / L X
  rw [roughCount_eq_layers8 hx ds3Theta_lower hby hc₀ hcy, ds3F, dsOmega, mul_sum, sum_div,
    sum_div, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Icc (1 : ℕ) 7, C / L X := sum_le_sum fun j hj => hX s hs j hj
    _ = _ := by norm_num [nsmul_eq_mul]; ring

end
end Goldbach
