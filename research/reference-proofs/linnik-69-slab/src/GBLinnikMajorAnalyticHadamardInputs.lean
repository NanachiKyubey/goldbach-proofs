import GBLinnikMajorAnalyticGlobalRow
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Complex Filter Set
open scoped Topology
namespace GBLinnikMajorAnalyticHadamardInputs
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticCompletedZeros.Primitive
  GBLinnikMajorAnalyticCompletionOrder

abbrev zeros {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :=
  {s : ℂ // completion χ s = 0}

noncomputable def mult {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : zeros χ) : ℕ :=
  analyticOrderNatAt (completion χ) s.val

theorem zeros_countable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hp : χ.IsPrimitive) (hGRH : rightNonvanishing) : Countable (zeros χ) := by
  let Z : Set ℂ := {s | completion χ s = 0}
  have hA : AnalyticOnNhd ℂ (completion χ) univ :=
    (completion_differentiable χ hχ).differentiableOn.analyticOnNhd isOpen_univ
  have hCo : Zᶜ ∈ codiscrete ℂ :=
    hA.preimage_zero_mem_codiscrete (completion_nonzero χ hGRH hχ hp)
  have hDis := (compl_mem_codiscrete_iff.mp hCo).2
  have hCt := (HereditarilyLindelofSpace.isLindelof Z).countable_of_isDiscrete hDis
  exact hCt.to_subtype

theorem zero_re {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hp : χ.IsPrimitive) (hGRH : rightNonvanishing) (z : zeros χ) : z.val.re = 1/2 := by
  rcases lt_trichotomy z.val.re (1/2) with h | h | h
  · exact False.elim (completed_right_of_left χ hGRH hχ hp h
      ((mul_eq_zero.mp z.property).resolve_left (factor_nonzero z.val)))
  · exact h
  · exact False.elim (completed_nonzero_right χ hGRH hχ h
      ((mul_eq_zero.mp z.property).resolve_left (factor_nonzero z.val)))

theorem mult_pos {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hp : χ.IsPrimitive) (hGRH : rightNonvanishing) (z : zeros χ) : 0 < mult χ z := by
  have hA (s : ℂ) : AnalyticAt ℂ (completion χ) s :=
    (completion_differentiable χ hχ).analyticAt s
  have hOrd : analyticOrderAt (completion χ) z.val ≠ 0 :=
    (hA _).analyticOrderAt_ne_zero.mpr z.property
  have hFin : analyticOrderAt (completion χ) z.val ≠ ⊤ := by
    intro he
    have hh := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z.val hA).mp he
    exact completion_nonzero χ hGRH hχ hp (congrFun hh 0)
  unfold mult analyticOrderNatAt
  exact Nat.pos_of_ne_zero (fun he => (ENat.toNat_eq_zero.mp he).elim hOrd hFin)

theorem mult_eq_actual {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hp : χ.IsPrimitive) (hGRH : rightNonvanishing) (z : zeros χ) :
    mult χ z = analyticOrderNatAt χ.LFunction z.val :=
  completion_orderNatAt χ hχ ((completion_zero_iff χ hGRH hχ hp z.val).mp z.property).1

/-- Strict, radius-uniform formulation of order ≤ 1 for the Hadamard bridge. -/
theorem order_eventual {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hp : χ.IsPrimitive) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ z : ℂ, ‖z‖ = r →
      ‖completion χ z‖ < Real.exp (r^(1+ε)) := by
  obtain ⟨C,hC,h⟩ := order_bound χ hχ hp (show 1 < 1+ε/2 by linarith)
  have ht : Tendsto (fun r : ℝ => r^(ε/2)) atTop atTop := tendsto_rpow_atTop (by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ), ht.eventually_gt_atTop C] with r hr hR
  intro z hz
  rw [← hz] at hr
  have hh := h z hr
  rw [hz] at hh
  have hrpos : 0 < r := by rw [← hz]; linarith
  refine hh.trans_lt (Real.exp_lt_exp.mpr ?_)
  have he : r^(1+ε) = r^(1+ε/2) * r^(ε/2) := by
    rw [← Real.rpow_add hrpos]
    congr 1
    ring
  rw [he,mul_comm (r^(1+ε/2))]
  exact mul_lt_mul_of_pos_right hR (Real.rpow_pos_of_pos hrpos _)

end GBLinnikMajorAnalyticHadamardInputs
#print axioms GBLinnikMajorAnalyticHadamardInputs.zeros_countable
#print axioms GBLinnikMajorAnalyticHadamardInputs.order_eventual
