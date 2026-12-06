import Goldbach.DoubleSieve6MassList
import Goldbach.DoubleSieve6MassRuleCompute
import Goldbach.DoubleSieve6MassMoments

/-! Reflection of the natural-number moment checks into the simplex moments. -/

namespace Goldbach.DS6.Finite

open Finset
open scoped Classical

noncomputable section

structure MassNode where
  numerators : List ℕ
  den : ℕ
  weightPos : ℕ
  weightNeg : ℕ

def MassRule.nodes (rule : MassRule) : List MassNode :=
  rule.blocks.flatMap fun b => b.nodes.map fun nums => ⟨nums, b.nodeDen, b.weightPos, b.weightNeg⟩

def MassNode.point {k : ℕ} (node : MassNode) (i : Fin k) : ℝ := ((node.numerators[i.val]! : ℕ) : ℝ) / node.den

def MassNode.weight (node : MassNode) (d : ℕ) : ℝ := ((node.weightPos : ℝ) - node.weightNeg) / d

def MassRule.cubature (rule : MassRule) (k : ℕ) : Cubature k rule.nodes.length where
  node j := rule.nodes[j.val].point
  weight j := rule.nodes[j.val].weight rule.weightDen

private theorem sum_fin_list {α : Type} {A : Type} [AddCommMonoid A] (l : List α) (f : α → A) :
    (∑ j : Fin l.length, f l[j.val]) = (l.map f).sum := by
  calc
    _ = (List.ofFn fun j : Fin l.length => f l[j.val]).sum := List.sum_ofFn.symm
    _ = _ := by
      have he := List.map_ofFn (f := fun j : Fin l.length => l[j.val]) (g := f)
      rw [List.ofFn_getElem] at he
      exact congrArg List.sum he.symm

/-- Evaluate the quadrature grouped by the original common-weight blocks. -/
theorem MassRule.eval_blocks {k : ℕ} (rule : MassRule) (f : (Fin k → ℝ) → ℝ) :
    (rule.cubature k).eval f = (rule.blocks.map fun b =>
      ((b.weightPos : ℝ) - b.weightNeg) / rule.weightDen *
        (b.nodes.map fun ns => f (fun i => ((ns[i.val]! : ℕ) : ℝ) / b.nodeDen)).sum).sum := by
  simp only [Cubature.eval, MassRule.cubature]
  rw [sum_fin_list rule.nodes (fun node => node.weight rule.weightDen * f node.point)]
  simp only [MassRule.nodes, List.map_flatMap, sum_flatMap, List.map_map, Function.comp_def,
    MassNode.weight]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  change (b.nodes.map (fun ns => ((b.weightPos : ℝ) - b.weightNeg) / rule.weightDen *
    f (fun i => ((ns[i.val]! : ℕ) : ℝ) / b.nodeDen))).sum = _
  exact (mul_sum_list _ _ _).symm

private theorem powProduct_ofFn {k : ℕ} (a e : Fin k → ℕ) :
    powProduct (List.ofFn a) (List.ofFn e) = ∏ i, a i ^ e i := by
  induction k with
  | zero => simp [powProduct]
  | succ k ih => rw [List.ofFn_succ, List.ofFn_succ, powProduct, Fin.prod_univ_succ, ih]

private theorem prod_powers_ofFn {k : ℕ} (e : Fin k → ℕ) (nums : List ℕ)
    (hwidth : nums.length = k) :
    (powProduct nums (List.ofFn e) : ℝ) = ∏ i : Fin k, ((nums[i.val]! : ℕ) : ℝ) ^ e i := by
  have he : nums = List.ofFn (fun i : Fin k => nums[i.val]!) := by
    apply List.ext_getElem
    · simpa
    · intro i hi hj
      simp only [List.getElem_ofFn]
      rw [getElem!_pos nums i hi]
  have hh : powProduct nums (List.ofFn e) = ∏ i : Fin k, nums[i.val]! ^ e i :=
    (congrArg (fun ns => powProduct ns (List.ofFn e)) he).trans (powProduct_ofFn _ _)
  exact_mod_cast hh

private theorem scaled_node_moment {k : ℕ} (e : Fin k → ℕ) (nums : List ℕ)
    (hwidth : nums.length = k) {common den : ℕ}
    (hc : 0 < common) (hd : 0 < den) (hdiv : den ∣ common) :
    (∏ i, (((nums[i.val]! : ℕ) : ℝ) / den) ^ e i) =
      (((common / den) ^ (List.ofFn e).sum * powProduct nums (List.ofFn e) : ℕ) : ℝ) /
        (common : ℝ) ^ (List.ofFn e).sum := by
  have hC : (0 : ℝ) < common := by exact_mod_cast hc
  have hD : (0 : ℝ) < den := by exact_mod_cast hd
  have hN : (↑(common / den : ℕ) : ℝ) = (common : ℝ) / den := by
    apply (eq_div_iff hD.ne').mpr
    exact_mod_cast Nat.div_mul_cancel hdiv
  simp only [div_pow, prod_div_distrib, prod_pow_eq_pow_sum, List.sum_ofFn,
    Nat.cast_mul, Nat.cast_pow, hN, prod_powers_ofFn e nums hwidth]
  field_simp

private theorem momentNum_eq {k : ℕ} (b : MassBlock) (common : ℕ) (e : Fin k → ℕ)
    (hc : 0 < common) (hb : 0 < b.nodeDen) (hdiv : b.nodeDen ∣ common)
    (hlen : ∀ ns ∈ b.nodes, ns.length = k) :
    (b.nodes.map fun ns => ∏ i, (((ns[i.val]! : ℕ) : ℝ) / b.nodeDen) ^ e i).sum =
      (b.momentNum common (List.ofFn e) : ℝ) / (common : ℝ) ^ (List.ofFn e).sum := by
  unfold MassBlock.momentNum
  simp only [Nat.cast_mul, Nat.cast_list_sum, List.map_map, Function.comp_def]
  simp only [div_eq_mul_inv, mul_sum_list, sum_list_mul]
  apply congrArg List.sum
  apply List.map_congr_left
  intro nums hn
  have he := scaled_node_moment e nums (hlen nums hn) hc hb hdiv
  simpa only [Nat.cast_mul, div_eq_mul_inv] using he

/-- One successful integer moment check proves the corresponding normalized
real moment. The argument works for rule tables of arbitrary degree. -/
theorem MassRule.checkMoment_sound {n : ℕ} (rule : MassRule) (common : ℕ) (e : Fin (n + 1) → ℕ)
    (hd : rule.denCheck common = true)
    (hlen : ∀ b ∈ rule.blocks, ∀ ns ∈ b.nodes, ns.length = n + 1)
    (hm : rule.checkMoment common (List.ofFn e) = true) :
    (rule.cubature (n + 1)).eval (fun x => ∏ i, x i ^ e i) = simplexMoment e := by
  simp only [MassRule.denCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hd
  let m := (List.ofFn e).sum
  let p := (rule.momentLanes common (List.ofFn e)).1
  let q := (rule.momentLanes common (List.ofFn e)).2
  have hw : (0 : ℝ) < rule.weightDen := by exact_mod_cast hd.1.1
  have hc : (0 : ℝ) < common := by exact_mod_cast hd.1.2
  have heval : (rule.cubature (n + 1)).eval (fun x => ∏ i, x i ^ e i) =
      ((p : ℝ) - q) / ((rule.weightDen : ℝ) * (common : ℝ) ^ m) := by
    rw [rule.eval_blocks]
    have he (b : MassBlock) (hb : b ∈ rule.blocks) :
        ((b.weightPos : ℝ) - b.weightNeg) / rule.weightDen *
          (b.nodes.map fun ns => ∏ i, (((ns[i.val]! : ℕ) : ℝ) / b.nodeDen) ^ e i).sum =
        ((b.weightPos : ℝ) * b.momentNum common (List.ofFn e) -
          (b.weightNeg : ℝ) * b.momentNum common (List.ofFn e)) /
            ((rule.weightDen : ℝ) * (common : ℝ) ^ m) := by
      rw [momentNum_eq b common e hd.1.2 (hd.2 b hb).1 (Nat.dvd_of_mod_eq_zero (hd.2 b hb).2) (hlen b hb)]
      dsimp only [m]
      ring
    rw [show (rule.blocks.map fun b => ((b.weightPos : ℝ) - b.weightNeg) / rule.weightDen *
        (b.nodes.map fun ns => ∏ i, (((ns[i.val]! : ℕ) : ℝ) / b.nodeDen) ^ e i).sum).sum = _ from
      congrArg List.sum (List.map_congr_left he)]
    simp only [div_eq_mul_inv, ← sum_list_mul, sum_list_sub]
    simp only [p, q, MassRule.momentLanes, Nat.cast_list_sum, List.map_map, Function.comp_def, Nat.cast_mul]
  rw [heval]
  have hm' : p * (n + m).factorial = q * (n + m).factorial +
      rule.weightDen * common ^ m * n.factorial * (List.ofFn e |>.map Nat.factorial).prod := by
    simpa only [MassRule.checkMoment, decide_eq_true_eq, List.length_ofFn, Nat.add_sub_cancel, p, q, m] using hm
  have hreal : (p : ℝ) * (n + m).factorial = (q : ℝ) * (n + m).factorial +
      (rule.weightDen : ℝ) * common ^ m * n.factorial * (List.ofFn e |>.map Nat.factorial).prod := by exact_mod_cast hm'
  have hmSum : m = ∑ i, e i := by simp [m, List.sum_ofFn]
  unfold simplexMoment
  rw [← hmSum]
  simp only [List.map_ofFn, List.prod_ofFn, Nat.cast_prod, Function.comp_def] at hreal
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  linarith only [hreal]

/-- Checking every exponent tuple of bounded total degree suffices for exactness.
A symmetry reduction can supply the checks from one tuple per permutation orbit. -/
theorem MassRule.exact_of_moment_checks {n r : ℕ} (rule : MassRule) (common : ℕ)
    (hd : rule.denCheck common = true)
    (hlen : ∀ b ∈ rule.blocks, ∀ ns ∈ b.nodes, ns.length = n + 1)
    (hm : ∀ e : Fin (n + 1) → ℕ, (∑ i, e i) ≤ r → rule.checkMoment common (List.ofFn e) = true) :
    (rule.cubature (n + 1)).Exact r := fun e he => rule.checkMoment_sound common e hd hlen (hm e he)

end
end Goldbach.DS6.Finite
