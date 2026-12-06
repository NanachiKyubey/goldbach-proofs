import Goldbach.DoubleSieve6MassRule
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Fin.Tuple.Sort

/-! Symmetry of the barycentric cubature and the checked exponent orbits. -/

namespace Goldbach.DS6.Finite

open Finset
open scoped Classical

noncomputable section

theorem mem_weakCompositions {k n : ℕ} {xs : List ℕ} :
    xs ∈ weakCompositions k n ↔ xs.length = k ∧ xs.sum = n := by
  induction k generalizing n xs with
  | zero =>
    cases xs <;> by_cases hn : n = 0 <;> simp [weakCompositions, hn, eq_comm]
  | succ k ih =>
    cases xs with
    | nil => simp [weakCompositions]
    | cons a as =>
      simp only [weakCompositions, List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq,
        List.length_cons, Nat.add_right_cancel_iff, List.sum_cons]
      constructor
      · rintro ⟨b, hbn, bs, hbs, rfl, rfl⟩
        have hs := ih.mp hbs
        exact ⟨hs.1, by omega⟩
      · rintro ⟨hl, hs⟩
        exact ⟨a, by omega, as, ih.mpr ⟨hl, by omega⟩, rfl, rfl⟩

theorem weakCompositions_nodup (k n : ℕ) : (weakCompositions k n).Nodup := by
  induction k generalizing n with
  | zero => by_cases h : n = 0 <;> simp [weakCompositions, h]
  | succ k ih =>
    rw [weakCompositions, List.nodup_flatMap]
    refine ⟨fun a _ => (ih (n-a)).map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    refine (List.nodup_range (n := n+1)).imp ?_
    intro a b hab z hz1 hz2
    simp only [List.mem_map] at hz1 hz2
    obtain ⟨as, _, rfl⟩ := hz1
    obtain ⟨bs, _, he⟩ := hz2
    exact hab (List.cons.inj he).1.symm

private theorem ofFn_injective (k : ℕ) : Function.Injective (List.ofFn : (Fin k → ℕ) → List ℕ) := by
  intro u v he
  funext i
  have h := congrArg (fun xs : List ℕ => xs[i.val]?) he
  simpa [i.isLt] using h

private theorem weakCompositions_perm (k n : ℕ) :
    List.Perm (weakCompositions k n) ((List.Nat.antidiagonalTuple k n).map List.ofFn) := by
  apply List.perm_of_nodup_nodup_toFinset_eq
  · exact weakCompositions_nodup k n
  · exact (List.Nat.nodup_antidiagonalTuple _ _).map (ofFn_injective k)
  · ext xs
    simp only [List.mem_toFinset, mem_weakCompositions, List.mem_map, List.Nat.mem_antidiagonalTuple]
    constructor
    · rintro ⟨hl, hs⟩
      subst k
      refine ⟨xs.get, ?_, List.ofFn_get xs⟩
      have h : (List.ofFn xs.get).sum = n := by rwa [List.ofFn_get]
      rwa [List.sum_ofFn] at h
    · rintro ⟨e, he, rfl⟩
      simp [List.sum_ofFn, he]

private theorem massRule_block_nodes {k s : ℕ} (b : MassBlock) (hb : b ∈ (massRule k s).blocks) :
    ∃ j ≤ s, b.nodeDen = k + 2 * (s-j) ∧ b.nodes = (weakCompositions k (s-j)).map (List.map fun x => 1 + 2 * x) := by
  simp only [massRule, List.mem_map, List.mem_range] at hb
  obtain ⟨j, hj, rfl⟩ := hb
  refine ⟨j, by omega, ?_⟩
  split <;> exact ⟨rfl, rfl⟩

/-- Every generated node has the correct width and barycentric integer sum. -/
theorem massRule_node_shape {k s : ℕ} {b : MassBlock} (hb : b ∈ (massRule k s).blocks) {ns : List ℕ}
    (hns : ns ∈ b.nodes) : ns.length = k ∧ ns.sum = b.nodeDen ∧ ∀ x ∈ ns, 0 < x := by
  obtain ⟨j, _, hd, hnodes⟩ := massRule_block_nodes b hb
  rw [hnodes, List.mem_map] at hns
  obtain ⟨a, ha, rfl⟩ := hns
  have ⟨h1, h2⟩ := mem_weakCompositions.mp ha
  refine ⟨by simpa, ?_, ?_⟩
  · have h (xs : List ℕ) : (xs.map fun x => 1 + 2*x).sum = xs.length + 2*xs.sum := by
      induction xs with
      | nil => simp
      | cons b bs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
    rw [h a, h1, h2, hd]
  · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    omega

private theorem permute_block_moment {k s : ℕ} {b : MassBlock} (hb : b ∈ (massRule k s).blocks)
    (e : Fin k → ℕ) (perm : Equiv.Perm (Fin k)) :
    (b.nodes.map fun ns => ∏ i, (((ns[(i : Fin k).val]! : ℕ) : ℝ) / b.nodeDen) ^ (e ∘ perm) i).sum =
      (b.nodes.map fun ns => ∏ i, (((ns[(i : Fin k).val]! : ℕ) : ℝ) / b.nodeDen) ^ e i).sum := by
  obtain ⟨j, _, _, hnodes⟩ := massRule_block_nodes b hb
  rw [hnodes]
  let Fn (exponent : Fin k → ℕ) (u : List ℕ) :=
    ∏ i, ((((u.map fun x => 1 + 2*x)[(i : Fin k).val]! : ℕ) : ℝ) / b.nodeDen) ^ exponent i
  have he (a : Fin k → ℕ) : (b.nodes.map fun ns => ∏ i,
      (((ns[(i : Fin k).val]! : ℕ) : ℝ) / b.nodeDen) ^ a i).sum =
      ∑ u ∈ Nat.antidiagonalTuple k (s-j), ∏ i, (((1 + 2 * u i : ℕ) : ℝ) / b.nodeDen) ^ a i := by
    rw [hnodes, List.map_map]
    change ((weakCompositions k (s-j)).map (Fn a)).sum = _
    rw [((weakCompositions_perm k (s-j)).map (Fn a)).sum_eq, List.map_map]
    change (∑ u ∈ Nat.antidiagonalTuple k (s-j), Fn a (List.ofFn u)) = _
    apply sum_congr rfl
    intro u _
    unfold Fn
    simp only [List.map_ofFn]
    apply prod_congr rfl
    intro i _
    have h : i.val < (List.ofFn ((fun x : ℕ => 1 + 2*x) ∘ u)).length := by simp
    rw [getElem!_pos _ i.val h, List.getElem_ofFn]
    rfl
  rw [← hnodes, he, he]
  let E : (Fin k → ℕ) ≃ (Fin k → ℕ) := Equiv.arrowCongr perm (Equiv.refl ℕ)
  apply Finset.sum_equiv E
  · intro u
    rw [Nat.mem_antidiagonalTuple, Nat.mem_antidiagonalTuple]
    have hs : (∑ i, E u i) = ∑ i, u i := by
      apply Fintype.sum_equiv perm.symm
      intro i
      rfl
    rw [hs]
  · intro u _
    apply Fintype.prod_equiv perm
    intro i
    simp [E, Function.comp_def]

/-- Permuting exponent coordinates leaves the quadrature moment invariant. -/
theorem massRule_eval_perm {k s : ℕ} (e : Fin k → ℕ) (perm : Equiv.Perm (Fin k)) :
    ((massRule k s).cubature k).eval (fun x => ∏ i, x i ^ (e ∘ perm) i) =
      ((massRule k s).cubature k).eval (fun x => ∏ i, x i ^ e i) := by
  rw [MassRule.eval_blocks, MassRule.eval_blocks]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  rw [permute_block_moment hb e perm]

/-- It suffices to check each nonincreasing exponent list at most once. -/
theorem exact_of_sorted_moment_checks (n s common : ℕ)
    (hd : (massRule (n+1) s).denCheck common = true)
    (h : ∀ e : Fin (n+1) → ℕ, Antitone e → (∑ i, e i) ≤ 2*s+1 →
      (massRule (n+1) s).checkMoment common (List.ofFn e) = true) :
    ((massRule (n+1) s).cubature (n+1)).Exact (2*s+1) := by
  intro e he
  let perm : Equiv.Perm (Fin (n+1)) := (Fin.revPerm).trans (Tuple.sort e)
  have hAnt : Antitone (e ∘ perm) := (Tuple.monotone_sort e).comp_antitone Fin.rev_anti
  have hs : (∑ i, (e ∘ perm) i) = ∑ i, e i := Fintype.sum_equiv perm _ _ (fun _ => rfl)
  have hp : (∏ i, ((e ∘ perm) i).factorial : ℝ) = (∏ i, (e i).factorial : ℝ) :=
    Fintype.prod_equiv perm _ _ (fun _ => rfl)
  have h₀ := (massRule (n+1) s).checkMoment_sound common (e ∘ perm) hd
    (fun b hb _ hns => (massRule_node_shape hb hns).1) (h _ hAnt (hs.symm ▸ he))
  rw [massRule_eval_perm, simplexMoment, hs, hp] at h₀
  exact h₀

end
end Goldbach.DS6.Finite
