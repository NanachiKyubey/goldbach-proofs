import Goldbach.DoubleSieve6MassRuleSymmetry

namespace Goldbach.DS6.Finite

open Finset

/-- Enumerate nonincreasing tuples with the indicated degree and first-entry
cap, retaining lexicographic order within one degree. -/
def descendingExponents : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, total, _ => if total = 0 then [[]] else []
  | k + 1, total, cap => (List.range (min total cap + 1)).flatMap fun head =>
      (descendingExponents k (total - head) head).map (head :: ·)

def momentRows (k maxDegree : ℕ) : List (List ℕ) :=
  (List.range (maxDegree+1)).flatMap fun r => descendingExponents k r r

private theorem in_descendingExponents (xs : List ℕ) (cap : ℕ) (h₁ : xs.Pairwise (· ≥ ·))
    (hc : ∀ a ∈ xs, a ≤ cap) : xs ∈ descendingExponents xs.length xs.sum cap := by
  induction xs generalizing cap with
  | nil => simp [descendingExponents]
  | cons a as ih =>
    have ha : a ≤ cap := hc a (by simp)
    simp only [List.length_cons, List.sum_cons, descendingExponents, List.mem_flatMap, List.mem_range]
    refine ⟨a, by omega, List.mem_map.mpr ⟨as, ?_, rfl⟩⟩
    rw [Nat.add_sub_cancel_left]
    exact ih a (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₁).1

theorem momentRows_complete {k maxDegree : ℕ} (e : Fin k → ℕ) (hord : Antitone e)
    (hdegree : (∑ i, e i) ≤ maxDegree) : List.ofFn e ∈ momentRows k maxDegree := by
  let row := List.ofFn e
  have hsum : row.sum = ∑ i, e i := List.sum_ofFn
  have hp : row.Pairwise (· ≥ ·) := List.pairwise_ofFn.mpr (fun _ _ hi => hord hi.le)
  have hm := in_descendingExponents row row.sum hp (fun a ha => List.le_sum_of_mem ha)
  have hd : row.sum ≤ maxDegree := hsum ▸ hdegree
  refine List.mem_flatMap.mpr ⟨row.sum, List.mem_range.mpr (Nat.lt_succ_of_le hd), ?_⟩
  simpa only [row, List.length_ofFn] using hm

theorem massRule_exact_from_rows (n s common : ℕ)
    (hd : (massRule (n+1) s).denCheck common = true)
    (h : (momentRows (n+1) (2*s+1)).all ((massRule (n+1) s).checkMoment common) = true) :
    ((massRule (n+1) s).cubature (n+1)).Exact (2*s+1) := by
  apply exact_of_sorted_moment_checks _ _ _ hd
  intro e hsort he
  exact List.all_eq_true.mp h _ (momentRows_complete e hsort he)

end Goldbach.DS6.Finite
