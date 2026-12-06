import Goldbach.DoubleSieve6ChambersLedger

/-! Check neighboring signatures after sorting to certify uniqueness. -/

namespace Goldbach.DS6.Finite

def signaturesIncreasing : List ℕ → Bool
  | [] | [_] => true
  | a :: b :: rest => decide (a < b) && signaturesIncreasing (b :: rest)

private theorem signaturesIncreasing_pairwise {ids : List ℕ} (h : signaturesIncreasing ids = true) :
    ids.Pairwise (· < ·) := by
  induction ids with
  | nil => exact .nil
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tail =>
      simp only [signaturesIncreasing, Bool.and_eq_true, decide_eq_true_eq] at h
      have hs := ih h.2
      refine List.pairwise_cons.mpr ⟨?_, hs⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · exact h.1.trans ((List.pairwise_cons.mp hs).1 c hc)

/-- Fuel makes the two-list traversal reducible by the kernel. Every fuel
amount preserves the list of signatures, even if it runs out. -/
private def mergeSignatures : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
      if x ≤ y then x :: mergeSignatures fuel xs (y :: ys)
      else y :: mergeSignatures fuel (x :: xs) ys

private theorem mergeSignatures_perm (fuel : ℕ) (xs ys : List ℕ) :
    (mergeSignatures fuel xs ys).Perm (xs ++ ys) := by
  induction fuel generalizing xs ys with
  | zero => rfl
  | succ fuel ih =>
    cases xs with
    | nil => simp [mergeSignatures]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeSignatures]
      | cons y ys =>
        simp only [mergeSignatures]
        split
        · exact (ih xs (y :: ys)).cons x
        · exact ((ih (x :: xs) ys).cons y).trans List.perm_middle.symm

def sortSignatures : ℕ → List ℕ → List ℕ
  | 0, ids => ids
  | fuel + 1, ids =>
      if ids.length ≤ 1 then ids else
        let half := ids.length / 2
        mergeSignatures ids.length (sortSignatures fuel (ids.take half)) (sortSignatures fuel (ids.drop half))

private theorem sortSignatures_perm (fuel : ℕ) (ids : List ℕ) : (sortSignatures fuel ids).Perm ids := by
  induction fuel generalizing ids with
  | zero => rfl
  | succ fuel ih =>
    simp only [sortSignatures]
    split
    · rfl
    · exact (mergeSignatures_perm _ _ _).trans (((ih _).append (ih _)).trans (by simp))

theorem signaturesNodup_of_check {ids : List ℕ} {fuel : ℕ}
    (h : signaturesIncreasing (sortSignatures fuel ids) = true) : ids.Nodup :=
  (sortSignatures_perm fuel ids).nodup_iff.mp (signaturesIncreasing_pairwise h).nodup

end Goldbach.DS6.Finite
