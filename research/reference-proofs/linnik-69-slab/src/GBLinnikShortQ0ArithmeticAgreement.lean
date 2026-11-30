import GBLinnikShortQ0NumericPilot
import GBLinnikGatedAxisWideHalf

namespace GBLinnikShortQ0ArithmeticAgreement
open GBLinnikGatedFast GBLinnikTransfer
abbrev Numeric := GBLinnikShortQ0Numeric.Half

def unbox (f : Numeric) : Half := ⟨f.main,f.edge⟩

theorem pairs_agree (xs : List ℕ) :
    GBLinnikShortQ0Numeric.pairSums xs = pairSums xs := by
  match xs with
  | [] => rfl
  | [a] => rfl
  | a::b::ys => simp only [GBLinnikShortQ0Numeric.pairSums,pairSums,pairs_agree ys]

theorem stage_agree (R d K s : ℕ) (w : List ℕ) (u : Numeric) :
    unbox (u.stage R d K s w) = (unbox u).stage R d K s w := by
  unfold GBLinnikShortQ0Numeric.Half.stage Half.stage unbox
  simp only [pairs_agree,GBLinnikShortQ0Numeric.mirrorList,mirrorList,
    GBLinnikShortQ0Numeric.keep,keep,GBLinnikShortQ0Numeric.ceilDiv,ceilDiv]

theorem backward_agree (R d K s : ℕ) (ws : List (List ℕ)) (u : Numeric) :
    unbox (GBLinnikShortQ0Numeric.Half.backward R d K s ws u) =
      Half.backward R d K s ws (unbox u) := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    simp only [GBLinnikShortQ0Numeric.Half.backward,Half.backward,stage_agree,ih]

theorem sum_agree (L R M K : ℕ) (a b c : List ℕ) :
    GBLinnikShortQ0Numeric.total L R M K a b c =
       2*(Half.backward R (2^80) K 1 (a::b::List.replicate (L-4) c++[b])
         (Half.ofList R (a.map (2*·)))).main.sum := by
  let ws := a::b::List.replicate (L-4) c++[b]
  let u := GBLinnikShortQ0Numeric.Half.ofList R (a.map (2*·))
  calc
    _ = 2*(unbox (GBLinnikShortQ0Numeric.Half.backward R (2^80) K 1 ws u)).main.sum := rfl
    _ = _ := by rw [backward_agree];rfl

#print axioms sum_agree
end GBLinnikShortQ0ArithmeticAgreement
