import GBLinnikAngularExactRetainedListChunks
open Finset
namespace GBLinnikAngularExactRetained
open GBLinnikAngularFiniteRadii GBLinnikAngularSharedGrid GBLinnikAngularRotationFixed

def radSq (v : ℤ×ℤ) (K c : ℕ) : ℕ :=
  (5*v.1-(c:ℤ)*(denom K:ℤ)).natAbs^2+(5*v.2).natAbs^2

def radOk (v : ℤ×ℤ) (K c R : ℕ) : Prop :=
  0<R ∧ (R-1)^2 ≤ radSq v K c ∧ radSq v K c<R^2

instance (v : ℤ×ℤ) (K c R : ℕ) : Decidable (radOk v K c R) := by
  unfold radOk; infer_instance

theorem radOk_eq {v : ℤ×ℤ} {K c R : ℕ} (h : radOk v K c R) :
    Nat.sqrt (radSq v K c)+1=R := by
  obtain ⟨h0,hL,hU⟩ := h
  have ha := Nat.le_sqrt'.mpr hL
  have hb := Nat.sqrt_lt'.mpr hU
  omega

def rawGiven (K d q : ℕ) (v : ℕ×ℕ) : ℕ :=
  let R := 800*v.1+errorNum K q
  let Z := 800*v.2+errorNum K q
  1000000*rawA K d R Z rawδ +
    123000*rawA K d R Z (2*rawδ) +
    1730*rawA K d R Z (3*rawδ) + 162*(denA K)^12

theorem rawGiven_eq (v : ℤ×ℤ) (K d q : ℕ) (R Z : ℕ)
    (hR : radOk v K 0 R) (hZ : radOk v K 1 Z) :
    rawEnv v K d q=rawGiven K d q (R,Z) := by
  have er (c r : ℕ) (h : radOk v K c r) : rawR v K q c=800*r+errorNum K q := by
    change 800 * (Nat.sqrt (radSq v K c)+1)+errorNum K q=_
    rw [radOk_eq h]
  unfold rawEnv rawGiven
  rw [er 0 R hR,er 1 Z hZ]

def okAt (tab : Array (ℤ×ℤ)) (K q : ℕ) (L : List (ℕ×ℕ)) (bounds : Array (ℕ×ℕ)) (a : ℕ) : Prop :=
  q.Coprime a → let v := pairXY tab q a L; let p := bounds[a]!;
    radOk v K 0 p.1 ∧ radOk v K 1 p.2

instance (tab : Array (ℤ×ℤ)) (K q : ℕ) (L : List (ℕ×ℕ)) (bounds : Array (ℕ×ℕ)) (a : ℕ) :
    Decidable (okAt tab K q L bounds a) := by unfold okAt; dsimp only; infer_instance

def checkNum (K d q : ℕ) (bounds : Array (ℕ×ℕ)) (lo len : ℕ) : ℕ :=
  ((List.range' lo len).map fun a =>
    if q.Coprime a then rawGiven K d q bounds[a]! else 0).sum

theorem pairRange_as_checked (tab : Array (ℤ×ℤ)) (K d q : ℕ) (L : List (ℕ×ℕ))
    (bounds : Array (ℕ×ℕ)) (lo len : ℕ)
    (h : ∀ a ∈ List.range' lo len, okAt tab K q L bounds a) :
    pairRange tab K d q L lo len = checkNum K d q bounds lo len := by
  unfold pairRange checkNum
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  have hP := h a ha
  by_cases hc : q.Coprime a
  · obtain ⟨hR,hZ⟩ := hP hc
    simp only [if_pos hc]
    exact rawGiven_eq _ _ _ _ _ _ hR hZ
  · simp only [if_neg hc]

end GBLinnikAngularExactRetained
#print axioms GBLinnikAngularExactRetained.pairRange_as_checked
