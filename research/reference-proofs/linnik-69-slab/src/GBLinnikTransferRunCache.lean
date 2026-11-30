import GBLinnikTransferRunIntegral

namespace GBLinnikTransfer

structure RunTable (B R : ℕ) where
  middle : Vector ℕ (2^B)
  zeros : Vector ℕ (R+1)
  ones : Vector ℕ (R+1)

def RunTable.ofWeight {B R : ℕ} (F : RunState → ℕ) : RunTable B R :=
  ⟨Vector.ofFn (fun j => F (j,0)), Vector.ofFn (fun r => F (0,r)),
    Vector.ofFn (fun r => F (2^B-1,r))⟩

def vectorRead {N : ℕ} (v : Vector ℕ N) (i : ℕ) : ℕ :=
  if h : i<N then v[i] else 0

def RunTable.get {B R : ℕ} (t : RunTable B R) (v : RunState) : ℕ :=
  if v.1=0 then vectorRead t.zeros v.2
  else if v.1=2^B-1 then vectorRead t.ones v.2 else vectorRead t.middle v.1

def tableValid (B R : ℕ) (v : RunState) : Prop :=
  v.1 < 2^B ∧ v.2 ≤ R ∧ (¬ isExtreme B v.1 → v.2=0)

private lemma getD_ofWeight {N : ℕ} (f : Fin N → ℕ) (i : ℕ) (h : i<N) :
    vectorRead (Vector.ofFn f) i = f ⟨i,h⟩ := by simp [vectorRead,h]

theorem RunTable.get_ofWeight {B R : ℕ} (F : RunState → ℕ) {v : RunState}
    (h : tableValid B R v) : (RunTable.ofWeight (B:=B) (R:=R) F).get v = F v := by
  rcases v with ⟨j,r⟩
  obtain ⟨hj,hr,hh⟩ := h
  change j<2^B at hj
  change r≤R at hr
  unfold RunTable.get RunTable.ofWeight
  dsimp only
  split
  · rename_i he
    rw [getD_ofWeight _ r (by omega), he]
  · rename_i hz
    split
    · rename_i he
      rw [getD_ofWeight _ r (by omega), he]
    · rename_i ho
      have hr0 := hh (fun h => h.elim hz ho)
      change r=0 at hr0
      rw [getD_ofWeight _ j hj, hr0]

theorem runStep_tableValid {B M K s : ℕ} {v w : RunState} {b : Bool}
    (h : runStep B M K s v b = some w) : tableValid B (M-B+1) w := by
  unfold runStep at h
  dsimp only at h
  have hw : next B v.1 b < 2^B := Nat.mod_lt _ (by positivity)
  split at h
  · rename_i he
    split at h
    · split at h
      · cases h
      · simp only [Option.some.injEq] at h
        rw [← h]
        exact ⟨hw,min_le_left _ _,fun hn => False.elim (hn he)⟩
    · simp only [Option.some.injEq] at h
      rw [← h]
      exact ⟨hw,by simp,fun hn => False.elim (hn he)⟩
  · simp only [Option.some.injEq] at h
    rw [← h]
    exact ⟨hw,by simp,fun _ => rfl⟩

def RunTable.backward {B M : ℕ} (d K : ℕ) : ℕ → List (RunState → ℕ) →
    RunTable B (M-B+1) → RunTable B (M-B+1)
  | _, [], f => f
  | s, w::ws, f =>
    let t := backward d K (s+1) ws f
    RunTable.ofWeight (fun j => ceilDiv (w j *
      (orZero t.get (runStep B M K s j false) + orZero t.get (runStep B M K s j true))) d)

theorem RunTable.backward_eq {B M d K : ℕ} (s : ℕ) (xs : List (RunState → ℕ))
    (F : RunState → ℕ) {v : RunState} (hv : tableValid B (M-B+1) v) :
    (RunTable.backward (B:=B) (M:=M) d K s xs (RunTable.ofWeight F)).get v =
      guardedScheduleNat d (runRows B M K s xs) F v := by
  induction xs generalizing s v with
  | nil => exact RunTable.get_ofWeight F hv
  | cons w ws ih =>
    rw [RunTable.backward, RunTable.get_ofWeight _ hv,runRows,guardedScheduleNat]
    have key (b : Bool) :
        orZero (RunTable.backward (B:=B) (M:=M) d K (s+1) ws (RunTable.ofWeight F)).get (runStep B M K s v b) =
          orZero (guardedScheduleNat d (runRows B M K (s+1) ws) F) (runStep B M K s v b) := by
      cases h : runStep B M K s v b with
      | none => rfl
      | some y => exact ih (s+1) (runStep_tableValid h)
    dsimp only
    rw [key false,key true]

#print axioms RunTable.backward_eq
end GBLinnikTransfer
