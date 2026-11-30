import GBLinnikGatedForward
import GBLinnikTransferRunCache

namespace GBLinnikGatedForward
open Finset GBLinnikTransfer
noncomputable section

def runSet (B R : ℕ) : Finset RunState := by
  classical
  exact ((range (2^B)) ×ˢ (range (R+1))).filter (tableValid B R)

theorem mem_runSet {B R : ℕ} {j : RunState} : j∈runSet B R ↔ tableValid B R j := by
  classical
  simp only [runSet,mem_filter,mem_product,mem_range,tableValid,Nat.lt_succ_iff,and_assoc]
  tauto

def initSet (B : ℕ) : Finset RunState := (range (2^B)).image (runInit B)

def initial (B : ℕ) (j : RunState) : ℝ := if j∈initSet B then 1 else 0

theorem initSub {B R : ℕ} (hR : 1≤R) : initSet B⊆runSet B R := by
  intro v hv
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  apply mem_runSet.mpr
  have h := mem_range.mp hj
  unfold runInit
  refine ⟨h,?_,?_⟩
  · split <;> omega
  · exact fun hn => by simp [hn]

theorem initial_dot {B R : ℕ} (hR : 1≤R) (f : RunState→ℝ) :
    dot (runSet B R) (initial B) f = ∑ j∈range (2^B), f (runInit B j) := by
  unfold dot
  rw [←sum_subset (initSub hR)]
  · simp_rw [initial]
    calc
      _ = ∑ j∈initSet B, f j := by apply sum_congr rfl; intro x hx; simp [hx]
      _ = _ := by
        unfold initSet
        rw [sum_image]
        intro j hj k hk he
        exact congrArg Prod.fst he
  · intro j hj hnj
    simp [initial,hnj]

theorem runRows_append {A : Type*} (B M K s : ℕ) (xs ys : List (RunState→A)) :
    runRows B M K s (xs++ys) = runRows B M K s xs ++ runRows B M K (s+xs.length) ys := by
  induction xs generalizing s with
  | nil => simp [runRows]
  | cons w ws ih =>
    simp only [List.cons_append,List.length_cons,runRows]
    rw [ih,show s+1+ws.length=s+(ws.length+1) by omega]

theorem rows_closed (B M K s : ℕ) (xs : List (RunState→ℝ)) :
    ∀ w ∈ runRows B M K s xs, closed (runSet B (M-B+1)) w.1 := by
  induction xs generalizing s with
  | nil => simp [runRows]
  | cons w ws ih =>
    intro p hp
    simp only [runRows,List.mem_cons] at hp
    rcases hp with rfl | hp
    · intro a ha b hb
      rcases hb with h|h
      · exact mem_runSet.mpr (runStep_tableValid h)
      · exact mem_runSet.mpr (runStep_tableValid h)
    · exact ih (s+1) _ hp

/-- A forward vector is reusable for every continuation on the physical guard
automaton. The initial sum is precisely the sum appearing in the transfer bound. -/
theorem physical_prefix (B M K s : ℕ) (xs ys : List (RunState→ℝ)) (f : RunState→ℝ) :
    (∑ j∈range (2^B),
      guardedSchedule (runRows B M K s (xs++ys)) f (runInit B j)) =
    dot (runSet B (M-B+1))
      (forward (runSet B (M-B+1)) (runRows B M K s xs) (initial B))
      (guardedSchedule (runRows B M K (s+xs.length) ys) f) := by
  rw [← initial_dot (R:=M-B+1) (by omega),runRows_append]
  exact common_prefix _ _ _ _ _ (rows_closed B M K s xs)

def free (B : ℕ) : List (ℕ→ℝ) → (ℕ→ℝ) → ℕ→ℝ
  | [],f => f
  | w::ws,f => fun j => w j*(free B ws f (next B j false)+free B ws f (next B j true))

theorem noGate_result {B M K s : ℕ} (h : K+(M-B+1)<s+2) (v : RunState) (b : Bool) :
    ∃ j, runStep B M K s v b=some (next B v.1 b,j) := by
  unfold runStep
  dsimp only
  have hn : ¬ (v.2+1=M-B+1 ∧ s+2-(M-B+1)≤K) := by omega
  split
  · split
    · exact ⟨_,rfl⟩
    · exact ⟨1,rfl⟩
  · exact ⟨0,rfl⟩

theorem free_after_gate {B M K s : ℕ} (h : K+(M-B+1)<s+2) (ws : List (ℕ→ℝ)) (f : ℕ→ℝ)
    (v : RunState) :
    guardedSchedule (runRows B M K s (ws.map (fun w v => w v.1))) (fun v => f v.1) v =
      free B ws f v.1 := by
  induction ws generalizing s v with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨i,hi⟩ := noGate_result h v false
    obtain ⟨j,hj⟩ := noGate_result h v true
    simp only [List.map_cons,runRows,guardedSchedule,hi,hj,orZero,Option.elim_some,free]
    rw [ih (by omega),ih (by omega)]

theorem physical_prefix_free {B M K s : ℕ} (xs : List (RunState→ℝ)) (ys : List (ℕ→ℝ))
    (f : ℕ→ℝ) (h : K+(M-B+1)<s+xs.length+2) :
    (∑ j∈range (2^B), guardedSchedule
        (runRows B M K s (xs++ys.map (fun w v => w v.1))) (fun v => f v.1) (runInit B j)) =
      dot (runSet B (M-B+1))
        (forward (runSet B (M-B+1)) (runRows B M K s xs) (initial B))
        (fun v => free B ys f v.1) := by
  rw [physical_prefix]
  unfold dot
  apply sum_congr rfl
  intro j hj
  rw [free_after_gate h]

#print axioms physical_prefix_free
end
end GBLinnikGatedForward
