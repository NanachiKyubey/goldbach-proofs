
import GBLinnikGuardedKernel
import GBLinnikGatedForwardDirectEdge
import GBLinnikForwardTerminal
import GBLinnikPureDir7PowerCap

namespace GBLinnikGuardedKernel
open GBLinnikGatedForward GBLinnikGatedFast

def embed (u : State) : Fast := ⟨u.main,u.left,u.right⟩

theorem duplicate_eq (u : List ℕ) : duplicate u = dupPair u := by
  induction u with
  | nil => rfl
  | cons a l ih => simp only [duplicate,dupPair,ih]

theorem table_eq (N R d : ℕ) (w : List ℕ) (u : State) :
    table N R d w u = directTable N R d w (embed u) := rfl

theorem stage_eq (H R d K s : ℕ) (w : List ℕ) (u : State) :
    embed (stage H R d K s w u) = forwardDirectStage H R d K s w (embed u) := by
  have h : (stage H R d K s w u).main = (forwardDirectStage H R d K s w (embed u)).main := by
    unfold stage forwardDirectStage pairs forwardPairs
    simp only [table_eq,duplicate_eq]
  cases u
  simp only [embed,stage,forwardDirectStage] at h ⊢
  rw [h]
  rfl

theorem forward_eq (H R d K s : ℕ) (ws : List (List ℕ)) (u : State) :
    embed (forward H R d K s ws u) = forwardDirect H R d K s ws (embed u) := by
  induction ws generalizing s u with
  | nil => rfl
  | cons w ws ih => simp only [forward,forwardDirect,ih,stage_eq]

theorem listCheck_eq (a b : List ℕ) :
    listCheck a b = GBLinnikGatedFast.listCheck a b := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys => simp only [listCheck,GBLinnikGatedFast.listCheck,ih]

theorem checked_eq (u v : State) : checked u v = (embed u).checked (embed v) := by
  simp only [checked,Fast.checked,listCheck_eq,embed]

theorem checked_forward (H R d K s : ℕ) (ws : List (List ℕ)) (u v : State)
    (h : checked (forward H R d K s ws u) v=true) :
    (forwardDirect H R d K s ws (embed u)).checked (embed v)=true := by
  rwa [checked_eq, forward_eq] at h

theorem terminal_eq (H R K s : ℕ) (rows : List (List ℕ)) (w : List ℕ) (u : State) :
    terminal H R K s rows w u =
      (directTable (2*H) R 1 (w.map (fun n => 2*n))
        (forwardDirect H R (2^60) K s rows (embed u))).sum := by
  unfold terminal
  rw [table_eq,forward_eq]

theorem init_eq (N R z : ℕ) : embed (init N R z) = uniformMass N R z := rfl

theorem powWeight_eq (m w : ℕ) : powWeight m w = GBLinnikGateFree.powWeight m w := rfl

end GBLinnikGuardedKernel

