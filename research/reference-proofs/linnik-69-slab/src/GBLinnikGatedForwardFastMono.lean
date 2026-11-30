import GBLinnikGatedForwardFast
import GBLinnikGatedFastFullMono

namespace GBLinnikGatedForward
open GBLinnikTransfer GBLinnikGatedFast Finset

theorem edgeSpend_mono (i d R : ℕ) (w : List ℕ) {u v : List ℕ} (h : ListLE u v) :
    edgeSpend i d w u R ≤ edgeSpend i d w v R := by
  unfold edgeSpend
  apply sum_le_sum
  intro j hj
  exact ceil_mono _ (Nat.mul_le_mul_left _ (read_mono h j))

theorem staySpend_mono (i d R K s k : ℕ) (w : List ℕ) {u v : List ℕ} (h : ListLE u v) :
    staySpend i d R K s k w u ≤ staySpend i d R K s k w v := by
  unfold staySpend
  apply sum_le_sum
  intro j hj
  split
  · exact ceil_mono _ (Nat.mul_le_mul_left _ (read_mono h j))
  · exact le_rfl

theorem parentTable_mono (N R d : ℕ) (w : List ℕ) {u v : Fast} (h : u.dom v) :
    ListLE (parentTable N R d w u) (parentTable N R d w v) := by
  apply set_mono
  · apply set_mono
    · exact zip_mono d w h.1
    · exact edgeSpend_mono 0 d R w h.2.1
  · exact edgeSpend_mono (N-1) d R w h.2.2

theorem forwardPairs_mono {u v : List ℕ} {H : ℕ} (hu : u.length=2*H)
    (hv : v.length=2*H) (h : ListLE u v) :
    ListLE (forwardPairs u H) (forwardPairs v H) := by
  have hu' := forwardPairs_length hu
  have hv' := forwardPairs_length hv
  apply List.forall₂_of_length_eq_of_get (hu'.trans hv'.symm)
  intro i hi hi'
  have hi0 : i<2*H := hu' ▸ hi
  change (forwardPairs u H)[i] ≤ (forwardPairs v H)[i]
  rw [←List.getD_eq_getElem _ 0 hi,←List.getD_eq_getElem _ 0 hi',
    forwardPairs_get hu hi0,forwardPairs_get hv hi0]
  exact Nat.add_le_add (read_mono h _) (read_mono h _)

theorem forwardStage_mono {H R d K s : ℕ} {w : List ℕ} {u v : Fast}
    (hw : w.length=2*H) (hu : Fast.shaped (2*H) R u) (hv : Fast.shaped (2*H) R v)
    (h : u.dom v) : (forwardStage H R d K s w u).dom (forwardStage H R d K s w v) := by
  have hp := parentTable_mono (2*H) R d w h
  refine ⟨forwardPairs_mono (parentTable_len hu hw) (parentTable_len hv hw) hp,?_,?_⟩
  · apply GBLinnikGatedFast.range_mono
    intro r
    exact Nat.add_le_add (staySpend_mono 0 d R K s r w h.2.1)
      (by split; exact read_mono hp H; exact le_rfl)
  · apply GBLinnikGatedFast.range_mono
    intro r
    exact Nat.add_le_add (staySpend_mono (2*H-1) d R K s r w h.2.2)
      (by split; exact read_mono hp (H-1); exact le_rfl)

theorem forwardFast_mono {H R d K s : ℕ} {ws : List (List ℕ)} {u v : Fast}
    (hw : ∀ w∈ws,w.length=2*H)
    (hu : Fast.shaped (2*H) R u) (hv : Fast.shaped (2*H) R v) (h : u.dom v) :
    (forwardFast H R d K s ws u).dom (forwardFast H R d K s ws v) := by
  induction ws generalizing s u v with
  | nil => exact h
  | cons w ws ih =>
    have hw' := hw w (by simp)
    exact ih (fun x hx => hw x (by simp [hx])) (forwardStage_shape hw' hu)
      (forwardStage_shape hw' hv) (forwardStage_mono hw' hu hv h)

theorem forwardFast_append (H R d K s : ℕ) (ws zs : List (List ℕ)) (u : Fast) :
    forwardFast H R d K s (ws++zs) u =
      forwardFast H R d K (s+ws.length) zs (forwardFast H R d K s ws u) := by
  induction ws generalizing s u with
  | nil => simp [forwardFast]
  | cons w ws ih =>
    simp only [List.cons_append,List.length_cons,forwardFast]
    rw [ih,show s+1+ws.length=s+(ws.length+1) by omega]

#print axioms forwardFast_mono
#print axioms forwardFast_append
end GBLinnikGatedForward
