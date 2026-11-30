
import GBLinnikGatedForwardFast
import GBLinnikGatedFast

namespace GBLinnikGatedForward
open Finset GBLinnikTransfer GBLinnikGatedFast

theorem terminal_partition (B R : ℕ) (f : RunState→ℕ) :
    (∑ a ∈ runSet B R, f a) =
      ∑ j ∈ range (2^B), ∑ a ∈ runSet B R, if a.1=j then f a else 0 := by
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  have h : a.1∈range (2^B) := mem_range.mpr (mem_runSet.mp ha).1
  symm
  rw [sum_eq_single a.1]
  · simp
  · intro j hj hjne
    simp [Ne.symm hjne]
  · exact fun h' => (h' h).elim

def uniformMass (N R z : ℕ) : Fast :=
  let e := (List.range (R+1)).map (fun j => if j=1 then z else 0)
  ⟨List.replicate N z,e,e⟩

theorem terminal_parentMass {B R : ℕ} (w p : RunState→ℕ) :
    (∑ a ∈ runSet B R, p a*w a) = ∑ j ∈ range (2^B), parentMass B R 1 w p j := by
  rw [terminal_partition]
  apply sum_congr rfl
  intro j hj
  unfold parentMass
  apply sum_congr rfl
  intro a ha
  by_cases h : a.1=j
  · simp [h,ceilDiv,Nat.mul_comm]
  · simp [h]

theorem uniformMass_lookup (B R z : ℕ) {a : RunState} (ha : tableValid B R a) :
    (uniformMass (2^B) R z).lookup (2^B) a = if a∈initSet B then z else 0 := by
  rcases a with ⟨j,k⟩
  have hj : j<2^B := ha.1
  have hk : k≤R := ha.2.1
  have hI : (j,k)∈initSet B ↔ k=(runInit B j).2 := by
    unfold initSet
    constructor
    · intro h
      obtain ⟨i,hi,he⟩ := mem_image.mp h
      obtain rfl : i=j := congrArg Prod.fst he
      exact (congrArg Prod.snd he).symm
    · intro h
      exact mem_image.mpr ⟨j,mem_range.mpr hj,Prod.ext rfl h.symm⟩
  simp only [hI]
  unfold uniformMass Fast.lookup runInit
  dsimp only
  by_cases h0 : j=0
  · rw [ite_eq_left h0,ite_eq_left (show isExtreme B j from Or.inl h0)]
    exact range_map_getD _ _ _ (by omega)
  · by_cases h1 : j=2^B-1
    · rw [ite_eq_right h0,ite_eq_left h1,ite_eq_left (show isExtreme B j from Or.inr h1)]
      exact range_map_getD _ _ _ (by omega)
    · have hne : ¬isExtreme B j := fun h => h.elim h0 h1
      have he : k=0 := ha.2.2 hne
      rw [ite_eq_right h0,ite_eq_right h1,ite_eq_right hne,ite_eq_left he]
      rw [List.getD_eq_getElem _ _ (by simpa only [List.length_replicate] using hj),List.getElem_replicate]


theorem uniformMass_shape (N R z : ℕ) : Fast.shaped N R (uniformMass N R z) := by
  simp only [Fast.shaped,uniformMass,List.length_replicate,List.length_map,List.length_range,and_self]

theorem forwardFast_shape {H R d K s : ℕ} (ws : List (List ℕ)) (u : Fast)
    (hw : ∀ w∈ws,w.length=2*H) (hu : Fast.shaped (2*H) R u) :
    Fast.shaped (2*H) R (forwardFast H R d K s ws u) := by
  induction ws generalizing s u with
  | nil => exact hu
  | cons w ws ih =>
    exact ih (forwardStage H R d K s w u) (fun a ha => hw a (List.mem_cons_of_mem _ ha))
      (forwardStage_shape (hw w (List.mem_cons_self ..)) hu)

theorem terminal_fast_eq {B R : ℕ} {u : Fast} {w : List ℕ}
    (hu : Fast.shaped (2^(B+1)) R u) (hw : w.length=2^(B+1)) :
    (∑ a∈runSet (B+1) R, u.lookup (2^(B+1)) a * w.getD a.1 0) =
      (parentTable (2^(B+1)) R 1 w u).sum := by
  rw [terminal_parentMass]
  let l := parentTable (2^(B+1)) R 1 w u
  have hl : l.length=2^(B+1) := parentTable_len hu hw
  have he : List.ofFn (fun j : Fin (2^(B+1)) => l.getD j.val 0) = l := by
    apply List.ext_getElem
    · simp only [List.length_ofFn,hl]
    · intro j hj hj'
      rw [List.getElem_ofFn,List.getD_eq_getElem _ _ hj']
  change _ = l.sum
  rw [←he,List.sum_ofFn,Fin.sum_univ_eq_sum_range (fun j => l.getD j 0) (2^(B+1))]
  apply sum_congr rfl
  intro j hj
  exact (parentTable_get hu hw (mem_range.mp hj)).symm

end GBLinnikGatedForward

