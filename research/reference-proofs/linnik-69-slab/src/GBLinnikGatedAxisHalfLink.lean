import GBLinnikGatedFastAxis
import GBLinnikGatedFastHalf

namespace GBLinnikGatedFast
open GBLinnikTransfer

theorem axisWeight_mirror (c : ℚ) {H j : ℕ} (hj : j<2*H) :
    axisWeightI c H (2*H-1-j) = axisWeightI c H j := by
  have ha : 2*H-(2*H-1-j)-1=j := by omega
  have hb : 2*H-1-j=2*H-j-1 := by omega
  have he : axisPhase H (2*H-1-j) = axisPhase H j := by
    unfold axisPhase
    rw [ha,hb,min_comm]
  simp only [axisWeightI,axisCapQ,he]

def analyticHalf (c : ℚ) : List ℕ := (List.range 2048).map (axisWeightI c 2048)

theorem analyticHalf_len (c : ℚ) : (analyticHalf c).length=2048 := by
  simp only [analyticHalf,List.length_map,List.length_range]

theorem axisWeight_mirrorList (H : ℕ) (c : ℚ) :
    ((List.range (2*H)).map (axisWeightI c H)) =
      mirrorList ((List.range H).map (axisWeightI c H)) := by
  let f := axisWeightI c H
  let a := (List.range (2*H)).map f
  let b := (List.range H).map f
  have hLa : a.length=2*H := by simp [a]
  have hLb : b.length=H := by simp [b]
  have hL : (mirrorList b).length=2*H := by rw [mirrorList_length,hLb]
  change a=mirrorList b
  apply List.ext_getElem (hLa.trans hL.symm)
  intro i hi hi'
  have hiN : i<2*H := by simpa only [hLa] using hi
  rw [←List.getD_eq_getElem _ _ hi,←List.getD_eq_getElem _ _ hi']
  have hval : a.getD i 0 = f i := range_map_getD _ _ _ hiN
  rw [hval]
  by_cases hj : i<H
  · rw [mirror_head _ (by simpa only [hLb] using hj)]
    exact (range_map_getD _ _ _ hj).symm
  · let k := 2*H-1-i
    have hk : k<H := by unfold k; omega
    have hindex : 2*b.length-1-k=i := by rw [hLb]; unfold k; omega
    have he := mirror_end b (j:=k) (by simpa only [hLb] using hk)
    rw [hindex] at he
    rw [he]
    have hw : b.getD k 0 = f k := range_map_getD _ _ _ hk
    rw [hw]
    exact (axisWeight_mirror c hiN).symm

theorem axisList_mirror (c : ℚ) : axisList c = mirrorList (analyticHalf c) := by
  unfold axisList analyticHalf
  rw [show (2:ℕ)^12=2*2048 by decide]
  exact axisWeight_mirrorList 2048 c

theorem mirrorList_map (f : ℕ→ℕ) (xs : List ℕ) :
    mirrorList (xs.map f) = (mirrorList xs).map f := by
  simp [mirrorList,List.map_append,List.map_reverse]

def analyticParts : List (List ℕ) :=
  analyticHalf (29/60) :: analyticHalf (29/30) ::
    List.replicate 67 (analyticHalf (29/20)) ++ [analyticHalf (29/30)]
def analyticTerminal : Half := Half.ofList 24 ((analyticHalf (29/60)).map (2*·))

theorem analytic_parts_len : ∀ w∈analyticParts,w.length=2048 := by
  have h : analyticParts = (([29/60,29/30] : List ℚ)++List.replicate 67 (29/20)++[29/30]).map analyticHalf := by
    simp [analyticParts,List.map_append,List.map_replicate]
  rw [h]
  intro w hw
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hw
  exact analyticHalf_len v

theorem analyticParts_inflate : analyticParts.map mirrorList = axisLists := by
  simp only [analyticParts,axisLists,List.map_cons,List.map_append,List.map_replicate,List.map_nil,
    ←axisList_mirror]

theorem analyticTerminal_inflate : analyticTerminal.inflate = Fast.ofList 24 axisTerminal := by
  unfold analyticTerminal axisTerminal
  rw [Half.ofList_inflate _ _ (by simp [analyticHalf_len]),mirrorList_map,←axisList_mirror]

theorem backward_sum_inflate {n R d K : ℕ} (s : ℕ) (ws : List (List ℕ)) (u : Half)
    (h2 : 2≤n) (he : n%2=0) (hu : u.main.length=n) (hw : ∀ w∈ws,w.length=n) :
    2*(Half.backward R d K s ws u).main.sum =
      (Fast.backward (2*n) R d K s (ws.map mirrorList) u.inflate).main.sum := by
  obtain ⟨_,hh⟩ := Half.backward_inflate (R:=R) (d:=d) (K:=K) s ws u h2 he hu hw
  have hm := congrArg (fun z : Fast => z.main.sum) hh
  simpa only [Half.inflate,mirrorList,List.sum_append,List.sum_reverse,two_mul] using hm

theorem analytic_half_total :
    2*(Half.backward 24 axisScale 36 1 analyticParts analyticTerminal).main.sum = firstAxisTotal := by
  have hT : analyticTerminal.main.length=2048 := by simp [analyticTerminal,Half.ofList,analyticHalf_len]
  rw [backward_sum_inflate 1 analyticParts analyticTerminal (by decide) (by decide) hT analytic_parts_len,
    analyticParts_inflate,analyticTerminal_inflate]
  exact fastAxisTotal_eq

#print axioms analytic_half_total
end GBLinnikGatedFast
