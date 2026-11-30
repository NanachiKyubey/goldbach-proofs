import GBLinnikGatedFast
import GBLinnikTransferFirstAxisReplay

namespace GBLinnikGatedFast
open GBLinnikTransfer Finset

def axisList (c : ℚ) : List ℕ := (List.range (2^12)).map (axisWeightI c 2048)

set_option maxRecDepth 10000 in
theorem axisList_eq (c : ℚ) (j : ℕ) :
    (axisList c).getD j 0 = vectorRead (firstAxisWeight c) j := by
  by_cases h : j<2^12
  · rw [axisList,range_map_getD _ _ _ h]
    rw [vectorRead,dif_pos h,firstAxisWeight,Vector.getElem_ofFn]
  · rw [vectorRead,dif_neg h,List.getD_eq_getElem?_getD]
    have hh : ¬j<(axisList c).length := by simpa [axisList] using h
    rw [getElem?_neg (axisList c) j hh]
    rfl

def axisLists : List (List ℕ) :=
  axisList (29/60) :: axisList (29/30) :: List.replicate 67 (axisList (29/20)) ++ [axisList (29/30)]
def axisTerminal : List ℕ := (axisList (29/60)).map (2*·)

theorem mapped_axisLists :
    axisLists.map (fun w (v : RunState) => w.getD v.1 0) = firstAxisPack.1 := by
  simp only [axisLists,firstAxisPack,List.map_append,List.map_cons,List.map_nil,List.map_replicate,axisList_eq]

set_option maxRecDepth 10000 in
theorem axisTerminal_eq (v : RunState) :
    axisTerminal.getD v.1 0 = firstAxisPack.2 v := by
  by_cases h : v.1<2^12
  · have hL : v.1 < (axisList (29/60)).length := by simpa [axisList] using h
    rw [axisTerminal,List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hL),
      List.getElem_map,←List.getD_eq_getElem _ _ hL,axisList_eq]
    rfl
  · change axisTerminal.getD v.1 0 = 2*vectorRead (firstAxisWeight (29/60)) v.1
    have hL : ¬v.1 < axisTerminal.length := by simpa [axisTerminal,axisList] using h
    rw [vectorRead,dif_neg h,mul_zero,List.getD_eq_getElem?_getD,getElem?_neg axisTerminal v.1 hL]
    rfl

def fastAxisTable : Fast :=
  Fast.backward (2^12) 24 axisScale 36 1 axisLists (Fast.ofList 24 axisTerminal)
def fastAxisTotal : ℕ := fastAxisTable.main.sum

set_option maxRecDepth 10000 in
theorem fastAxisTotal_eq : fastAxisTotal = firstAxisTotal := by
  have hL : axisTerminal.length=2^12 := by simp [axisTerminal,axisList]
  have hS : ∀ w∈axisLists, w.length=2^12 := by
    simp only [axisLists,List.mem_cons,List.mem_append,List.mem_nil_iff,or_false]
    intro w hw
    rcases hw with ((h|h|h)|h)
    · simp [h,axisList]
    · simp [h,axisList]
    · have he : w=axisList (29/20) := (List.mem_replicate.mp h).2
      rw [he]
      unfold axisList
      simp only [List.length_map,List.length_range]
    · simp [h,axisList]
  have hv := Fast.backward_valid (B:=11) (M:=35) (d:=axisScale) (K:=36) 1 axisLists axisTerminal hL hS
  change fastAxisTable.valid 12 24 _ at hv
  rw [mapped_axisLists,show (fun v => axisTerminal.getD v.1 0) = firstAxisPack.2 from funext axisTerminal_eq] at hv
  unfold fastAxisTotal
  rw [firstAxisTotal_eq_schedule]
  have he : (List.ofFn (fun i : Fin (2^12) => fastAxisTable.main.getD i.val 0)).sum =
      ∑ i : Fin (2^12), fastAxisTable.main.getD i.val 0 := List.sum_ofFn
  have h1 : List.ofFn (fun i : Fin (2^12) => fastAxisTable.main.getD i.val 0) = fastAxisTable.main := by
    apply List.ext_getElem
    · simp only [List.length_ofFn,hv.1]
    · intro j hj hj'
      rw [List.getElem_ofFn,List.getD_eq_getElem _ _ hj']
  rw [h1] at he
  rw [he,Fin.sum_univ_eq_sum_range (fun j => fastAxisTable.main.getD j 0) (2^12)]
  apply sum_congr rfl
  intro j hj
  simp only [Finset.mem_range] at hj
  exact hv.2.1 j hj

#print axioms fastAxisTotal_eq
end GBLinnikGatedFast
