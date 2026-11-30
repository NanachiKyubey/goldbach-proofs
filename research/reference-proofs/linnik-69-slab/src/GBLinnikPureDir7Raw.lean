import GBLinnikTransferIntegral
open GBLinnikTransfer
namespace GBLinnikPureDir7
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def pairSums : List ℕ → List ℕ
  | a :: b :: xs => (a+b) :: pairSums xs
  | _ => []
def listStep (w u : List ℕ) : List ℕ :=
  let p := pairSums u
  List.zipWith (fun a b => a*b) w (p++p)

theorem pairSums_length (xs : List ℕ) : (pairSums xs).length = xs.length/2 := by
  match xs with
  | [] => rfl
  | [_] => simp [pairSums]
  | a::b::xs =>
    simp only [pairSums,List.length_cons,pairSums_length xs]
    omega

theorem pairSums_get (xs : List ℕ) (k : ℕ) (hk : k < (pairSums xs).length)
    (h0 : 2*k < xs.length := by rw [pairSums_length] at hk; omega)
    (h1 : 2*k+1 < xs.length := by rw [pairSums_length] at hk; omega) :
    (pairSums xs)[k] = xs[2*k]+xs[2*k+1] := by
  match xs with
  | [] => contradiction
  | [_] => contradiction
  | a::b::xs =>
    cases k with
    | zero => rfl
    | succ k =>
      have hs : k < (pairSums xs).length := by simpa [pairSums] using hk
      have e0 : 2*(k+1) = 2*k+1+1 := by omega
      have e1 : 2*(k+1)+1 = (2*k+1)+1+1 := by omega
      simp only [pairSums,List.getElem_cons_succ,e0]
      exact pairSums_get xs k hs (by rw [pairSums_length] at hs; omega) (by rw [pairSums_length] at hs; omega)

theorem listStep_length (w u : List ℕ) (hw : w.length = 512) (hu : u.length = 512) :
    (listStep w u).length = 512 := by
  simp [listStep,List.length_zipWith,pairSums_length,hw,hu]

def read512 (xs : List ℕ) (j : Fin (2^9)) : ℕ := xs.getD j.val 0

theorem read512_get (xs : List ℕ) (j : Fin (2^9)) (hx : j.val < xs.length) :
    read512 xs j = xs[j.val] := by
  simp [read512,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hx]

theorem repeatPairs_get (u : List ℕ) (hu : u.length=512) (j : Fin (2^9))
    (hj : j.val < (pairSums u ++ pairSums u).length := by simp [pairSums_length,hu,j.isLt]) :
    (pairSums u ++ pairSums u)[j.val] =
      read512 u (nextB 9 false j) + read512 u (nextB 9 true j) := by
  have hp : (pairSums u).length = 256 := by simp [pairSums_length,hu]
  have hj' : j.val < 512 := j.isLt
  rw [read512_get _ _ (by rw [hu]; exact (nextB 9 false j).isLt),
    read512_get _ _ (by rw [hu]; exact (nextB 9 true j).isLt)]
  simp only [nextB,next,Bool.false_eq_true,ite_false,add_zero,ite_true,Fin.val_mk]
  change _ = u[(2*j.val)%512]+u[(2*j.val+1)%512]
  by_cases h : j.val < 256
  · rw [List.getElem_append_left (by omega),pairSums_get u j.val (by omega) (by omega) (by omega)]
    congr 1 <;> congr 1 <;> omega
  · rw [List.getElem_append_right (by omega),pairSums_get u (j.val-(pairSums u).length) (by omega) (by omega) (by omega)]
    congr 1 <;> congr 1 <;> omega

theorem read512_listStep (w u : List ℕ) (hw : w.length = 512) (hu : u.length = 512)
    (j : Fin (2^9)) :
    read512 (listStep w u) j = read512 w j *
      (read512 u (nextB 9 false j) + read512 u (nextB 9 true j)) := by
  rw [read512_get _ _ (by rw [listStep_length w u hw hu]; exact j.isLt),
      read512_get _ _ (by rw [hw]; exact j.isLt)]
  unfold listStep
  rw [List.getElem_zipWith,repeatPairs_get _ hu]

open Finset MeasureTheory

def listSchedule (w : List (List ℕ)) : List ℕ :=
  w.foldr listStep (List.replicate 512 1)

theorem listSchedule_length {ws : List (List ℕ)} (h : ∀ w ∈ ws, w.length=512) :
    (listSchedule ws).length=512 := by
  induction ws with
  | nil => simp only [listSchedule,List.foldr_nil,List.length_replicate]
  | cons w ws ih =>
    exact listStep_length _ _ (h _ (List.mem_cons_self ..))
      (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)))

theorem listSchedule_cast {ws : List (List ℕ)} (h : ∀ w ∈ ws, w.length=512)
    {d : ℝ} (hd : d ≠ 0) (j : Fin (2^9)) :
    schedule (nextB 9 false) (nextB 9 true)
      (ws.map (fun w k => (read512 w k:ℝ)/d)) (fun _ => 1) j =
      (read512 (listSchedule ws) j:ℝ) / d^ws.length := by
  induction ws generalizing j with
  | nil =>
    rw [List.map_nil,schedule,List.length_nil,pow_zero,div_one]
    have hj : j.val < (List.replicate 512 (1:ℕ)).length := by simpa only [List.length_replicate] using (show j.val<512 from j.isLt)
    change (1:ℝ) = (read512 (List.replicate 512 1) j : ℕ)
    rw [read512_get _ _ hj,List.getElem_replicate]
    norm_num
  | cons w ws ih =>
    have h1 : w.length=512 := h _ (List.mem_cons_self ..)
    have h2 : ∀ u ∈ ws, u.length=512 := fun u hu => h u (List.mem_cons_of_mem _ hu)
    simp only [List.map_cons,schedule,step,List.length_cons,listSchedule,List.foldr_cons]
    erw [ih h2 (nextB 9 false j),ih h2 (nextB 9 true j)]
    rw [show ws.foldr listStep (List.replicate 512 1) = listSchedule ws from rfl]
    rw [read512_listStep _ _ h1 (listSchedule_length h2)]
    push_cast
    rw [pow_succ]
    field_simp [hd]

theorem read512_sum (u : List ℕ) (hu : u.length=512) :
    (∑ j : Fin (2^9), read512 u j) = u.sum := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · rw [List.length_ofFn,hu]; decide +kernel
  · intro i h₁ h₂
    rw [List.getElem_ofFn,read512_get _ _ h₂]

theorem listTransfer_bound {gs : List (ℝ → ℝ)} {ws : List (List ℕ)} {U d : ℕ}
    (hd : 0 < d) (hLen : ∀ w ∈ ws, w.length=512)
    (hg : List.Forall₂ (fun (g:ℝ → ℝ) (u:List ℕ) =>
        Continuous g ∧ Function.Periodic g 1 ∧ (∀ x, 0 ≤ g x) ∧
        ∀ (j : Fin (2^9)) (x : ℝ), ((j.val:ℝ)/512) ≤ x →
          x ≤ ((j.val:ℝ)+1)/512 → g x ≤ 2*((read512 u j:ℝ)/d)) gs ws)
    (hU : (listSchedule ws).sum ≤ U * d^ws.length * 512) :
    ∫ x in (0:ℝ)..1, orbitProduct gs x ≤ U := by
  have hv : List.Forall₂ (fun (g:ℝ → ℝ) (w:Fin (2^9) → ℝ) =>
      Continuous g ∧ Function.Periodic g 1 ∧ (∀ x, 0 ≤ g x) ∧ (∀ j, 0 ≤ w j) ∧
        ∀ (j : Fin (2^9)) (x : ℝ), (j.val:ℝ)/2^9 ≤ x →
          x ≤ ((j.val:ℝ)+1)/2^9 → g x ≤ 2*w j)
      gs (ws.map (fun u j => (read512 u j:ℝ)/d)) := by
    clear hLen hU
    induction hg with
    | nil => exact List.Forall₂.nil
    | cons h _ ih =>
      refine List.Forall₂.cons ⟨h.1,h.2.1,h.2.2.1,fun j => by positivity,?_⟩ ?_
      · intro j x hx hx'
        norm_num at hx hx'
        exact h.2.2.2 j x hx hx'
      · exact ih
  refine (orbitIntegral_le hv).trans ?_
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  simp_rw [listSchedule_cast hLen hdR.ne']
  rw [← Finset.sum_div,← Nat.cast_sum,read512_sum _ (listSchedule_length hLen),div_div]
  refine (div_le_iff₀ (by positivity)).2 ?_
  have hReal : ((listSchedule ws).sum:ℝ) ≤ (U:ℝ)*(d:ℝ)^ws.length * 512 := by exact_mod_cast hU
  norm_num at hReal ⊢
  simpa only [mul_assoc] using hReal

end GBLinnikPureDir7

