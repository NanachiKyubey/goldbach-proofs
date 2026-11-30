import GBLinnikTransferIntegral
namespace GBLinnikGateFree
open GBLinnikTransfer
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

theorem listStep_length {B : ℕ} (w u : List ℕ) (hw : w.length = 2^(B+1)) (hu : u.length = 2^(B+1)) :
    (listStep w u).length = 2^(B+1) := by
  simp [listStep,List.length_zipWith,pairSums_length,hw,hu,pow_succ]
  omega

def readPow {B : ℕ} (xs : List ℕ) (j : Fin (2^(B+1))) : ℕ := xs.getD j.val 0

theorem readPow_get {B : ℕ} (xs : List ℕ) (j : Fin (2^(B+1))) (hx : j.val < xs.length) :
    readPow xs j = xs[j.val] := by
  simp [readPow,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hx]

theorem repeatPairs_get {B : ℕ} (u : List ℕ) (hu : u.length=2^(B+1)) (j : Fin (2^(B+1)))
    (hj : j.val < (pairSums u ++ pairSums u).length) :
    (pairSums u ++ pairSums u)[j.val] =
      readPow u (nextB (B+1) false j) + readPow u (nextB (B+1) true j) := by
  have he : (2:ℕ)^(B+1) = 2*(2:ℕ)^B := by rw [pow_succ, mul_comm]
  have hp : (pairSums u).length = 2^B := by simp [pairSums_length,hu,he]
  have hj' : j.val < 2^(B+1) := j.isLt
  rw [readPow_get _ _ (by rw [hu]; exact (nextB (B+1) false j).isLt),
    readPow_get _ _ (by rw [hu]; exact (nextB (B+1) true j).isLt)]
  simp only [nextB,next,Bool.false_eq_true,ite_false,add_zero,ite_true,Fin.val_mk]
  change _ = u[(2*j.val)%2^(B+1)]+u[(2*j.val+1)%2^(B+1)]
  by_cases h : j.val < 2^B
  · rw [List.getElem_append_left (by omega),pairSums_get u j.val (by omega) (by omega) (by omega)]
    have h0 := Nat.mod_eq_of_lt (by omega : 2*j.val < 2^(B+1))
    have h1 := Nat.mod_eq_of_lt (by omega : 2*j.val+1 < 2^(B+1))
    congr 1 <;> congr 1 <;> omega
  · rw [List.getElem_append_right (by omega),pairSums_get u (j.val-(pairSums u).length) (by omega) (by omega) (by omega)]
    have h0 : (2*j.val)%2^(B+1) = 2*j.val-2^(B+1) := by
      rw [Nat.mod_eq_sub_mod (by omega : 2^(B+1) ≤ 2*j.val), Nat.mod_eq_of_lt (by omega)]
    have h1 : (2*j.val+1)%2^(B+1) = 2*j.val+1-2^(B+1) := by
      rw [Nat.mod_eq_sub_mod (by omega : 2^(B+1) ≤ 2*j.val+1), Nat.mod_eq_of_lt (by omega)]
    congr 1 <;> congr 1 <;> omega

theorem readPow_listStep {B : ℕ} (w u : List ℕ) (hw : w.length = 2^(B+1)) (hu : u.length = 2^(B+1))
    (j : Fin (2^(B+1))) :
    readPow (listStep w u) j = readPow w j *
      (readPow u (nextB (B+1) false j) + readPow u (nextB (B+1) true j)) := by
  rw [readPow_get _ _ (by rw [listStep_length w u hw hu]; exact j.isLt),
      readPow_get _ _ (by rw [hw]; exact j.isLt)]
  unfold listStep
  have h' : j.val < (pairSums u ++ pairSums u).length := by
    rw [List.length_append,pairSums_length,hu]
    have he : (2:ℕ)^(B+1) = 2*(2:ℕ)^B := by rw [pow_succ,mul_comm]
    have hj := j.isLt
    omega
  rw [List.getElem_zipWith,repeatPairs_get _ hu j h']

open Finset MeasureTheory

def listSchedule (B : ℕ) (w : List (List ℕ)) : List ℕ :=
  w.foldr listStep (List.replicate (2^(B+1)) 1)

theorem listSchedule_length {B : ℕ} {ws : List (List ℕ)} (h : ∀ w ∈ ws, w.length=2^(B+1)) :
    (listSchedule B ws).length=2^(B+1) := by
  induction ws with
  | nil => simp [listSchedule]
  | cons w ws ih =>
    exact listStep_length _ _ (h _ (List.mem_cons_self ..))
      (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)))

theorem listSchedule_cast {B : ℕ} {ws : List (List ℕ)} (h : ∀ w ∈ ws, w.length=2^(B+1))
    {d : ℝ} (hd : d ≠ 0) (j : Fin (2^(B+1))) :
    schedule (nextB (B+1) false) (nextB (B+1) true)
      (ws.map (fun w k => (readPow w k:ℝ)/d)) (fun _ => 1) j =
      (readPow (listSchedule B ws) j:ℝ) / d^ws.length := by
  induction ws generalizing j with
  | nil =>
    rw [List.map_nil,schedule,List.length_nil,pow_zero,div_one]
    have hj : j.val < (List.replicate (2^(B+1)) (1:ℕ)).length := by simpa only [List.length_replicate] using j.isLt
    change 1 = (readPow (List.replicate (2^(B+1)) 1) j:ℝ)
    rw [readPow_get _ _ hj,List.getElem_replicate,Nat.cast_one]
  | cons w ws ih =>
    have h1 : w.length=2^(B+1) := h _ (List.mem_cons_self ..)
    have h2 : ∀ u ∈ ws, u.length=2^(B+1) := fun u hu => h u (List.mem_cons_of_mem _ hu)
    simp only [List.map_cons,schedule,step,List.length_cons,listSchedule,List.foldr_cons]
    erw [ih h2 (nextB (B+1) false j),ih h2 (nextB (B+1) true j)]
    rw [show ws.foldr listStep (List.replicate (2^(B+1)) 1) = listSchedule B ws from rfl]
    rw [readPow_listStep _ _ h1 (listSchedule_length h2)]
    push_cast
    rw [pow_succ]
    field_simp [hd]

theorem readPow_sum {B : ℕ} (u : List ℕ) (hu : u.length=2^(B+1)) :
    (∑ j : Fin (2^(B+1)), readPow u j) = u.sum := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simpa using hu.symm
  · intro i h₁ h₂
    rw [List.getElem_ofFn,readPow_get _ _ h₂]

theorem listTransfer_bound {B : ℕ} {gs : List (ℝ → ℝ)} {ws : List (List ℕ)} {U d : ℕ}
    (hd : 0 < d) (hLen : ∀ w ∈ ws, w.length=2^(B+1))
    (hg : List.Forall₂ (fun (g:ℝ → ℝ) (u:List ℕ) =>
        Continuous g ∧ Function.Periodic g 1 ∧ (∀ x, 0 ≤ g x) ∧
        ∀ (j : Fin (2^(B+1))) (x : ℝ), ((j.val:ℝ)/(2:ℝ)^(B+1)) ≤ x →
          x ≤ ((j.val:ℝ)+1)/2^(B+1) → g x ≤ 2*((readPow u j:ℝ)/d)) gs ws)
    (hU : (listSchedule B ws).sum ≤ U * d^ws.length * 2^(B+1)) :
    ∫ x in (0:ℝ)..1, orbitProduct gs x ≤ U := by
  have hv : List.Forall₂ (fun (g:ℝ → ℝ) (w:Fin (2^(B+1)) → ℝ) =>
      Continuous g ∧ Function.Periodic g 1 ∧ (∀ x, 0 ≤ g x) ∧ (∀ j, 0 ≤ w j) ∧
        ∀ (j : Fin (2^(B+1))) (x : ℝ), (j.val:ℝ)/2^(B+1) ≤ x →
          x ≤ ((j.val:ℝ)+1)/2^(B+1) → g x ≤ 2*w j)
      gs (ws.map (fun u j => (readPow u j:ℝ)/d)) := by
    clear hU hLen
    induction hg with
    | nil => exact List.Forall₂.nil
    | cons h _ ih =>
      refine List.Forall₂.cons ⟨h.1,h.2.1,h.2.2.1,fun j => by positivity,?_⟩ ?_
      · exact h.2.2.2
      · exact ih
  refine (orbitIntegral_le hv).trans ?_
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  simp_rw [listSchedule_cast hLen hdR.ne']
  rw [← Finset.sum_div,← Nat.cast_sum,readPow_sum _ (listSchedule_length hLen),div_div]
  refine (div_le_iff₀ (by positivity)).2 ?_
  have hReal : ((listSchedule B ws).sum:ℝ) ≤ (U:ℝ)*(d:ℝ)^ws.length * 2^(B+1) := by exact_mod_cast hU
  simpa only [Nat.cast_pow,Nat.cast_ofNat,mul_assoc] using hReal

end GBLinnikGateFree


