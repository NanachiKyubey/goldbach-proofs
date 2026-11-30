import GBLinnikPureDir7PowerCap

open GBLinnikTransfer GBLinnikPureDir7
namespace GBLinnikGateFree

def roundList (d : ℕ) (w u : List ℕ) : List ℕ :=
  (listStep w u).map (fun n => FP.ceilDiv n d)

def roundSchedule (B d : ℕ) (ws : List (List ℕ)) : List ℕ :=
  ws.foldr (roundList d) (List.replicate (2^(B+1)) d)

theorem roundList_length {B : ℕ} (d : ℕ) (w u : List ℕ)
    (hw : w.length=2^(B+1)) (hu : u.length=2^(B+1)) :
    (roundList d w u).length = 2^(B+1) := by
  rw [roundList,List.length_map,listStep_length w u hw hu]

theorem roundSchedule_length {B d : ℕ} {ws : List (List ℕ)}
    (h : ∀ w ∈ ws, w.length=2^(B+1)) :
    (roundSchedule B d ws).length=2^(B+1) := by
  induction ws with
  | nil => simp [roundSchedule]
  | cons w ws ih =>
    exact roundList_length d _ _ (h _ (List.mem_cons_self ..))
      (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

theorem step_read_round {B d : ℕ} (hd : 0<d) {w u : List ℕ}
    (hw : w.length=2^(B+1)) (hu : u.length=2^(B+1)) (j : Fin (2^(B+1))) :
    step (nextB (B+1) false) (nextB (B+1) true) (fun i => (readPow w i:ℝ)/d)
      (fun i => (readPow u i:ℝ)/d) j ≤ (readPow (roundList d w u) j:ℝ)/d := by
  let v := listStep w u
  have hv : v.length=2^(B+1) := listStep_length w u hw hu
  have he : readPow (roundList d w u) j = FP.ceilDiv (readPow v j) d := readPow_map _ _ _ hv
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have h := FP.div_le_ceilDiv (readPow v j) d hd
  rw [he]
  refine le_trans ?_ (div_le_div_of_nonneg_right h hd'.le)
  change step (nextB (B+1) false) (nextB (B+1) true) (fun i => (readPow w i:ℝ)/d)
    (fun i => (readPow u i:ℝ)/d) j ≤ ((readPow (listStep w u) j:ℝ)/d)/d
  rw [readPow_listStep w u hw hu j]
  simp only [step,Nat.cast_mul,Nat.cast_add]
  exact le_of_eq (by ring)

theorem roundSchedule_sound {B d : ℕ} (hd : 0<d) {ws : List (List ℕ)}
    (h : ∀ w ∈ ws, w.length=2^(B+1)) (j : Fin (2^(B+1))) :
    schedule (nextB (B+1) false) (nextB (B+1) true)
      (ws.map (fun w k => (readPow w k:ℝ)/d)) (fun _ => 1) j ≤
      (readPow (roundSchedule B d ws) j:ℝ)/d := by
  induction ws generalizing j with
  | nil =>
    simp only [List.map_nil,schedule,roundSchedule,List.foldr_nil]
    have hj : j.val < (List.replicate (2^(B+1)) d).length := by simpa only [List.length_replicate] using j.isLt
    rw [readPow_get _ _ hj,List.getElem_replicate,div_self (by exact_mod_cast hd.ne')]
  | cons w ws ih =>
    have h1 : w.length=2^(B+1) := h _ (List.mem_cons_self ..)
    have h2 : ∀ u ∈ ws, u.length=2^(B+1) := fun u hu => h u (List.mem_cons_of_mem _ hu)
    simp only [List.map_cons,schedule]
    change step (nextB (B+1) false) (nextB (B+1) true) (fun i => (readPow w i:ℝ)/d)
      (schedule (nextB (B+1) false) (nextB (B+1) true) (ws.map (fun u i => (readPow u i:ℝ)/d)) (fun _ => 1)) j ≤
      (readPow (roundList d w (roundSchedule B d ws)) j:ℝ)/d
    refine (step_mono _ _ _ _ _ (fun _ => by positivity) (ih h2) j).trans ?_
    exact step_read_round hd h1 (roundSchedule_length h2) j

end GBLinnikGateFree
#print axioms GBLinnikGateFree.roundSchedule_sound
