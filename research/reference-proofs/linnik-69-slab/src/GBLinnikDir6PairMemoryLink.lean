import GBLinnikDir6PairMemory
import GBLinnikDir6RoundedCheckpointLink

namespace GBLinnikDir6
open GBLinnikGateFree

private theorem fuse_eq (w a : List ℕ) :
    pairedFuse w a = pairs (List.zipWith (fun u x => up (u*x) scale) w a) := by
  match w,a with
  | [], _ => rfl
  | [_], [] => rfl
  | [_], _::_ => rfl
  | _::_::_, [] => rfl
  | _::_::_, [_] => rfl
  | w::w'::ws,a::a'::as =>
    simp only [pairedFuse,List.zipWith_cons_cons,pairs,fuse_eq ws as]

theorem pairedAdvance_eq (w u : List ℕ) :
    pairedAdvance w (pairs u) = pairs (roundedStep w u) := by
  unfold pairedAdvance roundedStep
  exact fuse_eq _ _

theorem pairedBody_eq (w u : List ℕ) (n : ℕ) :
    pairedBody w (pairs u) n = pairs (body w u n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pairedBody,body,ih,pairedAdvance_eq]

theorem pairedLength (u : List ℕ) : (pairs u).length=u.length/2 := by
  match u with
  | [] => rfl
  | [_] => simp [pairs]
  | a::b::us =>
    simp only [pairs,List.length_cons,pairedLength us]
    omega

theorem rounded_length {B : ℕ} (w u : List ℕ) (hW : w.length=2^(B+1)) (hU : u.length=2^(B+1)) :
    (roundedStep w u).length=2^(B+1) := by
  unfold roundedStep
  simp only [List.length_zipWith,List.length_append,pairedLength,hW,hU]
  rw [pow_succ]
  omega

theorem sum_pairs_even (u : List ℕ) (h : u.length%2=0) : (pairs u).sum=u.sum := by
  match u with
  | [] => rfl
  | [_] => simp at h
  | a::b::us =>
    have hU : us.length % 2 = 0 := by simp only [List.length_cons] at h; omega
    simp only [pairs,List.sum_cons,sum_pairs_even us hU]
    omega

private theorem replicate_pairs (n c : ℕ) :
    pairs (List.replicate (2*n) c) = List.replicate n (2*c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : 2*(n+1)=Nat.succ (Nat.succ (2*n)) := by omega
    rw [h,List.replicate_succ,List.replicate_succ,pairs,ih,List.replicate_succ,two_mul]

theorem pairedStart_eq (B : ℕ) (w1 w2 : List ℕ) :
    pairedStart B w1 w2 = pairs (startState B w1 w2) := by
  unfold pairedStart startState
  rw [show List.replicate (2^B) (2*scale) = pairs (List.replicate (2^(B+1)) scale) by
    rw [pow_succ,mul_comm ((2:ℕ)^B),replicate_pairs]]
  rw [pairedAdvance_eq,pairedAdvance_eq]

theorem paired_schedule_sum {B n : ℕ} {w1 w2 w3 : List ℕ}
    (h1 : w1.length=2^(B+1)) (h2 : w2.length=2^(B+1)) (h3 : w3.length=2^(B+1)) :
    pairedFinish w1 w2 (pairedBody w3 (pairedStart B w1 w2) n) =
    (roundedSchedule B (weights n w1 w2 w3)).sum := by
  rw [raw_sum_finish,pairedStart_eq,pairedBody_eq]
  unfold pairedFinish finish
  rw [pairedAdvance_eq,pairedAdvance_eq]
  have hs : (startState B w1 w2).length=2^(B+1) := by
    unfold startState
    exact rounded_length w2 _ h2 (rounded_length w1 _ h1 (List.length_replicate ..))
  have hb : (body w3 (startState B w1 w2) n).length=2^(B+1) := by
    induction n with
    | zero => exact hs
    | succ n ih => exact rounded_length w3 _ h3 ih
  apply sum_pairs_even
  rw [rounded_length w1 _ h1 (rounded_length w2 _ h2 hb),pow_succ]
  omega

end GBLinnikDir6
#print axioms GBLinnikDir6.paired_schedule_sum
