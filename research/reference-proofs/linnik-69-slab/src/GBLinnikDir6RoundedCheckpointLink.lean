import GBLinnikDir6RoundedCheckpoint
import GBLinnikDir6RoundedRangeLink

namespace GBLinnikDir6
open GBLinnikGateFree

abbrev dominated := List.Forall₂ (fun a b : ℕ => a≤b)

private theorem lpairs {u v : List ℕ} (h : dominated u v) : dominated (pairs u) (pairs v) := by
  cases h with
  | nil => exact .nil
  | cons h h' =>
    cases h' with
    | nil => exact .nil
    | cons h' h0 => exact .cons (Nat.add_le_add h h') (lpairs h0)

private theorem relAppend {a b c d : List ℕ}
    (h₁ : dominated a b) (h₂ : dominated c d) : dominated (a++c) (b++d) := by
  induction h₁ with
  | nil => exact h₂
  | cons h _ ih => exact .cons h ih

private theorem lzip (w : List ℕ) {u v : List ℕ} (h : dominated u v) :
    dominated (List.zipWith (fun a b => up (a*b) scale) w u)
      (List.zipWith (fun a b => up (a*b) scale) w v) := by
  induction w generalizing u v with
  | nil => exact .nil
  | cons w ws ih =>
    cases h with
    | nil => exact .nil
    | cons hh hT =>
      exact .cons (Nat.div_le_div_right (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ hh) _)) (ih hT)

theorem roundedStep_mono (w : List ℕ) {u v : List ℕ} (h : dominated u v) :
    dominated (roundedStep w u) (roundedStep w v) :=
  lzip w (relAppend (lpairs h) (lpairs h))

theorem body_mono (w : List ℕ) {u v : List ℕ} (h : dominated u v) (n : ℕ) :
    dominated (body w u n) (body w v n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact roundedStep_mono _ ih

private theorem dom_trans {a b c : List ℕ} (h₁ : dominated a b) (h₂ : dominated b c) :
    dominated a c := by
  induction h₁ generalizing c with
  | nil => cases h₂; exact .nil
  | cons h _ ih =>
    cases h₂ with
    | cons h' ht => exact .cons (h.trans h') (ih ht)

theorem dom_of_check {a b : List ℕ} (h : vecCheck a b=true) : dominated a b := by
  unfold vecCheck at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hLen,hZ⟩ := h
  induction a generalizing b with
  | nil => cases b <;> simp_all [List.Forall₂.nil]
  | cons a as ih =>
    cases b with
    | nil => simp at hLen
    | cons b bs =>
      simp only [List.zipWith_cons_cons,List.all_cons,Function.id_def,Bool.and_eq_true,
        decide_eq_true_eq] at hZ
      exact .cons hZ.1 (ih (Nat.succ.inj hLen) hZ.2)

private theorem body_add' (w u : List ℕ) (n start : ℕ) :
    body w (body w u start) n=body w u (start+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change roundedStep w (body w (body w u start) n) = roundedStep w (body w u (start+n))
    rw [ih]

theorem checkpoint_push {w u a b : List ℕ} {start len : ℕ}
    (h : dominated (body w u start) a)
    (hC : stepCheck w a b len=true) :
    dominated (body w u (start+len)) b := by
  rw [←body_add']
  exact dom_trans (body_mono _ h len) (dom_of_check hC)

private theorem dom_sum {a b : List ℕ} (h : dominated a b) : a.sum≤b.sum := by
  induction h with
  | nil => exact le_rfl
  | cons h _ ih => exact Nat.add_le_add h ih

private theorem trace_get' (w1 w2 w u : List ℕ) {count n : ℕ} (hn : n<count) :
    (traceRows w1 w2 w count u)[n]? = some (finish w1 w2 (body w u n)) := by
  induction count generalizing u n with
  | zero => omega
  | succ count ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [show (traceRows w1 w2 w (count+1) u)[n+1]? =
        (traceRows w1 w2 w count (roundedStep w u))[n]? from rfl]
      rw [ih _ (by omega)]
      congr 2
      simpa only [Nat.add_comm 1 n,body] using body_add' w u n 1

theorem window_sound {B start : ℕ} {w1 w2 w3 u caps : List ℕ}
    (hDom : dominated (body w3 (startState B w1 w2) start) u)
    (hCheck : windowCheck B w1 w2 w3 u caps=true) (i : ℕ) (hi : i<caps.length) :
    (roundedSchedule B (weights (start+i) w1 w2 w3)).sum≤caps[i]*scale*2^(B+1) := by
  have hm : finish w1 w2 (body w3 u i)≤caps[i]*scale*2^(B+1) := by
    let f := fun raw cap : ℕ => decide (raw ≤ cap*scale*2^(B+1))
    let zs := (traceRows w1 w2 w3 caps.length u).zipWith f caps
    have hh : zs[i]? = some (f (finish w1 w2 (body w3 u i)) caps[i]) := by
      dsimp only [zs]
      rw [List.getElem?_zipWith,trace_get' _ _ _ _ hi,List.getElem?_eq_getElem hi]
    exact of_decide_eq_true (List.all_eq_true.mp hCheck _ (List.mem_of_getElem? hh))
  rw [raw_sum_finish,←body_add']
  exact (dom_sum (roundedStep_mono _ (roundedStep_mono _ (body_mono _ hDom i)))).trans hm

end GBLinnikDir6
#print axioms GBLinnikDir6.window_sound
