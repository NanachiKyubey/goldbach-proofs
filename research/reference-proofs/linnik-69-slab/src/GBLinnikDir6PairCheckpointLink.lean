import GBLinnikDir6PairMemoryLink

namespace GBLinnikDir6
open GBLinnikGateFree

private theorem dom_zip {a b c d : List ℕ} (h₁ : dominated a b) (h₂ : dominated c d) :
    dominated (a++c) (b++d) := by
  induction h₁ with
  | nil => exact h₂
  | cons h _ ih => exact .cons h ih

private theorem fuse_mono (w : List ℕ) {u v : List ℕ} (h : dominated u v) :
    dominated (pairedFuse w u) (pairedFuse w v) := by
  match w with
  | [] => exact .nil
  | [_] => exact .nil
  | a::b::ws =>
    cases h with
    | nil => exact .nil
    | cons h₁ h =>
      cases h with
      | nil => exact .nil
      | cons h₂ h =>
        have hup (x : ℕ) {m n : ℕ} (h : m≤n) : up (x*m) scale ≤ up (x*n) scale :=
          Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)
        exact .cons (Nat.add_le_add (hup a h₁) (hup b h₂)) (fuse_mono ws h)

theorem pairedAdvance_mono (w : List ℕ) {u v : List ℕ} (h : dominated u v) :
    dominated (pairedAdvance w u) (pairedAdvance w v) :=
  fuse_mono w (dom_zip h h)

theorem pairedBody_mono (w : List ℕ) {u v : List ℕ} (h : dominated u v) (n : ℕ) :
    dominated (pairedBody w u n) (pairedBody w v n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact pairedAdvance_mono _ ih

private theorem dom_trans' {a b c : List ℕ} (ha : dominated a b) (hb : dominated b c) :
    dominated a c := by
  induction ha generalizing c with
  | nil => cases hb; exact .nil
  | cons h _ ih => cases hb with | cons g ht => exact .cons (h.trans g) (ih ht)

private theorem sum_dom {a b : List ℕ} (h : dominated a b) : a.sum≤b.sum := by
  induction h with
  | nil => exact le_rfl
  | cons h _ ih => exact Nat.add_le_add h ih

private theorem pairedBody_add (w u : List ℕ) (n start : ℕ) :
    pairedBody w (pairedBody w u start) n=pairedBody w u (start+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change pairedAdvance w (pairedBody w (pairedBody w u start) n) = pairedAdvance w (pairedBody w u (start+n))
    rw [ih]

theorem paired_checkpoint_push {w u a b : List ℕ} {start len : ℕ}
    (h : dominated (pairedBody w u start) a)
    (hc : vecCheck (pairedBody w a len) b=true) :
    dominated (pairedBody w u (start+len)) b := by
  rw [←pairedBody_add]
  exact dom_trans' (pairedBody_mono _ h _) (dom_of_check hc)

theorem paired_window {B start n U : ℕ} {w1 w2 w3 u : List ℕ}
    (h1 : w1.length=2^(B+1)) (h2 : w2.length=2^(B+1)) (h3 : w3.length=2^(B+1))
    (hDom : dominated (pairedBody w3 (pairedStart B w1 w2) start) u)
    (hU : pairedFinish w1 w2 (pairedBody w3 u n) ≤ U*scale*2^(B+1)) :
    (roundedSchedule B (weights (start+n) w1 w2 w3)).sum ≤ U*scale*2^(B+1) := by
  rw [←paired_schedule_sum h1 h2 h3,←pairedBody_add]
  exact (sum_dom (pairedAdvance_mono _ (pairedAdvance_mono _ (pairedBody_mono _ hDom n)))).trans hU

end GBLinnikDir6
#print axioms GBLinnikDir6.paired_window
