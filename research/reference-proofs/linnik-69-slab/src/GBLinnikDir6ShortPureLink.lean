import GBLinnikDir6ShortLite
import GBLinnikDir6ShortPure
import GBLinnikDir6PureSharedPowerLink
import GBLinnikDir6RoundedCheckpointLink

namespace GBLinnikDir6ShortCore
set_option maxRecDepth 100000
set_option maxHeartbeats 800000
open GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
open GBLinnikDir6 (dom_of_check)
open GBLinnikDir6.ShortPure (State)

def into (u : State) : Fast := ⟨dupPair u.half,u.left,u.right⟩

theorem pure_dup_eq (x : List ℕ) : GBLinnikDir6.ShortPure.dup x=dupPair x := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [GBLinnikDir6.ShortPure.dup,dupPair,ih]

theorem pure_weighted_eq (a d : ℕ) (e : List ℕ) :
    GBLinnikDir6.ShortPure.weighted a d e=weighted a d e := rfl

theorem pure_parent_eq (H d : ℕ) (w : List ℕ) (u : State) (e₀ e₁ : List ℕ) :
    GBLinnikDir6.ShortPure.parent H d w u e₀ e₁=weightedMain H d w (into u) e₀ e₁ := by
  unfold GBLinnikDir6.ShortPure.parent weightedMain
  simp only [pure_dup_eq,into,GBLinnikDir6.up,ceilDiv]

theorem pure_step (H R d K s : ℕ) (w : List ℕ) (u : State) :
    into (GBLinnikDir6.ShortPure.step H R d K s w u) = stageLite H R d K s w (into u) := by
  simp only [GBLinnikDir6.ShortPure.step,pure_parent_eq,pure_weighted_eq,stageLite,into,forwardPairs]
  rfl

theorem pure_run (H R d K s : ℕ) (rs : List (List ℕ)) (u : State) :
    into (GBLinnikDir6.ShortPure.run H R d K s rs u)=forwardLite H R d K s rs (into u) := by
  induction rs generalizing s u with
  | nil => rfl
  | cons w ws ih =>
    simp only [GBLinnikDir6.ShortPure.run,forwardLite,ih,pure_step]

theorem pure_start (M : ℕ) :
    into (GBLinnikDir6.ShortPure.start M)=rootMass M := by
  have h (n z : ℕ) : dupPair (List.replicate n z)=List.replicate (2*n) z := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [List.replicate_succ,dupPair,ih]
      rw [show 2*(n+1)=2*n+1+1 by omega]
      rfl
  simp only [GBLinnikDir6.ShortPure.start,GBLinnikDir6.ShortPure.root,into,rootMass,uniformMass,h]

theorem pure_ff (M K s : ℕ) (rs : List (List ℕ)) (u : State) :
    into (GBLinnikDir6.ShortPure.ff M K s rs u)=ffL M K s rs (into u) :=
  pure_run _ _ _ _ _ _ _

private theorem dup_dom {u v : List ℕ} (h : List.Forall₂ (fun a b : ℕ => a≤b) u v) :
    List.Forall₂ (fun a b : ℕ => a≤b) (dupPair u) (dupPair v) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h (.cons h ih)

theorem pure_checked {u v : State} (h : GBLinnikDir6.ShortPure.ck u v=true) :
    (into u).dom (into v) := by
  simp only [GBLinnikDir6.ShortPure.ck,Bool.and_eq_true] at h
  exact ⟨dup_dom (dom_of_check h.1),dom_of_check h.2.1,dom_of_check h.2.2⟩

theorem pure_shaped {M : ℕ} {u : State}
    (hh : u.half.length=2048) (hl : u.left.length=M-12+1+1)
    (hr : u.right.length=M-12+1+1) : Fast.shaped 4096 (M-12+1) (into u) :=
  ⟨by simp [into,dupPair_length,hh],hl,hr⟩

theorem pure_w2 (w : List ℕ) : GBLinnikDir6.ShortPure.w2 w=w2 w := by
  rw [GBLinnikDir6.ShortPure.w2,GBLinnikDir6.pureSharedPower_eq]
  rfl
theorem pure_w3 (w : List ℕ) : GBLinnikDir6.ShortPure.w3 w=w3 w := by
  rw [GBLinnikDir6.ShortPure.w3,GBLinnikDir6.pureSharedPower_eq]
  rfl
theorem pure_pref (n : ℕ) (w : List ℕ) :
    GBLinnikDir6.ShortPure.prefRows n w=prefixRows n w := by
  simp only [GBLinnikDir6.ShortPure.prefRows,prefixRows,pure_w2,pure_w3]
theorem pure_more (n : ℕ) (w : List ℕ) :
    GBLinnikDir6.ShortPure.coreRows n w=moreRows n w := by simp [GBLinnikDir6.ShortPure.coreRows,moreRows,pure_w3]
theorem pure_tail (L0 L : ℕ) (w : List ℕ) :
    GBLinnikDir6.ShortPure.tailRows L0 L w=endRows L0 L w := by
  simp [GBLinnikDir6.ShortPure.tailRows,endRows,pure_w2,pure_w3]

theorem ps_pure_start {M K n : ℕ} {w : List ℕ} {u : State} (hw : w.length=4096)
    (h : GBLinnikDir6.ShortPure.ck (GBLinnikDir6.ShortPure.ff M K 1
      (GBLinnikDir6.ShortPure.prefRows n w) (GBLinnikDir6.ShortPure.start M)) u=true) :
    (ps M K n w).dom (into u) := by
  have h0 := pure_checked h
  rw [pure_ff,pure_pref,pure_start,ffL_eq (len_pref hw) (show Fast.shaped 4096 (M-12+1) (rootMass M) from
    uniformMass_shape _ _ _), ffD_eq (len_pref hw) (show Fast.shaped 4096 (M-12+1) (rootMass M) from
    uniformMass_shape _ _ _)] at h0
  exact h0

theorem ps_pure_push {M K n m : ℕ} {w : List ℕ} {u v : State}
    (hw : w.length=4096) (hu : Fast.shaped 4096 (M-12+1) (into u))
    (h0 : (ps M K n w).dom (into u))
    (h1 : GBLinnikDir6.ShortPure.ck (GBLinnikDir6.ShortPure.ff M K (3+n)
        (GBLinnikDir6.ShortPure.coreRows m w) u) v=true) :
    (ps M K (n+m) w).dom (into v) := by
  have h : Fast.shaped 4096 (M-12+1) (ps M K n w) :=
    shape_push (len_pref hw) (uniformMass_shape _ _ _)
  have hr : ∀ x∈moreRows m w,x.length=4096 := len_more hw
  have hc := pure_checked h1
  rw [pure_ff,pure_more,ffL_eq hr hu,ffD_eq hr hu] at hc
  unfold ps
  rw [prefixRows_append,ff_app,prefixRows_length,show 1+(2+n)=3+n by omega]
  exact Fast.dom_trans (forwardFast_mono hr h hu h0) hc

theorem pure_small {L0 L M K : ℕ} {w : List ℕ} {u : State}
    (hw : w.length=4096) (hu : Fast.shaped 4096 (M-12+1) (into u)) :
    GBLinnikDir6.ShortPure.small L0 L M K w u=smallD L0 L M K w (into u) := by
  let r := GBLinnikDir6.ShortPure.ff M K (L0-1) (GBLinnikDir6.ShortPure.tailRows L0 L w) u
  let wt := GBLinnikDir6.ShortPure.term w
  have he : into r=ffD M K (L0-1) (endRows L0 L w) (into u) := by
    rw [show r=_ from rfl,pure_ff,pure_tail,ffL_eq (len_end hw) hu]
  have hshape : Fast.shaped 4096 (M-12+1) (into r) := by
    rw [he,ffD_eq (len_end hw) hu]
    exact shape_push (len_end hw) hu
  have ht {e : List ℕ} (ha : e.length=M-12+1+1) : e.take (M-12+1+1)=e := by rw [←ha,List.take_length]
  change (GBLinnikDir6.ShortPure.parent 2048 1 wt r
    (GBLinnikDir6.ShortPure.weighted (wt.getD 0 0) 1 r.left)
    (GBLinnikDir6.ShortPure.weighted (wt.getD (2*2048-1) 0) 1 r.right)).sum = _
  unfold smallD
  rw [pure_parent_eq,pure_weighted_eq,pure_weighted_eq,←he]
  simp only [weightedMain,weighted,directTable,directSpend,ht hshape.2.1,ht hshape.2.2]
  rfl

end GBLinnikDir6ShortCore
#print axioms GBLinnikDir6ShortCore.pure_small
