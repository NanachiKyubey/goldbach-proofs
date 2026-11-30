
import GBLinnikPairKernel
import GBLinnikDir6HighPairMoment
import GBLinnikDir6HighNumerics
import GBLinnikDir6RoundedCheckpoint

namespace GBLinnikPairKernel
open GBLinnikDir6

theorem w2_eq (x : List Nat) : w2 x = GBLinnikDir6.w2 x := rfl
theorem w3_eq (x : List Nat) : w3 x = GBLinnikDir6.w3 x := rfl
theorem fuse_eq (w u : List Nat) : fuse w u = pairedFuse w u := by
  match w,u with
  | a::b::ws, x::y::us =>
      simp only [fuse,pairedFuse,fuse_eq ws us] <;> rfl
  | [], _ => rfl
  | [_], _ => rfl
  | _::_::_, [] => rfl
  | _::_::_, [_] => rfl
termination_by w.length
decreasing_by simp_wf <;> omega

theorem advance_eq (w u : List Nat) : advance w u = pairedAdvance w u :=
  fuse_eq w (u++u)

theorem body_eq (w u : List Nat) (n : Nat) : body w u n = pairedBody w u n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [body,pairedBody,advance_eq,ih]

theorem start_eq (B : Nat) (a b : List Nat) : start B a b = pairedStart B a b := by
  simp only [start,pairedStart,advance_eq] <;> rfl

theorem finish_eq (a b u : List Nat) : finish a b u = pairedFinish a b u := by
  simp only [finish,pairedFinish,advance_eq]

theorem scan_eq (a b c : List Nat) (n : Nat) (u : List Nat) :
    scan a b c n u = pairedScan a b c n u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => simp only [scan,pairedScan,finish_eq,advance_eq,ih]

theorem check_eq (B : Nat) (a b c u caps : List Nat) : check B a b c u caps = pairedCheck B a b c u caps := by
  simp only [check,pairedCheck,scan_eq] <;> rfl

theorem vec_eq (u v : List Nat) : vec u v = vecCheck u v := rfl
end GBLinnikPairKernel
