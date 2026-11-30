import GBLinnikPairKernel
namespace GBLinnikPairKernel
theorem body_add (w u : List Nat) (a b : Nat) :
    body w u (a+b) = body w (body w u a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg (advance w) ih
end GBLinnikPairKernel
