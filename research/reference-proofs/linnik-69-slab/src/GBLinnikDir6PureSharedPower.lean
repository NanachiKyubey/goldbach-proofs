import GBLinnikDir6Rounded

namespace GBLinnikDir6

/-- Pure numerical unfolding of the shared-weight power; avoids importing Mathlib
during integer checkpoint verification. The use in `shared_pair_moment` is definitional. -/
def pureSharedPower (m : Nat) (w : List Nat) : List Nat :=
  w.map (fun a => up (2^(m-1)*a^((m-1)+1)) (scale^(m-1)))

end GBLinnikDir6
