import GBLinnikDir6RoundedRange

namespace GBLinnikDir6
def w2 (xs : List Nat) := xs.map (fun w => up (2*w*w) scale)
def w3 (xs : List Nat) := xs.map (fun w => up (4*w^3) (scale^2))
end GBLinnikDir6
