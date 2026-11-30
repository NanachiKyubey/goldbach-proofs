import Init

namespace GBLinnikPlainDiff

def restoreInt (heads tail : List Int) : List Int :=
  heads.foldr (fun a v => v.scanl (·+·) a) tail

def restoreNat (rows : List (List Int × List Int)) : List Nat :=
  rows.flatMap (fun s => (restoreInt s.1 s.2).map Int.toNat)

end GBLinnikPlainDiff
