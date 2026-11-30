import GBLinnikAngularExactRetainedCorePureTables
namespace GBLinnikAngularExactRetainedCorePure

def recipeCoeff (K q : Nat) : List (Nat×Nat) :=
  ((List.range q).map fun b => (b, coeff K q b)).filter (fun e => e.2 != 0)

def recipeRad (tab : Array (Int×Int)) (K q : Nat) (L : List (Nat×Nat)) : List (Nat×Nat) :=
  (List.range q).map fun a =>
    if Nat.gcd q a = 1 then
      let v := xy tab q a L
      (Nat.sqrt (sq v K 0)+1, Nat.sqrt (sq v K 1)+1)
    else (0,0)

end GBLinnikAngularExactRetainedCorePure

namespace GBLinnikAngularExactRetainedCorePure

def recipeMods : List Nat := [3,5,7,11,13,15,17,19,21,23,29,31]

def recipeTab : Nat → Array (Int×Int)
  | 3 => tab3 | 5 => tab5 | 7 => tab7 | 11 => tab11 | 13 => tab13
  | 15 => tab15 | 17 => tab17 | 19 => tab19 | 21 => tab21 | 23 => tab23
  | 29 => tab29 | 31 => tab31 | _ => #[]

def recipePhi : Nat → Nat
  | 3 => 2 | 5 => 4 | 7 => 6 | 11 => 10 | 13 => 12
  | 15 => 8 | 17 => 16 | 19 => 18 | 21 => 12 | 23 => 22
  | 29 => 28 | 31 => 30 | _ => 0

def recipeNum (K d q : Nat) : Nat :=
  let C := recipeCoeff K q
  ((List.range q).map fun a =>
    if Nat.gcd q a = 1 then
      let v := xy (recipeTab q) q a C
      raw K d q (Nat.sqrt (sq v K 0)+1, Nat.sqrt (sq v K 1)+1)
    else 0).sum

def ceilingRatio (a b : Nat) : Nat :=
  if a % b = 0 then a/b else a/b+1

theorem ceilingRatio_mul (a b : Nat) (h : 0 < b) : a ≤ ceilingRatio a b * b := by
  unfold ceilingRatio
  have he := Nat.div_add_mod a b
  by_cases hz : a%b=0
  · simp only [if_pos hz]
    rw [hz,Nat.add_zero,Nat.mul_comm] at he
    exact Nat.le_of_eq he.symm
  · simp only [if_neg hz,Nat.add_mul,Nat.one_mul]
    rw [Nat.mul_comm b] at he
    calc
      a = a/b*b+a%b := he.symm
      _ ≤ a/b*b+b := Nat.add_le_add_left (Nat.le_of_lt (Nat.mod_lt a h)) (a/b*b)

def recipeCap (K d q : Nat) : Nat :=
  ceilingRatio (recipeNum K d q * 10^12) (den K (recipePhi q))

def recipeTotal (K d : Nat) : Nat :=
  (recipeMods.map (recipeCap K d)).sum

def recipeCheck (K d cap : Nat) : Prop :=
  (recipeMods.all (fun q => coeffOk K q (recipeCoeff K q)))=true ∧ recipeTotal K d ≤ cap

instance (K d cap : Nat) : Decidable (recipeCheck K d cap) := by
  unfold recipeCheck
  infer_instance

end GBLinnikAngularExactRetainedCorePure
