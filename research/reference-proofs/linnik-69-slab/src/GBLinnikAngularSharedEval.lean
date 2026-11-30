import GBLinnikAngularSharedGrid
import GBLinnikAngularSharedTableData
open Finset
namespace GBLinnikAngularSharedGrid
open GBLinnikAngularFiniteRadii

def gridXYFast (K q a : ℕ) : ℤ × ℤ :=
  ((Finset.range K).sum fun i =>
      (w3 K (i+1):ℤ) * (table[bin q ((a*2^(i+1))%q)]!).1,
   (Finset.range K).sum fun i =>
      (w3 K (i+1):ℤ) * (table[bin q ((a*2^(i+1))%q)]!).2)

def rawGridR (v : ℤ × ℤ) (K c : ℕ) : ℕ := rawR v K 0 c + 100*denom K

def rawGridEnv (K d q a : ℕ) : ℕ :=
  let v := gridXYFast K q a
  let R := rawGridR v K 0
  let Z := rawGridR v K 1
  1000000*rawA K d R Z rawδ + 123000*rawA K d R Z (2*rawδ) +
    1730*rawA K d R Z (3*rawδ) + 162*(denA K)^12

def charge (K d q : ℕ) : ℚ :=
  ((∑ a ∈ aSet q, rawGridEnv K d q a : ℕ):ℚ) /
    (1000000*(denA K:ℚ)^12*(q.totient:ℚ)^2)

end GBLinnikAngularSharedGrid
