import GBLinnikMajorAnalyticCompactPrimorialB1Parts
import GBLinnikMajorAnalyticCompactPrimorialB0

open Finset Nat
namespace GBLinnikMajorAnalyticCompactGeometryPull


theorem prime_split {a b : ℕ} (h : a≤b) :
    (∏ p∈Nat.primesLE b,p) = (∏ p∈Nat.primesLE a,p)*primeBlock a b := by
  have hEq : ((Nat.primesLE b).filter (·≤a))=Nat.primesLE a := by
    ext p
    simp only [mem_filter,Nat.mem_primesLE]
    grind
  have hEq' : ((Nat.primesLE b).filter (fun p => ¬p≤a))=(Finset.Ioc a b).filter Nat.Prime := by
    ext p
    simp only [mem_filter,Nat.mem_primesLE,mem_Ioc,not_le]
    tauto
  have he := (prod_filter_mul_prod_filter_not (Nat.primesLE b) (fun p=>p≤a) (fun p=>p)).symm
  rwa [hEq,hEq'] at he

set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem primeProduct2048_eq : (∏ p ∈ Nat.primesLE 2048,p)=primeProduct2048 := by
  rw [prime_split (a:=1792) (by decide : 1792≤2048),block7]
  rw [prime_split (a:=1536) (by decide : 1536≤1792),block6]
  rw [prime_split (a:=1280) (by decide : 1280≤1536),block5]
  rw [prime_split (a:=1024) (by decide : 1024≤1280),block4]
  rw [prime_split (a:=768) (by decide : 768≤1024),block3]
  rw [prime_split (a:=512) (by decide : 512≤768),block2]
  rw [prime_split (a:=256) (by decide : 256≤512),block1]
  rw [prime_split (a:=0) (by decide : 0≤256),block0]
  rw [show Nat.primesLE 0 = ∅ by decide, Finset.prod_empty] <;> rfl

end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.primeProduct2048_eq
