import GBLinnikMajorAnalyticCompactPrimorialBlocksBase
open Finset Nat
namespace GBLinnikMajorAnalyticCompactGeometryPull
theorem block_split {a b c : ℕ} (hab : a≤b) (hbc : b≤c) :
    primeBlock a c = primeBlock a b * primeBlock b c := by
  unfold primeBlock
  have he : ((Finset.Ioc a c).filter Nat.Prime).filter (·≤b) =
      (Finset.Ioc a b).filter Nat.Prime := by
    ext p
    simp only [mem_filter,mem_Ioc]
    grind
  have hf : ((Finset.Ioc a c).filter Nat.Prime).filter (fun p => ¬p≤b) =
      (Finset.Ioc b c).filter Nat.Prime := by
    ext p
    simp only [mem_filter,mem_Ioc,not_le]
    grind
  have hx := (prod_filter_mul_prod_filter_not ((Finset.Ioc a c).filter Nat.Prime)
    (fun p => p≤b) (fun p=>p)).symm
  rwa [he,hf] at hx
end GBLinnikMajorAnalyticCompactGeometryPull
