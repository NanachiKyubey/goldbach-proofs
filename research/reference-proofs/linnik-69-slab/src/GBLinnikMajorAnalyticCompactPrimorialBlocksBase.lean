import Mathlib.NumberTheory.PrimeCounting
import GBLinnikMajorAnalyticCompactPrimorialValue

open Finset Nat
namespace GBLinnikMajorAnalyticCompactGeometryPull

def primeBlock (a b : ℕ) : ℕ := ∏ p ∈ (Finset.Ioc a b).filter Nat.Prime,p

end GBLinnikMajorAnalyticCompactGeometryPull
