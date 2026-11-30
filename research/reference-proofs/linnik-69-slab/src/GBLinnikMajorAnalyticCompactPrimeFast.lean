import GBLinnikMajorAnalyticCompactPrimeSplit64
open Finset Nat
namespace GBLinnikMajorAnalyticCompactGeometryPull

def fastPrime (p : ℕ) : Bool := decide (2≤p) &&
  (List.range (p.sqrt+1)).all (fun n => decide (n<2 ∨ p%n≠0))

theorem fastPrime_iff (p : ℕ) : fastPrime p = true ↔ Nat.Prime p := by
  unfold fastPrime
  rw [Bool.and_eq_true, decide_eq_true_eq, Nat.prime_def_le_sqrt]
  refine and_congr_right (fun _ => ?_)
  rw [List.all_eq_true]
  constructor
  · intro h m hm hs hd
    have hh := of_decide_eq_true (h m (List.mem_range.mpr (by omega)))
    exact hh.elim (fun hh => (by omega : False)) (fun hn => hn (Nat.mod_eq_zero_of_dvd hd))
  · intro h m hm
    apply decide_eq_true
    by_cases hh : m<2
    · exact Or.inl hh
    · exact Or.inr (fun hd => h m (by omega) (by
        have := List.mem_range.mp hm
        omega) (Nat.dvd_of_mod_eq_zero hd))

def fastPrimeBlock (a b : ℕ) : ℕ := ∏ p∈(Finset.Ioc a b).filter (fun p => fastPrime p=true), p

theorem fastPrimeBlock_eq (a b : ℕ) : fastPrimeBlock a b = primeBlock a b := by
  unfold fastPrimeBlock primeBlock
  congr 1
  ext p
  simp only [mem_filter,fastPrime_iff]
end GBLinnikMajorAnalyticCompactGeometryPull
