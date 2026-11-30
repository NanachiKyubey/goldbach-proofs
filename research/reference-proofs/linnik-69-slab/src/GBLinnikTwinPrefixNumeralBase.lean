import Mathlib.Data.Nat.PrimeFin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity

open Finset
namespace GBLinnikTwinPrefixNumeral

def primeSet (X : ℕ) : Finset ℕ := (Icc 1 X).filter (fun p => p.Prime ∧ Odd p)
def numer (X : ℕ) : ℕ := ∏ p ∈ primeSet X, ((p-1)^2-1)
def denom (X : ℕ) : ℕ := ∏ p ∈ primeSet X, ((p-1)^2)

def primeSeg (a b : ℕ) : Finset ℕ := (Ioc a b).filter (fun p => p.Prime ∧ Odd p)
def segNumer (a b : ℕ) : ℕ := ∏ p ∈ primeSeg a b, ((p-1)^2-1)
def segDenom (a b : ℕ) : ℕ := ∏ p ∈ primeSeg a b, ((p-1)^2)

theorem segZero (X : ℕ) : primeSeg 0 X = primeSet X := by
  ext p
  simp [primeSet, primeSeg, Nat.succ_le_iff]

private theorem seg_union {a b c : ℕ} (hab : a≤b) (hbc : b≤c) :
    primeSeg a b ∪ primeSeg b c = primeSeg a c := by
  ext p
  simp only [primeSeg,mem_union,mem_filter,mem_Ioc]
  constructor
  · rintro (⟨⟨ha,hb⟩,hq⟩|⟨⟨hb,hc⟩,hq⟩) <;> exact ⟨⟨by omega,by omega⟩,hq⟩
  · rintro ⟨⟨ha,hc⟩,hp⟩
    by_cases hb : p ≤ b
    · exact Or.inl ⟨⟨ha,hb⟩,hp⟩
    · exact Or.inr ⟨⟨by omega,hc⟩,hp⟩

private theorem seg_disjoint (a b c : ℕ) : Disjoint (primeSeg a b) (primeSeg b c) := by
  apply Finset.disjoint_left.mpr
  intro p ha hb
  have h₁ := (mem_Ioc.mp (mem_filter.mp ha).1).2
  have h₂ := (mem_Ioc.mp (mem_filter.mp hb).1).1
  omega

theorem segNumer_join {a b c : ℕ} (hab : a≤b) (hbc : b≤c) :
    segNumer a b * segNumer b c = segNumer a c := by
  unfold segNumer
  rw [←prod_union (seg_disjoint a b c),seg_union hab hbc]

theorem segDenom_join {a b c : ℕ} (hab : a≤b) (hbc : b≤c) :
    segDenom a b * segDenom b c = segDenom a c := by
  unfold segDenom
  rw [←prod_union (seg_disjoint a b c),seg_union hab hbc]

theorem numer_zero (X : ℕ) : segNumer 0 X = numer X := by
  unfold segNumer numer
  rw [segZero]

theorem denom_zero (X : ℕ) : segDenom 0 X = denom X := by
  unfold segDenom denom
  rw [segZero]

end GBLinnikTwinPrefixNumeral
