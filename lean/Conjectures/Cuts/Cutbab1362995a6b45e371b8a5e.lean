import Mathlib

-- child 1 en: Odd targets congruent to 1 modulo 4 use at most half the budget.
-- child 2 en: Odd targets congruent to 3 modulo 4 use at most half the budget.
theorem Conjectures.Cuts.Cutbab1362995a6b45e371b8a5e
    (h1 : let L := fun N : Nat => Nat.log 2 N
      let r := fun N m : Nat => ∑ a ∈ Finset.Icc 1 (L N), ∑ b ∈ Finset.Icc 1 (L N),
        ∑ c ∈ Finset.Icc 1 (L N), let p := m - (2^a + 2^b + 2^c)
          if Nat.Prime p then Real.log (p : Real) else 0
      ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N → Even N →
        (∑ m ∈ ((Finset.range (N+1)).filter Odd).filter (fun m => m % 4 = 1),
          (r N m - 2*(L N : Real)^3)^2) ≤ (1/2:Real)*(N:Real)*(L N:Real)^6)
    (h2 : let L := fun N : Nat => Nat.log 2 N
      let r := fun N m : Nat => ∑ a ∈ Finset.Icc 1 (L N), ∑ b ∈ Finset.Icc 1 (L N),
        ∑ c ∈ Finset.Icc 1 (L N), let p := m - (2^a + 2^b + 2^c)
          if Nat.Prime p then Real.log (p : Real) else 0
      ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N → Even N →
        (∑ m ∈ ((Finset.range (N+1)).filter Odd).filter (fun m => m % 4 = 3),
          (r N m - 2*(L N : Real)^3)^2) ≤ (1/2:Real)*(N:Real)*(L N:Real)^6) :
    (let L := fun N : Nat => Nat.log 2 N
      let r := fun N m : Nat => ∑ a ∈ Finset.Icc 1 (L N), ∑ b ∈ Finset.Icc 1 (L N),
        ∑ c ∈ Finset.Icc 1 (L N), let p := m - (2^a + 2^b + 2^c)
          if Nat.Prime p then Real.log (p : Real) else 0
      ∃ δ : Real, 0 < δ ∧ δ < 1 ∧ ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N → Even N →
        (∑ m ∈ (Finset.range (N+1)).filter (fun m => Odd m),
          (r N m - 2*(L N : Real)^3)^2) ≤ (1-δ)*2*(N:Real)*(L N:Real)^6) := by
  classical
  dsimp only at h1 h2 ⊢
  rcases h1 with ⟨N1, h1⟩
  rcases h2 with ⟨N2, h2⟩
  refine ⟨(1/2:Real), by norm_num, by norm_num, max N1 N2, ?_⟩
  intro N hN hEven
  have hN1 : N1 ≤ N := le_trans (le_max_left N1 N2) hN
  have hN2 : N2 ≤ N := le_trans (le_max_right N1 N2) hN
  let A := (Finset.range (N+1)).filter (fun m => Odd m)
  let A1 := A.filter (fun m => m % 4 = 1)
  let A3 := A.filter (fun m => m % 4 = 3)
  let f := fun m : Nat => (∑ a ∈ Finset.Icc 1 (Nat.log 2 N),
    ∑ b ∈ Finset.Icc 1 (Nat.log 2 N), ∑ c ∈ Finset.Icc 1 (Nat.log 2 N),
      let p := m - (2^a + 2^b + 2^c)
      if Nat.Prime p then Real.log (p:Real) else 0) - 2*(Nat.log 2 N:Real)^3
  have hA : A = A1 ∪ A3 := by
    ext m
    simp only [A, A1, A3, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hm, hmOdd⟩
      have hmod : m % 4 = 1 ∨ m % 4 = 3 := by
        rcases hmOdd with ⟨k, hk⟩
        omega
      rcases hmod with hmod | hmod
      · exact Or.inl ⟨⟨hm, hmOdd⟩, hmod⟩
      · exact Or.inr ⟨⟨hm, hmOdd⟩, hmod⟩
    · rintro (⟨⟨hm, hmOdd⟩, hmod⟩ | ⟨⟨hm, hmOdd⟩, hmod⟩)
      · exact ⟨hm, hmOdd⟩
      · exact ⟨hm, hmOdd⟩
  have hDisjoint : Disjoint A1 A3 := by
    rw [Finset.disjoint_left]
    intro m hm1 hm3
    simp only [A1, A3, A, Finset.mem_filter] at hm1 hm3
    omega
  have hsum : (∑ m ∈ A, (f m)^2) = (∑ m ∈ A1, (f m)^2) + (∑ m ∈ A3, (f m)^2) := by
    rw [hA, Finset.sum_union hDisjoint]
  have h1N' : (∑ m ∈ A1, (f m)^2) ≤ (1/2:Real)*(N:Real)*(Nat.log 2 N:Real)^6 := by
    simpa [A, A1, f, Nat.mod] using h1 N hN1 hEven
  have h2N' : (∑ m ∈ A3, (f m)^2) ≤ (1/2:Real)*(N:Real)*(Nat.log 2 N:Real)^6 := by
    simpa [A, A3, f, Nat.mod] using h2 N hN2 hEven
  rw [hsum]
  nlinarith
