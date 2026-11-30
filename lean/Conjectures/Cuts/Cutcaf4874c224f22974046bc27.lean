import Mathlib

-- child 1 zh: 对每个充分大的目标，找两个互素的小素因子，二者避开目标的两个移位，并满足中央三分区所需的五次和六次界。
-- child 1 en: For every large target choose two distinct primes coprime to the two shifts with fifth and sixth powers covering the central third.
-- child 2 zh: 对模六余四的目标，证明四个配对线性素数式在每个素数模下均有可容许的解，包括整除所选因子的素数模。
-- child 2 en: For a target four modulo six, certify simultaneous local admissibility of the four prime forms at every prime, including primes dividing a factor.
-- child 3 zh: 对具有局部可容许因子对的目标，证明中央三分区配对四素数方程失效的目标数有幂节省。
-- child 3 en: Bound by a power saving the locally admissible targets without a central solution of the paired four-prime equation.

theorem Conjectures.Cuts.Cutcaf4874c224f22974046bc27
    (hSupply : let B := fun (n a c : ℕ) => a.Prime ∧ c.Prime ∧ 3 < a ∧ 3 < c ∧
          a.Coprime c ∧ (a*c).Coprime ((n+2)*(n+4)) ∧
          3*a^5 ≤ n+4 ∧ n+4 ≤ a^6 ∧ 3*c^5 ≤ n+4 ∧ n+4 ≤ c^6
      ∃ N : ℕ, ∀ n ≥ N, ∃ a c : ℕ, B n a c)
    (hLocal : ∀ n a c : ℕ, Nat.mod n (6 : ℕ) = 4 → a.Prime → c.Prime → 3 < a → 3 < c →
      a.Coprime c → (a*c).Coprime ((n+2)*(n+4)) →
      ∀ ℓ : ℕ, ℓ.Prime → ∃ u v : ℕ,
          Nat.ModEq ℓ (a*u+c*v) (n+4) ∧ ¬ ℓ ∣ u ∧ ¬ ℓ ∣ v ∧
          ¬ Nat.ModEq ℓ (a*u) 2 ∧ ¬ Nat.ModEq ℓ (c*v) 2)
    (hAverage : let B := fun (n a c : ℕ) => a.Prime ∧ c.Prime ∧ 3 < a ∧ 3 < c ∧
          a.Coprime c ∧ (a*c).Coprime ((n+2)*(n+4)) ∧
          3*a^5 ≤ n+4 ∧ n+4 ≤ a^6 ∧ 3*c^5 ≤ n+4 ∧ n+4 ≤ c^6
      let L := fun (n a c : ℕ) => ∀ ℓ : ℕ, ℓ.Prime → ∃ u v : ℕ,
          Nat.ModEq ℓ (a*u+c*v) (n+4) ∧ ¬ ℓ ∣ u ∧ ¬ ℓ ∣ v ∧
          ¬ Nat.ModEq ℓ (a*u) 2 ∧ ¬ Nat.ModEq ℓ (c*v) 2
      let T := fun (n a c : ℕ) => ∃ b d : ℕ, b.Prime ∧ d.Prime ∧
          (a*b-2).Prime ∧ (c*d-2).Prime ∧ a*b+c*d=n+4 ∧
          n+4 ≤ 3*(a*b) ∧ n+4 ≤ 3*(c*d)
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ N : ℕ, ∀ X ≥ N, ∀ E : Finset ℕ,
        E ⊆ Finset.Icc X (2*X) →
        (∀ n ∈ E, Nat.mod n (6 : ℕ) = 4 ∧ (∃ a c : ℕ, B n a c ∧ L n a c) ∧
          ∀ a c : ℕ, B n a c → L n a c → ¬ T n a c) →
        (E.card : ℝ) ≤ (X : ℝ)^(1-δ)) : (let x1 : ℕ → Finset (ℕ × ℕ) := fun (x1 : ℕ) => {x2 ∈ (Finset.range (x1 + (3 : ℕ))).product (Finset.range (x1 + (3 : ℕ))) | Nat.Prime x2.1 ∧ Nat.Prime x2.2 ∧ x2.1 ^ (4 : ℕ) ≤ x2.2 ∧ x2.2 ≤ x2.1 ^ (5 : ℕ) ∧ x2.1 * x2.2 ≤ x1 + (2 : ℕ) ∧ Nat.Prime (x2.1 * x2.2 - (2 : ℕ))}; let x2 : ℕ → Polynomial ℕ := fun (x2 : ℕ) => ∑ x3 ∈ x1 x2, (Polynomial.monomial (x3.1 * x3.2) : ℕ → Polynomial ℕ) (1 : ℕ); ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, (↑{x7 ∈ Finset.Icc x5 ((2 : ℕ) * x5) | x7 % (6 : ℕ) = (4 : ℕ) ∧ ((x2 ((2 : ℕ) * x5) ^ (2 : ℕ)).coeff : ℕ → ℕ) (x7 + (4 : ℕ)) = (0 : ℕ)}.card : ℝ) ≤ (↑x5 : ℝ) ^ ((1 : ℝ) - x3)) := by
  classical
  intro F P
  obtain ⟨N₁,hN₁⟩ := hSupply
  obtain ⟨δ,hδ,hδ',N₂,hN₂⟩ := hAverage
  refine ⟨δ,hδ,hδ',max N₁ N₂,?_⟩
  intro X hX
  let E := (Finset.Icc X (2*X)).filter (fun n =>
    Nat.mod n (6 : ℕ) = 4 ∧ ((P (2*X))^2).coeff (n+4) = 0)
  change (E.card : ℝ) ≤ (X : ℝ)^(1-δ)
  apply hN₂ X (le_trans (le_max_right _ _) hX) E (Finset.filter_subset _ _)
  intro n hn
  obtain ⟨hI,hn6,hzero⟩ := Finset.mem_filter.mp hn
  obtain ⟨hnX,hupper⟩ := Finset.mem_Icc.mp hI
  obtain ⟨a₀,c₀,hB₀⟩ := hN₁ n (le_trans (le_trans (le_max_left _ _) hX) hnX)
  refine ⟨hn6,⟨a₀,c₀,hB₀,hLocal n a₀ c₀ hn6 hB₀.1 hB₀.2.1 hB₀.2.2.1
    hB₀.2.2.2.1 hB₀.2.2.2.2.1 hB₀.2.2.2.2.2.1⟩,?_⟩
  intro a c hB _ hT
  obtain ⟨ha,hc,ha3,hc3,_,_,ha5,ha6,hc5,hc6⟩ := hB
  obtain ⟨b,d,hb,hd,hab,hcd,hsum,hlo,hlo'⟩ := hT
  have first (u v : ℕ) (hu : u.Prime) (hv : v.Prime)
      (hp : (u*v-2).Prime) (h₅ : 3*u^5 ≤ n+4) (h₆ : n+4 ≤ u^6)
      (hmid : n+4 ≤ 3*(u*v)) (hfull : u*v ≤ n+4) (hcap : u*v ≤ 2*X+2) :
      (u,v) ∈ F (2*X) := by
    have hu_le := Nat.le_mul_of_pos_right u hv.pos
    have hv_le := Nat.le_mul_of_pos_left v hu.pos
    have lo : u^5 ≤ u*v := by omega
    have hi : u*v ≤ u^6 := le_trans hfull h₆
    have winlo : u^4 ≤ v := Nat.le_of_mul_le_mul_left
      (by simpa only [pow_succ u 4, Nat.mul_comm (u^4) u] using lo) hu.pos
    have winhi : v ≤ u^5 := Nat.le_of_mul_le_mul_left
      (by simpa only [pow_succ u 5, Nat.mul_comm (u^5) u] using hi) hu.pos
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,
      hu,hv,winlo,winhi,hcap,hp⟩
  have habn := Nat.le_mul_of_pos_right a hb.pos
  have hcdn := Nat.le_mul_of_pos_right c hd.pos
  have h₁ := first a b ha hb hab ha5 ha6 hlo (by omega) (by omega)
  have h₂ := first c d hc hd hcd hc5 hc6 hlo' (by omega) (by omega)
  have hpos : 0 < ((P (2*X))^2).coeff (n+4) := by
    dsimp only [P]
    simp only [sq,Finset.sum_mul,Finset.mul_sum,Polynomial.finsetSum_coeff,
      Polynomial.monomial_mul_monomial,one_mul,Polynomial.coeff_monomial,
      Finsupp.single_apply,Finset.sum_pos_iff]
    exact ⟨(a,b),h₁,(c,d),h₂,by simp [show c*d+a*b = n+4 by omega]⟩
  omega
