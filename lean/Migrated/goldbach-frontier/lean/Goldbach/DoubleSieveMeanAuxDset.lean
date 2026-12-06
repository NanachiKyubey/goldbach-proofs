import Goldbach.DoubleSieveMeanAuxTuple

/-! # Double sieve, module M2: squarefree rough numbers with prescribed cells

Parameterized copy of `SieveRange4MeanAuxDset`: squarefree rough numbers with prescribed sorted cells,
as increasing prime tuples. The numbers range over `Icc 1 X` (not `Icc 1 (X/2)`): the divisors of an
integer of either support lie below `X`. -/

namespace Goldbach.DsM2

open Finset
open SieveRange2Mean (primeExponent)
open SieveRangeMean (phi_eq_one_iff)
open scoped Classical

noncomputable section

/-- Squarefree rough numbers up to `X` whose sorted cells equal `b`. -/
def dset (X : ℕ) (b : List ℕ) : Finset ℕ :=
  (Icc 1 (X)).filter fun d => Squarefree d ∧ srPhi (sr2Z X dsTheta) d = 1 ∧
    d.primeFactorsList.map (dsCell X) = b

lemma prod_pfl_of_sorted {l : List ℕ} (hp : ∀ q ∈ l, q.Prime) (hs : l.Pairwise (· ≤ ·)) :
    (l.prod).primeFactorsList = l :=
  DsM1.sublist_prod_primeFactorsList hs hp (List.Sublist.refl l)

lemma mem_dset_of_list {X : ℕ} {l : List ℕ} (hp : ∀ q ∈ l, q.Prime) (hs : l.Pairwise (· < ·))
    (hZ : ∀ q ∈ l, sr2Z X dsTheta ≤ q) (hsmall : l.prod ≤ X) :
    l.prod ∈ dset X (l.map (dsCell X)) := by
  have hle : l.Pairwise (· ≤ ·) := hs.imp le_of_lt
  have hpfl := prod_pfl_of_sorted hp hle
  have h0 : l.prod ≠ 0 := by
    rw [Ne, List.prod_eq_zero_iff]
    intro h
    exact Nat.not_prime_zero (hp 0 h)
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr h0, hsmall⟩, ?_, ?_, by rw [hpfl]⟩
  · rw [Nat.squarefree_iff_nodup_primeFactorsList h0, hpfl]
    exact hs.nodup
  · apply phi_eq_one_iff.mpr
    refine ⟨Nat.pos_of_ne_zero h0, fun q hq => hZ q ?_⟩
    rw [← hpfl]
    exact Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hq

lemma dset_props {X : ℕ} {b : List ℕ} {d : ℕ} (hd : d ∈ dset X b) :
    d.primeFactorsList.Pairwise (· < ·) ∧
    (∀ q ∈ d.primeFactorsList, q.Prime ∧ sr2Z X dsTheta ≤ q ∧ q ≤ X) ∧
    d.primeFactorsList.map (dsCell X) = b ∧ d.primeFactorsList.prod = d := by
  obtain ⟨hI, hsq, hphi, hcell⟩ := mem_filter.mp hd
  obtain ⟨h1, h2⟩ := mem_Icc.mp hI
  have h0 : d ≠ 0 := by omega
  have hnd := (Nat.squarefree_iff_nodup_primeFactorsList h0).mp hsq
  refine ⟨?_, fun q hq => ⟨Nat.prime_of_mem_primeFactorsList hq, ?_, ?_⟩, hcell,
    Nat.prod_primeFactorsList h0⟩
  · exact List.sortedLT_iff_pairwise.mp ((Nat.primeFactorsList_sorted d).sortedLT_of_nodup hnd)
  · exact (phi_eq_one_iff.mp hphi).2 q (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hq)
  · exact (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactorsList hq)).trans h2

lemma mem_cellPrimes_of {X b q : ℕ} (hp : q.Prime) (hZ : sr2Z X dsTheta ≤ q) (hq : q ≤ X)
    (hc : dsCell X q = b) : q ∈ cellPrimes X b :=
  mem_filter.mpr ⟨mem_Icc.mpr ⟨hZ, by unfold Y; omega⟩, hp, hc⟩

lemma cellPrimes_props {X b q : ℕ} (hq : q ∈ cellPrimes X b) :
    q.Prime ∧ sr2Z X dsTheta ≤ q ∧ dsCell X q = b := by
  obtain ⟨hI, hp, hc⟩ := mem_filter.mp hq
  exact ⟨hp, (mem_Icc.mp hI).1, hc⟩

lemma dset_one {X b₁ : ℕ} (hsmall : ∀ q ∈ cellPrimes X b₁, q ≤ X) :
    dset X [b₁] = cellPrimes X b₁ := by
  ext d
  constructor
  · intro hd
    obtain ⟨hs, hq, hc, hprod⟩ := dset_props hd
    have hlen : d.primeFactorsList.length = 1 := by
      rw [← List.length_map (f := dsCell X), hc]
      rfl
    obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp hlen
    rw [hp] at hc hq hprod
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hc
    simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
    subst hprod
    obtain ⟨hpr, hZ, hle⟩ := hq p List.mem_cons_self
    exact mem_cellPrimes_of hpr hZ hle hc
  · intro hq
    obtain ⟨hp, hZ, hc⟩ := cellPrimes_props hq
    have h := mem_dset_of_list (X := X) (l := [d]) (by simpa using hp) (by simp)
      (by simpa using hZ) (by simpa using hsmall d hq)
    simpa [hc] using h

lemma dsum_one {X b₁ : ℕ} (hsmall : ∀ q ∈ cellPrimes X b₁, q ≤ X) (G : ℕ → ℝ) :
    ∑ d ∈ dset X [b₁], G d = ∑ q ∈ cellPrimes X b₁, G q := by
  rw [dset_one hsmall]

lemma dsum_two {X b₁ b₂ : ℕ}
    (hsmall : ∀ q₁ ∈ cellPrimes X b₁, ∀ q₂ ∈ cellPrimes X b₂, q₁ * q₂ ≤ X) (G : ℕ → ℝ) :
    ∑ d ∈ dset X [b₁, b₂], G d = inc2 X b₁ b₂ G := by
  have hinc : inc2 X b₁ b₂ G = ∑ p ∈ (cellPrimes X b₁ ×ˢ cellPrimes X b₂).filter
      (fun p => p.1 < p.2), G (p.1 * p.2) := by
    rw [sum_filter, sum_product]
    rfl
  rw [hinc]
  refine sum_nbij' (fun d => (d.primeFactorsList.getD 0 0, d.primeFactorsList.getD 1 0))
    (fun p => p.1 * p.2) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hs, hq, hc, hprod⟩ := dset_props hd
    have hlen : d.primeFactorsList.length = 2 := by
      rw [← List.length_map (f := dsCell X), hc]
      rfl
    obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
    rw [hab] at hc hq hs ⊢
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hc
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    obtain ⟨hpa, hZa, hla⟩ := hq a (by simp)
    obtain ⟨hpb, hZb, hlb⟩ := hq b (by simp)
    have hlt : a < b := by simpa using hs
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_cellPrimes_of hpa hZa hla hc.1,
      mem_cellPrimes_of hpb hZb hlb hc.2⟩, hlt⟩
  · intro p hp
    obtain ⟨hmem, hlt⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_product.mp hmem
    obtain ⟨hp1, hZ1, hc1⟩ := cellPrimes_props h1
    obtain ⟨hp2, hZ2, hc2⟩ := cellPrimes_props h2
    have h := mem_dset_of_list (X := X) (l := [p.1, p.2])
      (by simp [hp1, hp2]) (by simp [hlt]) (by simp [hZ1, hZ2])
      (by simpa using hsmall _ h1 _ h2)
    simpa [hc1, hc2] using h
  · intro d hd
    obtain ⟨hs, hq, hc, hprod⟩ := dset_props hd
    have hlen : d.primeFactorsList.length = 2 := by
      rw [← List.length_map (f := dsCell X), hc]
      rfl
    obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
    rw [hab] at hprod
    simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
    simp [hab, hprod]
  · intro p hp
    obtain ⟨hmem, hlt⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_product.mp hmem
    have hpfl : (p.1 * p.2).primeFactorsList = [p.1, p.2] := by
      have := prod_pfl_of_sorted (l := [p.1, p.2])
        (by simp [(cellPrimes_props h1).1, (cellPrimes_props h2).1]) (by simp [hlt.le])
      simpa using this
    simp [hpfl]
  · intro d hd
    obtain ⟨hs, hq, hc, hprod⟩ := dset_props hd
    have hlen : d.primeFactorsList.length = 2 := by
      rw [← List.length_map (f := dsCell X), hc]
      rfl
    obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
    have hprod' := hprod
    rw [hab] at hprod'
    simp only [List.prod_cons, List.prod_nil, mul_one] at hprod'
    simp [hab, hprod']

lemma dsum_three {X b₁ b₂ b₃ : ℕ}
    (hsmall : ∀ q₁ ∈ cellPrimes X b₁, ∀ q₂ ∈ cellPrimes X b₂, ∀ q₃ ∈ cellPrimes X b₃,
      q₁ * q₂ * q₃ ≤ X) (G : ℕ → ℝ) :
    ∑ d ∈ dset X [b₁, b₂, b₃], G d = inc3 X b₁ b₂ b₃ G := by
  have hinc : inc3 X b₁ b₂ b₃ G = ∑ t ∈ ((cellPrimes X b₁ ×ˢ cellPrimes X b₂) ×ˢ
      cellPrimes X b₃).filter (fun t => t.1.1 < t.1.2 ∧ t.1.2 < t.2),
        G (t.1.1 * t.1.2 * t.2) := by
    rw [sum_filter, sum_product, sum_product]
    rfl
  rw [hinc]
  have hlen3 {d : ℕ} (hd : d ∈ dset X [b₁, b₂, b₃]) : d.primeFactorsList.length = 3 := by
    obtain ⟨-, -, hc, -⟩ := dset_props hd
    rw [← List.length_map (f := dsCell X), hc]
    rfl
  refine sum_nbij' (fun d => ((d.primeFactorsList.getD 0 0, d.primeFactorsList.getD 1 0),
      d.primeFactorsList.getD 2 0)) (fun t => t.1.1 * t.1.2 * t.2) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hs, hq, hc, hprod⟩ := dset_props hd
    obtain ⟨a, b, c, habc⟩ := List.length_eq_three.mp (hlen3 hd)
    rw [habc] at hc hq hs ⊢
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hc
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    obtain ⟨hpa, hZa, hla⟩ := hq a (by simp)
    obtain ⟨hpb, hZb, hlb⟩ := hq b (by simp)
    obtain ⟨hpc, hZc, hlc⟩ := hq c (by simp)
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp,
      forall_eq, List.not_mem_nil, or_false, List.Pairwise.nil, and_true] at hs
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨mem_cellPrimes_of hpa hZa hla hc.1,
      mem_cellPrimes_of hpb hZb hlb hc.2.1⟩, mem_cellPrimes_of hpc hZc hlc hc.2.2⟩,
      hs.1.1, hs.2.1⟩
  · intro t ht
    obtain ⟨hmem, h12, h23⟩ := mem_filter.mp ht
    obtain ⟨hm12, h3⟩ := mem_product.mp hmem
    obtain ⟨h1, h2⟩ := mem_product.mp hm12
    obtain ⟨hp1, hZ1, hc1⟩ := cellPrimes_props h1
    obtain ⟨hp2, hZ2, hc2⟩ := cellPrimes_props h2
    obtain ⟨hp3, hZ3, hc3⟩ := cellPrimes_props h3
    have h := mem_dset_of_list (X := X) (l := [t.1.1, t.1.2, t.2])
      (by simp [hp1, hp2, hp3]) (by simp [h12, h23, h12.trans h23])
      (by simp [hZ1, hZ2, hZ3]) (by simpa [mul_assoc] using hsmall _ h1 _ h2 _ h3)
    simpa [hc1, hc2, hc3, mul_assoc] using h
  · intro d hd
    obtain ⟨hs, hq, hc, hprod⟩ := dset_props hd
    obtain ⟨a, b, c, habc⟩ := List.length_eq_three.mp (hlen3 hd)
    rw [habc] at hprod
    simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
    dsimp only
    rw [habc]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [← hprod, mul_assoc]
  · intro t ht
    obtain ⟨hmem, h12, h23⟩ := mem_filter.mp ht
    obtain ⟨hm12, h3⟩ := mem_product.mp hmem
    obtain ⟨h1, h2⟩ := mem_product.mp hm12
    have hpfl : (t.1.1 * t.1.2 * t.2).primeFactorsList = [t.1.1, t.1.2, t.2] := by
      have := prod_pfl_of_sorted (l := [t.1.1, t.1.2, t.2])
        (by simp [(cellPrimes_props h1).1, (cellPrimes_props h2).1, (cellPrimes_props h3).1])
        (by simp [h12.le, h23.le, (h12.trans h23).le])
      simpa [mul_assoc] using this
    simp [hpfl]
  · intro d hd
    obtain ⟨hs, hq, hc, hprod⟩ := dset_props hd
    obtain ⟨a, b, c, habc⟩ := List.length_eq_three.mp (hlen3 hd)
    have hprod' := hprod
    rw [habc] at hprod'
    simp only [List.prod_cons, List.prod_nil, mul_one] at hprod'
    dsimp only
    rw [habc]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [← hprod', mul_assoc]

end
end Goldbach.DsM2
