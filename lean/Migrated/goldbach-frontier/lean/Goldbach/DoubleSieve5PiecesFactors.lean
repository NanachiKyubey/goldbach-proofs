import Goldbach.DoubleSieve5Defs

/-! Labelled prime subsets in the frozen score correspond to ordinary divisors
on squarefree outputs. This correspondence keeps the two ordered cofactor groups. -/

namespace Goldbach.DS5Pieces
open Finset DS5Plan
open scoped Classical
noncomputable section

abbrev PrimeLabel (n : ℕ) := Fin n.primeFactorsList.length

def labelPrime (n : ℕ) (i : PrimeLabel n) : ℕ := n.primeFactorsList.get i

def labelProduct (n : ℕ) (S : Finset (PrimeLabel n)) : ℕ :=
  ∏ i ∈ S, labelPrime n i

def labelEmbedding {n : ℕ} (h : Squarefree n) : PrimeLabel n ↪ ℕ :=
  ⟨labelPrime n, h.nodup_primeFactorsList.injective_get⟩

theorem labelPrime_prime (n : ℕ) (i : PrimeLabel n) : (labelPrime n i).Prime :=
  Nat.prime_of_mem_primeFactorsList (List.get_mem _ _)

theorem labelProduct_pos (n : ℕ) (S : Finset (PrimeLabel n)) : 0 < labelProduct n S :=
  Finset.prod_pos fun i _ => (labelPrime_prime n i).pos

private theorem labelProduct_eq_prod_map {n : ℕ} (h : Squarefree n) (S : Finset (PrimeLabel n)) :
    labelProduct n S = ∏ q ∈ S.map (labelEmbedding h), q := by
  rw [prod_map]
  rfl

theorem labelProduct_primeFactors {n : ℕ} (h : Squarefree n) (S : Finset (PrimeLabel n)) :
    (labelProduct n S).primeFactors = S.map (labelEmbedding h) := by
  rw [labelProduct_eq_prod_map h]
  apply Nat.primeFactors_prod
  intro q hq
  obtain ⟨i, _, rfl⟩ := mem_map.mp hq
  exact labelPrime_prime _ i

theorem labelProduct_injective {n : ℕ} (h : Squarefree n) : Function.Injective (labelProduct n) := by
  intro S T he
  have hp := congrArg Nat.primeFactors he
  rw [labelProduct_primeFactors h, labelProduct_primeFactors h] at hp
  exact map_injective _ hp

theorem labelEmbedding_univ {n : ℕ} (h : Squarefree n) :
    (univ : Finset (PrimeLabel n)).map (labelEmbedding h) = n.primeFactors := by
  ext q
  rw [mem_map, Nat.mem_primeFactors_iff_mem_primeFactorsList, List.mem_iff_get]
  simp only [mem_univ, true_and]
  rfl

theorem labelProduct_univ {n : ℕ} (h : Squarefree n) : labelProduct n univ = n := by
  rw [labelProduct_eq_prod_map h, labelEmbedding_univ h, Nat.prod_primeFactors_of_squarefree h]

theorem labelProduct_squarefree {n : ℕ} (h : Squarefree n) (S : Finset (PrimeLabel n)) :
    Squarefree (labelProduct n S) := by
  apply h.squarefree_of_dvd
  have hd : labelProduct n S ∣ labelProduct n univ :=
    prod_dvd_prod_of_subset S univ (labelPrime n) (subset_univ _)
  rwa [labelProduct_univ h] at hd

theorem labelProduct_eq_one_iff {n : ℕ} (h : Squarefree n) (S : Finset (PrimeLabel n)) :
    labelProduct n S = 1 ↔ S = ∅ :=
  (labelProduct_injective h).eq_iff' (prod_empty : labelProduct n ∅ = 1)

theorem labelProduct_erase {n : ℕ} (h : Squarefree n) (i : PrimeLabel n) :
    labelProduct n (univ.erase i) = n / labelPrime n i := by
  have hp := prod_erase_mul univ (labelPrime n) (mem_univ i)
  change labelProduct n (univ.erase i) * labelPrime n i = labelProduct n univ at hp
  rw [labelProduct_univ h] at hp
  have hd := congrArg (fun q : ℕ => q / labelPrime n i) hp
  change (labelProduct n (univ.erase i) * labelPrime n i) / labelPrime n i =
    n / labelPrime n i at hd
  rwa [mul_comm (labelProduct n (univ.erase i)), Nat.mul_div_cancel_left _ (labelPrime_prime n i).pos] at hd

theorem labelProduct_sdiff {n : ℕ} {S T : Finset (PrimeLabel n)} (h : T ⊆ S) :
    labelProduct n (S \ T) = labelProduct n S / labelProduct n T := by
  have hprod := prod_sdiff (f := labelPrime n) h
  change labelProduct n (S \ T) * labelProduct n T = labelProduct n S at hprod
  rw [← hprod, mul_comm, Nat.mul_div_cancel_left _ (labelProduct_pos n T)]

/-- All subgroups of a set of labels give exactly the divisors of its product. -/
theorem labelProduct_divisors {n : ℕ} (h : Squarefree n) (S : Finset (PrimeLabel n)) :
    S.powerset.image (labelProduct n) = (labelProduct n S).divisors := by
  ext d
  constructor
  · intro hd
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hT),
      (labelProduct_pos n S).ne'⟩
  · intro hd
    have hdv := Nat.dvd_of_mem_divisors hd
    have hdsq := (labelProduct_squarefree h S).squarefree_of_dvd hdv
    have hpf := Nat.primeFactors_mono hdv (labelProduct_pos n S).ne'
    rw [labelProduct_primeFactors h] at hpf
    let T := S.filter fun i => labelPrime n i ∈ d.primeFactors
    have hT : T.map (labelEmbedding h) = d.primeFactors := by
      ext p
      constructor
      · intro hp
        obtain ⟨i, hi, rfl⟩ := mem_map.mp hp
        exact (mem_filter.mp hi).2
      · intro hp
        obtain ⟨i, hi, rfl⟩ := mem_map.mp (hpf hp)
        exact mem_map.mpr ⟨i, mem_filter.mpr ⟨hi, hp⟩, rfl⟩
    refine mem_image.mpr ⟨T, mem_powerset.mpr (filter_subset _ _), ?_⟩
    rw [labelProduct_eq_prod_map h, hT, Nat.prod_primeFactors_of_squarefree hdsq]

theorem sum_labelProduct_divisors {R : Type*} [AddCommMonoid R] {n : ℕ}
    (h : Squarefree n) (S : Finset (PrimeLabel n)) (F : ℕ → R) :
    (∑ T ∈ S.powerset, F (labelProduct n T)) = ∑ d ∈ (labelProduct n S).divisors, F d := by
  rw [← labelProduct_divisors h S, sum_image (fun _ _ _ _ he => labelProduct_injective h he)]

theorem labelProduct_card_divisors {n : ℕ} (h : Squarefree n) (S : Finset (PrimeLabel n)) :
    (labelProduct n S).divisors.card = 2 ^ S.card := by
  rw [← labelProduct_divisors h S, card_image_of_injective _ (labelProduct_injective h),
    card_powerset]

theorem labelProduct_primeFactorsList {n : ℕ} (h : Squarefree n) (S : Finset (PrimeLabel n)) :
    (S.toList.map (labelPrime n)).Perm (labelProduct n S).primeFactorsList := by
  apply List.perm_of_nodup_nodup_toFinset_eq
  · exact (nodup_toList _).map h.nodup_primeFactorsList.injective_get
  · exact (labelProduct_squarefree h S).nodup_primeFactorsList
  · rw [Nat.toFinset_factors, labelProduct_primeFactors h]
    ext q
    simp only [List.mem_toFinset, List.mem_map, mem_toList, mem_map]
    rfl

theorem groupFloor_labelProduct (g : Layout) (n : ℕ) (S : Finset (PrimeLabel n)) :
    groupFloor g (fun i => Real.log (labelPrime n i) / Real.log n) S =
      g.floor (Real.log (labelProduct n S) / Real.log n) := by
  rw [groupFloor, ← sum_div, labelProduct, Nat.cast_prod, Real.log_prod]
  exact fun i _ => Nat.cast_ne_zero.mpr (labelPrime_prime n i).ne_zero

end
end Goldbach.DS5Pieces
