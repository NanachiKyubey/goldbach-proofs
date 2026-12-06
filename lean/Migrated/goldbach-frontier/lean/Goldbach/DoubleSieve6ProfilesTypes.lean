import Goldbach.DoubleSieve6PiecesColumns
import Goldbach.DoubleSieve5ProfilesAuxPhysical
import Goldbach.DoubleSieve5PiecesNorm
import Batteries.Tactic.OpenPrivate

/-! Arithmetic types on the normalized rough slice. -/

namespace Goldbach.DS6

open Finset DS5Pieces DS5Profile
open SieveRangeMean (phi_eq_one_iff)
open scoped Classical

noncomputable section

open private proper_labelProduct from Goldbach.DoubleSieve5ProfilesAuxPhysical

/-- Use the DS5 moving-cutoff lemmas with the roughness of the DS6 grid. -/
def Grid.roughLayout (g : Grid) : DS5Plan.Layout where
  H := g.denominator
  L₀ := g.rough
  primeStep := 1
  groupStep := 1
  oldStep := 1
  pairStep := 1

theorem Grid.roughLayout_cutoff (g : Grid) :
    g.roughLayout.cutoff = (g.exponent : ℝ) := by simp [Grid.roughLayout, DS5Plan.Layout.cutoff, Grid.exponent]

theorem relativePrimeVector_sum {n : ℕ} (hn : 1 < n) (hSF : Squarefree n) :
    ∑ i, relativePrimeVector n i = 1 := by
  rw [relativePrimeVector_group, labelProduct_univ hSF,
    div_self (Real.log_pos (Nat.one_lt_cast.mpr hn)).ne']

theorem relativePrimeVector_monotone (n : ℕ) (hn : 1 < n) :
    Monotone (relativePrimeVector n) := by
  intro i j hij
  have hsort := (List.sortedLE_iff_pairwise.mp (Nat.primeFactorsList_sorted n))
  rcases lt_or_eq_of_le hij with hlt | he
  · have hle : labelPrime n i ≤ labelPrime n j := hsort.rel_get_of_lt hlt
    unfold relativePrimeVector
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (Nat.cast_pos.mpr (labelPrime_prime n i).pos) (Nat.cast_le.mpr hle))
      (Real.log_pos (Nat.one_lt_cast.mpr hn)).le
  · exact he ▸ le_rfl

theorem relativePrimeVector_cutoff {n X : ℕ} {t : ℝ} (ht : 0 < t) (hn : 1 < n) (hX : n ≤ Y X)
    (hRough : srPhi (sr2Z (Y X) t) n = 1) (i : PrimeLabel n) :
    t ≤ relativePrimeVector n i := by
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hn)
  have hmem : labelPrime n i ∈ n.primeFactors :=
    Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (List.get_mem _ _)
  have hZ : x (Y X) ^ t ≤ (labelPrime n i : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((phi_eq_one_iff.mp hRough).2 _ hmem))
  have hY : 0 < x (Y X) := Nat.cast_pos.mpr (by omega)
  have hl := Real.log_le_log (Real.rpow_pos_of_pos hY _) hZ
  rw [Real.log_rpow hY] at hl
  have hnl := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < n)) (Nat.cast_le.mpr hX)
  exact (le_div_iff₀ hlog).mpr ((mul_le_mul_of_nonneg_left hnl ht.le).trans hl)

/-- A proper rational divisor wall cannot contain an arithmetic squarefree type. -/
theorem relativePrimeVector_ne_wall {n H b : ℕ} (hH : 0 < H) (hn : 1 < n) (hSF : Squarefree n)
    {S : Finset (PrimeLabel n)} (hS : S ∈ DS5Plan.properGroups) :
    (H : ℝ) * (∑ i ∈ S, relativePrimeVector n i) ≠ (b : ℝ) := by
  intro hw
  let d := labelProduct n S
  have hd := proper_labelProduct hSF hS
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hn)
  have hld : 0 < Real.log (d : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hd.1)
  rw [relativePrimeVector_group] at hw
  change (H : ℝ) * (Real.log (d : ℝ) / Real.log (n : ℝ)) = (b : ℝ) at hw
  have hb : 0 < b := Nat.cast_pos.mp (hw ▸ mul_pos (Nat.cast_pos.mpr hH) (div_pos hld hlog))
  have hpR : (d : ℝ) ^ H = (n : ℝ) ^ b := by
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (pow_pos (Nat.cast_pos.mpr (by omega : 0 < d)) _))
      (Set.mem_Ioi.mpr (pow_pos (Nat.cast_pos.mpr (by omega : 0 < n)) _))
    rw [Real.log_pow, Real.log_pow]
    have he := congrArg (fun a : ℝ => a * Real.log (n : ℝ)) hw
    rw [mul_assoc, div_mul_cancel₀ _ hlog.ne'] at he
    exact he
  have hp : d ^ H = n ^ b := by exact_mod_cast hpR
  obtain ⟨i, hi⟩ := (DS5Chambers.proper_iff.mp (DS5Chambers.proper_compl hS)).1
  have hiN : labelPrime n i ∣ n := Nat.dvd_of_mem_primeFactorsList (List.get_mem _ _)
  have hid : labelPrime n i ∣ d := (labelPrime_prime n i).dvd_of_dvd_pow (n := H) (by
    rw [hp]
    exact dvd_trans hiN (dvd_pow_self n hb.ne'))
  have himem : labelPrime n i ∈ d.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨labelPrime_prime n i, hid, (labelProduct_pos _ _).ne'⟩
  rw [labelProduct_primeFactors hSF] at himem
  obtain ⟨j, hj, hij⟩ := mem_map.mp himem
  have he := (labelEmbedding hSF).injective hij
  exact (mem_sdiff.mp hi).2 (he ▸ hj)

theorem arithmeticType_open {g : Grid} {t : ℚ} (hg : g.Valid t) (ht : 0 < (t : ℝ))
    {X n : ℕ} (hn : 1 < n) (hY : n ≤ Y X) (hSF : Squarefree n)
    (hRough : srPhi (sr2Z (Y X) (t : ℝ)) n = 1) : g.openType (Pieces.arithmeticType n) := by
  by_cases hp : n.Prime
  · simp [Pieces.arithmeticType, hp, Grid.openType]
  have hk := primeFactorsList_length_ge_two_of_not_prime hn hp
  have hrel : (fun i => Pieces.relative (n : ℝ) (labelPrime n i)) = relativePrimeVector n := rfl
  rw [Pieces.arithmeticType, if_neg hp, hrel]
  have ht' : (g.exponent : ℝ) = (t : ℝ) := by rw [hg.exponent_eq]
  refine ⟨hk, relativePrimeVector_monotone n hn, relativePrimeVector_sum hn hSF, ?_, ?_, ?_⟩
  · intro i
    rw [ht']
    exact relativePrimeVector_cutoff ht hn hY hRough i
  · intro i b _
    have hProper : ({i} : Finset (PrimeLabel n)) ∈ DS5Plan.properGroups := by
      refine DS5Chambers.proper_iff.mpr ⟨singleton_nonempty i, ?_⟩
      intro he
      have hcard := congrArg Finset.card he
      simp at hcard
      omega
    simpa only [sum_singleton] using relativePrimeVector_ne_wall (b := b) hg.denominator_pos hn hSF hProper
  · intro S hS b _
    exact relativePrimeVector_ne_wall hg.denominator_pos hn hSF hS

theorem arithmeticType_prime_iff (n : ℕ) : Pieces.arithmeticType n = .prime ↔ n.Prime := by
  by_cases h : n.Prime <;> simp [Pieces.arithmeticType, h]

end

end Goldbach.DS6
