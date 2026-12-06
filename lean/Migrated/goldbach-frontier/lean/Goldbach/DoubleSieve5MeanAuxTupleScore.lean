import Goldbach.DoubleSieve5MeanAuxExponentFibre
import Goldbach.DoubleSieve5ProfilesAuxPhysical
import Goldbach.DoubleSieve5ProfilesAuxSymmetry

/-! Exact tuple multiplicities and the normalized signed and cover scores. -/

namespace Goldbach.DS5Mean

open Finset DS5Plan DS5Profile DS5Pieces
open scoped Classical

noncomputable section

private theorem coverScore_reindex {k l : ℕ} (e : Fin k ≃ Fin l) (g : Layout) (y : Fin l → ℝ) :
    coverScore g (y ∘ e) = coverScore g y := by
  unfold coverScore
  apply congrArg (fun m : ℕ => (10 : ℝ) ^ 5 * (m : ℝ))
  apply card_bij (fun S _ => S.map e.toEmbedding)
  · intro S hS
    obtain ⟨hS, hscore⟩ := mem_filter.mp hS
    apply mem_filter.mpr
    constructor
    · obtain ⟨hne, hnfull⟩ := DS5Chambers.proper_iff.mp hS
      refine DS5Chambers.proper_iff.mpr ⟨hne.map, ?_⟩
      intro he
      apply hnfull
      ext i
      simp only [mem_univ, iff_true]
      have hi : e i ∈ S.map e.toEmbedding := he.symm ▸ mem_univ _
      simpa only [Equiv.toEmbedding_apply, mem_map, EmbeddingLike.apply_eq_iff_eq, exists_eq_right] using hi
    · simpa only [sum_map, Equiv.toEmbedding_apply, Function.comp_apply] using hscore
  · intro S _ T _ he
    exact map_injective _ he
  · intro T hT
    refine ⟨T.map e.symm.toEmbedding, ?_, ?_⟩
    · obtain ⟨hT, hscore⟩ := mem_filter.mp hT
      apply mem_filter.mpr
      constructor
      · obtain ⟨hne, hnfull⟩ := DS5Chambers.proper_iff.mp hT
        refine DS5Chambers.proper_iff.mpr ⟨hne.map, ?_⟩
        intro he
        apply hnfull
        ext i
        simp only [mem_univ, iff_true]
        have hi : e.symm i ∈ T.map e.symm.toEmbedding := he.symm ▸ mem_univ _
        simpa only [Equiv.toEmbedding_apply, mem_map, EmbeddingLike.apply_eq_iff_eq, exists_eq_right] using hi
      · simpa only [sum_map, Equiv.toEmbedding_apply, Function.comp_apply, Equiv.apply_symm_apply] using hscore
    · rw [map_map]
      simp

theorem markedScore_reindex {k l : ℕ} (e : Fin k ≃ Fin l) (g : Layout) (τ : Table) (cover : Bool)
    (y : Fin l → ℝ) :
    markedScore g τ cover (y ∘ e) = markedScore g τ cover y := by
  unfold markedScore
  rw [score_reindex, coverScore_reindex]

private theorem half_iff_square {n d : ℕ} (hn : 1 < n) (hd : 0 < d) :
    Real.log (d : ℝ) / Real.log (n : ℝ) ≤ 1 / 2 ↔ d ^ 2 ≤ n := by
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlog := Real.log_pos (show 1 < (n : ℝ) from Nat.one_lt_cast.mpr hn)
  have he : Real.log ((d : ℝ) ^ 2) ≤ Real.log (n : ℝ) ↔ (d : ℝ) ^ 2 ≤ n :=
    Real.log_le_log_iff (pow_pos hd₀ _) hn₀
  rw [Real.log_pow] at he
  norm_num at he
  constructor
  · intro h
    exact_mod_cast he.mp (by linarith [(div_le_iff₀ hlog).mp h])
  · intro h
    apply (div_le_iff₀ hlog).mpr
    have h' := he.mpr (by exact_mod_cast h)
    linarith

/-- On the frozen squarefree support the continuous cover score is exactly the
proper-divisor count, including the closed strip inequalities and small-divisor test. -/
theorem properCover_eq_coverScore {X n : ℕ} (hI : n ∈ leftExtended X) (hn : 1 < n)
    (hs : Squarefree n) (hr : srPhi (sr2Z (Y X) leftLayout.cutoff) n = 1) :
    properCover X n = Real.log (x X) * coverScore leftLayout (relativePrimeVector n) := by
  let g := leftLayout
  let test (d : ℕ) := d ^ 2 ≤ n ∧ ∃ b ∈ Icc 0 g.H,
    |Real.log (d : ℝ) / Real.log (n : ℝ) - (b : ℝ) / g.H| ≤ 256 / (10 : ℝ) ^ 36
  let D := n.divisors.filter fun d : ℕ => 1 < d ∧ d < n ∧ test d
  let S := (properGroups : Finset (Finset (PrimeLabel n))).filter fun U =>
    (∑ i ∈ U, relativePrimeVector n i) ≤ 1 / 2 ∧
      ∃ b ∈ Icc 0 g.H, |(∑ i ∈ U, relativePrimeVector n i) - (b : ℝ) / g.H| ≤ 256 / (10 : ℝ) ^ 36
  have htest (U : Finset (PrimeLabel n)) :
      ((∑ i ∈ U, relativePrimeVector n i) ≤ 1 / 2 ∧
        ∃ b ∈ Icc 0 g.H, |(∑ i ∈ U, relativePrimeVector n i) - (b : ℝ) / g.H| ≤ 256 / (10 : ℝ) ^ 36) ↔
      test (labelProduct n U) := by
    unfold test
    rw [relativePrimeVector_group, half_iff_square hn (labelProduct_pos n U)]
  have hall := labelProduct_divisors hs (univ : Finset (PrimeLabel n))
  rw [labelProduct_univ hs] at hall
  have hcard : S.card = D.card := by
    apply card_bij (fun U _ => labelProduct n U)
    · intro U hU
      obtain ⟨hU, ht⟩ := mem_filter.mp hU
      obtain ⟨hune, hproper⟩ := DS5Chambers.proper_iff.mp hU
      have hd : labelProduct n U ∈ n.divisors := hall ▸ mem_image.mpr ⟨U, mem_powerset.mpr (subset_univ _), rfl⟩
      have h₁ : 1 < labelProduct n U := lt_of_le_of_ne (labelProduct_pos n U)
        (fun he => hune.ne_empty ((labelProduct_eq_one_iff hs U).mp he.symm))
      have h₂ : labelProduct n U < n := lt_of_le_of_ne
        (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd))
        (fun he => hproper (labelProduct_injective hs (he.trans (labelProduct_univ hs).symm)))
      exact mem_filter.mpr ⟨hd, h₁, h₂, (htest U).mp ht⟩
    · intro U _ V _ he
      exact labelProduct_injective hs he
    · intro d hd
      obtain ⟨hd, h₁, h₂, ht⟩ := mem_filter.mp hd
      obtain ⟨U, _, rfl⟩ := mem_image.mp (hall.symm ▸ hd)
      refine ⟨U, mem_filter.mpr ⟨DS5Chambers.proper_iff.mpr ⟨?_, ?_⟩, (htest U).mpr ht⟩, rfl⟩
      · by_contra h
        rw [not_nonempty_iff_eq_empty.mp h] at h₁
        simp [labelProduct] at h₁
      · intro he
        rw [he, labelProduct_univ hs] at h₂
        exact lt_irrefl _ h₂
  unfold properCover coverScore
  rw [if_pos ⟨hI, hn, hs, hr⟩]
  change (10 : ℝ) ^ 5 * Real.log (x X) * (D.card : ℝ) = Real.log (x X) * ((10 : ℝ) ^ 5 * (S.card : ℝ))
  rw [hcard]
  ring

def orderedTuples (P : Finset ℕ) (k n : ℕ) : Finset (Fin k → P) :=
  univ.filter fun p => (∏ i, (p i).val) = n

theorem tuple_perm {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {k n : ℕ}
    {p : Fin k → P} (hp : p ∈ orderedTuples P k n) :
    (List.ofFn fun i => (p i).val).Perm n.primeFactorsList := by
  have hprod := (mem_filter.mp hp).2
  refine Nat.primeFactorsList_unique (by rw [List.prod_ofFn, hprod]) ?_
  intro q hq
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
  exact hP _ (p i).property

/-- A fixed output has at most `k!` tuples, including repeated-prime outputs. -/
theorem orderedTuples_card_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (k n : ℕ) :
    (orderedTuples P k n).card ≤ k.factorial := by
  let S := orderedTuples P k n
  let f (p : Fin k → P) := List.ofFn fun i => (p i).val
  by_cases hS : S.Nonempty
  · obtain ⟨p, hp⟩ := hS
    have hlen := (tuple_perm hP hp).length_eq.symm.trans List.length_ofFn
    have hcard : S.card ≤ n.primeFactorsList.permutations.toFinset.card := by
      apply card_le_card_of_injOn f
      · intro p hp
        exact List.mem_toFinset.mpr (List.mem_permutations.mpr (tuple_perm hP hp))
      · intro p _ q _ he
        exact funext fun i => Subtype.ext (congrFun (List.ofFn_injective he) i)
    exact hcard.trans ((List.toFinset_card_le _).trans_eq (by rw [List.length_permutations, hlen]))
  · change S.card ≤ k.factorial
    rw [not_nonempty_iff_eq_empty.mp hS, card_empty]
    exact Nat.zero_le _

/-- Every ordering occurs once on a squarefree output whose factors lie in `P`. -/
theorem orderedTuples_card_eq {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {k n : ℕ} (hs : Squarefree n) (hlen : n.primeFactorsList.length = k)
    (hsub : ∀ p ∈ n.primeFactorsList, p ∈ P) :
    (orderedTuples P k n).card = k.factorial := by
  let f (p : Fin k → P) := List.ofFn fun i => (p i).val
  have he : (orderedTuples P k n).card = n.primeFactorsList.permutations.toFinset.card := by
    apply card_bij (fun p _ => f p)
    · intro p hp
      exact List.mem_toFinset.mpr (List.mem_permutations.mpr (tuple_perm hP hp))
    · intro p _ q _ he
      exact funext fun i => Subtype.ext (congrFun (List.ofFn_injective he) i)
    · intro l hl
      have hperm := List.mem_permutations.mp (List.mem_toFinset.mp hl)
      have hk := hperm.length_eq.trans hlen
      let p (i : Fin k) : P :=
        ⟨l.get (i.cast hk.symm), hsub _ (hperm.mem_iff.mp (List.get_mem ..))⟩
      have hf : f p = l := by
        apply List.ext_get (by simpa only [f, List.length_ofFn] using hk.symm)
        intro i hi hi'
        simp [f, p, Fin.cast]
      have hprod : (∏ i, (p i).val) = n := by
        rw [← List.prod_ofFn]
        change (f p).prod = n
        rw [hf, hperm.prod_eq, Nat.prod_primeFactorsList hs.ne_zero]
      exact ⟨p, mem_filter.mpr ⟨mem_univ _, hprod⟩, hf⟩
  rw [he, List.toFinset_card_of_nodup (List.nodup_permutations _ hs.nodup_primeFactorsList),
    List.length_permutations, hlen]

/-- The score of a squarefree tuple equals the frozen score on the integer
formed by its primes, independently of the tuple order. -/
theorem tuple_markedScore {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {k n : ℕ}
    {p : Fin k → P} (hp : p ∈ orderedTuples P k n) (hs : Squarefree n)
    (g : Layout) (τ : Table) (cover : Bool) :
    markedScore g τ cover (fun i => Real.log ((p i).val : ℝ) / Real.log (n : ℝ)) =
      markedScore g τ cover (relativePrimeVector n) := by
  have hperm := tuple_perm hP hp
  have hlen : n.primeFactorsList.length = k := hperm.length_eq.symm.trans List.length_ofFn
  have hmem (i : Fin k) : (p i).val ∈ n.primeFactorsList := hperm.mem_iff.mp (List.mem_ofFn.mpr ⟨i, rfl⟩)
  let f (i : Fin k) := (List.mem_iff_get.mp (hmem i)).choose
  have hf (i : Fin k) : labelPrime n (f i) = (p i).val := (List.mem_iff_get.mp (hmem i)).choose_spec
  have hp' : Function.Injective (fun i => (p i).val) :=
    List.nodup_ofFn.mp (hperm.nodup_iff.mpr hs.nodup_primeFactorsList)
  have hfi : Function.Injective f := fun i j h =>
    hp' ((hf i).symm.trans ((congrArg (labelPrime n) h).trans (hf j)))
  let e : Fin k ≃ PrimeLabel n := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfi, by simp [hlen]⟩)
  have he : (fun i => Real.log ((p i).val : ℝ) / Real.log (n : ℝ)) = relativePrimeVector n ∘ e := by
    funext i
    unfold relativePrimeVector
    change Real.log ((p i).val : ℝ) / Real.log n = Real.log (labelPrime n (f i) : ℝ) / Real.log n
    rw [hf]
  rw [he, markedScore_reindex]

end

end Goldbach.DS5Mean
