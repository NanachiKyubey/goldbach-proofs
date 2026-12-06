import Goldbach.DoubleSieve4SignsClassesA

/-! # Double sieve 4, module M2s: residue classes, part B

On a fibre `n = u q` with `q` above the largest prime of `u`, the weight depends on `q` only
through the cells of the primes of `u`, the cell of `q`, the root bands `(X/4, X]` with exponents
`2..7`, and the eligibility `d ^ 641 ≤ (u q) ^ 362` of the squarefree marks `e` and `e q`.
(Copy of `SieveRange4MeanAuxClassesB`; the polarity sign is a constant.) -/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

namespace Ds4Signs

open SieveRangeMean (phi_eq_one_iff)

lemma sum_divisors_mul_prime {u q : ℕ} (hu : 0 < u) (hq : q.Prime) (hqu : ¬ q ∣ u)
    (f : ℕ → ℝ) :
    ∑ d ∈ (u * q).divisors, f d = ∑ e ∈ u.divisors, (f e + f (e * q)) := by
  have hset : (u * q).divisors = u.divisors ∪ u.divisors.image (· * q) := by
    ext d
    simp only [mem_union, mem_image, Nat.mem_divisors]
    constructor
    · rintro ⟨hd, -⟩
      by_cases hqd : q ∣ d
      · obtain ⟨e, rfl⟩ := hqd
        refine Or.inr ⟨e, ⟨?_, hu.ne'⟩, mul_comm e q⟩
        rw [mul_comm u q] at hd
        exact (Nat.mul_dvd_mul_iff_left hq.pos).mp hd
      · have hcop : Nat.Coprime d q :=
          (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqd))
        exact Or.inl ⟨hcop.dvd_of_dvd_mul_right hd, hu.ne'⟩
    · rintro (⟨hd, -⟩ | ⟨e, ⟨he, -⟩, rfl⟩)
      · exact ⟨hd.mul_right q, (Nat.mul_pos hu hq.pos).ne'⟩
      · exact ⟨Nat.mul_dvd_mul_right he q, (Nat.mul_pos hu hq.pos).ne'⟩
  have hdisj : Disjoint u.divisors (u.divisors.image (· * q)) := by
    rw [disjoint_left]
    intro d hd hd'
    obtain ⟨e, -, rfl⟩ := mem_image.mp hd'
    exact hqu ((Dvd.intro_left e rfl).trans (Nat.dvd_of_mem_divisors hd))
  rw [hset, sum_union hdisj, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hq.pos h),
    ← sum_add_distrib]

lemma pfl_mul_top {e q : ℕ} (he : 0 < e) (hq : q.Prime) (hlt : ∀ p ∈ e.primeFactors, p < q) :
    (e * q).primeFactorsList = e.primeFactorsList ++ [q] := by
  have hprime : ∀ p ∈ e.primeFactorsList ++ [q], p.Prime := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact Nat.prime_of_mem_primeFactorsList hp
    · rw [List.mem_singleton.mp hp]
      exact hq
  have hsorted : (e.primeFactorsList ++ [q]).SortedLE := by
    rw [List.sortedLE_iff_pairwise, List.pairwise_append]
    refine ⟨List.sortedLE_iff_pairwise.mp (Nat.primeFactorsList_sorted e), by simp, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton.mp hb]
    exact (hlt a (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr ha)).le
  have hprod : (e.primeFactorsList ++ [q]).prod = e * q := by
    rw [List.prod_append, Nat.prod_primeFactorsList he.ne']
    simp
  exact (List.Perm.eq_of_sortedLE hsorted (Nat.primeFactorsList_sorted _)
    (Nat.primeFactorsList_unique hprod hprime)).symm

lemma coeff_congr_n {τ : DSTable} {plus : Bool} {X n n' d : ℕ} (hn : 1 < n) (hn' : 1 < n')
    (hcell : ∀ p ∈ d.primeFactors, ds4Cell n p = ds4Cell n' p)
    (helig : Squarefree d → (d ^ 641 ≤ n ^ 362 ↔ d ^ 641 ≤ n' ^ 362)) :
    ds4Coeff τ plus X n d = ds4Coeff τ plus X n' d := by
  have hmap : d.primeFactorsList.map (ds4Cell n) = d.primeFactorsList.map (ds4Cell n') :=
    List.map_congr_left fun p hp => hcell p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp)
  have hsq : (d.sqrt.Prime ∧ d.sqrt ^ 2 = d ∧ 2 * (ds4Cell n d.sqrt + 1) ≤ 362) ↔
      (d.sqrt.Prime ∧ d.sqrt ^ 2 = d ∧ 2 * (ds4Cell n' d.sqrt + 1) ≤ 362) := by
    constructor
    · rintro ⟨hp, hs, hc⟩
      have hd0 : d ≠ 0 := by
        rintro rfl
        exact Nat.not_prime_zero (by simpa using hp)
      have hmem : d.sqrt ∈ d.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, Dvd.intro _ (by rw [← pow_two]; exact hs), hd0⟩
      exact ⟨hp, hs, by rwa [← hcell _ hmem]⟩
    · rintro ⟨hp, hs, hc⟩
      have hd0 : d ≠ 0 := by
        rintro rfl
        exact Nat.not_prime_zero (by simpa using hp)
      have hmem : d.sqrt ∈ d.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, Dvd.intro _ (by rw [← pow_two]; exact hs), hd0⟩
      exact ⟨hp, hs, by rwa [hcell _ hmem]⟩
  have hm : (Squarefree d ∧ d ^ 641 ≤ n ^ 362) ↔ (Squarefree d ∧ d ^ 641 ≤ n' ^ 362) :=
    ⟨fun ⟨h1, h2⟩ => ⟨h1, (helig h1).mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (helig h1).mpr h2⟩⟩
  have hc : (n ≤ 1 ∨ d = 0 ∨ ∃ q ∈ d.primeFactors, q < sr2Z X ds4Theta) ↔
      (n' ≤ 1 ∨ d = 0 ∨ ∃ q ∈ d.primeFactors, q < sr2Z X ds4Theta) := by
    constructor
    · rintro (h | h | h)
      · omega
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · omega
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  unfold ds4Coeff
  rw [hmap]
  by_cases h0 : n ≤ 1 ∨ d = 0 ∨ ∃ q ∈ d.primeFactors, q < sr2Z X ds4Theta
  · rw [if_pos h0, if_pos (hc.mp h0)]
  · rw [if_neg h0, if_neg (fun h => h0 (hc.mpr h))]
    by_cases h1 : d = 1
    · rw [if_pos h1, if_pos h1]
    · rw [if_neg h1, if_neg h1, if_congr hm rfl rfl, if_congr hsq rfl rfl]

/-- The cell data of a fibre agree. -/
structure SameCells (X u q q' : ℕ) : Prop where
  base : ∀ p ∈ u.primeFactors, ds4Cell (u * q) p = ds4Cell (u * q') p
  top : ds4Cell (u * q) q = ds4Cell (u * q') q'
  root : dsRoot X q ↔ dsRoot X q'
  /-- The eligibility of the squarefree marks `e` and `e q` of `u q` is the same as for `u q'`. -/
  elig : ∀ e, e ∣ u → Squarefree e →
    ((e ^ 641 ≤ (u * q) ^ 362 ↔ e ^ 641 ≤ (u * q') ^ 362) ∧
      ((e * q) ^ 641 ≤ (u * q) ^ 362 ↔ (e * q') ^ 641 ≤ (u * q') ^ 362))

lemma not_dvd_of_top {u q : ℕ} (hu : 0 < u) (hq : q.Prime) (hlt : topPrime u < q) :
    ¬ q ∣ u := fun h =>
  (not_le_of_gt hlt) (le_topPrime (Nat.mem_primeFactors.mpr ⟨hq, h, hu.ne'⟩))

lemma coeff_mul_congr {τ : DSTable} {plus : Bool} {X u q q' e : ℕ} (hu : 0 < u) (he : e ∣ u)
    (hq : q.Prime) (hq' : q'.Prime)
    (hqu : topPrime u < q) (hqu' : topPrime u < q')
    (hZq : sr2Z X ds4Theta ≤ q) (hZq' : sr2Z X ds4Theta ≤ q') (hs : SameCells X u q q') :
    ds4Coeff τ plus X (u * q) (e * q) = ds4Coeff τ plus X (u * q') (e * q') := by
  have he0 : 0 < e := Nat.pos_of_dvd_of_pos he hu
  have hlt : ∀ p ∈ e.primeFactors, p < q := fun p hp =>
    (le_topPrime (Nat.primeFactors_mono he hu.ne' hp)).trans_lt hqu
  have hlt' : ∀ p ∈ e.primeFactors, p < q' := fun p hp =>
    (le_topPrime (Nat.primeFactors_mono he hu.ne' hp)).trans_lt hqu'
  have hqe : ¬ q ∣ e := fun h => not_dvd_of_top hu hq hqu (h.trans he)
  have hqe' : ¬ q' ∣ e := fun h => not_dvd_of_top hu hq' hqu' (h.trans he)
  -- the four conditions
  have hpf : (e * q).primeFactors = e.primeFactors ∪ {q} := by
    rw [Nat.primeFactors_mul he0.ne' hq.ne_zero, hq.primeFactors]
  have hpf' : (e * q').primeFactors = e.primeFactors ∪ {q'} := by
    rw [Nat.primeFactors_mul he0.ne' hq'.ne_zero, hq'.primeFactors]
  have hc0 : (u * q ≤ 1 ∨ e * q = 0 ∨ ∃ r ∈ (e * q).primeFactors, r < sr2Z X ds4Theta) ↔
      (u * q' ≤ 1 ∨ e * q' = 0 ∨ ∃ r ∈ (e * q').primeFactors, r < sr2Z X ds4Theta) := by
    have h1 : ¬ u * q ≤ 1 := by have := hq.two_le; nlinarith
    have h1' : ¬ u * q' ≤ 1 := by have := hq'.two_le; nlinarith
    have h2 : e * q ≠ 0 := (Nat.mul_pos he0 hq.pos).ne'
    have h2' : e * q' ≠ 0 := (Nat.mul_pos he0 hq'.pos).ne'
    have h3 : (∃ r ∈ (e * q).primeFactors, r < sr2Z X ds4Theta) ↔
        ∃ r ∈ e.primeFactors, r < sr2Z X ds4Theta := by
      rw [hpf]
      constructor
      · rintro ⟨r, hr, hrz⟩
        rcases mem_union.mp hr with hr | hr
        · exact ⟨r, hr, hrz⟩
        · rw [mem_singleton.mp hr] at hrz
          exact absurd hrz (not_lt.mpr hZq)
      · rintro ⟨r, hr, hrz⟩
        exact ⟨r, mem_union_left _ hr, hrz⟩
    have h3' : (∃ r ∈ (e * q').primeFactors, r < sr2Z X ds4Theta) ↔
        ∃ r ∈ e.primeFactors, r < sr2Z X ds4Theta := by
      rw [hpf']
      constructor
      · rintro ⟨r, hr, hrz⟩
        rcases mem_union.mp hr with hr | hr
        · exact ⟨r, hr, hrz⟩
        · rw [mem_singleton.mp hr] at hrz
          exact absurd hrz (not_lt.mpr hZq')
      · rintro ⟨r, hr, hrz⟩
        exact ⟨r, mem_union_left _ hr, hrz⟩
    simp only [h1, h1', h2, h2', false_or, h3, h3']
  have hone : e * q ≠ 1 := fun h => hq.one_lt.ne' (Nat.eq_one_of_mul_eq_one_left h)
  have hone' : e * q' ≠ 1 := fun h => hq'.one_lt.ne' (Nat.eq_one_of_mul_eq_one_left h)
  have hsqf : Squarefree (e * q) ↔ Squarefree (e * q') := by
    rw [Nat.squarefree_mul_iff, Nat.squarefree_mul_iff]
    have hc : Nat.Coprime e q :=
      (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqe))
    have hc' : Nat.Coprime e q' :=
      (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq').mpr hqe'))
    constructor
    · rintro ⟨-, h1, -⟩
      exact ⟨hc', h1, hq'.squarefree⟩
    · rintro ⟨-, h1, -⟩
      exact ⟨hc, h1, hq.squarefree⟩
  have hnum : (e * q).primeFactorsList.map (ds4Cell (u * q)) =
      (e * q').primeFactorsList.map (ds4Cell (u * q')) := by
    rw [pfl_mul_top he0 hq hlt, pfl_mul_top he0 hq' hlt', List.map_append, List.map_append]
    congr 1
    · exact List.map_congr_left fun p hp => hs.base p (Nat.primeFactors_mono he hu.ne'
        (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp))
    · simp [hs.top]
  have hprime : ((e * q).Prime ∧ dsRoot X (e * q)) ↔ ((e * q').Prime ∧ dsRoot X (e * q')) := by
    rw [Nat.prime_mul_iff, Nat.prime_mul_iff]
    constructor
    · rintro ⟨h | h, hr⟩
      · exact absurd h.2 hq.one_lt.ne'
      · obtain ⟨-, rfl⟩ := h
        rw [one_mul] at hr ⊢
        exact ⟨Or.inr ⟨hq', rfl⟩, hs.root.mp hr⟩
    · rintro ⟨h | h, hr⟩
      · exact absurd h.2 hq'.one_lt.ne'
      · obtain ⟨-, rfl⟩ := h
        rw [one_mul] at hr ⊢
        exact ⟨Or.inr ⟨hq, rfl⟩, hs.root.mpr hr⟩
  have hsquare {r : ℕ} (hr : r.Prime) (hre : ¬ r ∣ e) :
      ¬ ((e * r).sqrt.Prime ∧ (e * r).sqrt ^ 2 = e * r) := by
    rintro ⟨hp, hs2⟩
    have hrdvd : r ∣ (e * r).sqrt ^ 2 := by rw [hs2]; exact dvd_mul_left r e
    have hrs : r = (e * r).sqrt :=
      (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hrdvd)
    rw [← hrs, pow_two] at hs2
    have : r = e := Nat.eq_of_mul_eq_mul_right hr.pos hs2
    exact hre (this ▸ dvd_refl r)
  unfold ds4Coeff
  by_cases h0 : u * q ≤ 1 ∨ e * q = 0 ∨ ∃ r ∈ (e * q).primeFactors, r < sr2Z X ds4Theta
  · rw [if_pos h0, if_pos (hc0.mp h0)]
  · rw [if_neg h0, if_neg (fun h => h0 (hc0.mpr h)), if_neg hone, if_neg hone', hnum]
    have hs1 : ¬ ((e * q).sqrt.Prime ∧ (e * q).sqrt ^ 2 = e * q ∧
        2 * (ds4Cell (u * q) (e * q).sqrt + 1) ≤ 362) := fun h => hsquare hq hqe ⟨h.1, h.2.1⟩
    have hs1' : ¬ ((e * q').sqrt.Prime ∧ (e * q').sqrt ^ 2 = e * q' ∧
        2 * (ds4Cell (u * q') (e * q').sqrt + 1) ≤ 362) := fun h => hsquare hq' hqe' ⟨h.1, h.2.1⟩
    rw [if_neg hs1, if_neg hs1']
    have hmark : (Squarefree (e * q) ∧ (e * q) ^ 641 ≤ (u * q) ^ 362) ↔
        (Squarefree (e * q') ∧ (e * q') ^ 641 ≤ (u * q') ^ 362) := by
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨hsqf.mp h1, ?_⟩
        have hse : Squarefree e := (Nat.squarefree_mul_iff.mp h1).2.1
        exact ((hs.elig e he hse).2).mp h2
      · rintro ⟨h1, h2⟩
        refine ⟨hsqf.mpr h1, ?_⟩
        have hse : Squarefree e := (Nat.squarefree_mul_iff.mp h1).2.1
        exact ((hs.elig e he hse).2).mpr h2
    rw [if_congr hmark rfl rfl]
    by_cases hp : (e * q).Prime ∧ dsRoot X (e * q)
    · rw [if_pos hp, if_pos (hprime.mp hp)]
    · rw [if_neg hp, if_neg (fun h => hp (hprime.mpr h))]

/-- On one fibre the weight is determined by the cell data. -/
lemma weight_level_eq {τ : DSTable} {plus : Bool} {X u q q' : ℕ} (hu0 : 0 < u)
    (hrough : srPhi (sr2Z X ds4Theta) u = 1) (hp : q.Prime) (hp' : q'.Prime)
    (hZ : sr2Z X ds4Theta ≤ q) (hZ' : sr2Z X ds4Theta ≤ q')
    (hI : u * q ∈ dsIv plus X) (hI' : u * q' ∈ dsIv plus X)
    (hqu : topPrime u < q) (hqu' : topPrime u < q') (hs : SameCells X u q q') :
    ds4W τ plus X (u * q) = ds4W τ plus X (u * q') := by
  have hn1 : 1 < u * q := by have := hp.two_le; nlinarith
  have hn1' : 1 < u * q' := by have := hp'.two_le; nlinarith
  rw [ds4W, if_pos hI, ds4W, if_pos hI', phi_mul_prime' hrough hp hZ, phi_mul_prime' hrough hp' hZ',
    sum_divisors_mul_prime hu0 hp (not_dvd_of_top hu0 hp hqu),
    sum_divisors_mul_prime hu0 hp' (not_dvd_of_top hu0 hp' hqu')]
  congr 1
  refine sum_congr rfl fun e he => ?_
  have hed := Nat.dvd_of_mem_divisors he
  rw [coeff_congr_n hn1 hn1' (fun p hp₀ => hs.base p (Nat.primeFactors_mono hed hu0.ne' hp₀))
      (fun hsqe => (hs.elig e hed hsqe).1),
    coeff_mul_congr hu0 hed hp hp' hqu hqu' hZ hZ' hs]

end Ds4Signs

end
end Goldbach
