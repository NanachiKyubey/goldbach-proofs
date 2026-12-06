import Goldbach.DoubleSieve4MeanAuxTuple

/-! # Double sieve 4, module M2m: squarefree rough numbers with prescribed cells

Squarefree rough numbers `d ≤ X` with prescribed sorted cells (`dset`, as in `DoubleSieveMeanAuxDset`),
and, new for marks of any length, the generic tuple identity `tupleBox_eq_dsum`: for a sorted cell
list `b` with box top at most `641`, the ordered tuples of distinct primes avoiding `seen` sum to
`dsSym b` times the sum over the `d ∈ dset X b` without a prime of `seen`. The induction removes the
first cell `c`: each `d` arises from `count c b` pairs `(q, d / q)` (`dsum_cons`). This replaces the
unrolled `dsum_one/two/three` and `tupleBox_eq_one/two/three` of DS. -/

namespace Goldbach.Ds4M2m

open Finset
open SieveRange2Mean (primeExponent)
open SieveRangeMean (phi_eq_one_iff)
open scoped Classical

noncomputable section

/-- Squarefree rough numbers up to `X` whose sorted cells equal `b`. -/
def dset (X : ℕ) (b : List ℕ) : Finset ℕ :=
  (Icc 1 (X)).filter fun d => Squarefree d ∧ srPhi (sr2Z X ds4Theta) d = 1 ∧
    d.primeFactorsList.map (ds4Cell X) = b

lemma prod_pfl_of_sorted {l : List ℕ} (hp : ∀ q ∈ l, q.Prime) (hs : l.Pairwise (· ≤ ·)) :
    (l.prod).primeFactorsList = l :=
  DsM1.sublist_prod_primeFactorsList hs hp (List.Sublist.refl l)

lemma mem_dset_of_list {X : ℕ} {l : List ℕ} (hp : ∀ q ∈ l, q.Prime) (hs : l.Pairwise (· < ·))
    (hZ : ∀ q ∈ l, sr2Z X ds4Theta ≤ q) (hsmall : l.prod ≤ X) :
    l.prod ∈ dset X (l.map (ds4Cell X)) := by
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
    (∀ q ∈ d.primeFactorsList, q.Prime ∧ sr2Z X ds4Theta ≤ q ∧ q ≤ X) ∧
    d.primeFactorsList.map (ds4Cell X) = b ∧ d.primeFactorsList.prod = d := by
  obtain ⟨hI, hsq, hphi, hcell⟩ := mem_filter.mp hd
  obtain ⟨h1, h2⟩ := mem_Icc.mp hI
  have h0 : d ≠ 0 := by omega
  have hnd := (Nat.squarefree_iff_nodup_primeFactorsList h0).mp hsq
  refine ⟨?_, fun q hq => ⟨Nat.prime_of_mem_primeFactorsList hq, ?_, ?_⟩, hcell,
    Nat.prod_primeFactorsList h0⟩
  · exact List.sortedLT_iff_pairwise.mp ((Nat.primeFactorsList_sorted d).sortedLT_of_nodup hnd)
  · exact (phi_eq_one_iff.mp hphi).2 q (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hq)
  · exact (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactorsList hq)).trans h2

lemma mem_cellPrimes_of {X b q : ℕ} (hp : q.Prime) (hZ : sr2Z X ds4Theta ≤ q) (hq : q ≤ X)
    (hc : ds4Cell X q = b) : q ∈ cellPrimes X b :=
  mem_filter.mpr ⟨mem_Icc.mpr ⟨hZ, by unfold Y; omega⟩, hp, hc⟩

lemma cellPrimes_props {X b q : ℕ} (hq : q ∈ cellPrimes X b) :
    q.Prime ∧ sr2Z X ds4Theta ≤ q ∧ ds4Cell X q = b := by
  obtain ⟨hI, hp, hc⟩ := mem_filter.mp hq
  exact ⟨hp, (mem_Icc.mp hI).1, hc⟩

/-! ### The generic tuple identity -/

lemma perm_pfl_mul {q m : ℕ} (hq : q.Prime) (hm : m ≠ 0) :
    (q * m).primeFactorsList.Perm (q :: m.primeFactorsList) := by
  have h := Nat.perm_primeFactorsList_mul hq.ne_zero hm
  rw [Nat.primeFactorsList_prime hq, List.singleton_append] at h
  exact h

lemma dset_nil {X : ℕ} (hX : 1 ≤ X) : dset X [] = {1} := by
  ext d
  simp only [dset, mem_filter, mem_Icc, mem_singleton, List.map_eq_nil_iff,
    Nat.primeFactorsList_eq_nil]
  constructor
  · rintro ⟨⟨h1, -⟩, -, -, h0 | h1'⟩ <;> omega
  · rintro rfl
    exact ⟨⟨le_rfl, hX⟩, squarefree_one, phi_eq_one_iff.mpr ⟨one_pos, by simp⟩, Or.inr rfl⟩

lemma mul_mem_dset {X c q d : ℕ} {b' : List ℕ} (hX : 1 < X)
    (hpw : (c :: b').Pairwise (· ≤ ·)) (htop : boxTop (c :: b') ≤ 641)
    (hq : q ∈ cellPrimes X c) (hd : d ∈ dset X b') (hqd : q ∉ d.primeFactorsList) :
    q * d ∈ dset X (c :: b') ∧ (q * d).primeFactorsList.Perm (q :: d.primeFactorsList) := by
  obtain ⟨hqp, hZq, hcq⟩ := cellPrimes_props hq
  obtain ⟨hI, hsq, hphi, hcell⟩ := mem_filter.mp hd
  have hd0 : d ≠ 0 := by have := (mem_Icc.mp hI).1; omega
  have hperm := perm_pfl_mul hqp hd0
  have hqd0 : 0 < q * d := Nat.mul_pos hqp.pos (Nat.pos_of_ne_zero hd0)
  have hcells : (q * d).primeFactorsList.map (ds4Cell X) = c :: b' := by
    have h1 : ((q * d).primeFactorsList.map (ds4Cell X)).Perm (c :: b') := by
      have := hperm.map (ds4Cell X)
      rwa [List.map_cons, hcq, hcell] at this
    exact List.Perm.eq_of_sortedLE (List.sortedLE_iff_pairwise.mpr (cells_sorted hX _))
      (List.sortedLE_iff_pairwise.mpr hpw) h1
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hqd0, ?_⟩, ?_, ?_, hcells⟩, hperm⟩
  · exact le_X_of_boxTop hX hqd0 (by rw [hcells]; exact htop)
  · rw [Nat.squarefree_iff_nodup_primeFactorsList hqd0.ne']
    refine hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hqd, ?_⟩)
    exact (Nat.squarefree_iff_nodup_primeFactorsList hd0).mp hsq
  · refine phi_eq_one_iff.mpr ⟨hqd0, fun r hr => ?_⟩
    rw [Nat.primeFactors_mul hqp.ne_zero hd0, Finset.mem_union] at hr
    rcases hr with hr | hr
    · rw [Nat.Prime.primeFactors hqp, Finset.mem_singleton] at hr
      rw [hr]
      exact hZq
    · exact (phi_eq_one_iff.mp hphi).2 r hr

lemma div_mem_dset {X c q d : ℕ} {b' : List ℕ} (hX : 1 < X)
    (hpw : (c :: b').Pairwise (· ≤ ·)) (hd : d ∈ dset X (c :: b'))
    (hq : q ∈ d.primeFactorsList) (hcq : ds4Cell X q = c) :
    d / q ∈ dset X b' ∧ q ∉ (d / q).primeFactorsList ∧
      d.primeFactorsList.Perm (q :: (d / q).primeFactorsList) ∧ q * (d / q) = d := by
  obtain ⟨hI, hsq, hphi, hcell⟩ := mem_filter.mp hd
  have hd0 : d ≠ 0 := by have := (mem_Icc.mp hI).1; omega
  have hqp := Nat.prime_of_mem_primeFactorsList hq
  have hqd := Nat.dvd_of_mem_primeFactorsList hq
  have hmul : q * (d / q) = d := Nat.mul_div_cancel' hqd
  have hm0 : d / q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hmul
    exact hd0 hmul.symm
  have hperm : d.primeFactorsList.Perm (q :: (d / q).primeFactorsList) := by
    have := perm_pfl_mul hqp hm0
    rwa [hmul] at this
  have hnd : (q :: (d / q).primeFactorsList).Nodup :=
    hperm.nodup_iff.mp ((Nat.squarefree_iff_nodup_primeFactorsList hd0).mp hsq)
  have hcells : (d / q).primeFactorsList.map (ds4Cell X) = b' := by
    have h1 : (c :: b').Perm (c :: (d / q).primeFactorsList.map (ds4Cell X)) := by
      have := hperm.map (ds4Cell X)
      rwa [hcell, List.map_cons, hcq] at this
    exact List.Perm.eq_of_sortedLE (List.sortedLE_iff_pairwise.mpr (cells_sorted hX _))
      (List.sortedLE_iff_pairwise.mpr (List.pairwise_cons.mp hpw).2)
      ((List.perm_cons c).mp h1).symm
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm0, ?_⟩, ?_, ?_, hcells⟩,
    (List.nodup_cons.mp hnd).1, hperm, hmul⟩
  · exact (Nat.div_le_self d q).trans (mem_Icc.mp hI).2
  · exact Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd hqd) hsq
  · refine phi_eq_one_iff.mpr ⟨Nat.pos_of_ne_zero hm0, fun r hr => ?_⟩
    exact (phi_eq_one_iff.mp hphi).2 r (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hqd) hd0 hr)

/-- Each `d` with first cell `c` arises from `count c b' + 1` pairs `(q, d / q)`. -/
lemma dsum_cons {X : ℕ} (hX : 1 < X) (G : ℕ → ℝ) {c : ℕ} {b' : List ℕ}
    (hpw : (c :: b').Pairwise (· ≤ ·)) (htop : boxTop (c :: b') ≤ 641) (seen : List ℕ)
    (acc : ℕ) :
    ∑ q ∈ (cellPrimes X c).filter (fun q => q ∉ seen),
      ∑ d ∈ (dset X b').filter (fun d => ∀ r ∈ q :: seen, r ∉ d.primeFactorsList),
        G (acc * q * d) =
    ((b'.count c + 1 : ℕ) : ℝ) *
      ∑ d ∈ (dset X (c :: b')).filter (fun d => ∀ r ∈ seen, r ∉ d.primeFactorsList),
        G (acc * d) := by
  set D := (dset X (c :: b')).filter (fun d => ∀ r ∈ seen, r ∉ d.primeFactorsList) with hD
  have hcard : ∀ d ∈ D, ((d.primeFactorsList.toFinset).filter (fun q => ds4Cell X q = c)).card =
      b'.count c + 1 := by
    intro d hd
    obtain ⟨hI, hsq, -, hcell⟩ := mem_filter.mp (mem_filter.mp hd).1
    have hd0 : d ≠ 0 := by have := (mem_Icc.mp hI).1; omega
    rw [card_filter_toFinset _ _ _ ((Nat.squarefree_iff_nodup_primeFactorsList hd0).mp hsq),
      hcell, List.count_cons_self]
  have hR : ((b'.count c + 1 : ℕ) : ℝ) * ∑ d ∈ D, G (acc * d) =
      ∑ d ∈ D, ∑ _q ∈ (d.primeFactorsList.toFinset).filter (fun q => ds4Cell X q = c),
        G (acc * d) := by
    rw [mul_sum]
    refine sum_congr rfl fun d hd => ?_
    rw [sum_const, hcard d hd, nsmul_eq_mul]
  have hL : ∀ q ∈ (cellPrimes X c).filter (fun q => q ∉ seen),
      ∑ d ∈ (dset X b').filter (fun d => ∀ r ∈ q :: seen, r ∉ d.primeFactorsList),
        G (acc * q * d) =
      ∑ e ∈ ((dset X b').filter (fun d => ∀ r ∈ q :: seen, r ∉ d.primeFactorsList)).image
        (q * ·), G (acc * e) := by
    intro q hq
    have hq0 : 0 < q := (prime_of_mem_cellPrimes (mem_filter.mp hq).1).pos
    rw [sum_image fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq0 h]
    exact sum_congr rfl fun d _ => by rw [mul_assoc]
  rw [sum_congr rfl hL, hR]
  refine Finset.sum_comm' (f := fun (_ : ℕ) (e : ℕ) => G (acc * e)) ?_
  intro q e
  constructor
  · rintro ⟨hq, he⟩
    obtain ⟨hqC, hqs⟩ := mem_filter.mp hq
    obtain ⟨d, hd, rfl⟩ := mem_image.mp he
    obtain ⟨hdD, hav⟩ := mem_filter.mp hd
    have hqd : q ∉ d.primeFactorsList := hav q List.mem_cons_self
    obtain ⟨hmem, hperm⟩ := mul_mem_dset hX hpw htop hqC hdD hqd
    refine ⟨mem_filter.mpr ⟨List.mem_toFinset.mpr (hperm.symm.subset List.mem_cons_self),
        (cellPrimes_props hqC).2.2⟩, mem_filter.mpr ⟨hmem, fun r hr hrq => ?_⟩⟩
    rcases List.mem_cons.mp (hperm.subset hrq) with h | h
    · exact hqs (h ▸ hr)
    · exact hav r (List.mem_cons_of_mem _ hr) h
  · rintro ⟨hq, he⟩
    obtain ⟨heD, hav⟩ := mem_filter.mp he
    obtain ⟨hqe, hcq⟩ := mem_filter.mp hq
    have hqe' := List.mem_toFinset.mp hqe
    obtain ⟨hdiv, hqn, hperm, hmul⟩ := div_mem_dset hX hpw heD hqe' hcq
    obtain ⟨hI, -, hphi, -⟩ := mem_filter.mp heD
    have hqp := Nat.prime_of_mem_primeFactorsList hqe'
    refine ⟨mem_filter.mpr ⟨?_, fun hs => hav q hs hqe'⟩, mem_image.mpr ⟨e / q, ?_, hmul⟩⟩
    · refine mem_cellPrimes_of hqp ?_ ?_ hcq
      · exact (phi_eq_one_iff.mp hphi).2 q (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hqe')
      · exact (Nat.le_of_mem_primeFactorsList hqe').trans (mem_Icc.mp hI).2
    · refine mem_filter.mpr ⟨hdiv, fun r hr hrd => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hqn hrd
      · exact hav r hr (hperm.symm.subset (List.mem_cons_of_mem _ hrd))

/-- The generic tuple identity: ordered tuples of distinct primes in the sorted cells `b`, avoiding
`seen`, against `dsSym b` times the squarefree rough numbers with cells `b` avoiding `seen`. -/
lemma tupleBox_eq_dsum {X : ℕ} (hX : 1 < X) (G : ℕ → ℝ) :
    ∀ (b : List ℕ), b.Pairwise (· ≤ ·) → boxTop b ≤ 641 → ∀ (seen : List ℕ) (acc : ℕ),
      tupleBox X G b seen acc = (dsSym b : ℝ) *
        ∑ d ∈ (dset X b).filter (fun d => ∀ r ∈ seen, r ∉ d.primeFactorsList), G (acc * d)
  | [], _, _, seen, acc => by
    rw [dset_nil hX.le, tupleBox]
    have h1 : ({1} : Finset ℕ).filter (fun d => ∀ r ∈ seen, r ∉ d.primeFactorsList) = {1} := by
      rw [filter_singleton, if_pos (by simp)]
    rw [h1, sum_singleton, mul_one]
    simp [dsSym]
  | c :: b', hpw, htop, seen, acc => by
    have hpw' := (List.pairwise_cons.mp hpw).2
    have htop' : boxTop b' ≤ 641 := by rw [boxTop_cons] at htop; omega
    rw [tupleBox]
    rw [sum_congr rfl fun q _ => tupleBox_eq_dsum hX G b' hpw' htop' (q :: seen) (acc * q)]
    rw [← mul_sum, dsum_cons hX G hpw htop seen acc, dsSym_cons, Nat.cast_mul]
    ring

/-- The cell sums of a mark box. -/
lemma dsum_eq {X : ℕ} (hX : 1 < X) {b : List ℕ} (hb : b ∈ ds4MarkBoxes) (G : ℕ → ℝ) :
    ∑ d ∈ dset X b, G d = tupleBox X G b [] 1 / dsSym b := by
  obtain ⟨-, -, -, htop, hpw⟩ := markBoxes_props hb
  rw [eq_div_iff (sym_pos b).ne', tupleBox_eq_dsum hX G b hpw (by unfold boxTop; omega) [] 1,
    filter_true_of_mem (fun d _ => by simp)]
  simp only [one_mul]
  ring

end
end Goldbach.Ds4M2m
