import Goldbach.DoubleSieve4MeanAuxSort

/-! # Double sieve 4, module M2m: ordered prime tuples and symmetry factors

The generic part of `DoubleSieveMeanAuxTuple` (ordered tuples of distinct primes in fixed cells), and,
new, the recursion `dsSym (c :: l) = (count c l + 1) · dsSym l` of the frozen symmetry factor, which
replaces the pair and triple symmetrizations of DS (marks now have up to four cells). Also the
exponent bound of a product by its box top and the monotonicity of cells (moved here from
`…Mark`/`…Cells`). -/

namespace Goldbach.Ds4M2m

open Finset
open SieveRange2Mean (primeExponent primeExponent_le_iff)
open scoped Classical

noncomputable section

/-- Ordered tuples of distinct cell primes, accumulating their product. -/
def tupleBox (X : ℕ) (G : ℕ → ℝ) : List ℕ → List ℕ → ℕ → ℝ
  | [], _, acc => G acc
  | b :: bs, seen, acc => ∑ q ∈ (cellPrimes X b).filter (fun q => q ∉ seen),
      tupleBox X G bs (q :: seen) (acc * q)

lemma primeExponent_mul {X a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    primeExponent X (a * b) = primeExponent X a + primeExponent X b := by
  unfold primeExponent
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_div]

lemma primeExponent_one (X : ℕ) : primeExponent X 1 = 0 := by simp [primeExponent]

lemma prime_of_mem_cellPrimes {X b q : ℕ} (hq : q ∈ cellPrimes X b) : q.Prime :=
  (mem_filter.mp hq).2.1

lemma primeBox_eq_tupleBox {X : ℕ} (g : ℝ → ℝ) :
    ∀ (bs seen : List ℕ) (acc : ℕ), 0 < acc →
      ds4PrimeBox X g bs seen (1 - primeExponent X acc) / acc =
        tupleBox X (fun m => g (1 - primeExponent X m) / m) bs seen acc
  | [], _, _, _ => rfl
  | b :: bs, seen, acc, hacc => by
    rw [primeBox_cons, tupleBox, sum_div]
    refine sum_congr rfl fun q hq => ?_
    have hq0 : 0 < q := (prime_of_mem_cellPrimes (mem_filter.mp hq).1).pos
    rw [← primeBox_eq_tupleBox g bs (q :: seen) (acc * q) (Nat.mul_pos hacc hq0),
      primeExponent_mul hacc hq0, Nat.cast_mul, div_div, mul_comm (q : ℝ),
      show 1 - primeExponent X acc - primeExponent X q =
        1 - (primeExponent X acc + primeExponent X q) by ring]

lemma primeBox_eq_tupleBox_one (X : ℕ) (g : ℝ → ℝ) (bs : List ℕ) :
    ds4PrimeBox X g bs [] 1 = tupleBox X (fun m => g (1 - primeExponent X m) / m) bs [] 1 := by
  have h := primeBox_eq_tupleBox (X := X) g bs [] 1 one_pos
  rwa [primeExponent_one, sub_zero, Nat.cast_one, div_one] at h

lemma cellPrimes_lt {X b b' q q' : ℕ} (hX : 1 < X) (hbb : b < b') (hq : q ∈ cellPrimes X b)
    (hq' : q' ∈ cellPrimes X b') : q < q' := by
  by_contra! hle
  have h1 := cell_mono X (prime_of_mem_cellPrimes hq').pos hle hX
  rw [(mem_filter.mp hq).2.2, (mem_filter.mp hq').2.2] at h1
  omega


/-! ### The symmetry factor -/

lemma dsSym_eq (l : List ℕ) : dsSym l = ∏ v ∈ l.toFinset, (l.count v).factorial := by
  have h : l.toFinset = l.dedup.toFinset := by
    ext v
    simp
  rw [h, List.prod_toFinset _ (List.nodup_dedup l)]
  rfl

lemma dsSym_cons (c : ℕ) (l : List ℕ) : dsSym (c :: l) = (l.count c + 1) * dsSym l := by
  rw [dsSym_eq, dsSym_eq, List.toFinset_cons]
  by_cases hc : c ∈ l
  · have hmem : c ∈ l.toFinset := List.mem_toFinset.mpr hc
    rw [Finset.insert_eq_of_mem hmem, ← Finset.mul_prod_erase _ _ hmem,
      ← Finset.mul_prod_erase _ _ hmem, List.count_cons_self, Nat.factorial_succ, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun v hv => ?_
    have hvc : v ≠ c := Finset.ne_of_mem_erase hv
    simp [Ne.symm hvc]
  · have hmem : c ∉ l.toFinset := fun h => hc (List.mem_toFinset.mp h)
    rw [Finset.prod_insert hmem, List.count_cons_self, List.count_eq_zero_of_not_mem hc]
    simp only [zero_add, Nat.factorial_one, one_mul]
    refine Finset.prod_congr rfl fun v hv => ?_
    have hvc : v ≠ c := fun h => hmem (h ▸ hv)
    simp [Ne.symm hvc]

lemma dsSym_pos (l : List ℕ) : 0 < dsSym l := by
  rw [dsSym_eq]
  exact Finset.prod_pos fun v _ => Nat.factorial_pos _

lemma sym_pos (b : List ℕ) : (0 : ℝ) < dsSym b := by exact_mod_cast dsSym_pos b

/-! ### Exponents of products and sorted cells -/

lemma pe_le_boxTop {X : ℕ} (hX : 1 < X) : ∀ l : List ℕ, (∀ p ∈ l, 0 < p) →
    primeExponent X l.prod ≤ (boxTop (l.map (ds4Cell X)) : ℝ) / 641
  | [], _ => by simp [primeExponent, boxTop]
  | p :: l, h => by
    have hp := h p List.mem_cons_self
    have hl : ∀ q ∈ l, 0 < q := fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hprod : 0 < l.prod := List.prod_pos hl
    rw [List.prod_cons, primeExponent_mul hp hprod, List.map_cons, boxTop_cons]
    have ih := pe_le_boxTop hX l hl
    have hcell := ((cell_eq_iff hX hp).mp rfl).2
    push_cast
    linarith

/-- A positive integer whose cells have box top at most `641` is at most `X`. -/
lemma le_X_of_boxTop {X d : ℕ} (hX : 1 < X) (hd : 0 < d)
    (htop : boxTop (d.primeFactorsList.map (ds4Cell X)) ≤ 641) : d ≤ X := by
  have h := pe_le_boxTop hX d.primeFactorsList
    (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).pos)
  rw [Nat.prod_primeFactorsList hd.ne'] at h
  have htop' : (boxTop (d.primeFactorsList.map (ds4Cell X)) : ℝ) ≤ 641 := by exact_mod_cast htop
  have hx : 1 < x X := by unfold x; exact_mod_cast hX
  have h1 : primeExponent X d ≤ 1 := by linarith
  have h2 := (primeExponent_le_iff hx hd).mp h1
  rw [Real.rpow_one] at h2
  unfold x at h2
  exact_mod_cast h2

lemma cells_sorted {X : ℕ} (hX : 1 < X) (d : ℕ) :
    (d.primeFactorsList.map (ds4Cell X)).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]
  exact (List.sortedLE_iff_pairwise.mp (Nat.primeFactorsList_sorted d)).imp_of_mem
    fun ha _ hab => cell_mono X (Nat.prime_of_mem_primeFactorsList ha).pos hab hX

/-- The number of entries of a duplicate-free list in a fibre of `f`. -/
lemma card_filter_toFinset (f : ℕ → ℕ) (c : ℕ) : ∀ p : List ℕ, p.Nodup →
    ((p.toFinset).filter (fun q => f q = c)).card = (p.map f).count c
  | [], _ => by simp
  | a :: p, hnd => by
    have ha : a ∉ p := (List.nodup_cons.mp hnd).1
    have ih := card_filter_toFinset f c p (List.nodup_cons.mp hnd).2
    rw [List.toFinset_cons, Finset.filter_insert, List.map_cons, List.count_cons]
    by_cases h : f a = c
    · rw [if_pos h, Finset.card_insert_of_notMem, ih]
      · simp [h]
      · intro hm
        exact ha (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    · rw [if_neg h, ih]
      simp [h]

end
end Goldbach.Ds4M2m
