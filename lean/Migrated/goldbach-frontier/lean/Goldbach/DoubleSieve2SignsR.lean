import Goldbach.DoubleSieve2SignsMark

/-! # Double sieve 2, module M2s: size and support of the overshoot weight `ds2R = ds2R2 + ds2R5`

* the trapezoid `dsRw` (reused);
* `ds2RNum`, `ds2Psi`: nonnegative, bounded (`≤ 16 + 2·256 = 528` on two factors, `≤ 156 + 5·256 = 1436`
  on five), invariant under permutations of the factors;
* the ordered factorizations of `n` into two (resp. five) primes: at most `2! = 2` (resp. `5! = 120`),
  exactly that many for a squarefree product of that many primes, none if the number of prime
  factors differs;
* `ds2_R_basic_of`. -/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

namespace Ds2Signs

open SieveRangeMean (phi_eq_one_iff)

/-! ### Sums over sublists -/

lemma sum_flatMap_pair {α : Type*} (g : List α → ℤ) (a : α) (L : List (List α)) :
    ((L.flatMap fun x => [x, a :: x]).map g).sum =
      (L.map g).sum + (L.map (fun x => g (a :: x))).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      List.map_nil, List.sum_nil, add_zero] at ih ⊢
    rw [ih]
    ring

lemma sum_sublists_cons {α : Type*} (g : List α → ℤ) (a : α) (l : List α) :
    ((a :: l).sublists.map g).sum =
      (l.sublists.map g).sum + (l.sublists.map (fun x => g (a :: x))).sum := by
  rw [List.sublists_cons, List.bind_eq_flatMap]
  exact sum_flatMap_pair g a _

/-- A function vanishing on `[]` and bounded by `B` sums over the sublists to at most
`B (2^|l| - 1)` in absolute value. -/
lemma sublists_sum_abs_le {α : Type*} (g : List α → ℤ) (B : ℤ) (h0 : g [] = 0)
    (hg : ∀ S, |g S| ≤ B) (l : List α) :
    |(l.sublists.map g).sum| ≤ B * (2 ^ l.length - 1) := by
  induction l with
  | nil => simp [h0]
  | cons a l ih =>
    rw [sum_sublists_cons, List.length_cons]
    have h2 : |(l.sublists.map (fun x => g (a :: x))).sum| ≤ B * 2 ^ l.length := by
      have := abs_list_sum_le l.sublists (fun x => g (a :: x)) B (fun x => hg _)
      rw [List.length_sublists] at this
      push_cast at this
      linarith
    calc |(l.sublists.map g).sum + (l.sublists.map (fun x => g (a :: x))).sum|
        ≤ |(l.sublists.map g).sum| + |(l.sublists.map (fun x => g (a :: x))).sum| :=
          abs_add_le _ _
      _ ≤ B * (2 ^ l.length - 1) + B * 2 ^ l.length := add_le_add ih h2
      _ = B * (2 ^ (l.length + 1) - 1) := by ring

/-! ### Size of the marks and of `ds2Poly` -/

lemma markValue_nil (τ : DSTable) (plus : Bool) (v : List (ℕ × ℕ)) :
    ds2MarkValue τ plus v [] = 0 := by
  unfold ds2MarkValue
  simp only [List.map_nil, ds2Num_nil]
  split_ifs <;> simp

lemma markValue_abs_le {τ : DSTable} (hτ : ds2TableOK τ) (plus : Bool) (v S : List (ℕ × ℕ)) :
    |ds2MarkValue τ plus v S| ≤ 500000000 := by
  have ha := ds2Num_abs_le hτ (S.map Prod.fst)
  have ha' := abs_le.mp ha
  unfold ds2MarkValue
  dsimp only
  split_ifs
  · exact ha
  · simp
  · rw [abs_le]
    constructor
    · exact (le_min ha'.1 (by norm_num))
    · exact (min_le_left _ _).trans ha'.2
  · rw [abs_le]
    constructor
    · exact ha'.1.trans (le_max_left _ _)
    · exact max_le ha'.2 (by norm_num)

lemma ds2Poly_sub_abs_le {τ : DSTable} (hτ : ds2TableOK τ) (plus : Bool) (v : List (ℕ × ℕ)) :
    |ds2Poly τ plus v - 100000000| ≤ 500000000 * (2 ^ v.length - 1) := by
  have h := sublists_sum_abs_le (ds2MarkValue τ plus v) 500000000 (markValue_nil τ plus v)
    (markValue_abs_le hτ plus v) v
  unfold ds2Poly
  have e : (ds2Q : ℤ) = 100000000 := rfl
  rw [e]
  simpa using h

lemma elig_nil (τ : DSTable) (n : ℕ) : elig τ n [] = 0 := by
  unfold elig
  simp [ds2Num_nil]

lemma elig_abs_le {τ : DSTable} (hτ : ds2TableOK τ) (n : ℕ) (l : List ℕ) :
    |elig τ n l| ≤ 500000000 := by
  unfold elig
  split_ifs
  · exact ds2Num_abs_le hτ _
  · simp

lemma elig_sum_abs_le {τ : DSTable} (hτ : ds2TableOK τ) (n : ℕ) :
    |((primeList n).sublists.map (elig τ n)).sum| ≤ 500000000 * (2 ^ (primeList n).length - 1) :=
  sublists_sum_abs_le (elig τ n) 500000000 (elig_nil τ n) (elig_abs_le hτ n) _

/-! ### The trapezoid -/

lemma dsRw_nonneg (X : ℕ) (n : ℝ) : 0 ≤ dsRw X n := le_max_left _ _

lemma dsRw_le_one (X : ℕ) (n : ℝ) : dsRw X n ≤ 1 :=
  max_le zero_le_one ((min_le_left _ _))

lemma dsRw_eq_one {X : ℕ} (hX : 0 < X) {n : ℝ} (h1 : x X / 4 ≤ n) (h2 : n ≤ x X / 2) :
    dsRw X n = 1 := by
  have hx : 0 < x X := by unfold x; exact_mod_cast hX
  have hd : 0 < x X / 1024 := by positivity
  unfold dsRw
  have hA : 1 ≤ (n - (x X / 4 - x X / 1024)) / (x X / 1024) := by
    rw [le_div_iff₀ hd]
    linarith
  have hB : 1 ≤ (x X / 2 + x X / 1024 - n) / (x X / 1024) := by
    rw [le_div_iff₀ hd]
    linarith
  rw [min_eq_left (le_min hA hB), max_eq_right zero_le_one]

lemma dsRw_support {X : ℕ} (hX : 0 < X) {n : ℝ} (h : dsRw X n ≠ 0) :
    x X / 4 - x X / 1024 < n ∧ n < x X / 2 + x X / 1024 := by
  have hx : 0 < x X := by unfold x; exact_mod_cast hX
  have hd : 0 < x X / 1024 := by positivity
  unfold dsRw at h
  have hpos : 0 < min 1 (min ((n - (x X / 4 - x X / 1024)) / (x X / 1024))
      ((x X / 2 + x X / 1024 - n) / (x X / 1024))) := by
    by_contra hle
    apply h
    rw [max_eq_left (not_lt.mp hle)]
  have h1 := (lt_min_iff.mp hpos).2
  have hA := (lt_min_iff.mp h1).1
  have hB := (lt_min_iff.mp h1).2
  rw [lt_div_iff₀ hd] at hA hB
  constructor <;> linarith

/-! ### `ds2RNum` and `ds2Psi` (any number `k` of factors) -/

lemma ds2RNum_nonneg (τ : DSTable) (k : ℕ) (cells : List ℕ) : 0 ≤ ds2RNum τ k cells := by
  unfold ds2RNum
  dsimp only
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

lemma ds2RNum_le {τ : DSTable} (hτ : ds2TableOK τ) (k : ℕ) (cells : List ℕ) :
    ds2RNum τ k cells ≤ 100000000 + 500000000 * (2 ^ k - 1) := by
  unfold ds2RNum
  dsimp only
  have hk : (0 : ℤ) ≤ 2 ^ k - 1 := by
    have : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    linarith
  split_ifs with h
  · apply max_le _ (by nlinarith)
    have h1 := ds2Poly_sub_abs_le hτ false
      ((cells.insertionSort (· ≤ ·)).map fun c => (c, 1))
    rw [List.length_map, h.1] at h1
    have h2 := (abs_le.mp h1).2
    linarith
  · nlinarith

lemma ds2RNum_perm (τ : DSTable) (k : ℕ) {c c' : List ℕ} (h : c.Perm c') :
    ds2RNum τ k c = ds2RNum τ k c' := by
  have hs : c.insertionSort (· ≤ ·) = c'.insertionSort (· ≤ ·) :=
    List.Perm.eq_of_sortedLE List.sortedLE_insertionSort List.sortedLE_insertionSort
      (((List.perm_insertionSort (· ≤ ·) c).trans h).trans
        (List.perm_insertionSort (· ≤ ·) c').symm)
  unfold ds2RNum
  simp only [hs]

lemma ds2Psi_perm (τ : DSTable) (X k : ℕ) {ts ts' : List ℝ} (h : ts.Perm ts') :
    ds2Psi τ X k ts = ds2Psi τ X k ts' := by
  unfold ds2Psi
  rw [ds2RNum_perm τ k (h.map (ds2CellX X)), h.countP_eq (fun t => decide (ds2Thin X t))]

lemma ds2Psi_nonneg (τ : DSTable) (X k : ℕ) (ts : List ℝ) : 0 ≤ ds2Psi τ X k ts := by
  unfold ds2Psi ds2RMax
  have := ds2RNum_nonneg τ k (ts.map (ds2CellX X))
  have h2 : (0 : ℝ) ≤ ((ts.countP fun t => decide (ds2Thin X t) : ℕ) : ℝ) := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ (ds2RNum τ k (ts.map (ds2CellX X)) : ℝ) := by exact_mod_cast this
  positivity

/-- `ψ ≤ (1 + 5·(2^k - 1)) + 256 k` on `k` factors: `16 + 512 = 528` for `k = 2`,
`156 + 1280 = 1436` for `k = 5`. -/
lemma ds2Psi_le {τ : DSTable} (hτ : ds2TableOK τ) (X k : ℕ) (ts : List ℝ) (hl : ts.length = k) :
    ds2Psi τ X k ts ≤ (1 + 5 * (2 ^ k - 1)) + 256 * k := by
  unfold ds2Psi ds2RMax
  have h1 : (ds2RNum τ k (ts.map (ds2CellX X)) : ℝ) ≤ 100000000 + 500000000 * (2 ^ k - 1) := by
    exact_mod_cast ds2RNum_le hτ k _
  have h2 : ((ts.countP fun t => decide (ds2Thin X t) : ℕ) : ℝ) ≤ k := by
    have := List.countP_le_length (p := fun t => decide (ds2Thin X t)) (l := ts)
    rw [hl] at this
    exact_mod_cast this
  have h3 : (ds2RNum τ k (ts.map (ds2CellX X)) : ℝ) / 100000000 ≤ 1 + 5 * (2 ^ k - 1) := by
    rw [div_le_iff₀ (by norm_num)]
    linarith
  nlinarith

lemma ds2Psi_le_two {τ : DSTable} (hτ : ds2TableOK τ) (X : ℕ) (ts : List ℝ) (hl : ts.length = 2) :
    ds2Psi τ X 2 ts ≤ 528 := by
  have := ds2Psi_le hτ X 2 ts hl
  norm_num at this
  linarith

lemma ds2Psi_le_five {τ : DSTable} (hτ : ds2TableOK τ) (X : ℕ) (ts : List ℝ) (hl : ts.length = 5) :
    ds2Psi τ X 5 ts ≤ 1436 := by
  have := ds2Psi_le hτ X 5 ts hl
  norm_num at this
  linarith

/-! ### Ordered factorizations into five primes -/

/-- Ordered five-tuples of prime factors of `n` with product `n`. -/
def tupleSet (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (n.primeFactors ×ˢ (n.primeFactors ×ˢ (n.primeFactors ×ˢ (n.primeFactors ×ˢ n.primeFactors)))).filter
    (fun t => t.1 * t.2.1 * t.2.2.1 * t.2.2.2.1 * t.2.2.2.2 = n)

def tupList (t : ℕ × ℕ × ℕ × ℕ × ℕ) : List ℕ := [t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2]

lemma tupList_injective : Function.Injective tupList := by
  intro t t' h
  obtain ⟨a, b, c, d, e⟩ := t
  obtain ⟨a', b', c', d', e'⟩ := t'
  simp only [tupList, List.cons.injEq, and_true] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  subst h1 h2 h3 h4 h5
  rfl

lemma mem_tupleSet {n : ℕ} {t : ℕ × ℕ × ℕ × ℕ × ℕ} :
    t ∈ tupleSet n ↔ (∀ p ∈ tupList t, p ∈ n.primeFactors) ∧ (tupList t).prod = n := by
  obtain ⟨a, b, c, d, e⟩ := t
  simp only [tupleSet, mem_filter, mem_product, tupList, List.mem_cons, List.mem_nil_iff,
    or_false, List.prod_cons, List.prod_nil, mul_one]
  constructor
  · rintro ⟨⟨ha, hb, hc, hd, he⟩, hp⟩
    refine ⟨?_, ?_⟩
    · rintro p (rfl | rfl | rfl | rfl | rfl) <;> assumption
    · rw [← hp]; ring
  · rintro ⟨hmem, hp⟩
    refine ⟨⟨hmem a (Or.inl rfl), hmem b (Or.inr (Or.inl rfl)),
      hmem c (Or.inr (Or.inr (Or.inl rfl))), hmem d (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      hmem e (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩, ?_⟩
    rw [← hp]; ring

lemma tupList_perm {n : ℕ} {t : ℕ × ℕ × ℕ × ℕ × ℕ} (ht : t ∈ tupleSet n) :
    (tupList t).Perm n.primeFactorsList := by
  obtain ⟨hmem, hp⟩ := mem_tupleSet.mp ht
  exact Nat.primeFactorsList_unique hp fun p hpm => Nat.prime_of_mem_primeFactors (hmem p hpm)

/-- Lists of length five that are permutations of the prime factor list give tuples. -/
lemma tuple_of_perm {n : ℕ} (hn : n ≠ 0) {l : List ℕ} (hl : l.Perm n.primeFactorsList)
    (h5 : l.length = 5) : ∃ t ∈ tupleSet n, tupList t = l := by
  match l, h5 with
  | [a, b, c, d, e], _ =>
    refine ⟨(a, b, c, d, e), ?_, rfl⟩
    rw [mem_tupleSet]
    refine ⟨fun p hp => ?_, ?_⟩
    · exact Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (hl.subset hp)
    · have := hl.prod_eq
      rw [Nat.prod_primeFactorsList hn] at this
      exact this

lemma card_tupleSet_le (n : ℕ) : (tupleSet n).card ≤ 120 := by
  rcases (tupleSet n).eq_empty_or_nonempty with h | ⟨t₀, ht₀⟩
  · rw [h]; simp
  · have hlen : n.primeFactorsList.length = 5 := by
      have := (tupList_perm ht₀).length_eq
      simpa [tupList] using this.symm
    have hsub : (tupleSet n).image tupList ⊆ n.primeFactorsList.permutations.toFinset := by
      intro l hl
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hl
      exact List.mem_toFinset.mpr (List.mem_permutations.mpr (tupList_perm ht))
    calc (tupleSet n).card = ((tupleSet n).image tupList).card :=
          (card_image_of_injective _ tupList_injective).symm
      _ ≤ n.primeFactorsList.permutations.toFinset.card := card_le_card hsub
      _ ≤ n.primeFactorsList.permutations.length := List.toFinset_card_le _
      _ = 120 := by rw [List.length_permutations, hlen]; rfl

lemma card_tupleSet_eq {n : ℕ} (hn : n ≠ 0) (hsq : Squarefree n) (h5 : n.primeFactors.card = 5) :
    (tupleSet n).card = 120 := by
  have hnd : n.primeFactorsList.Nodup := (Nat.squarefree_iff_nodup_primeFactorsList hn).mp hsq
  have hlen : n.primeFactorsList.length = 5 := by
    have := List.toFinset_card_of_nodup hnd
    rw [← h5]
    exact this.symm
  have himg : (tupleSet n).image tupList = n.primeFactorsList.permutations.toFinset := by
    ext l
    constructor
    · intro hl
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hl
      exact List.mem_toFinset.mpr (List.mem_permutations.mpr (tupList_perm ht))
    · intro hl
      have hperm := List.mem_permutations.mp (List.mem_toFinset.mp hl)
      obtain ⟨t, ht, rfl⟩ := tuple_of_perm hn hperm (by rw [hperm.length_eq, hlen])
      exact mem_image_of_mem _ ht
  calc (tupleSet n).card = ((tupleSet n).image tupList).card :=
        (card_image_of_injective _ tupList_injective).symm
    _ = n.primeFactorsList.permutations.toFinset.card := by rw [himg]
    _ = n.primeFactorsList.permutations.length :=
        List.toFinset_card_of_nodup (List.nodup_permutations _ hnd)
    _ = 120 := by rw [List.length_permutations, hlen]; rfl

/-- No ordered five-fold factorization unless `n` has exactly five prime factors with multiplicity. -/
lemma tupleSet_eq_empty {n : ℕ} (h : n.primeFactorsList.length ≠ 5) : tupleSet n = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun t ht => h ?_
  have := (tupList_perm ht).length_eq
  simpa [tupList] using this.symm

/-- The ordered sum of `ds2Ord5` as a sum over the tuples. -/
lemma ds2Ord5_eq (τ : DSTable) (X n : ℕ) :
    ds2Ord5 τ X n = ∑ t ∈ tupleSet n,
      (if sr2Z X ds2Theta ≤ min t.1 (min t.2.1 (min t.2.2.1 (min t.2.2.2.1 t.2.2.2.2))) then
        ds2Psi τ X 5 [(t.1 : ℝ), (t.2.1 : ℝ), (t.2.2.1 : ℝ), (t.2.2.2.1 : ℝ), (t.2.2.2.2 : ℝ)]
       else 0) := by
  unfold ds2Ord5 tupleSet
  rw [sum_filter]
  simp only [sum_product, ite_and]

lemma ds2Ord5_nonneg (τ : DSTable) (X n : ℕ) : 0 ≤ ds2Ord5 τ X n := by
  rw [ds2Ord5_eq]
  refine sum_nonneg fun t _ => ?_
  split_ifs
  · exact ds2Psi_nonneg _ _ _ _
  · exact le_rfl

lemma ds2Ord5_le {τ : DSTable} (hτ : ds2TableOK τ) (X n : ℕ) : ds2Ord5 τ X n ≤ 120 * 1436 := by
  rw [ds2Ord5_eq]
  calc _ ≤ ∑ _t ∈ tupleSet n, (1436 : ℝ) := by
        refine sum_le_sum fun t _ => ?_
        split_ifs
        · exact ds2Psi_le_five hτ X _ rfl
        · norm_num
    _ = ((tupleSet n).card : ℝ) * 1436 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 120 * 1436 := by
        have : ((tupleSet n).card : ℝ) ≤ 120 := by exact_mod_cast card_tupleSet_le n
        linarith

lemma ds2Ord5_eq_zero {τ : DSTable} (X : ℕ) {n : ℕ} (h : n.primeFactorsList.length ≠ 5) :
    ds2Ord5 τ X n = 0 := by
  rw [ds2Ord5_eq, tupleSet_eq_empty h, sum_empty]

/-! ### Ordered factorizations into two primes (the new case of Lemma P1′) -/

/-- Ordered pairs of prime factors of `n` with product `n`. -/
def pairSet (n : ℕ) : Finset (ℕ × ℕ) :=
  (n.primeFactors ×ˢ n.primeFactors).filter (fun t => t.1 * t.2 = n)

def pairList (t : ℕ × ℕ) : List ℕ := [t.1, t.2]

lemma pairList_injective : Function.Injective pairList := by
  intro t t' h
  obtain ⟨a, b⟩ := t
  obtain ⟨a', b'⟩ := t'
  simp only [pairList, List.cons.injEq, and_true] at h
  obtain ⟨h1, h2⟩ := h
  subst h1 h2
  rfl

lemma mem_pairSet {n : ℕ} {t : ℕ × ℕ} :
    t ∈ pairSet n ↔ (∀ p ∈ pairList t, p ∈ n.primeFactors) ∧ (pairList t).prod = n := by
  obtain ⟨a, b⟩ := t
  simp only [pairSet, mem_filter, mem_product, pairList, List.mem_cons, List.mem_nil_iff,
    or_false, List.prod_cons, List.prod_nil, mul_one]
  constructor
  · rintro ⟨⟨ha, hb⟩, hp⟩
    refine ⟨?_, hp⟩
    rintro p (rfl | rfl) <;> assumption
  · rintro ⟨hmem, hp⟩
    exact ⟨⟨hmem a (Or.inl rfl), hmem b (Or.inr rfl)⟩, hp⟩

lemma pairList_perm {n : ℕ} {t : ℕ × ℕ} (ht : t ∈ pairSet n) :
    (pairList t).Perm n.primeFactorsList := by
  obtain ⟨hmem, hp⟩ := mem_pairSet.mp ht
  exact Nat.primeFactorsList_unique hp fun p hpm => Nat.prime_of_mem_primeFactors (hmem p hpm)

/-- Lists of length two that are permutations of the prime factor list give pairs. -/
lemma pair_of_perm {n : ℕ} (hn : n ≠ 0) {l : List ℕ} (hl : l.Perm n.primeFactorsList)
    (h2 : l.length = 2) : ∃ t ∈ pairSet n, pairList t = l := by
  match l, h2 with
  | [a, b], _ =>
    refine ⟨(a, b), ?_, rfl⟩
    rw [mem_pairSet]
    refine ⟨fun p hp => ?_, ?_⟩
    · exact Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (hl.subset hp)
    · have := hl.prod_eq
      rw [Nat.prod_primeFactorsList hn] at this
      exact this

lemma card_pairSet_le (n : ℕ) : (pairSet n).card ≤ 2 := by
  rcases (pairSet n).eq_empty_or_nonempty with h | ⟨t₀, ht₀⟩
  · rw [h]; simp
  · have hlen : n.primeFactorsList.length = 2 := by
      have := (pairList_perm ht₀).length_eq
      simpa [pairList] using this.symm
    have hsub : (pairSet n).image pairList ⊆ n.primeFactorsList.permutations.toFinset := by
      intro l hl
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hl
      exact List.mem_toFinset.mpr (List.mem_permutations.mpr (pairList_perm ht))
    calc (pairSet n).card = ((pairSet n).image pairList).card :=
          (card_image_of_injective _ pairList_injective).symm
      _ ≤ n.primeFactorsList.permutations.toFinset.card := card_le_card hsub
      _ ≤ n.primeFactorsList.permutations.length := List.toFinset_card_le _
      _ = 2 := by rw [List.length_permutations, hlen]; rfl

lemma card_pairSet_eq {n : ℕ} (hn : n ≠ 0) (hsq : Squarefree n) (h2 : n.primeFactors.card = 2) :
    (pairSet n).card = 2 := by
  have hnd : n.primeFactorsList.Nodup := (Nat.squarefree_iff_nodup_primeFactorsList hn).mp hsq
  have hlen : n.primeFactorsList.length = 2 := by
    have := List.toFinset_card_of_nodup hnd
    rw [← h2]
    exact this.symm
  have himg : (pairSet n).image pairList = n.primeFactorsList.permutations.toFinset := by
    ext l
    constructor
    · intro hl
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hl
      exact List.mem_toFinset.mpr (List.mem_permutations.mpr (pairList_perm ht))
    · intro hl
      have hperm := List.mem_permutations.mp (List.mem_toFinset.mp hl)
      obtain ⟨t, ht, rfl⟩ := pair_of_perm hn hperm (by rw [hperm.length_eq, hlen])
      exact mem_image_of_mem _ ht
  calc (pairSet n).card = ((pairSet n).image pairList).card :=
        (card_image_of_injective _ pairList_injective).symm
    _ = n.primeFactorsList.permutations.toFinset.card := by rw [himg]
    _ = n.primeFactorsList.permutations.length :=
        List.toFinset_card_of_nodup (List.nodup_permutations _ hnd)
    _ = 2 := by rw [List.length_permutations, hlen]; rfl

/-- No ordered two-fold factorization unless `n` has exactly two prime factors with multiplicity. -/
lemma pairSet_eq_empty {n : ℕ} (h : n.primeFactorsList.length ≠ 2) : pairSet n = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun t ht => h ?_
  have := (pairList_perm ht).length_eq
  simpa [pairList] using this.symm

/-- The ordered sum of `ds2Ord2` as a sum over the pairs. -/
lemma ds2Ord2_eq (τ : DSTable) (X n : ℕ) :
    ds2Ord2 τ X n = ∑ t ∈ pairSet n,
      (if sr2Z X ds2Theta ≤ min t.1 t.2 then ds2Psi τ X 2 [(t.1 : ℝ), (t.2 : ℝ)] else 0) := by
  unfold ds2Ord2 pairSet
  rw [sum_filter]
  simp only [sum_product, ite_and]

lemma ds2Ord2_nonneg (τ : DSTable) (X n : ℕ) : 0 ≤ ds2Ord2 τ X n := by
  rw [ds2Ord2_eq]
  refine sum_nonneg fun t _ => ?_
  split_ifs
  · exact ds2Psi_nonneg _ _ _ _
  · exact le_rfl

lemma ds2Ord2_le {τ : DSTable} (hτ : ds2TableOK τ) (X n : ℕ) : ds2Ord2 τ X n ≤ 2 * 528 := by
  rw [ds2Ord2_eq]
  calc _ ≤ ∑ _t ∈ pairSet n, (528 : ℝ) := by
        refine sum_le_sum fun t _ => ?_
        split_ifs
        · exact ds2Psi_le_two hτ X _ rfl
        · norm_num
    _ = ((pairSet n).card : ℝ) * 528 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * 528 := by
        have : ((pairSet n).card : ℝ) ≤ 2 := by exact_mod_cast card_pairSet_le n
        linarith

lemma ds2Ord2_eq_zero {τ : DSTable} (X : ℕ) {n : ℕ} (h : n.primeFactorsList.length ≠ 2) :
    ds2Ord2 τ X n = 0 := by
  rw [ds2Ord2_eq, pairSet_eq_empty h, sum_empty]

/-! ### `ds2_R_basic` -/

lemma ds2R2_nonneg (τ : DSTable) (X n : ℕ) : 0 ≤ ds2R2 τ X n := by
  unfold ds2R2
  have h1 : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  have h2 := dsRw_nonneg X n
  have h3 := ds2Ord2_nonneg τ X n
  positivity

lemma ds2R5_nonneg (τ : DSTable) (X n : ℕ) : 0 ≤ ds2R5 τ X n := by
  unfold ds2R5
  have h1 : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  have h2 := dsRw_nonneg X n
  have h3 := ds2Ord5_nonneg τ X n
  positivity

lemma ds2R_nonneg (τ : DSTable) (X n : ℕ) : 0 ≤ ds2R τ X n := by
  unfold ds2R
  exact add_nonneg (ds2R2_nonneg τ X n) (ds2R5_nonneg τ X n)

lemma ds2R2_le {τ : DSTable} (hτ : ds2TableOK τ) (X n : ℕ) :
    ds2R2 τ X n ≤ 528 * Real.log (x X) := by
  unfold ds2R2
  have h1 : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  have h2 := dsRw_nonneg X n
  have h2' := dsRw_le_one X n
  have h3 := ds2Ord2_nonneg τ X n
  have h3' := ds2Ord2_le hτ X n
  have : dsRw X n * ds2Ord2 τ X n ≤ 1 * (2 * 528) :=
    mul_le_mul h2' h3' h3 zero_le_one
  nlinarith

lemma ds2R5_le {τ : DSTable} (hτ : ds2TableOK τ) (X n : ℕ) :
    ds2R5 τ X n ≤ 1436 * Real.log (x X) := by
  unfold ds2R5
  have h1 : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  have h2 := dsRw_nonneg X n
  have h2' := dsRw_le_one X n
  have h3 := ds2Ord5_nonneg τ X n
  have h3' := ds2Ord5_le hτ X n
  have : dsRw X n * ds2Ord5 τ X n ≤ 1 * (120 * 1436) :=
    mul_le_mul h2' h3' h3 zero_le_one
  nlinarith

lemma ds2R_le {τ : DSTable} (hτ : ds2TableOK τ) (X n : ℕ) : ds2R τ X n ≤ 2000 * Real.log (x X) := by
  unfold ds2R
  have h1 : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  have := ds2R2_le hτ X n
  have := ds2R5_le hτ X n
  linarith

lemma ds2R_support {τ : DSTable} {X n : ℕ} (hX : 16 ≤ X) (h : ds2R τ X n ≠ 0) :
    X / 8 < n ∧ n ≤ X := by
  have hw : dsRw X n ≠ 0 := by
    intro h0
    apply h
    unfold ds2R ds2R2 ds2R5
    rw [h0]
    ring
  obtain ⟨h1, h2⟩ := dsRw_support (by omega) hw
  have hx : (16 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  constructor
  · by_contra hle
    have : n ≤ X / 8 := not_lt.mp hle
    have h8 : (n : ℝ) * 8 ≤ x X := by
      have : n * 8 ≤ X := by omega
      unfold x
      exact_mod_cast this
    linarith
  · by_contra hle
    have : X + 1 ≤ n := by omega
    have h8 : x X + 1 ≤ (n : ℝ) := by
      unfold x
      exact_mod_cast this
    linarith

end Ds2Signs

open Ds2Signs

/-- Size and support of `R = R₂ + R₅`. -/
theorem ds2_R_basic_of : ds2_R_basic := by
  intro τ hτ
  exact ⟨16, by norm_num, fun X hX n => ⟨ds2R2_nonneg τ X n, ds2R5_nonneg τ X n, ds2R_le hτ X n,
    fun h => ds2R_support hX h⟩⟩

end
end Goldbach
