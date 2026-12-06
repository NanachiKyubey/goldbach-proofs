import Goldbach.DoubleSieveSignsMark

/-! # Double sieve, module M1: size and support of the overshoot weight `dsR`

* the trapezoid `dsRw`;
* `dsRNum`, `dsPsi`: nonnegative, bounded, invariant under permutations of the factors;
* the ordered factorizations of `n` into five primes: at most `5! = 120`, exactly `120` for a
  squarefree product of five primes;
* `ds_R_basic_of`. -/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

namespace DsM1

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

/-! ### Size of the marks and of `dsPoly` -/

lemma markValue_nil (τ : DSTable) (plus : Bool) (v : List (ℕ × ℕ)) :
    dsMarkValue τ plus v [] = 0 := by
  unfold dsMarkValue
  simp only [List.map_nil, dsNum_nil]
  split_ifs <;> simp

lemma markValue_abs_le {τ : DSTable} (hτ : dsTableOK τ) (plus : Bool) (v S : List (ℕ × ℕ)) :
    |dsMarkValue τ plus v S| ≤ 40000 := by
  have ha := dsNum_abs_le hτ (S.map Prod.fst)
  have ha' := abs_le.mp ha
  unfold dsMarkValue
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

lemma dsPoly_sub_abs_le {τ : DSTable} (hτ : dsTableOK τ) (plus : Bool) (v : List (ℕ × ℕ)) :
    |dsPoly τ plus v - 10000| ≤ 40000 * (2 ^ v.length - 1) := by
  have h := sublists_sum_abs_le (dsMarkValue τ plus v) 40000 (markValue_nil τ plus v)
    (markValue_abs_le hτ plus v) v
  unfold dsPoly
  have e : (dsQ : ℤ) = 10000 := rfl
  rw [e]
  simpa using h

lemma elig_nil (τ : DSTable) (n : ℕ) : elig τ n [] = 0 := by
  unfold elig
  simp [dsNum_nil]

lemma elig_abs_le {τ : DSTable} (hτ : dsTableOK τ) (n : ℕ) (l : List ℕ) :
    |elig τ n l| ≤ 40000 := by
  unfold elig
  split_ifs
  · exact dsNum_abs_le hτ _
  · simp

lemma elig_sum_abs_le {τ : DSTable} (hτ : dsTableOK τ) (n : ℕ) :
    |((primeList n).sublists.map (elig τ n)).sum| ≤ 40000 * (2 ^ (primeList n).length - 1) :=
  sublists_sum_abs_le (elig τ n) 40000 (elig_nil τ n) (elig_abs_le hτ n) _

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

/-! ### `dsRNum` and `dsPsi` -/

lemma dsRNum_nonneg (τ : DSTable) (cells : List ℕ) : 0 ≤ dsRNum τ cells := by
  unfold dsRNum
  dsimp only
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

lemma dsRNum_le {τ : DSTable} (hτ : dsTableOK τ) (cells : List ℕ) : dsRNum τ cells ≤ 1250000 := by
  unfold dsRNum
  dsimp only
  split_ifs with h
  · apply max_le _ (by norm_num)
    have h1 := dsPoly_sub_abs_le hτ false
      ((cells.insertionSort (· ≤ ·)).map fun c => (c, 1))
    rw [List.length_map, h.1] at h1
    have h2 := (abs_le.mp h1).2
    norm_num at h2
    linarith
  · norm_num

lemma dsRNum_perm (τ : DSTable) {c c' : List ℕ} (h : c.Perm c') : dsRNum τ c = dsRNum τ c' := by
  have hs : c.insertionSort (· ≤ ·) = c'.insertionSort (· ≤ ·) :=
    List.Perm.eq_of_sortedLE List.sortedLE_insertionSort List.sortedLE_insertionSort
      (((List.perm_insertionSort (· ≤ ·) c).trans h).trans
        (List.perm_insertionSort (· ≤ ·) c').symm)
  unfold dsRNum
  simp only [hs]

lemma dsPsi_perm (τ : DSTable) (X : ℕ) {ts ts' : List ℝ} (h : ts.Perm ts') :
    dsPsi τ X ts = dsPsi τ X ts' := by
  unfold dsPsi
  rw [dsRNum_perm τ (h.map (dsCellX X)), h.countP_eq (fun t => decide (dsThin X t))]

lemma dsPsi_nonneg (τ : DSTable) (X : ℕ) (ts : List ℝ) : 0 ≤ dsPsi τ X ts := by
  unfold dsPsi dsRMax
  have := dsRNum_nonneg τ (ts.map (dsCellX X))
  have h2 : (0 : ℝ) ≤ ((ts.countP fun t => decide (dsThin X t) : ℕ) : ℝ) := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ (dsRNum τ (ts.map (dsCellX X)) : ℝ) := by exact_mod_cast this
  positivity

lemma dsPsi_le {τ : DSTable} (hτ : dsTableOK τ) (X : ℕ) (ts : List ℝ) (hl : ts.length = 5) :
    dsPsi τ X ts ≤ 765 := by
  unfold dsPsi dsRMax
  have h1 : (dsRNum τ (ts.map (dsCellX X)) : ℝ) ≤ 1250000 := by
    exact_mod_cast dsRNum_le hτ _
  have h2 : ((ts.countP fun t => decide (dsThin X t) : ℕ) : ℝ) ≤ 5 := by
    have := List.countP_le_length (p := fun t => decide (dsThin X t)) (l := ts)
    rw [hl] at this
    exact_mod_cast this
  nlinarith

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

/-- The ordered sum of `dsOrd` as a sum over the tuples. -/
lemma dsOrd_eq (τ : DSTable) (X n : ℕ) :
    dsOrd τ X n = ∑ t ∈ tupleSet n,
      (if sr2Z X dsTheta ≤ min t.1 (min t.2.1 (min t.2.2.1 (min t.2.2.2.1 t.2.2.2.2))) then
        dsPsi τ X [(t.1 : ℝ), (t.2.1 : ℝ), (t.2.2.1 : ℝ), (t.2.2.2.1 : ℝ), (t.2.2.2.2 : ℝ)]
       else 0) := by
  unfold dsOrd tupleSet
  rw [sum_filter]
  simp only [sum_product, ite_and]

lemma dsOrd_nonneg (τ : DSTable) (X n : ℕ) : 0 ≤ dsOrd τ X n := by
  rw [dsOrd_eq]
  refine sum_nonneg fun t _ => ?_
  split_ifs
  · exact dsPsi_nonneg _ _ _
  · exact le_rfl

lemma dsOrd_le {τ : DSTable} (hτ : dsTableOK τ) (X n : ℕ) : dsOrd τ X n ≤ 120 * 765 := by
  rw [dsOrd_eq]
  calc _ ≤ ∑ _t ∈ tupleSet n, (765 : ℝ) := by
        refine sum_le_sum fun t _ => ?_
        split_ifs
        · exact dsPsi_le hτ X _ rfl
        · norm_num
    _ = ((tupleSet n).card : ℝ) * 765 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 120 * 765 := by
        have : ((tupleSet n).card : ℝ) ≤ 120 := by exact_mod_cast card_tupleSet_le n
        linarith

/-! ### `ds_R_basic` -/

lemma dsR_nonneg (τ : DSTable) (X n : ℕ) : 0 ≤ dsR τ X n := by
  unfold dsR
  have h1 : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  have h2 := dsRw_nonneg X n
  have h3 := dsOrd_nonneg τ X n
  positivity

lemma dsR_le {τ : DSTable} (hτ : dsTableOK τ) (X n : ℕ) : dsR τ X n ≤ 765 * Real.log (x X) := by
  unfold dsR
  have h1 : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  have h2 := dsRw_nonneg X n
  have h2' := dsRw_le_one X n
  have h3 := dsOrd_nonneg τ X n
  have h3' := dsOrd_le hτ X n
  have : dsRw X n * dsOrd τ X n ≤ 1 * (120 * 765) :=
    mul_le_mul h2' h3' h3 zero_le_one
  nlinarith

lemma dsR_support {τ : DSTable} {X n : ℕ} (hX : 16 ≤ X) (h : dsR τ X n ≠ 0) :
    X / 8 < n ∧ n ≤ X := by
  have hw : dsRw X n ≠ 0 := by
    intro h0
    apply h
    unfold dsR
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

end DsM1

open DsM1

/-- Size and support of `R'`. -/
theorem ds_R_basic_of : ds_R_basic := by
  intro τ hτ
  refine ⟨16, by norm_num, fun X hX n => ⟨dsR_nonneg τ X n, ?_, fun h => dsR_support hX h⟩⟩
  have h1 : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  nlinarith [dsR_le hτ X n]

end
end Goldbach
