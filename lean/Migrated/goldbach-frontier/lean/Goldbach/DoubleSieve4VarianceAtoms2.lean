import Goldbach.DoubleSieve4VarianceAtoms5

/-! # Double sieve 4 · V2: the atomic side of `R₂` as a combination of box counts

The two-fold twin of `DoubleSieve4VarianceAtoms5`. Ordered pairs of prime factors (`pairSet`, at
most two per `n`); for `n ≤ 4X` and `Z ≥ 5`, `ds4Ord2 τ X n = ∑_κ PsiK2 τ κ · cnt2 X κ n` over the
`672²` label pairs (a pair with both primes `≥ Z` and product `≤ 4X` has both primes `< X`). The
comparisons with `ds4BoxCount2` are as for five factors, with four endpoints per box. -/

namespace Goldbach.Ds4V

open Finset
open scoped Classical

noncomputable section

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

/-- The ordered sum `ds4Ord2` as a sum over the pairs. -/
lemma ds4Ord2_eq (τ : DSTable) (X n : ℕ) :
    ds4Ord2 τ X n = ∑ t ∈ pairSet n,
      (if sr2Z X ds4Theta ≤ min t.1 t.2 then ds4Psi τ X 2 [(t.1 : ℝ), (t.2 : ℝ)] else 0) := by
  unfold ds4Ord2 pairSet
  rw [sum_filter]
  simp only [sum_product, ite_and]

/-- A pair lies in the half-open label box `κ`. -/
def inBox2 (X : ℕ) (κ t : ℕ × ℕ) : Prop := inPiece X κ.1 t.1 ∧ inPiece X κ.2 t.2

/-- Number of ordered factorizations of `n` into two primes in the half-open label box `κ`. -/
def cnt2 (X : ℕ) (κ : ℕ × ℕ) (n : ℕ) : ℕ := ((pairSet n).filter (inBox2 X κ)).card

/-- One pair: the value of `ds4Ord2` is the sum over the label boxes. -/
lemma term_eq2 (τ : DSTable) {X : ℕ} (hX : 3 ≤ X) {p₁ p₂ : ℕ}
    (hlt : sr2Z X ds4Theta ≤ min p₁ p₂ → p₁ < X ∧ p₂ < X) :
    (if sr2Z X ds4Theta ≤ min p₁ p₂ then ds4Psi τ X 2 [(p₁ : ℝ), (p₂ : ℝ)] else 0) =
      ∑ κ ∈ K2, PsiK2 τ κ * (if inBox2 X κ (p₁, p₂) then 1 else 0) := by
  by_cases hmin : sr2Z X ds4Theta ≤ min p₁ p₂
  · obtain ⟨l1, l2⟩ := hlt hmin
    rw [if_pos hmin]
    simp only [le_min_iff] at hmin
    obtain ⟨z1, z2⟩ := hmin
    have hZ1 : 1 ≤ sr2Z X ds4Theta := by
      have h2 := (zR_facts hX).1
      have : (1 : ℝ) ≤ (sr2Z X ds4Theta : ℝ) := by unfold zR at h2; linarith
      exact_mod_cast this
    have hbox : ∀ κ : ℕ × ℕ, inBox2 X κ (p₁, p₂) ↔ κ = (lab X p₁, lab X p₂) := by
      rintro ⟨k₁, k₂⟩
      simp only [inBox2, inPiece_nat hX, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨-, -, a⟩, ⟨-, -, b⟩⟩
        exact ⟨a.symm, b.symm⟩
      · rintro ⟨a, b⟩
        exact ⟨⟨z1, l1, a.symm⟩, ⟨z2, l2, b.symm⟩⟩
    rw [Finset.sum_eq_single (lab X p₁, lab X p₂)]
    · rw [if_pos ((hbox _).mpr rfl), mul_one, ds4Psi_eq2]
      rfl
    · intro κ _ hne
      rw [if_neg (fun h => hne ((hbox κ).mp h)), mul_zero]
    · intro hnot
      exfalso
      apply hnot
      simp only [K2, Finset.mem_product, Finset.mem_range]
      exact ⟨lab_nat_lt hX (hZ1.trans z1) l1, lab_nat_lt hX (hZ1.trans z2) l2⟩
  · rw [if_neg hmin]
    symm
    apply Finset.sum_eq_zero
    intro κ _
    rw [if_neg, mul_zero]
    intro hb
    apply hmin
    simp only [le_min_iff]
    obtain ⟨a, b⟩ := hb
    exact ⟨((inPiece_nat hX _ _).mp a).1, ((inPiece_nat hX _ _).mp b).1⟩

lemma cnt2_cast (X : ℕ) (κ : ℕ × ℕ) (n : ℕ) :
    (cnt2 X κ n : ℝ) = ∑ t ∈ pairSet n, if inBox2 X κ t then (1 : ℝ) else 0 := by
  unfold cnt2
  rw [Finset.card_filter]
  push_cast
  rfl

/-- `ds4Ord2` as the `Psi2`-combination of the counts of the label boxes (`Z ≥ 5`). -/
theorem ds4Ord2_eq_sum (τ : DSTable) {X : ℕ} (hX : 3 ≤ X) (hZ5 : 5 ≤ sr2Z X ds4Theta) {n : ℕ}
    (hn : n ≤ 4 * X) :
    ds4Ord2 τ X n = ∑ κ ∈ K2, PsiK2 τ κ * (cnt2 X κ n : ℝ) := by
  rw [ds4Ord2_eq]
  simp_rw [cnt2_cast, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨p₁, p₂⟩ := t
  have hprod : p₁ * p₂ = n := (mem_filter.mp ht).2
  refine term_eq2 τ hX fun hmin => ?_
  simp only [le_min_iff] at hmin
  constructor
  · have := Nat.mul_le_mul_left p₁ (hZ5.trans hmin.2)
    omega
  · have := Nat.mul_le_mul_right p₂ (hZ5.trans hmin.1)
    omega

/-! ### Comparison with `ds4BoxCount2` -/

lemma forall_fin2 (P : Fin 2 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 := by
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨h0, h1⟩ i
    fin_cases i <;> assumption

/-- The vector of the entries of a pair. -/
def tvec2 (t : ℕ × ℕ) : Fin 2 → ℝ := ![(t.1 : ℝ), (t.2 : ℝ)]

lemma boxCount2_eq_sum {q : ℕ} (χ : DirichletCharacter ℂ q) (lo hi : Fin 2 → ℝ) (n : ℕ) :
    ds4BoxCount2 χ lo hi n = ∑ t ∈ pairSet n,
      if (∀ i : Fin 2, lo i < tvec2 t i ∧ tvec2 t i ≤ hi i) then χ (n : ZMod q) else 0 := by
  unfold ds4BoxCount2 pairSet tvec2
  rw [sum_filter]
  simp only [sum_product, ite_and]

/-- Integer endpoints with the same atoms as the half-open label box. -/
def loC2 (X : ℕ) (κ : ℕ × ℕ) : Fin 2 → ℝ := ![(⌈cut X κ.1⌉₊ : ℝ) - 1, (⌈cut X κ.2⌉₊ : ℝ) - 1]

def hiC2 (X : ℕ) (κ : ℕ × ℕ) : Fin 2 → ℝ :=
  ![(⌈cut X (κ.1 + 1)⌉₊ : ℝ) - 1, (⌈cut X (κ.2 + 1)⌉₊ : ℝ) - 1]

/-- The twisted count of the half-open label box is the box count with integer endpoints. -/
theorem cnt2_mul_chi {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) (κ : ℕ × ℕ) (n : ℕ) :
    ((cnt2 X κ n : ℕ) : ℂ) * χ (n : ZMod q) = ds4BoxCount2 χ (loC2 X κ) (hiC2 X κ) n := by
  rw [boxCount2_eq_sum]
  unfold cnt2
  rw [Finset.card_filter]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h : inBox2 X κ t ↔
      (∀ i : Fin 2, loC2 X κ i < tvec2 t i ∧ tvec2 t i ≤ hiC2 X κ i) := by
    rw [forall_fin2]
    unfold inBox2 inPiece
    rw [DsV.piece_nat, DsV.piece_nat]
    rfl
  by_cases hb : inBox2 X κ t
  · rw [if_pos hb, if_pos (h.mp hb), one_mul]
  · rw [if_neg hb, if_neg (fun h' => hb (h.mpr h')), zero_mul]

/-- The box with the real endpoints of the label box, as a set of pairs. -/
def inBoxOc2 (X : ℕ) (κ t : ℕ × ℕ) : Prop :=
  (cut X κ.1 < t.1 ∧ (t.1 : ℝ) ≤ cut X (κ.1 + 1)) ∧ (cut X κ.2 < t.2 ∧ (t.2 : ℝ) ≤ cut X (κ.2 + 1))

lemma boxCount_loK2 {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) (κ : ℕ × ℕ) (n : ℕ) :
    ds4BoxCount2 χ (loK2 X κ) (hiK2 X κ) n =
      ∑ t ∈ pairSet n, if inBoxOc2 X κ t then χ (n : ZMod q) else 0 := by
  rw [boxCount2_eq_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h : (∀ i : Fin 2, loK2 X κ i < tvec2 t i ∧ tvec2 t i ≤ hiK2 X κ i) ↔ inBoxOc2 X κ t := by
    rw [forall_fin2]
    rfl
  by_cases hb : inBoxOc2 X κ t
  · rw [if_pos hb, if_pos (h.mpr hb)]
  · rw [if_neg hb, if_neg (fun h' => hb (h.mp h'))]

/-- The four integers whose multiples can be counted differently by the two boxes. -/
def endpt2 (X : ℕ) (κ : ℕ × ℕ) : Fin 4 → ℕ :=
  ![⌊cut X κ.1⌋₊, ⌊cut X (κ.1 + 1)⌋₊, ⌊cut X κ.2⌋₊, ⌊cut X (κ.2 + 1)⌋₊]

def bad2 (X : ℕ) (κ : ℕ × ℕ) (n : ℕ) : Prop := ∃ j : Fin 4, endpt2 X κ j ∣ n

lemma boxes_agree2 {X n : ℕ} {κ t : ℕ × ℕ} (hbad : ¬ bad2 X κ n) (h1 : t.1 ∣ n) (h2 : t.2 ∣ n) :
    inBoxOc2 X κ t ↔ inBox2 X κ t := by
  have hne : ∀ j : Fin 4, ∀ p : ℕ, p ∣ n → endpt2 X κ j ≠ p := by
    intro j p hp he
    exact hbad ⟨j, he ▸ hp⟩
  unfold inBoxOc2 inBox2 inPiece
  rw [DsV.coord_iff (hne 0 _ h1) (hne 1 _ h1), DsV.coord_iff (hne 2 _ h2) (hne 3 _ h2)]

lemma boxCount_sub_le2 {q : ℕ} (χ : DirichletCharacter ℂ q) {X : ℕ} (κ : ℕ × ℕ) (n : ℕ) :
    ‖ds4BoxCount2 χ (loK2 X κ) (hiK2 X κ) n - ((cnt2 X κ n : ℕ) : ℂ) * χ (n : ZMod q)‖ ≤
      2 * (if bad2 X κ n then 1 else 0) := by
  have hcnt : ((cnt2 X κ n : ℕ) : ℂ) * χ (n : ZMod q) =
      ∑ t ∈ pairSet n, if inBox2 X κ t then χ (n : ZMod q) else 0 := by
    unfold cnt2
    rw [Finset.card_filter]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> simp
  rw [boxCount_loK2, hcnt, ← Finset.sum_sub_distrib]
  by_cases hb : bad2 X κ n
  · rw [if_pos hb, mul_one]
    calc ‖∑ t ∈ pairSet n, ((if inBoxOc2 X κ t then χ (n : ZMod q) else 0) -
          (if inBox2 X κ t then χ (n : ZMod q) else 0))‖
        ≤ ∑ t ∈ pairSet n, ‖(if inBoxOc2 X κ t then χ (n : ZMod q) else 0) -
          (if inBox2 X κ t then χ (n : ZMod q) else 0)‖ := norm_sum_le _ _
      _ ≤ ∑ _t ∈ pairSet n, (1 : ℝ) :=
          Finset.sum_le_sum fun t _ =>
            DsV.norm_ite_sub_ite_le (DirichletCharacter.norm_le_one χ _)
      _ = ((pairSet n).card : ℝ) := by simp
      _ ≤ 2 := by exact_mod_cast card_pairSet_le n
  · rw [if_neg hb, mul_zero]
    apply le_of_eq
    rw [norm_eq_zero]
    apply Finset.sum_eq_zero
    intro t ht
    obtain ⟨hmem, -⟩ := mem_pairSet.mp ht
    have hd : ∀ p ∈ pairList t, p ∣ n := fun p hp => Nat.dvd_of_mem_primeFactors (hmem p hp)
    have hagree := boxes_agree2 hb (hd t.1 (by simp [pairList])) (hd t.2 (by simp [pairList]))
    by_cases h : inBox2 X κ t
    · rw [if_pos h, if_pos (hagree.mpr h), sub_self]
    · rw [if_neg h, if_neg (fun h' => h (hagree.mp h')), sub_self]

lemma endpt2_ge {X : ℕ} (κ : ℕ × ℕ) (j : Fin 4) : sr2Z X ds4Theta ≤ endpt2 X κ j := by
  have h : ∀ k : ℕ, sr2Z X ds4Theta ≤ ⌊cut X k⌋₊ := fun k => Nat.le_floor (zR_le_cut X k)
  fin_cases j <;> exact h _

/-- Window sums of the difference between the two boxes of a label pair. -/
theorem bad_window2 {q : ℕ} (χ : DirichletCharacter ℂ q) {X : ℕ} (hX : 3 ≤ X) (κ : ℕ × ℕ)
    (u m : ℕ) :
    ‖∑ n ∈ Ioc u (u + m),
        (ds4BoxCount2 χ (loK2 X κ) (hiK2 X κ) n - ((cnt2 X κ n : ℕ) : ℂ) * χ (n : ZMod q))‖ ≤
      1200 * ((m : ℝ) / zR X + 1) := by
  have hbad : ∀ n : ℕ, (if bad2 X κ n then (1 : ℝ) else 0) ≤
      ∑ j : Fin 4, if endpt2 X κ j ∣ n then (1 : ℝ) else 0 := by
    intro n
    by_cases hb : bad2 X κ n
    · obtain ⟨j, hj⟩ := hb
      rw [if_pos ⟨j, hj⟩]
      calc (1 : ℝ) = if endpt2 X κ j ∣ n then (1 : ℝ) else 0 := by rw [if_pos hj]
        _ ≤ _ := Finset.single_le_sum
            (f := fun j : Fin 4 => if endpt2 X κ j ∣ n then (1 : ℝ) else 0)
            (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ j)
    · rw [if_neg hb]
      exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  have hm0 : (0 : ℝ) ≤ (m : ℝ) / zR X + 1 := by
    have := (zR_facts hX).1
    have : 0 ≤ (m : ℝ) / zR X := div_nonneg (Nat.cast_nonneg m) (by linarith)
    linarith
  calc ‖∑ n ∈ Ioc u (u + m),
        (ds4BoxCount2 χ (loK2 X κ) (hiK2 X κ) n - ((cnt2 X κ n : ℕ) : ℂ) * χ (n : ZMod q))‖
      ≤ ∑ n ∈ Ioc u (u + m),
        ‖ds4BoxCount2 χ (loK2 X κ) (hiK2 X κ) n - ((cnt2 X κ n : ℕ) : ℂ) * χ (n : ZMod q)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Ioc u (u + m), 2 * (if bad2 X κ n then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun n _ => boxCount_sub_le2 χ κ n
    _ ≤ ∑ n ∈ Ioc u (u + m), 2 * ∑ j : Fin 4, if endpt2 X κ j ∣ n then (1 : ℝ) else 0 :=
        Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hbad n) (by norm_num)
    _ = 2 * ∑ j : Fin 4, ∑ n ∈ Ioc u (u + m), if endpt2 X κ j ∣ n then (1 : ℝ) else 0 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 2 * ∑ _j : Fin 4, ((m : ℝ) / zR X + 1) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ => dvd_window_le hX (endpt2_ge κ j) u m) (by norm_num)
    _ = 8 * ((m : ℝ) / zR X + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ 1200 * ((m : ℝ) / zR X + 1) := by linarith

/-! ### Admissibility and size of the coefficients -/

lemma loK2_ok {X : ℕ} (hX : 3 ≤ X) (κ : ℕ × ℕ) (i : Fin 2) :
    ((sr2Z X ds4Theta : ℝ) ≤ loK2 X κ i + 1 ∧ loK2 X κ i ≤ hiK2 X κ i ∧ hiK2 X κ i ≤ x X) ∧
      2 ≤ loK2 X κ i := by
  fin_cases i <;> exact cut_ok hX _

lemma loC2_ok {X : ℕ} (hX : 3 ≤ X) (κ : ℕ × ℕ) (i : Fin 2) :
    (sr2Z X ds4Theta : ℝ) ≤ loC2 X κ i + 1 ∧ loC2 X κ i ≤ hiC2 X κ i ∧ hiC2 X κ i ≤ x X := by
  fin_cases i <;> exact ceil_ok hX _

lemma PsiK2_nonneg (τ : DSTable) (κ : ℕ × ℕ) : 0 ≤ PsiK2 τ κ := Psi2_nonneg τ _ _

lemma PsiK2_le {τ : DSTable} (hτ : ds4TableOK τ) (κ : ℕ × ℕ) : PsiK2 τ κ ≤ 1436 :=
  (Psi2_le hτ _ _).trans (by norm_num)

lemma card_K2 : K2.card = 1282 ^ 2 := by
  simp [K2, Finset.card_product]

end

end Goldbach.Ds4V
