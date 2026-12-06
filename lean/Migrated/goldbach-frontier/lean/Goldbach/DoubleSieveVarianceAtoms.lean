import Goldbach.DoubleSieveSignsR
import Goldbach.ModelCountAux1
import Goldbach.DoubleSieveVarianceCont

/-! # Double sieve · V: the atomic side as a combination of box counts

For `n ≤ 4X`, `dsOrd τ X n = ∑_κ Psi0 τ κ · cntIco X κ n`, where `cntIco X κ n` counts the ordered
factorizations of `n` into five primes in the half-open label box `∏ [cut κ_i, cut (κ_i + 1))`.
Two comparisons with `dsBoxCount` (boxes `(lo, hi]`):

* integer endpoints `lo = ⌈A⌉ - 1`, `hi = ⌈B⌉ - 1`: the same atoms (`cnt_mul_chi`);
* real endpoints `lo = A`, `hi = B`: the atoms differ only at tuples with a prime equal to an
  endpoint; such `n` are multiples of one of ten integers `≥ Z` (`bad_window`). -/

namespace Goldbach.DsV

open Finset
open DsM1 (tupleSet tupList mem_tupleSet card_tupleSet_le dsOrd_eq)
open scoped Classical

noncomputable section

/-- A real lies in the piece `k`. -/
def inPiece (X k : ℕ) (t : ℝ) : Prop := cut X k ≤ t ∧ t < cut X (k + 1)

/-- A tuple lies in the half-open label box `κ`. -/
def inBox (X : ℕ) (κ t : ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  inPiece X κ.1 t.1 ∧ inPiece X κ.2.1 t.2.1 ∧ inPiece X κ.2.2.1 t.2.2.1 ∧
    inPiece X κ.2.2.2.1 t.2.2.2.1 ∧ inPiece X κ.2.2.2.2 t.2.2.2.2

/-- Number of ordered factorizations of `n` in the half-open label box `κ`. -/
def cntIco (X : ℕ) (κ : ℕ × ℕ × ℕ × ℕ × ℕ) (n : ℕ) : ℕ := ((tupleSet n).filter (inBox X κ)).card

lemma inPiece_nat {X : ℕ} (hX : 3 ≤ X) (k p : ℕ) :
    inPiece X k (p : ℝ) ↔ (sr2Z X dsTheta ≤ p ∧ p < X ∧ lab X (p : ℝ) = k) := by
  obtain ⟨hZ, hZx, hx⟩ := zR_facts hX
  unfold inPiece
  rw [label_spec hx (by linarith) hZx]
  unfold zR x
  rw [Nat.cast_le, Nat.cast_lt]

lemma four_ge {a b c d : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d) :
    16 ≤ a * b * c * d :=
  calc 16 = 2 * 2 * 2 * 2 := by norm_num
    _ ≤ a * b * c * d := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) hd

lemma lt_of_cofactor {p q X : ℕ} (hq : 16 ≤ q) (h : p * q ≤ 4 * X) (hX : 0 < X) : p < X := by
  have := Nat.mul_le_mul_left p hq
  omega

/-- The primes of a tuple of `n ≤ 4X` are below `X`. -/
lemma tuple_bounds {n X : ℕ} {t : ℕ × ℕ × ℕ × ℕ × ℕ} (ht : t ∈ tupleSet n) (hn : n ≤ 4 * X)
    (hX : 0 < X) :
    (t.1.Prime ∧ t.1 ∣ n ∧ t.1 < X) ∧ (t.2.1.Prime ∧ t.2.1 ∣ n ∧ t.2.1 < X) ∧
      (t.2.2.1.Prime ∧ t.2.2.1 ∣ n ∧ t.2.2.1 < X) ∧
      (t.2.2.2.1.Prime ∧ t.2.2.2.1 ∣ n ∧ t.2.2.2.1 < X) ∧
      (t.2.2.2.2.Prime ∧ t.2.2.2.2 ∣ n ∧ t.2.2.2.2 < X) := by
  obtain ⟨a, b, c, d, e⟩ := t
  obtain ⟨hmem, hprod⟩ := mem_tupleSet.mp ht
  simp only [tupList, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
    List.prod_cons, List.prod_nil, mul_one] at hmem hprod
  obtain ⟨ha, hb, hc, hd, he⟩ := hmem
  have pa := Nat.prime_of_mem_primeFactors ha
  have pb := Nat.prime_of_mem_primeFactors hb
  have pc := Nat.prime_of_mem_primeFactors hc
  have pd := Nat.prime_of_mem_primeFactors hd
  have pe := Nat.prime_of_mem_primeFactors he
  have da := Nat.dvd_of_mem_primeFactors ha
  have db := Nat.dvd_of_mem_primeFactors hb
  have dc := Nat.dvd_of_mem_primeFactors hc
  have dd := Nat.dvd_of_mem_primeFactors hd
  have de := Nat.dvd_of_mem_primeFactors he
  have ea : a * (b * c * d * e) = n := by rw [← hprod]; ring
  have eb : b * (a * c * d * e) = n := by rw [← hprod]; ring
  have ec : c * (a * b * d * e) = n := by rw [← hprod]; ring
  have ed : d * (a * b * c * e) = n := by rw [← hprod]; ring
  have ee : e * (a * b * c * d) = n := by rw [← hprod]; ring
  exact ⟨⟨pa, da, lt_of_cofactor (four_ge pb.two_le pc.two_le pd.two_le pe.two_le)
      (ea.le.trans hn) hX⟩,
    ⟨pb, db, lt_of_cofactor (four_ge pa.two_le pc.two_le pd.two_le pe.two_le)
      (eb.le.trans hn) hX⟩,
    ⟨pc, dc, lt_of_cofactor (four_ge pa.two_le pb.two_le pd.two_le pe.two_le)
      (ec.le.trans hn) hX⟩,
    ⟨pd, dd, lt_of_cofactor (four_ge pa.two_le pb.two_le pc.two_le pe.two_le)
      (ed.le.trans hn) hX⟩,
    ⟨pe, de, lt_of_cofactor (four_ge pa.two_le pb.two_le pc.two_le pd.two_le)
      (ee.le.trans hn) hX⟩⟩

lemma lab_nat_lt {X : ℕ} (hX : 3 ≤ X) {p : ℕ} (hp : 1 ≤ p) (hpX : p < X) :
    lab X (p : ℝ) < 600 := by
  obtain ⟨-, -, hx⟩ := zR_facts hX
  refine lab_lt_600 hx (by exact_mod_cast hp) ?_
  unfold x
  exact_mod_cast hpX

/-- One tuple: the value of `dsOrd` is the sum over the label boxes. -/
lemma term_eq (τ : DSTable) {X : ℕ} (hX : 3 ≤ X) {p₁ p₂ p₃ p₄ p₅ : ℕ}
    (h1 : 1 ≤ p₁ ∧ p₁ < X) (h2 : 1 ≤ p₂ ∧ p₂ < X) (h3 : 1 ≤ p₃ ∧ p₃ < X)
    (h4 : 1 ≤ p₄ ∧ p₄ < X) (h5 : 1 ≤ p₅ ∧ p₅ < X) :
    (if sr2Z X dsTheta ≤ min p₁ (min p₂ (min p₃ (min p₄ p₅))) then
        dsPsi τ X [(p₁ : ℝ), (p₂ : ℝ), (p₃ : ℝ), (p₄ : ℝ), (p₅ : ℝ)] else 0) =
      ∑ κ ∈ K5, PsiK τ κ * (if inBox X κ (p₁, p₂, p₃, p₄, p₅) then 1 else 0) := by
  by_cases hmin : sr2Z X dsTheta ≤ min p₁ (min p₂ (min p₃ (min p₄ p₅)))
  · rw [if_pos hmin]
    simp only [le_min_iff] at hmin
    obtain ⟨z1, z2, z3, z4, z5⟩ := hmin
    have hbox : ∀ κ : ℕ × ℕ × ℕ × ℕ × ℕ, inBox X κ (p₁, p₂, p₃, p₄, p₅) ↔
        κ = (lab X p₁, lab X p₂, lab X p₃, lab X p₄, lab X p₅) := by
      rintro ⟨k₁, k₂, k₃, k₄, k₅⟩
      simp only [inBox, inPiece_nat hX, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨-, -, a⟩, ⟨-, -, b⟩, ⟨-, -, c⟩, ⟨-, -, d⟩, ⟨-, -, e⟩⟩
        exact ⟨a.symm, b.symm, c.symm, d.symm, e.symm⟩
      · rintro ⟨a, b, c, d, e⟩
        exact ⟨⟨z1, h1.2, a.symm⟩, ⟨z2, h2.2, b.symm⟩, ⟨z3, h3.2, c.symm⟩, ⟨z4, h4.2, d.symm⟩,
          ⟨z5, h5.2, e.symm⟩⟩
    rw [Finset.sum_eq_single (lab X p₁, lab X p₂, lab X p₃, lab X p₄, lab X p₅)]
    · rw [if_pos ((hbox _).mpr rfl), mul_one, dsPsi_eq]
      rfl
    · intro κ _ hne
      rw [if_neg (fun h => hne ((hbox κ).mp h)), mul_zero]
    · intro hnot
      exfalso
      apply hnot
      simp only [K5, Finset.mem_product, Finset.mem_range]
      exact ⟨lab_nat_lt hX h1.1 h1.2, lab_nat_lt hX h2.1 h2.2, lab_nat_lt hX h3.1 h3.2,
        lab_nat_lt hX h4.1 h4.2, lab_nat_lt hX h5.1 h5.2⟩
  · rw [if_neg hmin]
    symm
    apply Finset.sum_eq_zero
    intro κ _
    rw [if_neg, mul_zero]
    intro hb
    apply hmin
    simp only [le_min_iff]
    obtain ⟨a, b, c, d, e⟩ := hb
    exact ⟨((inPiece_nat hX _ _).mp a).1, ((inPiece_nat hX _ _).mp b).1,
      ((inPiece_nat hX _ _).mp c).1, ((inPiece_nat hX _ _).mp d).1,
      ((inPiece_nat hX _ _).mp e).1⟩

lemma cntIco_cast (X : ℕ) (κ : ℕ × ℕ × ℕ × ℕ × ℕ) (n : ℕ) :
    (cntIco X κ n : ℝ) = ∑ t ∈ tupleSet n, if inBox X κ t then (1 : ℝ) else 0 := by
  unfold cntIco
  rw [Finset.card_filter]
  push_cast
  rfl

/-- `dsOrd` as the `Psi0`-combination of the counts of the label boxes. -/
theorem dsOrd_eq_sum (τ : DSTable) {X : ℕ} (hX : 3 ≤ X) {n : ℕ} (hn : n ≤ 4 * X) :
    dsOrd τ X n = ∑ κ ∈ K5, PsiK τ κ * (cntIco X κ n : ℝ) := by
  rw [dsOrd_eq]
  simp_rw [cntIco_cast, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨⟨a1, -, a2⟩, ⟨b1, -, b2⟩, ⟨c1, -, c2⟩, ⟨d1, -, d2⟩, ⟨e1, -, e2⟩⟩ :=
    tuple_bounds ht hn (by omega)
  obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := t
  exact term_eq τ hX ⟨a1.one_le, a2⟩ ⟨b1.one_le, b2⟩ ⟨c1.one_le, c2⟩ ⟨d1.one_le, d2⟩
    ⟨e1.one_le, e2⟩

/-! ### Comparison with `dsBoxCount` -/

lemma forall_fin5 (P : Fin 5 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2, h 3, h 4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩ i
    fin_cases i <;> assumption

/-- The vector of the entries of a tuple. -/
def tvec (t : ℕ × ℕ × ℕ × ℕ × ℕ) : Fin 5 → ℝ :=
  ![(t.1 : ℝ), (t.2.1 : ℝ), (t.2.2.1 : ℝ), (t.2.2.2.1 : ℝ), (t.2.2.2.2 : ℝ)]

lemma boxCount_eq_sum {q : ℕ} (χ : DirichletCharacter ℂ q) (lo hi : Fin 5 → ℝ) (n : ℕ) :
    dsBoxCount χ lo hi n = ∑ t ∈ tupleSet n,
      if (∀ i : Fin 5, lo i < tvec t i ∧ tvec t i ≤ hi i) then χ (n : ZMod q) else 0 := by
  unfold dsBoxCount tupleSet tvec
  rw [sum_filter]
  simp only [sum_product, ite_and]

/-- Integer endpoints with the same atoms as the half-open label box. -/
def loC (X : ℕ) (κ : ℕ × ℕ × ℕ × ℕ × ℕ) : Fin 5 → ℝ :=
  ![(⌈cut X κ.1⌉₊ : ℝ) - 1, (⌈cut X κ.2.1⌉₊ : ℝ) - 1, (⌈cut X κ.2.2.1⌉₊ : ℝ) - 1,
    (⌈cut X κ.2.2.2.1⌉₊ : ℝ) - 1, (⌈cut X κ.2.2.2.2⌉₊ : ℝ) - 1]

def hiC (X : ℕ) (κ : ℕ × ℕ × ℕ × ℕ × ℕ) : Fin 5 → ℝ :=
  ![(⌈cut X (κ.1 + 1)⌉₊ : ℝ) - 1, (⌈cut X (κ.2.1 + 1)⌉₊ : ℝ) - 1,
    (⌈cut X (κ.2.2.1 + 1)⌉₊ : ℝ) - 1, (⌈cut X (κ.2.2.2.1 + 1)⌉₊ : ℝ) - 1,
    (⌈cut X (κ.2.2.2.2 + 1)⌉₊ : ℝ) - 1]

lemma piece_nat (A B : ℝ) (p : ℕ) :
    (A ≤ p ∧ (p : ℝ) < B) ↔ ((⌈A⌉₊ : ℝ) - 1 < p ∧ (p : ℝ) ≤ (⌈B⌉₊ : ℝ) - 1) := by
  have e1 : A ≤ p ↔ (⌈A⌉₊ : ℝ) - 1 < p := by
    rw [← Nat.ceil_le, sub_lt_iff_lt_add]
    constructor
    · intro h
      have : (⌈A⌉₊ : ℝ) ≤ p := by exact_mod_cast h
      linarith
    · intro h
      have : (⌈A⌉₊ : ℝ) < ((p + 1 : ℕ) : ℝ) := by push_cast; exact h
      have := Nat.cast_lt.mp this
      omega
  have e2 : (p : ℝ) < B ↔ (p : ℝ) ≤ (⌈B⌉₊ : ℝ) - 1 := by
    rw [← Nat.lt_ceil, le_sub_iff_add_le]
    constructor
    · intro h
      have : ((p + 1 : ℕ) : ℝ) ≤ ⌈B⌉₊ := by exact_mod_cast h
      push_cast at this
      exact this
    · intro h
      have : ((p + 1 : ℕ) : ℝ) ≤ ⌈B⌉₊ := by push_cast; exact h
      have := Nat.cast_le.mp this
      omega
  rw [e1, e2]

/-- The twisted count of the half-open label box is the box count with integer endpoints. -/
theorem cnt_mul_chi {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) (κ : ℕ × ℕ × ℕ × ℕ × ℕ)
    (n : ℕ) :
    ((cntIco X κ n : ℕ) : ℂ) * χ (n : ZMod q) = dsBoxCount χ (loC X κ) (hiC X κ) n := by
  rw [boxCount_eq_sum]
  unfold cntIco
  rw [Finset.card_filter]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h : inBox X κ t ↔ (∀ i : Fin 5, loC X κ i < tvec t i ∧ tvec t i ≤ hiC X κ i) := by
    rw [forall_fin5]
    unfold inBox inPiece
    rw [piece_nat, piece_nat, piece_nat, piece_nat, piece_nat]
    rfl
  by_cases hb : inBox X κ t
  · rw [if_pos hb, if_pos (h.mp hb), one_mul]
  · rw [if_neg hb, if_neg (fun h' => hb (h.mpr h')), zero_mul]

/-- The box with the real endpoints of the label box, as a set of tuples. -/
def inBoxOc (X : ℕ) (κ t : ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  (cut X κ.1 < t.1 ∧ (t.1 : ℝ) ≤ cut X (κ.1 + 1)) ∧
  (cut X κ.2.1 < t.2.1 ∧ (t.2.1 : ℝ) ≤ cut X (κ.2.1 + 1)) ∧
  (cut X κ.2.2.1 < t.2.2.1 ∧ (t.2.2.1 : ℝ) ≤ cut X (κ.2.2.1 + 1)) ∧
  (cut X κ.2.2.2.1 < t.2.2.2.1 ∧ (t.2.2.2.1 : ℝ) ≤ cut X (κ.2.2.2.1 + 1)) ∧
  (cut X κ.2.2.2.2 < t.2.2.2.2 ∧ (t.2.2.2.2 : ℝ) ≤ cut X (κ.2.2.2.2 + 1))

lemma boxCount_loK {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) (κ : ℕ × ℕ × ℕ × ℕ × ℕ)
    (n : ℕ) :
    dsBoxCount χ (loK X κ) (hiK X κ) n =
      ∑ t ∈ tupleSet n, if inBoxOc X κ t then χ (n : ZMod q) else 0 := by
  rw [boxCount_eq_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h : (∀ i : Fin 5, loK X κ i < tvec t i ∧ tvec t i ≤ hiK X κ i) ↔ inBoxOc X κ t := by
    rw [forall_fin5]
    rfl
  by_cases hb : inBoxOc X κ t
  · rw [if_pos hb, if_pos (h.mpr hb)]
  · rw [if_neg hb, if_neg (fun h' => hb (h.mp h'))]

/-- The ten integers whose multiples can be counted differently by the two boxes. -/
def endpt (X : ℕ) (κ : ℕ × ℕ × ℕ × ℕ × ℕ) : Fin 10 → ℕ :=
  ![⌊cut X κ.1⌋₊, ⌊cut X (κ.1 + 1)⌋₊, ⌊cut X κ.2.1⌋₊, ⌊cut X (κ.2.1 + 1)⌋₊,
    ⌊cut X κ.2.2.1⌋₊, ⌊cut X (κ.2.2.1 + 1)⌋₊, ⌊cut X κ.2.2.2.1⌋₊, ⌊cut X (κ.2.2.2.1 + 1)⌋₊,
    ⌊cut X κ.2.2.2.2⌋₊, ⌊cut X (κ.2.2.2.2 + 1)⌋₊]

def bad (X : ℕ) (κ : ℕ × ℕ × ℕ × ℕ × ℕ) (n : ℕ) : Prop := ∃ j : Fin 10, endpt X κ j ∣ n

lemma coord_iff {A B : ℝ} {p : ℕ} (h1 : ⌊A⌋₊ ≠ p) (h2 : ⌊B⌋₊ ≠ p) :
    (A < p ∧ (p : ℝ) ≤ B) ↔ (A ≤ p ∧ (p : ℝ) < B) := by
  have n1 : (p : ℝ) ≠ A := by
    intro h
    apply h1
    rw [← h, Nat.floor_natCast]
  have n2 : (p : ℝ) ≠ B := by
    intro h
    apply h2
    rw [← h, Nat.floor_natCast]
  exact ⟨fun h => ⟨h.1.le, lt_of_le_of_ne h.2 n2⟩, fun h => ⟨lt_of_le_of_ne h.1 (Ne.symm n1), h.2.le⟩⟩

lemma boxes_agree {X n : ℕ} {κ t : ℕ × ℕ × ℕ × ℕ × ℕ} (hbad : ¬ bad X κ n)
    (h1 : t.1 ∣ n) (h2 : t.2.1 ∣ n) (h3 : t.2.2.1 ∣ n) (h4 : t.2.2.2.1 ∣ n)
    (h5 : t.2.2.2.2 ∣ n) : inBoxOc X κ t ↔ inBox X κ t := by
  have hne : ∀ j : Fin 10, ∀ p : ℕ, p ∣ n → endpt X κ j ≠ p := by
    intro j p hp he
    exact hbad ⟨j, he ▸ hp⟩
  unfold inBoxOc inBox inPiece
  rw [coord_iff (hne 0 _ h1) (hne 1 _ h1), coord_iff (hne 2 _ h2) (hne 3 _ h2),
    coord_iff (hne 4 _ h3) (hne 5 _ h3), coord_iff (hne 6 _ h4) (hne 7 _ h4),
    coord_iff (hne 8 _ h5) (hne 9 _ h5)]

lemma norm_ite_sub_ite_le {P Q : Prop} {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(if P then z else 0) - (if Q then z else 0)‖ ≤ 1 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ, hz]

/-- The two boxes of a label tuple count the same atoms except at multiples of the ten integer
endpoints. -/
lemma boxCount_sub_le {q : ℕ} (χ : DirichletCharacter ℂ q) {X : ℕ} (κ : ℕ × ℕ × ℕ × ℕ × ℕ)
    (n : ℕ) :
    ‖dsBoxCount χ (loK X κ) (hiK X κ) n - ((cntIco X κ n : ℕ) : ℂ) * χ (n : ZMod q)‖ ≤
      120 * (if bad X κ n then 1 else 0) := by
  have hcnt : ((cntIco X κ n : ℕ) : ℂ) * χ (n : ZMod q) =
      ∑ t ∈ tupleSet n, if inBox X κ t then χ (n : ZMod q) else 0 := by
    unfold cntIco
    rw [Finset.card_filter]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> simp
  rw [boxCount_loK, hcnt, ← Finset.sum_sub_distrib]
  by_cases hb : bad X κ n
  · rw [if_pos hb, mul_one]
    calc ‖∑ t ∈ tupleSet n, ((if inBoxOc X κ t then χ (n : ZMod q) else 0) -
          (if inBox X κ t then χ (n : ZMod q) else 0))‖
        ≤ ∑ t ∈ tupleSet n, ‖(if inBoxOc X κ t then χ (n : ZMod q) else 0) -
          (if inBox X κ t then χ (n : ZMod q) else 0)‖ := norm_sum_le _ _
      _ ≤ ∑ _t ∈ tupleSet n, (1 : ℝ) :=
          Finset.sum_le_sum fun t _ => norm_ite_sub_ite_le (DirichletCharacter.norm_le_one χ _)
      _ = ((tupleSet n).card : ℝ) := by simp
      _ ≤ 120 := by exact_mod_cast card_tupleSet_le n
  · rw [if_neg hb, mul_zero]
    apply le_of_eq
    rw [norm_eq_zero]
    apply Finset.sum_eq_zero
    intro t ht
    obtain ⟨hmem, -⟩ := mem_tupleSet.mp ht
    have hd : ∀ p ∈ tupList t, p ∣ n := fun p hp => Nat.dvd_of_mem_primeFactors (hmem p hp)
    have hagree := boxes_agree hb (hd t.1 (by simp [tupList])) (hd t.2.1 (by simp [tupList]))
      (hd t.2.2.1 (by simp [tupList])) (hd t.2.2.2.1 (by simp [tupList]))
      (hd t.2.2.2.2 (by simp [tupList]))
    by_cases h : inBox X κ t
    · rw [if_pos h, if_pos (hagree.mpr h), sub_self]
    · rw [if_neg h, if_neg (fun h' => h (hagree.mp h')), sub_self]

lemma card_dvd_window (u m e : ℕ) (he : 0 < e) :
    (((Ioc u (u + m)).filter (fun n => e ∣ n)).card : ℝ) ≤ (m : ℝ) / e + 1 := by
  have h := ModelCount.card_modEq_Ioc_sub_abs_le u (u + m) e 0 he (Nat.le_add_right u m)
  have hf : (Ioc u (u + m)).filter (fun n => n ≡ 0 [MOD e]) =
      (Ioc u (u + m)).filter (fun n => e ∣ n) :=
    Finset.filter_congr fun n _ => Nat.modEq_zero_iff_dvd
  rw [hf] at h
  have h2 := (abs_le.mp h).2
  push_cast at h2
  have h3 : ((u : ℝ) + m - u) / e = (m : ℝ) / e := by ring
  rw [h3] at h2
  linarith

lemma endpt_ge {X : ℕ} (κ : ℕ × ℕ × ℕ × ℕ × ℕ) (j : Fin 10) : sr2Z X dsTheta ≤ endpt X κ j := by
  have h : ∀ k : ℕ, sr2Z X dsTheta ≤ ⌊cut X k⌋₊ := fun k => Nat.le_floor (zR_le_cut X k)
  fin_cases j <;> exact h _

/-- Window sums of the difference between the two boxes of a label tuple. -/
theorem bad_window {q : ℕ} (χ : DirichletCharacter ℂ q) {X : ℕ} (hX : 3 ≤ X)
    (κ : ℕ × ℕ × ℕ × ℕ × ℕ) (u m : ℕ) :
    ‖∑ n ∈ Ioc u (u + m),
        (dsBoxCount χ (loK X κ) (hiK X κ) n - ((cntIco X κ n : ℕ) : ℂ) * χ (n : ZMod q))‖ ≤
      1200 * ((m : ℝ) / zR X + 1) := by
  obtain ⟨hZ, -, -⟩ := zR_facts hX
  have hZ0 : 0 < zR X := by linarith
  have hZn : 0 < sr2Z X dsTheta := by
    have : (0 : ℝ) < (sr2Z X dsTheta : ℝ) := hZ0
    exact_mod_cast this
  have hbad : ∀ n : ℕ, (if bad X κ n then (1 : ℝ) else 0) ≤
      ∑ j : Fin 10, if endpt X κ j ∣ n then (1 : ℝ) else 0 := by
    intro n
    by_cases hb : bad X κ n
    · obtain ⟨j, hj⟩ := hb
      rw [if_pos ⟨j, hj⟩]
      calc (1 : ℝ) = if endpt X κ j ∣ n then (1 : ℝ) else 0 := by rw [if_pos hj]
        _ ≤ _ := Finset.single_le_sum (f := fun j : Fin 10 => if endpt X κ j ∣ n then (1 : ℝ) else 0)
          (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ j)
    · rw [if_neg hb]
      exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  have hcount : ∀ j : Fin 10, (∑ n ∈ Ioc u (u + m), if endpt X κ j ∣ n then (1 : ℝ) else 0) ≤
      (m : ℝ) / zR X + 1 := by
    intro j
    have hge := endpt_ge (X := X) κ j
    have hpos : 0 < endpt X κ j := lt_of_lt_of_le hZn hge
    have hc := card_dvd_window u m (endpt X κ j) hpos
    rw [Finset.card_filter] at hc
    push_cast at hc
    refine hc.trans ?_
    have hger : zR X ≤ (endpt X κ j : ℝ) := by
      unfold zR
      exact_mod_cast hge
    have : (m : ℝ) / (endpt X κ j : ℝ) ≤ (m : ℝ) / zR X :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg m) hZ0 hger
    linarith
  calc ‖∑ n ∈ Ioc u (u + m),
        (dsBoxCount χ (loK X κ) (hiK X κ) n - ((cntIco X κ n : ℕ) : ℂ) * χ (n : ZMod q))‖
      ≤ ∑ n ∈ Ioc u (u + m),
        ‖dsBoxCount χ (loK X κ) (hiK X κ) n - ((cntIco X κ n : ℕ) : ℂ) * χ (n : ZMod q)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Ioc u (u + m), 120 * (if bad X κ n then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun n _ => boxCount_sub_le χ κ n
    _ ≤ ∑ n ∈ Ioc u (u + m), 120 * ∑ j : Fin 10, if endpt X κ j ∣ n then (1 : ℝ) else 0 :=
        Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hbad n) (by norm_num)
    _ = 120 * ∑ j : Fin 10, ∑ n ∈ Ioc u (u + m), if endpt X κ j ∣ n then (1 : ℝ) else 0 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 120 * ∑ _j : Fin 10, ((m : ℝ) / zR X + 1) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hcount j) (by norm_num)
    _ = 1200 * ((m : ℝ) / zR X + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-! ### The boxes are admissible for the box window bound -/

lemma loK_ok {X : ℕ} (hX : 3 ≤ X) (κ : ℕ × ℕ × ℕ × ℕ × ℕ) (i : Fin 5) :
    ((sr2Z X dsTheta : ℝ) ≤ loK X κ i + 1 ∧ loK X κ i ≤ hiK X κ i ∧ hiK X κ i ≤ x X) ∧
      2 ≤ loK X κ i := by
  obtain ⟨hZ, hZx, hx⟩ := zR_facts hX
  have h : ∀ k : ℕ, ((sr2Z X dsTheta : ℝ) ≤ cut X k + 1 ∧ cut X k ≤ cut X (k + 1) ∧
      cut X (k + 1) ≤ x X) ∧ 2 ≤ cut X k := by
    intro k
    have h1 : zR X ≤ cut X k := zR_le_cut X k
    refine ⟨⟨?_, cut_mono hx.le (Nat.le_succ k), cut_le_x hZx _⟩, by linarith⟩
    unfold zR at h1
    linarith
  fin_cases i <;> exact h _

lemma loC_ok {X : ℕ} (hX : 3 ≤ X) (κ : ℕ × ℕ × ℕ × ℕ × ℕ) (i : Fin 5) :
    (sr2Z X dsTheta : ℝ) ≤ loC X κ i + 1 ∧ loC X κ i ≤ hiC X κ i ∧ hiC X κ i ≤ x X := by
  obtain ⟨hZ, hZx, hx⟩ := zR_facts hX
  have h : ∀ k : ℕ, (sr2Z X dsTheta : ℝ) ≤ ((⌈cut X k⌉₊ : ℝ) - 1) + 1 ∧
      (⌈cut X k⌉₊ : ℝ) - 1 ≤ (⌈cut X (k + 1)⌉₊ : ℝ) - 1 ∧
      (⌈cut X (k + 1)⌉₊ : ℝ) - 1 ≤ x X := by
    intro k
    have h1 : zR X ≤ cut X k := zR_le_cut X k
    have h2 : cut X k ≤ (⌈cut X k⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈cut X k⌉₊ : ℝ) ≤ (⌈cut X (k + 1)⌉₊ : ℝ) := by
      exact_mod_cast Nat.ceil_mono (cut_mono hx.le (Nat.le_succ k))
    have h4 : (⌈cut X (k + 1)⌉₊ : ℝ) ≤ x X := by
      have : ⌈cut X (k + 1)⌉₊ ≤ X := Nat.ceil_le.mpr (by simpa [x] using cut_le_x hZx (k + 1))
      unfold x
      exact_mod_cast this
    unfold zR at h1
    refine ⟨by linarith, by linarith, by linarith⟩
  fin_cases i <;> exact h _

/-! ### Size of the coefficients -/

lemma PsiK_nonneg (τ : DSTable) (κ : ℕ × ℕ × ℕ × ℕ × ℕ) : 0 ≤ PsiK τ κ := by
  unfold PsiK Psi0 dsRMax
  have h3 : (0 : ℝ) ≤ (dsRNum τ [κ.1 / 2, κ.2.1 / 2, κ.2.2.1 / 2, κ.2.2.2.1 / 2,
      κ.2.2.2.2 / 2] : ℝ) := by exact_mod_cast DsM1.dsRNum_nonneg τ _
  positivity

lemma PsiK_le {τ : DSTable} (hτ : dsTableOK τ) (κ : ℕ × ℕ × ℕ × ℕ × ℕ) : PsiK τ κ ≤ 765 := by
  unfold PsiK Psi0 dsRMax
  have h1 : (dsRNum τ [κ.1 / 2, κ.2.1 / 2, κ.2.2.1 / 2, κ.2.2.2.1 / 2,
      κ.2.2.2.2 / 2] : ℝ) ≤ 1250000 := by exact_mod_cast DsM1.dsRNum_le hτ _
  have h2 : ((κ.1 % 2 + κ.2.1 % 2 + κ.2.2.1 % 2 + κ.2.2.2.1 % 2 + κ.2.2.2.2 % 2 : ℕ) : ℝ) ≤ 5 := by
    have : κ.1 % 2 + κ.2.1 % 2 + κ.2.2.1 % 2 + κ.2.2.2.1 % 2 + κ.2.2.2.2 % 2 ≤ 5 := by omega
    exact_mod_cast this
  linarith

lemma card_K5 : K5.card = 600 ^ 5 := by
  simp [K5, Finset.card_product]

end

end Goldbach.DsV
