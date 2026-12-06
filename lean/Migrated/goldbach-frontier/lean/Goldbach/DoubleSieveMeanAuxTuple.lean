import Goldbach.DoubleSieveMeanAuxSort

/-! # Double sieve, module M2: ordered prime tuples and symmetry factors

Parameterized copy of `SieveRange4MeanAuxTuple`: ordered tuples of distinct primes in fixed cells, and
the symmetry factor `sr3Sym` of sorted cells (pair and triple symmetrizations). -/

namespace Goldbach.DsM2

open Finset
open SieveRange2Mean (primeExponent)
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
      dsPrimeBox X g bs seen (1 - primeExponent X acc) / acc =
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
    dsPrimeBox X g bs [] 1 = tupleBox X (fun m => g (1 - primeExponent X m) / m) bs [] 1 := by
  have h := primeBox_eq_tupleBox (X := X) g bs [] 1 one_pos
  rwa [primeExponent_one, sub_zero, Nat.cast_one, div_one] at h

lemma tupleBox_one (X b₁ : ℕ) (G : ℕ → ℝ) :
    tupleBox X G [b₁] [] 1 = ∑ q ∈ cellPrimes X b₁, G q := by
  simp [tupleBox]

lemma tupleBox_two (X b₁ b₂ : ℕ) (G : ℕ → ℝ) :
    tupleBox X G [b₁, b₂] [] 1 = ∑ q₁ ∈ cellPrimes X b₁, ∑ q₂ ∈ cellPrimes X b₂,
      if q₂ ≠ q₁ then G (q₁ * q₂) else 0 := by
  simp [tupleBox, sum_filter]

lemma tupleBox_three (X b₁ b₂ b₃ : ℕ) (G : ℕ → ℝ) :
    tupleBox X G [b₁, b₂, b₃] [] 1 = ∑ q₁ ∈ cellPrimes X b₁, ∑ q₂ ∈ cellPrimes X b₂,
      ∑ q₃ ∈ cellPrimes X b₃,
        if q₂ ≠ q₁ ∧ q₃ ≠ q₂ ∧ q₃ ≠ q₁ then G (q₁ * q₂ * q₃) else 0 := by
  simp only [tupleBox, sum_filter, List.not_mem_nil, not_false_eq_true, if_true, one_mul,
    List.mem_cons, not_or, and_true]
  refine sum_congr rfl fun q₁ _ => sum_congr rfl fun q₂ _ => ?_
  by_cases h : q₂ = q₁
  · simp [h]
  · simp [h]

/-- Increasing pairs. -/
def inc2 (X b₁ b₂ : ℕ) (G : ℕ → ℝ) : ℝ :=
  ∑ q₁ ∈ cellPrimes X b₁, ∑ q₂ ∈ cellPrimes X b₂, if q₁ < q₂ then G (q₁ * q₂) else 0

/-- Increasing triples. -/
def inc3 (X b₁ b₂ b₃ : ℕ) (G : ℕ → ℝ) : ℝ :=
  ∑ q₁ ∈ cellPrimes X b₁, ∑ q₂ ∈ cellPrimes X b₂, ∑ q₃ ∈ cellPrimes X b₃,
    if q₁ < q₂ ∧ q₂ < q₃ then G (q₁ * q₂ * q₃) else 0

lemma cellPrimes_lt {X b b' q q' : ℕ} (hX : 1 < X) (hbb : b < b') (hq : q ∈ cellPrimes X b)
    (hq' : q' ∈ cellPrimes X b') : q < q' := by
  by_contra! hle
  have h1 := DsM1.cell_mono X (prime_of_mem_cellPrimes hq').pos hle hX
  rw [(mem_filter.mp hq).2.2, (mem_filter.mp hq').2.2] at h1
  omega

/-- The symmetric pair identity. -/
lemma pair_symm (C : Finset ℕ) (F : ℕ → ℕ → ℝ) (hF : ∀ a b, F a b = F b a) :
    (∑ a ∈ C, ∑ b ∈ C, if b ≠ a then F a b else 0) =
      2 * ∑ a ∈ C, ∑ b ∈ C, if a < b then F a b else 0 := by
  have hsplit : ∀ a b, (if b ≠ a then F a b else 0) =
      (if a < b then F a b else 0) + (if b < a then F a b else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.ne', not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne, not_lt.mpr h.le]
  simp_rw [hsplit, sum_add_distrib]
  have hswap : (∑ a ∈ C, ∑ b ∈ C, if b < a then F a b else 0) =
      ∑ a ∈ C, ∑ b ∈ C, if a < b then F a b else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [hF]
  rw [hswap]
  ring

lemma triple_swap12 (C : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ a ∈ C, ∑ b ∈ C, ∑ c ∈ C, f a b c) = ∑ a ∈ C, ∑ b ∈ C, ∑ c ∈ C, f b a c := sum_comm

lemma triple_swap23 (C : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ a ∈ C, ∑ b ∈ C, ∑ c ∈ C, f a b c) = ∑ a ∈ C, ∑ b ∈ C, ∑ c ∈ C, f a c b :=
  sum_congr rfl fun _ _ => sum_comm

/-- The symmetric triple identity. -/
lemma triple_symm (C : Finset ℕ) (G : ℕ → ℝ) :
    (∑ a ∈ C, ∑ b ∈ C, ∑ c ∈ C, if b ≠ a ∧ c ≠ b ∧ c ≠ a then G (a * b * c) else 0) =
      6 * ∑ a ∈ C, ∑ b ∈ C, ∑ c ∈ C, if a < b ∧ b < c then G (a * b * c) else 0 := by
  set T := ∑ a ∈ C, ∑ b ∈ C, ∑ c ∈ C, if a < b ∧ b < c then G (a * b * c) else 0 with hT
  have hsplit : ∀ a b c : ℕ, (if b ≠ a ∧ c ≠ b ∧ c ≠ a then G (a * b * c) else 0) =
      (if a < b ∧ b < c then G (a * b * c) else 0) +
      (if a < c ∧ c < b then G (a * b * c) else 0) +
      (if b < a ∧ a < c then G (a * b * c) else 0) +
      (if b < c ∧ c < a then G (a * b * c) else 0) +
      (if c < a ∧ a < b then G (a * b * c) else 0) +
      (if c < b ∧ b < a then G (a * b * c) else 0) := by
    intro a b c
    split_ifs <;> first | omega | simp
  simp_rw [hsplit, sum_add_distrib]
  have h2 : (∑ a ∈ C, ∑ b ∈ C, ∑ c ∈ C, if a < c ∧ c < b then G (a * b * c) else 0) = T := by
    rw [triple_swap23]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by
      rw [show a * c * b = a * b * c by ring]
  have h3 : (∑ a ∈ C, ∑ b ∈ C, ∑ c ∈ C, if b < a ∧ a < c then G (a * b * c) else 0) = T := by
    rw [triple_swap12]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by
      rw [show b * a * c = a * b * c by ring]
  have h4 : (∑ a ∈ C, ∑ b ∈ C, ∑ c ∈ C, if b < c ∧ c < a then G (a * b * c) else 0) = T := by
    rw [triple_swap12, triple_swap23]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by
      rw [show c * a * b = a * b * c by ring]
  have h5 : (∑ a ∈ C, ∑ b ∈ C, ∑ c ∈ C, if c < a ∧ a < b then G (a * b * c) else 0) = T := by
    rw [triple_swap23, triple_swap12]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by
      rw [show b * c * a = a * b * c by ring]
  have h6 : (∑ a ∈ C, ∑ b ∈ C, ∑ c ∈ C, if c < b ∧ b < a then G (a * b * c) else 0) = T := by
    rw [triple_swap12, triple_swap23, triple_swap12]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by
      rw [show c * b * a = a * b * c by ring]
  rw [h2, h3, h4, h5, h6]
  ring

lemma tupleBox_eq_one (X b₁ : ℕ) (G : ℕ → ℝ) :
    tupleBox X G [b₁] [] 1 = (sr3Sym [b₁] : ℝ) * ∑ q ∈ cellPrimes X b₁, G q := by
  rw [tupleBox_one]
  simp [sr3Sym]

lemma tupleBox_eq_two {X : ℕ} (hX : 1 < X) {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) (G : ℕ → ℝ) :
    tupleBox X G [b₁, b₂] [] 1 = (sr3Sym [b₁, b₂] : ℝ) * inc2 X b₁ b₂ G := by
  rw [tupleBox_two, inc2]
  rcases hb.lt_or_eq with hlt | heq
  · simp only [sr3Sym, hlt.ne, if_false, Nat.cast_one, one_mul]
    refine sum_congr rfl fun q₁ hq₁ => sum_congr rfl fun q₂ hq₂ => ?_
    have := cellPrimes_lt hX hlt hq₁ hq₂
    simp [this, this.ne']
  · subst heq
    simp only [sr3Sym, if_true, Nat.cast_ofNat]
    exact pair_symm _ (fun a b => G (a * b)) (fun a b => by rw [mul_comm])

lemma tupleBox_eq_three {X : ℕ} (hX : 1 < X) {b₁ b₂ b₃ : ℕ} (h12 : b₁ ≤ b₂) (h23 : b₂ ≤ b₃)
    (G : ℕ → ℝ) :
    tupleBox X G [b₁, b₂, b₃] [] 1 = (sr3Sym [b₁, b₂, b₃] : ℝ) * inc3 X b₁ b₂ b₃ G := by
  rw [tupleBox_three, inc3]
  rcases h12.lt_or_eq with h12' | h12' <;> rcases h23.lt_or_eq with h23' | h23'
  · -- all cells distinct
    have hne : b₁ ≠ b₃ := by omega
    simp only [sr3Sym, hne, h12'.ne, h23'.ne, if_false, or_self, Nat.cast_one, one_mul]
    refine sum_congr rfl fun q₁ hq₁ => sum_congr rfl fun q₂ hq₂ => sum_congr rfl fun q₃ hq₃ => ?_
    have a := cellPrimes_lt hX h12' hq₁ hq₂
    have b := cellPrimes_lt hX h23' hq₂ hq₃
    have c := cellPrimes_lt hX (h12'.trans h23') hq₁ hq₃
    simp [a, b, a.ne', b.ne', c.ne']
  · -- b₁ < b₂ = b₃
    subst h23'
    have hne : b₁ ≠ b₂ := h12'.ne
    simp only [sr3Sym, hne, if_false, or_true, if_true, Nat.cast_ofNat]
    rw [mul_sum]
    refine sum_congr rfl fun q₁ hq₁ => ?_
    have hstep : (∑ q₂ ∈ cellPrimes X b₂, ∑ q₃ ∈ cellPrimes X b₂,
        if q₂ ≠ q₁ ∧ q₃ ≠ q₂ ∧ q₃ ≠ q₁ then G (q₁ * q₂ * q₃) else 0) =
        ∑ q₂ ∈ cellPrimes X b₂, ∑ q₃ ∈ cellPrimes X b₂,
          if q₃ ≠ q₂ then G (q₁ * q₂ * q₃) else 0 := by
      refine sum_congr rfl fun q₂ hq₂ => sum_congr rfl fun q₃ hq₃ => ?_
      have a := cellPrimes_lt hX h12' hq₁ hq₂
      have c := cellPrimes_lt hX h12' hq₁ hq₃
      simp [a.ne', c.ne']
    have hstep' : (∑ q₂ ∈ cellPrimes X b₂, ∑ q₃ ∈ cellPrimes X b₂,
        if q₁ < q₂ ∧ q₂ < q₃ then G (q₁ * q₂ * q₃) else 0) =
        ∑ q₂ ∈ cellPrimes X b₂, ∑ q₃ ∈ cellPrimes X b₂,
          if q₂ < q₃ then G (q₁ * q₂ * q₃) else 0 := by
      refine sum_congr rfl fun q₂ hq₂ => sum_congr rfl fun q₃ _ => ?_
      have a := cellPrimes_lt hX h12' hq₁ hq₂
      simp [a]
    rw [hstep, hstep']
    exact pair_symm _ (fun a b => G (q₁ * a * b)) (fun a b => by rw [mul_right_comm])
  · -- b₁ = b₂ < b₃
    subst h12'
    have hne : b₁ ≠ b₃ := h23'.ne
    simp only [sr3Sym, hne, if_false, true_or, if_true, Nat.cast_ofNat]
    have hstep : (∑ q₁ ∈ cellPrimes X b₁, ∑ q₂ ∈ cellPrimes X b₁, ∑ q₃ ∈ cellPrimes X b₃,
        if q₂ ≠ q₁ ∧ q₃ ≠ q₂ ∧ q₃ ≠ q₁ then G (q₁ * q₂ * q₃) else 0) =
        ∑ q₁ ∈ cellPrimes X b₁, ∑ q₂ ∈ cellPrimes X b₁,
          if q₂ ≠ q₁ then ∑ q₃ ∈ cellPrimes X b₃, G (q₁ * q₂ * q₃) else 0 := by
      refine sum_congr rfl fun q₁ hq₁ => sum_congr rfl fun q₂ hq₂ => ?_
      split_ifs with h
      · refine sum_congr rfl fun q₃ hq₃ => ?_
        have b := cellPrimes_lt hX h23' hq₂ hq₃
        have c := cellPrimes_lt hX h23' hq₁ hq₃
        simp [h, b.ne', c.ne']
      · exact sum_eq_zero fun q₃ _ => by simp [h]
    have hstep' : (∑ q₁ ∈ cellPrimes X b₁, ∑ q₂ ∈ cellPrimes X b₁, ∑ q₃ ∈ cellPrimes X b₃,
        if q₁ < q₂ ∧ q₂ < q₃ then G (q₁ * q₂ * q₃) else 0) =
        ∑ q₁ ∈ cellPrimes X b₁, ∑ q₂ ∈ cellPrimes X b₁,
          if q₁ < q₂ then ∑ q₃ ∈ cellPrimes X b₃, G (q₁ * q₂ * q₃) else 0 := by
      refine sum_congr rfl fun q₁ hq₁ => sum_congr rfl fun q₂ hq₂ => ?_
      split_ifs with h
      · refine sum_congr rfl fun q₃ hq₃ => ?_
        have b := cellPrimes_lt hX h23' hq₂ hq₃
        simp [h, b]
      · exact sum_eq_zero fun q₃ _ => by simp [h]
    rw [hstep, hstep']
    exact pair_symm _ (fun a b => ∑ q₃ ∈ cellPrimes X b₃, G (a * b * q₃))
      (fun a b => sum_congr rfl fun q₃ _ => by rw [mul_comm a b])
  · -- all equal
    subst h12'
    subst h23'
    simp only [sr3Sym, if_true, Nat.cast_ofNat]
    exact triple_symm _ G

end
end Goldbach.DsM2
