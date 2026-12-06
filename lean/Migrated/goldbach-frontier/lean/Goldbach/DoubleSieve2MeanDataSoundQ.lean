import Goldbach.DoubleSieve2Defs
import Goldbach.DoubleSieve2SignAuxMass
import Goldbach.DoubleSieve2MeanDataCompute

/-!
# Double sieve 2 mean certificate: the exact rationals of the evaluator (module D2-data)

`val a = (a.p - a.n) / a.d ∈ ℚ` for `a : DQ` (`Goldbach/DoubleSieve2MeanDataCompute.lean`). Every operation is
exact and unconditional (`val_qadd`, `val_qmul`, `val_qinv`, `val_qabs`, …; a zero denominator means `0`, as
in `ℚ`); `qfloor_le` bounds the floor pair. List folds (`val_qprodMap`, `val_qsumMap`), the kernel list
functions (`ds2LenN_eq`, `zip4_eq`, `offsN_eq`, `nodeN_eq`) and the closed forms of the frozen
`ds2LogLo`, `ds2LogHi`, `ds2XHi`, `ds2Gv`, `ds2VolC`, `ds2MomC`.
-/

namespace Goldbach.DS2Mean

open Goldbach Goldbach.DS2Sign

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-- The value of an exact rational `(p - n) / d` (`d = 0` gives `0`). -/
def val (a : DQ) : ℚ := ((a.p : ℚ) - a.n) / a.d

theorem val_mk (p n d : ℕ) : val (DQ.mk p n d) = ((p : ℚ) - n) / d := rfl

theorem cast_sub_trunc (p n : ℕ) : ((p - n : ℕ) : ℚ) - ((n - p : ℕ) : ℚ) = (p : ℚ) - n := by
  rcases le_total p n with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring

theorem val_qmk (p n d : ℕ) : val (qmk p n d) = ((p : ℚ) - n) / d := by
  show (((Nat.sub p n : ℕ) : ℚ) - ((Nat.sub n p : ℕ) : ℚ)) / d = _
  rw [Nat.sub_eq, Nat.sub_eq, cast_sub_trunc]

theorem val_zero_den (a : DQ) (h : a.d = 0) : val a = 0 := by
  unfold val; rw [h]; simp

theorem val_qadd (a b : DQ) : val (qadd a b) = val a + val b := by
  unfold qadd
  simp only [brec_eq, Nat.beq_eq]
  by_cases ha : a.d = 0
  · rw [if_pos ha, val_zero_den a ha, zero_add]
  · by_cases hb : b.d = 0
    · rw [if_neg ha, if_pos hb, val_zero_den b hb, add_zero]
    · rw [if_neg ha, if_neg hb, val_qmk]
      unfold val
      simp only [Nat.add_eq, Nat.mul_eq]
      have ha' : (a.d : ℚ) ≠ 0 := by exact_mod_cast ha
      have hb' : (b.d : ℚ) ≠ 0 := by exact_mod_cast hb
      push_cast
      field_simp
      ring

theorem val_qneg (a : DQ) : val (qneg a) = -val a := by
  unfold qneg val; simp only; ring

theorem val_qsub (a b : DQ) : val (qsub a b) = val a - val b := by
  unfold qsub; rw [val_qadd, val_qneg]; ring

theorem val_qmul (a b : DQ) : val (qmul a b) = val a * val b := by
  unfold qmul val
  simp only [Nat.add_eq, Nat.mul_eq]
  push_cast
  rw [div_mul_div_comm]
  congr 1
  ring

theorem val_qinv (a : DQ) : val (qinv a) = (val a)⁻¹ := by
  unfold qinv
  rw [brec_eq]
  unfold val
  split_ifs with h
  · have h' : a.n ≤ a.p := Nat.le_of_ble_eq_true h
    simp only [Nat.sub_eq]
    rw [Nat.cast_sub h', inv_div]
    simp
  · have h' : a.p < a.n := by
      rcases Nat.lt_or_ge a.p a.n with h1 | h1
      · exact h1
      · exact absurd (Nat.ble_eq_true_of_le h1) h
    simp only [Nat.sub_eq]
    rw [Nat.cast_sub h'.le, inv_div]
    simp only [CharP.cast_eq_zero, zero_sub]
    rw [neg_div, ← div_neg, neg_sub]

theorem val_qdiv (a b : DQ) : val (qdiv a b) = val a / val b := by
  unfold qdiv; rw [val_qmul, val_qinv, div_eq_mul_inv]

theorem val_qabs (a : DQ) : val (qabs a) = |val a| := by
  unfold qabs val
  simp only [Nat.add_eq, Nat.sub_eq, CharP.cast_eq_zero, sub_zero]
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℚ) a.d)]
  congr 1
  rcases le_total a.p a.n with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_add, Nat.cast_sub h, abs_of_nonpos (by
      have : (a.p : ℚ) ≤ a.n := by exact_mod_cast h
      linarith)]
    push_cast; ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_add, Nat.cast_sub h, abs_of_nonneg (by
      have : (a.n : ℚ) ≤ a.p := by exact_mod_cast h
      linarith)]
    push_cast; ring

/-- The floor pair: `P - N ≤ D · val a`. -/
theorem qfloor_le (D : ℕ) (a : DQ) : ((qfloor D a).1 : ℚ) - (qfloor D a).2 ≤ D * val a := by
  unfold qfloor val
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
  show (((a.p - a.n) * D / a.d : ℕ) : ℚ) - (((a.n - a.p) * D + a.d - 1) / a.d : ℕ) ≤ _
  rcases Nat.eq_zero_or_pos a.d with hd | hd
  · rw [hd]; simp
  have hdq : (0 : ℚ) < a.d := by exact_mod_cast hd
  rcases le_total a.n a.p with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_mul, Nat.zero_add,
      Nat.div_eq_of_lt (by omega : a.d - 1 < a.d)]
    have h1 : (((a.p - a.n) * D / a.d : ℕ) : ℚ) ≤ (((a.p - a.n) * D : ℕ) : ℚ) / a.d := Nat.cast_div_le
    have h2 : (((a.p - a.n) * D : ℕ) : ℚ) / a.d = D * (((a.p : ℚ) - a.n) / a.d) := by
      rw [Nat.cast_mul, Nat.cast_sub h]; ring
    simp only [CharP.cast_eq_zero, sub_zero]
    linarith
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_mul, Nat.zero_div]
    have h1 := ceil_div_mul_ge ((a.n - a.p) * D) a.d hd
    have h2 : (((a.n - a.p) * D : ℕ) : ℚ) ≤ ((((a.n - a.p) * D + a.d - 1) / a.d : ℕ) : ℚ) * a.d := by
      exact_mod_cast h1
    have h3 : (((a.n - a.p) * D : ℕ) : ℚ) = -(D * ((a.p : ℚ) - a.n)) := by
      rw [Nat.cast_mul, Nat.cast_sub h]; ring
    rw [h3] at h2
    simp only [CharP.cast_eq_zero, zero_sub]
    rw [mul_div_assoc', neg_le, ← neg_div, div_le_iff₀ hdq]
    linarith

/-! ## Folds and kernel list functions -/

theorem val_one : val (DQ.mk 1 0 1) = 1 := by unfold val; norm_num
theorem val_zero : val (DQ.mk 0 0 1) = 0 := by unfold val; norm_num

theorem val_qprodMap (g : ℕ → DQ) (l : List ℕ) :
    val (qprodMap g l) = (l.map fun x => val (g x)).prod := by
  induction l with
  | nil => exact val_one
  | cons x l ih =>
    show val (qmul (g x) (qprodMap g l)) = _
    rw [val_qmul, ih, List.map_cons, List.prod_cons]

theorem val_qsumMap (g : ℕ → DQ) (l : List ℕ) :
    val (qsumMap g l) = (l.map fun x => val (g x)).sum := by
  induction l with
  | nil => exact val_zero
  | cons x l ih =>
    show val (qadd (g x) (qsumMap g l)) = _
    rw [val_qadd, ih, List.map_cons, List.sum_cons]

theorem ds2LenN_eq (l : List ℕ) : ds2LenN l = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => show Nat.add (ds2LenN l) 1 = _; rw [ih]; rfl

theorem zip4_eq (b js : List ℕ) : zip4 b js = List.zipWith (fun c j => 4 * c + j) b js := by
  induction b generalizing js with
  | nil => rfl
  | cons c b ih =>
    cases js with
    | nil => rfl
    | cons j js => show Nat.add (Nat.mul 4 c) j :: zip4 b js = _; rw [ih]; rfl

theorem offsN_eq (k : ℕ) : offsN k = ds2Offsets k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show List.append (List.map (List.cons 0) (offsN k)) (List.append (List.map (List.cons 1) (offsN k))
      (List.append (List.map (List.cons 2) (offsN k)) (List.map (List.cons 3) (offsN k)))) = _
    rw [ih]
    simp [ds2Offsets, List.range_succ, List.flatMap]

theorem nodeN_eq (S : ℕ) (ms : List ℕ) : nodeN S ms = ds2Node S ms := by
  unfold nodeN ds2Node
  rw [ds2SumN_eq, ds2LenN_eq]
  rfl

theorem ds2Nth2_eq (l : List (List ℕ)) (i : ℕ) : ds2Nth2 l i = l.getD i [] := by
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons x l ih => cases i with
    | zero => rfl
    | succ j => show ds2Nth2 l j = _; rw [ih]; rfl

/-! ## Closed forms of the frozen constants -/

theorem val_qgv (G : List (List ℕ)) (i : ℕ) : val (qgv G i) = ds2Gv (gridF G) i := by
  unfold val qgv ds2Gv
  simp only [Nat.mul_eq]
  push_cast
  ring

theorem val_qerr : val qerr = ds2GridErr := by
  unfold val qerr ds2GridErr; norm_num

theorem val_qlogLo (m : ℕ) : val (qlogLo m) = ds2LogLo m := by
  unfold val qlogLo ds2LogLo
  simp only [Nat.mul_eq, Nat.add_eq]
  have h : (2 * (m : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem ds2W2_cast (m : ℕ) : (ds2W2 m : ℚ) = (2 * m + 1) ^ 2 - 1 := by
  unfold ds2W2; simp only [Nat.mul_eq, Nat.add_eq]; push_cast; ring

theorem logHi_form (w : ℚ) (hw : w ≠ 0) (hw1 : w ^ 2 - 1 ≠ 0) :
    2 * (1 / w) + 2 * (1 / w) ^ 3 / 3 + 2 * (1 / w) ^ 5 / (5 * (1 - (1 / w) ^ 2)) =
      (30 * ((w ^ 2 - 1 + 1) * (w ^ 2 - 1)) + 10 * (w ^ 2 - 1) + 6 - 0) /
        (15 * (w * (w ^ 2 - 1 + 1) * (w ^ 2 - 1))) := by
  have h1 : 1 - (1 / w) ^ 2 = (w ^ 2 - 1) / w ^ 2 := by field_simp
  rw [h1]
  field_simp
  ring

theorem xHi_form (w : ℚ) (hw : w ≠ 0) (hw1 : w ^ 2 - 1 ≠ 0) :
    (1 / w) ^ 2 / 3 + (1 / w) ^ 4 / (5 * (1 - (1 / w) ^ 2)) =
      (5 * (w ^ 2 - 1) + 3 - 0) / (15 * ((w ^ 2 - 1 + 1) * (w ^ 2 - 1))) := by
  have h1 : 1 - (1 / w) ^ 2 = (w ^ 2 - 1) / w ^ 2 := by field_simp
  rw [h1]
  field_simp
  ring

theorem w_facts {m : ℕ} (hm : 1 ≤ m) :
    (2 * (m : ℚ) + 1) ≠ 0 ∧ (2 * (m : ℚ) + 1) ^ 2 - 1 ≠ 0 := by
  have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
  constructor
  · positivity
  · nlinarith

theorem val_qlogHi {m : ℕ} (hm : 1 ≤ m) : val (qlogHi m) = ds2LogHi m := by
  obtain ⟨hw, hw1⟩ := w_facts hm
  unfold val qlogHi ds2LogHi
  simp only [Nat.mul_eq, Nat.add_eq]
  rw [logHi_form _ hw hw1]
  push_cast [ds2W2_cast]
  ring

theorem val_qxHi {m : ℕ} (hm : 1 ≤ m) : val (qxHi m) = ds2XHi m := by
  obtain ⟨hw, hw1⟩ := w_facts hm
  unfold val qxHi ds2XHi
  simp only [Nat.mul_eq, Nat.add_eq]
  rw [xHi_form _ hw hw1]
  push_cast [ds2W2_cast]
  ring

/-- The volume and moment constants of the cut sub-boxes. -/
theorem val_volC_momC {k m : ℕ} (hk : k ≤ 4) (hm : 1 ≤ m) (hmk : m < k) :
    val (volCN k m) = ds2VolC k m ∧ val (momCN k m) = ds2MomC k m := by
  interval_cases k <;> interval_cases m <;>
    simp [volCN, momCN, ds2VolC, ds2MomC, val, brec_eq, List.range_succ, Nat.choose,
      Nat.factorial] <;> norm_num

end Goldbach.DS2Mean
