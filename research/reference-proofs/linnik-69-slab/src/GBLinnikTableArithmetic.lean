import GBLinnikTableInterface

namespace GBLinnikTableArithmetic
open GBLinnikStrictBudget GBLinnikTable

structure Record where
  cell : Cell
  degree : ℕ
  shiftLoss : ℚ
  unsplittable : ℚ
  exceptionalMajor : ℚ
  remainingMajor : ℚ
  cutoff : ℚ
  energy : ℚ
  exceptionalMinor : ℚ
  majorAll : ℚ
  majorOne : ℚ
  dyadic : ℚ
  deriving DecidableEq, Inhabited

def Record.charge (r : Record) : ℚ :=
  r.shiftLoss + r.unsplittable + (r.exceptionalMajor + r.remainingMajor) +
    r.cutoff*r.energy + r.exceptionalMinor + (r.majorAll+r.cutoff*r.majorOne+r.dyadic)

noncomputable def Record.toBudget (r : Record) : Budget :=
  ⟨r.shiftLoss, r.unsplittable, r.exceptionalMajor, r.remainingMajor, r.cutoff,
    r.energy, r.exceptionalMinor, r.majorAll, r.majorOne, r.dyadic⟩

theorem Record.cast_charge (r : Record) : (r.charge : ℝ) = r.toBudget.charge := by
  unfold Record.charge Record.toBudget Budget.charge
  norm_cast

def Record.validBudget (r : Record) : Prop :=
  7 ≤ r.degree ∧ r.degree ≤ 10 ∧ 0 ≤ r.cutoff ∧ 0 ≤ r.unsplittable ∧
  r.charge ≤ 9745/10000
instance (r : Record) : Decidable (r.validBudget) := by
  unfold Record.validBudget
  infer_instance

theorem Record.validBudget_spec {r : Record} (h : r.validBudget) :
    7 ≤ r.degree ∧ r.degree ≤ 10 ∧ 0 ≤ r.toBudget.cutoff ∧
    0 ≤ r.toBudget.unsplittable ∧ r.toBudget.charge ≤ 9745/10000 := by
  obtain ⟨hd,hD,hC,hU,hQ⟩ := h
  refine ⟨hd,hD,?_,?_,?_⟩
  · change (0:ℝ) ≤ (r.cutoff : ℝ)
    exact_mod_cast hC
  · change (0 : ℝ) ≤ (r.unsplittable : ℝ)
    exact_mod_cast hU
  · rw [← r.cast_charge]
    have hQR : (r.charge : ℝ) ≤ ((9745/10000 : ℚ) : ℝ) := by exact_mod_cast hQ
    push_cast at hQR
    exact hQR

def lookup (rs : List Record) (c : Cell) : Option Record := rs.find? (fun r => decide (r.cell = c))

def tableOK (rs : List Record) : Prop :=
  ∀ c ∈ valid, ((lookup rs c).map (fun r => decide r.validBudget)).getD false = true

instance (rs : List Record) : Decidable (tableOK rs) := by
  unfold tableOK
  infer_instance

def entry (rs : List Record) (c : Cell) : Record := (lookup rs c).getD default

theorem entry_checked {rs : List Record} (h : tableOK rs) {c : Cell}
    (hc : c ∈ valid) : (entry rs c).validBudget := by
  have hw := h c hc
  cases he : lookup rs c with
  | none => simp [he] at hw
  | some r =>
    have hv : r.validBudget := by simpa [he] using hw
    simpa [entry, he] using hv

theorem table_spec {rs : List Record} (h : tableOK rs) :
    ∀ c ∈ valid, 7 ≤ (entry rs c).degree ∧ (entry rs c).degree ≤ 10 ∧
      0 ≤ (entry rs c).toBudget.cutoff ∧ 0 ≤ (entry rs c).toBudget.unsplittable ∧
      (entry rs c).toBudget.charge ≤ 9745/10000 := by
  intro c hc
  exact Record.validBudget_spec (entry_checked h hc)

end GBLinnikTableArithmetic
#print axioms GBLinnikTableArithmetic.table_spec
