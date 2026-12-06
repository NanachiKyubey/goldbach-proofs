import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6FiniteNet

/-! The compact225 certificate fields and its exact interval-ledger implication. -/

namespace Goldbach.DS6.Finite

open scoped Classical

noncomputable section

theorem compact225_range : (1 / 8 : ℚ) < compact225.exponent ∧ compact225.exponent < 1 / 7 := by
  norm_num [compact225]

theorem compact225_grid : compactGrid.Valid compact225.exponent := by
  constructor
  · decide
  · norm_num [compactGrid, compact225, Grid.exponent]
  · norm_num [compactGrid, compact225]
  · norm_num [compactGrid, compact225]
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b hb
    simp [compactGrid] at hb ⊢
    omega
  · decide
  · decide
  · intro b hb
    simp [compactGrid] at hb ⊢
    tauto
  · intro b hb
    exact hb

theorem compact225_prime : Table.score compactGrid compactD1.table .prime = 1 := by
  have h : sameLanes (compactD1.coeff .constant) ⟨10000000, 0⟩ = true := by decide +kernel
  rw [Table.score, ← coeff_value, sameLanes_sound h]
  norm_num [NatTable.table, compactD1, DS5Score.Lanes.value]

def compactState1 : ResidualState RoughType RoughType :=
  ResidualState.start .prime .prime (compactD1.table.score compactGrid)

def compactState2 : ResidualState RoughType RoughType :=
  compactState1.subtractRight (compactD2.table.score compactGrid)

def compactState3 : ResidualState RoughType RoughType :=
  compactState2.subtractLeft (compactD3.table.score compactGrid)

def compactState4 : ResidualState RoughType RoughType :=
  compactState3.subtractRight (compactD4.table.score compactGrid)

private def μ := typeMean compact225.exponent

def d1 : Interval :=
  ⟨613570098201337831179 / 2000000000000000000000, 3067866294517963419259 / 10000000000000000000000⟩
def d2 : Interval :=
  ⟨182678744319590685087815836417 / 100000000000000000000000000000,
    1141742710466354812146571599 / 625000000000000000000000000⟩
def d3 : Interval :=
  ⟨176175018288594024544832149 / 625000000000000000000000000,
    1409400973035965392676652701 / 5000000000000000000000000000⟩
def d4 : Interval :=
  ⟨31965731341638326983632146297 / 100000000000000000000000000000,
    31965758039561324099755444221 / 100000000000000000000000000000⟩
def r1 : Interval :=
  ⟨1498341152559281096501 / 10000000000000000000000, 374585345289405918437 / 2500000000000000000000⟩
def r2 : Interval :=
  ⟨4876706053264618160630138367 / 50000000000000000000000000000,
    9753430004518836248879700601 / 100000000000000000000000000000⟩
def r3 : Interval :=
  ⟨346608066133055539451927779 / 20000000000000000000000000000,
    346608294020912149220503477 / 20000000000000000000000000000⟩
def r4 : Interval :=
  ⟨97217665425542803877389 / 100000000000000000000000000000,
    97217706678412877230209 / 100000000000000000000000000000⟩
def u4 : ℝ := 43561564788362174897919 / 10000000000000000000000

/-- Exact endpoint obligations of the compact225 ledger, with both prime
atoms included by `typeMean`. -/
structure Compact225Intervals : Prop where
  D1 : d1.Contains (μ (compactD1.table.score compactGrid))
  D2 : d2.Contains (μ (compactD2.table.score compactGrid))
  D3 : d3.Contains (μ (compactD3.table.score compactGrid))
  D4 : d4.Contains (μ (compactD4.table.score compactGrid))
  R1 : r1.Contains (μ compactState1.left)
  R2 : r2.Contains (μ compactState2.right)
  R3 : r3.Contains (μ compactState3.left)
  R4 : r4.Contains (μ compactState4.right)
  rough : μ (fun _ => 1) ≤ u4

/-- The exact recorded numerator and denominator give the lower bound after
all signed products, the terminal correction, and the allowance. -/
theorem compact225_net_of_intervals (h : Compact225Intervals) : (compact225.margin : ℝ) ≤ compact225.net := by
  have hP : μ (indicator RoughType.prime) = 1 := by
    simp [μ, typeMean, indicator]
  let s1 := NetBounds.start μ μ .prime .prime (compactD1.table.score compactGrid) d1 r1 h.D1 h.R1 hP
  let s2 := s1.rightStep (compactD2.table.score compactGrid) d2 r2 h.D2 h.R2
  let s3 := s2.leftStep (compactD3.table.score compactGrid) d3 r3 h.D3 h.R3
  let s4 := s3.rightStep (compactD4.table.score compactGrid) d4 r4 h.D4 h.R4
  have hL : 0 ≤ μ compact225.state.left := le_trans (by norm_num [r3]) h.R3.1
  have hR : 0 ≤ μ compact225.state.right := le_trans (by norm_num [r4]) h.R4.1
  refine le_trans ?_ (NetBounds.net_sound (w := compact225) s4 h.rough (by norm_num [u4])
    (by norm_num [compact225]) hL hR)
  norm_num [s4, s3, s2, s1, NetBounds.start, NetBounds.rightStep, NetBounds.leftStep, Interval.upperProduct,
    d1, d2, d3, d4, r1, r2, r3, r4, u4, compact225, allowance, max_def]

/-- The frozen certificate follows from the exact ledger and the open-type
peak check. -/
theorem compact225_certificate_of_checks (hm : Compact225Intervals)
    (hpeak : compact225.state.terminalBound compact225.terminalSlot compact225.peak
      compact225.leftGrid.openType compact225.rightGrid.openType) : Certificate compact225 where
  range := compact225_range
  leftGrid := compact225_grid
  rightGrid := compact225_grid
  firstScale := by norm_num [Table.Valid, compact225, NatTable.table, compactD1]
  pairScales := by
    intro pair hp
    change pair ∈ [(compactD2.table, compactD3.table)] at hp
    simp only [List.mem_singleton] at hp
    subst pair
    norm_num [Table.Valid, NatTable.table, compactD2, compactD3]
  lastScale := by
    intro D hD
    change D ∈ [compactD4.table] at hD
    simp only [List.mem_singleton] at hD
    subst D
    norm_num [Table.Valid, NatTable.table, compactD4]
  prime := compact225_prime
  peak := by norm_num [compact225]
  terminal := hpeak
  margin := ⟨by norm_num [compact225], compact225_net_of_intervals hm⟩

end
end Goldbach.DS6.Finite
