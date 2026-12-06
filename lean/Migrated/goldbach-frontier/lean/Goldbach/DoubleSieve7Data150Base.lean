import Goldbach.DoubleSieve7FiniteNet
import Goldbach.DoubleSieve7Data150ScoreIndex
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)
open scoped Classical
noncomputable section

theorem small150_exponent : small150.exponent = (19 / 150 : ℚ) := rfl

theorem small150_range : (1/8 : ℚ) < small150.exponent ∧ small150.exponent < 1/7 := by
  norm_num [small150_exponent]

theorem witness150_scale (i : Column) : 2 * (witness150Tables.get i).scale = 20000000 := by
  cases i <;> rfl

theorem witness150Grid_valid : DS7.Grid.Valid witness150Grid small150.exponent := by
  constructor
  · decide
  · norm_num [witness150Grid, small150_exponent, DS6.Grid.exponent]
  · norm_num [witness150Grid, small150_exponent]
  · norm_num [witness150Grid]
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro b hb
    simp [witness150Grid] at hb ⊢
    omega
  · decide
  · decide
  · intro b hb
    simp [witness150Grid] at hb ⊢
    tauto
  · intro b hb
    simpa only [witness150Grid] using hb

theorem witness150Grid_short : witness150Grid.shortLimit ∈ witness150Grid.primeKnots := by decide +kernel

def witness150PrimeLanes : Component → Lanes
  | .rough => ⟨20000000, 0⟩
  | .score .first => ⟨20000000, 0⟩
  | .residual .first => ⟨0, 0⟩
  | .score .second => ⟨20000000, 0⟩
  | .residual .second => ⟨0, 0⟩
  | .score .third => ⟨12923076, 0⟩
  | .residual .third => ⟨0, 0⟩
  | .score .fourth => ⟨0, 0⟩
  | .residual .fourth => ⟨0, 0⟩
  | .score .fifth => ⟨0, 0⟩
  | .residual .fifth => ⟨0, 0⟩

theorem witness150PrimeLanes_checked : MeshSide.shared.components.all
    (fun b => lanesEqual (primeNumerator witness150Grid witness150Tables 20000000 b) (witness150PrimeLanes b)) = true := by
  decide +kernel

def witness150PrimeInterval (b : Component) : Interval :=
  let v := ((witness150PrimeLanes b).value : ℝ) / 20000000
  ⟨v, v⟩

theorem witness150PrimeInterval_sound {b : Component} (hb : b ∈ MeshSide.shared.components) :
    (witness150PrimeInterval b).Contains (witness150Tables.function witness150Grid witness150Grid b .prime) := by
  have h := lanesEqual_sound (List.all_eq_true.mp witness150PrimeLanes_checked b hb)
  rw [← primeNumerator_sound witness150Grid witness150Tables witness150_scale (by norm_num) b, h]
  exact ⟨le_rfl, le_rfl⟩

theorem small150_prime : small150.tables.first.score small150.leftGrid .prime = 1 := by
  have h := witness150PrimeInterval_sound (b := .score .first) (by decide : .score .first ∈ MeshSide.shared.components)
  change (witness150PrimeInterval (.score .first)).Contains (small150.tables.first.score small150.leftGrid .prime) at h
  have hl := h.1
  have hh := h.2
  norm_num [witness150PrimeInterval, witness150PrimeLanes, Lanes.value] at hl hh
  exact le_antisymm hh hl

end

end Goldbach.DS7.Finite
