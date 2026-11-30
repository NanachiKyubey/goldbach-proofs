import GBLinnikDir14CompactRaw2
import GBLinnikDir14CompactCore

open MeasureTheory
namespace GBLinnikDir14.Compact.R2
open GBLinnikDir14 GBLinnikTransfer
set_option maxRecDepth 100000
set_option maxHeartbeats 0
abbrev idx : Fin 4 := ⟨2,by decide⟩
theorem tilt_code : tilt = T idx := by decide +kernel

theorem moment (K : ℕ) (hK : 71≤K) (hK' : K≤139) :
    ∫ x in (0:ℝ)..1, orbitProduct (oscillators K (T idx)) x ≤ U idx K := by
  rw [←tilt_code]
  apply (recipe_bound (by decide) (by norm_num [tilt]) (by norm_num [tilt]) hK hK' raw_ok).trans
  change ((raw.lamN:ℝ)/raw.lamD)^(K-29)*raw.beta ≤
    (GBLinnikDir14.Compaction.fromPower raw.beta raw.lamN raw.lamD (K-29):ℝ)
  exact GBLinnikDir14.Compaction.cap_from_power _ _ _ _ raw_ok.lam_pos

end GBLinnikDir14.Compact.R2
#print axioms GBLinnikDir14.Compact.R2.moment
