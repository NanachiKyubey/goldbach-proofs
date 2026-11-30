import GBLinnikWeilCentralGrid
import GBLinnikWeilLastParameters
open Set
namespace GBLinnikWeilLastWidth
open GBLinnikWeilCentralGrid GBLinnikWeilJointShape

theorem width_mono {U U' : ℝ} (hU : 0 ≤ U) (hh : U ≤ U') (t : ℝ) :
    G U t ≤ G U' t := by
  unfold G maxJoint
  apply csSup_le (s:=GBLinnikWeilEndpoint.joint |t| '' Icc 0 U) ⟨GBLinnikWeilEndpoint.joint |t| 0, ⟨0, ⟨le_rfl,hU⟩, rfl⟩⟩
  rintro v ⟨u,hu,rfl⟩
  exact joint_le_maxJoint hu.1 (hu.2.trans hh)

theorem true_width_comparison {u : ℝ} (hlo : 0.9502 ≤ u) (hhi : u ≤ 1) (t : ℝ) :
    G (2*Real.pi/(u*(2.3:ℝ)^2)) t ≤ G (5/4) t :=
  let hh := GBLinnikWeilLastParameters.row_U hlo hhi
  width_mono ((by norm_num : (0:ℝ) ≤ 1).trans hh.1) hh.2 t

#print axioms true_width_comparison
end GBLinnikWeilLastWidth
