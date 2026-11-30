import GBLinnikAngularMomentQ31Caps
open Finset
namespace GBLinnikAngularMomentHistogram
open GBLinnikAngularFiniteRadii
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def q31List255 : List ℕ := [33, 35, 37, 39, 41, 43, 47, 51, 53, 55, 57, 59, 61, 65, 67, 69, 71, 73, 77, 79, 83, 85, 87, 89, 91, 93, 95, 97, 101, 103, 105, 107, 109, 111, 113, 115, 119, 123, 127, 129, 131, 133, 137, 139, 141, 143, 145, 149, 151, 155, 157, 159, 161, 163, 165, 167, 173, 177, 179, 181, 183, 185, 187, 191, 193, 195, 197, 199, 201, 203, 205, 209, 211, 213, 215, 217, 219, 221, 223, 227, 229, 231, 233, 235, 237, 239, 241, 247, 249, 251, 253, 255]
def q31Set255 := q31List255.toFinset
theorem q31_eq255 : momentSet31 96 = q31Set255 := by
  unfold momentSet31 cutoffFor q31Set255
  simp only [ite_eq_right (by decide : ¬96<96)]
  decide +kernel
theorem q31_pos_le255 : ∀ q ∈ q31Set255, 0<q ∧ q≤255 := by
  rw [←q31_eq255]
  intro q hq
  have h := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1)
  exact ⟨by omega, h.2⟩
def commonDen255 : ℕ := 31877470131526653299404024273161313985738244608256000000
theorem commonDen_pos255 : 0<commonDen255 := by decide
theorem commonDen_dvd255 : ∀ q ∈ q31Set255, q.totient^2 ∣ commonDen255 := by
  have hh : ∀ i : Fin 92, (q31List255.get ⟨i.val, by exact i.isLt⟩).totient^2 ∣ commonDen255 :=
    by decide +kernel
  intro q hq
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hq)
  have hq' := hh ⟨i.val,by exact i.isLt⟩
  change (q31List255.get i).totient^2 ∣ commonDen255 at hq'
  rwa [hi] at hq'
end GBLinnikAngularMomentHistogram
