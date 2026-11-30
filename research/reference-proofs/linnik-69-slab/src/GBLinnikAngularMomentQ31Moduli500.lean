import GBLinnikAngularMomentQ31Caps
open Finset
namespace GBLinnikAngularMomentHistogram
open GBLinnikAngularFiniteRadii
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def q31List500 : List ℕ := [33, 35, 37, 39, 41, 43, 47, 51, 53, 55, 57, 59, 61, 65, 67, 69, 71, 73, 77, 79, 83, 85, 87, 89, 91, 93, 95, 97, 101, 103, 105, 107, 109, 111, 113, 115, 119, 123, 127, 129, 131, 133, 137, 139, 141, 143, 145, 149, 151, 155, 157, 159, 161, 163, 165, 167, 173, 177, 179, 181, 183, 185, 187, 191, 193, 195, 197, 199, 201, 203, 205, 209, 211, 213, 215, 217, 219, 221, 223, 227, 229, 231, 233, 235, 237, 239, 241, 247, 249, 251, 253, 255, 257, 259, 263, 265, 267, 269, 271, 273, 277, 281, 283, 285, 287, 291, 293, 295, 299, 301, 303, 305, 307, 309, 311, 313, 317, 319, 321, 323, 327, 329, 331, 335, 337, 339, 341, 345, 347, 349, 353, 355, 357, 359, 365, 367, 371, 373, 377, 379, 381, 383, 385, 389, 391, 393, 395, 397, 399, 401, 403, 407, 409, 411, 413, 415, 417, 419, 421, 427, 429, 431, 433, 435, 437, 439, 443, 445, 447, 449, 451, 453, 455, 457, 461, 463, 465, 467, 469, 471, 473, 479, 481, 483, 485, 487, 489, 491, 493, 497, 499]
def q31Set500 := q31List500.toFinset
theorem q31_eq500 : momentSet31 71 = q31Set500 := by
  unfold momentSet31 cutoffFor q31Set500
  simp only [ite_eq_left (by decide : 71<96)]
  decide +kernel
theorem q31_pos_le500 : ∀ q ∈ q31Set500, 0<q ∧ q≤500 := by
  rw [←q31_eq500]
  intro q hq
  have h := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1)
  exact ⟨by omega, h.2⟩
def commonDen500 : ℕ := 23706821873824746038272823282224170393538637717822697026001681900913799977627265058744488185829019288576000000
theorem commonDen_pos500 : 0<commonDen500 := by decide
theorem commonDen_dvd500 : ∀ q ∈ q31Set500, q.totient^2 ∣ commonDen500 := by
  have hh : ∀ i : Fin 191, (q31List500.get ⟨i.val, by exact i.isLt⟩).totient^2 ∣ commonDen500 :=
    by decide +kernel
  intro q hq
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hq)
  have hq' := hh ⟨i.val,by exact i.isLt⟩
  change (q31List500.get i).totient^2 ∣ commonDen500 at hq'
  rwa [hi] at hq'
end GBLinnikAngularMomentHistogram
