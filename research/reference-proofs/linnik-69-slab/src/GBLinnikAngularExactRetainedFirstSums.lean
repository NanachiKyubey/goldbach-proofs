import GBLinnikAngularExactRetainedPeriod
open Finset
namespace GBLinnikAngularExactRetained
open GBLinnikAngularFiniteRadii GBLinnikAngularSharedGrid GBLinnikAngularRotationFixed GBLinnikAngularMomentHistogram
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def retainedFirst : Finset ℕ := {129, 257, 3, 255, 5, 7, 11, 13, 15, 17, 273, 19, 21, 23, 151, 29, 31, 33, 35, 37, 39, 41, 43, 47, 51, 53, 55, 57, 59, 61, 65, 67, 195, 69, 455, 73, 85, 341, 89, 217, 91, 93, 105, 381, 127}
def firstCaps : List (ℕ × ℕ) := [(3, 28085594060), (5, 80534306), (7, 1391107664), (11, 16240983), (13, 13515123), (15, 326775999), (17, 45992115), (19, 9001999), (21, 13575719), (23, 7717662), (29, 5786148), (31, 137476926), (33, 10787717), (35, 6750762), (37, 4500156), (39, 7030252), (41, 4292828), (43, 13290964), (47, 3531321), (51, 7743184), (53, 3115651), (55, 4070882), (57, 4730345), (59, 2793234), (61, 2700075), (65, 23316546), (67, 2454568), (69, 3682561), (73, 5521688), (85, 12873109), (89, 6399399), (91, 5299201), (93, 3283036), (105, 4458281), (127, 18545283), (129, 2566336), (151, 2159525), (195, 2607586), (217, 1070338), (255, 16078877), (257, 2741481), (273, 2009985), (341, 2171046), (381, 907431), (455, 1721605)]
def firstCap (q : ℕ) : ℚ :=
  (((firstCaps.find? (fun x => x.1=q)).getD (0,0)).2:ℚ)/10^12

theorem first_retained_eq : trigSet 71 = retainedFirst := by
  rw [trigSet_eq_fast]
  decide +kernel

theorem first_cap_sum : (∑ q∈retainedFirst, firstCap q) ≤ trigQ 71 9 := by decide +kernel

theorem first_conditional_trig
    (hCaps : ∀ q∈retainedFirst, qCharge 71 9 q ≤ firstCap q) {N : ℕ} (hN : 10^20≤N) (hC : (2:ℝ)^71≤(101/800)*(N:ℝ)) :
    (∑ q∈trigSet 71, actualQ N 71 9 q) ≤ (trigQ 71 9 : ℝ) := by
  rw [first_retained_eq]
  apply le_trans _ ((Rat.cast_le (K:=ℝ)).mpr first_cap_sum)
  rw [Rat.cast_sum]
  apply sum_le_sum
  intro q hq
  have hm : q∈trigSet 71 := first_retained_eq.symm ▸ hq
  obtain ⟨hL,hQ⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp hm).1).1
  have hQ' : q≤2000 := hQ.trans (by decide)
  exact (qCharge_sound hN (by decide) (by decide) hL hQ' hC).trans
    ((Rat.cast_le (K:=ℝ)).mpr (hCaps q hq))

end GBLinnikAngularExactRetained
#print axioms GBLinnikAngularExactRetained.first_conditional_trig
