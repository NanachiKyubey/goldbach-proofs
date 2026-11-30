import GBLinnikWeilGroupData
open Set Real
namespace GBLinnikWeilPhysicalGroupRecords
open GBLinnikWeilGroupData GBLinnikSmallScalar

def groups : Fin 7 → Group := ![
  ⟨(1979/10000),(37/125),(6001757/1000000),(1735319/500000),(11/10),(288893/500000),(1179193/2000000),(517059/500000)⟩,
  ⟨(37/125),(413/1000),(2006331/500000),(1901863/500000),(11/10),(584303/1000000),(4870229/10000000),(305379/250000)⟩,
  ⟨(413/1000),(73/125),(2875903/1000000),(4150179/1000000),(209/200),(295541/500000),(104847/250000),(363137/250000)⟩,
  ⟨(73/125),(93/125),(406763/200000),(13726/3125),(209/200),(29791/50000),(3614159/10000000),(204937/125000)⟩,
  ⟨(93/125),(22/25),(399109/250000),(22801/5000),(517/500),(9361/15625),(411141/1250000),(1783057/1000000)⟩,
  ⟨(22/25),(4751/5000),(674857/500000),(4636951/1000000),(517/500),(300303/500000),(96773/312500),(1852813/1000000)⟩,
  ⟨(4751/5000),1,(5/4),(117201/25000),(517/500),(300803/500000),(3020223/10000000),(380149/200000)⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem all_checked : ∀ i, (groups i).checks := by decide +kernel

theorem medium_U {u : ℝ} (hu : 0 < u) (h : u ≤ 0.1979) : 6 ≤ 2*π/(u*cD^2) := by
  have hp : 0 < u*cD^2 := by positivity [show 0 < cD by norm_num [cD]]
  apply (le_div_iff₀ hp).2
  norm_num [cD] at *
  linarith [Real.pi_gt_d6]

theorem covers {u : ℝ} (ha : (0.1979:ℝ) ≤ u) (hv : u ≤ 1) :
    ∃ i : Fin 7, u ∈ Icc ((groups i).a:ℝ) ((groups i).v:ℝ) := by
  by_cases h0 : u ≤ ((37/125):ℝ)
  · refine ⟨0,?_⟩
    norm_num [groups,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h1 : u ≤ ((413/1000):ℝ)
  · refine ⟨1,?_⟩
    norm_num [groups,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h2 : u ≤ ((73/125):ℝ)
  · refine ⟨2,?_⟩
    norm_num [groups,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h3 : u ≤ ((93/125):ℝ)
  · refine ⟨3,?_⟩
    norm_num [groups,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h4 : u ≤ ((22/25):ℝ)
  · refine ⟨4,?_⟩
    norm_num [groups,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h5 : u ≤ ((4751/5000):ℝ)
  · refine ⟨5,?_⟩
    norm_num [groups,Set.mem_Icc] at *
    constructor <;> linarith
  refine ⟨6,?_⟩
  norm_num [groups,Set.mem_Icc] at *
  constructor <;> linarith

#print axioms all_checked
#print axioms covers
end GBLinnikWeilPhysicalGroupRecords
