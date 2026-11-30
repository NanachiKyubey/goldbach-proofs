import GBLinnikWeilIntegralGroup05Part00
import GBLinnikWeilIntegralGroup05Part01
import GBLinnikWeilIntegralGroup05Part02
import GBLinnikWeilIntegralGroup05Part03
import GBLinnikWeilIntegralGroup05Part04
import GBLinnikWeilIntegralGroup05Part05
import GBLinnikWeilIntegralGroup05Part06
import GBLinnikWeilIntegralGroup05Part07
import GBLinnikWeilIntegralGroup05Part08
import GBLinnikWeilIntegralGroup05Part09
import GBLinnikWeilIntegralGroup05Part10
import GBLinnikWeilIntegralGroup05Part11
import GBLinnikWeilIntegralGroup05Part12

open Set MeasureTheory
namespace GBLinnikWeilIntegralGroup05
open GBLinnikWeilIntegralGroup05Data GBLinnikWeilIntegralDataFast GBLinnikWeilCentralGrid GBLinnikWeilLogWeight

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem localAll : ∀ j ∈ Finset.range certificate.data.length, certificate.localChecks j := by
  intro j hj
  have hlen : certificate.data.length = 243 := rfl
  have h : j < 243 := hlen ▸ Finset.mem_range.mp hj
  by_cases h0 : j < 20
  · exact GBLinnikWeilIntegralGroup05Part00.local_check j (Finset.mem_Ico.mpr ⟨by omega,h0⟩)
  by_cases h1 : j < 40
  · exact GBLinnikWeilIntegralGroup05Part01.local_check j (Finset.mem_Ico.mpr ⟨by omega,h1⟩)
  by_cases h2 : j < 60
  · exact GBLinnikWeilIntegralGroup05Part02.local_check j (Finset.mem_Ico.mpr ⟨by omega,h2⟩)
  by_cases h3 : j < 80
  · exact GBLinnikWeilIntegralGroup05Part03.local_check j (Finset.mem_Ico.mpr ⟨by omega,h3⟩)
  by_cases h4 : j < 100
  · exact GBLinnikWeilIntegralGroup05Part04.local_check j (Finset.mem_Ico.mpr ⟨by omega,h4⟩)
  by_cases h5 : j < 120
  · exact GBLinnikWeilIntegralGroup05Part05.local_check j (Finset.mem_Ico.mpr ⟨by omega,h5⟩)
  by_cases h6 : j < 140
  · exact GBLinnikWeilIntegralGroup05Part06.local_check j (Finset.mem_Ico.mpr ⟨by omega,h6⟩)
  by_cases h7 : j < 160
  · exact GBLinnikWeilIntegralGroup05Part07.local_check j (Finset.mem_Ico.mpr ⟨by omega,h7⟩)
  by_cases h8 : j < 180
  · exact GBLinnikWeilIntegralGroup05Part08.local_check j (Finset.mem_Ico.mpr ⟨by omega,h8⟩)
  by_cases h9 : j < 200
  · exact GBLinnikWeilIntegralGroup05Part09.local_check j (Finset.mem_Ico.mpr ⟨by omega,h9⟩)
  by_cases h10 : j < 220
  · exact GBLinnikWeilIntegralGroup05Part10.local_check j (Finset.mem_Ico.mpr ⟨by omega,h10⟩)
  by_cases h11 : j < 240
  · exact GBLinnikWeilIntegralGroup05Part11.local_check j (Finset.mem_Ico.mpr ⟨by omega,h11⟩)
  exact GBLinnikWeilIntegralGroup05Part12.local_check j (Finset.mem_Ico.mpr ⟨by omega,h⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem certified :
    (∫ s in Ioi (0:ℝ), G ((674857/500000)) s * weight (4636951/1000000) (273739/100000) (5111/100) s)/Real.pi
      ≤ ((96773/312500):ℝ) := by
  have h := certificate.correct global localAll
  rw [show certificate.U = (674857/500000) by rfl, show certificate.b = (4636951/1000000) by rfl,
    show certificate.c = (273739/100000) by rfl, show certificate.L = (5111/100) by rfl,
    show certificate.output = (96773/312500) by rfl] at h
  norm_num at h ⊢
  exact h

#print axioms certified
end GBLinnikWeilIntegralGroup05
