import GBLinnikWeilIntegralGroup01Part00
import GBLinnikWeilIntegralGroup01Part01
import GBLinnikWeilIntegralGroup01Part02
import GBLinnikWeilIntegralGroup01Part03
import GBLinnikWeilIntegralGroup01Part04
import GBLinnikWeilIntegralGroup01Part05
import GBLinnikWeilIntegralGroup01Part06
import GBLinnikWeilIntegralGroup01Part07
import GBLinnikWeilIntegralGroup01Part08
import GBLinnikWeilIntegralGroup01Part09
import GBLinnikWeilIntegralGroup01Part10
import GBLinnikWeilIntegralGroup01Part11
import GBLinnikWeilIntegralGroup01Part12

open Set MeasureTheory
namespace GBLinnikWeilIntegralGroup01
open GBLinnikWeilIntegralGroup01Data GBLinnikWeilIntegralDataFast GBLinnikWeilCentralGrid GBLinnikWeilLogWeight

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem localAll : ∀ j ∈ Finset.range certificate.data.length, certificate.localChecks j := by
  intro j hj
  have hlen : certificate.data.length = 251 := rfl
  have h : j < 251 := hlen ▸ Finset.mem_range.mp hj
  by_cases h0 : j < 20
  · exact GBLinnikWeilIntegralGroup01Part00.local_check j (Finset.mem_Ico.mpr ⟨by omega,h0⟩)
  by_cases h1 : j < 40
  · exact GBLinnikWeilIntegralGroup01Part01.local_check j (Finset.mem_Ico.mpr ⟨by omega,h1⟩)
  by_cases h2 : j < 60
  · exact GBLinnikWeilIntegralGroup01Part02.local_check j (Finset.mem_Ico.mpr ⟨by omega,h2⟩)
  by_cases h3 : j < 80
  · exact GBLinnikWeilIntegralGroup01Part03.local_check j (Finset.mem_Ico.mpr ⟨by omega,h3⟩)
  by_cases h4 : j < 100
  · exact GBLinnikWeilIntegralGroup01Part04.local_check j (Finset.mem_Ico.mpr ⟨by omega,h4⟩)
  by_cases h5 : j < 120
  · exact GBLinnikWeilIntegralGroup01Part05.local_check j (Finset.mem_Ico.mpr ⟨by omega,h5⟩)
  by_cases h6 : j < 140
  · exact GBLinnikWeilIntegralGroup01Part06.local_check j (Finset.mem_Ico.mpr ⟨by omega,h6⟩)
  by_cases h7 : j < 160
  · exact GBLinnikWeilIntegralGroup01Part07.local_check j (Finset.mem_Ico.mpr ⟨by omega,h7⟩)
  by_cases h8 : j < 180
  · exact GBLinnikWeilIntegralGroup01Part08.local_check j (Finset.mem_Ico.mpr ⟨by omega,h8⟩)
  by_cases h9 : j < 200
  · exact GBLinnikWeilIntegralGroup01Part09.local_check j (Finset.mem_Ico.mpr ⟨by omega,h9⟩)
  by_cases h10 : j < 220
  · exact GBLinnikWeilIntegralGroup01Part10.local_check j (Finset.mem_Ico.mpr ⟨by omega,h10⟩)
  by_cases h11 : j < 240
  · exact GBLinnikWeilIntegralGroup01Part11.local_check j (Finset.mem_Ico.mpr ⟨by omega,h11⟩)
  exact GBLinnikWeilIntegralGroup01Part12.local_check j (Finset.mem_Ico.mpr ⟨by omega,h⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem certified :
    (∫ s in Ioi (0:ℝ), G ((2006331/500000)) s * weight (1901863/500000) (273739/100000) (5111/100) s)/Real.pi
      ≤ ((4870229/10000000):ℝ) := by
  have h := certificate.correct global localAll
  rw [show certificate.U = (2006331/500000) by rfl, show certificate.b = (1901863/500000) by rfl,
    show certificate.c = (273739/100000) by rfl, show certificate.L = (5111/100) by rfl,
    show certificate.output = (4870229/10000000) by rfl] at h
  norm_num at h ⊢
  exact h

#print axioms certified
end GBLinnikWeilIntegralGroup01
