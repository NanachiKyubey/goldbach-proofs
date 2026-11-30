import GBLinnikAngularExactRetainedCore
import GBLinnikAngularMomentQ31Caps
open Finset
namespace GBLinnikAngularExactRetained
open GBLinnikAngularFiniteRadii GBLinnikAngularMomentHistogram

theorem coreSet_31 (K : ℕ) : trigSet31 K=cutSet 31 := by
  ext q
  simp only [trigSet31,cutSet,mem_filter,mem_Icc]
  have ht : 31≤cutoffFor K := by unfold cutoffFor; split <;> decide
  constructor
  · rintro ⟨⟨⟨h3,_⟩,hS⟩,h31⟩; exact ⟨⟨h3,h31⟩,hS⟩
  · rintro ⟨⟨h3,h31⟩,hS⟩
    exact ⟨⟨⟨h3,h31.trans ht⟩,hS⟩,h31⟩

end GBLinnikAngularExactRetained
