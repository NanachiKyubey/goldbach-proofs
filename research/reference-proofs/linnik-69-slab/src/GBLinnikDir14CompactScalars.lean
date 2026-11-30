import GBLinnikDir14CompactScalar00
namespace GBLinnikDir14.Compact
open GBLinnikDir14
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem scalarBlock01 (i : Fin 4) :
    allGood ⟨4+i.val,by omega⟩ ∧ allCovered ⟨4+i.val,by omega⟩ := by
  have h : ∀ j : Fin 4, allGood ⟨4+j.val,by omega⟩ ∧ allCovered ⟨4+j.val,by omega⟩ :=
    by decide +kernel
  exact h i

theorem scalarBlock02 (i : Fin 4) :
    allGood ⟨8+i.val,by omega⟩ ∧ allCovered ⟨8+i.val,by omega⟩ := by
  have h : ∀ j : Fin 4, allGood ⟨8+j.val,by omega⟩ ∧ allCovered ⟨8+j.val,by omega⟩ :=
    by decide +kernel
  exact h i

theorem scalarBlock03 (i : Fin 4) :
    allGood ⟨12+i.val,by omega⟩ ∧ allCovered ⟨12+i.val,by omega⟩ := by
  have h : ∀ j : Fin 4, allGood ⟨12+j.val,by omega⟩ ∧ allCovered ⟨12+j.val,by omega⟩ :=
    by decide +kernel
  exact h i

theorem scalarBlock04 (i : Fin 4) :
    allGood ⟨16+i.val,by omega⟩ ∧ allCovered ⟨16+i.val,by omega⟩ := by
  have h : ∀ j : Fin 4, allGood ⟨16+j.val,by omega⟩ ∧ allCovered ⟨16+j.val,by omega⟩ :=
    by decide +kernel
  exact h i

theorem scalarBlock05 (i : Fin 4) :
    allGood ⟨20+i.val,by omega⟩ ∧ allCovered ⟨20+i.val,by omega⟩ := by
  have h : ∀ j : Fin 4, allGood ⟨20+j.val,by omega⟩ ∧ allCovered ⟨20+j.val,by omega⟩ :=
    by decide +kernel
  exact h i

theorem scalarBlock06 (i : Fin 4) :
    allGood ⟨24+i.val,by omega⟩ ∧ allCovered ⟨24+i.val,by omega⟩ := by
  have h : ∀ j : Fin 4, allGood ⟨24+j.val,by omega⟩ ∧ allCovered ⟨24+j.val,by omega⟩ :=
    by decide +kernel
  exact h i

theorem scalarBlock07 (i : Fin 4) :
    allGood ⟨28+i.val,by omega⟩ ∧ allCovered ⟨28+i.val,by omega⟩ := by
  have h : ∀ j : Fin 4, allGood ⟨28+j.val,by omega⟩ ∧ allCovered ⟨28+j.val,by omega⟩ :=
    by decide +kernel
  exact h i

theorem scalarBlock08 (i : Fin 4) :
    allGood ⟨32+i.val,by omega⟩ ∧ allCovered ⟨32+i.val,by omega⟩ := by
  have h : ∀ j : Fin 4, allGood ⟨32+j.val,by omega⟩ ∧ allCovered ⟨32+j.val,by omega⟩ :=
    by decide +kernel
  exact h i

theorem scalarBlock09 (i : Fin 4) :
    allGood ⟨36+i.val,by omega⟩ ∧ allCovered ⟨36+i.val,by omega⟩ := by
  have h : ∀ j : Fin 4, allGood ⟨36+j.val,by omega⟩ ∧ allCovered ⟨36+j.val,by omega⟩ :=
    by decide +kernel
  exact h i

theorem scalarBlock10 (i : Fin 4) :
    allGood ⟨40+i.val,by omega⟩ ∧ allCovered ⟨40+i.val,by omega⟩ := by
  have h : ∀ j : Fin 4, allGood ⟨40+j.val,by omega⟩ ∧ allCovered ⟨40+j.val,by omega⟩ :=
    by decide +kernel
  exact h i

theorem scalarBlock11 (i : Fin 4) :
    allGood ⟨44+i.val,by omega⟩ ∧ allCovered ⟨44+i.val,by omega⟩ := by
  have h : ∀ j : Fin 4, allGood ⟨44+j.val,by omega⟩ ∧ allCovered ⟨44+j.val,by omega⟩ :=
    by decide +kernel
  exact h i

theorem scalarBlock12 (i : Fin 4) :
    allGood ⟨48+i.val,by omega⟩ ∧ allCovered ⟨48+i.val,by omega⟩ := by
  have h : ∀ j : Fin 4, allGood ⟨48+j.val,by omega⟩ ∧ allCovered ⟨48+j.val,by omega⟩ :=
    by decide +kernel
  exact h i

theorem scalarBlock13 (i : Fin 4) :
    allGood ⟨52+i.val,by omega⟩ ∧ allCovered ⟨52+i.val,by omega⟩ := by
  have h : ∀ j : Fin 4, allGood ⟨52+j.val,by omega⟩ ∧ allCovered ⟨52+j.val,by omega⟩ :=
    by decide +kernel
  exact h i

theorem scalarBlock14 (i : Fin 4) :
    allGood ⟨56+i.val,by omega⟩ ∧ allCovered ⟨56+i.val,by omega⟩ := by
  have h : ∀ j : Fin 4, allGood ⟨56+j.val,by omega⟩ ∧ allCovered ⟨56+j.val,by omega⟩ :=
    by decide +kernel
  exact h i

theorem scalarBlock15 (i : Fin 4) :
    allGood ⟨60+i.val,by omega⟩ ∧ allCovered ⟨60+i.val,by omega⟩ := by
  have h : ∀ j : Fin 4, allGood ⟨60+j.val,by omega⟩ ∧ allCovered ⟨60+j.val,by omega⟩ :=
    by decide +kernel
  exact h i

theorem scalarBlock16 (i : Fin 4) :
    allGood ⟨64+i.val,by omega⟩ ∧ allCovered ⟨64+i.val,by omega⟩ := by
  have h : ∀ j : Fin 4, allGood ⟨64+j.val,by omega⟩ ∧ allCovered ⟨64+j.val,by omega⟩ :=
    by decide +kernel
  exact h i

theorem scalarBlock17 (i : Fin 4) :
    allGood ⟨68+i.val,by omega⟩ ∧ allCovered ⟨68+i.val,by omega⟩ := by
  have h : ∀ j : Fin 4, allGood ⟨68+j.val,by omega⟩ ∧ allCovered ⟨68+j.val,by omega⟩ :=
    by decide +kernel
  exact h i

theorem scalarBlock18 (i : Fin 4) :
    allGood ⟨72+i.val,by omega⟩ ∧ allCovered ⟨72+i.val,by omega⟩ := by
  have h : ∀ j : Fin 4, allGood ⟨72+j.val,by omega⟩ ∧ allCovered ⟨72+j.val,by omega⟩ :=
    by decide +kernel
  exact h i

theorem scalarBlock19 (i : Fin 4) :
    allGood ⟨76+i.val,by omega⟩ ∧ allCovered ⟨76+i.val,by omega⟩ := by
  have h : ∀ j : Fin 4, allGood ⟨76+j.val,by omega⟩ ∧ allCovered ⟨76+j.val,by omega⟩ :=
    by decide +kernel
  exact h i

theorem scalarBlock20 (i : Fin 4) :
    allGood ⟨80+i.val,by omega⟩ ∧ allCovered ⟨80+i.val,by omega⟩ := by
  have h : ∀ j : Fin 4, allGood ⟨80+j.val,by omega⟩ ∧ allCovered ⟨80+j.val,by omega⟩ :=
    by decide +kernel
  exact h i

theorem scalarBlock21 (i : Fin 4) :
    allGood ⟨84+i.val,by omega⟩ ∧ allCovered ⟨84+i.val,by omega⟩ := by
  have h : ∀ j : Fin 4, allGood ⟨84+j.val,by omega⟩ ∧ allCovered ⟨84+j.val,by omega⟩ :=
    by decide +kernel
  exact h i

theorem scalarBlock22 (i : Fin 4) :
    allGood ⟨88+i.val,by omega⟩ ∧ allCovered ⟨88+i.val,by omega⟩ := by
  have h : ∀ j : Fin 4, allGood ⟨88+j.val,by omega⟩ ∧ allCovered ⟨88+j.val,by omega⟩ :=
    by decide +kernel
  exact h i

theorem scalarBlock23 (i : Fin 4) :
    allGood ⟨92+i.val,by omega⟩ ∧ allCovered ⟨92+i.val,by omega⟩ := by
  have h : ∀ j : Fin 4, allGood ⟨92+j.val,by omega⟩ ∧ allCovered ⟨92+j.val,by omega⟩ :=
    by decide +kernel
  exact h i

theorem scalarBlock24 (i : Fin 4) :
    allGood ⟨96+i.val,by omega⟩ ∧ allCovered ⟨96+i.val,by omega⟩ := by
  have h : ∀ j : Fin 4, allGood ⟨96+j.val,by omega⟩ ∧ allCovered ⟨96+j.val,by omega⟩ :=
    by decide +kernel
  exact h i

theorem scalarBlock25 (i : Fin 4) :
    allGood ⟨100+i.val,by omega⟩ ∧ allCovered ⟨100+i.val,by omega⟩ := by
  have h : ∀ j : Fin 4, allGood ⟨100+j.val,by omega⟩ ∧ allCovered ⟨100+j.val,by omega⟩ :=
    by decide +kernel
  exact h i

end GBLinnikDir14.Compact
