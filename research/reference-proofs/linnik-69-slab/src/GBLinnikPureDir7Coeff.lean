import GBLinnikPureDir7ScalarGeneric
import GBLinnikPureDir7RawData
import GBLinnikPolygonCasesAll
import GBLinnikWeilExpCertificate

open GBLinnikPolygon.Batch GBLinnikWeilExpCertificate
namespace GBLinnikPureDir7
set_option maxRecDepth 200000
set_option maxHeartbeats 0

lemma prob7_exact : probabilityWeight (⟨7,by decide⟩ : Fin 28) = (1/1411:ℝ) := by
  norm_num [probabilityWeight,probabilityWeightQ,weightNumerators]


private theorem offset86_0 :
    ∀ j : Fin 24, (3817031/10000:ℚ)+(7/20:ℚ)*((j.val+4:ℕ):ℚ)
      ≤ (43/5:ℚ)*84*((layer86_0[j.val]!).hs (⟨7,by decide⟩ : Fin 28)).c := by decide +kernel

private theorem eps86_0 :
    ∀ j : Fin 24, 0 ≤ certified86_0.eps[j.val]! ∧
      (73238460912603276203554028590:ℚ)/10^45 ≤ certified86_0.eps[j.val]! * rateQ^(j.val+4) := by decide +kernel

private theorem m86_0 :
    (M86*1411)*((10^8:ℕ)^128)*(10^45:ℕ) ≤ (1972832595:ℕ)^128*73238460912603276203554028590 := by decide +kernel

theorem coeff86_0 (j : Fin 24) :
    (M86:ℝ) * Real.exp (-((43/5:ℝ)*84*((layer86_0[j.val]!).hs (⟨7,by decide⟩ : Fin 28)).real.c)) ≤
      (certified86_0.eps[j.val]!:ℝ) * probabilityWeight (⟨7,by decide⟩ : Fin 28) := by
  rw [prob7_exact]
  have he := eps86_0 j
  have hA : (1972832595:ℚ)/10^8 ≤ qSum ((3817031/10000)/128) 24 := by decide +kernel
  have hc := coefficient_of_rational M86 1972832595 73238460912603276203554028590 (j.val+4)
    _ _ (3817031/10000) he.1 he.2 (offset86_0 j) (by norm_num) hA m86_0
  push_cast at hc
  exact hc


private theorem offset86_1 :
    ∀ j : Fin 24, (477463/1250:ℚ)+(7/20:ℚ)*((j.val+4:ℕ):ℚ)
      ≤ (43/5:ℚ)*84*((layer86_1[j.val]!).hs (⟨7,by decide⟩ : Fin 28)).c := by decide +kernel

private theorem eps86_1 :
    ∀ j : Fin 24, 0 ≤ certified86_1.eps[j.val]! ∧
      (59828329057247960200891498101:ℚ)/10^45 ≤ certified86_1.eps[j.val]! * rateQ^(j.val+4) := by decide +kernel

private theorem m86_1 :
    (M86*1411)*((10^8:ℕ)^128)*(10^45:ℕ) ≤ (1976956729:ℕ)^128*59828329057247960200891498101 := by decide +kernel

theorem coeff86_1 (j : Fin 24) :
    (M86:ℝ) * Real.exp (-((43/5:ℝ)*84*((layer86_1[j.val]!).hs (⟨7,by decide⟩ : Fin 28)).real.c)) ≤
      (certified86_1.eps[j.val]!:ℝ) * probabilityWeight (⟨7,by decide⟩ : Fin 28) := by
  rw [prob7_exact]
  have he := eps86_1 j
  have hA : (1976956729:ℚ)/10^8 ≤ qSum ((477463/1250)/128) 24 := by decide +kernel
  have hc := coefficient_of_rational M86 1976956729 59828329057247960200891498101 (j.val+4)
    _ _ (477463/1250) he.1 he.2 (offset86_1 j) (by norm_num) hA m86_1
  push_cast at hc
  exact hc


private theorem offset87_0 :
    ∀ j : Fin 24, (48251/125:ℚ)+(7/20:ℚ)*((j.val+4:ℕ):ℚ)
      ≤ (43/5:ℚ)*85*((layer87_0[j.val]!).hs (⟨7,by decide⟩ : Fin 28)).c := by decide +kernel

private theorem eps87_0 :
    ∀ j : Fin 24, 0 ≤ certified87_0.eps[j.val]! ∧
      (50750699232517683242617043109:ℚ)/10^45 ≤ certified87_0.eps[j.val]! * rateQ^(j.val+4) := by decide +kernel

private theorem m87_0 :
    (M87*1411)*((10^8:ℕ)^128)*(10^45:ℕ) ≤ (2040311326:ℕ)^128*50750699232517683242617043109 := by decide +kernel

theorem coeff87_0 (j : Fin 24) :
    (M87:ℝ) * Real.exp (-((43/5:ℝ)*85*((layer87_0[j.val]!).hs (⟨7,by decide⟩ : Fin 28)).real.c)) ≤
      (certified87_0.eps[j.val]!:ℝ) * probabilityWeight (⟨7,by decide⟩ : Fin 28) := by
  rw [prob7_exact]
  have he := eps87_0 j
  have hA : (2040311326:ℚ)/10^8 ≤ qSum ((48251/125)/128) 24 := by decide +kernel
  have hc := coefficient_of_rational M87 2040311326 50750699232517683242617043109 (j.val+4)
    _ _ (48251/125) he.1 he.2 (offset87_0 j) (by norm_num) hA m87_0
  push_cast at hc
  exact hc


private theorem offset87_1 :
    ∀ j : Fin 24, (772557/2000:ℚ)+(7/20:ℚ)*((j.val+4:ℕ):ℚ)
      ≤ (43/5:ℚ)*85*((layer87_1[j.val]!).hs (⟨7,by decide⟩ : Fin 28)).c := by decide +kernel

private theorem eps87_1 :
    ∀ j : Fin 24, 0 ≤ certified87_1.eps[j.val]! ∧
      (41468761744474083911177931160:ℚ)/10^45 ≤ certified87_1.eps[j.val]! * rateQ^(j.val+4) := by decide +kernel

private theorem m87_1 :
    (M87*1411)*((10^8:ℕ)^128)*(10^45:ℕ) ≤ (2044627636:ℕ)^128*41468761744474083911177931160 := by decide +kernel

theorem coeff87_1 (j : Fin 24) :
    (M87:ℝ) * Real.exp (-((43/5:ℝ)*85*((layer87_1[j.val]!).hs (⟨7,by decide⟩ : Fin 28)).real.c)) ≤
      (certified87_1.eps[j.val]!:ℝ) * probabilityWeight (⟨7,by decide⟩ : Fin 28) := by
  rw [prob7_exact]
  have he := eps87_1 j
  have hA : (2044627636:ℚ)/10^8 ≤ qSum ((772557/2000)/128) 24 := by decide +kernel
  have hc := coefficient_of_rational M87 2044627636 41468761744474083911177931160 (j.val+4)
    _ _ (772557/2000) he.1 he.2 (offset87_1 j) (by norm_num) hA m87_1
  push_cast at hc
  exact hc

end GBLinnikPureDir7
#print axioms GBLinnikPureDir7.coeff86_0
