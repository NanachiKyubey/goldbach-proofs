import GBLinnikEnergyRowData
import GBLinnikMajorAnalyticCompactMersenneData
import GBLinnikMajorAnalyticCompactPrimorialCert

open Finset
namespace GBLinnikEnergyRowData
open GBLinnikMajorAnalyticCompactGeometryPull

theorem lagCap_sound {s : ℕ} (hs : 0<s) (hS : s≤138) :
    absLagCap 500 s ≤ (TU s:ℝ) := by
  unfold TU
  refine lagCapRat_le (Or.inr rfl) hs hS ?_
  intro i hi hp
  exact lagItem_one i hi hp primeProduct2048_eq

theorem lagSU_sound {s : ℕ} (hs : 0<s) (hS : s≤138) :
    rawSU s (lagAt s).2.1 ≤ SU s := by
  obtain ⟨he,hm⟩ := keys_lagAt hs hS
  have hh := (lag_checked (lagAt s) hm).2.2.1
  simpa only [he] using hh

theorem lagTU_pos {s : ℕ} (hs : 0<s) (hS : s≤138) :
    0≤(TU s:ℝ) := by
  obtain ⟨he,hm⟩ := keys_lagAt hs hS
  exact (Rat.cast_nonneg (K:=ℝ)).mpr (he ▸ (lag_checked (lagAt s) hm).2.1)

theorem lagSU_pos {s : ℕ} (hs : 0<s) (hS : s≤138) :
    0≤(SU s:ℝ) := by
  obtain ⟨he,hm⟩ := keys_lagAt hs hS
  exact (Rat.cast_nonneg (K:=ℝ)).mpr (he ▸ (lag_checked (lagAt s) hm).1)

theorem lagSU_TU_le {s : ℕ} (hs : 0<s) (hS : s≤138) :
    (SU s:ℝ)+(TU s:ℝ)≤4 := by
  obtain ⟨he,hm⟩ := keys_lagAt hs hS
  have h := (lag_checked (lagAt s) hm).2.2.2
  rw [he] at h
  exact_mod_cast h

#print axioms lagCap_sound
#print axioms lagSU_TU_le
end GBLinnikEnergyRowData
