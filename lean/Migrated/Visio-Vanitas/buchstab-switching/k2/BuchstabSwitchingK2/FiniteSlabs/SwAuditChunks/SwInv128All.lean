import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128_00
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128_01
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128_02
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128_03
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128_04
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128_05
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128_06
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128_07
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128_08
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128_09
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128_10
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128_11
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128_12
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128_13
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128_14
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128_15
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128_16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def inv128Lookup (k : Nat) : Option Int := (if k ≤ 2325 then (if k ≤ 2218 then (if k ≤ 2079 then (if k ≤ 1536 then inv128Tree_00.get k else inv128Tree_01.get k) else (if k ≤ 2167 then inv128Tree_02.get k else inv128Tree_03.get k)) else (if k ≤ 2282 then (if k ≤ 2254 then inv128Tree_04.get k else inv128Tree_05.get k) else (if k ≤ 2305 then inv128Tree_06.get k else inv128Tree_07.get k))) else (if k ≤ 2382 then (if k ≤ 2357 then (if k ≤ 2342 then inv128Tree_08.get k else inv128Tree_09.get k) else (if k ≤ 2370 then inv128Tree_10.get k else inv128Tree_11.get k)) else (if k ≤ 2403 then (if k ≤ 2393 then inv128Tree_12.get k else inv128Tree_13.get k) else (if k ≤ 2412 then inv128Tree_14.get k else (if k ≤ 2421 then inv128Tree_15.get k else inv128Tree_16.get k)))))
def inv128Val (k : Nat) : Int := match inv128Lookup k with | some v => v | none => 0

theorem inv128Val_eq {k : Nat} (h1 : 513 ≤ k) (h2 : k ≤ 2432) :
    certInv128FromL k ((eps128Val (k - 1) + 1) / 2) ((eps128Val k + 1) / 2) = inv128Val k := by
  unfold inv128Val inv128Lookup
  by_cases h_2325 : k ≤ 2325
  · simp only [h_2325, ↓reduceIte]
    by_cases h_2218 : k ≤ 2218
    · simp only [h_2218, ↓reduceIte]
      by_cases h_2079 : k ≤ 2079
      · simp only [h_2079, ↓reduceIte]
        by_cases h_1536 : k ≤ 1536
        · simp only [h_1536, ↓reduceIte]
          obtain ⟨v, hv⟩ := SwNatBst.get_isSome_of_checkRange (k := k) inv128Tree_00_range (by lia) (by lia)
          simpa [hv] using inv128Tree_00_ok hv
        · simp only [h_1536, ↓reduceIte]
          obtain ⟨v, hv⟩ := SwNatBst.get_isSome_of_checkRange (k := k) inv128Tree_01_range (by lia) (by lia)
          simpa [hv] using inv128Tree_01_ok hv
      · simp only [h_2079, ↓reduceIte]
        by_cases h_2167 : k ≤ 2167
        · simp only [h_2167, ↓reduceIte]
          obtain ⟨v, hv⟩ := SwNatBst.get_isSome_of_checkRange (k := k) inv128Tree_02_range (by lia) (by lia)
          simpa [hv] using inv128Tree_02_ok hv
        · simp only [h_2167, ↓reduceIte]
          obtain ⟨v, hv⟩ := SwNatBst.get_isSome_of_checkRange (k := k) inv128Tree_03_range (by lia) (by lia)
          simpa [hv] using inv128Tree_03_ok hv
    · simp only [h_2218, ↓reduceIte]
      by_cases h_2282 : k ≤ 2282
      · simp only [h_2282, ↓reduceIte]
        by_cases h_2254 : k ≤ 2254
        · simp only [h_2254, ↓reduceIte]
          obtain ⟨v, hv⟩ := SwNatBst.get_isSome_of_checkRange (k := k) inv128Tree_04_range (by lia) (by lia)
          simpa [hv] using inv128Tree_04_ok hv
        · simp only [h_2254, ↓reduceIte]
          obtain ⟨v, hv⟩ := SwNatBst.get_isSome_of_checkRange (k := k) inv128Tree_05_range (by lia) (by lia)
          simpa [hv] using inv128Tree_05_ok hv
      · simp only [h_2282, ↓reduceIte]
        by_cases h_2305 : k ≤ 2305
        · simp only [h_2305, ↓reduceIte]
          obtain ⟨v, hv⟩ := SwNatBst.get_isSome_of_checkRange (k := k) inv128Tree_06_range (by lia) (by lia)
          simpa [hv] using inv128Tree_06_ok hv
        · simp only [h_2305, ↓reduceIte]
          obtain ⟨v, hv⟩ := SwNatBst.get_isSome_of_checkRange (k := k) inv128Tree_07_range (by lia) (by lia)
          simpa [hv] using inv128Tree_07_ok hv
  · simp only [h_2325, ↓reduceIte]
    by_cases h_2382 : k ≤ 2382
    · simp only [h_2382, ↓reduceIte]
      by_cases h_2357 : k ≤ 2357
      · simp only [h_2357, ↓reduceIte]
        by_cases h_2342 : k ≤ 2342
        · simp only [h_2342, ↓reduceIte]
          obtain ⟨v, hv⟩ := SwNatBst.get_isSome_of_checkRange (k := k) inv128Tree_08_range (by lia) (by lia)
          simpa [hv] using inv128Tree_08_ok hv
        · simp only [h_2342, ↓reduceIte]
          obtain ⟨v, hv⟩ := SwNatBst.get_isSome_of_checkRange (k := k) inv128Tree_09_range (by lia) (by lia)
          simpa [hv] using inv128Tree_09_ok hv
      · simp only [h_2357, ↓reduceIte]
        by_cases h_2370 : k ≤ 2370
        · simp only [h_2370, ↓reduceIte]
          obtain ⟨v, hv⟩ := SwNatBst.get_isSome_of_checkRange (k := k) inv128Tree_10_range (by lia) (by lia)
          simpa [hv] using inv128Tree_10_ok hv
        · simp only [h_2370, ↓reduceIte]
          obtain ⟨v, hv⟩ := SwNatBst.get_isSome_of_checkRange (k := k) inv128Tree_11_range (by lia) (by lia)
          simpa [hv] using inv128Tree_11_ok hv
    · simp only [h_2382, ↓reduceIte]
      by_cases h_2403 : k ≤ 2403
      · simp only [h_2403, ↓reduceIte]
        by_cases h_2393 : k ≤ 2393
        · simp only [h_2393, ↓reduceIte]
          obtain ⟨v, hv⟩ := SwNatBst.get_isSome_of_checkRange (k := k) inv128Tree_12_range (by lia) (by lia)
          simpa [hv] using inv128Tree_12_ok hv
        · simp only [h_2393, ↓reduceIte]
          obtain ⟨v, hv⟩ := SwNatBst.get_isSome_of_checkRange (k := k) inv128Tree_13_range (by lia) (by lia)
          simpa [hv] using inv128Tree_13_ok hv
      · simp only [h_2403, ↓reduceIte]
        by_cases h_2412 : k ≤ 2412
        · simp only [h_2412, ↓reduceIte]
          obtain ⟨v, hv⟩ := SwNatBst.get_isSome_of_checkRange (k := k) inv128Tree_14_range (by lia) (by lia)
          simpa [hv] using inv128Tree_14_ok hv
        · simp only [h_2412, ↓reduceIte]
          by_cases h_2421 : k ≤ 2421
          · simp only [h_2421, ↓reduceIte]
            obtain ⟨v, hv⟩ := SwNatBst.get_isSome_of_checkRange (k := k) inv128Tree_15_range (by lia) (by lia)
            simpa [hv] using inv128Tree_15_ok hv
          · simp only [h_2421, ↓reduceIte]
            obtain ⟨v, hv⟩ := SwNatBst.get_isSome_of_checkRange (k := k) inv128Tree_16_range (by lia) (by lia)
            simpa [hv] using inv128Tree_16_ok hv

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
