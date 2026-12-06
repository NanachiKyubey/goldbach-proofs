import Goldbach.DoubleSieve6Data225ChargeCheck

/-! Soundness of the compact225 degree charges and all its terminal rows. -/

namespace Goldbach.DS6.Finite

open Finset MeasureTheory
open DS5Score (Lanes)

noncomputable section

def compactPrimeReference (b : CompactComponent) : ℕ :=
  match b with
  | .score1 | .score2 | .rough => 1
  | _ => 0

theorem compactPrime_checked : compactComponents.all
    (fun b => sameLanes (compactNumerator (k := 0) none b) ⟨compactDenom * compactPrimeReference b, 0⟩) = true := by
  decide +kernel

theorem compactPrime_value (b : CompactComponent) : compactFunction b .prime = compactPrimeReference b := by
  have hb : b ∈ compactComponents := by cases b <;> simp [compactComponents]
  have h := sameLanes_sound (List.all_eq_true.mp compactPrime_checked b hb)
  rw [← compactNumerator_prime b, h]
  simp only [Lanes.value, Int.cast_natCast, Nat.cast_zero, sub_zero, Nat.cast_mul, Int.cast_mul]
  field_simp

def compactPairInterval (p : Lanes × Lanes) : Interval :=
  ⟨(p.1.value : ℝ) / ((massUnit : ℝ)*compactDenom), (p.2.value : ℝ) / ((massUnit : ℝ)*compactDenom)⟩

theorem compactDegree_charge {n : ℕ} (packets : List (ChamberPacket n)) {orders : List ℕ} {unit target : ℕ}
    (hn : 1 ≤ n) (ht : ((n+1 : ℕ) : ℝ) * (compact225.exponent : ℝ) < 1)
    (hC : packets.all (·.check compactGrid orders) = true) (hSig : (packets.map ChamberPacket.signature).Nodup)
    (hRule : ∀ s ∈ orders, ((massRule (n+1) s).cubature (n+1)).Exact (2*s+1))
    (hV : volumeSumCheck (packetsToGeometry packets) unit target = true)
    (hRoot : (target : ℝ) / unit = (1 - ((n+1 : ℕ) : ℝ) * (compact225.exponent : ℝ))^n /
      ((n+1).factorial * n.factorial : ℕ))
    (b : CompactComponent) (p : Lanes × Lanes)
    (hl : (compactPacketPrices packets b).1.value = p.1.value)
    (hh : (compactPacketPrices packets b).2.value = p.2.value) :
    (compactPairInterval p).Contains (∫ x : Fin n → ℝ in sortedSlice compact225.exponent n,
      compactFunction b (.composite (n+1) (DS5Plan.closeSlice x)) / ∏ i, DS5Plan.closeSlice x i) := by
  have h := packetPrices_sound packets compact225_grid hn ht (by norm_num [compact225]) hC hSig hRule hV hRoot
    (compactFunction b) (fun C => compactNumerator (some C.geometry.sample) b) (by norm_num : (0 : ℝ) < compactDenom)
    (fun C _ u h => (compactNumerator_composite C.geometry.sample u h b).symm)
  change (compactPairInterval (compactPacketPrices packets b)).Contains _ at h
  simpa only [compactPairInterval, hl, hh] using h

theorem compactDegree_peak {n : ℕ} (packets : List (ChamberPacket n)) {orders : List ℕ} {unit target : ℕ}
    (hn : 1 ≤ n) (ht : ((n+1 : ℕ) : ℝ) * (compact225.exponent : ℝ) < 1)
    (hC : packets.all (·.check compactGrid orders) = true) (hSig : (packets.map ChamberPacket.signature).Nodup)
    (hRule : ∀ s ∈ orders, ((massRule (n+1) s).cubature (n+1)).Exact (2*s+1))
    (hV : volumeSumCheck (packetsToGeometry packets) unit target = true)
    (hRoot : (target : ℝ) / unit = (1 - ((n+1 : ℕ) : ℝ) * (compact225.exponent : ℝ))^n /
      ((n+1).factorial * n.factorial : ℕ))
    (hPeaks : packets.all compactPeakCheck = true) {u : Fin (n+1) → ℝ}
    (hu : compactGrid.openType (.composite (n+1) u)) : compactFunction .residual3 (.composite (n+1) u) ≤ 6 := by
  let S := partitionOfPackets packets compact225_grid hn ht hC hSig hRule hV hRoot
  obtain ⟨i, hi⟩ := S.comparison_cover compact225_grid hu
  let eqv := Fintype.equivFin (MeshCell (packetAt packets))
  let C := packetAt packets (eqv.symm i).1
  have hc : C.geometry.sample = S.sample i := rfl
  rw [← hc] at hi
  have hp := List.all_eq_true.mp hPeaks C (List.getElem_mem _)
  simp only [compactPeakCheck, decide_eq_true_eq] at hp
  rw [← compactNumerator_composite C.geometry.sample u hi .residual3]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < compactDenom)).mpr
  have he : ((compactNumerator (some C.geometry.sample) .residual3).value : ℝ) =
      ((compactNumerator (some C.geometry.sample) .residual3).pos : ℝ) := by
    simp [compactNumerator, Lanes.value]
  rw [he]
  exact_mod_cast hp

end
end Goldbach.DS6.Finite
