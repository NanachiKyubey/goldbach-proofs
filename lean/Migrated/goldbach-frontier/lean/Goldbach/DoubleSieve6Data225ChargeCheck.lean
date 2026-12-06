import Goldbach.DoubleSieve6Data225Charges
import Goldbach.DoubleSieve6FinitePacketPrice

/-! Numerical ledger checks, summed after the proof of score constancy. -/

namespace Goldbach.DS6.Finite

open DS5Score (Lanes)

abbrev compactComponents : List CompactComponent :=
  [.score1, .score2, .score3, .score4, .residual1, .residual2, .residual3, .residual4, .rough]

def compactPacketPrices {n : ℕ} (packets : List (ChamberPacket n)) (branch : CompactComponent) : Lanes × Lanes :=
  packetPrices packets (fun C => compactNumerator (some C.geometry.sample) branch)

def compactPeakCheck {n : ℕ} (C : ChamberPacket n) : Bool :=
  decide ((compactNumerator (some C.geometry.sample) .residual3).pos ≤ 6 * compactDenom)

def compactChargeCheck {n : ℕ} (packets : List (ChamberPacket n)) (expected : CompactComponent → Lanes × Lanes) : Bool :=
  packets.all compactPeakCheck && compactComponents.all (fun branch =>
    let actual := compactPacketPrices packets branch
    let want := expected branch
    sameLanes actual.1 want.1 && sameLanes actual.2 want.2)

theorem compactChargeCheck_peaks {n : ℕ} {packets : List (ChamberPacket n)} {expected : CompactComponent → Lanes × Lanes}
    (h : compactChargeCheck packets expected = true) : packets.all compactPeakCheck = true := by
  simp only [compactChargeCheck, Bool.and_eq_true] at h
  exact h.1

theorem compactChargeCheck_prices {n : ℕ} {packets : List (ChamberPacket n)} {expected : CompactComponent → Lanes × Lanes}
    (h : compactChargeCheck packets expected = true) (b : CompactComponent) :
    (compactPacketPrices packets b).1.value = (expected b).1.value ∧
      (compactPacketPrices packets b).2.value = (expected b).2.value := by
  simp only [compactChargeCheck, Bool.and_eq_true, List.all_eq_true] at h
  have hb : b ∈ compactComponents := by cases b <;> simp [compactComponents]
  have he := h.2 b hb
  exact ⟨sameLanes_sound he.1, sameLanes_sound he.2⟩

theorem compactPacketPrices_append_left {n : ℕ} (A B : List (ChamberPacket n)) (b : CompactComponent) :
    (compactPacketPrices (A ++ B) b).1.value = (compactPacketPrices A b).1.value + (compactPacketPrices B b).1.value := by
  simp [compactPacketPrices, packetPrices, List.map_append, Lanes.value_sum, List.sum_append]

theorem compactPacketPrices_append_right {n : ℕ} (A B : List (ChamberPacket n)) (b : CompactComponent) :
    (compactPacketPrices (A ++ B) b).2.value = (compactPacketPrices A b).2.value + (compactPacketPrices B b).2.value := by
  simp [compactPacketPrices, packetPrices, List.map_append, Lanes.value_sum, List.sum_append]

end Goldbach.DS6.Finite
