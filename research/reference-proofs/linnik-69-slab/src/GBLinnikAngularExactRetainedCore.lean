import GBLinnikAngularExactRetainedTree
import GBLinnikAngularExactRetainedAllSet
open Finset
namespace GBLinnikAngularExactRetained
open GBLinnikAngularFiniteRadii GBLinnikAngularSharedGrid GBLinnikAngularRotationFixed
open GBLinnikAngularMomentHistogram

def coreSet : Finset ℕ := {3,5,7,11,13,15,17,19,21,23,29,31}

theorem core_eq : cutSet 31 = coreSet := by decide +kernel

theorem core_charge_packet {K d q : ℕ} {w : ℤ×ℤ} {tab : Array (ℤ×ℤ)} {T : RotateTree}
    (hw : approx q = w) (ht : rotationWith q w = tab)
    (hT : ∀ i<q, T.get i=tab[i]!)
    (L : List (ℕ×ℕ)) (P : List (ℕ×ℕ))
    (hK : 4≤K) (hd : d≤12) (hq : 0<q)
    (hL : L.Nodup) (hB : L.toFinset.image Prod.fst = support K q)
    (hI : Set.InjOn Prod.fst (L.toFinset : Set (ℕ×ℕ))) (hW : ∀ e∈L, e.2=coeff K q e.1)
    (hpL : P.length=q) (hP : treePacket T K q L 0 P)
    (cap : ℕ) (hc : packetNum K d q 0 P * 10^12 ≤ cap*chargeDen K q) :
    qCharge K d q ≤ (cap:ℚ)/10^12 := by
  apply list_charge_cap hw ht L hK hd hq hL hB hI hW
  have hEq := congrArg (pairRange tab K d q L 0) hpL
  rw [←hEq,packet_eq T tab K d q L hq hT 0 P hP]
  exact hc

theorem core_actual_from_caps {N K d : ℕ} (hN : 10^20≤N) (hK : 4≤K) (hd : d≤10)
    (hC : (2:ℝ)^K≤(101/800)*(N:ℝ)) (c : ℕ→ℚ) (C : ℚ)
    (hcap : ∀ q∈coreSet, qCharge K d q ≤ c q)
    (hsum : ∑ q∈coreSet, c q ≤ C) :
    (∑ q∈cutSet 31, actualQ N K d q) ≤ (C:ℝ) := by
  rw [core_eq]
  apply le_trans _ ((Rat.cast_le (K:=ℝ)).mpr hsum)
  rw [Rat.cast_sum]
  apply sum_le_sum
  intro q hq
  have hm : q∈cutSet 31 := core_eq.symm ▸ hq
  obtain ⟨hL,hQ⟩ := mem_Icc.mp (mem_filter.mp hm).1
  exact (qCharge_sound hN hK hd hL (hQ.trans (by decide : 31≤2000)) hC).trans
    ((Rat.cast_le (K:=ℝ)).mpr (hcap q hq))

end GBLinnikAngularExactRetained
#print axioms GBLinnikAngularExactRetained.core_charge_packet
