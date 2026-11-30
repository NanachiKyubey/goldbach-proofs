import GBLinnikDir13GroupedGate
import GBLinnikDir13GroupPackets
import GBLinnikPolygonCasesMap

open MeasureTheory Set
namespace GBLinnikDir13
open GBLinnikDir13Pure GBLinnikPolygon.Batch

def Ktable (i : Fin 104) : ℕ := (manuscriptTable[i.val]!).cell.L
def tilt (i : ℕ) : ℚ := if i=0 then 32/5 else if i=1 then 51/10 else 81/20
def U (b l K : ℕ) : ℕ := GBLinnikDir13Pure.ceilDiv (b*l^(K-41)) (lamDen^(K-41))

def packetX (p : GroupPacket) : ℚ := (p.x:ℚ)/10^8
def packetExp (p : GroupPacket) : ℕ :=
  ((GBLinnikWeilExpCertificate.qSum ((packetX p)/128) 24)*10^8).floor.toNat

def packetCoeff (p : GroupPacket) (M : ℕ) : ℕ :=
  GBLinnikDir13Pure.ceilDiv (M*1411*((10^8:ℕ)^128)*10^45) ((packetExp p)^128)

def epsAt (i : Fin 104) (j : ℕ) : ℚ := (certifiedAt i).eps[j]!
def cutAt (i : Fin 104) (j : ℕ) : ℚ := ((certifiedAt i).layers[j]!.hs d13).c

def groupCovers (b l : ℕ→ℕ) (i : Fin 104) (j : ℕ) (p : GroupPacket) : Prop :=
  p.lo≤j ∧ j<p.hi ∧ p.tilt<3 ∧ 0≤epsAt i j ∧ 0≤(packetX p) ∧
    (packetCoeff p (U (b p.tilt) (l p.tilt) (Ktable i)):ℚ)/10^45≤6*epsAt i j*GBLinnikPureDir7.rateQ^j ∧
    (packetX p)+(7/20:ℚ)*(j:ℚ)≤tilt p.tilt*((Ktable i-2:ℕ):ℚ)*cutAt i j ∧
    ((packetExp p):ℚ)/10^8≤GBLinnikWeilExpCertificate.qSum ((packetX p)/128) 24 ∧
    U (b p.tilt) (l p.tilt) (Ktable i)*1411*((10^8:ℕ)^128)*10^45≤
      (packetExp p)^128*packetCoeff p (U (b p.tilt) (l p.tilt) (Ktable i))

instance (b l : ℕ→ℕ) (i : Fin 104) (j : ℕ) (p : GroupPacket) : Decidable (groupCovers b l i j p) :=
  by unfold groupCovers; infer_instance

theorem tilt_range (q : ℕ) : 0<tilt q ∧ tilt q≤16 := by unfold tilt; split_ifs <;> norm_num

theorem all_slots_from_grid (r : ℕ→PhaseRecipe)
    (hRecipe : ∀ q<3, PhaseOK (tilt q) (r q))
    (hRange : ∀ i : Fin 104, 71≤Ktable i ∧ Ktable i≤139)
    (hGroup : ∀ (i : Fin 104) (j : Fin (certifiedAt i).layers.size),
      ∃ p ∈ groupPackets[i.val]!, groupCovers (fun q=>(r q).beta) (fun q=>(r q).lamNum) i j.val p)
    (N : ℕ) (i : Fin 104) (j : Fin (certifiedAt i).layers.size)
    (hN : GBLinnikSlabs.slab N=Ktable i)
    (A : ℝ) (M : Set ℝ) (hM : MeasurableSet M) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N (certifiedAt i).layers[j.val]! d13)).toReal ≤
      (epsAt i j.val:ℝ)*probabilityWeight d13 := by
  obtain ⟨p,_,_,_,hq,he,hx,hE,hz,hA,hm⟩ := hGroup i j
  let S := U (r p.tilt).beta (r p.tilt).lamNum (Ktable i)
  apply actual_group_slot (hRange i).1 (hRange i).2 hN _ (tilt_range p.tilt).1 (tilt_range p.tilt).2
    (hRecipe p.tilt hq) A M hM (M:=S) (a:=(packetExp p)) (e:=packetCoeff p S) (x:=(packetX p)) (j:=j.val)
  · unfold S U GBLinnikDir13Pure.ceilDiv
    have hD : 0<lamDen^(Ktable i-41) := Nat.pow_pos (by decide : 0<lamDen)
    exact (GBLinnikTransfer.le_mul_ceilDiv _ _ hD).trans_eq (by rw [Nat.mul_comm]; rfl)
  · exact he
  · exact hE
  · exact hz
  · exact hx
  · exact hA
  · exact hm

end GBLinnikDir13
