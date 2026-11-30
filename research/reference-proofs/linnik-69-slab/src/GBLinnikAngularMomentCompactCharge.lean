import GBLinnikAngularMomentDirectPack
import GBLinnikAngularMomentFiniteGateway
open Finset
namespace GBLinnikAngularMomentHistogram
open GBLinnikAngularFiniteRadii
set_option maxHeartbeats 100000

def compactCharge (K d q : ℕ) : ℚ :=
  let p := lump d (δQ K)
  (p.1*((n4compact K q:ℚ)/(Wscale K:ℚ)^4) +
    p.2.1*((n2compact K q:ℚ)/(Wscale K:ℚ)^2) + p.2.2*q.totient)/(q.totient:ℚ)^2

theorem compactCharge_eq (K d q : ℕ) : compactCharge K d q = momentCharge K d q := by
  simp only [compactCharge,momentCharge,n4compact_eq,n2compact_eq]

def momentBlock (K d : ℕ) (qs : List ℕ) : ℚ := (qs.map (compactCharge K d)).sum

theorem block_eq (K d : ℕ) (qs : List ℕ) (h : qs.Nodup) :
    momentBlock K d qs = ∑ q ∈ qs.toFinset, momentCharge K d q := by
  classical
  induction qs with
  | nil => simp [momentBlock]
  | cons q qs ih =>
    have h₁ := (List.nodup_cons.mp h).1
    have h₂ := (List.nodup_cons.mp h).2
    calc
      _ = momentCharge K d q + momentBlock K d qs := by simp [momentBlock,compactCharge_eq]
      _ = _ := by
        have hh : q ∉ qs.toFinset := by simpa only [List.mem_toFinset] using h₁
        rw [ih h₂,List.toFinset_cons,sum_insert hh]

def blockNat (K d : ℕ) (qs : List ℕ) : ℕ :=
  (qs.map (fun q => ⌈(10^12:ℚ)*compactCharge K d q⌉₊)).sum

theorem blockNat_sound (K d : ℕ) (qs : List ℕ) :
    momentBlock K d qs ≤ (blockNat K d qs:ℚ)/10^12 := by
  induction qs with
  | nil => simp [momentBlock,blockNat]
  | cons q qs ih =>
    have h := Nat.le_ceil ((10^12:ℚ)*compactCharge K d q)
    simp only [momentBlock,blockNat,List.map_cons,List.sum_cons,Nat.cast_add]
    change compactCharge K d q + momentBlock K d qs ≤
      (((⌈(10^12:ℚ)*compactCharge K d q⌉₊:ℕ):ℚ)+(blockNat K d qs:ℚ))/10^12
    rw [add_div]
    apply add_le_add _ ih
    apply (le_div_iff₀ (by positivity : (0:ℚ)<10^12)).mpr
    simpa [mul_comm] using h

end GBLinnikAngularMomentHistogram
#print axioms GBLinnikAngularMomentHistogram.block_eq
