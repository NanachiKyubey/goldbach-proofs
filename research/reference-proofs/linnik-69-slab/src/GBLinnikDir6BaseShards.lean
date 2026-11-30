import GBLinnikDir6WeightPilot

namespace GBLinnikDir6
open GBLinnikPureDir7 GBLinnikGateFree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def baseShard (k : ℕ) : Bool :=
  (List.range' (64*k) 64).all fun j => decide
    (FP.fixedGridTransferWeight (4/5) (3/5) (1/60) 4096 j ≤ sharedBase.getD j 0)

theorem base_of_shards (h : ∀ k : Fin 64, baseShard k=true) :
    rawCap 11 (4/5) (3/5) (1/60) sharedBase := by
  intro j
  let k := j.val / 64
  let r := j.val % 64
  have hk : k<64 := by have hh := j.isLt; change j.val<4096 at hh; omega
  have hr : r<64 := Nat.mod_lt _ (by decide)
  have hj : j.val=64*k+r := by
    simpa only [k,r,Nat.add_comm] using (Nat.mod_add_div j.val 64).symm
  have hcheck := h ⟨k,hk⟩
  change ((List.range' (64*k) 64).all _)=true at hcheck
  have hmem : j.val ∈ List.range' (64*k) 64 :=
    List.mem_range'.mpr ⟨r,hr,by simpa using hj⟩
  exact of_decide_eq_true ((List.all_eq_true.mp hcheck) j.val hmem)

theorem check0 : baseShard 0=true := by decide +kernel
theorem check6 : baseShard 6=true := by decide +kernel
theorem check63 : baseShard 63=true := by decide +kernel
end GBLinnikDir6
