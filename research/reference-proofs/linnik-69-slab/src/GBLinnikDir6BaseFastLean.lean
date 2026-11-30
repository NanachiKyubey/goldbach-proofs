import GBLinnikDir6BaseShards

namespace GBLinnikDir6
open GBLinnikPureDir7 GBLinnikGateFree
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def baseShardValues (k : ℕ) : List Bool :=
  (List.range' (64*k) 64).zipWith (fun j a => decide
    (FP.fixedGridTransferWeight (4/5) (3/5) (1/60) 4096 j ≤ a))
    (sharedBase.drop (64*k))

def baseShardFast (k : ℕ) : Bool := (baseShardValues k).all id

theorem sharedBase_length_fast : sharedBase.length=4096 := by decide +kernel

theorem baseShardFast_sound {k : ℕ} (hk:k<64) (h : baseShardFast k=true) :
    baseShard k=true := by
  unfold baseShard
  apply List.all_eq_true.mpr
  intro j hj
  obtain ⟨r,hr,e⟩ := List.mem_range'.mp hj
  have he : j=64*k+r := by simpa using e
  have hrL : r<(baseShardValues k).length := by
    simp [baseShardValues, sharedBase_length_fast]
    omega
  have hs := (List.all_eq_true.mp h) (baseShardValues k)[r] (List.getElem_mem hrL)
  change (baseShardValues k)[r]=true at hs
  have hlen : 64*k+r<sharedBase.length := by rw [sharedBase_length_fast]; omega
  rw [he]
  simpa only [baseShardValues, List.getElem_zipWith, List.getElem_range', List.getElem_drop,
    Nat.one_mul, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen,
    Option.getD_some] using hs

theorem base_of_fast_shards (h : ∀ k : Fin 64, baseShardFast k=true) :
    rawCap 11 (4/5) (3/5) (1/60) sharedBase :=
  base_of_shards (fun k => baseShardFast_sound k.isLt (h k))

theorem check_fast_63 : baseShardFast 63=true := by decide +kernel
end GBLinnikDir6
