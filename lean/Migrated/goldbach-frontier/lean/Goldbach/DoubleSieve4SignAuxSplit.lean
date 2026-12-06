import Goldbach.DoubleSieve4SignAuxMass
import Goldbach.DoubleSieve4SignAuxSplitCompute

/-! Joins from the finer data shards to the original DS4 sign and mass checks. -/

namespace Goldbach.DS4Sign

variable (T1 : ℕ) (T2 T3 T4 : List ℕ) (plus : Bool)

private theorem walkSlice_iff (clo chi lo s nf len : ℕ) (cells : List ℕ) :
    ds4WalkSlice T1 T2 T3 T4 plus clo chi lo s nf len cells = true ↔
      ds4Leaf T1 T2 T3 T4 plus s nf len cells = true ∧
        ds4Loop (ds4Kids (ds4Walk T1 T2 T3 T4 plus 3) lo s nf len cells clo chi) 1
          (ds4MHi lo s nf) = true := by
  unfold ds4WalkSlice
  rw [brec_eq, ite_false_and, Bool.and_eq_true]

private theorem walkSlice_join (lo mid hi c s nf len : ℕ) (cells : List ℕ)
    (ha : ds4WalkSlice T1 T2 T3 T4 plus lo mid c s nf len cells = true)
    (hb : ds4WalkSlice T1 T2 T3 T4 plus mid hi c s nf len cells = true) :
    ds4WalkSlice T1 T2 T3 T4 plus lo hi c s nf len cells = true := by
  rw [walkSlice_iff] at ha hb ⊢
  refine ⟨ha.1, ?_⟩
  have h₁ := ha.2
  have h₂ := hb.2
  simp only [ds4Loop_iff, ds4Kids_iff] at h₁ h₂ ⊢
  intro m hm₀ hm d hd hd₀ hd₁
  by_cases h : d < mid
  · exact h₁ m hm₀ hm d hd hd₀ h
  · exact h₂ m hm₀ hm d hd (by omega) hd₁

private theorem pre2Slice_iff (c1 c2 c3 clo chi s nf : ℕ) :
    ds4Pre2Slice T1 T2 T3 T4 plus c1 c2 c3 clo chi s nf = true ↔
      (c3 ≤ c2 → ds4Leaf T1 T2 T3 T4 plus s nf 2 [c1, c2] = true) ∧
        ds4Loop (ds4Kids (ds4WalkSlice T1 T2 T3 T4 plus clo chi) c2 s nf 2 [c1, c2] c3 (c3+1))
          1 (ds4MHi c2 s nf) = true := by
  unfold ds4Pre2Slice
  rw [brec_eq, ite_false_and, Bool.and_eq_true, brec_eq]
  by_cases h : c3 ≤ c2 <;> simp [h, Nat.ble_eq, Nat.add_eq]

private theorem pre2Slice_join (c1 c2 c3 lo mid hi s nf : ℕ)
    (ha : ds4Pre2Slice T1 T2 T3 T4 plus c1 c2 c3 lo mid s nf = true)
    (hb : ds4Pre2Slice T1 T2 T3 T4 plus c1 c2 c3 mid hi s nf = true) :
    ds4Pre2Slice T1 T2 T3 T4 plus c1 c2 c3 lo hi s nf = true := by
  rw [pre2Slice_iff] at ha hb ⊢
  refine ⟨ha.1, ?_⟩
  have h₁ := ha.2
  have h₂ := hb.2
  simp only [ds4Loop_iff, ds4Kids_iff] at h₁ h₂ ⊢
  intro m hm₀ hm d hd hd₀ hd₁
  exact walkSlice_join T1 T2 T3 T4 plus lo mid hi _ _ _ _ _
    (h₁ m hm₀ hm d hd hd₀ hd₁) (h₂ m hm₀ hm d hd hd₀ hd₁)

theorem ds4Chunk3_join (c1 c2 c3 lo mid hi : ℕ)
    (ha : ds4Chunk3 T1 T2 T3 T4 plus c1 c2 c3 lo mid = true)
    (hb : ds4Chunk3 T1 T2 T3 T4 plus c1 c2 c3 mid hi = true) :
    ds4Chunk3 T1 T2 T3 T4 plus c1 c2 c3 lo hi = true := by
  simp only [ds4Chunk3, ds4Loop_iff, brec_eq] at ha hb ⊢
  intro m1 hm1 hm1' m2 hm2 hm2'
  have h₁ := ha m1 hm1 hm1' m2 hm2 hm2'
  have h₂ := hb m1 hm1 hm1' m2 hm2 hm2'
  split_ifs at *
  · exact pre2Slice_join T1 T2 T3 T4 plus c1 c2 c3 lo mid hi _ _ h₁ h₂
  · rfl

theorem ds4Chunk_one (c1 c2 c3 : ℕ) (h : ds4Chunk3 T1 T2 T3 T4 plus c1 c2 c3 0 641 = true) :
    ds4Chunk T1 T2 T3 T4 plus c1 c2 c3 (c3 + 1) = true := h

theorem ds4RChunk3_join (b1 b2 lo mid hi : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    ds4RChunk3 T1 T2 T3 T4 b1 b2 lo hi =
      ds4RChunk3 T1 T2 T3 T4 b1 b2 lo mid + ds4RChunk3 T1 T2 T3 T4 b1 b2 mid hi := by
  unfold ds4RChunk3
  simp only [ds4MinN_eq]
  exact ds4LoopSum_cap_join _ _ _ _ _ h1 h2

theorem ds4RChunk_one (b1 b2 : ℕ) (hb : b2 ≤ (640 - b1) / 4) :
    ds4RChunk T1 T2 T3 T4 b1 b2 (b2+1) =
      ds4RChunk3 T1 T2 T3 T4 b1 b2 b2 ((640-b1-b2)/3+1) := by
  unfold ds4RChunk ds4RChunk3
  simp only [ds4MinN_eq, Nat.sub_eq, Nat.add_eq]
  have hd4 : (640 - b1).div 4 = (640 - b1) / 4 := rfl
  have hd3 : (640 - b1 - b2).div 3 = (640 - b1 - b2) / 3 := rfl
  rw [hd4, hd3]
  rw [min_eq_left (by omega), min_self, ds4LoopSum_succ, if_neg (by omega), ds4LoopSum_empty _ _ _ le_rfl]
  exact Nat.add_zero _

/-! Explicit sums and endpoints for the generated term proofs. -/

theorem ds4RChunk3_join' (b1 b2 lo mid hi a b c : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi)
    (hc : a + b = c) (ha : ds4RChunk3 T1 T2 T3 T4 b1 b2 lo mid = a)
    (hb : ds4RChunk3 T1 T2 T3 T4 b1 b2 mid hi = b) :
    ds4RChunk3 T1 T2 T3 T4 b1 b2 lo hi = c :=
  (ds4RChunk3_join T1 T2 T3 T4 b1 b2 lo mid hi h1 h2).trans ((congrArg₂ Nat.add ha hb).trans hc)

theorem ds4RChunk_join' (b1 lo mid hi a b c : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi)
    (hc : a + b = c) (ha : ds4RChunk T1 T2 T3 T4 b1 lo mid = a)
    (hb : ds4RChunk T1 T2 T3 T4 b1 mid hi = b) :
    ds4RChunk T1 T2 T3 T4 b1 lo hi = c :=
  (ds4RChunk_join T1 T2 T3 T4 b1 lo mid hi h1 h2).trans ((congrArg₂ Nat.add ha hb).trans hc)

theorem ds4RChunk0_join' (lo mid hi a b c : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi)
    (hc : a + b = c) (ha : ds4RChunk0 T1 T2 T3 T4 lo mid = a)
    (hb : ds4RChunk0 T1 T2 T3 T4 mid hi = b) : ds4RChunk0 T1 T2 T3 T4 lo hi = c :=
  (ds4RChunk0_join T1 T2 T3 T4 lo mid hi h1 h2).trans ((congrArg₂ Nat.add ha hb).trans hc)

theorem ds4RChunk_top' (b1 lo hi a : ℕ) (he : (640 - b1) / 4 + 1 = hi)
    (ha : ds4RChunk T1 T2 T3 T4 b1 lo hi = a) : ds4RChunk T1 T2 T3 T4 b1 lo 641 = a := by
  subst hi
  exact (ds4RChunk_top T1 T2 T3 T4 b1 lo).trans ha

theorem ds4RChunk_one' (b1 b2 b2' hi a : ℕ) (hb : b2 ≤ (640 - b1) / 4) (hs : b2 + 1 = b2')
    (he : (640 - b1 - b2) / 3 + 1 = hi) (ha : ds4RChunk3 T1 T2 T3 T4 b1 b2 b2 hi = a) :
    ds4RChunk T1 T2 T3 T4 b1 b2 b2' = a := by
  subst b2' hi
  exact (ds4RChunk_one T1 T2 T3 T4 b1 b2 hb).trans ha

theorem ds4RChunk0_one' (b b' a : ℕ) (hb : b < (640 / 5 + 1)) (hs : b + 1 = b')
    (ha : ds4RChunk T1 T2 T3 T4 b b 641 = a) : ds4RChunk0 T1 T2 T3 T4 b b' = a := by
  subst b'
  exact (ds4RChunk0_one T1 T2 T3 T4 b hb).trans ha

end Goldbach.DS4Sign
