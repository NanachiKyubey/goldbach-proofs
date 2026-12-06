import Goldbach.DoubleSieve6Data225ChargePrepared

/-! Score shards verify the sample points independently of the mass shards. -/

namespace Goldbach.DS6.Finite

open DS5Score (Lanes)

structure CompactSampleData (k : ℕ) where
  point : Point k
  scores : CompactSampleScores

def CompactSampleData.check {k : ℕ} (s : CompactSampleData k) : Bool :=
  s.scores.check (CompactSampleScores.evaluate s.point)

structure CompactVerifiedSample (k : ℕ) where
  data : CompactSampleData k
  checked : data.check = true

def CompactVerifiedSample.fromChunk {k : ℕ} (data : List (CompactSampleData k))
    (h : data.all CompactSampleData.check = true) (i : Fin data.length) : CompactVerifiedSample k :=
  ⟨data[i.val], List.all_eq_true.mp h _ (List.getElem_mem _)⟩

private def sameSample {k : ℕ} (p q : Point k) : Bool :=
  (p.den == q.den) && (List.finRange k).all fun i => p.num i == q.num i

private theorem sameSample_sound {k : ℕ} {p q : Point k} (h : sameSample p q = true) : p = q := by
  simp only [sameSample, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h
  cases p
  cases q
  exact congrArg₂ Point.mk (funext h.2) h.1

def compactLinkCheck {n : ℕ} : List (ChamberPacket n) → List (CompactVerifiedSample (n+1)) → Bool
  | [], [] => true
  | C :: Cs, s :: ss => sameSample C.geometry.sample s.data.point && compactLinkCheck Cs ss
  | _, _ => false

private theorem compactLinkCheck_cache {n : ℕ} {packets : List (ChamberPacket n)}
    {samples : List (CompactVerifiedSample (n+1))} (h : compactLinkCheck packets samples = true) :
    compactCacheCheck packets (samples.map (·.data.scores)) = true := by
  induction packets generalizing samples with
  | nil => cases samples <;> simp_all [compactCacheCheck, compactLinkCheck]
  | cons C Cs ih =>
    cases samples with
    | nil => simp [compactLinkCheck] at h
    | cons s ss =>
      simp only [compactLinkCheck, Bool.and_eq_true] at h
      simp only [List.map_cons, compactCacheCheck, Bool.and_eq_true]
      rw [sameSample_sound h.1]
      exact ⟨s.checked, ih h.2⟩

def compactLinkedCheck {n : ℕ} (packets : List (ChamberPacket n)) (samples : List (CompactVerifiedSample (n+1)))
    (expected : CompactComponent → Lanes × Lanes) : Bool :=
  compactLinkCheck packets samples && compactPreparedTotals packets (samples.map (·.data.scores)) expected

theorem compactLinkedCheck_sound {n : ℕ} {packets : List (ChamberPacket n)}
    {samples : List (CompactVerifiedSample (n+1))} {expected : CompactComponent → Lanes × Lanes}
    (h : compactLinkedCheck packets samples expected = true) : compactChargeCheck packets expected = true := by
  simp only [compactLinkedCheck, Bool.and_eq_true] at h
  exact compactPreparedCheck_sound (Bool.and_eq_true_iff.mpr ⟨compactLinkCheck_cache h.1, h.2⟩)

end Goldbach.DS6.Finite
