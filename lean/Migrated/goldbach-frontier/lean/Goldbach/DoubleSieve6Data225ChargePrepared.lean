import Goldbach.DoubleSieve6Data225ChargeCheck
import Goldbach.DoubleSieve6ScoreList

/-! Check the four scores once per chamber before folding the charge ledger. -/

namespace Goldbach.DS6.Finite

open DS5Score (Lanes)

structure CompactSampleScores where
  first : Lanes
  second : Lanes
  third : Lanes
  fourth : Lanes

def CompactSampleScores.evaluate {k : ℕ} (p : Point k) : CompactSampleScores :=
  ⟨evalLists compactGrid compactD1 p.below, evalLists compactGrid compactD2 p.below,
    evalLists compactGrid compactD3 p.below, evalLists compactGrid compactD4 p.below⟩

def CompactSampleScores.numerator (s : CompactSampleScores) : CompactComponent → Lanes
  | .score1 => s.first
  | .score2 => s.second
  | .score3 => s.third
  | .score4 => s.fourth
  | .residual1 => ⟨startNumerator s.first 0, 0⟩
  | .residual2 => ⟨subtractNumerator 0 s.second, 0⟩
  | .residual3 => ⟨subtractNumerator (startNumerator s.first 0) s.third, 0⟩
  | .residual4 => ⟨subtractNumerator (subtractNumerator 0 s.second) s.fourth, 0⟩
  | .rough => ⟨compactDenom, 0⟩

private theorem numerator_evaluate {k : ℕ} (p : Point k) (b : CompactComponent) :
    (CompactSampleScores.evaluate p).numerator b = compactNumerator (some p) b := by
  simp only [CompactSampleScores.evaluate, evalLists_eq]
  cases b <;> rfl

private def lanesEqual (a b : Lanes) : Bool := (a.pos == b.pos) && (a.neg == b.neg)

private theorem lanesEqual_sound {a b : Lanes} (h : lanesEqual a b = true) : a = b := by
  cases a
  cases b
  simpa only [lanesEqual, Bool.and_eq_true, beq_iff_eq, Lanes.mk.injEq] using h

def CompactSampleScores.check (s expected : CompactSampleScores) : Bool :=
  lanesEqual s.first expected.first && lanesEqual s.second expected.second &&
    lanesEqual s.third expected.third && lanesEqual s.fourth expected.fourth

private theorem CompactSampleScores.check_sound {s t : CompactSampleScores} (h : s.check t = true) : s = t := by
  cases s
  cases t
  simp only [CompactSampleScores.check, Bool.and_eq_true, CompactSampleScores.mk.injEq] at h ⊢
  exact ⟨lanesEqual_sound h.1.1.1, lanesEqual_sound h.1.1.2, lanesEqual_sound h.1.2, lanesEqual_sound h.2⟩

def compactCacheCheck {n : ℕ} : List (ChamberPacket n) → List CompactSampleScores → Bool
  | [], [] => true
  | p :: ps, s :: ss => s.check (CompactSampleScores.evaluate p.geometry.sample) && compactCacheCheck ps ss
  | _, _ => false

private theorem compactCacheCheck_sound {n : ℕ} {packets : List (ChamberPacket n)} {cache : List CompactSampleScores}
    (h : compactCacheCheck packets cache = true) : cache = packets.map (fun C => CompactSampleScores.evaluate C.geometry.sample) := by
  induction packets generalizing cache with
  | nil => cases cache <;> simp_all [compactCacheCheck]
  | cons C Cs ih =>
    cases cache with
    | nil => simp [compactCacheCheck] at h
    | cons s ss =>
      simp only [compactCacheCheck, Bool.and_eq_true] at h
      rw [CompactSampleScores.check_sound h.1, ih h.2, List.map_cons]

def compactPreparedPrices {n : ℕ} (packets : List (ChamberPacket n)) (cache : List CompactSampleScores)
    (b : CompactComponent) : Lanes × Lanes :=
  let prices := (packets.zip cache).map fun (C, s) => priceNumerators (chamberLower C) (chamberUpper C) (s.numerator b)
  (Lanes.sum (prices.map Prod.fst), Lanes.sum (prices.map Prod.snd))

def compactPreparedTotals {n : ℕ} (packets : List (ChamberPacket n)) (cache : List CompactSampleScores)
    (expected : CompactComponent → Lanes × Lanes) : Bool :=
  cache.all (fun s => decide ((s.numerator .residual3).pos ≤ 6 * compactDenom)) &&
    compactComponents.all fun b =>
      let actual := compactPreparedPrices packets cache b
      let want := expected b
      sameLanes actual.1 want.1 && sameLanes actual.2 want.2

def compactPreparedCheck {n : ℕ} (packets : List (ChamberPacket n)) (cache : List CompactSampleScores)
    (expected : CompactComponent → Lanes × Lanes) : Bool :=
  compactCacheCheck packets cache && compactPreparedTotals packets cache expected

private theorem zip_map_self {α β : Type} (xs : List α) (f : α → β) :
    xs.zip (xs.map f) = xs.map (fun x => (x, f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem compactPreparedPrices_eq {n : ℕ} (packets : List (ChamberPacket n)) (b : CompactComponent) :
    compactPreparedPrices packets (packets.map (fun C => CompactSampleScores.evaluate C.geometry.sample)) b =
      compactPacketPrices packets b := by
  simp only [compactPreparedPrices, zip_map_self, List.map_map, Function.comp_def, numerator_evaluate,
    compactPacketPrices, packetPrices]

theorem compactPreparedCheck_sound {n : ℕ} {packets : List (ChamberPacket n)} {cache : List CompactSampleScores}
    {expected : CompactComponent → Lanes × Lanes} (h : compactPreparedCheck packets cache expected = true) :
    compactChargeCheck packets expected = true := by
  simp only [compactPreparedCheck, compactPreparedTotals, Bool.and_eq_true] at h
  obtain ⟨hc, hp⟩ := h
  rw [compactCacheCheck_sound hc] at hp
  simp only [compactChargeCheck, Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr ?_, ?_⟩
  · intro C hC
    have h := List.all_eq_true.mp hp.1 (CompactSampleScores.evaluate C.geometry.sample)
      (List.mem_map.mpr ⟨C, hC, rfl⟩)
    exact decide_eq_true (numerator_evaluate C.geometry.sample .residual3 ▸ of_decide_eq_true h)
  · simpa only [compactPreparedPrices_eq] using hp.2

end Goldbach.DS6.Finite
