import Goldbach.DoubleSieve7FiniteRows
import Goldbach.DoubleSieve6FinitePacketPrice

/-! Charge cached scores against the verified masses in a chamber block. -/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite
open DS5Score (Lanes)

def packetNumerator {n : ℕ} (g : DS6.Grid) (tables : Five NatTable) (scale : ℕ)
    (b : Component) (P : ChamberPacket n) : Lanes :=
  (tables.map (fun D => scoreAt g D (some P.geometry.sample))).numerator scale 0 b

private def samePoint {k : ℕ} (p q : Point k) : Bool :=
  (p.den == q.den) && (List.finRange k).all (fun i => p.num i == q.num i)

private theorem samePoint_sound {k : ℕ} {p q : Point k} (h : samePoint p q = true) : p = q := by
  simp only [samePoint, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h
  cases p
  cases q
  exact congrArg₂ Point.mk (funext h.2) h.1

def linkSamples {n : ℕ} : List (ChamberPacket n) → List (SampleRow (n+1)) → Bool
  | [], [] => true
  | C :: cs, r :: rs => samePoint C.geometry.sample r.point && linkSamples cs rs
  | _, _ => false

def verifiedColumns {k : ℕ} (g : DS6.Grid) (tables : Five NatTable) (side : MeshSide)
    (rows : List (SampleRow k)) : Prop :=
  ∀ r ∈ rows, ∀ i ∈ side.columns,
    r.scores.get i = scoreAt g (tables.get i) (some r.point)

private theorem linkedMap_eq {n : ℕ} {α : Type} {packets : List (ChamberPacket n)}
    {rows : List (SampleRow (n+1))} {g : DS6.Grid} {tables : Five NatTable} {side : MeshSide}
    (hLink : linkSamples packets rows = true) (hRows : verifiedColumns g tables side rows)
    (scale : ℕ) {b : Component} (hb : b ∈ side.components) (f : ChamberPacket n → Lanes → α) :
    List.zipWith (fun C r => f C (r.scores.numerator scale 0 b)) packets rows =
      packets.map (fun C => f C (packetNumerator g tables scale b C)) := by
  induction packets generalizing rows with
  | nil => rfl
  | cons C cs ih =>
    cases rows with
    | nil => simp [linkSamples] at hLink
    | cons r rs =>
      simp only [linkSamples, Bool.and_eq_true] at hLink
      have hPoint := samePoint_sound hLink.1
      have hNum : r.scores.numerator scale 0 b = packetNumerator g tables scale b C := by
        apply Five.numerator_congr
        intro i hi
        rw [Five.get_map, hPoint]
        exact hRows r (by simp) i (MeshSide.mem_columns hb hi)
      simp only [List.zipWith_cons_cons, List.map_cons, hNum]
      rw [ih hLink.2 (fun r hr => hRows r (List.mem_cons_of_mem _ hr))]

def sumPrices (pairs : List (Lanes × Lanes)) : Lanes × Lanes :=
  (Lanes.sum (pairs.map Prod.fst), Lanes.sum (pairs.map Prod.snd))

def cachedPrices {n : ℕ} (packets : List (ChamberPacket n)) (rows : List (SampleRow (n+1)))
    (scale : ℕ) (b : Component) : Lanes × Lanes :=
  sumPrices (List.zipWith (fun C r =>
    priceNumerators (chamberLower C) (chamberUpper C) (r.scores.numerator scale 0 b)) packets rows)

def withinPeak (peak : ℕ) (x : Lanes) : Bool := decide (x.pos ≤ x.neg + peak)

def packetPeaks {n : ℕ} (packets : List (ChamberPacket n)) (g : DS6.Grid) (tables : Five NatTable)
    (scale : ℕ) (b : Component) (peak : ℕ) : Bool :=
  packets.all (fun C => withinPeak peak (packetNumerator g tables scale b C))

def blockCheck {n : ℕ} (packets : List (ChamberPacket n)) (rows : List (SampleRow (n+1)))
    (side : MeshSide) (scale : ℕ) (expected : Component → Lanes × Lanes)
    (peak : Option (Component × ℕ)) : Bool :=
  linkSamples packets rows && (side.components.all fun b =>
    let v := cachedPrices packets rows scale b
    lanesEqual v.1 (expected b).1 && lanesEqual v.2 (expected b).2) &&
  (match peak with
   | none => true
   | some (b, p) => rows.all (fun r => withinPeak p (r.scores.numerator scale 0 b)))

theorem blockPrices_sound {n : ℕ} {packets : List (ChamberPacket n)} {rows : List (SampleRow (n+1))}
    {g : DS6.Grid} {tables : Five NatTable} {side : MeshSide} {scale : ℕ}
    {expected : Component → Lanes × Lanes} {peak : Option (Component × ℕ)}
    (h : blockCheck packets rows side scale expected peak = true)
    (hRows : verifiedColumns g tables side rows) {b : Component} (hb : b ∈ side.components) :
    packetPrices packets (packetNumerator g tables scale b) = expected b := by
  simp only [blockCheck, Bool.and_eq_true] at h
  have hVal := List.all_eq_true.mp h.1.2 b hb
  simp only [Bool.and_eq_true] at hVal
  have hEq := Prod.ext (lanesEqual_sound hVal.1) (lanesEqual_sound hVal.2)
  unfold cachedPrices at hEq
  rw [linkedMap_eq h.1.1 hRows scale hb] at hEq
  exact hEq

private theorem linkedPeak_eq {n : ℕ} {packets : List (ChamberPacket n)} {rows : List (SampleRow (n+1))}
    {g : DS6.Grid} {tables : Five NatTable} {side : MeshSide}
    (hLink : linkSamples packets rows = true) (hRows : verifiedColumns g tables side rows)
    (scale peak : ℕ) {b : Component} (hb : b ∈ side.components) :
    rows.all (fun r => withinPeak peak (r.scores.numerator scale 0 b)) =
      packetPeaks packets g tables scale b peak := by
  induction packets generalizing rows with
  | nil => cases rows <;> simp_all [linkSamples, packetPeaks]
  | cons C cs ih =>
    cases rows with
    | nil => simp [linkSamples] at hLink
    | cons r rs =>
      simp only [linkSamples, Bool.and_eq_true] at hLink
      have hNum : r.scores.numerator scale 0 b = packetNumerator g tables scale b C := by
        apply Five.numerator_congr
        intro i hi
        rw [Five.get_map, samePoint_sound hLink.1]
        exact hRows r (by simp) i (MeshSide.mem_columns hb hi)
      simp only [packetPeaks, List.all_cons, hNum]
      rw [ih hLink.2 (fun r hr => hRows r (List.mem_cons_of_mem _ hr))]
      rfl

theorem blockPeaks_sound {n : ℕ} {packets : List (ChamberPacket n)} {rows : List (SampleRow (n+1))}
    {g : DS6.Grid} {tables : Five NatTable} {side : MeshSide} {scale : ℕ}
    {expected : Component → Lanes × Lanes} {b : Component} {peak : ℕ}
    (h : blockCheck packets rows side scale expected (some (b, peak)) = true)
    (hRows : verifiedColumns g tables side rows) (hb : b ∈ side.components) :
    packetPeaks packets g tables scale b peak = true := by
  simp only [blockCheck, Bool.and_eq_true] at h
  exact (linkedPeak_eq h.1.1 hRows scale peak hb).symm.trans h.2

def addPrices (a b : Lanes × Lanes) : Lanes × Lanes :=
  (a.1.add b.1, a.2.add b.2)

private theorem lanesSum_append (xs ys : List Lanes) :
    Lanes.sum (xs ++ ys) = (Lanes.sum xs).add (Lanes.sum ys) := by
  induction xs with
  | nil => simp [Lanes.sum, Lanes.add]
  | cons a as ih => simp only [List.cons_append, Lanes.sum, List.foldr_cons] at ih ⊢
                    rw [ih]
                    simp [Lanes.add, Nat.add_assoc]

theorem packetPrices_append {n : ℕ} (A B : List (ChamberPacket n)) (num : ChamberPacket n → Lanes) :
    packetPrices (A ++ B) num = addPrices (packetPrices A num) (packetPrices B num) := by
  simp only [packetPrices, addPrices, List.map_append, lanesSum_append]

theorem packetPeaks_append {n : ℕ} (A B : List (ChamberPacket n)) (g : DS6.Grid) (tables : Five NatTable)
    (scale : ℕ) (b : Component) (peak : ℕ) :
    packetPeaks (A ++ B) g tables scale b peak =
      (packetPeaks A g tables scale b peak && packetPeaks B g tables scale b peak) := by
  simp only [packetPeaks, List.all_append]

end Goldbach.DS7.Finite
