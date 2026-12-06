import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7FiniteGeometry

/-! Convert the checked masses and score numerators into means and peaks. -/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite Finset MeasureTheory
open DS5Score (Lanes)
open scoped Classical

noncomputable section

def Five.componentValue (v : Five ℝ) (atom : ℝ) : Component → ℝ
  | .score i => v.get i
  | .residual i =>
    let r1 := max 0 (v.first - atom)
    let r2 := max 0 (atom - v.second)
    let r3 := max 0 (r1 - v.third)
    let r4 := max 0 (r2 - v.fourth)
    let r5 := max 0 (r3 - v.fifth)
    (⟨r1, r2, r3, r4, r5⟩ : Five ℝ).get i
  | .rough => 1

def Five.scoreValues (tables : Five NatTable) (left right : DS6.Grid) (x : RoughType) : Five ℝ :=
  ⟨tables.first.table.score left x, tables.second.table.score right x, tables.third.table.score left x,
    tables.fourth.table.score right x, tables.fifth.table.score left x⟩

def Five.function (tables : Five NatTable) (left right : DS6.Grid) (b : Component) (x : RoughType) : ℝ :=
  (tables.scoreValues left right x).componentValue (indicator RoughType.prime x) b

theorem Five.scoreValues_shared (tables : Five NatTable) (g : DS6.Grid) (x : RoughType) (i : Column) :
    (tables.scoreValues g g x).get i = (tables.get i).table.score g x := by cases i <;> rfl

private theorem numerator_value {nums : Five Lanes} {values : Five ℝ} {scale atom : ℕ} {a : ℝ}
    (hpos : 0 < (scale : ℝ)) (hAtom : (atom : ℝ) / scale = a)
    (h : ∀ i, ((nums.get i).value : ℝ) / scale = values.get i) (b : Component) :
    ((nums.numerator scale atom b).value : ℝ) / scale = values.componentValue a b := by
  have h1 := h Column.first
  have h2 := h Column.second
  have h3 := h Column.third
  have h4 := h Column.fourth
  have h5 := h Column.fifth
  simp only [Five.get] at h1 h2 h3 h4 h5
  have castLane (r : ℕ) : ((⟨r, 0⟩ : Lanes).value : ℝ) = r := by simp [Lanes.value]
  cases b with
  | score i => exact h i
  | residual i =>
    cases i <;> simp only [Five.numerator, Five.componentValue, Five.get, castLane,
      startNumerator_sound _ _ hpos, subtractNumerator_sound _ _ hpos,
      hAtom, h1, h2, h3, h4, h5]
  | rough =>
    simp only [Five.numerator, Five.componentValue, castLane]
    exact div_self hpos.ne'

theorem packetNumerator_sound {n : ℕ} {g : DS6.Grid} {t : ℚ} (hg : DS7.Grid.Valid g t)
    (hShort : g.shortLimit ∈ g.primeKnots) (tables : Five NatTable) {scale : ℕ}
    (hScale : ∀ i, 2 * (tables.get i).scale = scale) (hPos : 0 < (scale : ℝ))
    (b : Component) (P : ChamberPacket n) (u : Fin (n+1) → ℝ)
    (hU : Comparisons (typeIGrid g) P.geometry.sample.below u) :
    ((packetNumerator g tables scale b P).value : ℝ) / scale =
      tables.function g g b (.composite (n+1) u) := by
  apply numerator_value hPos
  · simp [indicator]
  · intro i
    rw [Five.get_map, Five.scoreValues_shared]
    simp only [scoreAt, canonicalLanes_value]
    have hc : 2 * ((tables.get i).scale : ℝ) = scale := by exact_mod_cast hScale i
    rw [← hc]
    exact pointScore_sound hg hShort (tables.get i) P.geometry.sample u hU

def primeNumerator (g : DS6.Grid) (tables : Five NatTable) (scale : ℕ) (b : Component) : Lanes :=
  ((tables.map fun D => scoreAt (k := 0) g D none)).numerator scale scale b

theorem primeNumerator_sound (g : DS6.Grid) (tables : Five NatTable) {scale : ℕ}
    (hScale : ∀ i, 2 * (tables.get i).scale = scale) (hPos : 0 < (scale : ℝ)) (b : Component) :
    ((primeNumerator g tables scale b).value : ℝ) / scale = tables.function g g b .prime := by
  apply numerator_value hPos
  · simp [indicator, hPos.ne']
  · intro i
    rw [Five.get_map, Five.scoreValues_shared]
    simp only [scoreAt, canonicalLanes_value, Lanes.value_scale, Int.cast_mul, Int.cast_natCast,
      coeff_value, Table.score]
    have hc : 2 * ((tables.get i).scale : ℝ) = scale := by exact_mod_cast hScale i
    have hd : ((tables.get i).scale : ℝ) ≠ 0 := by intro he; rw [he, mul_zero] at hc; exact hPos.ne' hc.symm
    change 2 * ((tables.get i).table.coeff .constant : ℝ) / scale =
      ((tables.get i).table.coeff .constant : ℝ) / (tables.get i).scale
    rw [← hc]
    field_simp <;> ring

structure CheckedDegree (g : DS6.Grid) (t : ℚ) (n : ℕ) where
  packets : List (ChamberPacket n)
  orders : List ℕ
  unit : ℕ
  target : ℕ
  checked : packets.all (·.check (typeIGrid g) orders) = true
  signatures : (packets.map ChamberPacket.signature).Nodup
  rules : ∀ s ∈ orders, ((massRule (n+1) s).cubature (n+1)).Exact (2*s+1)
  volume : volumeSumCheck (packetsToGeometry packets) unit target = true
  root : (target : ℝ) / unit = (1 - ((n+1 : ℕ) : ℝ) * (t : ℝ))^n /
    ((n+1).factorial * n.factorial : ℕ)

def priceInterval (scale : ℕ) (p : Lanes × Lanes) : Interval :=
  ⟨(p.1.value : ℝ) / ((massUnit : ℝ) * scale), (p.2.value : ℝ) / ((massUnit : ℝ) * scale)⟩

theorem CheckedDegree.price {n : ℕ} {g : DS6.Grid} {t : ℚ} (d : CheckedDegree g t n)
    (hg : DS7.Grid.Valid g t) (hShort : g.shortLimit ∈ g.primeKnots)
    (ht : (1/8 : ℚ) < t ∧ t < 1/7) (hn : 1 ≤ n) (hkt : ((n+1 : ℕ) : ℝ) * (t : ℝ) < 1)
    (tables : Five NatTable) {scale : ℕ} (hScale : ∀ i, 2 * (tables.get i).scale = scale)
    (hPos : 0 < (scale : ℝ)) (b : Component) (p : Lanes × Lanes)
    (hPrice : packetPrices d.packets (packetNumerator g tables scale b) = p) :
    (priceInterval scale p).Contains (∫ x : Fin n → ℝ in sortedSlice t n,
      tables.function g g b (.composite (n+1) (DS5Plan.closeSlice x)) / ∏ i, DS5Plan.closeSlice x i) := by
  have hg' := typeIGrid_valid hg (ht.2.trans (by norm_num : (1/7 : ℚ) < 1/6)).le
  have ht' : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t from (by norm_num : (0 : ℚ) < 1/8).trans ht.1)
  have h := packetPrices_sound d.packets hg' hn hkt ht' d.checked d.signatures d.rules d.volume d.root
    (tables.function g g b) (packetNumerator g tables scale b) hPos
    (fun C _ u hc => (packetNumerator_sound hg hShort tables hScale hPos b C u hc).symm)
  simpa only [← hPrice, priceInterval] using h

private theorem withinPeak_sound {x : Lanes} {peak : ℕ} (h : withinPeak peak x = true) :
    (x.value : ℝ) ≤ peak := by
  have hn : x.pos ≤ x.neg + peak := of_decide_eq_true h
  have hr : (x.pos : ℝ) ≤ (x.neg : ℝ) + (peak : ℝ) := by exact_mod_cast hn
  simpa [Lanes.value, sub_le_iff_le_add, add_comm] using hr

theorem CheckedDegree.peak {n : ℕ} {g : DS6.Grid} {t : ℚ} (d : CheckedDegree g t n)
    (hg : DS7.Grid.Valid g t) (hShort : g.shortLimit ∈ g.primeKnots) (ht : t ≤ 1/6)
    (hn : 1 ≤ n) (hkt : ((n+1 : ℕ) : ℝ) * (t : ℝ) < 1)
    (tables : Five NatTable) {scale : ℕ} (hScale : ∀ i, 2 * (tables.get i).scale = scale)
    (hPos : 0 < (scale : ℝ)) (b : Component) {peak : ℕ}
    (hPeaks : packetPeaks d.packets g tables scale b peak = true) {u : Fin (n+1) → ℝ}
    (hu : g.openType (.composite (n+1) u)) :
    tables.function g g b (.composite (n+1) u) ≤ (peak : ℝ) / scale := by
  let hg' := typeIGrid_valid hg ht
  let S := partitionOfPackets d.packets hg' hn hkt d.checked d.signatures d.rules d.volume d.root
  obtain ⟨i, hi⟩ := S.comparison_cover hg' (openType_typeIGrid hg hu)
  let eqv := Fintype.equivFin (MeshCell (packetAt d.packets))
  let C := packetAt d.packets (eqv.symm i).1
  have hs : C.geometry.sample = S.sample i := rfl
  rw [← hs] at hi
  have hb : C ∈ d.packets := List.getElem_mem _
  have hp := withinPeak_sound (List.all_eq_true.mp hPeaks C hb)
  rw [← packetNumerator_sound hg hShort tables hScale hPos b C u hi]
  exact div_le_div_of_nonneg_right hp hPos.le

end
end Goldbach.DS7.Finite
