import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve6FiniteCharges

/-! Charge a single signed numerator against each chamber's total directed mass. -/

namespace Goldbach.DS6.Finite

open Finset MeasureTheory Set
open DS5Score (Lanes)
open scoped Classical Function

noncomputable section

def chamberLower {n : ℕ} (C : ChamberPacket n) : ℕ := (C.masses.map (·.row.low)).sum

def chamberUpper {n : ℕ} (C : ChamberPacket n) : ℕ := (C.masses.map (·.row.high)).sum

def packetPrices {n : ℕ} (packets : List (ChamberPacket n)) (num : ChamberPacket n → Lanes) : Lanes × Lanes :=
  let prices := packets.map fun C => priceNumerators (chamberLower C) (chamberUpper C) (num C)
  (Lanes.sum (prices.map Prod.fst), Lanes.sum (prices.map Prod.snd))

private theorem sum_index_list_real {α : Type} (xs : List α) (f : α → ℝ) :
    (∑ i : Fin xs.length, f xs[i.val]) = (xs.map f).sum := by
  calc
    _ = (List.ofFn (fun i : Fin xs.length => f xs[i.val])).sum := List.sum_ofFn.symm
    _ = _ := by
      have he := List.map_ofFn (f := fun i : Fin xs.length => xs[i.val]) (g := f)
      rw [List.ofFn_getElem] at he
      exact congrArg List.sum he.symm

/-- A whole degree's directed charge can be accumulated using the two
integer lanes, after verifying a constant score on each open chamber. -/
theorem packetPrices_sound {n : ℕ} (packets : List (ChamberPacket n)) {g : Grid} {t : ℚ} {orders : List ℕ}
    {unit target : ℕ} (hg : g.Valid t) (hn : 1 ≤ n) (ht : ((n+1 : ℕ) : ℝ) * (t : ℝ) < 1)
    (hPos : 0 < (t : ℝ))
    (hC : packets.all (·.check g orders) = true) (hSig : (packets.map ChamberPacket.signature).Nodup)
    (hRule : ∀ s ∈ orders, ((massRule (n+1) s).cubature (n+1)).Exact (2*s+1))
    (hV : volumeSumCheck (packetsToGeometry packets) unit target = true)
    (hRoot : (target : ℝ) / unit = (1 - ((n+1 : ℕ) : ℝ) * (t : ℝ))^n / ((n+1).factorial * n.factorial : ℕ))
    (f : RoughType → ℝ) (num : ChamberPacket n → Lanes) {denom : ℝ} (hden : 0 < denom)
    (hf : ∀ C ∈ packets, ∀ u : Fin (n+1) → ℝ,
      Comparisons g C.geometry.sample.below u → f (.composite (n+1) u) = ((num C).value : ℝ) / denom) :
    (⟨((packetPrices packets num).1.value : ℝ) / ((massUnit : ℝ) * denom),
      ((packetPrices packets num).2.value : ℝ) / ((massUnit : ℝ) * denom)⟩ : Interval).Contains
      (∫ x in sortedSlice t n, f (.composite (n+1) (DS5Plan.closeSlice x)) / ∏ i, DS5Plan.closeSlice x i) := by
  let Pack := packetAt packets
  let I := MeshCell Pack
  let E (i : I) := ((Pack i.1).geometry.simplex i.2.val).hull g
  let T (i : I) := (Pack i.1).geometry.simplex i.2.val
  let c (i : Fin packets.length) := ((num (Pack i)).value : ℝ) / denom
  let S := partitionOfPackets packets hg hn ht hC hSig hRule hV hRoot
  let eqv := Fintype.equivFin I
  have hCover : (⋃ i, E i) = sortedSlice t n := by
    have he : (⋃ i, E i) = ⋃ j : Fin S.count, (S.simplex j).hull g := by
      ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩
        refine ⟨eqv i, ?_⟩
        change x ∈ E (eqv.symm (eqv i))
        simpa only [Equiv.symm_apply_apply] using hi
      · rintro ⟨i, hi⟩
        exact ⟨eqv.symm i, hi⟩
    exact he.trans S.cover
  have hsub (i : I) : E i ⊆ sortedSlice t n := hCover ▸ subset_iUnion E i
  have hDis := mesh_disjoint Pack hg hn (packetAt_check hC) (packetAt_signature_inj hSig)
  have hPrice (i : I) (x : Fin n → ℝ) (hx : x ∈ E i)
      (ho : g.openType (.composite (n+1) (DS5Plan.closeSlice x))) :
      f (.composite (n+1) (DS5Plan.closeSlice x)) = c i.1 := by
    exact hf _ (List.getElem_mem _) _ (Simplex.chamberCheck_sound hg
      ((Pack i.1).cuts (packetAt_check hC i.1) i.2) hx ho)
  let mass (i : Fin packets.length) := ∑ j : Fin (Pack i).masses.length, ∫ x in E ⟨i,j⟩, density x
  rw [degree_mean_from_cells hn hg hPos T hsub hDis hCover f (fun i => c i.1) hPrice, Fintype.sum_sigma]
  simp_rw [← sum_mul]
  have hBounds (i : Fin packets.length) :
      (⟨(chamberLower (Pack i) : ℝ) / massUnit, (chamberUpper (Pack i) : ℝ) / massUnit⟩ : Interval).Contains (mass i) := by
    have hB (j : Fin (Pack i).masses.length) := (Pack i).mass_bound hg (packetAt_check hC i) j hRule
    have hL : (chamberLower (Pack i) : ℝ) = ∑ j : Fin (Pack i).masses.length, ((Pack i).masses[j.val].row.low : ℝ) := by
      rw [sum_index_list_real (Pack i).masses (fun m => (m.row.low : ℝ))]
      simp only [chamberLower, Nat.cast_list_sum, List.map_map, Function.comp_def]
    have hU : (chamberUpper (Pack i) : ℝ) = ∑ j : Fin (Pack i).masses.length, ((Pack i).masses[j.val].row.high : ℝ) := by
      rw [sum_index_list_real (Pack i).masses (fun m => (m.row.high : ℝ))]
      simp only [chamberUpper, Nat.cast_list_sum, List.map_map, Function.comp_def]
    change _ ≤ mass i ∧ mass i ≤ _
    rw [hL, hU, sum_div, sum_div]
    constructor
    · exact sum_le_sum (s := univ) fun j _ => (hB j).1
    · exact sum_le_sum (s := univ) fun j _ => (hB j).2
  have hCharge (i : Fin packets.length) :
      let v := priceNumerators (chamberLower (Pack i)) (chamberUpper (Pack i)) (num (Pack i))
      (⟨(v.1.value : ℝ) / ((massUnit : ℝ) * denom), (v.2.value : ℝ) / ((massUnit : ℝ) * denom)⟩ : Interval).Contains
        (mass i * c i) := by
    have hLU : chamberLower (Pack i) ≤ chamberUpper (Pack i) := by
      have h := (hBounds i).1.trans (hBounds i).2
      exact_mod_cast (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < massUnit)).mp h
    have he := priceNumerators_sound _ _ hLU (num (Pack i)) (q := massUnit) (by positivity) hden
    have hpc := Interval.charge_sound (hBounds i) (c i)
    change (⟨(chamberLower (Pack i) : ℝ) / massUnit, (chamberUpper (Pack i) : ℝ) / massUnit⟩ : Interval).charge
      (((num (Pack i)).value : ℝ) / denom) |>.Contains (mass i * c i) at hpc
    rw [he] at hpc
    exact hpc
  let price (C : ChamberPacket n) := priceNumerators (chamberLower C) (chamberUpper C) (num C)
  have hEnd (pick : Lanes × Lanes → Lanes) :
      ((Lanes.sum ((packets.map price).map pick)).value : ℝ) / ((massUnit : ℝ) * denom) =
        ∑ i : Fin packets.length, ((pick (price (Pack i))).value : ℝ) / ((massUnit : ℝ) * denom) := by
    rw [← sum_div]
    congr 1
    simp only [Lanes.value_sum, List.map_map, Function.comp_def, Int.cast_list_sum]
    exact (sum_index_list_real packets (fun C => ((pick (price C)).value : ℝ))).symm
  change ((Lanes.sum ((packets.map price).map Prod.fst)).value : ℝ) / ((massUnit : ℝ)*denom) ≤
      ∑ i, mass i * c i ∧ ∑ i, mass i * c i ≤
        ((Lanes.sum ((packets.map price).map Prod.snd)).value : ℝ) / ((massUnit : ℝ)*denom)
  rw [hEnd Prod.fst, hEnd Prod.snd]
  constructor
  · exact sum_le_sum (s := univ) (fun i _ => (hCharge i).1)
  · exact sum_le_sum (s := univ) (fun i _ => (hCharge i).2)

end
end Goldbach.DS6.Finite
