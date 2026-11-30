import GBLinnikEnergySingularBounds
import GBLinnikEnergyBudgetInterface
import GBLinnikSelbergCellActual
import GBLinnikSelbergCellCountG
import GBLinnikSelbergCountGSlim
import GBLinnikSelbergRatioSlim
import GBLinnikSelbergRamanujanNormalization
import GBLinnikTwinPrimeUpper

open Finset MeasureTheory Set Real
noncomputable section
namespace GBLinnikActualEnergyCertified
open GBLinnikEnergyRowData GBLinnikEnergyBudgetInterface GBLinnikEnergySingularBounds
open GBLinnikEnergySingularLink GBLinnikEnergyPairCaps GBLinnikFejerLag
open GBLinnikWeightedModelEnergy GBLinnikWeightedCorrelation GBLinnikEnergySubtract
open GBLinnikOuterActual GBLinnikSlabs GBLinnikMajorAnalyticCompletedZeros
open GBLinnikMajorAnalyticCompactGeometryPull GBLinnikSelbergWeighted
open GBLinnikSelbergCellCountG GBLinnikSelbergFiniteMellin GBLinnikSelbergAPExplicit
open GBLinnikSelbergMainMass GBLinnikSelbergMainMassUpper

theorem datum_certified : ∀ d∈datum, (phiStarSet d.1).card=d.2.1 ∧ Gint (10^12) d.1=d.2.2 := by
  intro d hd
  simp only [datum,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact GBLinnikSelbergCountGSlim.count_G18000
  · exact GBLinnikSelbergCountGSlim.count_G24000
  · exact GBLinnikSelbergCountGSlim.count_G32000
  · exact GBLinnikSelbergCountGSlim.count_G44000
  · exact GBLinnikSelbergCountGSlim.count_G60000
  · exact GBLinnikSelbergCountGSlim.count_G90000
  · exact GBLinnikSelbergCountGSlim.count_G140000
  · exact GBLinnikSelbergCountGSlim.count_G220000

theorem rational_ratios : ∀ z∈datum.map Prod.fst, RatioRows (10^12) z := by
  intro z hz
  exact GBLinnikSelbergRatioSlim.ratioRows hz

theorem capS {s : ℕ} (hs : 0<s) (hS : s≤138) :
    oddRamSeries (2^s-1) ≤ (SU s:ℝ) := by
  let i := lagAt s
  obtain ⟨he,hm⟩ := keys_lagAt hs hS
  obtain ⟨hn,hP,hG,_,_⟩ := all_lag_checks i hm
  have hp (p : ℕ) (h : p∈i.2.1) : p.Prime :=
    of_decide_eq_true (List.all_eq_true.mp hP p h)
  have hG' : i.2.1.prod = Nat.gcd (2^s-1) primeProduct2048 := by rw [←he]; exact hG
  have hSmall := certified_product_small_primes hs hn hp primeProduct2048_eq hG'
  have h1 := lag_series_le s hs twinPrimeConstant_upper
  let ff : ℕ→ℚ := fun p => 1+1/((p:ℚ)-2)
  have hProd : (i.2.1.map ff).prod=∏ p∈i.2.1.toFinset,ff p :=
    (List.prod_toFinset ff hn).symm
  have hEq (l : List ℕ) : smallEuler l=(l.map ff).prod := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      change ff p*smallEuler l=ff p*(l.map ff).prod
      rw [ih]
  have hPP : (smallEuler i.2.1:ℝ) =
      ∏ p∈smallPrimes 2048 (2^s-1), (1+1/((p:ℝ)-2)) := by
    rw [hEq,hProd,hSmall]
    push_cast [ff]
    rfl
  have h2 := (Rat.cast_le (K:=ℝ)).mpr (lagSU_sound hs hS)
  change (rawSU s i.2.1:ℝ)≤(SU s:ℝ) at h2
  unfold rawSU at h2
  push_cast only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_add,Rat.cast_pow] at h2
  rw [hPP] at h2
  exact h1.trans h2

theorem actual_offdiag {N : ℕ} (hN : baseN<N) (hSl : slab N≤139)
    (hGRH : rightNonvanishing) {c : GBLinnikSelbergCellData.Cell}
    (hc : c∈GBLinnikSelbergCellData.cells)
    (hcsl : c.slab=slab N) (hcLo : c.lo≤N) (hcHi : N≤c.hi)
    (hC : 0≤(c.cap:ℝ)) (i j : Fin (slab N)) (hij : i≠j) :
    corr N (diffFreq i j)/((3/4:ℝ)*N) ≤ (c.cap:ℝ)*oddRamSeries (2^(lag i j)-1) := by
  let h := diffFreq i j
  have hPos : 0<h := Nat.pos_of_ne_zero (GBLinnikWeightedEnergyCharges.sep_ne_zero hij)
  have hn' : 0<N := Nat.zero_lt_of_lt hN
  have hiF (i : Fin (slab N)) : freq i≤2^(slab N) :=
    Nat.pow_le_pow_right (by decide) (by have := i.isLt; omega)
  have hf : h≤2^(slab N) := by
    unfold h diffFreq
    exact (Nat.sub_le _ _).trans (max_le (hiF i) (hiF j))
  have hx := (slabEndpoints N (slab N) rfl hN).1
  have hN' : h≤N := by omega
  have hδ : shift N h≤101/800 := by
    unfold shift
    apply (div_le_iff₀ (by exact_mod_cast hn')).2
    have hm : 800*h≤101*N := (Nat.mul_le_mul_left _ hf).trans hx
    have hm' : (800:ℝ)*h≤101*N := by exact_mod_cast hm
    linarith only [hm']
  have hh : h≤2^144 := hf.trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨hRatio,hCount,hG⟩ := certify_cell hc datum_certified rational_ratios
  have hA := GBLinnikSelbergCellActual.odd_corr_cell hc hGRH hcLo hcHi hPos hN' hh hδ
    (hcsl.symm ▸ hf) hRatio hCount hG
    (show (GBLinnikSelbergCellData.Cmin:ℝ)≤1.31973980 by norm_num [GBLinnikSelbergCellData.Cmin])
  have hM : 0<mainMass N h := by
    unfold mainMass
    rw [←mellin_one_re]
    exact effective_mellin_main_pos (by unfold shift; positivity) hδ (by exact_mod_cast hn')
  have hD : 0<(1.31973980:ℝ)*shiftEuler c.z h*mainMass N h :=
    mul_pos (mul_pos (by norm_num) (shiftEuler_pos _ _)) hM
  have hx' := (div_le_iff₀ hD).1 hA
  have hTwin : (1.31973980:ℝ)/2≤twinPrimeConstant := by
    linarith only [two_twinPrimeConstant_lower]
  exact pair_normalized hn' hC (by norm_num) hTwin (mainMass_le hN') hx' hij

theorem energy_row {N Q : ℕ} {x : RowItem} (hx : x∈rows)
    (hG : rightNonvanishing) (hN : baseN<N)
    (hSla : slab N=x.1.1) (hLo : x.1.2.lo≤N) (hHi : N≤x.1.2.hi)
    (hQ : lowerQ x.1.1 x.1.2≤Q) (L : ℝ) :
    (E N (Ioc (-L) (1-L))-completedEnergy N Q)/((3/4:ℝ)*N) ≤
      (x.2.2.energy:ℝ)-14/100 := by
  have hZ := checked x hx
  dsimp only [rowGood] at hZ
  obtain ⟨_,hK,h500,hsl,hlo,hhi,_,_,_,hc,_,_⟩ := hZ
  have hsmall : 10^22≤N := (by norm_num [baseN] : 10^22≤baseN).trans hN.le
  have h139 : slab N≤139 := hSla.trans_le hK
  have hc' : x.2.1 ∈ GBLinnikSelbergCellData.cells :=
    (List.of_mem_zip ((List.of_mem_zip hx).2)).1
  apply row_of_pointwise hx hG hsmall hSla hLo hHi hQ (fun s => oddRamSeries (2^s-1)) _ _ _ L
  · intro s hs hs'
    exact ⟨lag_series_nonneg s hs,capS hs hs'⟩
  · intro i j hij
    have h0 : 0<lag i j := Nat.pos_of_ne_zero (fun h=>hij ((lag_zero_iff i j).1 h))
    have hh : lag i j≤138 := by have := lag_lt i j; omega
    rw [model_lag Q i j]
    exact (tail_bound (h500.trans hQ) h0 hh).trans (lagCap_sound h0 hh)
  · intro i j hij
    have hcr : (1:ℝ)≤x.2.1.cap := by exact_mod_cast hc
    exact actual_offdiag hN h139 hG hc' (hsl.trans hSla.symm)
      (hlo.trans_le hLo) (hHi.trans_eq hhi.symm) (zero_le_one.trans hcr) i j hij

#print axioms energy_row
end GBLinnikActualEnergyCertified
