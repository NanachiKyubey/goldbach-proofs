import GBLinnikSelbergCellKeys
import GBLinnikSelbergL1Ratio

open Finset
noncomputable section
namespace GBLinnikSelbergCellCountG
open GBLinnikSelbergCellData GBLinnikSelbergWeighted

def datum : List (ℕ × ℕ × ℕ) := [(18000,7296,8382847589257), (24000,9731,8601227531424), (32000,12967,8818792744507), (44000,17834,9060168807462), (60000,24312,9294695131859), (90000,36472,9602023685943), (140000,56741,9936831021516), (220000,89157,10279065295805)]

theorem data_match : ∀ r∈cells, (r.z,r.count,r.gint)∈datum := by decide +kernel

theorem certify_cell {r : Cell} (hr : r∈cells)
    (hc : ∀ d∈datum, (phiStarSet d.1).card=d.2.1 ∧ Gint (10^12) d.1=d.2.2)
    (hw : ∀ z∈datum.map Prod.fst, RatioRows (10^12) z) :
    RatioRows (10^12) r.z ∧ (phiStarSet r.z).card=r.count ∧ Gint (10^12) r.z=r.gint :=
  ⟨hw _ (List.mem_map.mpr ⟨(r.z,r.count,r.gint),data_match r hr,rfl⟩), hc _ (data_match r hr)⟩

end GBLinnikSelbergCellCountG
#print axioms GBLinnikSelbergCellCountG.certify_cell
