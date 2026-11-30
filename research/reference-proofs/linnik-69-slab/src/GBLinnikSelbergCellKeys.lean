import GBLinnikSelbergCellData

noncomputable section
namespace GBLinnikSelbergCellKeys
open GBLinnikSelbergCellData

private def shiftGood (r : Cell) : Prop :=
  0≤delta r ∧ delta r≤101/800 ∧ (delta r=101/800 ∨ (2:ℚ)^r.slab≤delta r*(r.lo:ℚ))

instance (r : Cell) : Decidable (shiftGood r) := by unfold shiftGood; infer_instance

theorem shift_checked : ∀ r∈cells,
    0≤delta r ∧ delta r≤101/800 ∧ (delta r=101/800 ∨ (2:ℚ)^r.slab≤delta r*(r.lo:ℚ)) := by
  have h : ∀ r∈cells, shiftGood r := by decide +kernel
  exact h

theorem geometry_keys :
    cells.map (fun r => (r.slab,r.lo,r.hi)) =
      GBLinnikMajorAnalyticCompactRowScale.rows.map (fun r => (r.1,r.2.lo,r.2.hi)) := by
  decide +kernel

theorem cell_for_major {L : ℕ} {r : GBLinnikMajorAnalyticCompactRowScale.Row}
    (hr : (L,r) ∈ GBLinnikMajorAnalyticCompactRowScale.rows) :
    ∃ c∈cells, c.slab=L ∧ c.lo=r.lo ∧ c.hi=r.hi := by
  have hh : (L,r.lo,r.hi) ∈ cells.map (fun r => (r.slab,r.lo,r.hi)) := by
    rw [geometry_keys]
    exact List.mem_map.mpr ⟨(L,r),hr,rfl⟩
  obtain ⟨x,hx,e⟩ := List.mem_map.mp hh
  exact ⟨x,hx,congrArg Prod.fst e,congrArg (fun z => z.2.1) e,congrArg (fun z => z.2.2) e⟩

end GBLinnikSelbergCellKeys
#print axioms GBLinnikSelbergCellKeys.shift_checked
