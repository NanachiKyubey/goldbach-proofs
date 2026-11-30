import GBLinnikEnergyRowData
namespace GBLinnikEnergyRowData
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checked : ∀ x ∈ rows, rowGood x := by decide +kernel

theorem row_for {K : ℕ} {r : GBLinnikMajorAnalyticCompactRowScale.Row}
    (hr : (K,r) ∈ GBLinnikMajorAnalyticCompactRowScale.rows) :
    ∃ (c : GBLinnikSelbergCellData.Cell) (b : GBLinnikTableArithmetic.Record),
      ((K,r),c,b) ∈ rows ∧ c ∈ GBLinnikSelbergCellData.cells ∧ b ∈ manuscriptTable := by
  have hproj : rows.map Prod.fst = GBLinnikMajorAnalyticCompactRowScale.rows := by decide +kernel
  rw [←hproj] at hr
  obtain ⟨⟨j,c,b⟩,hh,he⟩ := List.mem_map.mp hr
  change j=(K,r) at he
  subst j
  refine ⟨c,b,hh,?_⟩
  have hc : (c,b) ∈ GBLinnikSelbergCellData.cells.zip manuscriptTable := List.of_mem_zip hh |>.2
  exact List.of_mem_zip hc

#print axioms lag_checked
#print axioms checked
#print axioms row_for
end GBLinnikEnergyRowData
