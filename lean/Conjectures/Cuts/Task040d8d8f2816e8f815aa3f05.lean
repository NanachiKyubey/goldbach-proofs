import Conjectures.Cuts.Task8e2288900462483d83978c86

theorem Conjectures.Cuts.Task040d8d8f2816e8f815aa3f05 :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (5000000000 : ℝ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 := by
  intro x hx htop
  have htags : PsiVariantWalk.AllTags := by
    intro n hn hn'
    exact PsiLogGrid.tightOK_all n ((by decide : 2049 ≤ PsiVariantWalk.anchor).trans hn) hn'
  have hp : ∀ p ∈ PsiLogGrid.factorPrimes, PsiLogGrid.tightOK p = true := by
    intro p h
    obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1
    exact PsiLogGrid.tightOK_all p hl (hu.trans (by decide))
  have hc := PsiPacked.curve_lower_of_packed PsiLogGrid.initialStats_verified PsiLogGrid.curveParts_verified
  have h := (PsiAffine.allGridSteps hp hc htags PsiVariantWalk.firstState).2
  have hx' : (1000000000 : ℝ) ≤ x := (by norm_num : (1000000000 : ℝ) ≤ 10 ^ 9).trans hx
  exact h x hx' ((by norm_num : ((4210704 : ℕ) : ℝ) ≤ 1000000000).trans hx') (htop.trans (by norm_num))
