import GBLinnikWeightedAssembly

open Finset
namespace GBLinnikConvolution

theorem pair_restrict {N M : ℕ} (hM : M ≤ N) (a : ℕ → ℂ) :
    (∑ p ∈ Ico 1 (N+1), ∑ q ∈ Ico 1 (N+1),
      if p+q=M then a p*a q else 0) =
      ∑ p ∈ Ico 1 M, a p * a (M-p) := by
  let f : ℕ → ℂ := fun p => a p*a (M-p)
  have hI : Ico (1:ℕ) M ⊆ Ico 1 (N+1) := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_Ico.mp hp
    exact mem_Ico.mpr ⟨h1,by omega⟩
  have hFilt : (Ico (1:ℕ) (N+1)).filter (fun p=>p<M) = Ico 1 M := by
    ext p
    simp only [mem_filter,mem_Ico]
    omega
  rw [← hFilt, sum_filter]
  apply sum_congr rfl
  intro p hp
  obtain ⟨h1,h2⟩ := mem_Ico.mp hp
  by_cases hpm : p<M
  · have hpq : p+(M-p)=M := by omega
    rw [if_pos hpm, sum_eq_single (M-p)]
    · simp [hpq]
    · intro q hq hne
      have hn : p+q ≠ M := by omega
      simp [hn]
    · intro h
      exact False.elim (h (mem_Ico.mpr ⟨by omega,by omega⟩))
  · rw [if_neg hpm]
    apply sum_eq_zero
    intro q hq
    have hr := (mem_Ico.mp hq).1
    have hn : p+q ≠ M := by omega
    simp [hn]

theorem pair_zero_when_no_target {N : ℕ} (a : ℕ → ℂ) :
    (∑ p ∈ Ico 1 (N+1), ∑ q ∈ Ico 1 (N+1),
      if p+q=0 then a p*a q else 0) = 0 := by
  rw [pair_restrict (Nat.zero_le N)]
  simp

end GBLinnikConvolution
#print axioms GBLinnikConvolution.pair_restrict
