import GBLinnikShortGateFreeCommon

namespace GBLinnikShortDirection

/-- The repeated core plus two taper entries on either side is the exact
pointwise phase schedule. Its validity is independent of the tilt or slab length. -/
theorem coeffs_eq_wfQ (t : ℚ) (n : ℕ) :
    coeffs t n = List.ofFn (fun i : Fin (n+4) => t * wfQ (n+4) (i.val+1)) := by
  apply List.ext_getElem
  · simp [coeffs]
  intro i ha hb
  rw [List.getElem_ofFn]
  unfold coeffs at ha ⊢
  have hi : i<n+4 := by simpa only [List.length_ofFn] using hb
  by_cases h : i<2+n
  · rw [List.getElem_append_left (by simp; omega)]
    by_cases hlo : i<2
    · rw [List.getElem_append_left hlo]
      have hix : i=0 ∨ i=1 := by omega
      rcases hix with e | e
      · subst i
        simp [wfQ]
        ring
      · subst i
        rw [show wfQ (n+4) (1+1)=2/3 by
          unfold wfQ
          have hne : (1+1:ℕ)≠1 ∧ (1+1:ℕ)≠n+4 := by omega
          simp [hne.1]]
        simp
        ring
    · rw [List.getElem_append_right (by simp; omega)]
      have hn1 : i+1 ≠ 1 := by omega
      have hn2 : i+1 ≠ n+4 := by omega
      have hn3 : i+1 ≠ 2 := by omega
      have hn4 : i+1+1 ≠ n+4 := by omega
      unfold wfQ
      rw [ite_eq_right (not_or_intro hn1 hn2),ite_eq_right (not_or_intro hn3 hn4)]
      simp
  · rw [List.getElem_append_right (by simp; omega)]
    have hix : i=2+n ∨ i=3+n := by omega
    rcases hix with e | e
    · subst i
      have he : (2+n+1:ℕ)+1=n+4 := by omega
      have hn1 : 2+n+1 ≠ 1 := by omega
      have hn2 : 2+n+1 ≠ n+4 := by omega
      have hfin : 2+n-([t/3,2*t/3] ++ List.replicate n t).length=0 := by
        simp; omega
      simp only [hfin]
      unfold wfQ
      rw [ite_eq_right (not_or_intro hn1 hn2),ite_eq_left (Or.inr he)]
      simp <;> ring
    · subst i
      have he : (3+n+1:ℕ)=n+4 := by omega
      have hfin : 3+n-([t/3,2*t/3] ++ List.replicate n t).length=1 := by simp; omega
      simp only [hfin]
      unfold wfQ
      rw [ite_eq_left (Or.inr he)]
      simp <;> ring

end GBLinnikShortDirection
#print axioms GBLinnikShortDirection.coeffs_eq_wfQ
