import GBLinnikWeilLastRowCore
open Set Finset
namespace GBLinnikWeilLastRow

theorem xearly (k : ℕ) (hk : k ≤ 40) : (x k:ℝ) = k*(1/25:ℝ) := by simp [x,hk]
theorem xlate (k : ℕ) (hk : 40 ≤ k) : (x k:ℝ) = 8/5+((k:ℝ)-40)*(1/10:ℝ) := by
  rcases eq_or_lt_of_le hk with hh|hh
  · subst k
    norm_num [x]
  · simp [x,not_le.mpr hh]

theorem grid_cover {t : ℝ} (ht : t ∈ Icc (0:ℝ) 4) :
    ∃ k < 64, t ∈ Icc (x k:ℝ) (x (k+1):ℝ) := by
  by_cases H : t ≤ 8/5
  · let k := min 39 ⌊t*25⌋₊
    have hk : k ≤ 39 := min_le_left ..
    refine ⟨k,by omega,?_,?_⟩
    · rw [xearly _ (by omega)]
      have hh : (k:ℝ) ≤ (⌊t*25⌋₊:ℝ) := by exact_mod_cast min_le_right 39 ⌊t*25⌋₊
      have h := hh.trans (Nat.floor_le (mul_nonneg ht.1 (by norm_num)))
      linarith
    · rw [xearly _ (by omega)]
      push_cast
      by_cases HH : 39 ≤ ⌊t*25⌋₊
      · have he : k = 39 := min_eq_left HH
        norm_num [he]
        linarith
      · have he : k = ⌊t*25⌋₊ := min_eq_right (le_of_lt (lt_of_not_ge HH))
        have h := Nat.lt_floor_add_one (t*25)
        rw [he]
        linarith
  · let j := min 23 ⌊(t-8/5)*10⌋₊
    have hj : j ≤ 23 := min_le_left ..
    refine ⟨40+j,by omega,?_,?_⟩
    · rw [xlate _ (by omega)]
      have hh : (j:ℝ) ≤ (⌊(t-8/5)*10⌋₊:ℝ) := by exact_mod_cast min_le_right 23 ⌊(t-8/5)*10⌋₊
      have h := hh.trans (Nat.floor_le (mul_nonneg (by linarith) (by norm_num)))
      push_cast
      linarith
    · rw [xlate _ (by omega)]
      push_cast
      by_cases HH : 23 ≤ ⌊(t-8/5)*10⌋₊
      · have he : j = 23 := min_eq_left HH
        norm_num [he]
        linarith only [ht.2]
      · have he : j = ⌊(t-8/5)*10⌋₊ := min_eq_right (le_of_lt (lt_of_not_ge HH))
        have h := Nat.lt_floor_add_one ((t-8/5)*10)
        rw [he]
        linarith

open GBLinnikWeilCentralGrid GBLinnikWeilLastTrial

theorem majorant_of_rows (hRows : ∀ k < 64, rowOK k) (t : ℝ) :
    G (U:ℝ) t ≤ (14/100:ℝ)*W t + (517/500:ℝ)*conv (U:ℝ) t := by
  apply global_majorant_from_bounded (by norm_num [U]) (by norm_num) (by norm_num) _ t
  intro x hx
  have heq : max (4:ℝ) ((U:ℝ)/2+2) = 4 := by apply max_eq_left; norm_num [U]
  rw [heq] at hx
  obtain ⟨k,hk,ht⟩ := grid_cover hx
  exact row_spec ht (hRows k hk)

#print axioms majorant_of_rows
#print axioms grid_cover
end GBLinnikWeilLastRow
