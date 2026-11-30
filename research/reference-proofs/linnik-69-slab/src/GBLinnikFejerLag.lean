import GBLinnikWeights
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open Finset
noncomputable section
namespace GBLinnikFejerLag
open GBLinnikWeights

def lag {K : ℕ} (i j : Fin K) : ℕ := max i.val j.val - min i.val j.val

theorem lag_lt {K : ℕ} (i j : Fin K) : lag i j<K := by
  unfold lag
  have hi := i.isLt
  have hj := j.isLt
  omega

theorem lag_zero_iff {K : ℕ} (i j : Fin K) : lag i j=0 ↔ i=j := by
  constructor
  · intro h
    apply Fin.ext
    unfold lag at h
    omega
  · rintro rfl
    simp [lag]

def lagPairs (K s : ℕ) : Finset (Fin K × Fin K) :=
  univ.filter fun p => lag p.1 p.2 = s

def cw (K s : ℕ) : ℝ := ∑ p ∈ lagPairs K s, weight K p.1 * weight K p.2

theorem cw_nonneg (K s : ℕ) : 0≤cw K s := by
  exact sum_nonneg fun p _ => mul_nonneg (weight_nonneg _ _) (weight_nonneg _ _)

private theorem weight_le {K : ℕ} (hK : 4≤K) (j : Fin K) :
    weight K j ≤ 1/((K-2:ℕ):ℝ) := by
  unfold weight wf
  split_ifs <;> apply div_le_div_of_nonneg_right <;> first | norm_num | positivity

theorem cw_zero {K : ℕ} (hK : 4≤K) : cw K 0 ≤ 1/((K-2:ℕ):ℝ) := by
  have eq : cw K 0=∑ i : Fin K, weight K i * weight K i := by
    unfold cw lagPairs
    rw [sum_filter, ← Finset.univ_product_univ, sum_product]
    simp only [lag_zero_iff]
    apply sum_congr rfl
    intro i hi
    rw [Finset.sum_ite_eq]
    simp
  rw [eq]
  calc
    _ ≤ ∑ j : Fin K, weight K j * (1/((K-2:ℕ):ℝ)) :=
      sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (weight_le hK _) (weight_nonneg _ _)
    _ = _ := by rw [← Finset.sum_mul,weight_sum_one K hK,one_mul]

/-- In every nonzero-lag fiber, encode a pair by its lesser index and
its orientation. The target has exactly two copies of K−s elements. -/
theorem lagPairs_card_le {K s : ℕ} (hs : 0<s) :
    (lagPairs K s).card ≤ 2*(K-s) := by
  classical
  let target := (range (K-s)) ×ˢ (univ : Finset Bool)
  let φ := fun p : Fin K × Fin K => (min p.1.val p.2.val, decide (p.1.val≤p.2.val))
  have hmap : ∀ p∈lagPairs K s, φ p∈target := by
    intro p hp
    have h := (mem_filter.mp hp).2
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    rw [mem_product,mem_range]
    refine ⟨?_,mem_univ _⟩
    change min p.1.val p.2.val < K-s
    unfold lag at h
    omega
  have hinj : (↑(lagPairs K s) : Set (Fin K × Fin K)).InjOn φ := by
    intro x hx y hy he
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    have hmin : min x.1.val x.2.val = min y.1.val y.2.val := congrArg Prod.fst he
    have hdir : decide (x.1.val≤x.2.val) = decide (y.1.val≤y.2.val) := congrArg Prod.snd he
    have hdir' : x.1.val≤x.2.val ↔ y.1.val≤y.2.val := by simpa using hdir
    unfold lag at hx' hy'
    apply Prod.ext <;> apply Fin.ext <;> omega
  have := Finset.card_le_card_of_injOn φ hmap hinj
  simpa [target,mul_comm] using this

theorem cw_pos_lag {K s : ℕ} (hK : 4≤K) (hs : 0<s) :
    cw K s ≤ 2*(K-s:ℕ)/(((K-2:ℕ):ℝ)^2) := by
  have hb : (0:ℝ)≤1/((K-2:ℕ):ℝ) := by positivity
  unfold cw
  calc
    _ ≤ ∑ p ∈ lagPairs K s, (1/((K-2:ℕ):ℝ))^2 := by
      apply sum_le_sum
      intro p hp
      rw [pow_two]
      exact mul_le_mul (weight_le hK _) (weight_le hK _) (weight_nonneg _ _) hb
    _ ≤ (2*(K-s:ℕ):ℝ)*(1/((K-2:ℕ):ℝ))^2 := by
      simp only [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast lagPairs_card_le (K:=K) hs) (sq_nonneg _)
    _ = _ := by ring

theorem pair_to_lag {K : ℕ} (F : ℕ→ℝ) :
    (∑ i : Fin K, ∑ j : Fin K, weight K i*weight K j*F (lag i j)) =
      ∑ s ∈ range K, cw K s * F s := by
  unfold cw lagPairs
  simp_rw [sum_mul,Finset.sum_filter]
  simp_rw [← Finset.univ_product_univ, Finset.sum_product]
  rw [Finset.sum_comm (s:=range K) (t:=(univ:Finset (Fin K)))]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_comm (s:=range K) (t:=(univ:Finset (Fin K)))]
  apply sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (lag i j)]
  · simp
  · intro s hs hn
    simp [Ne.symm hn]
  · intro h
    exact (h (mem_range.mpr (lag_lt i j))).elim

#print axioms cw_zero
#print axioms cw_pos_lag
#print axioms pair_to_lag
end GBLinnikFejerLag
