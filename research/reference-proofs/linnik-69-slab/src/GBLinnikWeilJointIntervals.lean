import GBLinnikWeilIntegralParameters
import GBLinnikWeilExpCertificate

open MeasureTheory Set
namespace GBLinnikWeilJointIntervals
open GBLinnikWeilJointShape GBLinnikWeilEndpoint GBLinnikWeilExponentialTail

theorem shape_nonneg (u : ℝ) : 0 ≤ shape u := Real.exp_nonneg _
theorem shape_antitone : AntitoneOn shape (Ici 0) := by
  intro a ha b _hb hab
  unfold shape
  apply Real.exp_le_exp.mpr
  have h : Real.log (1+a^2) ≤ Real.log (1+b^2) := by
    gcongr
  linarith

theorem shape_fourth (a : ℝ) : shape a^4 * (1+a^2) = 1 := by
  unfold shape
  rw [← Real.exp_nat_mul,show (↑(4:ℕ):ℝ)*(-(1/4)*Real.log (1+a^2)) =
    -Real.log (1+a^2) by norm_num; ring, Real.exp_neg, Real.exp_log (by positivity)]
  exact inv_mul_cancel₀ (by positivity)

theorem shape_le_of_fourth {a A : ℝ} (hA : 0 ≤ A) (h : 1 ≤ A^4*(1+a^2)) :
    shape a ≤ A := by
  by_contra! hh
  have ht := pow_lt_pow_left₀ hh hA (by decide : (4:ℕ) ≠ 0)
  have hw := mul_lt_mul_of_pos_right ht (show 0 < 1+a^2 by positivity)
  rw [shape_fourth] at hw
  exact (not_lt_of_ge h) hw

theorem numerator_mono {T u v : ℝ} (hT : 0 ≤ T) (hu : 0 ≤ u) (huv : u ≤ v) :
    num (Real.pi/2-Real.arctan u) T ≤ num (Real.pi/2-Real.arctan v) T := by
  have eq (x : ℝ) : num (Real.pi/2-Real.arctan x) T =
      (2*Real.exp (-Real.pi*T/2)) * Real.cosh (T*Real.arctan x) := by
    unfold num
    rw [Real.cosh_eq]
    ring_nf
    simp only [← Real.exp_add]
    ring_nf
  rw [eq,eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h₁ : 0 ≤ T * Real.arctan u := mul_nonneg hT (Real.arctan_nonneg.mpr hu)
  have h₂ := mul_le_mul_of_nonneg_left (Real.arctan_mono huv) hT
  exact Real.cosh_le_cosh.mpr (by rwa [abs_of_nonneg h₁,abs_of_nonneg (h₁.trans h₂)])

theorem joint_cell {T u a b A E D : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a)
    (hu : u ∈ Icc a b) (hA : 0 ≤ A) (hA4 : 1 ≤ A^4*(1+a^2))
    (hE : num (Real.pi/2-Real.arctan b) T ≤ E) (hD : 0 < D) (hden : D ≤ den T) :
    joint T u ≤ A*E/D := by
  have hs := (shape_antitone ha (ha.trans hu.1) hu.1).trans (shape_le_of_fourth hA hA4)
  have hn := (numerator_mono hT (ha.trans hu.1) hu.2).trans hE
  rw [joint_eq_shape_envelope,envelope,← mul_div_assoc]
  have hm := mul_le_mul hs hn (num_pos _ _).le hA
  exact (div_le_div_of_nonneg_right hm (hD.trans_le hden).le).trans
    (div_le_div_of_nonneg_left (mul_nonneg hA ((num_pos _ _).le.trans hE)) hD hden)

theorem max_joint_cells {U T M : ℝ} {n : ℕ} (hU : 0 ≤ U) (hT : 0 ≤ T)
    (x : ℕ → ℝ) (hx : Monotone x) (hx0 : x 0 = 0) (hxN : U ≤ x n)
    (hn : 0 < n) (A E : ℕ → ℝ) (D : ℝ)
    (hA : ∀ j < n, 0 ≤ A j) (hA4 : ∀ j < n, 1 ≤ (A j)^4*(1+(x j)^2))
    (hE : ∀ j < n, num (Real.pi/2-Real.arctan (x (j+1))) T ≤ E j)
    (hD : 0 < D) (hden : D ≤ den T) (hM : ∀ j < n, A j * E j / D ≤ M) :
    maxJoint U T ≤ M := by
  apply csSup_le
  · exact ⟨joint T 0,⟨0,⟨le_rfl,hU⟩,rfl⟩⟩
  · rintro _ ⟨u,hu,rfl⟩
    have hex : ∃ j < n, u ∈ Icc (x j) (x (j+1)) := by
      have hup : u ≤ x n := hu.2.trans hxN
      clear hxN hM hE hA4 hA
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases h : x n ≤ u
        · exact ⟨n,Nat.lt_succ_self _,⟨h,hup⟩⟩
        · by_cases hz : n=0
          · subst n
            rw [hx0] at h
            exact False.elim (h hu.1)
          · obtain ⟨j,hj,hm⟩ := ih (by omega) (le_of_lt (lt_of_not_ge h))
            exact ⟨j,by omega,hm⟩
    obtain ⟨j,hj,hju⟩ := hex
    have hj₀ : 0 ≤ x j := hx0 ▸ hx (Nat.zero_le j)
    exact (joint_cell hT hj₀ hju (hA j hj) (hA4 j hj) (hE j hj) hD hden).trans (hM j hj)

theorem numerator_enclosure {T b aL aH p e₁ e₂ : ℝ} (hT : 0 ≤ T)
    (haL : aL ≤ Real.arctan b) (haH : Real.arctan b ≤ aH) (hp : p ≤ Real.pi)
    (he₁ : Real.exp (-(p/2-aH)*T) ≤ e₁) (he₂ : Real.exp (-(p/2+aL)*T) ≤ e₂) :
    num (Real.pi/2-Real.arctan b) T ≤ e₁+e₂ := by
  unfold num
  refine add_le_add ((Real.exp_le_exp.mpr ?_).trans he₁)
    ((Real.exp_le_exp.mpr ?_).trans he₂)
  · exact mul_le_mul_of_nonneg_right (by linarith) hT
  · exact mul_le_mul_of_nonneg_right (by linarith) hT

theorem denominator_enclosure {T p r D : ℝ} (hT : 0 ≤ T) (hp : Real.pi ≤ p)
    (hr : r ≤ Real.exp (-2*p*T)) (hD : 0 ≤ D) (hsq : D^2 ≤ 1+r) : D ≤ den T := by
  unfold den
  apply (Real.le_sqrt hD (by positivity)).2
  have h := hr.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (show -2*p ≤ -2*Real.pi by linarith) hT))
  exact hsq.trans (add_le_add le_rfl h)

#print axioms max_joint_cells
end GBLinnikWeilJointIntervals
