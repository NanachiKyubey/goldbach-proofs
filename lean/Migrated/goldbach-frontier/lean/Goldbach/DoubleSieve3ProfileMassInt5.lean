import Goldbach.DoubleSieve3ProfileMassPoint5
import Goldbach.DoubleSieve3ProfileMassSlice

/-! # Double sieve 3 · A2m: the window of `ds3Cont5`

`ds3Cont5 B - ds3Cont5 A ≤ J5 Q5` (monotonicity and additivity of the iterated integral), and the
iterated integral of each cell term through `tn_le`, the symmetry (`main_slice`) and the thin
bound (`thin_slice`): `int5`. -/

namespace Goldbach

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace Ds3Am

open DsA1

lemma thb_le_one (X : ℕ) (t : ℝ) : thb X t ≤ 1 := by unfold thb; split_ifs <;> norm_num

/-- Sum of the overshoot values over all ordered cell tuples (a bound for `ds3Psi`). -/
def Rs (τ : DSTable) (k : ℕ) : ℝ :=
  ∑ c ∈ Sq k, (ds3RNum τ k (List.ofFn c) : ℝ) / 100000000

lemma rnum_div_nonneg (τ : DSTable) (k : ℕ) (b : List ℕ) :
    (0 : ℝ) ≤ (ds3RNum τ k b : ℝ) / 100000000 := by
  have : (0 : ℝ) ≤ ds3RNum τ k b := by exact_mod_cast ds3RNum_nonneg τ k b
  positivity

lemma Rs_nonneg (τ : DSTable) (k : ℕ) : 0 ≤ Rs τ k :=
  Finset.sum_nonneg fun _ _ => rnum_div_nonneg τ k _

lemma measurable_psi5 (τ : DSTable) (X : ℕ) : Measurable (fun p : P5 =>
    ds3Psi τ X 5 [p.1.1.1.1.2, p.1.1.1.2, p.1.1.2, p.1.2, p.2]) := by
  have m1 : Measurable (fun p : P5 => p.1.1.1.1.2) := measurable_fst.fst.fst.fst.snd
  have m2 : Measurable (fun p : P5 => p.1.1.1.2) := measurable_fst.fst.fst.snd
  have m3 : Measurable (fun p : P5 => p.1.1.2) := measurable_fst.fst.snd
  have m4 : Measurable (fun p : P5 => p.1.2) := measurable_fst.snd
  have m5 : Measurable (fun p : P5 => p.2) := measurable_snd
  have hc := measurable_cellQ X
  have ht := measurable_thb X
  simp only [ds3Psi_five]
  have hcells : Measurable (fun p : P5 => (ds3CellX X p.1.1.1.1.2, ds3CellX X p.1.1.1.2,
      ds3CellX X p.1.1.2, ds3CellX X p.1.2, ds3CellX X p.2)) :=
    (hc.comp m1).prodMk ((hc.comp m2).prodMk ((hc.comp m3).prodMk ((hc.comp m4).prodMk
      (hc.comp m5))))
  have hR : Measurable (fun c : ℕ × ℕ × ℕ × ℕ × ℕ =>
      (ds3RNum τ 5 [c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2] : ℝ) / 100000000) :=
    Measurable.of_discrete
  exact (hR.comp hcells).add (measurable_const.mul
    (((((ht.comp m1).add (ht.comp m2)).add (ht.comp m3)).add (ht.comp m4)).add (ht.comp m5)))

lemma measurable_F5q (τ : DSTable) (X : ℕ) (y : ℝ) : Measurable (F5q τ X y) := by
  have m1 : Measurable (fun p : P5 => p.1.1.1.1.2) := measurable_fst.fst.fst.fst.snd
  have m2 : Measurable (fun p : P5 => p.1.1.1.2) := measurable_fst.fst.fst.snd
  have m3 : Measurable (fun p : P5 => p.1.1.2) := measurable_fst.fst.snd
  have m4 : Measurable (fun p : P5 => p.1.2) := measurable_fst.snd
  have m5 : Measurable (fun p : P5 => p.2) := measurable_snd
  have hl := Real.measurable_log
  unfold F5q
  refine Measurable.ite ?_ ((measurable_psi5 τ X).div ?_) measurable_const
  · exact measurableSet_le ((((m1.mul m2).mul m3).mul m4).mul m5) measurable_const
  · exact (((((hl.comp m1).mul (hl.comp m2)).mul (hl.comp m3)).mul (hl.comp m4)).mul
      (hl.comp m5))

/-- Values of the integrand on the box. -/
lemma F5q_bounds (τ : DSTable) {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zQ X)
    (hlog : 17 / 131 * Real.log (x X) ≤ Real.log (zQ X)) (y : ℝ) {p : P5}
    (hp : p ∈ E5 (zQ X) (x X)) :
    0 ≤ F5q τ X y p ∧ F5q τ X y p ≤ (Rs τ 5 + 1280) / Real.log (zQ X) ^ 5 := by
  obtain ⟨⟨⟨⟨⟨u, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩ := p
  obtain ⟨m1, m2, m3, m4, m5⟩ := mem_E5.mp hp
  dsimp only at m1 m2 m3 m4 m5
  have hlz : 0 < Real.log (zQ X) := Real.log_pos (by linarith)
  have hL5 : 0 < Real.log (zQ X) ^ 5 := pow_pos hlz 5
  have hRs := Rs_nonneg τ 5
  obtain ⟨a1, -, -, g1⟩ := coord hx hZ hlog m1
  obtain ⟨a2, -, -, g2⟩ := coord hx hZ hlog m2
  obtain ⟨a3, -, -, g3⟩ := coord hx hZ hlog m3
  obtain ⟨a4, -, -, g4⟩ := coord hx hZ hlog m4
  obtain ⟨a5, -, -, g5⟩ := coord hx hZ hlog m5
  have hD : Real.log (zQ X) ^ 5 ≤ Real.log t1 * Real.log t2 * Real.log t3 * Real.log t4 *
      Real.log t5 := by
    calc Real.log (zQ X) ^ 5 = Real.log (zQ X) * Real.log (zQ X) * Real.log (zQ X) *
          Real.log (zQ X) * Real.log (zQ X) := by ring
      _ ≤ _ := mul5_le' g1 g2 g3 g4 g5 hlz.le hlz.le hlz.le hlz.le hlz.le
  unfold F5q
  dsimp only
  split_ifs
  swap
  · exact ⟨le_rfl, by positivity⟩
  set cs : Fin 5 → ℕ :=
    ![ds3CellX X t1, ds3CellX X t2, ds3CellX X t3, ds3CellX X t4, ds3CellX X t5] with hcs
  have hcsS : cs ∈ Sq 5 := mem_Sq.mpr fun i => by fin_cases i <;> assumption
  have hR : (ds3RNum τ 5 [ds3CellX X t1, ds3CellX X t2, ds3CellX X t3, ds3CellX X t4,
      ds3CellX X t5] : ℝ) / 100000000 ≤ Rs τ 5 := by
    have h := Finset.single_le_sum
      (f := fun c : Fin 5 → ℕ => (ds3RNum τ 5 (List.ofFn c) : ℝ) / 100000000)
      (fun c _ => rnum_div_nonneg τ 5 _) hcsS
    rw [← ofFn5]
    exact h
  have hR0 := rnum_div_nonneg τ 5 [ds3CellX X t1, ds3CellX X t2, ds3CellX X t3, ds3CellX X t4,
      ds3CellX X t5]
  have n1 := thb_nonneg X t1; have n2 := thb_nonneg X t2; have n3 := thb_nonneg X t3
  have n4 := thb_nonneg X t4; have n5 := thb_nonneg X t5
  have o1 := thb_le_one X t1; have o2 := thb_le_one X t2; have o3 := thb_le_one X t3
  have o4 := thb_le_one X t4; have o5 := thb_le_one X t5
  rw [ds3Psi_five]
  have hDpos := hL5.trans_le hD
  constructor
  · exact div_nonneg (by linarith) hDpos.le
  · calc _ ≤ (Rs τ 5 + 1280) / (Real.log t1 * Real.log t2 * Real.log t3 * Real.log t4 *
          Real.log t5) := div_le_div_of_nonneg_right (by linarith) hDpos.le
      _ ≤ _ := div_le_div_of_nonneg_left (by linarith) hL5 hD

lemma bd_F5q (τ : DSTable) {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zQ X)
    (hlog : 17 / 131 * Real.log (x X) ≤ Real.log (zQ X)) (y : ℝ) :
    Bd (E5 (zQ X) (x X)) (F5q τ X y) :=
  ⟨measurable_F5q τ X y, (Rs τ 5 + 1280) / Real.log (zQ X) ^ 5, fun p hp => by
    have := F5q_bounds τ hx hZ hlog y hp
    rw [abs_of_nonneg this.1]; exact this.2⟩

/-- `ds3Cont5` is monotone. -/
lemma cont5_mono (τ : DSTable) {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zQ X) (hZx : zQ X ≤ x X)
    (hlog : 17 / 131 * Real.log (x X) ≤ Real.log (zQ X)) {y y' : ℝ} (hy : y ≤ y') :
    ds3Cont5 τ X y ≤ ds3Cont5 τ X y' := by
  rw [cont5_eq, cont5_eq]
  refine (lvl5 hZx).mono _ _ (bd_F5q τ hx hZ hlog y) (bd_F5q τ hx hZ hlog y') fun p hp => ?_
  have h' := (F5q_bounds τ hx hZ hlog y' hp).1
  unfold F5q at h' ⊢
  by_cases h : p.1.1.1.1.2 * p.1.1.1.2 * p.1.1.2 * p.1.2 * p.2 ≤ y
  · rw [if_pos h, if_pos (h.trans hy)]
  · rw [if_neg h]; exact h'

/-- The window of `ds3Cont5` against the slice quantities. -/
theorem int5 (τ : DSTable) {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zQ X) (hZx : zQ X ≤ x X)
    (hlog : 17 / 131 * Real.log (x X) ≤ Real.log (zQ X)) {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    ds3Cont5 τ X B - ds3Cont5 τ X A ≤
      (∑ c ∈ Sq 5, Kq τ X c * ((Real.log (x X) / 524) ^ 5 *
        ((1 - (∑ i, av c i) * (wq X A - ∑ i, (c i : ℝ)) / 5) *
          Uk 5 (psiW X A B) (∑ i, (c i : ℝ))))) +
      256 / Real.log (zQ X) ^ 5 * (457 ^ 5 * 5 * ((Real.log (x X) / 524) ^ 5 *
        (wq X 4 * (524 / Real.log (x X) * (B - A))))) := by
  have hB : 0 < B := hA.trans_le hAB
  have hl := Real.log_pos hx
  have hlz : 0 < Real.log (zQ X) := Real.log_pos (by linarith)
  have hL : 0 ≤ (Real.log (x X) / 524) ^ 5 := by positivity
  have hlv := lvl5 hZx
  have hψ := bdm_psiW (X := X) (A := A) hx hB
  have hψ0 := psiW_nonneg X A B
  set ψ := psiW X A B with hψdef
  have hone : ∀ j : Fin 5, Wt ((fun _ => one : Fin 5 → ℝ → ℝ) j) := fun _ => wt_one
  have bE1 : ∀ c, Bd (E5 (zQ X) (x X)) (Et5 X c (fun _ => one) ψ) :=
    fun c => bd_Et5 hZ c hone hψ hψ0
  have bEm : ∀ c i, Bd (E5 (zQ X) (x X)) (Et5 X c (gi idm i) ψ) :=
    fun c i => bd_Et5 hZ c (wt_gi wt_idm i) hψ hψ0
  have bEt : ∀ c i, Bd (E5 (zQ X) (x X)) (Et5 X c (gi (thq X) i) ψ) :=
    fun c i => bd_Et5 hZ c (wt_gi (wt_thq X) i) hψ hψ0
  -- the three kinds of terms
  have jE1 : ∀ c, J5 (zQ X) (x X) (Et5 X c (fun _ => one) ψ) ≤
      (Real.log (x X) / 524) ^ 5 * Uk 5 ψ (∑ i, (c i : ℝ)) := fun c => by
    have := J5_Et5_le hx hZ hZx c hone hψ hψ0
    rwa [sn5_one] at this
  have jEm : ∀ c i, J5 (zQ X) (x X) (Et5 X c (gi idm i) ψ) ≤
      (Real.log (x X) / 524) ^ 5 * Mg idm (Uk 4 ψ) (∑ i, (c i : ℝ)) := fun c i => by
    have := J5_Et5_le hx hZ hZx c (wt_gi wt_idm i) hψ hψ0
    rwa [sn5_gi wt_idm hψ i] at this
  have jEt : ∀ c i, J5 (zQ X) (x X) (Et5 X c (gi (thq X) i) ψ) ≤
      (Real.log (x X) / 524) ^ 5 * (wq X 4 * (524 / Real.log (x X) * (B - A))) := fun c i => by
    have := J5_Et5_le hx hZ hZx c (wt_gi (wt_thq X) i) hψ hψ0
    rw [sn5_gi (wt_thq X) hψ i] at this
    exact this.trans (mul_le_mul_of_nonneg_left (thin_slice hx hA hAB 3 _) hL)
  -- the inner bracket of one tuple
  set inner : (Fin 5 → ℕ) → P5 → ℝ := fun c p => (1 - ∑ i, av c i) * Et5 X c (fun _ => one) ψ p +
    ∑ i, av c i * Et5 X c (gi idm i) ψ p with hinner
  have bInner : ∀ c, Bd (E5 (zQ X) (x X)) (inner c) := fun c =>
    ((bE1 c).const_mul _).add (Bd.sum _ fun i _ => (bEm c i).const_mul _)
  have jInner : ∀ c ∈ Sq 5, J5 (zQ X) (x X) (inner c) ≤ (Real.log (x X) / 524) ^ 5 *
      ((1 - (∑ i, av c i) * (wq X A - ∑ i, (c i : ℝ)) / 5) * Uk 5 ψ (∑ i, (c i : ℝ))) := by
    intro c hc
    have hc44 : ∀ i, 68 ≤ c i := fun i => (Finset.mem_Icc.mp (mem_Sq.mp hc i)).1
    have hs := av_sum_le (by norm_num : 5 ≤ 69) hc44
    have e : J5 (zQ X) (x X) (inner c) = (1 - ∑ i, av c i) *
        J5 (zQ X) (x X) (Et5 X c (fun _ => one) ψ) +
          ∑ i, av c i * J5 (zQ X) (x X) (Et5 X c (gi idm i) ψ) := by
      rw [hinner]
      rw [hlv.add _ _ ((bE1 c).const_mul _) (Bd.sum _ fun i _ => (bEm c i).const_mul _),
        hlv.smul _ _ (bE1 c), hlv.sum _ fun i _ => (bEm c i).const_mul _]
      congr 1
      exact Finset.sum_congr rfl fun i _ => hlv.smul _ _ (bEm c i)
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left (jE1 c) (show 0 ≤ 1 - ∑ i, av c i by linarith [hs.2])
    have h2 : ∑ i, av c i * J5 (zQ X) (x X) (Et5 X c (gi idm i) ψ) ≤
        ∑ i, av c i * ((Real.log (x X) / 524) ^ 5 * Mg idm (Uk 4 ψ) (∑ i, (c i : ℝ))) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (jEm c i) (av_bounds (by norm_num) hc44 i).1
    rw [← Finset.sum_mul] at h2
    have h3 := main_slice hx hA hAB 4 (∑ i, (c i : ℝ)) hs.1
    have h4 := mul_le_mul_of_nonneg_left h3 hL
    have e5 : ((4 : ℕ) : ℝ) + 1 = 5 := by norm_num
    rw [e5] at h4
    calc _ ≤ (1 - ∑ i, av c i) * ((Real.log (x X) / 524) ^ 5 * Uk 5 ψ (∑ i, (c i : ℝ))) +
          (∑ i, av c i) * ((Real.log (x X) / 524) ^ 5 * Mg idm (Uk 4 ψ) (∑ i, (c i : ℝ))) :=
        add_le_add h1 h2
      _ = (Real.log (x X) / 524) ^ 5 * ((1 - ∑ i, av c i) * Uk (4 + 1) ψ (∑ i, (c i : ℝ)) +
          (∑ i, av c i) * Mg idm (Uk 4 ψ) (∑ i, (c i : ℝ))) := by ring
      _ ≤ _ := h4
  -- the main and thin parts of `Q5`
  set mainQ : P5 → ℝ := fun p => ∑ c ∈ Sq 5, Kq τ X c * inner c p with hmainQ
  set thinQ : P5 → ℝ := fun p => 256 / Real.log (zQ X) ^ 5 *
    ∑ c ∈ Sq 5, ∑ i, Et5 X c (gi (thq X) i) ψ p with hthinQ
  have bMain : Bd (E5 (zQ X) (x X)) mainQ := Bd.sum _ fun c _ => (bInner c).const_mul _
  have bThin0 : Bd (E5 (zQ X) (x X)) (fun p => ∑ c ∈ Sq 5, ∑ i, Et5 X c (gi (thq X) i) ψ p) :=
    Bd.sum _ fun c _ => Bd.sum _ fun i _ => bEt c i
  have bThin : Bd (E5 (zQ X) (x X)) thinQ := bThin0.const_mul _
  have jMain : J5 (zQ X) (x X) mainQ ≤ ∑ c ∈ Sq 5, Kq τ X c * ((Real.log (x X) / 524) ^ 5 *
      ((1 - (∑ i, av c i) * (wq X A - ∑ i, (c i : ℝ)) / 5) * Uk 5 ψ (∑ i, (c i : ℝ)))) := by
    rw [hmainQ, hlv.sum _ fun c _ => (bInner c).const_mul _]
    refine Finset.sum_le_sum fun c hc => ?_
    rw [hlv.smul _ _ (bInner c)]
    exact mul_le_mul_of_nonneg_left (jInner c hc) (Kq_nonneg τ hx c)
  have jThin : J5 (zQ X) (x X) thinQ ≤ 256 / Real.log (zQ X) ^ 5 * (457 ^ 5 * 5 *
      ((Real.log (x X) / 524) ^ 5 * (wq X 4 * (524 / Real.log (x X) * (B - A))))) := by
    rw [hthinQ, hlv.smul _ _ bThin0]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hlv.sum _ fun c _ => Bd.sum _ fun i _ => bEt c i]
    calc ∑ c ∈ Sq 5, J5 (zQ X) (x X) (fun p => ∑ i, Et5 X c (gi (thq X) i) ψ p)
        = ∑ c ∈ Sq 5, ∑ i, J5 (zQ X) (x X) (Et5 X c (gi (thq X) i) ψ) :=
          Finset.sum_congr rfl fun c _ => hlv.sum _ fun i _ => bEt c i
      _ ≤ ∑ _c ∈ Sq 5, ∑ _i : Fin 5, (Real.log (x X) / 524) ^ 5 *
            (wq X 4 * (524 / Real.log (x X) * (B - A))) :=
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun i _ => jEt c i
      _ = _ := by
          rw [Finset.sum_const, Finset.sum_const, card_Sq, Finset.card_univ, Fintype.card_fin]
          simp only [nsmul_eq_mul]
          push_cast
          ring
  -- the window
  have hstep : J5 (zQ X) (x X) (F5q τ X B) ≤
      J5 (zQ X) (x X) (fun p => F5q τ X A p + (mainQ p + thinQ p)) :=
    hlv.mono _ _ (bd_F5q τ hx hZ hlog B) ((bd_F5q τ hx hZ hlog A).add (bMain.add bThin))
      fun p hp => pt5 τ hx hZ hlog hA hAB hp
  rw [hlv.add _ _ (bd_F5q τ hx hZ hlog A) (bMain.add bThin), hlv.add _ _ bMain bThin] at hstep
  rw [cont5_eq, cont5_eq]
  linarith

end Ds3Am

end

end Goldbach
