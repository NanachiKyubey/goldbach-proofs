import Goldbach.DoubleSieve4ProfileMassPoint2
import Goldbach.DoubleSieve4ProfileMassFive

/-! # Double sieve 4 · A2m: `ds4_rho_mass2` (Lemma R5, two factors; `IH₂(1) = 1`) -/

namespace Goldbach

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace Ds4Am

open DsA1

lemma measurable_psi2 (τ : DSTable) (X : ℕ) : Measurable (fun p : P2 =>
    ds4Psi τ X 2 [p.1.2, p.2]) := by
  have m1 : Measurable (fun p : P2 => p.1.2) := measurable_fst.snd
  have m2 : Measurable (fun p : P2 => p.2) := measurable_snd
  have hc := measurable_cellQ X
  have ht := measurable_thb X
  simp only [ds4Psi_two]
  have hcells : Measurable (fun p : P2 => (ds4CellX X p.1.2, ds4CellX X p.2)) :=
    (hc.comp m1).prodMk (hc.comp m2)
  have hR : Measurable (fun c : ℕ × ℕ => (ds4RNum τ 2 [c.1, c.2] : ℝ) / 100000000) :=
    Measurable.of_discrete
  exact (hR.comp hcells).add (measurable_const.mul ((ht.comp m1).add (ht.comp m2)))

lemma measurable_F2q (τ : DSTable) (X : ℕ) (y : ℝ) : Measurable (F2q τ X y) := by
  have m1 : Measurable (fun p : P2 => p.1.2) := measurable_fst.snd
  have m2 : Measurable (fun p : P2 => p.2) := measurable_snd
  have hl := Real.measurable_log
  unfold F2q
  refine Measurable.ite ?_ ((measurable_psi2 τ X).div ?_) measurable_const
  · exact measurableSet_le (m1.mul m2) measurable_const
  · exact (hl.comp m1).mul (hl.comp m2)

lemma F2q_bounds (τ : DSTable) {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zQ X)
    (hlog : 83 / 641 * Real.log (x X) ≤ Real.log (zQ X)) (y : ℝ) {p : P2}
    (hp : p ∈ E2 (zQ X) (x X)) :
    0 ≤ F2q τ X y p ∧ F2q τ X y p ≤ (Rs τ 2 + 512) / Real.log (zQ X) ^ 2 := by
  obtain ⟨⟨u, t1⟩, t2⟩ := p
  obtain ⟨m1, m2⟩ := mem_E2.mp hp
  dsimp only at m1 m2
  have hlz : 0 < Real.log (zQ X) := Real.log_pos (by linarith)
  have hL2 : 0 < Real.log (zQ X) ^ 2 := pow_pos hlz 2
  have hRs := Rs_nonneg τ 2
  obtain ⟨a1, -, -, g1⟩ := coord hx hZ hlog m1
  obtain ⟨a2, -, -, g2⟩ := coord hx hZ hlog m2
  have hD : Real.log (zQ X) ^ 2 ≤ Real.log t1 * Real.log t2 := by
    calc Real.log (zQ X) ^ 2 = Real.log (zQ X) * Real.log (zQ X) := by ring
      _ ≤ _ := mul_le_mul g1 g2 hlz.le (hlz.le.trans g1)
  unfold F2q
  dsimp only
  split_ifs
  swap
  · exact ⟨le_rfl, by positivity⟩
  set cs : Fin 2 → ℕ := ![ds4CellX X t1, ds4CellX X t2] with hcs
  have hcsS : cs ∈ Sq 2 := mem_Sq.mpr fun i => by fin_cases i <;> assumption
  have hR : (ds4RNum τ 2 [ds4CellX X t1, ds4CellX X t2] : ℝ) / 100000000 ≤ Rs τ 2 := by
    have h := Finset.single_le_sum
      (f := fun c : Fin 2 → ℕ => (ds4RNum τ 2 (List.ofFn c) : ℝ) / 100000000)
      (fun c _ => rnum_div_nonneg τ 2 _) hcsS
    rw [← ofFn2]
    exact h
  have hR0 := rnum_div_nonneg τ 2 [ds4CellX X t1, ds4CellX X t2]
  have n1 := thb_nonneg X t1; have n2 := thb_nonneg X t2
  have o1 := thb_le_one X t1; have o2 := thb_le_one X t2
  rw [ds4Psi_two]
  have hDpos := hL2.trans_le hD
  constructor
  · exact div_nonneg (by linarith) hDpos.le
  · calc _ ≤ (Rs τ 2 + 512) / (Real.log t1 * Real.log t2) :=
          div_le_div_of_nonneg_right (by linarith) hDpos.le
      _ ≤ _ := div_le_div_of_nonneg_left (by linarith) hL2 hD

lemma bd_F2q (τ : DSTable) {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zQ X)
    (hlog : 83 / 641 * Real.log (x X) ≤ Real.log (zQ X)) (y : ℝ) :
    Bd (E2 (zQ X) (x X)) (F2q τ X y) :=
  ⟨measurable_F2q τ X y, (Rs τ 2 + 512) / Real.log (zQ X) ^ 2, fun p hp => by
    have := F2q_bounds τ hx hZ hlog y hp
    rw [abs_of_nonneg this.1]; exact this.2⟩

lemma cont2_mono (τ : DSTable) {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zQ X) (hZx : zQ X ≤ x X)
    (hlog : 83 / 641 * Real.log (x X) ≤ Real.log (zQ X)) {y y' : ℝ} (hy : y ≤ y') :
    ds4Cont2 τ X y ≤ ds4Cont2 τ X y' := by
  rw [cont2_eq, cont2_eq]
  refine (lvl2 hZx).mono _ _ (bd_F2q τ hx hZ hlog y) (bd_F2q τ hx hZ hlog y') fun p hp => ?_
  have h' := (F2q_bounds τ hx hZ hlog y' hp).1
  unfold F2q at h' ⊢
  by_cases h : p.1.2 * p.2 ≤ y
  · rw [if_pos h, if_pos (h.trans hy)]
  · rw [if_neg h]; exact h'

/-- The window of `ds4Cont2` against the slice quantities. -/
theorem int2 (τ : DSTable) {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zQ X) (hZx : zQ X ≤ x X)
    (hlog : 83 / 641 * Real.log (x X) ≤ Real.log (zQ X)) {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    ds4Cont2 τ X B - ds4Cont2 τ X A ≤
      (∑ c ∈ Sq 2, Kq τ X c * ((Real.log (x X) / 641) ^ 2 *
        ((1 - (∑ i, av c i) * (wq X A - ∑ i, (c i : ℝ)) / 2) *
          Uk 2 (psiW X A B) (∑ i, (c i : ℝ))))) +
      256 / Real.log (zQ X) ^ 2 * (559 ^ 2 * 2 * ((Real.log (x X) / 641) ^ 2 *
        (wq X 4 * (641 / Real.log (x X) * (B - A))))) := by
  have hB : 0 < B := hA.trans_le hAB
  have hl := Real.log_pos hx
  have hlz : 0 < Real.log (zQ X) := Real.log_pos (by linarith)
  have hL : 0 ≤ (Real.log (x X) / 641) ^ 2 := by positivity
  have hlv := lvl2 hZx
  have hψ := bdm_psiW (X := X) (A := A) hx hB
  have hψ0 := psiW_nonneg X A B
  set ψ := psiW X A B with hψdef
  have hone : ∀ j : Fin 2, Wt ((fun _ => one : Fin 2 → ℝ → ℝ) j) := fun _ => wt_one
  have bE1 : ∀ c, Bd (E2 (zQ X) (x X)) (Et2 X c (fun _ => one) ψ) :=
    fun c => bd_Et2 hZ c hone hψ hψ0
  have bEm : ∀ c i, Bd (E2 (zQ X) (x X)) (Et2 X c (gi idm i) ψ) :=
    fun c i => bd_Et2 hZ c (wt_gi wt_idm i) hψ hψ0
  have bEt : ∀ c i, Bd (E2 (zQ X) (x X)) (Et2 X c (gi (thq X) i) ψ) :=
    fun c i => bd_Et2 hZ c (wt_gi (wt_thq X) i) hψ hψ0
  have jE1 : ∀ c, J2 (zQ X) (x X) (Et2 X c (fun _ => one) ψ) ≤
      (Real.log (x X) / 641) ^ 2 * Uk 2 ψ (∑ i, (c i : ℝ)) := fun c => by
    have := J2_Et2_le hx hZ hZx c hone hψ hψ0
    rwa [sn2_one] at this
  have jEm : ∀ c i, J2 (zQ X) (x X) (Et2 X c (gi idm i) ψ) ≤
      (Real.log (x X) / 641) ^ 2 * Mg idm (Uk 1 ψ) (∑ i, (c i : ℝ)) := fun c i => by
    have := J2_Et2_le hx hZ hZx c (wt_gi wt_idm i) hψ hψ0
    rwa [sn2_gi wt_idm hψ i] at this
  have jEt : ∀ c i, J2 (zQ X) (x X) (Et2 X c (gi (thq X) i) ψ) ≤
      (Real.log (x X) / 641) ^ 2 * (wq X 4 * (641 / Real.log (x X) * (B - A))) := fun c i => by
    have := J2_Et2_le hx hZ hZx c (wt_gi (wt_thq X) i) hψ hψ0
    rw [sn2_gi (wt_thq X) hψ i] at this
    exact this.trans (mul_le_mul_of_nonneg_left (thin_slice hx hA hAB 0 _) hL)
  set inner : (Fin 2 → ℕ) → P2 → ℝ := fun c p => (1 - ∑ i, av c i) * Et2 X c (fun _ => one) ψ p +
    ∑ i, av c i * Et2 X c (gi idm i) ψ p with hinner
  have bInner : ∀ c, Bd (E2 (zQ X) (x X)) (inner c) := fun c =>
    ((bE1 c).const_mul _).add (Bd.sum _ fun i _ => (bEm c i).const_mul _)
  have jInner : ∀ c ∈ Sq 2, J2 (zQ X) (x X) (inner c) ≤ (Real.log (x X) / 641) ^ 2 *
      ((1 - (∑ i, av c i) * (wq X A - ∑ i, (c i : ℝ)) / 2) * Uk 2 ψ (∑ i, (c i : ℝ))) := by
    intro c hc
    have hc44 : ∀ i, 83 ≤ c i := fun i => (Finset.mem_Icc.mp (mem_Sq.mp hc i)).1
    have hs := av_sum_le (by norm_num : 2 ≤ 84) hc44
    have e : J2 (zQ X) (x X) (inner c) = (1 - ∑ i, av c i) *
        J2 (zQ X) (x X) (Et2 X c (fun _ => one) ψ) +
          ∑ i, av c i * J2 (zQ X) (x X) (Et2 X c (gi idm i) ψ) := by
      rw [hinner]
      rw [hlv.add _ _ ((bE1 c).const_mul _) (Bd.sum _ fun i _ => (bEm c i).const_mul _),
        hlv.smul _ _ (bE1 c), hlv.sum _ fun i _ => (bEm c i).const_mul _]
      congr 1
      exact Finset.sum_congr rfl fun i _ => hlv.smul _ _ (bEm c i)
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left (jE1 c) (show 0 ≤ 1 - ∑ i, av c i by linarith [hs.2])
    have h2 : ∑ i, av c i * J2 (zQ X) (x X) (Et2 X c (gi idm i) ψ) ≤
        ∑ i, av c i * ((Real.log (x X) / 641) ^ 2 * Mg idm (Uk 1 ψ) (∑ i, (c i : ℝ))) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (jEm c i) (av_bounds (by norm_num) hc44 i).1
    rw [← Finset.sum_mul] at h2
    have h3 := main_slice hx hA hAB 1 (∑ i, (c i : ℝ)) hs.1
    have h4 := mul_le_mul_of_nonneg_left h3 hL
    have e5 : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
    rw [e5] at h4
    calc _ ≤ (1 - ∑ i, av c i) * ((Real.log (x X) / 641) ^ 2 * Uk 2 ψ (∑ i, (c i : ℝ))) +
          (∑ i, av c i) * ((Real.log (x X) / 641) ^ 2 * Mg idm (Uk 1 ψ) (∑ i, (c i : ℝ))) :=
        add_le_add h1 h2
      _ = (Real.log (x X) / 641) ^ 2 * ((1 - ∑ i, av c i) * Uk (1 + 1) ψ (∑ i, (c i : ℝ)) +
          (∑ i, av c i) * Mg idm (Uk 1 ψ) (∑ i, (c i : ℝ))) := by ring
      _ ≤ _ := h4
  set mainQ : P2 → ℝ := fun p => ∑ c ∈ Sq 2, Kq τ X c * inner c p with hmainQ
  set thinQ : P2 → ℝ := fun p => 256 / Real.log (zQ X) ^ 2 *
    ∑ c ∈ Sq 2, ∑ i, Et2 X c (gi (thq X) i) ψ p with hthinQ
  have bMain : Bd (E2 (zQ X) (x X)) mainQ := Bd.sum _ fun c _ => (bInner c).const_mul _
  have bThin0 : Bd (E2 (zQ X) (x X)) (fun p => ∑ c ∈ Sq 2, ∑ i, Et2 X c (gi (thq X) i) ψ p) :=
    Bd.sum _ fun c _ => Bd.sum _ fun i _ => bEt c i
  have bThin : Bd (E2 (zQ X) (x X)) thinQ := bThin0.const_mul _
  have jMain : J2 (zQ X) (x X) mainQ ≤ ∑ c ∈ Sq 2, Kq τ X c * ((Real.log (x X) / 641) ^ 2 *
      ((1 - (∑ i, av c i) * (wq X A - ∑ i, (c i : ℝ)) / 2) * Uk 2 ψ (∑ i, (c i : ℝ)))) := by
    rw [hmainQ, hlv.sum _ fun c _ => (bInner c).const_mul _]
    refine Finset.sum_le_sum fun c hc => ?_
    rw [hlv.smul _ _ (bInner c)]
    exact mul_le_mul_of_nonneg_left (jInner c hc) (Kq_nonneg τ hx c)
  have jThin : J2 (zQ X) (x X) thinQ ≤ 256 / Real.log (zQ X) ^ 2 * (559 ^ 2 * 2 *
      ((Real.log (x X) / 641) ^ 2 * (wq X 4 * (641 / Real.log (x X) * (B - A))))) := by
    rw [hthinQ, hlv.smul _ _ bThin0]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hlv.sum _ fun c _ => Bd.sum _ fun i _ => bEt c i]
    calc ∑ c ∈ Sq 2, J2 (zQ X) (x X) (fun p => ∑ i, Et2 X c (gi (thq X) i) ψ p)
        = ∑ c ∈ Sq 2, ∑ i, J2 (zQ X) (x X) (Et2 X c (gi (thq X) i) ψ) :=
          Finset.sum_congr rfl fun c _ => hlv.sum _ fun i _ => bEt c i
      _ ≤ ∑ _c ∈ Sq 2, ∑ _i : Fin 2, (Real.log (x X) / 641) ^ 2 *
            (wq X 4 * (641 / Real.log (x X) * (B - A))) :=
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun i _ => jEt c i
      _ = _ := by
          rw [Finset.sum_const, Finset.sum_const, card_Sq, Finset.card_univ, Fintype.card_fin]
          simp only [nsmul_eq_mul]
          push_cast
          ring
  have hstep : J2 (zQ X) (x X) (F2q τ X B) ≤
      J2 (zQ X) (x X) (fun p => F2q τ X A p + (mainQ p + thinQ p)) :=
    hlv.mono _ _ (bd_F2q τ hx hZ hlog B) ((bd_F2q τ hx hZ hlog A).add (bMain.add bThin))
      fun p hp => pt2 τ hx hZ hlog hA hAB hp
  rw [hlv.add _ _ (bd_F2q τ hx hZ hlog A) (bMain.add bThin), hlv.add _ _ bMain bThin] at hstep
  rw [cont2_eq, cont2_eq]
  linarith

end Ds4Am

end

end Goldbach
