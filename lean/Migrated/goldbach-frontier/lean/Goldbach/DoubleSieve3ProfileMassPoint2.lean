import Goldbach.DoubleSieve3ProfileMassInt5

/-! # Double sieve 3 · A2m: two-fold cell terms and the pointwise bound for two factors

The two-factor copies of `Et5`, `J5_Et5_le`, `pt5`: `Et2`, `J2_Et2_le`, `pt2`. -/

namespace Goldbach

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace Ds3Am

open DsA1

/-- The two-fold cell term. -/
def Et2 (X : ℕ) (c : Fin 2 → ℕ) (g : Fin 2 → ℝ → ℝ) (ψ : ℝ → ℝ) (p : P2) : ℝ :=
  cq X (c 0) p.1.2 / p.1.2 * (g 0 (wq X p.1.2 - (c 0 : ℕ)) *
  (cq X (c 1) p.2 / p.2 * (g 1 (wq X p.2 - (c 1 : ℕ)) *
    ψ (0 + wq X p.1.2 + wq X p.2))))

lemma J2_Et2 (X : ℕ) (c : Fin 2 → ℕ) (g : Fin 2 → ℝ → ℝ) (ψ : ℝ → ℝ) :
    J2 (zQ X) (x X) (Et2 X c g ψ) = Tn X [(c 0, g 0), (c 1, g 1)] ψ 0 := by
  rw [J2_eq]
  simp only [Et2, Tn, intervalIntegral.integral_const_mul]

lemma et2_bounds {X : ℕ} (hZ : 2 ≤ zQ X) (c : Fin 2 → ℕ) {g : Fin 2 → ℝ → ℝ}
    (hg : ∀ j, Wt (g j)) {ψ : ℝ → ℝ} {C : ℝ} (hψ : ∀ v, 0 ≤ ψ v ∧ ψ v ≤ C) {p : P2}
    (hp : p ∈ E2 (zQ X) (x X)) : 0 ≤ Et2 X c g ψ p ∧ Et2 X c g ψ p ≤ C := by
  obtain ⟨h1, h2⟩ := mem_E2.mp hp
  unfold Et2
  exact fstep (cq_div_bounds X _ (by linarith [h1.1])) ((hg 0).2 _)
    (fstep (cq_div_bounds X _ (by linarith [h2.1])) ((hg 1).2 _) (hψ _))

lemma measurable_Et2 (X : ℕ) (c : Fin 2 → ℕ) {g : Fin 2 → ℝ → ℝ} (hg : ∀ j, Wt (g j))
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) : Measurable (Et2 X c g ψ) := by
  have m1 : Measurable (fun p : P2 => p.1.2) := measurable_fst.snd
  have m2 : Measurable (fun p : P2 => p.2) := measurable_snd
  have hw := measurable_wq X
  have f : ∀ (j : Fin 2) {m : P2 → ℝ}, Measurable m → ∀ {r : P2 → ℝ}, Measurable r →
      Measurable fun p => cq X (c j) (m p) / m p * (g j (wq X (m p) - (c j : ℕ)) * r p) :=
    fun j m hm r hr => (((measurable_cq X (c j)).comp hm).div hm).mul
      (((hg j).1.comp ((hw.comp hm).sub measurable_const)).mul hr)
  unfold Et2
  exact f 0 m1 (f 1 m2 (hψ.comp ((measurable_const.add (hw.comp m1)).add (hw.comp m2))))

lemma bd_Et2 {X : ℕ} (hZ : 2 ≤ zQ X) (c : Fin 2 → ℕ) {g : Fin 2 → ℝ → ℝ} (hg : ∀ j, Wt (g j))
    {ψ : ℝ → ℝ} (hψ : Bdm ψ) (h0 : ∀ v, 0 ≤ ψ v) : Bd (E2 (zQ X) (x X)) (Et2 X c g ψ) := by
  obtain ⟨hm, C, hC⟩ := hψ
  refine ⟨measurable_Et2 X c hg hm, C, fun p hp => ?_⟩
  have := et2_bounds hZ c hg (ψ := ψ) (C := C)
    (fun v => ⟨h0 v, (le_abs_self _).trans (hC v)⟩) hp
  rw [abs_of_nonneg this.1]
  exact this.2

/-- Two substitutions. -/
lemma J2_Et2_le {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zQ X) (hZx : zQ X ≤ x X) (c : Fin 2 → ℕ)
    {g : Fin 2 → ℝ → ℝ} (hg : ∀ j, Wt (g j)) {ψ : ℝ → ℝ} (hψ : Bdm ψ) (h0 : ∀ v, 0 ≤ ψ v) :
    J2 (zQ X) (x X) (Et2 X c g ψ) ≤ (Real.log (x X) / 524) ^ 2 *
      Sn [g 0, g 1] ψ (∑ i, (c i : ℝ)) := by
  rw [J2_Et2]
  have h := (tn_le hx hZ hZx hψ h0 [(c 0, g 0), (c 1, g 1)]
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact hg _)).2 0
  refine h.2.trans (le_of_eq ?_)
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Fin.sum_univ_two]
  norm_num

lemma sn2_gi {g ψ : ℝ → ℝ} (hg : Wt g) (hψ : Bdm ψ) (i : Fin 2) :
    Sn [gi g i 0, gi g i 1] ψ = Mg g (Uk 1 ψ) := by
  fin_cases i
  · exact sn_special hg hψ 1 0
  · exact sn_special hg hψ 0 1

lemma sn2_one (ψ : ℝ → ℝ) : Sn [one, one] ψ = Uk 2 ψ := sn_replicate ψ 2

/-- The integrand of `ds3Cont2`. -/
def F2q (τ : DSTable) (X : ℕ) (y : ℝ) (p : P2) : ℝ :=
  if p.1.2 * p.2 ≤ y then
    ds3Psi τ X 2 [p.1.2, p.2] / (Real.log p.1.2 * Real.log p.2)
  else 0

lemma cont2_eq (τ : DSTable) (X : ℕ) (y : ℝ) :
    ds3Cont2 τ X y = J2 (zQ X) (x X) (F2q τ X y) := rfl

lemma ds3Psi_two (τ : DSTable) (X : ℕ) (a b : ℝ) :
    ds3Psi τ X 2 [a, b] =
      (ds3RNum τ 2 [ds3CellX X a, ds3CellX X b] : ℝ) / 100000000 +
        256 * (thb X a + thb X b) := by
  unfold ds3Psi ds3RMax thb
  simp only [List.map_cons, List.map_nil, List.countP_cons, List.countP_nil]
  congr 1
  push_cast
  split_ifs <;> simp_all

lemma et2_at {X : ℕ} (hx : 1 < x X) {A B : ℝ} (hA : 0 < A) {u : Unit} {t1 t2 : ℝ}
    (p1 : 0 < t1) (p2 : 0 < t2) (hPA : A < t1 * t2) (hPB : t1 * t2 ≤ B) {c : Fin 2 → ℕ}
    (e0 : c 0 = ds3CellX X t1) (e1 : c 1 = ds3CellX X t2) (g : Fin 2 → ℝ → ℝ) :
    Et2 X c g (psiW X A B) ((u, t1), t2) =
      g 0 (wq X t1 - (c 0 : ℕ)) * g 1 (wq X t2 - (c 1 : ℕ)) := by
  have hP : 0 < t1 * t2 := by positivity
  have hw : 0 + wq X t1 + wq X t2 = wq X (t1 * t2) := by
    rw [wq_mul p1 p2]; ring
  have hψ : psiW X A B (0 + wq X t1 + wq X t2) = t1 * t2 := by
    rw [hw]
    unfold psiW
    rw [if_pos ⟨wq_lt hx hA hPA, wq_mono hx hP hPB⟩, Ex_wq hx hP]
  have q : ∀ (c' : ℕ) (t : ℝ), c' = ds3CellX X t → cq X c' t = 1 := fun c' t h => by
    unfold cq; rw [if_pos h.symm]
  unfold Et2
  dsimp only
  rw [hψ, q _ _ e0, q _ _ e1]
  field_simp

lemma main_alg2 {R ℓ : ℝ} {c0 c1 : ℕ} {s0 s1 l0 l1 : ℝ} (hR : 0 ≤ R) (hℓ : 0 < ℓ)
    (h0 : 68 ≤ c0) (h1 : 68 ≤ c1) (hs0 : 0 ≤ s0 ∧ s0 ≤ 1) (hs1 : 0 ≤ s1 ∧ s1 ≤ 1)
    (k0 : 1 / l0 = 524 / ℓ * (1 / ((c0 : ℝ) + s0))) (k1 : 1 / l1 = 524 / ℓ * (1 / ((c1 : ℝ) + s1))) :
    R / (l0 * l1) ≤ R * (524 / ℓ) ^ 2 / ((c0 : ℝ) * c1) *
      (1 - (yv c0 * (1 - (yv c0 + yv c1 - yv c0) / 2) * s0 +
        yv c1 * (1 - (yv c0 + yv c1 - yv c1) / 2) * s1)) := by
  have hch := chord2 h0 h1 hs0 hs1
  have e : R / (l0 * l1) = R * (524 / ℓ) ^ 2 *
      (1 / ((c0 : ℝ) + s0) * (1 / ((c1 : ℝ) + s1))) := by
    calc R / (l0 * l1) = R * (1 / l0 * (1 / l1)) := by ring
      _ = _ := by rw [k0, k1]; ring
  rw [e]
  have hK : 0 ≤ R * (524 / ℓ) ^ 2 := by positivity
  calc _ ≤ R * (524 / ℓ) ^ 2 * (1 / ((c0 : ℝ) * c1) * _) := mul_le_mul_of_nonneg_left hch hK
    _ = _ := by ring

lemma thin_alg2 {θ θ' L D : ℝ} (h0 : 0 ≤ θ) (hθ : θ ≤ θ') (hL : 0 < L) (hD : L ^ 2 ≤ D) :
    256 * θ / D ≤ 256 / L ^ 2 * θ' := by
  have hL2 : 0 < L ^ 2 := pow_pos hL 2
  calc 256 * θ / D ≤ 256 * θ / L ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) hL2 hD
    _ = 256 / L ^ 2 * θ := by ring
    _ ≤ 256 / L ^ 2 * θ' := mul_le_mul_of_nonneg_left hθ (by positivity)

lemma ofFn2 {α : Type*} (a b : α) : List.ofFn ![a, b] = [a, b] := by
  simp [List.ofFn_succ]

/-- The upper bound for the window difference of the integrand. -/
def Q2 (τ : DSTable) (X : ℕ) (A B : ℝ) (p : P2) : ℝ :=
  (∑ c ∈ Sq 2, Kq τ X c * ((1 - ∑ i, av c i) * Et2 X c (fun _ => one) (psiW X A B) p +
      ∑ i, av c i * Et2 X c (gi idm i) (psiW X A B) p)) +
    256 / Real.log (zQ X) ^ 2 * ∑ c ∈ Sq 2, ∑ i, Et2 X c (gi (thq X) i) (psiW X A B) p

/-- The pointwise bound. -/
theorem pt2 (τ : DSTable) {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zQ X)
    (hlog : 17 / 131 * Real.log (x X) ≤ Real.log (zQ X)) {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    {p : P2} (hp : p ∈ E2 (zQ X) (x X)) : F2q τ X B p ≤ F2q τ X A p + Q2 τ X A B p := by
  obtain ⟨⟨u, t1⟩, t2⟩ := p
  obtain ⟨m1, m2⟩ := mem_E2.mp hp
  dsimp only at m1 m2
  have hB : 0 < B := hA.trans_le hAB
  have hl := Real.log_pos hx
  have hlz : 0 < Real.log (zQ X) := Real.log_pos (by linarith)
  have hψb : ∀ v, 0 ≤ psiW X A B v ∧ psiW X A B v ≤ B :=
    fun v => ⟨psiW_nonneg X A B v, psiW_le hx hB v⟩
  have hE0 : ∀ (c : Fin 2 → ℕ) (g : Fin 2 → ℝ → ℝ), (∀ j, Wt (g j)) →
      0 ≤ Et2 X c g (psiW X A B) ((u, t1), t2) := fun c g hg => (et2_bounds hZ c hg hψb hp).1
  have hone : ∀ j : Fin 2, Wt ((fun _ => one : Fin 2 → ℝ → ℝ) j) := fun _ => wt_one
  have hmain0 : ∀ c ∈ Sq 2, 0 ≤ Kq τ X c * ((1 - ∑ i, av c i) *
      Et2 X c (fun _ => one) (psiW X A B) ((u, t1), t2) +
        ∑ i, av c i * Et2 X c (gi idm i) (psiW X A B) ((u, t1), t2)) := by
    intro c hc
    have hc44 : ∀ i, 68 ≤ c i := fun i => (Finset.mem_Icc.mp (mem_Sq.mp hc i)).1
    have hs := av_sum_le (by norm_num : 2 ≤ 69) hc44
    exact mul_nonneg (Kq_nonneg τ hx c) (add_nonneg (mul_nonneg (by linarith [hs.2])
      (hE0 c _ hone)) (Finset.sum_nonneg fun i _ => mul_nonneg
        (av_bounds (by norm_num) hc44 i).1 (hE0 c _ (wt_gi wt_idm i))))
  have hthin0 : ∀ c ∈ Sq 2, 0 ≤ ∑ i, Et2 X c (gi (thq X) i) (psiW X A B) ((u, t1), t2) :=
    fun c _ => Finset.sum_nonneg fun i _ => hE0 c _ (wt_gi (wt_thq X) i)
  have hQ0 : 0 ≤ Q2 τ X A B ((u, t1), t2) :=
    add_nonneg (Finset.sum_nonneg hmain0)
      (mul_nonneg (by positivity) (Finset.sum_nonneg hthin0))
  unfold F2q
  dsimp only
  by_cases hPA' : t1 * t2 ≤ A
  · rw [if_pos (hPA'.trans hAB), if_pos hPA']; linarith
  rw [if_neg hPA', zero_add]
  by_cases hPB : t1 * t2 ≤ B
  swap
  · rw [if_neg hPB]; exact hQ0
  rw [if_pos hPB]
  have hPA := not_le.mp hPA'
  obtain ⟨a1, b1, k1, g1⟩ := coord hx hZ hlog m1
  obtain ⟨a2, b2, k2, g2⟩ := coord hx hZ hlog m2
  have p1 : 0 < t1 := by linarith [m1.1]
  have p2 : 0 < t2 := by linarith [m2.1]
  set cs : Fin 2 → ℕ := ![ds3CellX X t1, ds3CellX X t2] with hcs
  have hcsS : cs ∈ Sq 2 := mem_Sq.mpr fun i => by fin_cases i <;> assumption
  have hat := fun g : Fin 2 → ℝ → ℝ => et2_at hx hA (u := u) p1 p2 hPA hPB (c := cs) rfl rfl g
  have hone' : Et2 X cs (fun _ => one) (psiW X A B) ((u, t1), t2) = 1 := by
    rw [hat]; simp [one]
  have hgi : ∀ g : ℝ → ℝ,
      Et2 X cs (gi g 0) (psiW X A B) ((u, t1), t2) = g (wq X t1 - (ds3CellX X t1 : ℝ)) ∧
      Et2 X cs (gi g 1) (psiW X A B) ((u, t1), t2) = g (wq X t2 - (ds3CellX X t2 : ℝ)) := by
    intro g
    refine ⟨?_, ?_⟩ <;> · rw [hat]; simp [gi, one, cs]
  have hQ1 : Kq τ X cs * ((1 - ∑ i, av cs i) * Et2 X cs (fun _ => one) (psiW X A B)
      ((u, t1), t2) + ∑ i, av cs i * Et2 X cs (gi idm i) (psiW X A B) ((u, t1), t2)) +
      256 / Real.log (zQ X) ^ 2 * ∑ i, Et2 X cs (gi (thq X) i) (psiW X A B) ((u, t1), t2) ≤
        Q2 τ X A B ((u, t1), t2) := by
    unfold Q2
    exact add_le_add (Finset.single_le_sum hmain0 hcsS)
      (mul_le_mul_of_nonneg_left (Finset.single_le_sum hthin0 hcsS) (by positivity))
  refine le_trans ?_ hQ1
  simp only [Fin.sum_univ_two]
  rw [hone', (hgi idm).1, (hgi idm).2, (hgi (thq X)).1, (hgi (thq X)).2, idm_eq b1.1 b1.2,
    idm_eq b2.1 b2.2, ds3Psi_two, add_div]
  have c1 := (Finset.mem_Icc.mp a1).1
  have c2 := (Finset.mem_Icc.mp a2).1
  refine add_le_add ?_ ?_
  · have hR := rnum_div_nonneg τ 2 [ds3CellX X t1, ds3CellX X t2]
    have hm := main_alg2 hR hl c1 c2 b1 b2 k1 k2
    refine hm.trans (le_of_eq ?_)
    have hK : Kq τ X cs = (ds3RNum τ 2 [ds3CellX X t1, ds3CellX X t2] : ℝ) / 100000000 *
        (524 / Real.log (x X)) ^ 2 / ((ds3CellX X t1 : ℝ) * ds3CellX X t2) := by
      unfold Kq
      rw [Fin.prod_univ_two, ofFn2]
      rfl
    have hav0 : av cs 0 = yv (ds3CellX X t1) * (1 - (yv (ds3CellX X t1) +
        yv (ds3CellX X t2) - yv (ds3CellX X t1)) / 2) := by
      unfold av
      rw [Fin.sum_univ_two]
      rfl
    have hav1 : av cs 1 = yv (ds3CellX X t2) * (1 - (yv (ds3CellX X t1) +
        yv (ds3CellX X t2) - yv (ds3CellX X t2)) / 2) := by
      unfold av
      rw [Fin.sum_univ_two]
      rfl
    rw [hK, hav0, hav1]
    ring
  · have hD : Real.log (zQ X) ^ 2 ≤ Real.log t1 * Real.log t2 := by
      calc Real.log (zQ X) ^ 2 = Real.log (zQ X) * Real.log (zQ X) := by ring
        _ ≤ _ := mul_le_mul g1 g2 hlz.le (hlz.le.trans g1)
    have q1 := thb_le_thq hx (show 1 ≤ t1 by linarith [m1.1])
    have q2 := thb_le_thq hx (show 1 ≤ t2 by linarith [m2.1])
    have n1 := thb_nonneg X t1; have n2 := thb_nonneg X t2
    exact thin_alg2 (by linarith) (by linarith) hlz hD

end Ds3Am

end

end Goldbach
