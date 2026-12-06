import Goldbach.DoubleSieve3ProfileMassTerm5

/-! # Double sieve 3 · A2m: the pointwise bound for five factors

On `[Z, x]^5`: `F5q B ≤ F5q A + Q5` (`pt5`), where `F5q y` is the integrand of `ds3Cont5 · · y` and
`Q5` is the sum over ordered cell tuples of the cell terms with the chord–Bonferroni weight
`(1 - Σ aᵢ) + Σ aᵢ (1 - sᵢ)` (exact `1/log tᵢ = 524/(log x (cᵢ + sᵢ))`), plus the thin terms. -/

namespace Goldbach

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace Ds3Am

open DsA1

lemma wq_lt {X : ℕ} (hx : 1 < x X) {a b : ℝ} (ha : 0 < a) (hab : a < b) : wq X a < wq X b := by
  have hl : 0 < Real.log (x X) := Real.log_pos hx
  unfold wq
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (Real.log_lt_log ha hab) (by norm_num)) hl

/-- The integrand of `ds3Cont5`. -/
def F5q (τ : DSTable) (X : ℕ) (y : ℝ) (p : P5) : ℝ :=
  if p.1.1.1.1.2 * p.1.1.1.2 * p.1.1.2 * p.1.2 * p.2 ≤ y then
    ds3Psi τ X 5 [p.1.1.1.1.2, p.1.1.1.2, p.1.1.2, p.1.2, p.2] /
      (Real.log p.1.1.1.1.2 * Real.log p.1.1.1.2 * Real.log p.1.1.2 * Real.log p.1.2 *
        Real.log p.2)
  else 0

lemma cont5_eq (τ : DSTable) (X : ℕ) (y : ℝ) :
    ds3Cont5 τ X y = J5 (zQ X) (x X) (F5q τ X y) := rfl

lemma ds3Psi_five (τ : DSTable) (X : ℕ) (a b c d e : ℝ) :
    ds3Psi τ X 5 [a, b, c, d, e] =
      (ds3RNum τ 5 [ds3CellX X a, ds3CellX X b, ds3CellX X c, ds3CellX X d, ds3CellX X e] : ℝ) /
          100000000 + 256 * (thb X a + thb X b + thb X c + thb X d + thb X e) := by
  unfold ds3Psi ds3RMax thb
  simp only [List.map_cons, List.map_nil, List.countP_cons, List.countP_nil]
  congr 1
  push_cast
  split_ifs <;> simp_all

/-- Cell, cell coordinate and logarithm of one factor. -/
lemma coord {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zQ X)
    (hlog : 17 / 131 * Real.log (x X) ≤ Real.log (zQ X)) {t : ℝ} (ht : t ∈ Icc (zQ X) (x X)) :
    ds3CellX X t ∈ Finset.Icc 68 524 ∧
      (0 ≤ wq X t - ds3CellX X t ∧ wq X t - ds3CellX X t ≤ 1) ∧
      1 / Real.log t = 524 / Real.log (x X) *
        (1 / ((ds3CellX X t : ℝ) + (wq X t - ds3CellX X t))) ∧
      Real.log (zQ X) ≤ Real.log t := by
  have hl := Real.log_pos hx
  have ht1 : 1 ≤ t := by linarith [ht.1]
  have ht0 : 0 < t := by linarith
  have hlz : 0 < Real.log (zQ X) := Real.log_pos (by linarith)
  have hlt : Real.log (zQ X) ≤ Real.log t := Real.log_le_log (by linarith) ht.1
  obtain ⟨c1, c2⟩ := cell_coord hx ht1 rfl
  refine ⟨Finset.mem_Icc.mpr ⟨cellQ_ge hx hlog hZ ht.1, cellQ_le hx ht0 ht.2⟩,
    ⟨by linarith, by linarith⟩, ?_, hlt⟩
  rw [add_sub_cancel]
  unfold wq
  have : Real.log t ≠ 0 := (hlz.trans_le hlt).ne'
  field_simp

/-- The cell term at the cells of the point. -/
lemma et5_at {X : ℕ} (hx : 1 < x X) {A B : ℝ} (hA : 0 < A) {u : Unit} {t1 t2 t3 t4 t5 : ℝ}
    (p1 : 0 < t1) (p2 : 0 < t2) (p3 : 0 < t3) (p4 : 0 < t4) (p5 : 0 < t5)
    (hPA : A < t1 * t2 * t3 * t4 * t5) (hPB : t1 * t2 * t3 * t4 * t5 ≤ B) {c : Fin 5 → ℕ}
    (e0 : c 0 = ds3CellX X t1) (e1 : c 1 = ds3CellX X t2) (e2 : c 2 = ds3CellX X t3)
    (e3 : c 3 = ds3CellX X t4) (e4 : c 4 = ds3CellX X t5) (g : Fin 5 → ℝ → ℝ) :
    Et5 X c g (psiW X A B) (((((u, t1), t2), t3), t4), t5) =
      g 0 (wq X t1 - (c 0 : ℕ)) * g 1 (wq X t2 - (c 1 : ℕ)) * g 2 (wq X t3 - (c 2 : ℕ)) *
        g 3 (wq X t4 - (c 3 : ℕ)) * g 4 (wq X t5 - (c 4 : ℕ)) := by
  have hP : 0 < t1 * t2 * t3 * t4 * t5 := by positivity
  have hw : 0 + wq X t1 + wq X t2 + wq X t3 + wq X t4 + wq X t5 =
      wq X (t1 * t2 * t3 * t4 * t5) := by
    rw [wq_mul (by positivity) p5, wq_mul (by positivity) p4, wq_mul (by positivity) p3,
      wq_mul p1 p2]
    ring
  have hψ : psiW X A B (0 + wq X t1 + wq X t2 + wq X t3 + wq X t4 + wq X t5) =
      t1 * t2 * t3 * t4 * t5 := by
    rw [hw]
    unfold psiW
    rw [if_pos ⟨wq_lt hx hA hPA, wq_mono hx hP hPB⟩, Ex_wq hx hP]
  have q : ∀ (c' : ℕ) (t : ℝ), c' = ds3CellX X t → cq X c' t = 1 := fun c' t h => by
    unfold cq; rw [if_pos h.symm]
  unfold Et5
  dsimp only
  rw [hψ, q _ _ e0, q _ _ e1, q _ _ e2, q _ _ e3, q _ _ e4]
  field_simp

/-- The overshoot part: exact logarithms, chord and Bonferroni. -/
lemma main_alg {R ℓ : ℝ} {c0 c1 c2 c3 c4 : ℕ} {s0 s1 s2 s3 s4 l0 l1 l2 l3 l4 : ℝ} (hR : 0 ≤ R)
    (hℓ : 0 < ℓ) (h0 : 68 ≤ c0) (h1 : 68 ≤ c1) (h2 : 68 ≤ c2) (h3 : 68 ≤ c3) (h4 : 68 ≤ c4)
    (hs0 : 0 ≤ s0 ∧ s0 ≤ 1) (hs1 : 0 ≤ s1 ∧ s1 ≤ 1) (hs2 : 0 ≤ s2 ∧ s2 ≤ 1)
    (hs3 : 0 ≤ s3 ∧ s3 ≤ 1) (hs4 : 0 ≤ s4 ∧ s4 ≤ 1)
    (k0 : 1 / l0 = 524 / ℓ * (1 / ((c0 : ℝ) + s0))) (k1 : 1 / l1 = 524 / ℓ * (1 / ((c1 : ℝ) + s1)))
    (k2 : 1 / l2 = 524 / ℓ * (1 / ((c2 : ℝ) + s2))) (k3 : 1 / l3 = 524 / ℓ * (1 / ((c3 : ℝ) + s3)))
    (k4 : 1 / l4 = 524 / ℓ * (1 / ((c4 : ℝ) + s4))) :
    R / (l0 * l1 * l2 * l3 * l4) ≤ R * (524 / ℓ) ^ 5 / ((c0 : ℝ) * c1 * c2 * c3 * c4) *
      (1 - (yv c0 * (1 - (yv c0 + yv c1 + yv c2 + yv c3 + yv c4 - yv c0) / 2) * s0 +
        yv c1 * (1 - (yv c0 + yv c1 + yv c2 + yv c3 + yv c4 - yv c1) / 2) * s1 +
        yv c2 * (1 - (yv c0 + yv c1 + yv c2 + yv c3 + yv c4 - yv c2) / 2) * s2 +
        yv c3 * (1 - (yv c0 + yv c1 + yv c2 + yv c3 + yv c4 - yv c3) / 2) * s3 +
        yv c4 * (1 - (yv c0 + yv c1 + yv c2 + yv c3 + yv c4 - yv c4) / 2) * s4)) := by
  have hch := chord5 h0 h1 h2 h3 h4 hs0 hs1 hs2 hs3 hs4
  have e : R / (l0 * l1 * l2 * l3 * l4) = R * (524 / ℓ) ^ 5 *
      (1 / ((c0 : ℝ) + s0) * (1 / ((c1 : ℝ) + s1)) * (1 / ((c2 : ℝ) + s2)) *
        (1 / ((c3 : ℝ) + s3)) * (1 / ((c4 : ℝ) + s4))) := by
    calc R / (l0 * l1 * l2 * l3 * l4) = R * (1 / l0 * (1 / l1) * (1 / l2) * (1 / l3) * (1 / l4)) := by
          ring
      _ = _ := by rw [k0, k1, k2, k3, k4]; ring
  rw [e]
  have hK : 0 ≤ R * (524 / ℓ) ^ 5 := by positivity
  calc _ ≤ R * (524 / ℓ) ^ 5 * (1 / ((c0 : ℝ) * c1 * c2 * c3 * c4) * _) :=
        mul_le_mul_of_nonneg_left hch hK
    _ = _ := by ring

lemma thin_alg {θ θ' L D : ℝ} (h0 : 0 ≤ θ) (hθ : θ ≤ θ') (hL : 0 < L) (hD : L ^ 5 ≤ D) :
    256 * θ / D ≤ 256 / L ^ 5 * θ' := by
  have hL5 : 0 < L ^ 5 := pow_pos hL 5
  calc 256 * θ / D ≤ 256 * θ / L ^ 5 :=
        div_le_div_of_nonneg_left (by positivity) hL5 hD
    _ = 256 / L ^ 5 * θ := by ring
    _ ≤ 256 / L ^ 5 * θ' := mul_le_mul_of_nonneg_left hθ (by positivity)

lemma ofFn5 {α : Type*} (a b c d e : α) : List.ofFn ![a, b, c, d, e] = [a, b, c, d, e] := by
  simp [List.ofFn_succ]

/-- The upper bound for the window difference of the integrand. -/
def Q5 (τ : DSTable) (X : ℕ) (A B : ℝ) (p : P5) : ℝ :=
  (∑ c ∈ Sq 5, Kq τ X c * ((1 - ∑ i, av c i) * Et5 X c (fun _ => one) (psiW X A B) p +
      ∑ i, av c i * Et5 X c (gi idm i) (psiW X A B) p)) +
    256 / Real.log (zQ X) ^ 5 * ∑ c ∈ Sq 5, ∑ i, Et5 X c (gi (thq X) i) (psiW X A B) p

/-- The pointwise bound. -/
theorem pt5 (τ : DSTable) {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zQ X)
    (hlog : 17 / 131 * Real.log (x X) ≤ Real.log (zQ X)) {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    {p : P5} (hp : p ∈ E5 (zQ X) (x X)) : F5q τ X B p ≤ F5q τ X A p + Q5 τ X A B p := by
  obtain ⟨⟨⟨⟨⟨u, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩ := p
  obtain ⟨m1, m2, m3, m4, m5⟩ := mem_E5.mp hp
  dsimp only at m1 m2 m3 m4 m5
  have hB : 0 < B := hA.trans_le hAB
  have hl := Real.log_pos hx
  have hlz : 0 < Real.log (zQ X) := Real.log_pos (by linarith)
  have hψb : ∀ v, 0 ≤ psiW X A B v ∧ psiW X A B v ≤ B :=
    fun v => ⟨psiW_nonneg X A B v, psiW_le hx hB v⟩
  have hE0 : ∀ (c : Fin 5 → ℕ) (g : Fin 5 → ℝ → ℝ), (∀ j, Wt (g j)) →
      0 ≤ Et5 X c g (psiW X A B) (((((u, t1), t2), t3), t4), t5) := fun c g hg => (et5_bounds hZ c hg hψb hp).1
  have hone : ∀ j : Fin 5, Wt ((fun _ => one : Fin 5 → ℝ → ℝ) j) := fun _ => wt_one
  have hmain0 : ∀ c ∈ Sq 5, 0 ≤ Kq τ X c * ((1 - ∑ i, av c i) *
      Et5 X c (fun _ => one) (psiW X A B) (((((u, t1), t2), t3), t4), t5) +
        ∑ i, av c i * Et5 X c (gi idm i) (psiW X A B) (((((u, t1), t2), t3), t4), t5)) := by
    intro c hc
    have hc44 : ∀ i, 68 ≤ c i := fun i => (Finset.mem_Icc.mp (mem_Sq.mp hc i)).1
    have hs := av_sum_le (by norm_num : 5 ≤ 69) hc44
    exact mul_nonneg (Kq_nonneg τ hx c) (add_nonneg (mul_nonneg (by linarith [hs.2])
      (hE0 c _ hone)) (Finset.sum_nonneg fun i _ => mul_nonneg
        (av_bounds (by norm_num) hc44 i).1 (hE0 c _ (wt_gi wt_idm i))))
  have hthin0 : ∀ c ∈ Sq 5, 0 ≤ ∑ i, Et5 X c (gi (thq X) i) (psiW X A B) (((((u, t1), t2), t3), t4), t5) :=
    fun c _ => Finset.sum_nonneg fun i _ => hE0 c _ (wt_gi (wt_thq X) i)
  have hQ0 : 0 ≤ Q5 τ X A B (((((u, t1), t2), t3), t4), t5) :=
    add_nonneg (Finset.sum_nonneg hmain0)
      (mul_nonneg (by positivity) (Finset.sum_nonneg hthin0))
  unfold F5q
  dsimp only
  by_cases hPA' : t1 * t2 * t3 * t4 * t5 ≤ A
  · rw [if_pos (hPA'.trans hAB), if_pos hPA']; linarith
  rw [if_neg hPA', zero_add]
  by_cases hPB : t1 * t2 * t3 * t4 * t5 ≤ B
  swap
  · rw [if_neg hPB]; exact hQ0
  rw [if_pos hPB]
  have hPA := not_le.mp hPA'
  obtain ⟨a1, b1, k1, g1⟩ := coord hx hZ hlog m1
  obtain ⟨a2, b2, k2, g2⟩ := coord hx hZ hlog m2
  obtain ⟨a3, b3, k3, g3⟩ := coord hx hZ hlog m3
  obtain ⟨a4, b4, k4, g4⟩ := coord hx hZ hlog m4
  obtain ⟨a5, b5, k5, g5⟩ := coord hx hZ hlog m5
  have p1 : 0 < t1 := by linarith [m1.1]
  have p2 : 0 < t2 := by linarith [m2.1]
  have p3 : 0 < t3 := by linarith [m3.1]
  have p4 : 0 < t4 := by linarith [m4.1]
  have p5 : 0 < t5 := by linarith [m5.1]
  set cs : Fin 5 → ℕ :=
    ![ds3CellX X t1, ds3CellX X t2, ds3CellX X t3, ds3CellX X t4, ds3CellX X t5] with hcs
  have hcsS : cs ∈ Sq 5 := mem_Sq.mpr fun i => by fin_cases i <;> assumption
  have hat := fun g : Fin 5 → ℝ → ℝ => et5_at hx hA (u := u) p1 p2 p3 p4 p5 hPA hPB (c := cs)
    rfl rfl rfl rfl rfl g
  have hone' : Et5 X cs (fun _ => one) (psiW X A B) (((((u, t1), t2), t3), t4), t5) = 1 := by
    rw [hat]; simp [one]
  have hgi : ∀ g : ℝ → ℝ,
      Et5 X cs (gi g 0) (psiW X A B) (((((u, t1), t2), t3), t4), t5) = g (wq X t1 - (ds3CellX X t1 : ℝ)) ∧
      Et5 X cs (gi g 1) (psiW X A B) (((((u, t1), t2), t3), t4), t5) = g (wq X t2 - (ds3CellX X t2 : ℝ)) ∧
      Et5 X cs (gi g 2) (psiW X A B) (((((u, t1), t2), t3), t4), t5) = g (wq X t3 - (ds3CellX X t3 : ℝ)) ∧
      Et5 X cs (gi g 3) (psiW X A B) (((((u, t1), t2), t3), t4), t5) = g (wq X t4 - (ds3CellX X t4 : ℝ)) ∧
      Et5 X cs (gi g 4) (psiW X A B) (((((u, t1), t2), t3), t4), t5) = g (wq X t5 - (ds3CellX X t5 : ℝ)) := by
    intro g
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> · rw [hat]; simp [gi, one, cs]
  have hQ1 : Kq τ X cs * ((1 - ∑ i, av cs i) * Et5 X cs (fun _ => one) (psiW X A B) (((((u, t1), t2), t3), t4), t5) +
      ∑ i, av cs i * Et5 X cs (gi idm i) (psiW X A B) (((((u, t1), t2), t3), t4), t5)) +
      256 / Real.log (zQ X) ^ 5 * ∑ i, Et5 X cs (gi (thq X) i) (psiW X A B) (((((u, t1), t2), t3), t4), t5) ≤
        Q5 τ X A B (((((u, t1), t2), t3), t4), t5) := by
    unfold Q5
    exact add_le_add (Finset.single_le_sum hmain0 hcsS)
      (mul_le_mul_of_nonneg_left (Finset.single_le_sum hthin0 hcsS) (by positivity))
  refine le_trans ?_ hQ1
  simp only [Fin.sum_univ_five]
  rw [hone', (hgi idm).1, (hgi idm).2.1, (hgi idm).2.2.1, (hgi idm).2.2.2.1, (hgi idm).2.2.2.2,
    (hgi (thq X)).1, (hgi (thq X)).2.1, (hgi (thq X)).2.2.1, (hgi (thq X)).2.2.2.1,
    (hgi (thq X)).2.2.2.2, idm_eq b1.1 b1.2, idm_eq b2.1 b2.2, idm_eq b3.1 b3.2,
    idm_eq b4.1 b4.2, idm_eq b5.1 b5.2, ds3Psi_five, add_div]
  have c1 := (Finset.mem_Icc.mp a1).1
  have c2 := (Finset.mem_Icc.mp a2).1
  have c3 := (Finset.mem_Icc.mp a3).1
  have c4 := (Finset.mem_Icc.mp a4).1
  have c5 := (Finset.mem_Icc.mp a5).1
  refine add_le_add ?_ ?_
  · have hR : (0 : ℝ) ≤ (ds3RNum τ 5 [ds3CellX X t1, ds3CellX X t2, ds3CellX X t3,
        ds3CellX X t4, ds3CellX X t5] : ℝ) / 100000000 := by
      have : (0 : ℝ) ≤ ds3RNum τ 5 [ds3CellX X t1, ds3CellX X t2, ds3CellX X t3,
        ds3CellX X t4, ds3CellX X t5] := by exact_mod_cast ds3RNum_nonneg τ 5 _
      positivity
    have hm := main_alg hR hl c1 c2 c3 c4 c5 b1 b2 b3 b4 b5 k1 k2 k3 k4 k5
    refine hm.trans (le_of_eq ?_)
    have hK : Kq τ X cs = (ds3RNum τ 5 [ds3CellX X t1, ds3CellX X t2, ds3CellX X t3,
        ds3CellX X t4, ds3CellX X t5] : ℝ) / 100000000 * (524 / Real.log (x X)) ^ 5 /
          ((ds3CellX X t1 : ℝ) * ds3CellX X t2 * ds3CellX X t3 * ds3CellX X t4 *
            ds3CellX X t5) := by
      unfold Kq
      rw [Fin.prod_univ_five, ofFn5]
      rfl
    have hav0 : av cs 0 = yv (ds3CellX X t1) * (1 - (yv (ds3CellX X t1) +
        yv (ds3CellX X t2) + yv (ds3CellX X t3) + yv (ds3CellX X t4) + yv (ds3CellX X t5) -
          yv (ds3CellX X t1)) / 2) := by
      unfold av
      rw [Fin.sum_univ_five]
      rfl
    have hav1 : av cs 1 = yv (ds3CellX X t2) * (1 - (yv (ds3CellX X t1) +
        yv (ds3CellX X t2) + yv (ds3CellX X t3) + yv (ds3CellX X t4) + yv (ds3CellX X t5) -
          yv (ds3CellX X t2)) / 2) := by
      unfold av
      rw [Fin.sum_univ_five]
      rfl
    have hav2 : av cs 2 = yv (ds3CellX X t3) * (1 - (yv (ds3CellX X t1) +
        yv (ds3CellX X t2) + yv (ds3CellX X t3) + yv (ds3CellX X t4) + yv (ds3CellX X t5) -
          yv (ds3CellX X t3)) / 2) := by
      unfold av
      rw [Fin.sum_univ_five]
      rfl
    have hav3 : av cs 3 = yv (ds3CellX X t4) * (1 - (yv (ds3CellX X t1) +
        yv (ds3CellX X t2) + yv (ds3CellX X t3) + yv (ds3CellX X t4) + yv (ds3CellX X t5) -
          yv (ds3CellX X t4)) / 2) := by
      unfold av
      rw [Fin.sum_univ_five]
      rfl
    have hav4 : av cs 4 = yv (ds3CellX X t5) * (1 - (yv (ds3CellX X t1) +
        yv (ds3CellX X t2) + yv (ds3CellX X t3) + yv (ds3CellX X t4) + yv (ds3CellX X t5) -
          yv (ds3CellX X t5)) / 2) := by
      unfold av
      rw [Fin.sum_univ_five]
      rfl
    rw [hK, hav0, hav1, hav2, hav3, hav4]
    ring
  · have hD : Real.log (zQ X) ^ 5 ≤ Real.log t1 * Real.log t2 * Real.log t3 * Real.log t4 *
        Real.log t5 := by
      calc Real.log (zQ X) ^ 5 = Real.log (zQ X) * Real.log (zQ X) * Real.log (zQ X) *
            Real.log (zQ X) * Real.log (zQ X) := by ring
        _ ≤ _ := mul5_le' g1 g2 g3 g4 g5 hlz.le hlz.le hlz.le hlz.le hlz.le
    have q1 := thb_le_thq hx (show 1 ≤ t1 by linarith [m1.1])
    have q2 := thb_le_thq hx (show 1 ≤ t2 by linarith [m2.1])
    have q3 := thb_le_thq hx (show 1 ≤ t3 by linarith [m3.1])
    have q4 := thb_le_thq hx (show 1 ≤ t4 by linarith [m4.1])
    have q5 := thb_le_thq hx (show 1 ≤ t5 by linarith [m5.1])
    have n1 := thb_nonneg X t1; have n2 := thb_nonneg X t2; have n3 := thb_nonneg X t3
    have n4 := thb_nonneg X t4; have n5 := thb_nonneg X t5
    exact thin_alg (by linarith) (by linarith) hlz hD

end Ds3Am

end

end Goldbach
