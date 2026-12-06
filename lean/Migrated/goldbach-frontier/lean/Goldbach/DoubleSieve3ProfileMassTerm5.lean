import Goldbach.DoubleSieve3ProfileMassChord

/-! # Double sieve 3 · A2m: five-fold cell terms

`Et5 X c g ψ` is the integrand `∏ 1[cell tᵢ = cᵢ] gᵢ(sᵢ)/tᵢ · ψ(Σ w(tᵢ))` on `[Z, x]^5`; its iterated
integral is `Tn` (`J5_Et5`), hence at most `(log x/524)^5 Sn [g₀, …, g₄] ψ (Σ c)` (`J5_Et5_le`). -/

namespace Goldbach

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace Ds3Am

open DsA1

/-- Ordered tuples of cells. -/
def Sq (k : ℕ) : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => Finset.Icc 68 524

lemma mem_Sq {k : ℕ} {c : Fin k → ℕ} : c ∈ Sq k ↔ ∀ i, c i ∈ Finset.Icc 68 524 := by
  unfold Sq; exact Fintype.mem_piFinset

lemma card_Sq (k : ℕ) : (Sq k).card = 457 ^ k := by
  unfold Sq; rw [Fintype.card_piFinset]; simp

attribute [irreducible] Sq

lemma ds3RNum_nonneg (τ : DSTable) (k : ℕ) (cells : List ℕ) : 0 ≤ ds3RNum τ k cells := by
  unfold ds3RNum
  dsimp only
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

/-- Weight of an ordered cell tuple with the factor `∏ 524/(log x · cᵢ)`. -/
def Kq (τ : DSTable) (X : ℕ) {k : ℕ} (c : Fin k → ℕ) : ℝ :=
  (ds3RNum τ k (List.ofFn c) : ℝ) / 100000000 * (524 / Real.log (x X)) ^ k / ∏ i, (c i : ℝ)

lemma Kq_nonneg (τ : DSTable) {X : ℕ} (hx : 1 < x X) {k : ℕ} (c : Fin k → ℕ) : 0 ≤ Kq τ X c := by
  unfold Kq
  have h1 : (0 : ℝ) ≤ ds3RNum τ k (List.ofFn c) := by exact_mod_cast ds3RNum_nonneg τ k _
  have hl := Real.log_pos hx
  have : (0 : ℝ) ≤ ∏ i, (c i : ℝ) := Finset.prod_nonneg fun i _ => Nat.cast_nonneg _
  positivity

/-- The weight `g` at position `i`, constant weights elsewhere. -/
def gi {k : ℕ} (g : ℝ → ℝ) (i j : Fin k) : ℝ → ℝ := if j = i then g else one

lemma wt_gi {k : ℕ} {g : ℝ → ℝ} (hg : Wt g) (i j : Fin k) : Wt (gi g i j) := by
  unfold gi; split_ifs
  · exact hg
  · exact wt_one

lemma fstep {a b r C : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hr : 0 ≤ r ∧ r ≤ C) :
    0 ≤ a * (b * r) ∧ a * (b * r) ≤ C := by
  have h1 : 0 ≤ b * r := mul_nonneg hb.1 hr.1
  have h2 : b * r ≤ C := by
    calc b * r ≤ 1 * C := mul_le_mul hb.2 hr.2 hr.1 zero_le_one
      _ = C := one_mul C
  refine ⟨mul_nonneg ha.1 h1, ?_⟩
  calc a * (b * r) ≤ 1 * C := mul_le_mul ha.2 h2 h1 zero_le_one
    _ = C := one_mul C

lemma cq_div_bounds (X c : ℕ) {t : ℝ} (ht : 1 ≤ t) : 0 ≤ cq X c t / t ∧ cq X c t / t ≤ 1 := by
  have h0 := cq_nonneg X c t
  have h1 := cq_le_one X c t
  refine ⟨div_nonneg h0 (by linarith), ?_⟩
  rw [div_le_one (by linarith)]
  linarith

/-- The five-fold cell term. -/
def Et5 (X : ℕ) (c : Fin 5 → ℕ) (g : Fin 5 → ℝ → ℝ) (ψ : ℝ → ℝ) (p : P5) : ℝ :=
  cq X (c 0) p.1.1.1.1.2 / p.1.1.1.1.2 * (g 0 (wq X p.1.1.1.1.2 - (c 0 : ℕ)) *
  (cq X (c 1) p.1.1.1.2 / p.1.1.1.2 * (g 1 (wq X p.1.1.1.2 - (c 1 : ℕ)) *
  (cq X (c 2) p.1.1.2 / p.1.1.2 * (g 2 (wq X p.1.1.2 - (c 2 : ℕ)) *
  (cq X (c 3) p.1.2 / p.1.2 * (g 3 (wq X p.1.2 - (c 3 : ℕ)) *
  (cq X (c 4) p.2 / p.2 * (g 4 (wq X p.2 - (c 4 : ℕ)) *
    ψ (0 + wq X p.1.1.1.1.2 + wq X p.1.1.1.2 + wq X p.1.1.2 + wq X p.1.2 + wq X p.2))))))))))

lemma J5_Et5 (X : ℕ) (c : Fin 5 → ℕ) (g : Fin 5 → ℝ → ℝ) (ψ : ℝ → ℝ) :
    J5 (zQ X) (x X) (Et5 X c g ψ) =
      Tn X [(c 0, g 0), (c 1, g 1), (c 2, g 2), (c 3, g 3), (c 4, g 4)] ψ 0 := by
  rw [J5_eq]
  simp only [Et5, Tn, intervalIntegral.integral_const_mul]

lemma et5_bounds {X : ℕ} (hZ : 2 ≤ zQ X) (c : Fin 5 → ℕ) {g : Fin 5 → ℝ → ℝ}
    (hg : ∀ j, Wt (g j)) {ψ : ℝ → ℝ} {C : ℝ} (hψ : ∀ v, 0 ≤ ψ v ∧ ψ v ≤ C) {p : P5}
    (hp : p ∈ E5 (zQ X) (x X)) : 0 ≤ Et5 X c g ψ p ∧ Et5 X c g ψ p ≤ C := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := mem_E5.mp hp
  unfold Et5
  exact fstep (cq_div_bounds X _ (by linarith [h1.1])) ((hg 0).2 _)
    (fstep (cq_div_bounds X _ (by linarith [h2.1])) ((hg 1).2 _)
    (fstep (cq_div_bounds X _ (by linarith [h3.1])) ((hg 2).2 _)
    (fstep (cq_div_bounds X _ (by linarith [h4.1])) ((hg 3).2 _)
    (fstep (cq_div_bounds X _ (by linarith [h5.1])) ((hg 4).2 _) (hψ _)))))

lemma measurable_Et5 (X : ℕ) (c : Fin 5 → ℕ) {g : Fin 5 → ℝ → ℝ} (hg : ∀ j, Wt (g j))
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) : Measurable (Et5 X c g ψ) := by
  have m1 : Measurable (fun p : P5 => p.1.1.1.1.2) := measurable_fst.fst.fst.fst.snd
  have m2 : Measurable (fun p : P5 => p.1.1.1.2) := measurable_fst.fst.fst.snd
  have m3 : Measurable (fun p : P5 => p.1.1.2) := measurable_fst.fst.snd
  have m4 : Measurable (fun p : P5 => p.1.2) := measurable_fst.snd
  have m5 : Measurable (fun p : P5 => p.2) := measurable_snd
  have hw := measurable_wq X
  have f : ∀ (j : Fin 5) {m : P5 → ℝ}, Measurable m → ∀ {r : P5 → ℝ}, Measurable r →
      Measurable fun p => cq X (c j) (m p) / m p * (g j (wq X (m p) - (c j : ℕ)) * r p) :=
    fun j m hm r hr => (((measurable_cq X (c j)).comp hm).div hm).mul
      (((hg j).1.comp ((hw.comp hm).sub measurable_const)).mul hr)
  unfold Et5
  exact f 0 m1 (f 1 m2 (f 2 m3 (f 3 m4 (f 4 m5 (hψ.comp (((((measurable_const.add
    (hw.comp m1)).add (hw.comp m2)).add (hw.comp m3)).add (hw.comp m4)).add (hw.comp m5)))))))

lemma bd_Et5 {X : ℕ} (hZ : 2 ≤ zQ X) (c : Fin 5 → ℕ) {g : Fin 5 → ℝ → ℝ} (hg : ∀ j, Wt (g j))
    {ψ : ℝ → ℝ} (hψ : Bdm ψ) (h0 : ∀ v, 0 ≤ ψ v) : Bd (E5 (zQ X) (x X)) (Et5 X c g ψ) := by
  obtain ⟨hm, C, hC⟩ := hψ
  refine ⟨measurable_Et5 X c hg hm, C, fun p hp => ?_⟩
  have := et5_bounds hZ c hg (ψ := ψ) (C := C)
    (fun v => ⟨h0 v, (le_abs_self _).trans (hC v)⟩) hp
  rw [abs_of_nonneg this.1]
  exact this.2

/-- Five substitutions. -/
lemma J5_Et5_le {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zQ X) (hZx : zQ X ≤ x X) (c : Fin 5 → ℕ)
    {g : Fin 5 → ℝ → ℝ} (hg : ∀ j, Wt (g j)) {ψ : ℝ → ℝ} (hψ : Bdm ψ) (h0 : ∀ v, 0 ≤ ψ v) :
    J5 (zQ X) (x X) (Et5 X c g ψ) ≤ (Real.log (x X) / 524) ^ 5 *
      Sn [g 0, g 1, g 2, g 3, g 4] ψ (∑ i, (c i : ℝ)) := by
  rw [J5_Et5]
  have h := (tn_le hx hZ hZx hψ h0 [(c 0, g 0), (c 1, g 1), (c 2, g 2), (c 3, g 3), (c 4, g 4)]
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact hg _)).2 0
  refine h.2.trans (le_of_eq ?_)
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Fin.sum_univ_five]
  norm_num
  left
  congr 1
  ring

/-- One special weight: the nested average commutes to the front. -/
lemma sn5_gi {g ψ : ℝ → ℝ} (hg : Wt g) (hψ : Bdm ψ) (i : Fin 5) :
    Sn [gi g i 0, gi g i 1, gi g i 2, gi g i 3, gi g i 4] ψ = Mg g (Uk 4 ψ) := by
  fin_cases i
  · exact sn_special hg hψ 4 0
  · exact sn_special hg hψ 3 1
  · exact sn_special hg hψ 2 2
  · exact sn_special hg hψ 1 3
  · exact sn_special hg hψ 0 4

lemma sn5_one (ψ : ℝ → ℝ) : Sn [one, one, one, one, one] ψ = Uk 5 ψ := sn_replicate ψ 5

end Ds3Am

end

end Goldbach
