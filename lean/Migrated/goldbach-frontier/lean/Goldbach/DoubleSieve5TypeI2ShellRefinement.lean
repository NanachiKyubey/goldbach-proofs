import Goldbach.DoubleSieve5TypeI2ShellStratum

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset MeasureTheory DS5Plan DoubleSieve5Poisson
open scoped Classical

noncomputable section

private def lcmTriple (d t : DivisorTriple) : DivisorTriple :=
  (d.1.lcm t.1, d.2.1.lcm t.2.1, d.2.2.lcm t.2.2)

private def fixedCoprime (q d v t : ℕ) : Prop :=
  ((d.lcm t) / d).Coprime v ∧ ((d.lcm t) / t).Coprime (q / t)

private def refinedBox (X q : ℕ) (b : TwoSmoothBox) (d v t : DivisorTriple) : ℝ → ℂ :=
  if fixedCoprime q d.1 v.1 t.1 ∧ fixedCoprime q d.2.1 v.2.1 t.2.1 ∧
      fixedCoprime q d.2.2 v.2.2 t.2.2 then
    maskedBox X b (lcmTriple d t) (lcmTriple v (quotientMask q t))
  else fun _ => 0

private theorem coprime_lcm {n a b : ℕ} : n.Coprime (a.lcm b) ↔ n.Coprime a ∧ n.Coprime b :=
  ⟨fun h => ⟨h.coprime_dvd_right (Nat.dvd_lcm_left _ _), h.coprime_dvd_right (Nat.dvd_lcm_right _ _)⟩,
    fun h => (Nat.coprime_mul_iff_right.mpr h).coprime_dvd_right (Nat.lcm_dvd_mul _ _)⟩

private theorem refined_mask_iff {q n d v t : ℕ} [NeZero q] (hd : d ∣ q) (ht : t ∣ q) :
    d ∣ n ∧ (n / d).Coprime v ∧ n.gcd q = t ↔
      fixedCoprime q d v t ∧ d.lcm t ∣ n ∧ (n / (d.lcm t)).Coprime (v.lcm (q / t)) := by
  have he := refine_mask (n := n) (v := v) ht hd
  dsimp only at he
  rw [he, coprime_lcm, fixedCoprime]
  tauto

private theorem boxSumWith_mask_congr (X : ℕ) (b : TwoSmoothBox) (α : ℝ)
    (P Q : ℕ → ℕ → ℕ → Prop) (h : ∀ n u w, P n u w ↔ Q n u w) :
    boxSumWith X b P α = boxSumWith X b Q α := by
  unfold boxSumWith
  refine sum_congr rfl fun n _ => sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
  by_cases hp : P n u w
  · simp only [hp, (h n u w).mp hp]
  · simp only [hp, (not_congr (h n u w)).mp hp]

private theorem refinedBox_eq {X q : ℕ} [NeZero q] (b : TwoSmoothBox) (d v t : DivisorTriple)
    (hd : d ∈ divisorTriples q) (ht : t ∈ divisorTriples q) (α : ℝ) :
    refinedBox X q b d v t α = boxSumWith X b (fun n u w =>
        d.1 ∣ n ∧ d.2.1 ∣ u ∧ d.2.2 ∣ w ∧
        (n / d.1).Coprime v.1 ∧ (u / d.2.1).Coprime v.2.1 ∧ (w / d.2.2).Coprime v.2.2 ∧
        n.gcd q = t.1 ∧ u.gcd q = t.2.1 ∧ w.gcd q = t.2.2) α := by
  have hd' := mem_divisorTriples.mp hd
  have ht' := mem_divisorTriples.mp ht
  unfold refinedBox
  split_ifs with h
  · unfold maskedBox
    apply boxSumWith_mask_congr
    intro n u w
    have h₀ := refined_mask_iff (n := n) (v := v.1) hd'.1 ht'.1
    have h₁ := refined_mask_iff (n := u) (v := v.2.1) hd'.2.1 ht'.2.1
    have h₂ := refined_mask_iff (n := w) (v := v.2.2) hd'.2.2 ht'.2.2
    dsimp only [lcmTriple, quotientMask]
    constructor
    · rintro ⟨hn, hu, hw, hn', hu', hw'⟩
      have H₀ := h₀.mpr ⟨h.1, hn, hn'⟩
      have H₁ := h₁.mpr ⟨h.2.1, hu, hu'⟩
      have H₂ := h₂.mpr ⟨h.2.2, hw, hw'⟩
      exact ⟨H₀.1, H₁.1, H₂.1, H₀.2.1, H₁.2.1, H₂.2.1, H₀.2.2, H₁.2.2, H₂.2.2⟩
    · rintro ⟨hn, hu, hw, hn', hu', hw', hgn, hgu, hgw⟩
      have H₀ := h₀.mp ⟨hn, hn', hgn⟩
      have H₁ := h₁.mp ⟨hu, hu', hgu⟩
      have H₂ := h₂.mp ⟨hw, hw', hgw⟩
      exact ⟨H₀.2.1, H₁.2.1, H₂.2.1, H₀.2.2, H₁.2.2, H₂.2.2⟩
  · symm
    unfold boxSumWith
    refine sum_eq_zero fun n _ => sum_eq_zero fun u _ => sum_eq_zero fun w _ => ?_
    apply if_neg
    intro h'
    obtain ⟨hn, hu, hw, hn', hu', hw', hgn, hgu, hgw⟩ := h'.2.2.2.2.2
    apply h
    exact ⟨((refined_mask_iff hd'.1 ht'.1).mp ⟨hn, hn', hgn⟩).1,
      ((refined_mask_iff hd'.2.1 ht'.2.1).mp ⟨hu, hu', hgu⟩).1,
      ((refined_mask_iff hd'.2.2 ht'.2.2).mp ⟨hw, hw', hgw⟩).1⟩

theorem maskedBox_eq_sum_refinement {X q : ℕ} [NeZero q] (b : TwoSmoothBox) (d v : DivisorTriple)
    (hd : d ∈ divisorTriples q) (α : ℝ) :
    maskedBox X b d v α = ∑ t ∈ divisorTriples q, refinedBox X q b d v t α := by
  rw [sum_congr rfl fun t ht => refinedBox_eq b d v t hd ht α]
  unfold maskedBox boxSumWith
  rw [sum_comm (s := divisorTriples q) (t := dyad X b.short)]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm (s := divisorTriples q) (t := dyad X b.left)]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm (s := divisorTriples q) (t := dyad X b.right)]
  refine sum_congr rfl fun w _ => ?_
  split_ifs with h
  · let f : ℂ := b.c n * smooth b.leftLog u * smooth b.rightLog w * e ((n * u * w : ℕ) * α)
    calc
      f = ∑ t ∈ divisorTriples q,
          if n.gcd q = t.1 ∧ u.gcd q = t.2.1 ∧ w.gcd q = t.2.2 then f else 0 :=
        (sum_exact_gcd (q := q) n u w f).symm
      _ = _ := by
        refine sum_congr rfl fun t _ => ?_
        split_ifs <;> tauto
  · symm
    refine sum_eq_zero fun t _ => ?_
    apply if_neg
    tauto

private theorem continuous_maskedBox (X : ℕ) (b : TwoSmoothBox) (d v : DivisorTriple) :
    Continuous (maskedBox X b d v) := by
  simp_rw [funext (maskedBox_eq_atoms X b d v)]
  refine continuous_finsetSum _ fun j _ => ?_
  unfold e
  fun_prop

private theorem projected_sum_arc_le {q : ℕ} [NeZero q] {ι : Type*} (I : Finset ι)
    (T : ι → ℝ → ℂ) (Δ M : ℝ) (hM : 0 ≤ M) (hT : ∀ i ∈ I, Continuous (T i))
    (hb : ∀ i ∈ I, (∫ β in Set.Icc (-Δ) Δ, ∑ a : (ZMod q)ˣ, ‖project (chart (T i) β) a‖ ^ 2) ≤ M) :
    (∫ β in Set.Icc (-Δ) Δ, ∑ a : (ZMod q)ˣ,
      ‖project (chart (fun α => ∑ i ∈ I, T i α) β) a‖ ^ 2) ≤ (I.card : ℝ) ^ 2 * M := by
  let S := Set.Icc (-Δ) Δ
  let f (i : ι) (β : ℝ) (a : (ZMod q)ˣ) := project (chart (T i) β) a
  have hct (i : ι) (hi : i ∈ I) (a : (ZMod q)ˣ) : Continuous (fun β => f i β a) := by
    have ht (b : (ZMod q)ˣ) : Continuous (fun β => chart (T i) β b) :=
      (hT i hi).comp (continuous_const.add continuous_id)
    unfold f project
    exact (ht a).sub ((continuous_finsetSum _ (fun b _ => ht b)).div_const _)
  have hleft : IntegrableOn (fun β => ∑ a : (ZMod q)ˣ, ‖∑ i ∈ I, f i β a‖ ^ (2 : ℕ)) S :=
    (continuous_finsetSum _ (fun a _ => (continuous_finsetSum I (fun i hi => hct i hi a)).norm.pow 2)).integrableOn_Icc
  have hright (i : ι) (hi : i ∈ I) :
      IntegrableOn (fun β => ∑ a : (ZMod q)ˣ, ‖f i β a‖ ^ (2 : ℕ)) S :=
    (continuous_finsetSum _ (fun a _ => (hct i hi a).norm.pow 2)).integrableOn_Icc
  have hfi : IntegrableOn (fun β => ∑ i ∈ I, ∑ a : (ZMod q)ˣ, ‖f i β a‖ ^ (2 : ℕ)) S :=
    integrable_finsetSum _ hright
  have he (β : ℝ) (a : (ZMod q)ˣ) :
      project (chart (fun α => ∑ i ∈ I, T i α) β) a = ∑ i ∈ I, f i β a :=
    project_sum I (fun i => chart (T i) β) a
  simp_rw [he]
  change (∫ β in S, ∑ a : (ZMod q)ˣ, ‖∑ i ∈ I, f i β a‖ ^ 2) ≤ _
  calc
    _ ≤ ∫ β in S, (I.card : ℝ) * ∑ i ∈ I, ∑ a : (ZMod q)ˣ, ‖f i β a‖ ^ 2 := by
      apply integral_mono hleft (hfi.const_mul _)
      intro β
      dsimp only
      rw [sum_comm (s := I), mul_sum]
      exact sum_le_sum fun a _ => norm_sum_sq_le I (fun i => f i β a)
    _ = (I.card : ℝ) * ∑ i ∈ I, ∫ β in S, ∑ a : (ZMod q)ˣ, ‖f i β a‖ ^ 2 := by
      rw [integral_const_mul, integral_finsetSum I hright]
    _ ≤ (I.card : ℝ) * ∑ _i ∈ I, M :=
      mul_le_mul_of_nonneg_left (sum_le_sum hb) (Nat.cast_nonneg _)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

private theorem inactive_mask_zero (X : ℕ) (b : TwoSmoothBox) (q : ℕ) [NeZero q] (d v : DivisorTriple)
    (hd : d ∈ divisorTriples q) (hn : d ∉ activeTriples b q) :
    maskedBox X b d v = fun _ => 0 := by
  funext α
  rw [maskedBox_eq_atoms]
  refine sum_eq_zero fun j hj => ?_
  have hbad : ¬ ((d.1 : ℝ) ≤ 2 * b.short ∧ (d.2.1 : ℝ) ≤ 2 * b.left ∧ (d.2.2 : ℝ) ≤ 2 * b.right) :=
    fun h => hn (mem_filter.mpr ⟨hd, h⟩)
  have hdiv {f p u : ℕ} {D : ℝ} {s : Set ℝ} (hu : u ∈ DoubleSieve5LocalFourier.maskedAtoms X f p D s) :
      (f : ℝ) ≤ 2 * D := by
    have hp : 0 < u := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hu).1).1).1
    exact (Nat.cast_le.mpr (Nat.le_of_dvd hp (mem_filter.mp hu).2.2.1)).trans
      (mem_filter.mp (mem_filter.mp hu).1).2.2.le
  obtain ⟨h₀, h₁, h₂⟩ := by
    have H := (mem_filter.mp hj).1
    simpa only [mem_product] using H
  exact False.elim (hbad ⟨hdiv h₀, hdiv h₁, hdiv h₂⟩)

/-- Projected L² for arbitrary prescribed divisors and masks in the frozen contract. -/
theorem ds5_projectedL2 : DS5Plan.projectedL2 := by
  intro H K ε family hK hε hf
  obtain ⟨C, hC, N₁, hN₁, hred⟩ := reduced_stratum_projectedL2 H K (ε / 2) family hK (by positivity) hf
  obtain ⟨N₂, _, hdiv⟩ := sr_divisor_budget_of (ε / 12) (by positivity)
  refine ⟨C, hC, max N₁ N₂, by omega, ?_⟩
  intro X hX b q _ d v hb hfix hq hd hv
  have hd' := mem_divisorTriples.mpr hd
  have hq₀ := NeZero.pos q
  have hx : 0 < x X := by unfold x; exact_mod_cast (show 0 < X by omega)
  have hD : 0 < tripleProduct d := Nat.mul_pos
    (Nat.mul_pos (Nat.pos_of_dvd_of_pos hd.1 hq₀) (Nat.pos_of_dvd_of_pos hd.2.1 hq₀))
    (Nat.pos_of_dvd_of_pos hd.2.2 hq₀)
  let M := C * (q : ℝ) * (x X / (tripleProduct d : ℕ)) * deltaQ X q * x X ^ (ε / 2)
  have hM : 0 ≤ M := by dsimp [M, deltaQ]; positivity
  let T := refinedBox X q b d v
  have hft (t : DivisorTriple) : Continuous (T t) := by
    unfold T refinedBox
    split_ifs
    · exact continuous_maskedBox X b _ _
    · exact continuous_const
  have hbound (t : DivisorTriple) (ht : t ∈ divisorTriples q) :
      (∫ β in Set.Icc (-deltaQ X q) (deltaQ X q),
          ∑ a : (ZMod q)ˣ, ‖project (chart (T t) β) a‖ ^ 2) ≤ M := by
    obtain ⟨ht₀, ht₁, ht₂⟩ := mem_divisorTriples.mp ht
    let f := lcmTriple d t
    let w := lcmTriple v (quotientMask q t)
    have hfd : f ∈ divisorTriples q := mem_divisorTriples.mpr
      ⟨Nat.lcm_dvd hd.1 ht₀, Nat.lcm_dvd hd.2.1 ht₁, Nat.lcm_dvd hd.2.2 ht₂⟩
    have hw : w ∈ divisorTriples q := mem_divisorTriples.mpr
      ⟨Nat.lcm_dvd hv.1 (Nat.div_dvd_of_dvd ht₀), Nat.lcm_dvd hv.2.1 (Nat.div_dvd_of_dvd ht₁),
        Nat.lcm_dvd hv.2.2 (Nat.div_dvd_of_dvd ht₂)⟩
    by_cases hok : fixedCoprime q d.1 v.1 t.1 ∧ fixedCoprime q d.2.1 v.2.1 t.2.1 ∧
        fixedCoprime q d.2.2 v.2.2 t.2.2
    · have hT : T t = maskedBox X b f w := if_pos hok
      rw [hT]
      by_cases ha : f ∈ activeTriples b q
      · let h := q / q.gcd (tripleProduct f)
        have hh : 0 < h := Nat.div_pos (Nat.le_of_dvd hq₀ (Nat.gcd_dvd_left _ _))
          (Nat.gcd_pos_of_pos_left _ hq₀)
        let : NeZero h := ⟨hh.ne'⟩
        have hdf := mem_divisorTriples.mp hfd
        have hQ {j k z : ℕ} (hjq : j ∣ q) (hkq : k ∣ q) (hjk : j ∣ k)
            (hkf : k ∣ tripleProduct f) :
            h ∣ z.lcm (q / j) := by
          have hquot : q / k ∣ q / j := by
            apply (Nat.dvd_div_iff_mul_dvd hjq).mpr
            exact (Nat.mul_dvd_mul_right hjk (q / k)).trans (by rw [Nat.mul_div_cancel_left' hkq])
          exact (ds5_reduced_modulus_dvd hkq hkf).trans (hquot.trans (Nat.dvd_lcm_right _ _))
        have hmask : h ∣ w.1 ∧ h ∣ w.2.1 ∧ h ∣ w.2.2 := by
          refine ⟨hQ ht₀ hdf.1 (Nat.dvd_lcm_right _ _) ?_,
            hQ ht₁ hdf.2.1 (Nat.dvd_lcm_right _ _) ?_,
            hQ ht₂ hdf.2.2 (Nat.dvd_lcm_right _ _) ?_⟩
          · exact dvd_mul_of_dvd_left (dvd_mul_right f.1 f.2.1) f.2.2
          · exact dvd_mul_of_dvd_left (dvd_mul_left f.2.1 f.1) f.2.2
          · exact dvd_mul_left f.2.2 (f.1 * f.2.1)
        have hDle : tripleProduct d ≤ tripleProduct f := by
          have hj₀ : d.1 ≤ f.1 := Nat.le_of_dvd
            (Nat.pos_of_dvd_of_pos hdf.1 hq₀) (Nat.dvd_lcm_left _ _)
          have hj₁ : d.2.1 ≤ f.2.1 := Nat.le_of_dvd
            (Nat.pos_of_dvd_of_pos hdf.2.1 hq₀) (Nat.dvd_lcm_left _ _)
          have hj₂ : d.2.2 ≤ f.2.2 := Nat.le_of_dvd
            (Nat.pos_of_dvd_of_pos hdf.2.2 hq₀) (Nat.dvd_lcm_left _ _)
          exact Nat.mul_le_mul (Nat.mul_le_mul hj₀ hj₁) hj₂
        have hscale : x X / (tripleProduct f : ℕ) ≤ x X / (tripleProduct d : ℕ) :=
          div_le_div_of_nonneg_left hx.le (Nat.cast_pos.mpr hD) (Nat.cast_le.mpr hDle)
        refine (hred X (by omega) b q h f w hb hfix hq ha hw rfl hmask).trans ?_
        dsimp [M]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hscale (by positivity)) (by unfold deltaQ; positivity)) (by positivity)
      · rw [inactive_mask_zero X b q f w hfd ha]
        simpa [chart, project] using hM
    · have hT : T t = fun _ => 0 := if_neg hok
      rw [hT]
      simpa [chart, project] using hM
  have hI : ((divisorTriples q).card : ℝ) ^ (2 : ℕ) ≤ x X ^ (ε / 2) := by
    rw [card_divisorTriples, Nat.cast_pow, ← pow_mul]
    calc
      _ ≤ (x X ^ (ε / 12)) ^ (3 * 2 : ℕ) := by
        apply pow_le_pow_left₀ (Nat.cast_nonneg _)
        exact hdiv X (by omega) q hq₀ ((q_le_X (by omega) hq).trans (by omega))
      _ = _ := by rw [← Real.rpow_mul_natCast hx.le]; congr 1; norm_num; ring
  have heq : maskedBox X b d v = fun α => ∑ t ∈ divisorTriples q, T t α :=
    funext (maskedBox_eq_sum_refinement b d v hd')
  rw [heq]
  calc
    _ ≤ ((divisorTriples q).card : ℝ) ^ 2 * M :=
      projected_sum_arc_le (divisorTriples q) T (deltaQ X q) M hM (fun t _ => hft t) hbound
    _ ≤ x X ^ (ε / 2) * M := mul_le_mul_of_nonneg_right hI hM
    _ = _ := by
      dsimp [M, tripleProduct]
      rw [show ε = ε / 2 + ε / 2 by ring, Real.rpow_add hx]
      ring

end

end Goldbach.DoubleSieve5TypeI2Shell
