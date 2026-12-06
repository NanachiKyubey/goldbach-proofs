import Goldbach.DoubleSieve4ProfileMassCells

/-! # Double sieve 4 · A2m: iterated cell integrals with weights

`Tn X [(c₁, g₁), …, (c_k, g_k)] ψ v` is the iterated integral over `t₁, …, t_k ∈ [Z, x]` of
`∏ 1[cell tᵢ = cᵢ] gᵢ(sᵢ)/tᵢ · ψ(v + Σ w(tᵢ))`, `sᵢ = w(tᵢ) - cᵢ`. By `k` substitutions
`Tn ≤ (log x/641)^k · Sn [g₁, …, g_k] ψ (v + Σ cᵢ)` (`tn_le`). -/

namespace Goldbach

open MeasureTheory Set

noncomputable section

namespace Ds4Am

open DsA1

/-- Iterated cell integrals with weights. -/
def Tn (X : ℕ) : List (ℕ × (ℝ → ℝ)) → (ℝ → ℝ) → ℝ → ℝ
  | [], ψ => ψ
  | p :: r, ψ => fun v => ∫ t in zQ X..x X,
      cq X p.1 t / t * (p.2 (wq X t - p.1) * Tn X r ψ (v + wq X t))

lemma sn_bdm {ψ : ℝ → ℝ} (hψ : Bdm ψ) : ∀ gs : List (ℝ → ℝ), (∀ g ∈ gs, Wt g) → Bdm (Sn gs ψ)
  | [], _ => hψ
  | g :: r, h => mg_bdm (h g (List.mem_cons_self ..))
      (sn_bdm hψ r fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))

lemma sn_nonneg {ψ : ℝ → ℝ} (h0 : ∀ v, 0 ≤ ψ v) :
    ∀ gs : List (ℝ → ℝ), (∀ g ∈ gs, Wt g) → ∀ v, 0 ≤ Sn gs ψ v
  | [], _ => h0
  | g :: r, h => mg_nonneg (h g (List.mem_cons_self ..))
      (sn_nonneg h0 r fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))

/-- `k` substitutions. -/
theorem tn_le {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zQ X) (hZx : zQ X ≤ x X) {ψ : ℝ → ℝ}
    (hψ : Bdm ψ) (h0 : ∀ v, 0 ≤ ψ v) :
    ∀ cs : List (ℕ × (ℝ → ℝ)), (∀ p ∈ cs, Wt p.2) →
      Bdm (Tn X cs ψ) ∧ ∀ v, 0 ≤ Tn X cs ψ v ∧
        Tn X cs ψ v ≤ (Real.log (x X) / 641) ^ cs.length *
          Sn (cs.map Prod.snd) ψ (v + (cs.map fun p => (p.1 : ℝ)).sum)
  | [], _ => ⟨hψ, fun v => ⟨h0 v, by simp [Tn, Sn]⟩⟩
  | p :: r, hW => by
    have hWr : ∀ q ∈ r, Wt q.2 := fun q hq => hW q (List.mem_cons_of_mem _ hq)
    obtain ⟨hχ, hχb⟩ := tn_le hx hZ hZx hψ h0 r hWr
    have hg : Wt p.2 := hW p (List.mem_cons_self ..)
    have hL : 0 ≤ Real.log (x X) / 641 := div_nonneg (Real.log_nonneg hx.le) (by norm_num)
    have hgs : ∀ g ∈ r.map Prod.snd, Wt g := fun g hg' => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg'
      exact hWr q hq
    have hSr : Bdm (Sn (r.map Prod.snd) ψ) := sn_bdm hψ _ hgs
    obtain ⟨Cχ, hCχ⟩ := hχ.2
    set sr : ℝ := (r.map fun q => (q.1 : ℝ)).sum with hsr
    set L : ℝ := Real.log (x X) / 641 with hLdef
    have key : ∀ v, 0 ≤ Tn X (p :: r) ψ v ∧ Tn X (p :: r) ψ v ≤
        L ^ (r.length + 1) * Mg p.2 (Sn (r.map Prod.snd) ψ) (v + ((p.1 : ℝ) + sr)) := by
      intro v
      constructor
      · refine intervalIntegral.integral_nonneg hZx fun t ht => ?_
        have ht0 : 0 ≤ t := by linarith [ht.1]
        exact mul_nonneg (div_nonneg (cq_nonneg X _ t) ht0)
          (mul_nonneg (hg.2 _).1 (hχb _).1)
      · set G : ℝ → ℝ := fun w => p.2 (w - p.1) * Tn X r ψ (v + w) with hG
        have hGm : Measurable G :=
          (hg.1.comp (measurable_id.sub measurable_const)).mul
            (hχ.1.comp (measurable_const.add measurable_id))
        have hG0 : ∀ w, 0 ≤ G w := fun w => mul_nonneg (hg.2 _).1 (hχb _).1
        have hGC : ∀ w, G w ≤ Cχ := fun w => by
          calc G w ≤ 1 * Cχ := mul_le_mul (hg.2 _).2 ((le_abs_self _).trans (hCχ _))
                (hχb _).1 zero_le_one
            _ = Cχ := one_mul _
        have h1 := cell_step hx hZ hZx p.1 hGm hG0 hGC
        have hii1 : IntervalIntegrable (fun s : ℝ => G (p.1 + s)) volume 0 1 :=
          ii_of_bdd (M := Cχ) (hGm.comp (measurable_const.add measurable_id)) zero_le_one
            fun s _ => by rw [abs_of_nonneg (hG0 _)]; exact hGC _
        have hii2 := mg_ii hg (hSr.const_mul (L ^ r.length)) (v + ((p.1 : ℝ) + sr))
        have h2 : ∫ s in (0 : ℝ)..1, G (p.1 + s) ≤
            ∫ s in (0 : ℝ)..1, p.2 s * (L ^ r.length *
              Sn (r.map Prod.snd) ψ (v + ((p.1 : ℝ) + sr) + s)) := by
          refine intervalIntegral.integral_mono_on zero_le_one hii1 hii2 fun s _ => ?_
          show p.2 ((p.1 : ℝ) + s - p.1) * Tn X r ψ (v + ((p.1 : ℝ) + s)) ≤ _
          rw [add_sub_cancel_left]
          refine mul_le_mul_of_nonneg_left ?_ (hg.2 s).1
          have := (hχb (v + ((p.1 : ℝ) + s))).2
          rw [show v + ((p.1 : ℝ) + sr) + s = v + ((p.1 : ℝ) + s) + sr by ring]
          exact this
        have h3 : ∫ s in (0 : ℝ)..1, p.2 s * (L ^ r.length *
            Sn (r.map Prod.snd) ψ (v + ((p.1 : ℝ) + sr) + s)) =
            L ^ r.length * Mg p.2 (Sn (r.map Prod.snd) ψ) (v + ((p.1 : ℝ) + sr)) :=
          mg_const_mul p.2 (Sn (r.map Prod.snd) ψ) (L ^ r.length) _
        calc Tn X (p :: r) ψ v = ∫ t in zQ X..x X, cq X p.1 t / t * G (wq X t) := rfl
          _ ≤ L * ∫ s in (0 : ℝ)..1, G (p.1 + s) := h1
          _ ≤ L * (L ^ r.length * Mg p.2 (Sn (r.map Prod.snd) ψ) (v + ((p.1 : ℝ) + sr))) := by
              rw [← h3]; exact mul_le_mul_of_nonneg_left h2 hL
          _ = _ := by ring
    obtain ⟨C', hC'⟩ := (mg_bdm hg hSr).2
    refine ⟨⟨?_, L ^ (r.length + 1) * C', fun v => ?_⟩, fun v => ?_⟩
    · have hF : Measurable (fun q : ℝ × ℝ => cq X p.1 q.2 / q.2 *
          (p.2 (wq X q.2 - p.1) * Tn X r ψ (q.1 + wq X q.2))) :=
        (((measurable_cq X p.1).comp measurable_snd).div measurable_snd).mul
          ((hg.1.comp (((measurable_wq X).comp measurable_snd).sub measurable_const)).mul
            (hχ.1.comp (measurable_fst.add ((measurable_wq X).comp measurable_snd))))
      exact measurable_iLast (A := zQ X) (B := x X) hF
    · rw [abs_of_nonneg (key v).1]
      exact (key v).2.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC' _))
        (pow_nonneg hL _))
    · refine ⟨(key v).1, (key v).2.trans (le_of_eq ?_)⟩
      simp [Sn, hsr]

end Ds4Am

end

end Goldbach
