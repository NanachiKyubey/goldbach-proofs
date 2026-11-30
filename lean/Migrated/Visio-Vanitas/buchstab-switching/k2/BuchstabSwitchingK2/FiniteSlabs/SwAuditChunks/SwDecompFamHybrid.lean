import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwDecompFamBase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Switched Hybrid Sharp Family Remainder Bound & Dispatcher (`SwDecompFamHybrid.lean`)

Layer 4b of the switched analytic decomposition bridge:
1. Exact strip decomposition `swR_primeCharSum_eq_wR_sub_strips` (covering both `trans > 0`
   1-strip and `trans = 0` 2-strip cases) and `hybrid_R_l2_min_bound`.
2. Generic branch spectral bound `hybrid_branch_spec_bound` instantiating
   `hybrid_branch_spectral_integral_le` + `evalHybridBranch_sound` for both `br0` (`q0`, `0/1/2`)
   and `br1` (`qh`, `2/3/4`).
3. Complete `build_familyAnalyticHyp_hybrid` and unified dispatcher `build_familyAnalyticHyp`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open scoped BigOperators Classical Topology
open Complex MeasureTheory Set Filter

noncomputable section

/-! ## Section 1: Strip Decomposition & `L²` Min Bound for `.hybrid` Sharp -/

/-- Exact strip difference sum for a sharp `.hybrid` family: left strip when `trans > 0`,
    left + right strips when `trans = 0`. -/
def swHybridStripSum (N : ℕ) (sp : QrCertSpec) (wR : EnvWin) {d : ℕ}
    (χ : DirichletCharacter ℂ d) (t : ℝ) : ℂ :=
  let wFn : ℕ → ℝ := fun r =>
    trapezoidWindow wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val (Real.log (r : ℝ))
  let leftS := primeCharSum (swSharpPrimes N (sp.rLo.val - sp.midRamp.val) sp.rLo.val) wFn χ t
  if sp.trans.isPos then leftS
  else leftS + primeCharSum (swSharpPrimes N sp.rHi.val (sp.rHi.val + sp.midRamp.val)) wFn χ t

theorem swR_primeCharSum_eq_wR_sub_strips {N d : ℕ} {sp : QrCertSpec} {wR : EnvWin}
    (ha : wR.2.1.val = sp.rLo.val) (hb : wR.2.2.1.val = sp.rHi.val)
    (hwLo : wR.2.2.2.1.val = sp.midRamp.val)
    (hwHi : wR.2.2.2.2.val = if sp.trans.isPos then sp.trans.val else sp.midRamp.val)
    (hrLe : sp.rLo.val ≤ sp.rHi.val) (hmr : 0 < sp.midRamp.val)
    (χ : DirichletCharacter ℂ d) (t : ℝ) :
    primeCharSum (swRPrimes N sp) (swRWeight sp) χ t =
      primeCharSum (swTrapPrimes N wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val)
        (fun r => trapezoidWindow wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val (Real.log (r : ℝ))) χ t -
      swHybridStripSum N sp wR χ t := by
  set wFn : ℕ → ℝ := fun r =>
    trapezoidWindow wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val (Real.log (r : ℝ))
  set L := swSharpPrimes N (sp.rLo.val - sp.midRamp.val) sp.rLo.val
  set M := swRPrimes N sp
  set R := swSharpPrimes N sp.rHi.val (sp.rHi.val + sp.midRamp.val)
  set W := swTrapPrimes N wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val
  have hLM_disj : Disjoint L M := Finset.disjoint_left.mpr fun r h1 h2 => by
    have hle := (mem_swSharpPrimes_iff.mp h1).2.2.2
    have hgt := (mem_swSharpPrimes_iff.mp h2).2.2.1
    linarith
  have hM_wt : ∀ r ∈ M, wFn r = swRWeight sp r := fun r hr => by
    obtain ⟨_, _, hlo, hhi⟩ := mem_swSharpPrimes_log_iff.mp hr
    dsimp [wFn]
    rw [ha, hb, hwLo, hwHi]
    unfold trapezoidWindow swRWeight swTaperWeight effTransVal
    cases htr : sp.trans.isPos
    · simp only [effTransVal, htr, Bool.false_eq_true, ↓reduceIte, lt_self_iff_false, add_zero] at hhi ⊢
      have hru : rampUp (sp.rLo.val - sp.midRamp.val) sp.midRamp.val (Real.log (r : ℝ)) = 1 :=
        rampUp_eq_one_of_ge hmr (by linarith)
      have hrd : rampDown sp.rHi.val sp.midRamp.val (Real.log (r : ℝ)) = 1 :=
        rampDown_eq_one_of_le (by linarith)
      rw [hru, hrd, one_mul]
    · have htp : 0 < sp.trans.val := RatQ.isPos_val htr
      simp only [↓reduceIte, htp] at hhi ⊢
      have hru : rampUp (sp.rLo.val - sp.midRamp.val) sp.midRamp.val (Real.log (r : ℝ)) = 1 :=
        rampUp_eq_one_of_ge hmr (by linarith)
      rw [hru, one_mul]
  have hsum_M : primeCharSum M wFn χ t = primeCharSum M (swRWeight sp) χ t := by
    unfold primeCharSum
    refine Finset.sum_congr rfl fun r hr => by rw [hM_wt r hr]
  unfold swHybridStripSum
  cases htr : sp.trans.isPos
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hMR_disj : Disjoint M R := Finset.disjoint_left.mpr fun r h1 h2 => by
      have hle : (r : ℝ) ≤ Real.exp sp.rHi.val := by
        have := (mem_swSharpPrimes_iff.mp h1).2.2.2
        simpa [effTransVal, htr] using this
      have hgt := (mem_swSharpPrimes_iff.mp h2).2.2.1
      linarith
    have hLR_disj : Disjoint L R := Finset.disjoint_left.mpr fun r h1 h2 => by
      have hle := (mem_swSharpPrimes_iff.mp h1).2.2.2
      have hgt := (mem_swSharpPrimes_iff.mp h2).2.2.1
      have hexp : Real.exp sp.rLo.val ≤ Real.exp sp.rHi.val := Real.exp_le_exp.mpr hrLe
      linarith
    have hW_eq : W = L ∪ M ∪ R := by
      ext r
      simp only [W, L, M, R, swTrapPrimes, swRPrimes, effTransVal, htr, Bool.false_eq_true, ↓reduceIte,
        add_zero, Finset.mem_union, mem_swSharpPrimes_iff, ha, hb, hwLo, hwHi]
      constructor
      · rintro ⟨hpr, hnd, hgt, hle⟩
        by_cases h1 : (r : ℝ) ≤ Real.exp sp.rLo.val
        · exact Or.inl (Or.inl ⟨hpr, hnd, hgt, h1⟩)
        · by_cases h2 : (r : ℝ) ≤ Real.exp sp.rHi.val
          · exact Or.inl (Or.inr ⟨hpr, hnd, lt_of_not_ge h1, h2⟩)
          · exact Or.inr ⟨hpr, hnd, lt_of_not_ge h2, hle⟩
      · rintro ((⟨hpr, hnd, hgt, hle⟩ | ⟨hpr, hnd, hgt, hle⟩) | ⟨hpr, hnd, hgt, hle⟩)
        · exact ⟨hpr, hnd, hgt, hle.trans (Real.exp_le_exp.mpr (by linarith))⟩
        · exact ⟨hpr, hnd, (Real.exp_lt_exp.mpr (by linarith)).trans hgt,
            hle.trans (Real.exp_le_exp.mpr (by linarith))⟩
        · exact ⟨hpr, hnd, (Real.exp_lt_exp.mpr (by linarith)).trans hgt, hle⟩
    have hsplit : primeCharSum W wFn χ t =
        primeCharSum L wFn χ t + primeCharSum M wFn χ t + primeCharSum R wFn χ t := by
      unfold primeCharSum
      rw [hW_eq, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hLR_disj, hMR_disj⟩),
        Finset.sum_union hLM_disj]
    rw [hsplit, hsum_M]; ring
  · simp only [↓reduceIte]
    have htp : 0 < sp.trans.val := RatQ.isPos_val htr
    have hW_eq : W = L ∪ M := by
      ext r
      simp only [W, L, M, swTrapPrimes, swRPrimes, effTransVal, htr, ↓reduceIte,
        Finset.mem_union, mem_swSharpPrimes_iff, ha, hb, hwLo, hwHi]
      constructor
      · rintro ⟨hpr, hnd, hgt, hle⟩
        by_cases h1 : (r : ℝ) ≤ Real.exp sp.rLo.val
        · exact Or.inl ⟨hpr, hnd, hgt, h1⟩
        · exact Or.inr ⟨hpr, hnd, lt_of_not_ge h1, hle⟩
      · rintro (⟨hpr, hnd, hgt, hle⟩ | ⟨hpr, hnd, hgt, hle⟩)
        · exact ⟨hpr, hnd, hgt, hle.trans (Real.exp_le_exp.mpr (by linarith))⟩
        · exact ⟨hpr, hnd, (Real.exp_lt_exp.mpr (by linarith)).trans hgt, hle⟩
    have hsplit : primeCharSum W wFn χ t = primeCharSum L wFn χ t + primeCharSum M wFn χ t := by
      unfold primeCharSum; rw [hW_eq, Finset.sum_union hLM_disj]
    rw [hsplit, hsum_M]; ring

/-- Extract strip `L²` bounds `(e0, e1)` from `QrEntryValid` and bound `√(avg(swHybridStripSum))`. -/
theorem hybrid_strip_l2_bound (prim : Bool) {k N : ℕ} {sp : QrCertSpec} {mp idx : ℕ} {wR : EnvWin}
    (heven : Even N) (hQr : QrEntryValid k)
    (hget : (qrTreeOfChunk k).get idx = some (sp, mp))
    (hstrips : sp.checkStrips = true)
    (_hwLo : wR.2.2.2.1.val = sp.midRamp.val)
    (_hwHi : wR.2.2.2.2.val = if sp.trans.isPos then sp.trans.val else sp.midRamp.val) :
    ∃ e0 e1 : ℝ, 0 ≤ e0 ∧ 0 ≤ e1 ∧
      (∀ qr, (chunkQrTabOf k).get idx = some qr → SciHi.MemUpper e0 qr.e0 ∧ SciHi.MemUpper e1 qr.e1) ∧
      ∀ {U_h D_t : Finset ℕ},
        (∀ ℓ ∈ U_h, ℓ.Prime) → (∀ ℓ ∈ U_h, 3 ≤ ℓ) →
        (∀ ℓ ∈ D_t, ℓ.Prime) → (∀ ℓ ∈ D_t, 3 ≤ ℓ) →
        Disjoint U_h D_t →
        (∀ r ∈ swSharpPrimes N (sp.rLo.val - sp.midRamp.val) sp.rLo.val,
          Nat.Coprime r ((∏ ℓ ∈ U_h, ℓ) * (∏ ℓ ∈ D_t, ℓ))) →
        (sp.trans.isPos = false → ∀ r ∈ swSharpPrimes N sp.rHi.val (sp.rHi.val + sp.midRamp.val),
          Nat.Coprime r ((∏ ℓ ∈ U_h, ℓ) * (∏ ℓ ∈ D_t, ℓ))) →
        ∀ t : ℝ,
          let u_h := ∏ ℓ ∈ U_h, ℓ
          let d_t := ∏ ℓ ∈ D_t, ℓ
          let avg := (1 / ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)))) *
            ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
              ∑ χ_t : DirichletCharacter ℂ d_t,
                ‖swHybridStripSum N sp wR (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2
          Real.sqrt avg ≤
            Real.sqrt (effDiagFactor prim U_h) * e0 +
            Real.sqrt (effSpaceFactor prim U_h / (d_t : ℝ)) * e1 := by
  obtain ⟨qr0, hqr0, _, _, hstr⟩ := hQr idx sp mp hget
  have hst := hstr hstrips
  set wFn : ℕ → ℝ := fun r =>
    trapezoidWindow wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val (Real.log (r : ℝ))
  have hwFn_nn : ∀ r, 0 ≤ wFn r := fun r => trapezoidWindow_nonneg _ _ _ _ _
  have hwFn_le1 : ∀ r, wFn r ≤ 1 := fun r => trapezoidWindow_le_one _ _ _ _ _
  cases htr : sp.trans.isPos
  · simp only [htr, Bool.false_eq_true, ↓reduceIte] at hst
    obtain ⟨d1, o1, d2, o2, hbd1, hbd2, he0M, he1M⟩ := hst
    refine ⟨d1 + d2, o1 + o2, add_nonneg hbd1.1 hbd2.1, add_nonneg hbd1.2.1 hbd2.2.1, ?_, ?_⟩
    · intro qr hqr; rw [hqr0] at hqr; injection hqr with h; subst h; exact ⟨he0M, he1M⟩
    · intro U_h D_t hUh_pr hUh3 hDt_pr hDt3 hdisj hcopL hcopR t
      dsimp only
      set φ_u := ∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)
      set φ_d := ∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)
      set S_char := ((Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ U_h, ℓ))).filter (·.IsPrimitive)) ×ˢ
        (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ D_t, ℓ)))
      have hphi_u : 0 < φ_u := Finset.prod_pos fun ℓ hℓ => by
        have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hUh3 ℓ hℓ
        linarith
      have hphi_d : 0 < φ_d := Finset.prod_pos fun ℓ hℓ => by
        have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hDt3 ℓ hℓ
        linarith
      have hbd1' : DecompPrimeL2Bounds (swSharpPrimes N (sp.rLo.val - sp.midRamp.val) sp.rLo.val) wFn d1 o1 :=
        hbd1.mono_subset (swSharpPrimes_subset_swOddSharpPrimes heven _ _) (fun r _ => hwFn_nn r)
          (fun r _ => hwFn_le1 r) (fun _ _ => zero_le_one)
      have hbd2' : DecompPrimeL2Bounds (swSharpPrimes N sp.rHi.val (sp.rHi.val + sp.midRamp.val)) wFn d2 o2 :=
        hbd2.mono_subset (swSharpPrimes_subset_swOddSharpPrimes heven _ _) (fun r _ => hwFn_nn r)
          (fun r _ => hwFn_le1 r) (fun _ _ => zero_le_one)
      have hl1 := decompPrimeL2Bounds_to_mixed_l2 prim hUh_pr hUh3 hDt_pr hDt3 hdisj
        (fun r hr => (mem_swSharpPrimes_iff.mp hr).1.pos) hcopL (fun r _ => hwFn_nn r) hbd1' t
      have hl2 := decompPrimeL2Bounds_to_mixed_l2 prim hUh_pr hUh3 hDt_pr hDt3 hdisj
        (fun r hr => (mem_swSharpPrimes_iff.mp hr).1.pos) (hcopR rfl) (fun r _ => hwFn_nn r) hbd2' t
      dsimp only at hl1 hl2
      have htri :
          Real.sqrt (∑ idx ∈ S_char, ‖swHybridStripSum N sp wR (coprimeDirichletCharMul idx.1 idx.2) t‖ ^ 2) ≤
          Real.sqrt (∑ idx ∈ S_char, ‖primeCharSum (swSharpPrimes N (sp.rLo.val - sp.midRamp.val) sp.rLo.val) wFn (coprimeDirichletCharMul idx.1 idx.2) t‖ ^ 2) +
          Real.sqrt (∑ idx ∈ S_char, ‖primeCharSum (swSharpPrimes N sp.rHi.val (sp.rHi.val + sp.midRamp.val)) wFn (coprimeDirichletCharMul idx.1 idx.2) t‖ ^ 2) := by
        have hle1 : ∑ idx ∈ S_char, ‖swHybridStripSum N sp wR (coprimeDirichletCharMul idx.1 idx.2) t‖ ^ 2 ≤
            ∑ idx ∈ S_char, (‖primeCharSum (swSharpPrimes N (sp.rLo.val - sp.midRamp.val) sp.rLo.val) wFn (coprimeDirichletCharMul idx.1 idx.2) t‖ +
              ‖primeCharSum (swSharpPrimes N sp.rHi.val (sp.rHi.val + sp.midRamp.val)) wFn (coprimeDirichletCharMul idx.1 idx.2) t‖) ^ 2 := by
          refine Finset.sum_le_sum fun idx _ => ?_
          unfold swHybridStripSum; simp only [htr, Bool.false_eq_true, ↓reduceIte]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
        exact (Real.sqrt_le_sqrt hle1).trans
          (finset_minkowski_add_sqrt S_char _ _ (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _))
      have hsc_nn : 0 ≤ 1 / (φ_u * φ_d) := by positivity
      have hprod_eq : ∀ g : (DirichletCharacter ℂ (∏ ℓ ∈ U_h, ℓ)) → (DirichletCharacter ℂ (∏ ℓ ∈ D_t, ℓ)) → ℝ,
          (∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ U_h, ℓ))).filter (·.IsPrimitive),
            ∑ χ_t : DirichletCharacter ℂ (∏ ℓ ∈ D_t, ℓ), g ψ_h χ_t) =
          ∑ idx ∈ S_char, g idx.1 idx.2 := fun g => (Finset.sum_product _ _ (fun idx => g idx.1 idx.2)).symm
      rw [hprod_eq, Real.sqrt_mul hsc_nn]
      rw [hprod_eq, Real.sqrt_mul hsc_nn] at hl1 hl2
      calc Real.sqrt (1 / (φ_u * φ_d)) * Real.sqrt (∑ idx ∈ S_char, ‖swHybridStripSum N sp wR (coprimeDirichletCharMul idx.1 idx.2) t‖ ^ 2)
          ≤ Real.sqrt (1 / (φ_u * φ_d)) *
              (Real.sqrt (∑ idx ∈ S_char, ‖primeCharSum (swSharpPrimes N (sp.rLo.val - sp.midRamp.val) sp.rLo.val) wFn (coprimeDirichletCharMul idx.1 idx.2) t‖ ^ 2) +
               Real.sqrt (∑ idx ∈ S_char, ‖primeCharSum (swSharpPrimes N sp.rHi.val (sp.rHi.val + sp.midRamp.val)) wFn (coprimeDirichletCharMul idx.1 idx.2) t‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _)
        _ = Real.sqrt (1 / (φ_u * φ_d)) * Real.sqrt (∑ idx ∈ S_char, ‖primeCharSum (swSharpPrimes N (sp.rLo.val - sp.midRamp.val) sp.rLo.val) wFn (coprimeDirichletCharMul idx.1 idx.2) t‖ ^ 2) +
            Real.sqrt (1 / (φ_u * φ_d)) * Real.sqrt (∑ idx ∈ S_char, ‖primeCharSum (swSharpPrimes N sp.rHi.val (sp.rHi.val + sp.midRamp.val)) wFn (coprimeDirichletCharMul idx.1 idx.2) t‖ ^ 2) := by ring
        _ ≤ (Real.sqrt (effDiagFactor prim U_h) * d1 + Real.sqrt (effSpaceFactor prim U_h / ((∏ ℓ ∈ D_t, ℓ : ℕ) : ℝ)) * o1) +
            (Real.sqrt (effDiagFactor prim U_h) * d2 + Real.sqrt (effSpaceFactor prim U_h / ((∏ ℓ ∈ D_t, ℓ : ℕ) : ℝ)) * o2) :=
            add_le_add hl1 hl2
        _ = Real.sqrt (effDiagFactor prim U_h) * (d1 + d2) +
            Real.sqrt (effSpaceFactor prim U_h / ((∏ ℓ ∈ D_t, ℓ : ℕ) : ℝ)) * (o1 + o2) := by ring
  · simp only [htr, ↓reduceIte] at hst
    obtain ⟨e0, e1, hbd, he0M, he1M⟩ := hst
    refine ⟨e0, e1, hbd.1, hbd.2.1, ?_, ?_⟩
    · intro qr hqr; rw [hqr0] at hqr; injection hqr with h; subst h; exact ⟨he0M, he1M⟩
    · intro U_h D_t hUh_pr hUh3 hDt_pr hDt3 hdisj hcopL _ t
      dsimp only
      have hbd' : DecompPrimeL2Bounds (swSharpPrimes N (sp.rLo.val - sp.midRamp.val) sp.rLo.val) wFn e0 e1 :=
        hbd.mono_subset (swSharpPrimes_subset_swOddSharpPrimes heven _ _) (fun r _ => hwFn_nn r)
          (fun r _ => hwFn_le1 r) (fun _ _ => zero_le_one)
      have hl := decompPrimeL2Bounds_to_mixed_l2 prim hUh_pr hUh3 hDt_pr hDt3 hdisj
        (fun r hr => (mem_swSharpPrimes_iff.mp hr).1.pos) hcopL (fun r _ => hwFn_nn r) hbd' t
      simpa only [swHybridStripSum, htr, ↓reduceIte] using hl

/-- Upper bound on the character count ratio `S_char.card / (φ_u * φ_d) ≤ effDiagFactor prim U_h`. -/
private lemma card_prim_char_div_le_effDiag (prim : Bool) {U_h D_t : Finset ℕ}
    (hUh_pr : ∀ ℓ ∈ U_h, ℓ.Prime) (hUh3 : ∀ ℓ ∈ U_h, 3 ≤ ℓ)
    (hDt_pr : ∀ ℓ ∈ D_t, ℓ.Prime) (hDt3 : ∀ ℓ ∈ D_t, 3 ≤ ℓ) :
    let u_h := ∏ ℓ ∈ U_h, ℓ
    let d_t := ∏ ℓ ∈ D_t, ℓ
    let S_char := ((Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive)) ×ˢ
      (Finset.univ : Finset (DirichletCharacter ℂ d_t))
    (1 / ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)))) * (S_char.card : ℝ) ≤
      effDiagFactor prim U_h := by
  intro u_h d_t S_char
  have hd_pos : 0 < d_t := Finset.prod_pos fun ℓ hℓ => (hDt_pr ℓ hℓ).pos
  have : NeZero d_t := ⟨hd_pos.ne'⟩
  have hphi_u : 0 < ∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1) := Finset.prod_pos fun ℓ hℓ => by
    have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hUh3 ℓ hℓ
    linarith
  have hphi_d : 0 < ∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1) := Finset.prod_pos fun ℓ hℓ => by
    have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hDt3 ℓ hℓ
    linarith
  have hcard_dt : ((Finset.univ : Finset (DirichletCharacter ℂ d_t)).card : ℝ) = ∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1) := by
    have h1 : Fintype.card (DirichletCharacter ℂ d_t) = Nat.totient d_t := by
      obtain ⟨e⟩ := DirichletCharacter.mulEquiv_units (R := ℂ) (n := d_t)
      rw [Fintype.card_congr e.toEquiv, ZMod.card_units_eq_totient]
    rw [Finset.card_univ, h1, totient_prod_primes_sw D_t hDt_pr]
  have hcard_S : (S_char.card : ℝ) = (∏ ℓ ∈ U_h, ((ℓ : ℝ) - 2)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)) := by
    rw [Finset.card_product, Nat.cast_mul, card_primitive_char_prod_primes U_h hUh_pr, hcard_dt]
  rw [hcard_S]
  have hdiv : (1 / ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)))) *
      ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 2)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1))) =
      (∏ ℓ ∈ U_h, ((ℓ : ℝ) - 2)) / (∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) := by
    field_simp [hphi_u.ne', hphi_d.ne']
  rw [hdiv]
  cases prim with
  | true =>
    unfold effDiagFactor primDiagFactor
    simp only [↓reduceIte, Finset.prod_div_distrib, le_rfl]
  | false =>
    unfold effDiagFactor
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [div_le_one hphi_u]
    have hple : ∀ (s : Finset ℕ), (∀ ℓ ∈ s, 3 ≤ ℓ) →
        ∏ ℓ ∈ s, ((ℓ : ℝ) - 2) ≤ ∏ ℓ ∈ s, ((ℓ : ℝ) - 1) := fun s => by
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have ha3 : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hs a (Finset.mem_insert_self a s)
        have hsnn : 0 ≤ ∏ ℓ ∈ s, ((ℓ : ℝ) - 2) := Finset.prod_nonneg fun ℓ hℓ => by
          have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hs ℓ (Finset.mem_insert_of_mem hℓ)
          linarith
        exact mul_le_mul (by linarith) (ih fun ℓ hℓ => hs ℓ (Finset.mem_insert_of_mem hℓ)) hsnn (by linarith)
    exact hple U_h hUh3

/-! ## Section 2: Generic Branch Spectral Integrability & Bound (`hybrid_branch_spec_bound`) -/

private lemma integrableOn_K_mul_polyLog_Ioi (mode : WeightMode) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ioi (0 : ℝ)))
    (hg_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g t)
    {A B C : ℝ} (hbd : ∀ t ∈ Ioi (0 : ℝ), g t ≤ A + B * Real.log (4 + t) + C * Real.log (4 + t) ^ 2) :
    IntegrableOn (fun t : ℝ => swMellinKerNorm mode t * g t) (Ioi (0 : ℝ)) volume := by
  have hdom : IntegrableOn (fun t : ℝ =>
      A * swMellinKerNorm mode t +
      B * (Real.log (4 + t) * swMellinKerNorm mode t) +
      C * (Real.log (4 + t) ^ 2 * swMellinKerNorm mode t)) (Ioi (0 : ℝ)) volume :=
    (((integrableOn_swMellinKerNorm_Ioi mode).const_mul A).add
      ((integrableOn_log_mul_swMellinKerNorm_Ioi mode).const_mul B)).add
      ((integrableOn_log_sq_mul_swMellinKerNorm_Ioi mode).const_mul C)
  have haesm : AEStronglyMeasurable (fun t : ℝ => swMellinKerNorm mode t * g t) (volume.restrict (Ioi (0 : ℝ))) :=
    ((continuous_swMellinKerNorm mode).continuousOn.mul hg_cont).aestronglyMeasurable measurableSet_Ioi
  refine hdom.mono' haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg (swMellinKerNorm_nonneg mode t) (hg_nn t ht))]
  calc swMellinKerNorm mode t * g t
      ≤ swMellinKerNorm mode t * (A + B * Real.log (4 + t) + C * Real.log (4 + t) ^ 2) :=
        mul_le_mul_of_nonneg_left (hbd t ht) (swMellinKerNorm_nonneg mode t)
    _ = A * swMellinKerNorm mode t +
        B * (Real.log (4 + t) * swMellinKerNorm mode t) +
        C * (Real.log (4 + t) ^ 2 * swMellinKerNorm mode t) := by ring

private lemma integrable_even_of_Ioi {f : ℝ → ℝ} (heven : ∀ t, f (-t) = f t)
    (hioi : IntegrableOn f (Ioi (0 : ℝ)) volume) :
    Integrable f volume := by
  have hzero : IntegrableOn f ({0} : Set ℝ) volume := by
    rw [IntegrableOn, Measure.restrict_eq_zero.mpr (measure_singleton 0)]
    exact integrable_zero_measure
  have hici : IntegrableOn f (Ici (0 : ℝ)) volume := by
    have hun : ({0} : Set ℝ) ∪ Ioi (0 : ℝ) = Ici (0 : ℝ) := by
      ext t; simp [le_iff_eq_or_lt, eq_comm]
    rw [← hun]; exact hzero.union hioi
  have hiic : IntegrableOn f (Iic (0 : ℝ)) volume := by
    have h := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := f) (s := Ici (0 : ℝ)) |>.mpr hici
    have hpre : Neg.neg ⁻¹' Ici (0 : ℝ) = Iic (0 : ℝ) := by ext t; simp
    rw [hpre] at h
    exact h.congr_fun (fun t _ => heven t) measurableSet_Iic
  have hu : IntegrableOn f (Iic (0 : ℝ) ∪ Ioi (0 : ℝ)) volume := hiic.union hioi
  rw [Set.Iic_union_Ioi, integrableOn_univ] at hu
  exact hu

private lemma continuous_finset_sum_hyb {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t : ℝ => ∑ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hpt : (fun t : ℝ => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hpt]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma hybrid_branch_eval_encl
    {grids : SharedPrimeGrids} {k : ℕ} {c : FiniteCellCert} {g : SwitchGroupCert}
    {br : HybridBranch} {r1Sci e1Sci qScale : SciHi}
    {mBase mQuart mHalfBr : SciHi × SciHi}
    {qVal diagVal r1Val e1Val m0v l0v mQv lQv mHv lHv : ℝ}
    {c_s0 s_s0 f_s0 c_sQ s_sQ f_sQ c_sH s_sH f_sH : ℝ}
    {c_r0 s_r0 f_r0 c_sD0 s_sD0 f_sD0 c_rQ s_rQ f_rQ c_sDQ s_sDQ f_sDQ : ℝ}
    {e_s0 e_sQ e_sH e_r0 e_sD0 e_rQ e_sDQ : SciHi × SciHi × SciHi}
    (hsi : 0 < c.stepInv) (hkm : checkKernelMomentsCert grids = true)
    (hq0 : 0 ≤ qVal) (hd0 : 0 ≤ diagVal) (hr10 : 0 ≤ r1Val) (he10 : 0 ≤ e1Val)
    (hm00 : 0 ≤ m0v) (hl00 : 0 ≤ l0v) (hmQ0 : 0 ≤ mQv) (hlQ0 : 0 ≤ lQv) (hmH0 : 0 ≤ mHv) (hlH0 : 0 ≤ lHv)
    (hc_s0 : 0 ≤ c_s0) (hs_s0 : 0 ≤ s_s0) (hf_s0 : 0 ≤ f_s0)
    (hc_sQ : 0 ≤ c_sQ) (hs_sQ : 0 ≤ s_sQ) (hf_sQ : 0 ≤ f_sQ)
    (hc_sH : 0 ≤ c_sH) (hs_sH : 0 ≤ s_sH) (hf_sH : 0 ≤ f_sH)
    (hc_r0 : 0 ≤ c_r0) (hs_r0 : 0 ≤ s_r0) (hf_r0 : 0 ≤ f_r0)
    (hc_sD0 : 0 ≤ c_sD0) (hs_sD0 : 0 ≤ s_sD0) (hf_sD0 : 0 ≤ f_sD0)
    (hc_rQ : 0 ≤ c_rQ) (hs_rQ : 0 ≤ s_rQ) (hf_rQ : 0 ≤ f_rQ)
    (hc_sDQ : 0 ≤ c_sDQ) (hs_sDQ : 0 ≤ s_sDQ) (hf_sDQ : 0 ≤ f_sDQ)
    (hqM : SciHi.MemUpper qVal qScale) (hr1M : SciHi.MemUpper r1Val r1Sci) (he1M : SciHi.MemUpper e1Val e1Sci)
    (hM0 : SciHi.MemUpper m0v mBase.1) (hL0 : SciHi.MemUpper l0v mBase.2)
    (hMQ : SciHi.MemUpper mQv mQuart.1) (hLQ : SciHi.MemUpper lQv mQuart.2)
    (hMH : SciHi.MemUpper mHv mHalfBr.1) (hLH : SciHi.MemUpper lHv mHalfBr.2)
    (he_s0 : (envTabOfChunk k).get (unpack7 br.idxPack).1 = some e_s0)
    (hM_s0 : SciHi.MemUpper c_s0 e_s0.1 ∧ SciHi.MemUpper s_s0 e_s0.2.1 ∧ SciHi.MemUpper f_s0 e_s0.2.2)
    (he_sQ : (envTabOfChunk k).get (unpack7 br.idxPack).2.1 = some e_sQ)
    (hM_sQ : SciHi.MemUpper c_sQ e_sQ.1 ∧ SciHi.MemUpper s_sQ e_sQ.2.1 ∧ SciHi.MemUpper f_sQ e_sQ.2.2)
    (he_sH : (envTabOfChunk k).get (unpack7 br.idxPack).2.2.1 = some e_sH)
    (hM_sH : SciHi.MemUpper c_sH e_sH.1 ∧ SciHi.MemUpper s_sH e_sH.2.1 ∧ SciHi.MemUpper f_sH e_sH.2.2)
    (he_r0 : (envTabOfChunk k).get (unpack7 br.idxPack).2.2.2.1 = some e_r0)
    (hM_r0 : SciHi.MemUpper c_r0 e_r0.1 ∧ SciHi.MemUpper s_r0 e_r0.2.1 ∧ SciHi.MemUpper f_r0 e_r0.2.2)
    (he_sD0 : (envTabOfChunk k).get (unpack7 br.idxPack).2.2.2.2.1 = some e_sD0)
    (hM_sD0 : SciHi.MemUpper c_sD0 e_sD0.1 ∧ SciHi.MemUpper s_sD0 e_sD0.2.1 ∧ SciHi.MemUpper f_sD0 e_sD0.2.2)
    (he_rQ : (envTabOfChunk k).get (unpack7 br.idxPack).2.2.2.2.2.1 = some e_rQ)
    (hM_rQ : SciHi.MemUpper c_rQ e_rQ.1 ∧ SciHi.MemUpper s_rQ e_rQ.2.1 ∧ SciHi.MemUpper f_rQ e_rQ.2.2)
    (he_sDQ : (envTabOfChunk k).get (unpack7 br.idxPack).2.2.2.2.2.2 = some e_sDQ)
    (hM_sDQ : SciHi.MemUpper c_sDQ e_sDQ.1 ∧ SciHi.MemUpper s_sDQ e_sDQ.2.1 ∧ SciHi.MemUpper f_sDQ e_sDQ.2.2)
    (diagFactor outSci : SciHi) (hdM : SciHi.MemUpper diagVal diagFactor)
    (hev : evalHybridBranch grids (envTabOfChunk k) c.mode g.cap c.stepInv
      diagFactor r1Sci e1Sci qScale mBase mQuart mHalfBr br = some outSci) :
    let km := swKernelMomTuple c.mode
    let s0Val := singleEnvReal km.1 km.2.1 km.2.2.2 c_s0 s_s0 f_s0 m0v l0v
    let sQVal := singleEnvReal km.1 km.2.1 km.2.2.2 c_sQ s_sQ f_sQ mQv lQv
    let sHVal := singleEnvReal km.1 km.2.1 km.2.2.2 c_sH s_sH f_sH mHv lHv
    let d0Val := doubleEnvReal km.1 km.2.1 km.2.2.1 km.2.2.2 c_r0 s_r0 f_r0 c_sD0 s_sD0 f_sD0 m0v l0v ((g.cap : ℝ) / (c.stepInv : ℝ))
    let dQVal := doubleEnvReal km.1 km.2.1 km.2.2.1 km.2.2.2 c_rQ s_rQ f_rQ c_sDQ s_sDQ f_sDQ mQv lQv ((g.cap : ℝ) / (c.stepInv : ℝ))
    SciHi.MemUpper (qVal * ((diagVal * s0Val + e1Val * sHVal) +
      min (r1Val * sHVal) (min d0Val (Real.sqrt ((r1Val * sQVal) * dQVal))))) outSci := by
  dsimp only
  dsimp only [unpack7] at he_s0 he_sQ he_sH he_r0 he_sD0 he_rQ he_sDQ
  have hkm_sp := swKernelMomTuple_spec c.mode
  have hkmE := swKernelMomTuple_encl c.mode hkm
  set km := swKernelMomTuple c.mode
  have hs00 : 0 ≤ singleEnvReal km.1 km.2.1 km.2.2.2 c_s0 s_s0 f_s0 m0v l0v :=
    div_nonneg (by have := hkm_sp.1; have := hkm_sp.2.1; have := hkm_sp.2.2.2.1; positivity) Real.pi_pos.le
  have hsQ0 : 0 ≤ singleEnvReal km.1 km.2.1 km.2.2.2 c_sQ s_sQ f_sQ mQv lQv :=
    div_nonneg (by have := hkm_sp.1; have := hkm_sp.2.1; have := hkm_sp.2.2.2.1; positivity) Real.pi_pos.le
  have hsH0 : 0 ≤ singleEnvReal km.1 km.2.1 km.2.2.2 c_sH s_sH f_sH mHv lHv :=
    div_nonneg (by have := hkm_sp.1; have := hkm_sp.2.1; have := hkm_sp.2.2.2.1; positivity) Real.pi_pos.le
  have hd00 : 0 ≤ doubleEnvReal km.1 km.2.1 km.2.2.1 km.2.2.2 c_r0 s_r0 f_r0 c_sD0 s_sD0 f_sD0 m0v l0v ((g.cap : ℝ) / (c.stepInv : ℝ)) :=
    div_nonneg (by have := hkm_sp.1; have := hkm_sp.2.1; have := hkm_sp.2.2.1; have := hkm_sp.2.2.2.1; positivity) Real.pi_pos.le
  have hdQ0 : 0 ≤ doubleEnvReal km.1 km.2.1 km.2.2.1 km.2.2.2 c_rQ s_rQ f_rQ c_sDQ s_sDQ f_sDQ mQv lQv ((g.cap : ℝ) / (c.stepInv : ℝ)) :=
    div_nonneg (by have := hkm_sp.1; have := hkm_sp.2.1; have := hkm_sp.2.2.1; have := hkm_sp.2.2.2.1; positivity) Real.pi_pos.le
  refine evalHybridBranch_sound hev hq0 hd0 hr10 he10 hs00 hsQ0 hsH0 hd00 hdQ0 hqM hdM hr1M he1M ?_
  have hMom3_of : ∀ (hm : WeightMode), c.mode = hm →
      (match hm with
        | .quad => SciHi.MemUpper km.1 grids.betaMomentsSci.1 ∧ SciHi.MemUpper km.2.1 grids.betaMomentsSci.2.1 ∧
            SciHi.MemUpper km.2.2.2 (SciHi.ofNat 1)
        | .linear => SciHi.MemUpper km.1 grids.linearMomentsSci.1 ∧ SciHi.MemUpper km.2.1 grids.linearMomentsSci.2.1 ∧
            SciHi.MemUpper km.2.2.2 grids.expThreeHalfDelta) ∧
      (match hm with
        | .quad => SciHi.MemUpper km.1 grids.betaMomentsSci.1 ∧ SciHi.MemUpper km.2.1 grids.betaMomentsSci.2.1 ∧
            SciHi.MemUpper km.2.2.1 grids.betaMomentsSci.2.2 ∧ SciHi.MemUpper km.2.2.2 (SciHi.ofNat 1)
        | .linear => SciHi.MemUpper km.1 grids.linearMomentsSci.1 ∧ SciHi.MemUpper km.2.1 grids.linearMomentsSci.2.1 ∧
            SciHi.MemUpper km.2.2.1 grids.linearMomentsSci.2.2 ∧ SciHi.MemUpper km.2.2.2 grids.expThreeHalfDelta) := by
    intro hm hmeq
    dsimp only [km] at *
    cases hm <;> simp only [hmeq] at hkmE ⊢
    · exact ⟨⟨hkmE.1, hkmE.2.1, hkmE.2.2.2⟩, hkmE⟩
    · exact ⟨⟨hkmE.1, hkmE.2.1, hkmE.2.2.2⟩, hkmE⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    cases hmode : c.mode
    · rw [hmode] at hx
      exact evalSingleEnv_sound hx hkm_sp.1 hkm_sp.2.1 hkm_sp.2.2.2.1 hc_s0 hs_s0 hf_s0 hm00 hl00 (hMom3_of .quad hmode).1
        (fun e he => by rw [he_s0] at he; injection he with h; subst h; exact hM_s0) hM0 hL0
    · rw [hmode] at hx
      exact evalSingleEnv_sound hx hkm_sp.1 hkm_sp.2.1 hkm_sp.2.2.2.1 hc_s0 hs_s0 hf_s0 hm00 hl00 (hMom3_of .linear hmode).1
        (fun e he => by rw [he_s0] at he; injection he with h; subst h; exact hM_s0) hM0 hL0
  · intro x hx
    cases hmode : c.mode
    · rw [hmode] at hx
      exact evalSingleEnv_sound hx hkm_sp.1 hkm_sp.2.1 hkm_sp.2.2.2.1 hc_sQ hs_sQ hf_sQ hmQ0 hlQ0 (hMom3_of .quad hmode).1
        (fun e he => by rw [he_sQ] at he; injection he with h; subst h; exact hM_sQ) hMQ hLQ
    · rw [hmode] at hx
      exact evalSingleEnv_sound hx hkm_sp.1 hkm_sp.2.1 hkm_sp.2.2.2.1 hc_sQ hs_sQ hf_sQ hmQ0 hlQ0 (hMom3_of .linear hmode).1
        (fun e he => by rw [he_sQ] at he; injection he with h; subst h; exact hM_sQ) hMQ hLQ
  · intro x hx
    cases hmode : c.mode
    · rw [hmode] at hx
      exact evalSingleEnv_sound hx hkm_sp.1 hkm_sp.2.1 hkm_sp.2.2.2.1 hc_sH hs_sH hf_sH hmH0 hlH0 (hMom3_of .quad hmode).1
        (fun e he => by rw [he_sH] at he; injection he with h; subst h; exact hM_sH) hMH hLH
    · rw [hmode] at hx
      exact evalSingleEnv_sound hx hkm_sp.1 hkm_sp.2.1 hkm_sp.2.2.2.1 hc_sH hs_sH hf_sH hmH0 hlH0 (hMom3_of .linear hmode).1
        (fun e he => by rw [he_sH] at he; injection he with h; subst h; exact hM_sH) hMH hLH
  · intro x hx
    cases hmode : c.mode
    · rw [hmode] at hx
      exact evalDoubleEnv_sound hsi hx hkm_sp.1 hkm_sp.2.1 hkm_sp.2.2.1 hkm_sp.2.2.2.1
        hc_r0 hs_r0 hf_r0 hc_sD0 hs_sD0 hf_sD0 hm00 hl00 (hMom3_of .quad hmode).2
        (fun e he => by rw [he_r0] at he; injection he with h; subst h; exact hM_r0)
        (fun e he => by rw [he_sD0] at he; injection he with h; subst h; exact hM_sD0) hM0 hL0
    · rw [hmode] at hx
      exact evalDoubleEnv_sound hsi hx hkm_sp.1 hkm_sp.2.1 hkm_sp.2.2.1 hkm_sp.2.2.2.1
        hc_r0 hs_r0 hf_r0 hc_sD0 hs_sD0 hf_sD0 hm00 hl00 (hMom3_of .linear hmode).2
        (fun e he => by rw [he_r0] at he; injection he with h; subst h; exact hM_r0)
        (fun e he => by rw [he_sD0] at he; injection he with h; subst h; exact hM_sD0) hM0 hL0
  · intro x hx
    cases hmode : c.mode
    · rw [hmode] at hx
      exact evalDoubleEnv_sound hsi hx hkm_sp.1 hkm_sp.2.1 hkm_sp.2.2.1 hkm_sp.2.2.2.1
        hc_rQ hs_rQ hf_rQ hc_sDQ hs_sDQ hf_sDQ hmQ0 hlQ0 (hMom3_of .quad hmode).2
        (fun e he => by rw [he_rQ] at he; injection he with h; subst h; exact hM_rQ)
        (fun e he => by rw [he_sDQ] at he; injection he with h; subst h; exact hM_sDQ) hMQ hLQ
    · rw [hmode] at hx
      exact evalDoubleEnv_sound hsi hx hkm_sp.1 hkm_sp.2.1 hkm_sp.2.2.1 hkm_sp.2.2.2.1
        hc_rQ hs_rQ hf_rQ hc_sDQ hs_sDQ hf_sDQ hmQ0 hlQ0 (hMom3_of .linear hmode).2
        (fun e he => by rw [he_rQ] at he; injection he with h; subst h; exact hM_rQ)
        (fun e he => by rw [he_sDQ] at he; injection he with h; subst h; exact hM_sDQ) hMQ hLQ

private lemma hybrid_branch_integral_core
    {mode : WeightMode} {cap stepInv : ℕ}
    {S_act : Finset (Finset ℕ × Finset ℕ)}
    {wBase D_fac C_fac logP : (Finset ℕ × Finset ℕ) → ℝ}
    {qVal diagVal r1Val e1Val m0v l0v mQv lQv mHv lHv : ℝ}
    {c_s0 s_s0 f_s0 c_sQ s_sQ f_sQ c_sH s_sH f_sH : ℝ}
    {c_r0 s_r0 f_r0 c_sD0 s_sD0 f_sD0 c_rQ s_rQ f_rQ c_sDQ s_sDQ f_sDQ : ℝ}
    (hq0 : 0 ≤ qVal) (hd0 : 0 ≤ diagVal) (hr10 : 0 ≤ r1Val) (he10 : 0 ≤ e1Val)
    (hm00 : 0 ≤ m0v) (hl00 : 0 ≤ l0v) (hmQ0 : 0 ≤ mQv) (hlQ0 : 0 ≤ lQv) (hmH0 : 0 ≤ mHv) (hlH0 : 0 ≤ lHv)
    (hc_s0 : 0 ≤ c_s0) (hs_s0 : 0 ≤ s_s0) (hf_s0 : 0 ≤ f_s0)
    (hc_sQ : 0 ≤ c_sQ) (hs_sQ : 0 ≤ s_sQ) (hf_sQ : 0 ≤ f_sQ)
    (hc_sH : 0 ≤ c_sH) (hs_sH : 0 ≤ s_sH) (hf_sH : 0 ≤ f_sH)
    (hc_r0 : 0 ≤ c_r0) (hs_r0 : 0 ≤ s_r0) (hf_r0 : 0 ≤ f_r0)
    (hc_sD0 : 0 ≤ c_sD0) (hs_sD0 : 0 ≤ s_sD0) (hf_sD0 : 0 ≤ f_sD0)
    (hc_rQ : 0 ≤ c_rQ) (hs_rQ : 0 ≤ s_rQ) (hf_rQ : 0 ≤ f_rQ)
    (hc_sDQ : 0 ≤ c_sDQ) (hs_sDQ : 0 ≤ s_sDQ) (hf_sDQ : 0 ≤ f_sDQ)
    (hwB_nn : ∀ p ∈ S_act, 0 ≤ wBase p)
    (hD_nn : ∀ p ∈ S_act, 0 ≤ D_fac p) (hC_nn : ∀ p ∈ S_act, 0 ≤ C_fac p)
    (hlog_nn : ∀ p ∈ S_act, 0 ≤ logP p)
    (hlog_le : ∀ p ∈ S_act, logP p ≤ (cap : ℝ) / (stepInv : ℝ))
    (hsum0 : ∑ p ∈ S_act, wBase p * Real.sqrt (D_fac p) ≤ m0v)
    (hlog0 : ∑ p ∈ S_act, wBase p * Real.sqrt (D_fac p) * logP p ≤ l0v)
    (hsumQ : ∑ p ∈ S_act, wBase p * (D_fac p ^ (1 / 4 : ℝ) * C_fac p ^ (1 / 4 : ℝ)) ≤ mQv)
    (hlogQ : ∑ p ∈ S_act, wBase p * (D_fac p ^ (1 / 4 : ℝ) * C_fac p ^ (1 / 4 : ℝ)) * logP p ≤ lQv)
    (hsumH : ∑ p ∈ S_act, wBase p * Real.sqrt (C_fac p) ≤ mHv)
    (hlogH : ∑ p ∈ S_act, wBase p * Real.sqrt (C_fac p) * logP p ≤ lHv) :
    let Es0 : (Finset ℕ × Finset ℕ) → ℝ → ℝ := fun p t => c_s0 + s_s0 * logP p + f_s0 * Real.log (4 + |t|)
    let EsQ : (Finset ℕ × Finset ℕ) → ℝ → ℝ := fun p t => c_sQ + s_sQ * logP p + f_sQ * Real.log (4 + |t|)
    let EsH : (Finset ℕ × Finset ℕ) → ℝ → ℝ := fun p t => c_sH + s_sH * logP p + f_sH * Real.log (4 + |t|)
    let EsD0 : (Finset ℕ × Finset ℕ) → ℝ → ℝ := fun p t => c_sD0 + s_sD0 * logP p + f_sD0 * Real.log (4 + |t|)
    let EsDQ : (Finset ℕ × Finset ℕ) → ℝ → ℝ := fun p t => c_sDQ + s_sDQ * logP p + f_sDQ * Real.log (4 + |t|)
    let Er0 : (Finset ℕ × Finset ℕ) → ℝ → ℝ := fun p t => c_r0 + s_r0 * logP p + f_r0 * Real.log (4 + |t|)
    let ErQ : (Finset ℕ × Finset ℕ) → ℝ → ℝ := fun p t => c_rQ + s_rQ * logP p + f_rQ * Real.log (4 + |t|)
    let E_Smin : (Finset ℕ × Finset ℕ) → ℝ → ℝ := fun p t => min (EsH p t) (min (EsQ p t) (min (EsD0 p t) (EsDQ p t)))
    let E_Rmin : (Finset ℕ × Finset ℕ) → ℝ → ℝ := fun p t => min (Er0 p t) (ErQ p t)
    let km := swKernelMomTuple mode
    let s0Val := singleEnvReal km.1 km.2.1 km.2.2.2 c_s0 s_s0 f_s0 m0v l0v
    let sQVal := singleEnvReal km.1 km.2.1 km.2.2.2 c_sQ s_sQ f_sQ mQv lQv
    let sHVal := singleEnvReal km.1 km.2.1 km.2.2.2 c_sH s_sH f_sH mHv lHv
    let d0Val := doubleEnvReal km.1 km.2.1 km.2.2.1 km.2.2.2 c_r0 s_r0 f_r0 c_sD0 s_sD0 f_sD0 m0v l0v ((cap : ℝ) / (stepInv : ℝ))
    let dQVal := doubleEnvReal km.1 km.2.1 km.2.2.1 km.2.2.2 c_rQ s_rQ f_rQ c_sDQ s_sDQ f_sDQ mQv lQv ((cap : ℝ) / (stepInv : ℝ))
    let tBrVal := qVal * ((diagVal * s0Val + e1Val * sHVal) +
      min (r1Val * sHVal) (min d0Val (Real.sqrt ((r1Val * sQVal) * dQVal))))
    0 ≤ tBrVal ∧
    (∀ p ∈ S_act, ∀ t, 0 ≤ Es0 p t ∧ 0 ≤ EsH p t ∧ 0 ≤ E_Smin p t ∧ 0 ≤ E_Rmin p t) ∧
    Integrable (fun t : ℝ => swMellinKerNorm mode t *
      ∑ p ∈ S_act, qVal * wBase p *
        (Real.sqrt (D_fac p) * diagVal * Es0 p t +
         Real.sqrt (C_fac p) * e1Val * EsH p t +
         min (Real.sqrt (C_fac p) * r1Val * E_Smin p t)
             (Real.sqrt (D_fac p) * E_Rmin p t * E_Smin p t))) volume ∧
    (1 / (2 * Real.pi)) * ∫ t : ℝ, (swMellinKerNorm mode t *
      ∑ p ∈ S_act, qVal * wBase p *
        (Real.sqrt (D_fac p) * diagVal * Es0 p t +
         Real.sqrt (C_fac p) * e1Val * EsH p t +
         min (Real.sqrt (C_fac p) * r1Val * E_Smin p t)
             (Real.sqrt (D_fac p) * E_Rmin p t * E_Smin p t))) ≤ tBrVal := by
  -- Define envelope functions
  let Es0 : (Finset ℕ × Finset ℕ) → ℝ → ℝ := fun p t => c_s0 + s_s0 * logP p + f_s0 * Real.log (4 + |t|)
  let EsQ : (Finset ℕ × Finset ℕ) → ℝ → ℝ := fun p t => c_sQ + s_sQ * logP p + f_sQ * Real.log (4 + |t|)
  let EsH : (Finset ℕ × Finset ℕ) → ℝ → ℝ := fun p t => c_sH + s_sH * logP p + f_sH * Real.log (4 + |t|)
  let EsD0 : (Finset ℕ × Finset ℕ) → ℝ → ℝ := fun p t => c_sD0 + s_sD0 * logP p + f_sD0 * Real.log (4 + |t|)
  let EsDQ : (Finset ℕ × Finset ℕ) → ℝ → ℝ := fun p t => c_sDQ + s_sDQ * logP p + f_sDQ * Real.log (4 + |t|)
  let Er0 : (Finset ℕ × Finset ℕ) → ℝ → ℝ := fun p t => c_r0 + s_r0 * logP p + f_r0 * Real.log (4 + |t|)
  let ErQ : (Finset ℕ × Finset ℕ) → ℝ → ℝ := fun p t => c_rQ + s_rQ * logP p + f_rQ * Real.log (4 + |t|)
  let E_Smin : (Finset ℕ × Finset ℕ) → ℝ → ℝ := fun p t =>
    min (EsH p t) (min (EsQ p t) (min (EsD0 p t) (EsDQ p t)))
  let E_Rmin : (Finset ℕ × Finset ℕ) → ℝ → ℝ := fun p t => min (Er0 p t) (ErQ p t)
  -- Kernel moments & exact `singleEnvReal` / `doubleEnvReal` targets
  set km := swKernelMomTuple mode
  have hkm_sp := swKernelMomTuple_spec mode
  set s0Val := singleEnvReal km.1 km.2.1 km.2.2.2 c_s0 s_s0 f_s0 m0v l0v
  set sQVal := singleEnvReal km.1 km.2.1 km.2.2.2 c_sQ s_sQ f_sQ mQv lQv
  set sHVal := singleEnvReal km.1 km.2.1 km.2.2.2 c_sH s_sH f_sH mHv lHv
  set d0Val := doubleEnvReal km.1 km.2.1 km.2.2.1 km.2.2.2 c_r0 s_r0 f_r0 c_sD0 s_sD0 f_sD0 m0v l0v ((cap : ℝ) / (stepInv : ℝ))
  set dQVal := doubleEnvReal km.1 km.2.1 km.2.2.1 km.2.2.2 c_rQ s_rQ f_rQ c_sDQ s_sDQ f_sDQ mQv lQv ((cap : ℝ) / (stepInv : ℝ))
  set tBrVal := qVal * ((diagVal * s0Val + e1Val * sHVal) +
    min (r1Val * sHVal) (min d0Val (Real.sqrt ((r1Val * sQVal) * dQVal))))
  have hs00 : 0 ≤ s0Val := div_nonneg (by have := hkm_sp.1; have := hkm_sp.2.1; have := hkm_sp.2.2.2.1; positivity) Real.pi_pos.le
  have hsQ0 : 0 ≤ sQVal := div_nonneg (by have := hkm_sp.1; have := hkm_sp.2.1; have := hkm_sp.2.2.2.1; positivity) Real.pi_pos.le
  have hsH0 : 0 ≤ sHVal := div_nonneg (by have := hkm_sp.1; have := hkm_sp.2.1; have := hkm_sp.2.2.2.1; positivity) Real.pi_pos.le
  have hd00 : 0 ≤ d0Val := div_nonneg (by have := hkm_sp.1; have := hkm_sp.2.1; have := hkm_sp.2.2.1; have := hkm_sp.2.2.2.1; positivity) Real.pi_pos.le
  have hdQ0 : 0 ≤ dQVal := div_nonneg (by have := hkm_sp.1; have := hkm_sp.2.1; have := hkm_sp.2.2.1; have := hkm_sp.2.2.2.1; positivity) Real.pi_pos.le
  have htBr0 : 0 ≤ tBrVal := mul_nonneg hq0 (add_nonneg (add_nonneg (mul_nonneg hd0 hs00) (mul_nonneg he10 hsH0))
    (le_min (mul_nonneg hr10 hsH0) (le_min hd00 (Real.sqrt_nonneg _))))
  -- Basic nonnegativity & continuity of `Es*, Er*, E_Smin, E_Rmin`
  have hlog4_nn : ∀ t : ℝ, 0 ≤ Real.log (4 + |t|) := fun t => Real.log_nonneg (by linarith [abs_nonneg t])
  have hlog4_cont : Continuous (fun t : ℝ => Real.log (4 + |t|)) :=
    Continuous.log (continuous_const.add continuous_abs) fun t => by linarith [abs_nonneg t]
  have hEs0_nn : ∀ p ∈ S_act, ∀ t, 0 ≤ Es0 p t := fun p hp t => by have := hlog_nn p hp; have := hlog4_nn t; dsimp [Es0]; positivity
  have hEsQ_nn : ∀ p ∈ S_act, ∀ t, 0 ≤ EsQ p t := fun p hp t => by have := hlog_nn p hp; have := hlog4_nn t; dsimp [EsQ]; positivity
  have hEsH_nn : ∀ p ∈ S_act, ∀ t, 0 ≤ EsH p t := fun p hp t => by have := hlog_nn p hp; have := hlog4_nn t; dsimp [EsH]; positivity
  have hEsD0_nn : ∀ p ∈ S_act, ∀ t, 0 ≤ EsD0 p t := fun p hp t => by have := hlog_nn p hp; have := hlog4_nn t; dsimp [EsD0]; positivity
  have hEsDQ_nn : ∀ p ∈ S_act, ∀ t, 0 ≤ EsDQ p t := fun p hp t => by have := hlog_nn p hp; have := hlog4_nn t; dsimp [EsDQ]; positivity
  have hEr0_nn : ∀ p ∈ S_act, ∀ t, 0 ≤ Er0 p t := fun p hp t => by have := hlog_nn p hp; have := hlog4_nn t; dsimp [Er0]; positivity
  have hErQ_nn : ∀ p ∈ S_act, ∀ t, 0 ≤ ErQ p t := fun p hp t => by have := hlog_nn p hp; have := hlog4_nn t; dsimp [ErQ]; positivity
  have hESmin_nn : ∀ p ∈ S_act, ∀ t, 0 ≤ E_Smin p t := fun p hp t =>
    le_min (hEsH_nn p hp t) (le_min (hEsQ_nn p hp t) (le_min (hEsD0_nn p hp t) (hEsDQ_nn p hp t)))
  have hERmin_nn : ∀ p ∈ S_act, ∀ t, 0 ≤ E_Rmin p t := fun p hp t =>
    le_min (hEr0_nn p hp t) (hErQ_nn p hp t)
  have hlin_cont : ∀ a b : ℝ, Continuous (fun t : ℝ => a + b * Real.log (4 + |t|)) := fun a b =>
    continuous_const.add (continuous_const.mul hlog4_cont)
  have hESmin_cont : ∀ p, Continuous (E_Smin p) := fun p =>
    (hlin_cont _ _).min ((hlin_cont _ _).min ((hlin_cont _ _).min (hlin_cont _ _)))
  have hERmin_cont : ∀ p, Continuous (E_Rmin p) := fun p => (hlin_cont _ _).min (hlin_cont _ _)
  -- Helper: `IntegrableOn` for `K t * ∑ p, coeff p * E_S(p, t)` and `K t * ∑ p, coeff p * E_R * E_S`
  have hint_single_Ioi : ∀ (coeff : (Finset ℕ × Finset ℕ) → ℝ) (hcn : ∀ p ∈ S_act, 0 ≤ coeff p)
      (E : (Finset ℕ × Finset ℕ) → ℝ → ℝ) (hEc : ∀ p ∈ S_act, Continuous (E p))
      (hEn : ∀ p ∈ S_act, ∀ t, 0 ≤ E p t)
      {cE sE fE : ℝ} (hEb : ∀ p ∈ S_act, ∀ t, E p t ≤ cE + sE * logP p + fE * Real.log (4 + |t|)),
      IntegrableOn (fun t : ℝ => swMellinKerNorm mode t * ∑ p ∈ S_act, coeff p * E p t) (Ioi (0 : ℝ)) volume := by
    intro coeff hcn E hEc hEn cE sE fE hEb
    refine integrableOn_K_mul_polyLog_Ioi mode
      (Continuous.continuousOn (continuous_finset_sum_hyb S_act _ fun p hp => continuous_const.mul (hEc p hp)))
      (fun t _ => Finset.sum_nonneg fun p hp => mul_nonneg (hcn p hp) (hEn p hp t))
      (A := ∑ p ∈ S_act, coeff p * (cE + sE * logP p))
      (B := ∑ p ∈ S_act, coeff p * fE) (C := 0) fun t ht => by
        have ht0 : 0 < t := Set.mem_Ioi.mp ht
        rw [zero_mul, add_zero, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun p hp => ?_
        have h1 := hEb p hp t
        rw [abs_of_pos ht0] at h1
        calc coeff p * E p t ≤ coeff p * (cE + sE * logP p + fE * Real.log (4 + t)) :=
              mul_le_mul_of_nonneg_left h1 (hcn p hp)
          _ = coeff p * (cE + sE * logP p) + coeff p * fE * Real.log (4 + t) := by ring
  have hint_double_Ioi : ∀ (coeff : (Finset ℕ × Finset ℕ) → ℝ) (hcn : ∀ p ∈ S_act, 0 ≤ coeff p)
      (ER ES : (Finset ℕ × Finset ℕ) → ℝ → ℝ)
      (hERc : ∀ p ∈ S_act, Continuous (ER p)) (hESc : ∀ p ∈ S_act, Continuous (ES p))
      (hERn : ∀ p ∈ S_act, ∀ t, 0 ≤ ER p t) (hESn : ∀ p ∈ S_act, ∀ t, 0 ≤ ES p t)
      {c1 s1 f1 c2 s2 f2 : ℝ} (hc1 : 0 ≤ c1) (hs1 : 0 ≤ s1) (hf1 : 0 ≤ f1)
      (hERb : ∀ p ∈ S_act, ∀ t, ER p t ≤ c1 + s1 * logP p + f1 * Real.log (4 + |t|))
      (hESb : ∀ p ∈ S_act, ∀ t, ES p t ≤ c2 + s2 * logP p + f2 * Real.log (4 + |t|)),
      IntegrableOn (fun t : ℝ => swMellinKerNorm mode t * ∑ p ∈ S_act, coeff p * ER p t * ES p t) (Ioi (0 : ℝ)) volume := by
    intro coeff hcn ER ES hERc hESc hERn hESn c1 s1 f1 c2 s2 f2 hc1 hs1 hf1 hERb hESb
    refine integrableOn_K_mul_polyLog_Ioi mode
      (Continuous.continuousOn (continuous_finset_sum_hyb S_act _ fun p hp =>
        (continuous_const.mul (hERc p hp)).mul (hESc p hp)))
      (fun t _ => Finset.sum_nonneg fun p hp => mul_nonneg (mul_nonneg (hcn p hp) (hERn p hp t)) (hESn p hp t))
      (A := ∑ p ∈ S_act, coeff p * ((c1 + s1 * logP p) * (c2 + s2 * logP p)))
      (B := ∑ p ∈ S_act, coeff p * (f1 * (c2 + s2 * logP p) + (c1 + s1 * logP p) * f2))
      (C := ∑ p ∈ S_act, coeff p * (f1 * f2)) fun t ht => by
        have ht0 : 0 < t := Set.mem_Ioi.mp ht
        have hlt_nn : 0 ≤ Real.log (4 + t) := Real.log_nonneg (by linarith)
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun p hp => ?_
        have h1 := hERb p hp t; have h2 := hESb p hp t
        rw [abs_of_pos ht0] at h1 h2
        have hlp := hlog_nn p hp
        have hprod : ER p t * ES p t ≤ (c1 + s1 * logP p + f1 * Real.log (4 + t)) * (c2 + s2 * logP p + f2 * Real.log (4 + t)) :=
          mul_le_mul h1 h2 (hESn p hp t) (by positivity)
        calc coeff p * ER p t * ES p t = coeff p * (ER p t * ES p t) := by ring
          _ ≤ coeff p * ((c1 + s1 * logP p + f1 * Real.log (4 + t)) * (c2 + s2 * logP p + f2 * Real.log (4 + t))) :=
              mul_le_mul_of_nonneg_left hprod (hcn p hp)
          _ = coeff p * ((c1 + s1 * logP p) * (c2 + s2 * logP p)) +
              coeff p * (f1 * (c2 + s2 * logP p) + (c1 + s1 * logP p) * f2) * Real.log (4 + t) +
              coeff p * (f1 * f2) * Real.log (4 + t) ^ 2 := by ring
  -- Instantiate the 3 integral pieces: `G_diag`, `G_e1`, `G_off`
  let G_diag : ℝ → ℝ := fun t => swMellinKerNorm mode t *
    ∑ p ∈ S_act, (wBase p * Real.sqrt (D_fac p)) * Es0 p t
  let G_e1 : ℝ → ℝ := fun t => swMellinKerNorm mode t *
    ∑ p ∈ S_act, (wBase p * Real.sqrt (C_fac p)) * EsH p t
  let G_off : ℝ → ℝ := fun t => swMellinKerNorm mode t *
    ∑ p ∈ S_act, wBase p *
      min (Real.sqrt (C_fac p) * r1Val * E_Smin p t) (Real.sqrt (D_fac p) * E_Rmin p t * E_Smin p t)
  have hG_diag_even : ∀ t, G_diag (-t) = G_diag t := fun t => by
    dsimp [G_diag, Es0]; rw [swMellinKerNorm_even, abs_neg]
  have hG_e1_even : ∀ t, G_e1 (-t) = G_e1 t := fun t => by
    dsimp [G_e1, EsH]; rw [swMellinKerNorm_even, abs_neg]
  have hG_off_even : ∀ t, G_off (-t) = G_off t := fun t => by
    dsimp [G_off, E_Smin, E_Rmin, EsH, EsQ, EsD0, EsDQ, Er0, ErQ]
    rw [swMellinKerNorm_even, abs_neg]
  have hG_diag_int : Integrable G_diag volume :=
    integrable_even_of_Ioi hG_diag_even (hint_single_Ioi _ (fun p hp => mul_nonneg (hwB_nn p hp) (Real.sqrt_nonneg _))
      Es0 (fun _ _ => hlin_cont _ _) hEs0_nn (fun _ _ _ => le_rfl))
  have hG_e1_int : Integrable G_e1 volume :=
    integrable_even_of_Ioi hG_e1_even (hint_single_Ioi _ (fun p hp => mul_nonneg (hwB_nn p hp) (Real.sqrt_nonneg _))
      EsH (fun _ _ => hlin_cont _ _) hEsH_nn (fun _ _ _ => le_rfl))
  have hb1_Ioi : IntegrableOn (fun t : ℝ => swMellinKerNorm mode t *
      (r1Val * ∑ p ∈ S_act, wBase p * Real.sqrt (C_fac p) * E_Smin p t)) (Ioi (0 : ℝ)) volume := by
    have h1 := hint_single_Ioi (fun p => wBase p * Real.sqrt (C_fac p))
      (fun p hp => mul_nonneg (hwB_nn p hp) (Real.sqrt_nonneg _))
      E_Smin (fun p _ => hESmin_cont p) hESmin_nn (fun p _ t => min_le_left _ _)
    exact (h1.const_mul r1Val).congr (Filter.EventuallyEq.of_eq (funext fun t => by ring))
  have hb2_Ioi : IntegrableOn (fun t : ℝ => swMellinKerNorm mode t *
      ∑ p ∈ S_act, wBase p * Real.sqrt (D_fac p) * E_Rmin p t * E_Smin p t) (Ioi (0 : ℝ)) volume :=
    hint_double_Ioi (fun p => wBase p * Real.sqrt (D_fac p))
      (fun p hp => mul_nonneg (hwB_nn p hp) (Real.sqrt_nonneg _))
      E_Rmin E_Smin (fun p _ => hERmin_cont p) (fun p _ => hESmin_cont p) hERmin_nn hESmin_nn
      hc_r0 hs_r0 hf_r0 (fun p _ t => min_le_left _ _)
      (fun p _ t => (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsQ_Ioi : IntegrableOn (fun t : ℝ => swMellinKerNorm mode t *
      (r1Val * ∑ p ∈ S_act, wBase p * (D_fac p ^ (1 / 4 : ℝ) * C_fac p ^ (1 / 4 : ℝ)) * E_Smin p t)) (Ioi (0 : ℝ)) volume := by
    have h1 := hint_single_Ioi (fun p => wBase p * (D_fac p ^ (1 / 4 : ℝ) * C_fac p ^ (1 / 4 : ℝ)))
      (fun p hp => mul_nonneg (hwB_nn p hp) (mul_nonneg (Real.rpow_nonneg (hD_nn p hp) _) (Real.rpow_nonneg (hC_nn p hp) _)))
      E_Smin (fun p _ => hESmin_cont p) hESmin_nn (fun p _ t => (min_le_right _ _).trans (min_le_left _ _))
    exact (h1.const_mul r1Val).congr (Filter.EventuallyEq.of_eq (funext fun t => by ring))
  have hdQ_Ioi : IntegrableOn (fun t : ℝ => swMellinKerNorm mode t *
      ∑ p ∈ S_act, wBase p * (D_fac p ^ (1 / 4 : ℝ) * C_fac p ^ (1 / 4 : ℝ)) * E_Rmin p t * E_Smin p t) (Ioi (0 : ℝ)) volume :=
    hint_double_Ioi (fun p => wBase p * (D_fac p ^ (1 / 4 : ℝ) * C_fac p ^ (1 / 4 : ℝ)))
      (fun p hp => mul_nonneg (hwB_nn p hp) (mul_nonneg (Real.rpow_nonneg (hD_nn p hp) _) (Real.rpow_nonneg (hC_nn p hp) _)))
      E_Rmin E_Smin (fun p _ => hERmin_cont p) (fun p _ => hESmin_cont p) hERmin_nn hESmin_nn
      hc_rQ hs_rQ hf_rQ (fun p _ t => min_le_right _ _)
      (fun p _ t => (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsqrt_Ioi : IntegrableOn (fun t : ℝ => Real.sqrt (
      (swMellinKerNorm mode t * (r1Val * ∑ p ∈ S_act, wBase p * (D_fac p ^ (1 / 4 : ℝ) * C_fac p ^ (1 / 4 : ℝ)) * E_Smin p t)) *
      (swMellinKerNorm mode t * ∑ p ∈ S_act, wBase p * (D_fac p ^ (1 / 4 : ℝ) * C_fac p ^ (1 / 4 : ℝ)) * E_Rmin p t * E_Smin p t)))
      (Ioi (0 : ℝ)) volume := by
    have hdom := hsQ_Ioi.add hdQ_Ioi
    refine hdom.mono' (Real.continuous_sqrt.comp_aestronglyMeasurable (hsQ_Ioi.aestronglyMeasurable.mul hdQ_Ioi.aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    set a := swMellinKerNorm mode t * (r1Val * ∑ p ∈ S_act, wBase p * (D_fac p ^ (1 / 4 : ℝ) * C_fac p ^ (1 / 4 : ℝ)) * E_Smin p t)
    set b := swMellinKerNorm mode t * ∑ p ∈ S_act, wBase p * (D_fac p ^ (1 / 4 : ℝ) * C_fac p ^ (1 / 4 : ℝ)) * E_Rmin p t * E_Smin p t
    have ha : 0 ≤ a := mul_nonneg (swMellinKerNorm_nonneg mode t) (mul_nonneg hr10
      (Finset.sum_nonneg fun p hp => by have := hwB_nn p hp; have := hD_nn p hp; have := hC_nn p hp; have := hESmin_nn p hp t; positivity))
    have hb : 0 ≤ b := mul_nonneg (swMellinKerNorm_nonneg mode t)
      (Finset.sum_nonneg fun p hp => by have := hwB_nn p hp; have := hD_nn p hp; have := hC_nn p hp; have := hERmin_nn p hp t; have := hESmin_nn p hp t; positivity)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff]
    have hmul_sq : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x * y ≤ (x + y) ^ 2 := fun x y hx hy => by
      have h0 : 0 ≤ x ^ 2 + x * y + y ^ 2 := add_nonneg (add_nonneg (sq_nonneg x) (mul_nonneg hx hy)) (sq_nonneg y)
      have heq : (x + y) ^ 2 = x * y + (x ^ 2 + x * y + y ^ 2) := by ring
      linarith only [h0, heq]
    exact ⟨add_nonneg ha hb, hmul_sq a b ha hb⟩
  have hG_off_int : Integrable G_off volume := by
    have hcont_off : Continuous G_off :=
      (continuous_swMellinKerNorm mode).mul (continuous_finset_sum_hyb S_act _ fun p _ =>
        continuous_const.mul ((continuous_const.mul (hESmin_cont p)).min
          ((continuous_const.mul (hERmin_cont p)).mul (hESmin_cont p))))
    refine integrable_even_of_Ioi hG_off_even ?_
    refine hb1_Ioi.mono' (hcont_off.continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have hnn : 0 ≤ G_off t := mul_nonneg (swMellinKerNorm_nonneg mode t) (Finset.sum_nonneg fun p hp =>
      mul_nonneg (hwB_nn p hp) (le_min (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hr10) (hESmin_nn p hp t))
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hERmin_nn p hp t)) (hESmin_nn p hp t))))
    rw [Real.norm_of_nonneg hnn]
    refine mul_le_mul_of_nonneg_left ?_ (swMellinKerNorm_nonneg mode t)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    calc wBase p * min (Real.sqrt (C_fac p) * r1Val * E_Smin p t) (Real.sqrt (D_fac p) * E_Rmin p t * E_Smin p t)
        ≤ wBase p * (Real.sqrt (C_fac p) * r1Val * E_Smin p t) := mul_le_mul_of_nonneg_left (min_le_left _ _) (hwB_nn p hp)
      _ = r1Val * (wBase p * Real.sqrt (C_fac p) * E_Smin p t) := by ring
  -- Spectral integral bounds for all 5 sub-terms!
  have hs0_bd : (1 / (2 * Real.pi)) * ∫ t : ℝ, G_diag t ≤ s0Val :=
    single_spectral_integral_le S_act (fun p => wBase p * Real.sqrt (D_fac p)) logP
      (fun p hp => mul_nonneg (hwB_nn p hp) (Real.sqrt_nonneg _)) hlog_nn
      (swMellinKerNorm_nonneg mode) (swMellinKerNorm_even mode)
      (integrableOn_swMellinKerNorm_Ioi mode) (integrableOn_log_mul_swMellinKerNorm_Ioi mode)
      hkm_sp.2.2.2.2.1.le hkm_sp.2.2.2.2.2.1.le hc_s0 hs_s0 hf_s0 hsum0 hlog0 hG_diag_int (fun _ => le_rfl)
  have hsH_bd_full : (1 / (2 * Real.pi)) * ∫ t : ℝ, G_e1 t ≤ sHVal :=
    single_spectral_integral_le S_act (fun p => wBase p * Real.sqrt (C_fac p)) logP
      (fun p hp => mul_nonneg (hwB_nn p hp) (Real.sqrt_nonneg _)) hlog_nn
      (swMellinKerNorm_nonneg mode) (swMellinKerNorm_even mode)
      (integrableOn_swMellinKerNorm_Ioi mode) (integrableOn_log_mul_swMellinKerNorm_Ioi mode)
      hkm_sp.2.2.2.2.1.le hkm_sp.2.2.2.2.2.1.le hc_sH hs_sH hf_sH hsumH hlogH hG_e1_int (fun _ => le_rfl)
  -- Helper converting `(1 / Real.pi) * ∫_{Ioi 0} f` from `(1 / (2 * Real.pi)) * ∫_ℝ f` for even `f`
  have hioi_of_full : ∀ (f : ℝ → ℝ) (hf_int : Integrable f volume) (hf_even : ∀ t, f (-t) = f t),
      (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), f t = (1 / (2 * Real.pi)) * ∫ t : ℝ, f t := fun f hf_int hf_even => by
    rw [integral_even_real_eq_two_mul_Ioi hf_int hf_even]
    field_simp [Real.pi_pos.ne']
  have hsH_ioi : (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), swMellinKerNorm mode t *
      ∑ p ∈ S_act, wBase p * Real.sqrt (C_fac p) * E_Smin p t ≤ sHVal := by
    have hf_int : Integrable (fun t : ℝ => swMellinKerNorm mode t *
        ∑ p ∈ S_act, wBase p * Real.sqrt (C_fac p) * E_Smin p t) volume :=
      integrable_even_of_Ioi (fun t => by dsimp [E_Smin, EsH, EsQ, EsD0, EsDQ]; rw [swMellinKerNorm_even, abs_neg])
        (hint_single_Ioi _ (fun p hp => mul_nonneg (hwB_nn p hp) (Real.sqrt_nonneg _))
          E_Smin (fun p _ => hESmin_cont p) hESmin_nn (fun _ _ _ => min_le_left _ _))
    rw [hioi_of_full _ hf_int (fun t => by dsimp [E_Smin, EsH, EsQ, EsD0, EsDQ]; rw [swMellinKerNorm_even, abs_neg])]
    exact single_spectral_integral_le S_act (fun p => wBase p * Real.sqrt (C_fac p)) logP
      (fun p hp => mul_nonneg (hwB_nn p hp) (Real.sqrt_nonneg _)) hlog_nn
      (swMellinKerNorm_nonneg mode) (swMellinKerNorm_even mode)
      (integrableOn_swMellinKerNorm_Ioi mode) (integrableOn_log_mul_swMellinKerNorm_Ioi mode)
      hkm_sp.2.2.2.2.1.le hkm_sp.2.2.2.2.2.1.le hc_sH hs_sH hf_sH hsumH hlogH hf_int fun t =>
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp =>
        mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg (hwB_nn p hp) (Real.sqrt_nonneg _)))
        (swMellinKerNorm_nonneg mode t)
  have hsQ_ioi : (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), swMellinKerNorm mode t *
      ∑ p ∈ S_act, wBase p * (D_fac p ^ (1 / 4 : ℝ) * C_fac p ^ (1 / 4 : ℝ)) * E_Smin p t ≤ sQVal := by
    have hf_int : Integrable (fun t : ℝ => swMellinKerNorm mode t *
        ∑ p ∈ S_act, wBase p * (D_fac p ^ (1 / 4 : ℝ) * C_fac p ^ (1 / 4 : ℝ)) * E_Smin p t) volume :=
      integrable_even_of_Ioi (fun t => by dsimp [E_Smin, EsH, EsQ, EsD0, EsDQ]; rw [swMellinKerNorm_even, abs_neg])
        (hint_single_Ioi _ (fun p hp => mul_nonneg (hwB_nn p hp) (mul_nonneg (Real.rpow_nonneg (hD_nn p hp) _) (Real.rpow_nonneg (hC_nn p hp) _)))
          E_Smin (fun p _ => hESmin_cont p) hESmin_nn (fun _ _ _ => (min_le_right _ _).trans (min_le_left _ _)))
    rw [hioi_of_full _ hf_int (fun t => by dsimp [E_Smin, EsH, EsQ, EsD0, EsDQ]; rw [swMellinKerNorm_even, abs_neg])]
    exact single_spectral_integral_le S_act (fun p => wBase p * (D_fac p ^ (1 / 4 : ℝ) * C_fac p ^ (1 / 4 : ℝ))) logP
      (fun p hp => mul_nonneg (hwB_nn p hp) (mul_nonneg (Real.rpow_nonneg (hD_nn p hp) _) (Real.rpow_nonneg (hC_nn p hp) _))) hlog_nn
      (swMellinKerNorm_nonneg mode) (swMellinKerNorm_even mode)
      (integrableOn_swMellinKerNorm_Ioi mode) (integrableOn_log_mul_swMellinKerNorm_Ioi mode)
      hkm_sp.2.2.2.2.1.le hkm_sp.2.2.2.2.2.1.le hc_sQ hs_sQ hf_sQ hsumQ hlogQ hf_int fun t =>
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp =>
        mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _))
          (mul_nonneg (hwB_nn p hp) (mul_nonneg (Real.rpow_nonneg (hD_nn p hp) _) (Real.rpow_nonneg (hC_nn p hp) _))))
        (swMellinKerNorm_nonneg mode t)
  have hd0_ioi : (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), swMellinKerNorm mode t *
      ∑ p ∈ S_act, wBase p * Real.sqrt (D_fac p) * E_Rmin p t * E_Smin p t ≤ d0Val := by
    have hf_int : Integrable (fun t : ℝ => swMellinKerNorm mode t *
        ∑ p ∈ S_act, wBase p * Real.sqrt (D_fac p) * E_Rmin p t * E_Smin p t) volume :=
      integrable_even_of_Ioi (fun t => by dsimp [E_Rmin, E_Smin, Er0, ErQ, EsH, EsQ, EsD0, EsDQ]; rw [swMellinKerNorm_even, abs_neg]) hb2_Ioi
    rw [hioi_of_full _ hf_int (fun t => by dsimp [E_Rmin, E_Smin, Er0, ErQ, EsH, EsQ, EsD0, EsDQ]; rw [swMellinKerNorm_even, abs_neg])]
    exact double_spectral_integral_le S_act (fun p => wBase p * Real.sqrt (D_fac p)) logP
      (fun p hp => mul_nonneg (hwB_nn p hp) (Real.sqrt_nonneg _)) hlog_nn
      (by positivity : 0 ≤ (cap : ℝ) / (stepInv : ℝ)) hlog_le
      (swMellinKerNorm_nonneg mode) (swMellinKerNorm_even mode)
      (integrableOn_swMellinKerNorm_Ioi mode) (integrableOn_log_mul_swMellinKerNorm_Ioi mode)
      (integrableOn_log_sq_mul_swMellinKerNorm_Ioi mode)
      hkm_sp.2.2.2.2.1.le hkm_sp.2.2.2.2.2.1.le hkm_sp.2.2.2.2.2.2.le
      hc_r0 hs_r0 hf_r0 hc_sD0 hs_sD0 hf_sD0 hsum0 hlog0 hf_int fun t =>
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => by
        rw [mul_assoc (wBase p * Real.sqrt (D_fac p))]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (min_le_left _ _) ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
            (hESmin_nn p hp t) (hEr0_nn p hp t))
          (mul_nonneg (hwB_nn p hp) (Real.sqrt_nonneg _)))
        (swMellinKerNorm_nonneg mode t)
  have hdQ_ioi : (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), swMellinKerNorm mode t *
      ∑ p ∈ S_act, wBase p * (D_fac p ^ (1 / 4 : ℝ) * C_fac p ^ (1 / 4 : ℝ)) * E_Rmin p t * E_Smin p t ≤ dQVal := by
    have hf_int : Integrable (fun t : ℝ => swMellinKerNorm mode t *
        ∑ p ∈ S_act, wBase p * (D_fac p ^ (1 / 4 : ℝ) * C_fac p ^ (1 / 4 : ℝ)) * E_Rmin p t * E_Smin p t) volume :=
      integrable_even_of_Ioi (fun t => by dsimp [E_Rmin, E_Smin, Er0, ErQ, EsH, EsQ, EsD0, EsDQ]; rw [swMellinKerNorm_even, abs_neg]) hdQ_Ioi
    rw [hioi_of_full _ hf_int (fun t => by dsimp [E_Rmin, E_Smin, Er0, ErQ, EsH, EsQ, EsD0, EsDQ]; rw [swMellinKerNorm_even, abs_neg])]
    exact double_spectral_integral_le S_act (fun p => wBase p * (D_fac p ^ (1 / 4 : ℝ) * C_fac p ^ (1 / 4 : ℝ))) logP
      (fun p hp => mul_nonneg (hwB_nn p hp) (mul_nonneg (Real.rpow_nonneg (hD_nn p hp) _) (Real.rpow_nonneg (hC_nn p hp) _))) hlog_nn
      (by positivity : 0 ≤ (cap : ℝ) / (stepInv : ℝ)) hlog_le
      (swMellinKerNorm_nonneg mode) (swMellinKerNorm_even mode)
      (integrableOn_swMellinKerNorm_Ioi mode) (integrableOn_log_mul_swMellinKerNorm_Ioi mode)
      (integrableOn_log_sq_mul_swMellinKerNorm_Ioi mode)
      hkm_sp.2.2.2.2.1.le hkm_sp.2.2.2.2.2.1.le hkm_sp.2.2.2.2.2.2.le
      hc_rQ hs_rQ hf_rQ hc_sDQ hs_sDQ hf_sDQ hsumQ hlogQ hf_int fun t =>
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => by
        rw [mul_assoc (wBase p * (D_fac p ^ (1 / 4 : ℝ) * C_fac p ^ (1 / 4 : ℝ)))]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (min_le_right _ _) ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
            (hESmin_nn p hp t) (hErQ_nn p hp t))
          (mul_nonneg (hwB_nn p hp) (mul_nonneg (Real.rpow_nonneg (hD_nn p hp) _) (Real.rpow_nonneg (hC_nn p hp) _))))
        (swMellinKerNorm_nonneg mode t)
  have hoff_bd := hybrid_branch_spectral_integral_le S_act wBase D_fac C_fac E_Rmin E_Smin
    hwB_nn hD_nn hC_nn hERmin_nn hESmin_nn
    (fun p _ t => by dsimp [E_Rmin, Er0, ErQ]; rw [abs_neg])
    (fun p _ t => by dsimp [E_Smin, EsH, EsQ, EsD0, EsDQ]; rw [abs_neg])
    (swMellinKerNorm_nonneg mode) (swMellinKerNorm_even mode) hr10
    hsQ_Ioi hdQ_Ioi hsqrt_Ioi hb1_Ioi hb2_Ioi hsH_ioi hd0_ioi hsQ_ioi hdQ_ioi
    hG_off_int hG_off_even (fun _ => le_rfl)
  -- Combine `G_diag`, `G_e1`, `G_off` into the full branch integrand!
  have hcomb_eq : (fun t : ℝ => swMellinKerNorm mode t *
      ∑ p ∈ S_act, qVal * wBase p *
        (Real.sqrt (D_fac p) * diagVal * Es0 p t +
         Real.sqrt (C_fac p) * e1Val * EsH p t +
         min (Real.sqrt (C_fac p) * r1Val * E_Smin p t) (Real.sqrt (D_fac p) * E_Rmin p t * E_Smin p t))) =
      fun t => qVal * ((diagVal * G_diag t + e1Val * G_e1 t) + G_off t) := by
    ext t
    dsimp [G_diag, G_e1, G_off]
    have hsplit :
        (∑ p ∈ S_act, qVal * wBase p *
          (Real.sqrt (D_fac p) * diagVal * Es0 p t +
           Real.sqrt (C_fac p) * e1Val * EsH p t +
           min (Real.sqrt (C_fac p) * r1Val * E_Smin p t) (Real.sqrt (D_fac p) * E_Rmin p t * E_Smin p t))) =
        qVal * ((diagVal * ∑ p ∈ S_act, (wBase p * Real.sqrt (D_fac p)) * Es0 p t +
                 e1Val * ∑ p ∈ S_act, (wBase p * Real.sqrt (C_fac p)) * EsH p t) +
                ∑ p ∈ S_act, wBase p *
                  min (Real.sqrt (C_fac p) * r1Val * E_Smin p t) (Real.sqrt (D_fac p) * E_Rmin p t * E_Smin p t)) := by
      simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hsplit]; ring
  have hcomb_int : Integrable (fun t : ℝ => swMellinKerNorm mode t *
      ∑ p ∈ S_act, qVal * wBase p *
        (Real.sqrt (D_fac p) * diagVal * Es0 p t +
         Real.sqrt (C_fac p) * e1Val * EsH p t +
         min (Real.sqrt (C_fac p) * r1Val * E_Smin p t) (Real.sqrt (D_fac p) * E_Rmin p t * E_Smin p t))) volume := by
    rw [hcomb_eq]
    exact (((hG_diag_int.const_mul diagVal).add (hG_e1_int.const_mul e1Val)).add hG_off_int).const_mul qVal
  have hcomb_bd : (1 / (2 * Real.pi)) * ∫ t : ℝ, (swMellinKerNorm mode t *
      ∑ p ∈ S_act, qVal * wBase p *
        (Real.sqrt (D_fac p) * diagVal * Es0 p t +
         Real.sqrt (C_fac p) * e1Val * EsH p t +
         min (Real.sqrt (C_fac p) * r1Val * E_Smin p t) (Real.sqrt (D_fac p) * E_Rmin p t * E_Smin p t))) ≤ tBrVal := by
    have h12 : Integrable (fun t => diagVal * G_diag t + e1Val * G_e1 t) volume :=
      (hG_diag_int.const_mul diagVal).add (hG_e1_int.const_mul e1Val)
    rw [hcomb_eq, integral_const_mul, integral_add h12 hG_off_int,
      integral_add (hG_diag_int.const_mul diagVal) (hG_e1_int.const_mul e1Val),
      integral_const_mul, integral_const_mul]
    have hre : (1 / (2 * Real.pi)) * (qVal * ((diagVal * (∫ t, G_diag t) + e1Val * (∫ t, G_e1 t)) + (∫ t, G_off t))) =
        qVal * ((diagVal * ((1 / (2 * Real.pi)) * (∫ t, G_diag t)) + e1Val * ((1 / (2 * Real.pi)) * (∫ t, G_e1 t))) +
          ((1 / (2 * Real.pi)) * (∫ t, G_off t))) := by ring
    rw [hre]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hs0_bd hd0) (mul_le_mul_of_nonneg_left hsH_bd_full he10)) hoff_bd)
      hq0
  exact ⟨htBr0, fun p hp t => ⟨hEs0_nn p hp t, hEsH_nn p hp t, hESmin_nn p hp t, hERmin_nn p hp t⟩,
    hcomb_int, hcomb_bd⟩

/-- Generic spectral + `evalHybridBranch_sound` enclosure for one branch (`br0` or `br1`) of a
    sharp `.hybrid` family! -/
theorem hybrid_branch_spec_bound
    {grids : SharedPrimeGrids} {k N : ℕ} {c : FiniteCellCert} {g : SwitchGroupCert}
    {sp : QrCertSpec} {wS wR : EnvWin} {br : HybridBranch}
    {r1Sci e1Sci qScale : SciHi}
    {mBase mQuart mHalfBr : SciHi × SciHi}
    {S_act : Finset (Finset ℕ × Finset ℕ)}
    {wBase D_fac C_fac logP : (Finset ℕ × Finset ℕ) → ℝ}
    {qVal diagVal r1Val e1Val m0v l0v mQv lQv mHv lHv : ℝ}
    (hsi : 0 < c.stepInv) (hbDen : 0 < c.bDen)
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hkm : checkKernelMomentsCert grids = true)
    (hEnv : EnvWindowValid k N)
    (hBrGeom : checkHybridBranchGeom k ⟨c.bNum, c.bDen⟩ sp wS br = true)
    (hBrCut : let p := unpack7 br.idxPack
      let cutQ : RatQ := ⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩
      checkEnvCutLo k p.1 cutQ = true ∧ checkEnvCutLo k p.2.1 cutQ = true ∧
      checkEnvCutLo k p.2.2.1 cutQ = true ∧ checkEnvCutLo k p.2.2.2.1 cutQ = true ∧
      checkEnvCutLo k p.2.2.2.2.1 cutQ = true ∧ checkEnvCutLo k p.2.2.2.2.2.1 cutQ = true ∧
      checkEnvCutLo k p.2.2.2.2.2.2 cutQ = true)
    (hwS_wf : wS.2.1.WF ∧ wS.2.2.1.WF ∧ wS.2.2.2.1.WF ∧ wS.2.2.2.2.WF)
    (hwR_eq : wR.2.1.val = sp.rLo.val ∧ wR.2.2.1.val = sp.rHi.val ∧ wR.2.2.2.1.val = sp.midRamp.val ∧
      wR.2.2.2.2.val = if sp.trans.isPos then sp.trans.val else sp.midRamp.val)
    (hsp_wf : sp.rLo.WF ∧ sp.rHi.WF ∧ sp.midRamp.WF ∧ sp.trans.WF)
    (hq0 : 0 ≤ qVal) (hd0 : 0 ≤ diagVal) (hr10 : 0 ≤ r1Val) (he10 : 0 ≤ e1Val)
    (hm00 : 0 ≤ m0v) (hl00 : 0 ≤ l0v) (hmQ0 : 0 ≤ mQv) (hlQ0 : 0 ≤ lQv) (hmH0 : 0 ≤ mHv) (hlH0 : 0 ≤ lHv)
    (hqM : SciHi.MemUpper qVal qScale)
    (hr1M : SciHi.MemUpper r1Val r1Sci) (he1M : SciHi.MemUpper e1Val e1Sci)
    (hM0 : SciHi.MemUpper m0v mBase.1) (hL0 : SciHi.MemUpper l0v mBase.2)
    (hMQ : SciHi.MemUpper mQv mQuart.1) (hLQ : SciHi.MemUpper lQv mQuart.2)
    (hMH : SciHi.MemUpper mHv mHalfBr.1) (hLH : SciHi.MemUpper lHv mHalfBr.2)
    (hwB_nn : ∀ p ∈ S_act, 0 ≤ wBase p)
    (hD_nn : ∀ p ∈ S_act, 0 ≤ D_fac p) (hC_nn : ∀ p ∈ S_act, 0 ≤ C_fac p)
    (hlog_nn : ∀ p ∈ S_act, 0 ≤ logP p)
    (hlog_le : ∀ p ∈ S_act, logP p ≤ (g.cap : ℝ) / (c.stepInv : ℝ))
    (hsum0 : ∑ p ∈ S_act, wBase p * Real.sqrt (D_fac p) ≤ m0v)
    (hlog0 : ∑ p ∈ S_act, wBase p * Real.sqrt (D_fac p) * logP p ≤ l0v)
    (hsumQ : ∑ p ∈ S_act, wBase p * (D_fac p ^ (1 / 4 : ℝ) * C_fac p ^ (1 / 4 : ℝ)) ≤ mQv)
    (hlogQ : ∑ p ∈ S_act, wBase p * (D_fac p ^ (1 / 4 : ℝ) * C_fac p ^ (1 / 4 : ℝ)) * logP p ≤ lQv)
    (hsumH : ∑ p ∈ S_act, wBase p * Real.sqrt (C_fac p) ≤ mHv)
    (hlogH : ∑ p ∈ S_act, wBase p * Real.sqrt (C_fac p) * logP p ≤ lHv) :
    ∃ (E_S0 E_SH E_Smin E_Rmin : (Finset ℕ × Finset ℕ) → ℝ → ℝ) (tBrVal : ℝ),
      0 ≤ tBrVal ∧
      (∀ p ∈ S_act, ∀ t, 0 ≤ E_S0 p t ∧ 0 ≤ E_SH p t ∧ 0 ≤ E_Smin p t ∧ 0 ≤ E_Rmin p t) ∧
      (∀ p ∈ S_act, ∀ (f : ℕ) [NeZero f] (ψ : DirichletCharacter ℂ f),
        ψ.IsPrimitive → 1 < f → Real.log (f : ℝ) ≤ logP p → ∀ t : ℝ,
        ‖trapezoidPrimeSum wS.2.1.val wS.2.2.1.val wS.2.2.2.1.val wS.2.2.2.2.val N ψ t‖ ≤ E_S0 p t ∧
        ‖trapezoidPrimeSum wS.2.1.val wS.2.2.1.val wS.2.2.2.1.val wS.2.2.2.2.val N ψ t‖ ≤ E_SH p t ∧
        ‖trapezoidPrimeSum wS.2.1.val wS.2.2.1.val wS.2.2.2.1.val wS.2.2.2.2.val N ψ t‖ ≤ E_Smin p t ∧
        ‖trapezoidPrimeSum wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val N ψ t‖ ≤ E_Rmin p t) ∧
      Integrable (fun t : ℝ => swMellinKerNorm c.mode t *
        ∑ p ∈ S_act, qVal * wBase p *
          (Real.sqrt (D_fac p) * diagVal * E_S0 p t +
           Real.sqrt (C_fac p) * e1Val * E_SH p t +
           min (Real.sqrt (C_fac p) * r1Val * E_Smin p t)
               (Real.sqrt (D_fac p) * E_Rmin p t * E_Smin p t))) volume ∧
      (1 / (2 * Real.pi)) * ∫ t : ℝ, (swMellinKerNorm c.mode t *
        ∑ p ∈ S_act, qVal * wBase p *
          (Real.sqrt (D_fac p) * diagVal * E_S0 p t +
           Real.sqrt (C_fac p) * e1Val * E_SH p t +
           min (Real.sqrt (C_fac p) * r1Val * E_Smin p t)
               (Real.sqrt (D_fac p) * E_Rmin p t * E_Smin p t))) ≤ tBrVal ∧
      (∀ diagFactor outSci, SciHi.MemUpper diagVal diagFactor →
        evalHybridBranch grids (envTabOfChunk k) c.mode g.cap c.stepInv
          diagFactor r1Sci e1Sci qScale mBase mQuart mHalfBr br = some outSci →
        SciHi.MemUpper tBrVal outSci) := by
  -- Unpack all 7 window indices from `br.idxPack`
  set up := unpack7 br.idxPack
  set s0I := up.1; set sQI := up.2.1; set sHI := up.2.2.1
  set rD0I := up.2.2.2.1; set sD0I := up.2.2.2.2.1; set rDQI := up.2.2.2.2.2.1; set sDQI := up.2.2.2.2.2.2
  have hcutWF : (⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ : RatQ).WF := hsi
  have hbQWF : (⟨c.bNum, c.bDen⟩ : RatQ).WF := hbDen
  have hcut_get : ∀ idx, checkEnvCutLo k idx ⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ = true →
      ∃ w ci md, envLookupBMax k idx = some (w, ci, md) ∧
        w.1.WF ∧ w.2.1.WF ∧ w.2.2.1.WF ∧ w.2.2.2.1.WF ∧ w.2.2.2.2.WF := fun idx h => by
    unfold checkEnvCutLo at h
    cases hg : envLookupBMax k idx with
    | none => simp [hg] at h
    | some trip =>
      rcases trip with ⟨w, ci, md⟩
      have hsp := checkEnvCutLo_spec hcutWF hg h
      exact ⟨w, ci, md, rfl, hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1⟩
  obtain ⟨ws0, cs0, ms0, hgs0, hw0_wf⟩ := hcut_get s0I hBrCut.1
  obtain ⟨wsQ, csQ, msQ, hgsQ, hwQ_wf⟩ := hcut_get sQI hBrCut.2.1
  obtain ⟨wsH, csH, msH, hgsH, hwH_wf⟩ := hcut_get sHI hBrCut.2.2.1
  obtain ⟨wr0, cr0, mr0, hgr0, hwr0_wf⟩ := hcut_get rD0I hBrCut.2.2.2.1
  obtain ⟨wsD0, csD0, msD0, hgsD0, hwsD0_wf⟩ := hcut_get sD0I hBrCut.2.2.2.2.1
  obtain ⟨wrQ, crQ, mrQ, hgrQ, hwrQ_wf⟩ := hcut_get rDQI hBrCut.2.2.2.2.2.1
  obtain ⟨wsDQ, csDQ, msDQ, hgsDQ, hwsDQ_wf⟩ := hcut_get sDQI hBrCut.2.2.2.2.2.2
  -- Extract `bQ ≤ w.1`, `winEq ws* wS`, `wr0/wrQ = wR` from `hBrGeom`
  have hbg := hBrGeom
  unfold checkHybridBranchGeom at hbg
  dsimp only at hbg
  change (match envLookupBMax k s0I, envLookupBMax k sQI, envLookupBMax k sHI,
      envLookupBMax k rD0I, envLookupBMax k sD0I, envLookupBMax k rDQI, envLookupBMax k sDQI with
    | some (ws0, _, _), some (wsQ, _, _), some (wsH, _, _),
      some (wr0, _, _), some (wsD0, _, _), some (wrQ, _, _), some (wsDQ, _, _) => _
    | _, _, _, _, _, _, _ => false) = true at hbg
  simp only [hgs0, hgsQ, hgsH, hgr0, hgsD0, hgrQ, hgsDQ, Bool.and_eq_true] at hbg
  have hlogN_le : ∀ w : EnvWin, w.1.WF → RatQ.le ⟨c.bNum, c.bDen⟩ w.1 = true → Real.log (N : ℝ) ≤ w.1.val :=
    fun w hwf hle => by
      have := (RatQ.le_iff hbQWF hwf).mp hle
      have hbv : (⟨c.bNum, c.bDen⟩ : RatQ).val = (c.bNum : ℝ) / (c.bDen : ℝ) := rfl
      linarith
  obtain ⟨e_s0, he_s0, c_s0, s_s0, f_s0, hc_s0, hs_s0, hf_s0, hM_cs0, hM_ss0, hM_fs0, hB_s0⟩ :=
    hEnv s0I ws0 cs0 ms0 hgs0 (hlogN_le ws0 hw0_wf.1 hbg.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1)
  obtain ⟨e_sQ, he_sQ, c_sQ, s_sQ, f_sQ, hc_sQ, hs_sQ, hf_sQ, hM_csQ, hM_ssQ, hM_fsQ, hB_sQ⟩ :=
    hEnv sQI wsQ csQ msQ hgsQ (hlogN_le wsQ hwQ_wf.1 hbg.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2)
  obtain ⟨e_sH, he_sH, c_sH, s_sH, f_sH, hc_sH, hs_sH, hf_sH, hM_csH, hM_ssH, hM_fsH, hB_sH⟩ :=
    hEnv sHI wsH csH msH hgsH (hlogN_le wsH hwH_wf.1 hbg.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2)
  obtain ⟨e_r0, he_r0, c_r0, s_r0, f_r0, hc_r0, hs_r0, hf_r0, hM_cr0, hM_sr0, hM_fr0, hB_r0⟩ :=
    hEnv rD0I wr0 cr0 mr0 hgr0 (hlogN_le wr0 hwr0_wf.1 hbg.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2)
  obtain ⟨e_sD0, he_sD0, c_sD0, s_sD0, f_sD0, hc_sD0, hs_sD0, hf_sD0, hM_csD0, hM_ssD0, hM_fsD0, hB_sD0⟩ :=
    hEnv sD0I wsD0 csD0 msD0 hgsD0 (hlogN_le wsD0 hwsD0_wf.1 hbg.1.1.1.1.1.1.1.1.1.1.1.1.1.2)
  obtain ⟨e_rQ, he_rQ, c_rQ, s_rQ, f_rQ, hc_rQ, hs_rQ, hf_rQ, hM_crQ, hM_srQ, hM_frQ, hB_rQ⟩ :=
    hEnv rDQI wrQ crQ mrQ hgrQ (hlogN_le wrQ hwrQ_wf.1 hbg.1.1.1.1.1.1.1.1.1.1.1.1.2)
  obtain ⟨e_sDQ, he_sDQ, c_sDQ, s_sDQ, f_sDQ, hc_sDQ, hs_sDQ, hf_sDQ, hM_csDQ, hM_ssDQ, hM_fsDQ, hB_sDQ⟩ :=
    hEnv sDQI wsDQ csDQ msDQ hgsDQ (hlogN_le wsDQ hwsDQ_wf.1 hbg.1.1.1.1.1.1.1.1.1.1.1.2)
  -- Helper: `winEq w1 w2 = true` implies identical 4 window `.val`s
  have hwinEq_val : ∀ {w1 w2 : EnvWin},
      (w1.2.1.WF ∧ w1.2.2.1.WF ∧ w1.2.2.2.1.WF ∧ w1.2.2.2.2.WF) →
      (w2.2.1.WF ∧ w2.2.2.1.WF ∧ w2.2.2.2.1.WF ∧ w2.2.2.2.2.WF) →
      winEq w1 w2 = true →
      w1.2.1.val = w2.2.1.val ∧ w1.2.2.1.val = w2.2.2.1.val ∧
      w1.2.2.2.1.val = w2.2.2.2.1.val ∧ w1.2.2.2.2.val = w2.2.2.2.2.val := by
    intro w1 w2 h1 h2 hwe
    unfold winEq at hwe; simp only [Bool.and_eq_true] at hwe
    exact ⟨ratEq_val h1.1 h2.1 hwe.1.1.1, ratEq_val h1.2.1 h2.2.1 hwe.1.1.2,
      ratEq_val h1.2.2.1 h2.2.2.1 hwe.1.2, ratEq_val h1.2.2.2 h2.2.2.2 hwe.2⟩
  have hws0_eq := hwinEq_val hw0_wf.2 hwS_wf hbg.1.1.1.1.1.1.1.1.1.1.2
  have hwsQ_eq := hwinEq_val hwQ_wf.2 hwS_wf hbg.1.1.1.1.1.1.1.1.1.2
  have hwsH_eq := hwinEq_val hwH_wf.2 hwS_wf hbg.1.1.1.1.1.1.1.1.2
  have hwsD0_eq := hwinEq_val hwsD0_wf.2 hwS_wf hbg.1.1.1.1.1.1.1.2
  have hwsDQ_eq := hwinEq_val hwsDQ_wf.2 hwS_wf hbg.1.1.1.1.1.1.2
  have hwr0_eq : wr0.2.1.val = wR.2.1.val ∧ wr0.2.2.1.val = wR.2.2.1.val ∧
      wr0.2.2.2.1.val = wR.2.2.2.1.val ∧ wr0.2.2.2.2.val = wR.2.2.2.2.val := by
    have hrRW_wf : (if sp.trans.isPos then sp.trans else sp.midRamp).WF := by
      split_ifs <;> [exact hsp_wf.2.2.2; exact hsp_wf.2.2.1]
    have h4 := ratEq_val hwr0_wf.2.2.2.2 hrRW_wf hbg.1.1.2
    have h4' : (if sp.trans.isPos then sp.trans else sp.midRamp).val = wR.2.2.2.2.val := by
      rw [hwR_eq.2.2.2]; split_ifs <;> rfl
    exact ⟨(ratEq_val hwr0_wf.2.1 hsp_wf.1 hbg.1.1.1.1.1.2).trans hwR_eq.1.symm,
      (ratEq_val hwr0_wf.2.2.1 hsp_wf.2.1 hbg.1.1.1.1.2).trans hwR_eq.2.1.symm,
      (ratEq_val hwr0_wf.2.2.2.1 hsp_wf.2.2.1 hbg.1.1.1.2).trans hwR_eq.2.2.1.symm,
      h4.trans h4'⟩
  have hwrQ_wr0 := hwinEq_val hwr0_wf.2 hwrQ_wf.2 hbg.1.2
  have hwrQ_eq : wrQ.2.1.val = wR.2.1.val ∧ wrQ.2.2.1.val = wR.2.2.1.val ∧
      wrQ.2.2.2.1.val = wR.2.2.2.1.val ∧ wrQ.2.2.2.2.val = wR.2.2.2.2.val :=
    ⟨hwrQ_wr0.1.symm.trans hwr0_eq.1, hwrQ_wr0.2.1.symm.trans hwr0_eq.2.1,
     hwrQ_wr0.2.2.1.symm.trans hwr0_eq.2.2.1, hwrQ_wr0.2.2.2.symm.trans hwr0_eq.2.2.2⟩
  -- Define envelope functions and call `hybrid_branch_integral_core`
  let Es0 : (Finset ℕ × Finset ℕ) → ℝ → ℝ := fun p t => c_s0 + s_s0 * logP p + f_s0 * Real.log (4 + |t|)
  let EsQ : (Finset ℕ × Finset ℕ) → ℝ → ℝ := fun p t => c_sQ + s_sQ * logP p + f_sQ * Real.log (4 + |t|)
  let EsH : (Finset ℕ × Finset ℕ) → ℝ → ℝ := fun p t => c_sH + s_sH * logP p + f_sH * Real.log (4 + |t|)
  let EsD0 : (Finset ℕ × Finset ℕ) → ℝ → ℝ := fun p t => c_sD0 + s_sD0 * logP p + f_sD0 * Real.log (4 + |t|)
  let EsDQ : (Finset ℕ × Finset ℕ) → ℝ → ℝ := fun p t => c_sDQ + s_sDQ * logP p + f_sDQ * Real.log (4 + |t|)
  let Er0 : (Finset ℕ × Finset ℕ) → ℝ → ℝ := fun p t => c_r0 + s_r0 * logP p + f_r0 * Real.log (4 + |t|)
  let ErQ : (Finset ℕ × Finset ℕ) → ℝ → ℝ := fun p t => c_rQ + s_rQ * logP p + f_rQ * Real.log (4 + |t|)
  let E_Smin : (Finset ℕ × Finset ℕ) → ℝ → ℝ := fun p t =>
    min (EsH p t) (min (EsQ p t) (min (EsD0 p t) (EsDQ p t)))
  let E_Rmin : (Finset ℕ × Finset ℕ) → ℝ → ℝ := fun p t => min (Er0 p t) (ErQ p t)
  set km := swKernelMomTuple c.mode
  set s0Val := singleEnvReal km.1 km.2.1 km.2.2.2 c_s0 s_s0 f_s0 m0v l0v
  set sQVal := singleEnvReal km.1 km.2.1 km.2.2.2 c_sQ s_sQ f_sQ mQv lQv
  set sHVal := singleEnvReal km.1 km.2.1 km.2.2.2 c_sH s_sH f_sH mHv lHv
  set d0Val := doubleEnvReal km.1 km.2.1 km.2.2.1 km.2.2.2 c_r0 s_r0 f_r0 c_sD0 s_sD0 f_sD0 m0v l0v ((g.cap : ℝ) / (c.stepInv : ℝ))
  set dQVal := doubleEnvReal km.1 km.2.1 km.2.2.1 km.2.2.2 c_rQ s_rQ f_rQ c_sDQ s_sDQ f_sDQ mQv lQv ((g.cap : ℝ) / (c.stepInv : ℝ))
  set tBrVal := qVal * ((diagVal * s0Val + e1Val * sHVal) +
    min (r1Val * sHVal) (min d0Val (Real.sqrt ((r1Val * sQVal) * dQVal))))
  obtain ⟨htBr0, hE_nn, hcomb_int, hcomb_bd⟩ := hybrid_branch_integral_core
    hq0 hd0 hr10 he10 hm00 hl00 hmQ0 hlQ0 hmH0 hlH0
    hc_s0 hs_s0 hf_s0 hc_sQ hs_sQ hf_sQ hc_sH hs_sH hf_sH
    hc_r0 hs_r0 hf_r0 hc_sD0 hs_sD0 hf_sD0 hc_rQ hs_rQ hf_rQ hc_sDQ hs_sDQ hf_sDQ
    hwB_nn hD_nn hC_nn hlog_nn hlog_le hsum0 hlog0 hsumQ hlogQ hsumH hlogH
  -- Enclose `tBrVal` in `evalHybridBranch` via `hybrid_branch_eval_encl`!
  have heval_encl : ∀ diagFactor outSci, SciHi.MemUpper diagVal diagFactor →
      evalHybridBranch grids (envTabOfChunk k) c.mode g.cap c.stepInv
        diagFactor r1Sci e1Sci qScale mBase mQuart mHalfBr br = some outSci →
      SciHi.MemUpper tBrVal outSci := fun diagFactor outSci hdM hev =>
    hybrid_branch_eval_encl hsi hkm hq0 hd0 hr10 he10 hm00 hl00 hmQ0 hlQ0 hmH0 hlH0
      hc_s0 hs_s0 hf_s0 hc_sQ hs_sQ hf_sQ hc_sH hs_sH hf_sH
      hc_r0 hs_r0 hf_r0 hc_sD0 hs_sD0 hf_sD0 hc_rQ hs_rQ hf_rQ hc_sDQ hs_sDQ hf_sDQ
      hqM hr1M he1M hM0 hL0 hMQ hLQ hMH hLH
      he_s0 ⟨hM_cs0, hM_ss0, hM_fs0⟩ he_sQ ⟨hM_csQ, hM_ssQ, hM_fsQ⟩ he_sH ⟨hM_csH, hM_ssH, hM_fsH⟩
      he_r0 ⟨hM_cr0, hM_sr0, hM_fr0⟩ he_sD0 ⟨hM_csD0, hM_ssD0, hM_fsD0⟩
      he_rQ ⟨hM_crQ, hM_srQ, hM_frQ⟩ he_sDQ ⟨hM_csDQ, hM_ssDQ, hM_fsDQ⟩
      diagFactor outSci hdM hev
  refine ⟨Es0, EsH, E_Smin, E_Rmin, tBrVal, htBr0, hE_nn, ?_, hcomb_int, hcomb_bd, heval_encl⟩
  -- Pointwise `trapezoidPrimeSum` bounds for `wS` and `wR`
  intro p _ fChar _ ψ hprim hf1 hlogf t
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hws0_eq.1, ← hws0_eq.2.1, ← hws0_eq.2.2.1, ← hws0_eq.2.2.2]
    exact (hB_s0 fChar ψ hprim hf1 t).trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlogf hs_s0)) le_rfl)
  · rw [← hwsH_eq.1, ← hwsH_eq.2.1, ← hwsH_eq.2.2.1, ← hwsH_eq.2.2.2]
    exact (hB_sH fChar ψ hprim hf1 t).trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlogf hs_sH)) le_rfl)
  · refine le_min ?_ (le_min ?_ (le_min ?_ ?_))
    · rw [← hwsH_eq.1, ← hwsH_eq.2.1, ← hwsH_eq.2.2.1, ← hwsH_eq.2.2.2]
      exact (hB_sH fChar ψ hprim hf1 t).trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlogf hs_sH)) le_rfl)
    · rw [← hwsQ_eq.1, ← hwsQ_eq.2.1, ← hwsQ_eq.2.2.1, ← hwsQ_eq.2.2.2]
      exact (hB_sQ fChar ψ hprim hf1 t).trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlogf hs_sQ)) le_rfl)
    · rw [← hwsD0_eq.1, ← hwsD0_eq.2.1, ← hwsD0_eq.2.2.1, ← hwsD0_eq.2.2.2]
      exact (hB_sD0 fChar ψ hprim hf1 t).trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlogf hs_sD0)) le_rfl)
    · rw [← hwsDQ_eq.1, ← hwsDQ_eq.2.1, ← hwsDQ_eq.2.2.1, ← hwsDQ_eq.2.2.2]
      exact (hB_sDQ fChar ψ hprim hf1 t).trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlogf hs_sDQ)) le_rfl)
  · refine le_min ?_ ?_
    · rw [← hwr0_eq.1, ← hwr0_eq.2.1, ← hwr0_eq.2.2.1, ← hwr0_eq.2.2.2]
      exact (hB_r0 fChar ψ hprim hf1 t).trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlogf hs_r0)) le_rfl)
    · rw [← hwrQ_eq.1, ← hwrQ_eq.2.1, ← hwrQ_eq.2.2.1, ← hwrQ_eq.2.2.2]
      exact (hB_rQ fChar ψ hprim hf1 t).trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlogf hs_rQ)) le_rfl)

/-! ## Section 3: `.hybrid` Sharp Family `FamilyAnalyticHyp` Constructor -/

theorem build_familyAnalyticHyp_hybrid
    {grids : SharedPrimeGrids} {k N : ℕ} {c : FiniteCellCert} {g : SwitchGroupCert}
    {T H : List (ℕ × ℕ)} {facDen : ℕ} {sharp : Bool} {qrIdx : ℕ}
    {br0 br1 : HybridBranch} {exHi : ℤ}
    {sp : QrCertSpec} {mp : ℕ} {wS : EnvWin} {ciS mdS : ℕ}
    (heven : Even N) (hsi : 0 < c.stepInv) (hbDen : 0 < c.bDen)
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hkm : checkKernelMomentsCert grids = true)
    (hTH : SwSieveTH c g T H)
    (hEnv : EnvWindowValid k N) (hQr : QrEntryValid k) (hMom : GroupMomValid c g)
    (hqr : (qrTreeOfChunk k).get qrIdx = some (sp, mp))
    (hwS : envLookupBMax k (fwSWinIdx (.hybrid facDen sharp qrIdx br0 br1 exHi)) = some (wS, ciS, mdS))
    (hvar : checkFamVariant k c g sp wS (.hybrid facDen sharp qrIdx br0 br1 exHi) = true)
    (hqHi_le_rHi : sp.qHi.val ≤ sp.rHi.val)
    (hrLe : sp.rLo.val ≤ sp.rHi.val)
    (hcut_lt_rLo : (((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ) < sp.rLo.val)
    (hextra : checkFamDecompExtra k ⟨c.yBin, c.stepInv⟩ ⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ g
      (.hybrid facDen sharp qrIdx br0 br1 exHi) = true) :
    FamilyAnalyticHyp grids (envTabOfChunk k) (chunkQrTabOf k) c.mode g c.stepInv
      (.hybrid facDen sharp qrIdx br0 br1 exHi)
      (famRemReal k c T H g.cap N sp (.hybrid facDen sharp qrIdx br0 br1 exHi)) 0 := by
  set f : FamilyWitness := .hybrid facDen sharp qrIdx br0 br1 exHi
  set T_N := T.filter (fun l => decide (¬ l.1 ∣ N))
  set H_N := H.filter (fun l => decide (¬ l.1 ∣ N))
  set E_tN := (T_N.map Prod.fst).toFinset
  set E_hN := (H_N.map Prod.fst).toFinset
  set E_h := (H.map Prod.fst).toFinset
  set zs : ℝ := Real.exp ((((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ))
  set wRos : Finset ℕ → ℝ := fun D => rosserSubsetWeight false g.cap (T_N ++ H_N) D
  set cAbs : Finset ℕ × Finset ℕ → ℝ := fun p =>
    |upperConductorCoeff (fun D_h => wRos (p.1 ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN p.2|
  set S_act := ((E_tN.powerset ×ˢ E_hN.powerset).erase (∅, ∅)).filter (fun p => cAbs p ≠ 0)
  have hS_act_sub : S_act ⊆ (E_tN.powerset ×ˢ E_hN.powerset).erase (∅, ∅) := Finset.filter_subset _ _
  -- Extract `sharp = true`, `exHi = 0`, `checkHybridBranchGeom` for `br0` & `br1`, and `checkFamDecompExtra` fields
  have hvar_u := hvar
  dsimp only [f] at hvar_u
  unfold checkFamVariant at hvar_u
  simp only [Bool.and_eq_true, beq_iff_eq] at hvar_u
  obtain ⟨⟨⟨hsharp_t, hex0_eq⟩, hbr0_geom⟩, hbr1_geom⟩ := hvar_u
  subst hsharp_t
  subst hex0_eq
  have hex_u := hextra
  dsimp only [f] at hex_u
  unfold checkFamDecompExtra fwQrIdx at hex_u
  simp only [hqr, Bool.and_eq_true] at hex_u
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hokSp, _⟩, hstrips⟩, hbr0_cut_b⟩, hbr1_cut_b⟩, hnz0⟩, hnz1⟩, hnz2⟩, hnz3⟩, hnz4⟩ := hex_u
  have hsp_wf : sp.rLo.WF ∧ sp.rHi.WF ∧ sp.midRamp.WF ∧ sp.trans.WF :=
    ⟨(RatQ.isPos_iff.mp hokSp.1.1.1.1.2).2, (RatQ.isPos_iff.mp hokSp.1.1.1.2).2,
     (RatQ.isNonneg_iff.mp hokSp.1.2).2, (RatQ.isNonneg_iff.mp hokSp.1.1.2).2⟩
  -- Unpack `hbr0_cut_b`, `hbr1_cut_b`
  have hbr0_cut : let p := unpack7 br0.idxPack
      let cutQ : RatQ := ⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩
      checkEnvCutLo k p.1 cutQ = true ∧ checkEnvCutLo k p.2.1 cutQ = true ∧
      checkEnvCutLo k p.2.2.1 cutQ = true ∧ checkEnvCutLo k p.2.2.2.1 cutQ = true ∧
      checkEnvCutLo k p.2.2.2.2.1 cutQ = true ∧ checkEnvCutLo k p.2.2.2.2.2.1 cutQ = true ∧
      checkEnvCutLo k p.2.2.2.2.2.2 cutQ = true := by
    exact ⟨hbr0_cut_b.1.1.1.1.1.1, hbr0_cut_b.1.1.1.1.1.2, hbr0_cut_b.1.1.1.1.2,
      hbr0_cut_b.1.1.1.2, hbr0_cut_b.1.1.2, hbr0_cut_b.1.2, hbr0_cut_b.2⟩
  have hbr1_cut : let p := unpack7 br1.idxPack
      let cutQ : RatQ := ⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩
      checkEnvCutLo k p.1 cutQ = true ∧ checkEnvCutLo k p.2.1 cutQ = true ∧
      checkEnvCutLo k p.2.2.1 cutQ = true ∧ checkEnvCutLo k p.2.2.2.1 cutQ = true ∧
      checkEnvCutLo k p.2.2.2.2.1 cutQ = true ∧ checkEnvCutLo k p.2.2.2.2.2.1 cutQ = true ∧
      checkEnvCutLo k p.2.2.2.2.2.2 cutQ = true := by
    exact ⟨hbr1_cut_b.1.1.1.1.1.1, hbr1_cut_b.1.1.1.1.1.2, hbr1_cut_b.1.1.1.1.2,
      hbr1_cut_b.1.1.1.2, hbr1_cut_b.1.1.2, hbr1_cut_b.1.2, hbr1_cut_b.2⟩
  -- Extract canonical `wR` from `br0`'s `rD0` window + prove `wS.wf` and `0 < sp.midRamp.val`
  have hwS_cut := checkFamDecompExtra_sWin hextra
  have hwS_spec := checkEnvCutLo_spec (show (⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ : RatQ).WF from hsi) hwS hwS_cut
  have hwS_wf : wS.2.1.WF ∧ wS.2.2.1.WF ∧ wS.2.2.2.1.WF ∧ wS.2.2.2.2.WF :=
    ⟨hwS_spec.2.1, hwS_spec.2.2.1, hwS_spec.2.2.2.1, hwS_spec.2.2.2.2.1⟩
  have hrD0_ex : ∃ wR ciR mdR, envLookupBMax k (unpack7 br0.idxPack).2.2.2.1 = some (wR, ciR, mdR) ∧
      wR.1.WF ∧ wR.2.1.WF ∧ wR.2.2.1.WF ∧ wR.2.2.2.1.WF ∧ wR.2.2.2.2.WF ∧
      (⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ : RatQ).val < wR.2.1.val - wR.2.2.2.1.val := by
    have hc := hbr0_cut.2.2.2.1
    unfold checkEnvCutLo at hc
    cases hg : envLookupBMax k (unpack7 br0.idxPack).2.2.2.1 with
    | none => simp [hg] at hc
    | some trip =>
      rcases trip with ⟨wR, ciR, mdR⟩
      have hsp := checkEnvCutLo_spec (show (⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ : RatQ).WF from hsi) hg hc
      exact ⟨wR, ciR, mdR, rfl, hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2⟩
  obtain ⟨wR, ciR, mdR, hgwR, hwR1_wf, hwRa_wf, hwRb_wf, hwRwLo_wf, hwRwHi_wf, hwR_cut_lt⟩ := hrD0_ex
  -- Extract `wR` parameter equalities & `0 < sp.midRamp.val` from `hbr0_geom`
  have hwR_eq_and_pos : (wR.2.1.val = sp.rLo.val ∧ wR.2.2.1.val = sp.rHi.val ∧ wR.2.2.2.1.val = sp.midRamp.val ∧
      wR.2.2.2.2.val = if sp.trans.isPos then sp.trans.val else sp.midRamp.val) ∧ 0 < sp.midRamp.val := by
    have hbg := hbr0_geom
    unfold checkHybridBranchGeom at hbg
    dsimp only at hbg
    cases h0 : envLookupBMax k (unpack7 br0.idxPack).1 with
    | none => simp [h0] at hbg
    | some _ =>
      cases h1 : envLookupBMax k (unpack7 br0.idxPack).2.1 with
      | none => simp [h0, h1] at hbg
      | some _ =>
        cases h2 : envLookupBMax k (unpack7 br0.idxPack).2.2.1 with
        | none => simp [h0, h1, h2] at hbg
        | some _ =>
          cases h4 : envLookupBMax k (unpack7 br0.idxPack).2.2.2.2.1 with
          | none => simp [h0, h1, h2, hgwR, h4] at hbg
          | some _ =>
            cases h5 : envLookupBMax k (unpack7 br0.idxPack).2.2.2.2.2.1 with
            | none => simp [h0, h1, h2, hgwR, h4, h5] at hbg
            | some _ =>
              cases h6 : envLookupBMax k (unpack7 br0.idxPack).2.2.2.2.2.2 with
              | none => simp [h0, h1, h2, hgwR, h4, h5, h6] at hbg
              | some _ =>
                simp only [h0, h1, h2, hgwR, h4, h5, h6, Bool.and_eq_true] at hbg
                have hrRW_wf : (if sp.trans.isPos then sp.trans else sp.midRamp).WF := by
                  split_ifs <;> [exact hsp_wf.2.2.2; exact hsp_wf.2.2.1]
                have h4v : wR.2.2.2.2.val = if sp.trans.isPos then sp.trans.val else sp.midRamp.val := by
                  have := ratEq_val hwRwHi_wf hrRW_wf hbg.1.1.2
                  rw [this]; split_ifs <;> rfl
                have hmr_eq := ratEq_val hwRwLo_wf hsp_wf.2.2.1 hbg.1.1.1.2
                have hwpos := checkWinPos_wf hwRb_wf hbg.2
                exact ⟨⟨ratEq_val hwRa_wf hsp_wf.1 hbg.1.1.1.1.1.2,
                  ratEq_val hwRb_wf hsp_wf.2.1 hbg.1.1.1.1.2, hmr_eq, h4v⟩, hmr_eq ▸ hwpos.2.2.2.2.1⟩
  obtain ⟨hwR_eq, hmr_pos⟩ := hwR_eq_and_pos
  -- Extract QR bounds `(q0, qh, r0, rh)` and strip bounds `(e0, e1)`
  obtain ⟨q0, qh, r0, rh, hqBd, hrBd, hQr_encl⟩ := qr_Q_R_l2_bounds heven hQr hqr hqHi_le_rHi
  obtain ⟨e0, e1, he0_nn, he1_nn, hStr_encl, hStr_l2⟩ :=
    hybrid_strip_l2_bound c.swPrimMoments heven hQr hqr hstrips hwR_eq.2.2.1 hwR_eq.2.2.2
  set diagVal := max r0 e0
  have hdiag_nn : 0 ≤ diagVal := le_trans hrBd.1 (le_max_left r0 e0)
  -- Extract all 5 moment bundles `0, 1, 2, 3, 4`
  obtain ⟨m0, l0, hm0, hl0, hM0, hL0, hcnt0, hlog0⟩ := groupMom_deletion_at hsi hTH hMom (sn := 0) (by lia) hnz0
  obtain ⟨m1q, l1q, hm1q, hl1q, hM1q, hL1q, hcnt1q, hlog1q⟩ := groupMom_deletion_at hsi hTH hMom (sn := 1) (by lia) hnz1
  obtain ⟨m2h, l2h, hm2h, hl2h, hM2h, hL2h, hcnt2h, hlog2h⟩ := groupMom_deletion_at hsi hTH hMom (sn := 2) (by lia) hnz2
  obtain ⟨m3q, l3q, hm3q, hl3q, hM3q, hL3q, hcnt3q, hlog3q⟩ := groupMom_deletion_at hsi hTH hMom (sn := 3) (by lia) hnz3
  obtain ⟨m4, l4, hm4, hl4, hM4, hL4, hcnt4, hlog4⟩ := groupMom_deletion_at hsi hTH hMom (sn := 4) (by lia) hnz4
  -- Sieve pair properties on `S_act`
  have hEtN_info : ∀ ℓ ∈ E_tN, ℓ.Prime ∧ 3 ≤ ℓ ∧ (ℓ : ℝ) ≤ zs := fun ℓ hℓ => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hℓ)
    exact hTH.Et_pr x (List.mem_filter.mp hx).1
  have hEhN_info : ∀ ℓ ∈ E_hN, ℓ.Prime ∧ 3 ≤ ℓ ∧ (ℓ : ℝ) ≤ zs := fun ℓ hℓ => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hℓ)
    exact hTH.Eh_pr x (List.mem_filter.mp hx).1
  have hdisj_N : Disjoint E_tN E_hN := Finset.disjoint_left.mpr fun ℓ h1 h2 => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h1)
    obtain ⟨b, hb, hba⟩ := List.mem_map.mp (List.mem_toFinset.mp h2)
    exact hTH.disj_TH a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 hba.symm
  have hEh3 : ∀ p ∈ E_h, 3 ≤ p := fun p hp => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact (hTH.Eh_pr x hx).2.1
  have hPR_nn : 0 ≤ P_R E_h N := (P_R_pos hEh3 N).le
  let D_fac : Finset ℕ × Finset ℕ → ℝ := fun p => effDiagFactor c.swPrimMoments p.2
  let C_fac : Finset ℕ × Finset ℕ → ℝ := fun p => effSpaceFactor c.swPrimMoments p.2 / ((∏ ℓ ∈ p.1, ℓ : ℕ) : ℝ)
  let wB0 : Finset ℕ × Finset ℕ → ℝ := fun p => P_R E_h N * cAbs p * (∏ ℓ ∈ p.2, ((ℓ : ℝ) - 1)) * Real.sqrt (D_fac p)
  let wB1 : Finset ℕ × Finset ℕ → ℝ := fun p => P_R E_h N * cAbs p * (∏ ℓ ∈ p.2, ((ℓ : ℝ) - 1)) * Real.sqrt (C_fac p)
  let logP : Finset ℕ × Finset ℕ → ℝ := fun p => Real.log ((((∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ) : ℕ) : ℝ))
  have hD_nn : ∀ p ∈ S_act, 0 ≤ D_fac p := fun p hp =>
    effDiagFactor_nonneg _ fun ℓ hℓ => (hEhN_info ℓ (Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_erase.mp (hS_act_sub hp)).2).2 hℓ)).2.1
  have hC_nn : ∀ p ∈ S_act, 0 ≤ C_fac p := fun p hp =>
    div_nonneg (effSpaceFactor_nonneg _ fun ℓ hℓ => (hEhN_info ℓ (Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_erase.mp (hS_act_sub hp)).2).2 hℓ)).2.1)
      (Nat.cast_nonneg _)
  have hphi_nn : ∀ p ∈ S_act, 0 ≤ ∏ ℓ ∈ p.2, ((ℓ : ℝ) - 1) := fun p hp => Finset.prod_nonneg fun ℓ hℓ => by
    have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (hEhN_info ℓ (Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_erase.mp (hS_act_sub hp)).2).2 hℓ)).2.1
    linarith
  have hwB0_nn : ∀ p ∈ S_act, 0 ≤ wB0 p := fun p hp =>
    mul_nonneg (mul_nonneg (mul_nonneg hPR_nn (abs_nonneg _)) (hphi_nn p hp)) (Real.sqrt_nonneg _)
  have hwB1_nn : ∀ p ∈ S_act, 0 ≤ wB1 p := fun p hp =>
    mul_nonneg (mul_nonneg (mul_nonneg hPR_nn (abs_nonneg _)) (hphi_nn p hp)) (Real.sqrt_nonneg _)
  have hlog_nn : ∀ p ∈ S_act, 0 ≤ logP p := fun p hp => by
    have hp1 := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_erase.mp (hS_act_sub hp)).2).1
    have hp2 := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_erase.mp (hS_act_sub hp)).2).2
    exact Real.log_nonneg (by exact_mod_cast (mul_pos
      (Finset.prod_pos fun ℓ hℓ => (hEhN_info ℓ (hp2 hℓ)).1.pos)
      (Finset.prod_pos fun ℓ hℓ => (hEtN_info ℓ (hp1 hℓ)).1.pos)))
  have hlog_le : ∀ p ∈ S_act, logP p ≤ (g.cap : ℝ) / (c.stepInv : ℝ) := fun p hp => by
    have hne : upperConductorCoeff (fun D_h => wRos (p.1 ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN p.2 ≠ 0 := by
      intro hz; exact (Finset.mem_filter.mp hp).2 (by dsimp [cAbs]; rw [hz, abs_zero])
    have hp_prod := Finset.mem_product.mp (Finset.mem_erase.mp (hS_act_sub hp)).2
    have hnd_N : ((T_N ++ H_N).map Prod.fst).Nodup := by
      have hsub : T_N ++ H_N = (T ++ H).filter (fun l => decide (¬ l.1 ∣ N)) := by
        simp [T_N, H_N, List.filter_append]
      rw [hsub]; exact (List.filter_sublist.map Prod.fst).nodup hTH.nd_TH
    have hpos_N : ∀ x ∈ T_N ++ H_N, 0 < x.1 := fun x hx => by
      rcases List.mem_append.mp hx with h1 | h2
      · exact (hTH.Et_pr x (List.mem_filter.mp h1).1).1.pos
      · exact (hTH.Eh_pr x (List.mem_filter.mp h2).1).1.pos
    have hlog_N : ∀ x ∈ T_N ++ H_N, Real.log (x.1 : ℝ) ≤ (x.2 : ℝ) / (c.stepInv : ℝ) := fun x hx => by
      rcases List.mem_append.mp hx with h1 | h2
      · exact hTH.TH_log_elem x (List.mem_append_left H (List.mem_filter.mp h1).1)
      · exact hTH.TH_log_elem x (List.mem_append_right T (List.mem_filter.mp h2).1)
    exact activePairs_log_le_cap hsi hnd_N hpos_N hlog_N
      (Finset.mem_powerset.mp hp_prod.1) (Finset.mem_powerset.mp hp_prod.2) hne
  -- Moment sum identities for `wB0` (`0, 1/4, 1/2`) and `wB1` (`1/2, 3/4, 1`)
  have hsum_id : ∀ p ∈ S_act,
      wB0 p * Real.sqrt (D_fac p) = P_R E_h N * ((effInterpWeight c.swPrimMoments 0 p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-(0 : ℝ))) * cAbs p) ∧
      wB0 p * (D_fac p ^ (1 / 4 : ℝ) * C_fac p ^ (1 / 4 : ℝ)) = P_R E_h N * ((effInterpWeight c.swPrimMoments (1 / 4) p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-(1 / 4 : ℝ))) * cAbs p) ∧
      wB0 p * Real.sqrt (C_fac p) = P_R E_h N * ((effInterpWeight c.swPrimMoments (1 / 2) p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-(1 / 2 : ℝ))) * cAbs p) ∧
      wB1 p * Real.sqrt (D_fac p) = P_R E_h N * ((effInterpWeight c.swPrimMoments (1 / 2) p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-(1 / 2 : ℝ))) * cAbs p) ∧
      wB1 p * (D_fac p ^ (1 / 4 : ℝ) * C_fac p ^ (1 / 4 : ℝ)) = P_R E_h N * ((effInterpWeight c.swPrimMoments (3 / 4) p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-(3 / 4 : ℝ))) * cAbs p) ∧
      wB1 p * Real.sqrt (C_fac p) = P_R E_h N * ((effInterpWeight c.swPrimMoments 1 p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-(1 : ℝ))) * cAbs p) := by
    intro p hp
    have hp_prod := Finset.mem_product.mp (Finset.mem_erase.mp (hS_act_sub hp)).2
    have hUh3 : ∀ ℓ ∈ p.2, 3 ≤ ℓ := fun ℓ hℓ => (hEhN_info ℓ (Finset.mem_powerset.mp hp_prod.2 hℓ)).2.1
    have hDt_pos : ∀ ℓ ∈ p.1, 0 < ℓ := fun ℓ hℓ => (hEtN_info ℓ (Finset.mem_powerset.mp hp_prod.1 hℓ)).1.pos
    have hid := effInterpWeight_mul_identities c.swPrimMoments hUh3 hDt_pos
    dsimp only at hid
    have hcast : ((∏ ℓ ∈ p.1, ℓ : ℕ) : ℝ) = ∏ ℓ ∈ p.1, (ℓ : ℝ) := by push_cast; rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [wB0, D_fac]; rw [← hcast, ← hid.1]; ring
    · dsimp [wB0, D_fac, C_fac]; rw [← hcast, ← hid.2.1]; ring
    · dsimp [wB0, D_fac, C_fac]; rw [← hcast, ← hid.2.2.1]; ring
    · dsimp [wB1, D_fac, C_fac]; rw [← hcast, ← hid.2.2.1]; ring
    · dsimp [wB1, D_fac, C_fac]; rw [← hcast, ← hid.2.2.2.1]; ring
    · dsimp [wB1, C_fac]; rw [← hcast, ← hid.2.2.2.2]; ring
  have hsum_le_of : ∀ (sn : ℕ) (σ : ℝ), (sn : ℝ) / 4 = σ → ∀ (mVal : ℝ),
      P_R E_h N * ∑ p ∈ S_act, (effInterpWeight c.swPrimMoments ((sn : ℝ) / 4) p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-((sn : ℝ) / 4))) * cAbs p ≤ mVal →
      ∀ (gF : Finset ℕ × Finset ℕ → ℝ),
      (∀ p ∈ S_act, gF p = P_R E_h N * ((effInterpWeight c.swPrimMoments σ p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-σ)) * cAbs p)) →
      ∑ p ∈ S_act, gF p ≤ mVal := by
    intro sn σ hσ mVal hcnt gF heq
    rw [hσ] at hcnt
    rw [Finset.sum_congr rfl heq, ← Finset.mul_sum]
    exact hcnt
  have hlog_le_of : ∀ (sn : ℕ) (σ : ℝ), (sn : ℝ) / 4 = σ → ∀ (lVal : ℝ),
      P_R E_h N * ∑ p ∈ S_act, (effInterpWeight c.swPrimMoments ((sn : ℝ) / 4) p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-((sn : ℝ) / 4))) * cAbs p * logP p ≤ lVal →
      ∀ (gF : Finset ℕ × Finset ℕ → ℝ),
      (∀ p ∈ S_act, gF p = P_R E_h N * ((effInterpWeight c.swPrimMoments σ p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-σ)) * cAbs p)) →
      ∑ p ∈ S_act, gF p * logP p ≤ lVal := by
    intro sn σ hσ lVal hlg gF heq
    rw [hσ] at hlg
    have hcongr : ∀ p ∈ S_act, gF p * logP p = P_R E_h N * ((effInterpWeight c.swPrimMoments σ p.2 * (∏ ℓ ∈ p.1, (ℓ : ℝ)) ^ (-σ)) * cAbs p * logP p) :=
      fun p hp => by rw [heq p hp]; ring
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
    exact hlg
  -- Obtain QR entry `qr0` once so we can instantiate `hybrid_branch_spec_bound` for `br0` & `br1`
  obtain ⟨qr0, hqr0, _, _, _⟩ := hQr qrIdx sp mp hqr
  have hQr0_encl := hQr_encl qr0 hqr0
  have hStr0_encl := hStr_encl qr0 hqr0
  have hDiag_or : SciHi.MemUpper diagVal qr0.r0 ∨ SciHi.MemUpper diagVal qr0.e0 := by
    by_cases hle : r0 ≤ e0
    · exact Or.inr (by simpa [diagVal, max_eq_right hle] using hStr0_encl.1)
    · exact Or.inl (by simpa [diagVal, max_eq_left (le_of_not_ge hle)] using hQr0_encl.2.2.1)
  -- Run `hybrid_branch_spec_bound` for `br0` and `br1`
  have hbr0_res := hybrid_branch_spec_bound (grids := grids) (k := k) (N := N) (c := c) (g := g)
    (sp := sp) (wS := wS) (wR := wR) (br := br0)
    (r1Sci := qr0.rh) (e1Sci := qr0.e1) (qScale := qr0.q0)
    (mBase := g.m0) (mQuart := g.mQuarter) (mHalfBr := g.mHalf)
    (S_act := S_act) (wBase := wB0) (D_fac := D_fac) (C_fac := C_fac) (logP := logP)
    (qVal := q0) (diagVal := diagVal) (r1Val := rh) (e1Val := e1)
    (m0v := m0) (l0v := l0) (mQv := m1q) (lQv := l1q) (mHv := m2h) (lHv := l2h)
    hsi hbDen hhi hkm hEnv hbr0_geom hbr0_cut hwS_wf hwR_eq hsp_wf
    hqBd.1 hdiag_nn hrBd.2.1 he1_nn hm0 hl0 hm1q hl1q hm2h hl2h
    hQr0_encl.1 hQr0_encl.2.2.2 hStr0_encl.2 hM0 hL0 hM1q hL1q hM2h hL2h
    hwB0_nn hD_nn hC_nn hlog_nn hlog_le
    (hsum_le_of 0 0 (by norm_num) m0 (hcnt0 S_act hS_act_sub) _ fun p hp => (hsum_id p hp).1)
    (hlog_le_of 0 0 (by norm_num) l0 (hlog0 S_act hS_act_sub) _ fun p hp => (hsum_id p hp).1)
    (hsum_le_of 1 (1 / 4) (by norm_num) m1q (hcnt1q S_act hS_act_sub) _ fun p hp => (hsum_id p hp).2.1)
    (hlog_le_of 1 (1 / 4) (by norm_num) l1q (hlog1q S_act hS_act_sub) _ fun p hp => (hsum_id p hp).2.1)
    (hsum_le_of 2 (1 / 2) (by norm_num) m2h (hcnt2h S_act hS_act_sub) _ fun p hp => (hsum_id p hp).2.2.1)
    (hlog_le_of 2 (1 / 2) (by norm_num) l2h (hlog2h S_act hS_act_sub) _ fun p hp => (hsum_id p hp).2.2.1)
  have hbr1_res := hybrid_branch_spec_bound (grids := grids) (k := k) (N := N) (c := c) (g := g)
    (sp := sp) (wS := wS) (wR := wR) (br := br1)
    (r1Sci := qr0.rh) (e1Sci := qr0.e1) (qScale := qr0.qh)
    (mBase := g.mHalf) (mQuart := g.mThreeQuarter) (mHalfBr := g.m1)
    (S_act := S_act) (wBase := wB1) (D_fac := D_fac) (C_fac := C_fac) (logP := logP)
    (qVal := qh) (diagVal := diagVal) (r1Val := rh) (e1Val := e1)
    (m0v := m2h) (l0v := l2h) (mQv := m3q) (lQv := l3q) (mHv := m4) (lHv := l4)
    hsi hbDen hhi hkm hEnv hbr1_geom hbr1_cut hwS_wf hwR_eq hsp_wf
    hqBd.2.1 hdiag_nn hrBd.2.1 he1_nn hm2h hl2h hm3q hl3q hm4 hl4
    hQr0_encl.2.1 hQr0_encl.2.2.2 hStr0_encl.2 hM2h hL2h hM3q hL3q hM4 hL4
    hwB1_nn hD_nn hC_nn hlog_nn hlog_le
    (hsum_le_of 2 (1 / 2) (by norm_num) m2h (hcnt2h S_act hS_act_sub) _ fun p hp => (hsum_id p hp).2.2.2.1)
    (hlog_le_of 2 (1 / 2) (by norm_num) l2h (hlog2h S_act hS_act_sub) _ fun p hp => (hsum_id p hp).2.2.2.1)
    (hsum_le_of 3 (3 / 4) (by norm_num) m3q (hcnt3q S_act hS_act_sub) _ fun p hp => (hsum_id p hp).2.2.2.2.1)
    (hlog_le_of 3 (3 / 4) (by norm_num) l3q (hlog3q S_act hS_act_sub) _ fun p hp => (hsum_id p hp).2.2.2.2.1)
    (hsum_le_of 4 1 (by norm_num) m4 (hcnt4 S_act hS_act_sub) _ fun p hp => (hsum_id p hp).2.2.2.2.2)
    (hlog_le_of 4 1 (by norm_num) l4 (hlog4 S_act hS_act_sub) _ fun p hp => (hsum_id p hp).2.2.2.2.2)
  obtain ⟨E0_S0, E0_SH, E0_Smin, E0_Rmin, t0Val, ht0_nn, h0_nn, h0_env, h0_int, h0_bd, h0_encl⟩ := hbr0_res
  obtain ⟨E1_S0, E1_SH, E1_Smin, E1_Rmin, t1Val, ht1_nn, h1_nn, h1_env, h1_int, h1_bd, h1_encl⟩ := hbr1_res
  -- Pointwise spectral integrand bound: `P_R * famSpecIntegrand t ≤ G0 t + G1 t`
  have hcut_val : (⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ : RatQ).val =
      (((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ) := by unfold RatQ.val; push_cast; rfl
  have hpt : ∀ t : ℝ, P_R E_h N * famSpecIntegrand k c T_N H_N g.cap N sp f t ≤
      (swMellinKerNorm c.mode t *
        ∑ p ∈ S_act, q0 * wB0 p *
          (Real.sqrt (D_fac p) * diagVal * E0_S0 p t +
           Real.sqrt (C_fac p) * e1 * E0_SH p t +
           min (Real.sqrt (C_fac p) * rh * E0_Smin p t)
               (Real.sqrt (D_fac p) * E0_Rmin p t * E0_Smin p t))) +
      (swMellinKerNorm c.mode t *
        ∑ p ∈ S_act, qh * wB1 p *
          (Real.sqrt (D_fac p) * diagVal * E1_S0 p t +
           Real.sqrt (C_fac p) * e1 * E1_SH p t +
           min (Real.sqrt (C_fac p) * rh * E1_Smin p t)
               (Real.sqrt (D_fac p) * E1_Rmin p t * E1_Smin p t))) := by
    intro t
    unfold famSpecIntegrand
    rw [mul_left_comm, ← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left ?_ (swMellinKerNorm_nonneg c.mode t)
    -- Restrict the outer sum from `S_pairs` to `S_act` (terms outside `S_act` have `cAbs p = 0`)
    have hsum_act :
        (∑ p ∈ (E_tN.powerset ×ˢ E_hN.powerset).erase (∅, ∅),
          (|upperConductorCoeff (fun D_h => wRos (p.1 ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN p.2| /
            (Nat.totient (∏ ℓ ∈ p.1, ℓ) : ℝ)) *
          ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
            ∑ χ_t ∈ (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1 else Finset.univ),
              famCharTripleNorm k sp f N (coprimeDirichletCharMul ψ_h χ_t) t) =
        ∑ p ∈ S_act,
          (cAbs p / (Nat.totient (∏ ℓ ∈ p.1, ℓ) : ℝ)) *
          ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
            ∑ χ_t ∈ (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1 else Finset.univ),
              famCharTripleNorm k sp f N (coprimeDirichletCharMul ψ_h χ_t) t := by
      refine (Finset.sum_subset hS_act_sub ?_).symm
      intro p hp hnot
      have hc0 : cAbs p = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hp, hne⟩)
      change (cAbs p / _) * _ = 0
      rw [hc0, zero_div, zero_mul]
    rw [hsum_act, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_prod := Finset.mem_product.mp (Finset.mem_erase.mp (hS_act_sub hp)).2
    have hDt_sub : p.1 ⊆ E_tN := Finset.mem_powerset.mp hp_prod.1
    have hUh_sub : p.2 ⊆ E_hN := Finset.mem_powerset.mp hp_prod.2
    have hDt_pr : ∀ ℓ ∈ p.1, ℓ.Prime := fun ℓ hℓ => (hEtN_info ℓ (hDt_sub hℓ)).1
    have hDt3 : ∀ ℓ ∈ p.1, 3 ≤ ℓ := fun ℓ hℓ => (hEtN_info ℓ (hDt_sub hℓ)).2.1
    have hUh_pr : ∀ ℓ ∈ p.2, ℓ.Prime := fun ℓ hℓ => (hEhN_info ℓ (hUh_sub hℓ)).1
    have hUh3 : ∀ ℓ ∈ p.2, 3 ≤ ℓ := fun ℓ hℓ => (hEhN_info ℓ (hUh_sub hℓ)).2.1
    have hdisj_p : Disjoint p.2 p.1 := (hdisj_N.mono hDt_sub hUh_sub).symm
    have htot_dt : (Nat.totient (∏ ℓ ∈ p.1, ℓ) : ℝ) = ∏ ℓ ∈ p.1, ((ℓ : ℝ) - 1) :=
      totient_prod_primes_sw p.1 hDt_pr
    set φ_u := ∏ ℓ ∈ p.2, ((ℓ : ℝ) - 1)
    set φ_d := ∏ ℓ ∈ p.1, ((ℓ : ℝ) - 1)
    have hphi_u_pos : 0 < φ_u := Finset.prod_pos fun ℓ hℓ => by
      have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hUh3 ℓ hℓ
      linarith
    have hphi_d_pos : 0 < φ_d := Finset.prod_pos fun ℓ hℓ => by
      have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hDt3 ℓ hℓ
      linarith
    set d_mod := (∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ)
    have hd_mod_pos : 0 < d_mod :=
      mul_pos (Finset.prod_pos fun ℓ hℓ => (hUh_pr ℓ hℓ).pos) (Finset.prod_pos fun ℓ hℓ => (hDt_pr ℓ hℓ).pos)
    have : NeZero d_mod := ⟨hd_mod_pos.ne'⟩
    -- Coprimality of `wS`, `wR`, `swRPrimes`, and both strips to `d_mod`
    have hcop_of_gt : ∀ r : ℕ, r.Prime → (((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ) < Real.log (r : ℝ) →
        Nat.Coprime r d_mod := fun r hr hlog =>
      coprime_prod_of_prime_gt hr ((Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hr.pos)).mp hlog)
        (fun ℓ hℓ => ⟨hUh_pr ℓ hℓ, (hEhN_info ℓ (hUh_sub hℓ)).2.2⟩)
        (fun ℓ hℓ => ⟨hDt_pr ℓ hℓ, (hEtN_info ℓ (hDt_sub hℓ)).2.2⟩)
    have hS_cop : ∀ s ∈ swTrapPrimes N wS.2.1.val wS.2.2.1.val wS.2.2.2.1.val wS.2.2.2.2.val,
        Nat.Coprime s d_mod := fun s hs =>
      hcop_of_gt s (mem_swSharpPrimes_iff.mp hs).1
        ((hcut_val ▸ hwS_spec.2.2.2.2.2).trans (mem_swSharpPrimes_log_iff.mp hs).2.2.1)
    have hwR_cop : ∀ r ∈ swTrapPrimes N wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val,
        Nat.Coprime r d_mod := fun r hr =>
      hcop_of_gt r (mem_swSharpPrimes_iff.mp hr).1
        ((hcut_val ▸ hwR_cut_lt).trans (mem_swSharpPrimes_log_iff.mp hr).2.2.1)
    have hR_cop : ∀ r ∈ swRPrimes N sp, Nat.Coprime r d_mod := fun r hr =>
      hcop_of_gt r (mem_swSharpPrimes_iff.mp hr).1 (hcut_lt_rLo.trans (mem_swSharpPrimes_log_iff.mp hr).2.2.1)
    have hL_cop : ∀ r ∈ swSharpPrimes N (sp.rLo.val - sp.midRamp.val) sp.rLo.val, Nat.Coprime r d_mod := fun r hr =>
      hcop_of_gt r (mem_swSharpPrimes_iff.mp hr).1
        (((hcut_val ▸ hwR_cut_lt).trans_eq (by rw [hwR_eq.1, hwR_eq.2.2.1])).trans (mem_swSharpPrimes_log_iff.mp hr).2.2.1)
    have hRight_cop : sp.trans.isPos = false →
        ∀ r ∈ swSharpPrimes N sp.rHi.val (sp.rHi.val + sp.midRamp.val), Nat.Coprime r d_mod := fun _ r hr =>
      hcop_of_gt r (mem_swSharpPrimes_iff.mp hr).1
        ((hcut_lt_rLo.trans_le hrLe).trans (mem_swSharpPrimes_log_iff.mp hr).2.2.1)
    -- Uniform envelope bounds `ES_all` and `ER_all` across all nonprincipal `(ψ_h, χ_t) ∈ S_nt`
    set S_prim := (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive)
    set S_dt_nt := if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1 else Finset.univ
    set S_nt := S_prim ×ˢ S_dt_nt
    set S_char := S_prim ×ˢ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ)))
    have hS_nt_sub : S_nt ⊆ S_char := Finset.product_subset_product_right (by dsimp [S_dt_nt]; split_ifs <;> simp)
    set ES_all := min (min (E0_S0 p t) (min (E0_SH p t) (E0_Smin p t)))
                      (min (E1_S0 p t) (min (E1_SH p t) (E1_Smin p t)))
    set ER_all := min (E0_Rmin p t) (E1_Rmin p t)
    have h0_nn_p := h0_nn p hp t
    have h1_nn_p := h1_nn p hp t
    have hES_nn : 0 ≤ ES_all :=
      le_min (le_min h0_nn_p.1 (le_min h0_nn_p.2.1 h0_nn_p.2.2.1))
             (le_min h1_nn_p.1 (le_min h1_nn_p.2.1 h1_nn_p.2.2.1))
    have hER_nn : 0 ≤ ER_all := le_min h0_nn_p.2.2.2 h1_nn_p.2.2.2
    have hES_le_0 : ES_all ≤ E0_S0 p t ∧ ES_all ≤ E0_SH p t ∧ ES_all ≤ E0_Smin p t :=
      ⟨(min_le_left _ _).trans (min_le_left _ _),
       (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
       (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
    have hES_le_1 : ES_all ≤ E1_S0 p t ∧ ES_all ≤ E1_SH p t ∧ ES_all ≤ E1_Smin p t :=
      ⟨(min_le_right _ _).trans (min_le_left _ _),
       (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
       (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
    have hnt_env : ∀ idx ∈ S_nt,
        ‖primeCharSum (famSSet k N f) (famSWeight k f) (coprimeDirichletCharMul idx.1 idx.2) t‖ ≤ ES_all ∧
        ‖primeCharSum (swTrapPrimes N wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val)
          (fun r => trapezoidWindow wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val (Real.log (r : ℝ)))
          (coprimeDirichletCharMul idx.1 idx.2) t‖ ≤ ER_all := by
      intro idx hidx
      obtain ⟨hψ, hχ⟩ := Finset.mem_product.mp hidx
      have hψp : idx.1.IsPrimitive := (Finset.mem_filter.mp hψ).2
      have hcond := coprimeDirichletCharMul_cond_gt_one hUh_pr hDt_pr hdisj_p hψp hχ
      have hcond_pos : 0 < (coprimeDirichletCharMul idx.1 idx.2).conductor := by have := hcond.2.1; lia
      have : NeZero (coprimeDirichletCharMul idx.1 idx.2).conductor := ⟨hcond_pos.ne'⟩
      have he0 := h0_env p hp _ (coprimeDirichletCharMul idx.1 idx.2).primitiveCharacter
        (coprimeDirichletCharMul idx.1 idx.2).primitiveCharacter_isPrimitive hcond.2.1 hcond.2.2 t
      have he1 := h1_env p hp _ (coprimeDirichletCharMul idx.1 idx.2).primitiveCharacter
        (coprimeDirichletCharMul idx.1 idx.2).primitiveCharacter_isPrimitive hcond.2.1 hcond.2.2 t
      have hseq : primeCharSum (famSSet k N f) (famSWeight k f) (coprimeDirichletCharMul idx.1 idx.2) t =
          trapezoidPrimeSum wS.2.1.val wS.2.2.1.val wS.2.2.2.1.val wS.2.2.2.2.val N
            (coprimeDirichletCharMul idx.1 idx.2).primitiveCharacter t := by
        unfold famSSet famSWeight; dsimp only [f]; rw [hwS]
        exact swTrapPrimeCharSum_eq_trapezoidPrimeSum hS_cop _ t
      have hreq : primeCharSum (swTrapPrimes N wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val)
          (fun r => trapezoidWindow wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val (Real.log (r : ℝ)))
          (coprimeDirichletCharMul idx.1 idx.2) t =
          trapezoidPrimeSum wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val N
            (coprimeDirichletCharMul idx.1 idx.2).primitiveCharacter t :=
        swTrapPrimeCharSum_eq_trapezoidPrimeSum hwR_cop _ t
      rw [hseq, hreq]
      exact ⟨le_min (le_min he0.1 (le_min he0.2.1 he0.2.2.1))
                    (le_min he1.1 (le_min he1.2.1 he1.2.2.1)),
             le_min he0.2.2.2 he1.2.2.2⟩
    -- Cauchy-Schwarz over `S_nt`
    set SQ : (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ) × DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ)) → ℝ :=
      fun idx => ‖primeCharSum (famQSet N sp) (fun _ => 1) (coprimeDirichletCharMul idx.1 idx.2) t‖
    set SR : (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ) × DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ)) → ℝ :=
      fun idx => ‖primeCharSum (swRPrimes N sp) (swRWeight sp) (coprimeDirichletCharMul idx.1 idx.2) t‖
    have hcs_nt :
        (∑ ψ_h ∈ S_prim, ∑ χ_t ∈ S_dt_nt, famCharTripleNorm k sp f N (coprimeDirichletCharMul ψ_h χ_t) t) ≤
        ES_all * (Real.sqrt (∑ idx ∈ S_char, SQ idx ^ 2) * Real.sqrt (∑ idx ∈ S_nt, SR idx ^ 2)) := by
      have h1 :
          (∑ ψ_h ∈ S_prim, ∑ χ_t ∈ S_dt_nt, famCharTripleNorm k sp f N (coprimeDirichletCharMul ψ_h χ_t) t) ≤
          ES_all * ∑ idx ∈ S_nt, SQ idx * SR idx := by
        rw [← Finset.sum_product S_prim S_dt_nt (fun idx => famCharTripleNorm k sp f N (coprimeDirichletCharMul idx.1 idx.2) t), Finset.mul_sum]
        refine Finset.sum_le_sum fun idx hidx => ?_
        unfold famCharTripleNorm
        have hreq : famRSet k N sp f = swRPrimes N sp := rfl
        have hrw : famRWeight k sp f = swRWeight sp := rfl
        rw [hreq, hrw, mul_comm ES_all]
        exact mul_le_mul_of_nonneg_left (hnt_env idx hidx).1 (by positivity)
      have h2 := finset_cauchy_schwarz_sqrt S_nt SQ SR (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
      have h3 : Real.sqrt (∑ idx ∈ S_nt, SQ idx ^ 2) ≤ Real.sqrt (∑ idx ∈ S_char, SQ idx ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg hS_nt_sub fun _ _ _ => sq_nonneg _)
      exact h1.trans (mul_le_mul_of_nonneg_left
        (h2.trans (mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _))) hES_nn)
    -- `L²` bound on `AQ` and hybrid `min` `L²` bound on `AR`
    set sc := 1 / (φ_u * φ_d)
    have hsc_pos : 0 < sc := div_pos one_pos (mul_pos hphi_u_pos hphi_d_pos)
    set Q_cop := (famQSet N sp).filter (fun q => Nat.Coprime q d_mod)
    have hQ_cop_bd : DecompPrimeL2Bounds Q_cop (fun _ => 1) q0 qh :=
      hqBd.mono_subset (Finset.filter_subset _ _) (fun _ _ => zero_le_one) (fun _ _ => le_rfl) (fun _ _ => zero_le_one)
    have hQ_l2 := decompPrimeL2Bounds_to_mixed_l2 c.swPrimMoments hUh_pr hUh3 hDt_pr hDt3 hdisj_p
      (fun q hq => (mem_swSharpPrimes_iff.mp (Finset.mem_filter.mp hq).1).1.pos)
      (fun q hq => (Finset.mem_filter.mp hq).2) (fun _ _ => zero_le_one) hQ_cop_bd t
    have hAQ_le : Real.sqrt (sc * ∑ idx ∈ S_char, SQ idx ^ 2) ≤
        Real.sqrt (D_fac p) * q0 + Real.sqrt (C_fac p) * qh := by
      have heq : ∑ idx ∈ S_char, SQ idx ^ 2 =
          ∑ ψ_h ∈ S_prim, ∑ χ_t : DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ),
            ‖primeCharSum Q_cop (fun _ => 1) (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2 := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun ψ_h _ => Finset.sum_congr rfl fun χ_t _ => ?_
        dsimp [SQ]; rw [primeCharSum_eq_filter_coprime]
      rw [heq]; exact hQ_l2
    have hR_l2 := decompPrimeL2Bounds_to_mixed_l2 c.swPrimMoments hUh_pr hUh3 hDt_pr hDt3 hdisj_p
      (fun r hr => (mem_swSharpPrimes_iff.mp hr).1.pos) hR_cop
      (fun r _ => swRWeight_nonneg sp r) hrBd t
    have hAR_way1 : Real.sqrt (sc * ∑ idx ∈ S_nt, SR idx ^ 2) ≤
        Real.sqrt (D_fac p) * diagVal + Real.sqrt (C_fac p) * e1 + Real.sqrt (C_fac p) * rh := by
      have hsub : sc * ∑ idx ∈ S_nt, SR idx ^ 2 ≤ sc * ∑ idx ∈ S_char, SR idx ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hS_nt_sub fun _ _ _ => sq_nonneg _) hsc_pos.le
      have hdir : Real.sqrt (sc * ∑ idx ∈ S_char, SR idx ^ 2) ≤
          Real.sqrt (D_fac p) * r0 + Real.sqrt (C_fac p) * rh := by
        rw [Finset.sum_product]; exact hR_l2
      calc Real.sqrt (sc * ∑ idx ∈ S_nt, SR idx ^ 2)
          ≤ Real.sqrt (sc * ∑ idx ∈ S_char, SR idx ^ 2) := Real.sqrt_le_sqrt hsub
        _ ≤ Real.sqrt (D_fac p) * r0 + Real.sqrt (C_fac p) * rh := hdir
        _ ≤ Real.sqrt (D_fac p) * diagVal + Real.sqrt (C_fac p) * e1 + Real.sqrt (C_fac p) * rh := by
            have hr0_le : r0 ≤ diagVal := le_max_left r0 e0
            have h1 : Real.sqrt (D_fac p) * r0 ≤ Real.sqrt (D_fac p) * diagVal :=
              mul_le_mul_of_nonneg_left hr0_le (Real.sqrt_nonneg _)
            have h2 : 0 ≤ Real.sqrt (C_fac p) * e1 := mul_nonneg (Real.sqrt_nonneg _) he1_nn
            linarith
    have hAR_way2 : Real.sqrt (sc * ∑ idx ∈ S_nt, SR idx ^ 2) ≤
        Real.sqrt (D_fac p) * diagVal + Real.sqrt (C_fac p) * e1 + Real.sqrt (D_fac p) * ER_all := by
      set SwR : (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ) × DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ)) → ℝ :=
        fun idx => ‖primeCharSum (swTrapPrimes N wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val)
          (fun r => trapezoidWindow wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val (Real.log (r : ℝ)))
          (coprimeDirichletCharMul idx.1 idx.2) t‖
      set Sstr : (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ) × DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ)) → ℝ :=
        fun idx => ‖swHybridStripSum N sp wR (coprimeDirichletCharMul idx.1 idx.2) t‖
      have htri : Real.sqrt (∑ idx ∈ S_nt, SR idx ^ 2) ≤
          Real.sqrt (∑ idx ∈ S_nt, SwR idx ^ 2) + Real.sqrt (∑ idx ∈ S_nt, Sstr idx ^ 2) := by
        have hle1 : ∑ idx ∈ S_nt, SR idx ^ 2 ≤ ∑ idx ∈ S_nt, (SwR idx + Sstr idx) ^ 2 := by
          refine Finset.sum_le_sum fun idx _ => ?_
          have hsub_eq := swR_primeCharSum_eq_wR_sub_strips (N := N) hwR_eq.1 hwR_eq.2.1 hwR_eq.2.2.1 hwR_eq.2.2.2
            hrLe hmr_pos (coprimeDirichletCharMul idx.1 idx.2) t
          have hnm : SR idx ≤ SwR idx + Sstr idx := by
            dsimp [SR, SwR, Sstr]; rw [hsub_eq]; exact norm_sub_le _ _
          exact pow_le_pow_left₀ (norm_nonneg _) hnm 2
        exact (Real.sqrt_le_sqrt hle1).trans
          (finset_minkowski_add_sqrt S_nt SwR Sstr (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _))
      have hwR_bd : Real.sqrt (sc * ∑ idx ∈ S_nt, SwR idx ^ 2) ≤ Real.sqrt (D_fac p) * ER_all := by
        have h1 : ∑ idx ∈ S_nt, SwR idx ^ 2 ≤ (S_char.card : ℝ) * ER_all ^ 2 := by
          calc ∑ idx ∈ S_nt, SwR idx ^ 2
              ≤ ∑ _idx ∈ S_nt, ER_all ^ 2 :=
                Finset.sum_le_sum fun idx hidx => pow_le_pow_left₀ (norm_nonneg _) (hnt_env idx hidx).2 2
            _ = (S_nt.card : ℝ) * ER_all ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (S_char.card : ℝ) * ER_all ^ 2 :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hS_nt_sub) (sq_nonneg _)
        have h2 : sc * ∑ idx ∈ S_nt, SwR idx ^ 2 ≤ D_fac p * ER_all ^ 2 := by
          calc sc * ∑ idx ∈ S_nt, SwR idx ^ 2
              ≤ sc * ((S_char.card : ℝ) * ER_all ^ 2) := mul_le_mul_of_nonneg_left h1 hsc_pos.le
            _ = (sc * (S_char.card : ℝ)) * ER_all ^ 2 := by ring
            _ ≤ D_fac p * ER_all ^ 2 := mul_le_mul_of_nonneg_right
                (card_prim_char_div_le_effDiag c.swPrimMoments hUh_pr hUh3 hDt_pr hDt3) (sq_nonneg _)
        calc Real.sqrt (sc * ∑ idx ∈ S_nt, SwR idx ^ 2)
            ≤ Real.sqrt (D_fac p * ER_all ^ 2) := Real.sqrt_le_sqrt h2
          _ = Real.sqrt (D_fac p) * Real.sqrt (ER_all ^ 2) := Real.sqrt_mul (hD_nn p hp) _
          _ = Real.sqrt (D_fac p) * ER_all := by rw [Real.sqrt_sq hER_nn]
      have hstr_bd : Real.sqrt (sc * ∑ idx ∈ S_nt, Sstr idx ^ 2) ≤
          Real.sqrt (D_fac p) * diagVal + Real.sqrt (C_fac p) * e1 := by
        have h1 : sc * ∑ idx ∈ S_nt, Sstr idx ^ 2 ≤ sc * ∑ idx ∈ S_char, Sstr idx ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hS_nt_sub fun _ _ _ => sq_nonneg _) hsc_pos.le
        have h2 : Real.sqrt (sc * ∑ idx ∈ S_char, Sstr idx ^ 2) ≤
            Real.sqrt (D_fac p) * e0 + Real.sqrt (C_fac p) * e1 := by
          rw [Finset.sum_product]
          exact hStr_l2 hUh_pr hUh3 hDt_pr hDt3 hdisj_p hL_cop hRight_cop t
        calc Real.sqrt (sc * ∑ idx ∈ S_nt, Sstr idx ^ 2)
            ≤ Real.sqrt (sc * ∑ idx ∈ S_char, Sstr idx ^ 2) := Real.sqrt_le_sqrt h1
          _ ≤ Real.sqrt (D_fac p) * e0 + Real.sqrt (C_fac p) * e1 := h2
          _ ≤ Real.sqrt (D_fac p) * diagVal + Real.sqrt (C_fac p) * e1 :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_right r0 e0) (Real.sqrt_nonneg _)) le_rfl
      rw [Real.sqrt_mul hsc_pos.le]
      calc Real.sqrt sc * Real.sqrt (∑ idx ∈ S_nt, SR idx ^ 2)
          ≤ Real.sqrt sc * (Real.sqrt (∑ idx ∈ S_nt, SwR idx ^ 2) + Real.sqrt (∑ idx ∈ S_nt, Sstr idx ^ 2)) :=
            mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _)
        _ = Real.sqrt (sc * ∑ idx ∈ S_nt, SwR idx ^ 2) + Real.sqrt (sc * ∑ idx ∈ S_nt, Sstr idx ^ 2) := by
            rw [mul_add, ← Real.sqrt_mul hsc_pos.le, ← Real.sqrt_mul hsc_pos.le]
        _ ≤ Real.sqrt (D_fac p) * ER_all + (Real.sqrt (D_fac p) * diagVal + Real.sqrt (C_fac p) * e1) :=
            add_le_add hwR_bd hstr_bd
        _ = Real.sqrt (D_fac p) * diagVal + Real.sqrt (C_fac p) * e1 + Real.sqrt (D_fac p) * ER_all := by ring
    have hAR_min : Real.sqrt (sc * ∑ idx ∈ S_nt, SR idx ^ 2) ≤
        Real.sqrt (D_fac p) * diagVal + Real.sqrt (C_fac p) * e1 +
          min (Real.sqrt (C_fac p) * rh) (Real.sqrt (D_fac p) * ER_all) := by
      by_cases hle : Real.sqrt (C_fac p) * rh ≤ Real.sqrt (D_fac p) * ER_all
      · rw [min_eq_left hle]; exact hAR_way1
      · rw [min_eq_right (le_of_not_ge hle)]; exact hAR_way2
    -- Combine `P_R * (cAbs p / φ_d) * ∑_{S_nt} ...` into `br0 + br1`
    have hscale_eq :
        P_R E_h N * ((cAbs p / (Nat.totient (∏ ℓ ∈ p.1, ℓ) : ℝ)) *
          (ES_all * (Real.sqrt (∑ idx ∈ S_char, SQ idx ^ 2) * Real.sqrt (∑ idx ∈ S_nt, SR idx ^ 2)))) =
        (P_R E_h N * cAbs p * φ_u * Real.sqrt (sc * ∑ idx ∈ S_char, SQ idx ^ 2)) *
          (ES_all * Real.sqrt (sc * ∑ idx ∈ S_nt, SR idx ^ 2)) := by
      rw [htot_dt, Real.sqrt_mul hsc_pos.le, Real.sqrt_mul hsc_pos.le]
      have hsc_sq : Real.sqrt sc * Real.sqrt sc = sc := Real.mul_self_sqrt hsc_pos.le
      have hdiv_eq : φ_u * sc = 1 / φ_d := by dsimp [sc]; field_simp [hphi_u_pos.ne', hphi_d_pos.ne']
      calc P_R E_h N * ((cAbs p / φ_d) * (ES_all * (Real.sqrt (∑ idx ∈ S_char, SQ idx ^ 2) * Real.sqrt (∑ idx ∈ S_nt, SR idx ^ 2))))
          = P_R E_h N * cAbs p * (1 / φ_d) * ES_all * Real.sqrt (∑ idx ∈ S_char, SQ idx ^ 2) * Real.sqrt (∑ idx ∈ S_nt, SR idx ^ 2) := by ring
        _ = P_R E_h N * cAbs p * (φ_u * (Real.sqrt sc * Real.sqrt sc)) * ES_all *
              Real.sqrt (∑ idx ∈ S_char, SQ idx ^ 2) * Real.sqrt (∑ idx ∈ S_nt, SR idx ^ 2) := by rw [hsc_sq, hdiv_eq]
        _ = _ := by ring
    have hleft_le : P_R E_h N * cAbs p * φ_u * Real.sqrt (sc * ∑ idx ∈ S_char, SQ idx ^ 2) ≤
        q0 * wB0 p + qh * wB1 p := by
      have hmul := mul_le_mul_of_nonneg_left hAQ_le (mul_nonneg (mul_nonneg hPR_nn (show 0 ≤ cAbs p from abs_nonneg _)) hphi_u_pos.le)
      calc _ ≤ P_R E_h N * cAbs p * φ_u * (Real.sqrt (D_fac p) * q0 + Real.sqrt (C_fac p) * qh) := hmul
        _ = q0 * wB0 p + qh * wB1 p := by dsimp [wB0, wB1]; ring
    have hright_0 : ES_all * Real.sqrt (sc * ∑ idx ∈ S_nt, SR idx ^ 2) ≤
        Real.sqrt (D_fac p) * diagVal * E0_S0 p t +
        Real.sqrt (C_fac p) * e1 * E0_SH p t +
        min (Real.sqrt (C_fac p) * rh * E0_Smin p t) (Real.sqrt (D_fac p) * E0_Rmin p t * E0_Smin p t) := by
      have h1 := mul_le_mul_of_nonneg_left hAR_min hES_nn
      have hmin_le : ES_all * min (Real.sqrt (C_fac p) * rh) (Real.sqrt (D_fac p) * ER_all) ≤
          min (Real.sqrt (C_fac p) * rh * E0_Smin p t) (Real.sqrt (D_fac p) * E0_Rmin p t * E0_Smin p t) := by
        refine le_min ?_ ?_
        · calc ES_all * min (Real.sqrt (C_fac p) * rh) (Real.sqrt (D_fac p) * ER_all)
              ≤ ES_all * (Real.sqrt (C_fac p) * rh) := mul_le_mul_of_nonneg_left (min_le_left _ _) hES_nn
            _ = (Real.sqrt (C_fac p) * rh) * ES_all := by ring
            _ ≤ Real.sqrt (C_fac p) * rh * E0_Smin p t :=
                mul_le_mul_of_nonneg_left hES_le_0.2.2 (mul_nonneg (Real.sqrt_nonneg _) hrBd.2.1)
        · calc ES_all * min (Real.sqrt (C_fac p) * rh) (Real.sqrt (D_fac p) * ER_all)
              ≤ ES_all * (Real.sqrt (D_fac p) * ER_all) := mul_le_mul_of_nonneg_left (min_le_right _ _) hES_nn
            _ = (Real.sqrt (D_fac p) * ER_all) * ES_all := by ring
            _ ≤ (Real.sqrt (D_fac p) * E0_Rmin p t) * E0_Smin p t :=
                mul_le_mul (mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.sqrt_nonneg _))
                  hES_le_0.2.2 hES_nn (mul_nonneg (Real.sqrt_nonneg _) h0_nn_p.2.2.2)
      calc ES_all * Real.sqrt (sc * ∑ idx ∈ S_nt, SR idx ^ 2)
          ≤ ES_all * (Real.sqrt (D_fac p) * diagVal + Real.sqrt (C_fac p) * e1 +
              min (Real.sqrt (C_fac p) * rh) (Real.sqrt (D_fac p) * ER_all)) := h1
        _ = (Real.sqrt (D_fac p) * diagVal) * ES_all + (Real.sqrt (C_fac p) * e1) * ES_all +
              ES_all * min (Real.sqrt (C_fac p) * rh) (Real.sqrt (D_fac p) * ER_all) := by ring
        _ ≤ Real.sqrt (D_fac p) * diagVal * E0_S0 p t + Real.sqrt (C_fac p) * e1 * E0_SH p t +
              min (Real.sqrt (C_fac p) * rh * E0_Smin p t) (Real.sqrt (D_fac p) * E0_Rmin p t * E0_Smin p t) :=
            add_le_add (add_le_add
              (mul_le_mul_of_nonneg_left hES_le_0.1 (mul_nonneg (Real.sqrt_nonneg _) hdiag_nn))
              (mul_le_mul_of_nonneg_left hES_le_0.2.1 (mul_nonneg (Real.sqrt_nonneg _) he1_nn)))
              hmin_le
    have hright_1 : ES_all * Real.sqrt (sc * ∑ idx ∈ S_nt, SR idx ^ 2) ≤
        Real.sqrt (D_fac p) * diagVal * E1_S0 p t +
        Real.sqrt (C_fac p) * e1 * E1_SH p t +
        min (Real.sqrt (C_fac p) * rh * E1_Smin p t) (Real.sqrt (D_fac p) * E1_Rmin p t * E1_Smin p t) := by
      have h1 := mul_le_mul_of_nonneg_left hAR_min hES_nn
      have hmin_le : ES_all * min (Real.sqrt (C_fac p) * rh) (Real.sqrt (D_fac p) * ER_all) ≤
          min (Real.sqrt (C_fac p) * rh * E1_Smin p t) (Real.sqrt (D_fac p) * E1_Rmin p t * E1_Smin p t) := by
        refine le_min ?_ ?_
        · calc ES_all * min (Real.sqrt (C_fac p) * rh) (Real.sqrt (D_fac p) * ER_all)
              ≤ ES_all * (Real.sqrt (C_fac p) * rh) := mul_le_mul_of_nonneg_left (min_le_left _ _) hES_nn
            _ = (Real.sqrt (C_fac p) * rh) * ES_all := by ring
            _ ≤ Real.sqrt (C_fac p) * rh * E1_Smin p t :=
                mul_le_mul_of_nonneg_left hES_le_1.2.2 (mul_nonneg (Real.sqrt_nonneg _) hrBd.2.1)
        · calc ES_all * min (Real.sqrt (C_fac p) * rh) (Real.sqrt (D_fac p) * ER_all)
              ≤ ES_all * (Real.sqrt (D_fac p) * ER_all) := mul_le_mul_of_nonneg_left (min_le_right _ _) hES_nn
            _ = (Real.sqrt (D_fac p) * ER_all) * ES_all := by ring
            _ ≤ (Real.sqrt (D_fac p) * E1_Rmin p t) * E1_Smin p t :=
                mul_le_mul (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.sqrt_nonneg _))
                  hES_le_1.2.2 hES_nn (mul_nonneg (Real.sqrt_nonneg _) h1_nn_p.2.2.2)
      calc ES_all * Real.sqrt (sc * ∑ idx ∈ S_nt, SR idx ^ 2)
          ≤ ES_all * (Real.sqrt (D_fac p) * diagVal + Real.sqrt (C_fac p) * e1 +
              min (Real.sqrt (C_fac p) * rh) (Real.sqrt (D_fac p) * ER_all)) := h1
        _ = (Real.sqrt (D_fac p) * diagVal) * ES_all + (Real.sqrt (C_fac p) * e1) * ES_all +
              ES_all * min (Real.sqrt (C_fac p) * rh) (Real.sqrt (D_fac p) * ER_all) := by ring
        _ ≤ Real.sqrt (D_fac p) * diagVal * E1_S0 p t + Real.sqrt (C_fac p) * e1 * E1_SH p t +
              min (Real.sqrt (C_fac p) * rh * E1_Smin p t) (Real.sqrt (D_fac p) * E1_Rmin p t * E1_Smin p t) :=
            add_le_add (add_le_add
              (mul_le_mul_of_nonneg_left hES_le_1.1 (mul_nonneg (Real.sqrt_nonneg _) hdiag_nn))
              (mul_le_mul_of_nonneg_left hES_le_1.2.1 (mul_nonneg (Real.sqrt_nonneg _) he1_nn)))
              hmin_le
    calc P_R E_h N * ((cAbs p / (Nat.totient (∏ ℓ ∈ p.1, ℓ) : ℝ)) *
            ∑ ψ_h ∈ S_prim, ∑ χ_t ∈ S_dt_nt, famCharTripleNorm k sp f N (coprimeDirichletCharMul ψ_h χ_t) t)
        ≤ P_R E_h N * ((cAbs p / (Nat.totient (∏ ℓ ∈ p.1, ℓ) : ℝ)) *
            (ES_all * (Real.sqrt (∑ idx ∈ S_char, SQ idx ^ 2) * Real.sqrt (∑ idx ∈ S_nt, SR idx ^ 2)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hcs_nt (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))) hPR_nn
      _ = (P_R E_h N * cAbs p * φ_u * Real.sqrt (sc * ∑ idx ∈ S_char, SQ idx ^ 2)) *
            (ES_all * Real.sqrt (sc * ∑ idx ∈ S_nt, SR idx ^ 2)) := hscale_eq
      _ ≤ (q0 * wB0 p + qh * wB1 p) * (ES_all * Real.sqrt (sc * ∑ idx ∈ S_nt, SR idx ^ 2)) :=
          mul_le_mul_of_nonneg_right hleft_le (mul_nonneg hES_nn (Real.sqrt_nonneg _))
      _ = (q0 * wB0 p) * (ES_all * Real.sqrt (sc * ∑ idx ∈ S_nt, SR idx ^ 2)) +
            (qh * wB1 p) * (ES_all * Real.sqrt (sc * ∑ idx ∈ S_nt, SR idx ^ 2)) := by ring
      _ ≤ q0 * wB0 p * (Real.sqrt (D_fac p) * diagVal * E0_S0 p t + Real.sqrt (C_fac p) * e1 * E0_SH p t +
            min (Real.sqrt (C_fac p) * rh * E0_Smin p t) (Real.sqrt (D_fac p) * E0_Rmin p t * E0_Smin p t)) +
          qh * wB1 p * (Real.sqrt (D_fac p) * diagVal * E1_S0 p t + Real.sqrt (C_fac p) * e1 * E1_SH p t +
            min (Real.sqrt (C_fac p) * rh * E1_Smin p t) (Real.sqrt (D_fac p) * E1_Rmin p t * E1_Smin p t)) :=
          add_le_add (mul_le_mul_of_nonneg_left hright_0 (mul_nonneg hqBd.1 (hwB0_nn p hp)))
            (mul_le_mul_of_nonneg_left hright_1 (mul_nonneg hqBd.2.1 (hwB1_nn p hp)))
  -- Integrate `hpt` to obtain `famRemReal ≤ (1 / facDen) * (t0Val + t1Val)`
  have hrem_bd : famRemReal k c T H g.cap N sp f ≤ (1 / (facDen : ℝ)) * (t0Val + t1Val) := by
    unfold famRemReal
    dsimp only
    have hfd : (fwFacDen f : ℝ) = (facDen : ℝ) := rfl
    rw [hfd, mul_assoc]
    have hfac_nn : 0 ≤ (1 : ℝ) / (facDen : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
    refine mul_le_mul_of_nonneg_left ?_ hfac_nn
    have hlhs : P_R E_h N * ((1 / (2 * Real.pi)) * ∫ t : ℝ, famSpecIntegrand k c T_N H_N g.cap N sp f t) =
        (1 / (2 * Real.pi)) * ∫ t : ℝ, P_R E_h N * famSpecIntegrand k c T_N H_N g.cap N sp f t := by
      rw [integral_const_mul]; ring
    rw [hlhs]
    have hint_lhs : Integrable (fun t : ℝ => P_R E_h N * famSpecIntegrand k c T_N H_N g.cap N sp f t) volume :=
      (integrable_famSpecIntegrand k c T_N H_N g.cap N sp f).const_mul _
    calc (1 / (2 * Real.pi)) * ∫ t : ℝ, P_R E_h N * famSpecIntegrand k c T_N H_N g.cap N sp f t
        ≤ (1 / (2 * Real.pi)) * ∫ t : ℝ,
            ((swMellinKerNorm c.mode t *
              ∑ p ∈ S_act, q0 * wB0 p *
                (Real.sqrt (D_fac p) * diagVal * E0_S0 p t + Real.sqrt (C_fac p) * e1 * E0_SH p t +
                  min (Real.sqrt (C_fac p) * rh * E0_Smin p t) (Real.sqrt (D_fac p) * E0_Rmin p t * E0_Smin p t))) +
             (swMellinKerNorm c.mode t *
              ∑ p ∈ S_act, qh * wB1 p *
                (Real.sqrt (D_fac p) * diagVal * E1_S0 p t + Real.sqrt (C_fac p) * e1 * E1_SH p t +
                  min (Real.sqrt (C_fac p) * rh * E1_Smin p t) (Real.sqrt (D_fac p) * E1_Rmin p t * E1_Smin p t)))) :=
          mul_le_mul_of_nonneg_left (integral_mono hint_lhs (h0_int.add h1_int) hpt) (by positivity)
      _ = ((1 / (2 * Real.pi)) * ∫ t : ℝ, (swMellinKerNorm c.mode t *
              ∑ p ∈ S_act, q0 * wB0 p *
                (Real.sqrt (D_fac p) * diagVal * E0_S0 p t + Real.sqrt (C_fac p) * e1 * E0_SH p t +
                  min (Real.sqrt (C_fac p) * rh * E0_Smin p t) (Real.sqrt (D_fac p) * E0_Rmin p t * E0_Smin p t)))) +
          ((1 / (2 * Real.pi)) * ∫ t : ℝ, (swMellinKerNorm c.mode t *
              ∑ p ∈ S_act, qh * wB1 p *
                (Real.sqrt (D_fac p) * diagVal * E1_S0 p t + Real.sqrt (C_fac p) * e1 * E1_SH p t +
                  min (Real.sqrt (C_fac p) * rh * E1_Smin p t) (Real.sqrt (D_fac p) * E1_Rmin p t * E1_Smin p t)))) := by
          rw [integral_add h0_int h1_int, mul_add]
      _ ≤ t0Val + t1Val := add_le_add h0_bd h1_bd
  -- Finish via `construct_familyAnalyticHyp_hybrid`
  refine construct_familyAnalyticHyp_hybrid
    (diagVal := diagVal) (t0Val := t0Val) (t1Val := t1Val)
    (famRemReal_nonneg hTH N sp f) le_rfl ht0_nn ht1_nn (by simp) hrem_bd ?_ ?_
  · intro qr hqr'
    rw [hqr0] at hqr'; injection hqr' with h; subst h
    dsimp only
    simp only [↓reduceIte]
    exact hDiag_or
  · intro qr hqr'
    rw [hqr0] at hqr'; injection hqr' with h; subst h
    dsimp only
    simp only [↓reduceIte]
    intro hdiagM
    exact ⟨fun t0S ht0 => h0_encl _ t0S hdiagM ht0, fun t1S ht1 => h1_encl _ t1S hdiagM ht1⟩

/-! ## Section 4: `spEq` Congruence, Principal Mass Nonnegativity, & Unified Dispatcher -/

private lemma ratEq_trans_wf {x y z : RatQ} (hy : y.WF) (hz : z.WF)
    (h1 : ratEq x y = true) (h2 : ratEq y z = true) : ratEq x z = true := by
  unfold ratEq at h1 h2 ⊢
  simp only [beq_iff_eq] at h1 h2 ⊢
  have hypos : (0 : ℤ) < (y.den : ℤ) := by exact_mod_cast hy
  have hzpos : (0 : ℤ) < (z.den : ℤ) := by exact_mod_cast hz
  nlinarith

private lemma ratQ_le_of_ratEq_right {x y z : RatQ} (hy : y.WF) (hz : z.WF)
    (hle : RatQ.le x y = true) (heq : ratEq y z = true) : RatQ.le x z = true := by
  unfold RatQ.le at hle ⊢
  unfold ratEq at heq
  simp only [bleInt_eq, decide_eq_true_eq, beq_iff_eq] at hle heq ⊢
  have hypos : (0 : ℤ) < (y.den : ℤ) := by exact_mod_cast hy
  have hzpos : (0 : ℤ) < (z.den : ℤ) := by exact_mod_cast hz
  nlinarith

private lemma ratQ_isPos_of_ratEq {x y : RatQ} (hx : x.WF) (hy : y.WF)
    (heq : ratEq x y = true) : x.isPos = y.isPos := by
  unfold ratEq at heq
  simp only [beq_iff_eq] at heq
  have hxpos : (0 : ℤ) < (x.den : ℤ) := by exact_mod_cast hx
  have hypos : (0 : ℤ) < (y.den : ℤ) := by exact_mod_cast hy
  apply Bool.eq_iff_iff.mpr
  rw [RatQ.isPos_iff, RatQ.isPos_iff]
  constructor
  · rintro ⟨h1, _⟩; exact ⟨by nlinarith, hy⟩
  · rintro ⟨h1, _⟩; exact ⟨by nlinarith, hx⟩

private lemma checkHybridBranchGeom_of_spEq {k : ℕ} {bQ : RatQ} {sp sp1 : QrCertSpec}
    {wS : EnvWin} {br : HybridBranch}
    (hsp_wf : sp.rLo.WF ∧ sp.rHi.WF ∧ sp.midRamp.WF ∧ sp.trans.WF)
    (hsp1_wf : sp1.rLo.WF ∧ sp1.rHi.WF ∧ sp1.midRamp.WF ∧ sp1.trans.WF)
    (hspEq : spEq sp sp1 = true)
    (hbr : checkHybridBranchGeom k bQ sp wS br = true) :
    checkHybridBranchGeom k bQ sp1 wS br = true := by
  unfold spEq at hspEq
  simp only [Bool.and_eq_true] at hspEq
  obtain ⟨⟨⟨⟨⟨_, _⟩, heq_rLo⟩, heq_rHi⟩, heq_mr⟩, heq_tr⟩ := hspEq
  have htr_eq : sp.trans.isPos = sp1.trans.isPos := ratQ_isPos_of_ratEq hsp_wf.2.2.2 hsp1_wf.2.2.2 heq_tr
  unfold checkHybridBranchGeom at hbr ⊢
  dsimp only at hbr ⊢
  cases h0 : envLookupBMax k (unpack7 br.idxPack).1 with
  | none => simp [h0] at hbr
  | some p0 =>
    cases h1 : envLookupBMax k (unpack7 br.idxPack).2.1 with
    | none => simp [h0, h1] at hbr
    | some p1 =>
      cases h2 : envLookupBMax k (unpack7 br.idxPack).2.2.1 with
      | none => simp [h0, h1, h2] at hbr
      | some p2 =>
        cases h3 : envLookupBMax k (unpack7 br.idxPack).2.2.2.1 with
        | none => simp [h0, h1, h2, h3] at hbr
        | some p3 =>
          cases h4 : envLookupBMax k (unpack7 br.idxPack).2.2.2.2.1 with
          | none => simp [h0, h1, h2, h3, h4] at hbr
          | some p4 =>
            cases h5 : envLookupBMax k (unpack7 br.idxPack).2.2.2.2.2.1 with
            | none => simp [h0, h1, h2, h3, h4, h5] at hbr
            | some p5 =>
              cases h6 : envLookupBMax k (unpack7 br.idxPack).2.2.2.2.2.2 with
              | none => simp [h0, h1, h2, h3, h4, h5, h6] at hbr
              | some p6 =>
                simp only [h0, h1, h2, h3, h4, h5, h6, Bool.and_eq_true] at hbr ⊢
                refine ⟨⟨⟨⟨⟨⟨hbr.1.1.1.1.1.1, ratEq_trans_wf hsp_wf.1 hsp1_wf.1 hbr.1.1.1.1.1.2 heq_rLo⟩,
                  ratEq_trans_wf hsp_wf.2.1 hsp1_wf.2.1 hbr.1.1.1.1.2 heq_rHi⟩,
                  ratEq_trans_wf hsp_wf.2.2.1 hsp1_wf.2.2.1 hbr.1.1.1.2 heq_mr⟩, ?_⟩, hbr.1.2⟩, hbr.2⟩
                rw [← htr_eq]
                have hbr_tr := hbr.1.1.2
                cases ht : sp.trans.isPos
                · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hbr_tr ⊢
                  exact ratEq_trans_wf hsp_wf.2.2.1 hsp1_wf.2.2.1 hbr_tr heq_mr
                · simp only [ht, ↓reduceIte] at hbr_tr ⊢
                  exact ratEq_trans_wf hsp_wf.2.2.2 hsp1_wf.2.2.2 hbr_tr heq_tr

/-- Congruence of `checkFamVariant` under `spEq sp sp1 = true` (needed for the second family `f1` of a pair). -/
theorem checkFamVariant_of_spEq {k : ℕ} {c : FiniteCellCert} {g : SwitchGroupCert}
    {sp sp1 : QrCertSpec} {wS : EnvWin} {f : FamilyWitness}
    (hsp_wf : sp.rLo.WF ∧ sp.rHi.WF ∧ sp.midRamp.WF ∧ sp.trans.WF)
    (hsp1_wf : sp1.rLo.WF ∧ sp1.rHi.WF ∧ sp1.midRamp.WF ∧ sp1.trans.WF)
    (hspEq : spEq sp sp1 = true)
    (hvar : checkFamVariant k c g sp wS f = true) :
    checkFamVariant k c g sp1 wS f = true := by
  cases f with
  | single _ _ _ => exact hvar
  | double fd qi rI sI exHi =>
    unfold spEq at hspEq
    simp only [Bool.and_eq_true] at hspEq
    obtain ⟨⟨⟨⟨⟨_, _⟩, heq_rLo⟩, heq_rHi⟩, heq_mr⟩, heq_tr⟩ := hspEq
    have htr_eq : sp.trans.isPos = sp1.trans.isPos := ratQ_isPos_of_ratEq hsp_wf.2.2.2 hsp1_wf.2.2.2 heq_tr
    unfold checkFamVariant at hvar ⊢
    cases hg : envLookupBMax k rI with
    | none => simp [hg] at hvar
    | some trip =>
      rcases trip with ⟨wR, ci, md⟩
      simp only [hg, Bool.and_eq_true] at hvar ⊢
      refine ⟨⟨⟨⟨⟨⟨⟨hvar.1.1.1.1.1.1.1, hvar.1.1.1.1.1.1.2⟩,
        ratEq_trans_wf hsp_wf.1 hsp1_wf.1 hvar.1.1.1.1.1.2 heq_rLo⟩,
        ratEq_trans_wf hsp_wf.2.1 hsp1_wf.2.1 hvar.1.1.1.1.2 heq_rHi⟩,
        ratEq_trans_wf hsp_wf.2.2.1 hsp1_wf.2.2.1 hvar.1.1.1.2 heq_mr⟩, ?_⟩, hvar.1.2⟩, hvar.2⟩
      rw [← htr_eq]
      have hvar_tr := hvar.1.1.2
      cases ht : sp.trans.isPos
      · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hvar_tr ⊢
        exact ratQ_le_of_ratEq_right hsp_wf.2.2.1 hsp1_wf.2.2.1 hvar_tr heq_mr
      · simp only [ht, ↓reduceIte] at hvar_tr ⊢
        exact ratEq_trans_wf hsp_wf.2.2.2 hsp1_wf.2.2.2 hvar_tr heq_tr
  | hybrid fd sharp qi br0 br1 exHi =>
    unfold checkFamVariant at hvar ⊢
    simp only [Bool.and_eq_true] at hvar ⊢
    exact ⟨⟨hvar.1.1, checkHybridBranchGeom_of_spEq hsp_wf hsp1_wf hspEq hvar.1.2⟩,
      checkHybridBranchGeom_of_spEq hsp_wf hsp1_wf hspEq hvar.2⟩

/-- Membership of every family in an even-length list in one of its consecutive pairs `pairsOfFW`. -/
theorem mem_pairsOfFW_of_even {l : List FamilyWitness} (heven : l.length % 2 = 0)
    {f : FamilyWitness} (hf : f ∈ l) :
    ∃ pr ∈ pairsOfFW l, f = pr.1 ∨ f = pr.2 := by
  match l with
  | [] => simp at hf
  | [_] => simp at heven
  | a :: b :: rest =>
    simp only [List.mem_cons] at hf
    rcases hf with rfl | rfl | hrest
    · exact ⟨(f, b), by simp [pairsOfFW], Or.inl rfl⟩
    · exact ⟨(a, f), by simp [pairsOfFW], Or.inr rfl⟩
    · have hlen : rest.length % 2 = 0 := by simp at heven; lia
      obtain ⟨pr, hpr, hor⟩ := mem_pairsOfFW_of_even hlen hrest
      exact ⟨pr, List.mem_cons_of_mem _ hpr, hor⟩

/-- Nonnegativity of `famCorePrincMass`. -/
theorem famCorePrincMass_nonneg {k N : ℕ} {c : FiniteCellCert} {zs : ℝ}
    {sp : QrCertSpec} {f : FamilyWitness}
    (heven : Even N) (hN2 : 2 ≤ N)
    (hH : harmonicSum c.primeLogSteps ≤ Real.log (N : ℝ))
    (hK : (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ)) :
    0 ≤ famCorePrincMass k c N zs sp f := by
  unfold famCorePrincMass
  have hwn_nn : 0 ≤ weightNormalizer c.mode (N : ℝ) :=
    (weightNormalizer_pos c.mode (by exact_mod_cast (by lia : 0 < N))).le
  refine mul_nonneg (div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) hwn_nn)) ?_
  refine Finset.sum_nonneg fun q hq => Finset.sum_nonneg fun r hr => Finset.sum_nonneg fun s hs => ?_
  have hq3 : 3 ≤ q := by
    have hqp := (mem_swSharpPrimes_iff.mp hq).1
    have hqnd := (mem_swSharpPrimes_iff.mp hq).2.1
    have hq2 := hqp.two_le
    have hne2 : q ≠ 2 := fun h => hqnd (h ▸ even_iff_two_dvd.mp heven)
    lia
  have hpos : 0 < q * r * s := mul_pos (mul_pos (mem_swSharpPrimes_iff.mp hq).1.pos
    (mem_swSharpPrimes_iff.mp hr).1.pos) (by
      unfold famSSet at hs
      cases hg : envLookupBMax k (fwSWinIdx f) with
      | none => simp [hg] at hs
      | some _ => simp only [hg] at hs; exact (mem_swSharpPrimes_iff.mp hs).1.pos)
  exact mul_nonneg (mul_nonneg (mul_nonneg (qRemoval_nonneg zs hq3) (swRWeight_nonneg sp r))
    (famSWeight_nonneg k f s)) (swKernelMaj_nonneg hN2 hpos hH hK)

/-- Nonnegativity of `famExtraPrincMass`. -/
theorem famExtraPrincMass_nonneg {k N : ℕ} {c : FiniteCellCert} {g : SwitchGroupCert} {zs : ℝ}
    {sp : QrCertSpec} {wS : EnvWin} {f : FamilyWitness}
    (heven : Even N) (hN2 : 2 ≤ N) (hsi : 0 < c.stepInv)
    (hH : harmonicSum c.primeLogSteps ≤ Real.log (N : ℝ))
    (hK : (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ))
    (hvar : checkFamVariant k c g sp wS f = true)
    (hextra : checkFamDecompExtra k ⟨c.yBin, c.stepInv⟩ ⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ g f = true)
    (hsp_wf : sp.rLo.WF ∧ sp.rHi.WF ∧ sp.trans.isNonneg = true ∧ sp.midRamp.isNonneg = true) :
    0 ≤ famExtraPrincMass k c N zs sp f := by
  have hmaj := famR_majorizes_swR (N := N) hsi hvar hextra hsp_wf.1 hsp_wf.2.1 hsp_wf.2.2.1 hsp_wf.2.2.2
  cases f with
  | single _ _ _ => exact le_rfl
  | hybrid _ _ _ _ _ _ => exact le_rfl
  | double fd qi rI sI exHi =>
    unfold famExtraPrincMass
    dsimp only
    cases hg : envLookupBMax k rI with
    | none => exact le_rfl
    | some trip =>
      rcases trip with ⟨wR, ciR, mdR⟩
      have hwn_nn : 0 ≤ weightNormalizer c.mode (N : ℝ) :=
        (weightNormalizer_pos c.mode (by exact_mod_cast (by lia : 0 < N))).le
      refine mul_nonneg (div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) hwn_nn)) ?_
      refine Finset.sum_nonneg fun q hq => Finset.sum_nonneg fun r hr => Finset.sum_nonneg fun s hs => ?_
      have hq3 : 3 ≤ q := by
        have hqp := (mem_swSharpPrimes_iff.mp hq).1
        have hqnd := (mem_swSharpPrimes_iff.mp hq).2.1
        have hq2 := hqp.two_le
        have hne2 : q ≠ 2 := fun h => hqnd (h ▸ even_iff_two_dvd.mp heven)
        lia
      have hpos : 0 < q * r * s := mul_pos (mul_pos (mem_swSharpPrimes_iff.mp hq).1.pos
        (mem_swSharpPrimes_iff.mp hr).1.pos) (by
          unfold famSSet at hs
          cases hgS : envLookupBMax k (fwSWinIdx (.double fd qi rI sI exHi)) with
          | none => simp [hgS] at hs
          | some _ => simp only [hgS] at hs; exact (mem_swSharpPrimes_iff.mp hs).1.pos)
      have hdiff_nn : 0 ≤ trapezoidWindow wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val (Real.log (r : ℝ)) -
          if r ∈ swRPrimes N sp then swRWeight sp r else 0 := by
        split_ifs with hrm
        · have hle := hmaj.2 r hrm
          unfold famRWeight at hle; simp only [hg] at hle
          linarith
        · linarith [trapezoidWindow_nonneg wR.2.1.val wR.2.2.1.val wR.2.2.2.1.val wR.2.2.2.2.val (Real.log (r : ℝ))]
      exact mul_nonneg (mul_nonneg (mul_nonneg (qRemoval_nonneg zs hq3) hdiff_nn)
        (famSWeight_nonneg k (.double fd qi rI sI exHi) s)) (swKernelMaj_nonneg hN2 hpos hH hK)

/-- Extract family-level geometric invariants from `checkFamPair` + `checkGroupDecompExtra` for any `f ∈ g.families`. -/
theorem checkFamPair_extract {k : ℕ} {c : FiniteCellCert} {g : SwitchGroupCert}
    (hsi : 0 < c.stepInv) (hcut_lt_y : (g.cap - 1) / 3 < c.yBin)
    (hlen : g.families.length % 2 = 0)
    (hpairs : (pairsOfFW g.families).all (fun pr => checkFamPair k c g pr.1 pr.2) = true)
    (hextra : checkGroupDecompExtra k c g = true)
    {f : FamilyWitness} (hf : f ∈ g.families) :
    ∃ sp mp wS ciS mdS,
      (qrTreeOfChunk k).get (fwQrIdx f) = some (sp, mp) ∧
      envLookupBMax k (fwSWinIdx f) = some (wS, ciS, mdS) ∧
      RatQ.le ⟨c.bNum, c.bDen⟩ wS.1 = true ∧
      checkFamVariant k c g sp wS f = true ∧
      checkFamDecompExtra k ⟨c.yBin, c.stepInv⟩ ⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ g f = true ∧
      sp.qLo.isPos = true ∧ sp.qHi.isPos = true ∧ sp.rLo.isPos = true ∧ sp.rHi.isPos = true ∧
      sp.trans.isNonneg = true ∧ sp.midRamp.isNonneg = true ∧
      sp.qHi.val ≤ sp.rHi.val ∧ sp.rLo.val ≤ sp.rHi.val ∧
      (((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ) < sp.rLo.val := by
  obtain ⟨⟨f0, f1⟩, hpr_mem, hf_eq⟩ := mem_pairsOfFW_of_even hlen hf
  have hpair : checkFamPair k c g f0 f1 = true := List.all_eq_true.mp hpairs (f0, f1) hpr_mem
  have hf0_mem : f0 ∈ g.families := (mem_of_mem_pairsOfFW hpr_mem).1
  have hf1_mem : f1 ∈ g.families := (mem_of_mem_pairsOfFW hpr_mem).2
  have hex0 : checkFamDecompExtra k ⟨c.yBin, c.stepInv⟩ ⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ g f0 = true :=
    List.all_eq_true.mp hextra f0 hf0_mem
  have hex1 : checkFamDecompExtra k ⟨c.yBin, c.stepInv⟩ ⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ g f1 = true :=
    List.all_eq_true.mp hextra f1 hf1_mem
  -- Unpack `hpair`
  unfold checkFamPair at hpair
  dsimp only at hpair
  cases hq0 : (qrTreeOfChunk k).get (fwQrIdx f0) with
  | none => simp [hq0] at hpair
  | some p0 =>
    rcases p0 with ⟨sp0, mp0⟩
    cases hq1 : (qrTreeOfChunk k).get (fwQrIdx f1) with
    | none => simp [hq0, hq1] at hpair
    | some p1 =>
      rcases p1 with ⟨sp1, mp1⟩
      simp only [hq0, hq1] at hpair
      have hspEq : spEq sp0 sp1 = true := by
        cases hs : spEq sp0 sp1
        · simp [hs] at hpair
        · rfl
      simp only [hspEq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpair
      have hfd_ok : ((fwFacDen f0 != (if ratEq sp0.qLo ⟨(c.yBin : ℤ), c.stepInv⟩ = true then 6 else 4)) ||
          (fwFacDen f1 != 2)) = false := by
        cases h : ((fwFacDen f0 != (if ratEq sp0.qLo ⟨(c.yBin : ℤ), c.stepInv⟩ = true then 6 else 4)) ||
            (fwFacDen f1 != 2))
        · rfl
        · simp [h] at hpair
      simp only [hfd_ok, Bool.false_eq_true, ↓reduceIte] at hpair
      exact by
        cases hw0 : envLookupBMax k (fwSWinIdx f0) with
        | none => simp [hw0] at hpair
        | some t0 =>
          rcases t0 with ⟨w0, ci0, md0⟩
          cases hw1 : envLookupBMax k (fwSWinIdx f1) with
          | none => simp [hw0, hw1] at hpair
          | some t1 =>
            rcases t1 with ⟨w1, ci1, md1⟩
            simp only [hw0, hw1, Bool.and_eq_true] at hpair
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨hb0, hb1⟩, hok0⟩, hokT⟩, _⟩, _⟩, ⟨hw0Pos, _⟩⟩, hvar0⟩, hvar1⟩ := hpair
            -- Extract `sp0` & `sp1` positivity/WF from `hex0` & `hex1`
            have hokSp_of : ∀ {fx : FamilyWitness} {spx : QrCertSpec} {mpx : ℕ},
                (qrTreeOfChunk k).get (fwQrIdx fx) = some (spx, mpx) →
                checkFamDecompExtra k ⟨c.yBin, c.stepInv⟩ ⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ g fx = true →
                spx.qLo.isPos = true ∧ spx.qHi.isPos = true ∧ spx.rLo.isPos = true ∧ spx.rHi.isPos = true ∧
                spx.trans.isNonneg = true ∧ spx.midRamp.isNonneg = true := by
              intro fx spx mpx hqx hexx
              have hu := hexx
              unfold checkFamDecompExtra at hu
              simp only [hqx] at hu
              cases fx with
              | single _ _ _ =>
                simp only [Bool.and_eq_true] at hu
                exact ⟨hu.1.1.1.1.1.1.1.1.1.1, hu.1.1.1.1.1.1.1.1.1.2, hu.1.1.1.1.1.1.1.1.2, hu.1.1.1.1.1.1.1.2,
                  hu.1.1.1.1.1.1.2, hu.1.1.1.1.1.2⟩
              | double _ _ _ _ _ =>
                simp only [Bool.and_eq_true] at hu
                exact ⟨hu.1.1.1.1.1.1.1.1.1.1, hu.1.1.1.1.1.1.1.1.1.2, hu.1.1.1.1.1.1.1.1.2, hu.1.1.1.1.1.1.1.2,
                  hu.1.1.1.1.1.1.2, hu.1.1.1.1.1.2⟩
              | hybrid _ _ _ _ _ _ =>
                simp only [Bool.and_eq_true] at hu
                exact ⟨hu.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1, hu.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
                  hu.1.1.1.1.1.1.1.1.1.1.1.1.1.2, hu.1.1.1.1.1.1.1.1.1.1.1.1.2,
                  hu.1.1.1.1.1.1.1.1.1.1.1.2, hu.1.1.1.1.1.1.1.1.1.1.2⟩
            have hsp0_p := hokSp_of hq0 hex0
            have hsp1_p := hokSp_of hq1 hex1
            have hsp0_wf : sp0.qLo.WF ∧ sp0.qHi.WF ∧ sp0.rLo.WF ∧ sp0.rHi.WF ∧ sp0.midRamp.WF ∧ sp0.trans.WF :=
              ⟨(RatQ.isPos_iff.mp hsp0_p.1).2, (RatQ.isPos_iff.mp hsp0_p.2.1).2,
               (RatQ.isPos_iff.mp hsp0_p.2.2.1).2, (RatQ.isPos_iff.mp hsp0_p.2.2.2.1).2,
               (RatQ.isNonneg_iff.mp hsp0_p.2.2.2.2.2).2, (RatQ.isNonneg_iff.mp hsp0_p.2.2.2.2.1).2⟩
            have hsp1_wf : sp1.qLo.WF ∧ sp1.qHi.WF ∧ sp1.rLo.WF ∧ sp1.rHi.WF ∧ sp1.midRamp.WF ∧ sp1.trans.WF :=
              ⟨(RatQ.isPos_iff.mp hsp1_p.1).2, (RatQ.isPos_iff.mp hsp1_p.2.1).2,
               (RatQ.isPos_iff.mp hsp1_p.2.2.1).2, (RatQ.isPos_iff.mp hsp1_p.2.2.2.1).2,
               (RatQ.isNonneg_iff.mp hsp1_p.2.2.2.2.2).2, (RatQ.isNonneg_iff.mp hsp1_p.2.2.2.2.1).2⟩
            -- Geometric inequalities for `sp0`: `rLo ≤ rHi`, `qHi ≤ rHi`, `cut / stepInv < rLo`
            have hw0_cut := checkFamDecompExtra_sWin hex0
            have hw0_sp := checkEnvCutLo_spec (show (⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ : RatQ).WF from hsi) hw0 hw0_cut
            have hw0_pos_wf := checkWinPos_wf hw0_sp.2.2.1 hw0Pos
            have hrLo0_eq_w0 : w0.2.1.val = sp0.rLo.val := ratEq_val hw0_sp.2.1 hsp0_wf.2.2.1 hok0.1.1.1
            have hrHi0_eq_w0 : w0.2.2.1.val = sp0.rHi.val := ratEq_val hw0_sp.2.2.1 hsp0_wf.2.2.2.1 hok0.1.1.2
            have hrLe0 : sp0.rLo.val ≤ sp0.rHi.val := by rw [← hrLo0_eq_w0, ← hrHi0_eq_w0]; exact hw0_pos_wf.2.2.2.2.2.2.2
            have hyQ_wf : (⟨(c.yBin : ℤ), c.stepInv⟩ : RatQ).WF := hsi
            have hrLo0_eq_y : sp0.rLo.val = (c.yBin : ℝ) / (c.stepInv : ℝ) := by
              have h := ratEq_val hsp0_wf.2.2.1 hyQ_wf hokT.1.1
              simpa [RatQ.val] using h
            have hcut_lt_rLo0 : (((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ) < sp0.rLo.val := by
              rw [hrLo0_eq_y]
              exact div_lt_div_of_pos_right (by exact_mod_cast hcut_lt_y) (by exact_mod_cast hsi)
            have hqHi_le_rHi0 : sp0.qHi.val ≤ sp0.rHi.val := by
              have hT2 := hokT.2
              split_ifs at hT2 with hiz
              · simp only [Bool.and_eq_true] at hT2
                exact (ratEq_val hsp0_wf.2.1 hsp0_wf.2.2.2.1 hT2.2).le
              · simp only [Bool.and_eq_true] at hT2
                have hle_y : sp0.qHi.val ≤ (⟨(c.yBin : ℤ), c.stepInv⟩ : RatQ).val :=
                  (RatQ.le_iff hsp0_wf.2.1 hyQ_wf).mp hT2.2
                have hy_eq : (⟨(c.yBin : ℤ), c.stepInv⟩ : RatQ).val = sp0.rLo.val := by
                  rw [hrLo0_eq_y]; unfold RatQ.val; push_cast; rfl
                linarith
            rcases hf_eq with rfl | rfl
            · exact ⟨sp0, mp0, w0, ci0, md0, hq0, hw0, hb0, hvar0, hex0,
                hsp0_p.1, hsp0_p.2.1, hsp0_p.2.2.1, hsp0_p.2.2.2.1, hsp0_p.2.2.2.2.1, hsp0_p.2.2.2.2.2,
                hqHi_le_rHi0, hrLe0, hcut_lt_rLo0⟩
            · have hvar1' := checkFamVariant_of_spEq
                ⟨hsp0_wf.2.2.1, hsp0_wf.2.2.2.1, hsp0_wf.2.2.2.2.1, hsp0_wf.2.2.2.2.2⟩
                ⟨hsp1_wf.2.2.1, hsp1_wf.2.2.2.1, hsp1_wf.2.2.2.2.1, hsp1_wf.2.2.2.2.2⟩ hspEq hvar1
              unfold spEq at hspEq; simp only [Bool.and_eq_true] at hspEq
              have hqHi_eq : sp0.qHi.val = sp1.qHi.val := ratEq_val hsp0_wf.2.1 hsp1_wf.2.1 hspEq.1.1.1.1.2
              have hrLo_eq : sp0.rLo.val = sp1.rLo.val := ratEq_val hsp0_wf.2.2.1 hsp1_wf.2.2.1 hspEq.1.1.1.2
              have hrHi_eq : sp0.rHi.val = sp1.rHi.val := ratEq_val hsp0_wf.2.2.2.1 hsp1_wf.2.2.2.1 hspEq.1.1.2
              exact ⟨sp1, mp1, w1, ci1, md1, hq1, hw1, hb1, hvar1', hex1,
                hsp1_p.1, hsp1_p.2.1, hsp1_p.2.2.1, hsp1_p.2.2.2.1, hsp1_p.2.2.2.2.1, hsp1_p.2.2.2.2.2,
                by linarith, by linarith, by linarith⟩

/-- Unified `FamilyAnalyticHyp` dispatcher covering `.single`, `.double`, and `.hybrid` (sharp) families! -/
theorem build_familyAnalyticHyp
    {grids : SharedPrimeGrids} {k N : ℕ} {c : FiniteCellCert} {g : SwitchGroupCert}
    {T H : List (ℕ × ℕ)} {volRatio sieveGap : ℝ}
    (heven : Even N) (hN2 : 2 ≤ N) (hsi : 0 < c.stepInv) (hbDen : 0 < c.bDen)
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hH : harmonicSum c.primeLogSteps ≤ Real.log (N : ℝ))
    (hK : (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ))
    (hcut_lt_y : (g.cap - 1) / 3 < c.yBin)
    (hlen : g.families.length % 2 = 0)
    (hvr0 : 0 ≤ volRatio) (hgap0 : 0 ≤ 1 + sieveGap)
    (hkm : checkKernelMomentsCert grids = true)
    (hTH : SwSieveTH c g T H)
    (hEnv : EnvWindowValid k N) (hQr : QrEntryValid k) (hMom : GroupMomValid c g)
    (hpairs : (pairsOfFW g.families).all (fun pr => checkFamPair k c g pr.1 pr.2) = true)
    (hextra : checkGroupDecompExtra k c g = true)
    (hSmMass : GroupSmoothedMassHyp k c g N volRatio sieveGap)
    {f : FamilyWitness} (hf : f ∈ g.families) :
    let zs := Real.exp ((((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ))
    let remReal := match (qrTreeOfChunk k).get (fwQrIdx f) with
      | some (sp, _) => famRemReal k c T H g.cap N sp f
      | none => 0
    let extraReal := match (qrTreeOfChunk k).get (fwQrIdx f) with
      | some (sp, _) => famExtraPrincMass k c N zs sp f * (volRatio * (1 + sieveGap))
      | none => 0
    FamilyAnalyticHyp grids (envTabOfChunk k) (chunkQrTabOf k) c.mode g c.stepInv f remReal extraReal := by
  intro zs remReal extraReal
  obtain ⟨sp, mp, wS, ciS, mdS, hqr, hwS, hbS, hvar, hexF,
    _, _, hrLo_p, hrHi_p, htr_nn, hmr_nn, hqHi_le_rHi, hrLe, hcut_lt_rLo⟩ :=
    checkFamPair_extract hsi hcut_lt_y hlen hpairs hextra hf
  dsimp only [remReal, extraReal]
  rw [hqr]
  dsimp only
  cases hf_eq : f with
  | single fd qi sI =>
    subst hf_eq
    have hex0 : famExtraPrincMass k c N zs sp (.single fd qi sI) * (volRatio * (1 + sieveGap)) = 0 := by
      simp [famExtraPrincMass]
    rw [hex0]
    exact build_familyAnalyticHyp_single heven hsi hbDen hhi hkm hTH hEnv hQr hMom hqr hwS hbS
      hqHi_le_rHi hcut_lt_rLo hexF
  | double fd qi rI sI exHi =>
    subst hf_eq
    have hvar_u := hvar
    unfold checkFamVariant at hvar_u
    cases hgwR : envLookupBMax k rI with
    | none => simp [hgwR] at hvar_u
    | some tripR =>
      rcases tripR with ⟨wR, ciR, mdR⟩
      simp only [hgwR, Bool.and_eq_true] at hvar_u
      have hbR : RatQ.le ⟨c.bNum, c.bDen⟩ wR.1 = true := hvar_u.1.1.1.1.1.1.1
      have hex_nn : 0 ≤ famExtraPrincMass k c N zs sp (.double fd qi rI sI exHi) * (volRatio * (1 + sieveGap)) :=
        mul_nonneg (famExtraPrincMass_nonneg heven hN2 hsi hH hK hvar hexF
          ⟨(RatQ.isPos_iff.mp hrLo_p).2, (RatQ.isPos_iff.mp hrHi_p).2, htr_nn, hmr_nn⟩)
          (mul_nonneg hvr0 hgap0)
      have hex_bd := hSmMass.dbl_extra_le (.double fd qi rI sI exHi) hf fd qi rI sI exHi rfl sp mp hqr
      exact build_familyAnalyticHyp_double heven hsi hbDen hhi hkm hTH hEnv hQr hMom hqr hgwR hwS
        hbR hbS hqHi_le_rHi hexF hex_nn hex_bd
  | hybrid fd sharp qi br0 br1 exHi =>
    subst hf_eq
    have hex0 : famExtraPrincMass k c N zs sp (.hybrid fd sharp qi br0 br1 exHi) * (volRatio * (1 + sieveGap)) = 0 := by
      simp [famExtraPrincMass]
    rw [hex0]
    exact build_familyAnalyticHyp_hybrid heven hsi hbDen hhi hkm hTH hEnv hQr hMom hqr hwS hvar
      hqHi_le_rHi hrLe hcut_lt_rLo hexF

end
end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
