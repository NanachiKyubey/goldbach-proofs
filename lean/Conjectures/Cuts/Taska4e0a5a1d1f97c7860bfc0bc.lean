import Mathlib

/-!
Farkas' lemma for a finite system of linear inequalities.

The statement asks for the following: given at most 35 linear functionals `f i` on the
34-dimensional real vector space `Fin 17 → ℝ × ℝ` and right-hand sides `b i`, if every
nonnegative weight vector `y` that is *balanced* (`∑ i, y i * f i v = 0` for all `v`) has
nonpositive demand `∑ i, y i * b i`, then the system `f i x ≥ b i` is feasible.

Mathematically this is Farkas' lemma; it is proved here in two steps.

* The set `W + P` (sum of the range `W` of the system map and the nonnegative orthant `P`)
  is closed.  This is the only place where polyhedrality enters: the elements of `W + P` are
  written as `w + p` with `p ≥ 0` of *minimal support*, and the minimal support `I` has the
  property that no nonzero nonnegative vector supported in `I` lies in `W`.  For such an `I`
  the set `W + P I` is closed, because a sequence of decompositions with unbounded `p` would
  normalise to a nonzero nonnegative element of `W` supported in `I`.  Finitely many supports
  exist, so `W + P` is a finite union of closed sets.
* The closed convex cone `W - P` is then separated from the infeasible right-hand side `b`
  by a continuous linear functional (Hahn–Banach).  Scaling shows that this functional
  vanishes on `W` and is nonnegative on the basis vectors, which produces exactly a
  nonnegative balanced weight vector with positive demand, contradicting the hypothesis.
-/

namespace Conjectures.Cuts.Taska4e0a5a1d1f97c7860bfc0bc_aux

open Set Filter
open scoped Topology

variable {m : ℕ}

/-- Support of a real vector indexed by `Fin m`. -/
noncomputable def spt (p : Fin m → ℝ) : Finset (Fin m) := Finset.univ.filter (fun i => p i ≠ 0)

@[simp]
lemma mem_spt {p : Fin m → ℝ} {i : Fin m} : i ∈ spt p ↔ p i ≠ 0 := by
  simp [spt]

/-- Nonnegative vectors whose support is contained in `I`. -/
def PI (I : Finset (Fin m)) : Set (Fin m → ℝ) :=
  {p | ∀ i, 0 ≤ p i} ∩ {p | ∀ i, i ∉ I → p i = 0}

lemma mem_PI {p : Fin m → ℝ} {I : Finset (Fin m)} :
    p ∈ PI I ↔ (∀ i, 0 ≤ p i) ∧ spt p ⊆ I := by
  simp only [PI, mem_inter_iff, mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i hi => ?_⟩
    rw [mem_spt] at hi
    by_contra hI
    exact hi (h2 i hI)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i hI => ?_⟩
    by_contra hne
    exact hI (h2 (mem_spt.mpr hne))

lemma isClosed_PI (I : Finset (Fin m)) : IsClosed (PI I) := by
  have h1 : IsClosed {p : Fin m → ℝ | ∀ i, 0 ≤ p i} := by
    have : {p : Fin m → ℝ | ∀ i, 0 ≤ p i} = ⋂ i, {p : Fin m → ℝ | 0 ≤ p i} := by
      ext p; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {p : Fin m → ℝ | ∀ i, i ∉ I → p i = 0} := by
    have : {p : Fin m → ℝ | ∀ i, i ∉ I → p i = 0} = ⋂ i ∈ Iᶜ, {p : Fin m → ℝ | p i = 0} := by
      ext p; simp
    rw [this]
    exact isClosed_biInter fun i _ => isClosed_eq (continuous_apply i) continuous_const
  exact h1.inter h2

lemma PI_smul {p : Fin m → ℝ} {I : Finset (Fin m)} (hp : p ∈ PI I) {c : ℝ} (hc : 0 ≤ c) :
    c • p ∈ PI I := by
  rw [mem_PI] at hp ⊢
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · simpa using mul_nonneg hc (hp.1 i)
  · have hne : p i ≠ 0 := by
      intro h
      rw [mem_spt] at hi
      exact hi (by simp [h])
    exact hp.2 (mem_spt.mpr hne)

/-- A set `I` is good for `W` if no nonzero nonnegative vector supported in `I` lies in `W`. -/
def Good (W : Submodule ℝ (Fin m → ℝ)) (I : Finset (Fin m)) : Prop :=
  ¬ ∃ q : Fin m → ℝ, q ∈ PI I ∧ q ∈ W ∧ q ≠ 0

lemma single_nonneg (i j : Fin m) : (0 : ℝ) ≤ (Pi.single i (1 : ℝ) : Fin m → ℝ) j := by
  rw [Pi.single_apply]
  split_ifs <;> norm_num

/-- Every element of `W + P` has a decomposition with a good support. -/
lemma exists_good {W : Submodule ℝ (Fin m → ℝ)} {y : Fin m → ℝ}
    (hy : ∃ p : Fin m → ℝ, (∀ i, 0 ≤ p i) ∧ y - p ∈ W) :
    ∃ I : Finset (Fin m), Good W I ∧ ∃ p : Fin m → ℝ, p ∈ PI I ∧ y - p ∈ W := by
  classical
  obtain ⟨p₀, hp₀, hp₀W⟩ := hy
  have hex : ∃ k : ℕ, ∃ p : Fin m → ℝ, (∀ i, 0 ≤ p i) ∧ y - p ∈ W ∧ (spt p).card = k :=
    ⟨_, p₀, hp₀, hp₀W, rfl⟩
  obtain ⟨p, hp, hpW, hcard⟩ := Nat.find_spec hex
  refine ⟨spt p, ?_, p, mem_PI.mpr ⟨hp, Finset.Subset.refl _⟩, hpW⟩
  rintro ⟨q, hq, hqW, hq0⟩
  obtain ⟨hq1, hq2⟩ := mem_PI.mp hq
  have hqpos : ∃ i, 0 < q i := by
    by_contra h
    apply hq0
    ext i
    exact le_antisymm (le_of_not_gt (fun hlt => h ⟨i, hlt⟩)) (hq1 i)
  obtain ⟨i₁, hi₁⟩ := hqpos
  set S : Finset (Fin m) := Finset.univ.filter (fun i => 0 < q i)
  have hS : S.Nonempty := ⟨i₁, by simp [S, hi₁]⟩
  have hsub : S ⊆ spt q := by
    intro i hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact mem_spt.mpr (ne_of_gt hi)
  have hpos : ∀ i ∈ S, 0 < p i / q i := by
    intro i hi
    have hqi : 0 < q i := by simpa [S] using hi
    have hpi : 0 < p i := by
      have hmem : i ∈ spt p := hq2 (hsub hi)
      exact lt_of_le_of_ne (hp i) (Ne.symm (mem_spt.mp hmem))
    exact div_pos hpi hqi
  obtain ⟨i₀, hi₀S, hi₀min⟩ := S.exists_min_image (fun i => p i / q i) hS
  set ε : ℝ := p i₀ / q i₀
  have hεpos : 0 < ε := hpos i₀ hi₀S
  have hεle : ∀ i ∈ S, ε ≤ p i / q i := fun i hi => hi₀min i hi
  set p' : Fin m → ℝ := p - ε • q
  have hp'_nonneg : ∀ i, 0 ≤ p' i := by
    intro i
    have hqi : 0 ≤ q i := hq1 i
    have hεq : ε * q i ≤ p i := by
      rcases eq_or_lt_of_le hqi with h0 | hgt
      · rw [← h0, mul_zero]
        exact hp i
      · have hiS : i ∈ S := by simp [S, hgt]
        have h1 := hεle i hiS
        rw [le_div_iff₀ hgt] at h1
        exact h1
    have h1 : p' i = p i - ε * q i := by simp [p', Pi.smul_apply, smul_eq_mul]
    linarith
  have hp'_sub : spt p' ⊆ spt p := by
    intro i hi
    rw [mem_spt] at hi
    rw [mem_spt]
    intro h
    apply hi
    have hqi : q i = 0 := by
      by_contra hne
      exact (mem_spt.mp (hq2 (mem_spt.mpr hne))) h
    simp [p', Pi.smul_apply, smul_eq_mul, h, hqi]
  have hi₀spt : i₀ ∈ spt p := hq2 (hsub hi₀S)
  have hqi₀ : 0 < q i₀ := by simpa [S] using hi₀S
  have hi₀not : i₀ ∉ spt p' := by
    rw [mem_spt]
    intro hne
    have hzero : p' i₀ = 0 := by
      have h1 : p' i₀ = p i₀ - ε * q i₀ := by simp [p', Pi.smul_apply, smul_eq_mul]
      have h2 : ε * q i₀ = p i₀ := by
        rw [show ε = p i₀ / q i₀ from rfl]
        exact div_mul_cancel₀ _ (ne_of_gt hqi₀)
      rw [h1, h2, sub_self]
    exact hne hzero
  have hcard_lt : (spt p').card < Nat.find hex := by
    rw [← hcard]
    exact Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hp'_sub, fun h => hi₀not (h ▸ hi₀spt)⟩)
  have hp'W : y - p' ∈ W := by
    have h1 : y - p' = (y - p) + ε • q := by simp only [p']; module
    rw [h1]
    exact W.add_mem hpW (W.smul_mem ε hqW)
  exact Nat.find_min hex hcard_lt ⟨p', hp'_nonneg, hp'W, rfl⟩

/-- For a good support, the set `W + P I` is closed. -/
lemma isClosed_add_PI {W : Submodule ℝ (Fin m → ℝ)} {I : Finset (Fin m)} (hI : Good W I) :
    IsClosed {y : Fin m → ℝ | ∃ p : Fin m → ℝ, p ∈ PI I ∧ y - p ∈ W} := by
  refine isClosed_of_closure_subset fun y hy => ?_
  obtain ⟨u, hu, hulim⟩ := mem_closure_iff_seq_limit.mp hy
  have hex : ∀ n, ∃ p : Fin m → ℝ, p ∈ PI I ∧ u n - p ∈ W := fun n => hu n
  choose p hp hW using hex
  set lam : ℕ → ℝ := fun n => max 1 ‖p n‖
  set q : ℕ → Fin m → ℝ := fun n => (lam n)⁻¹ • p n
  have hlam_pos : ∀ n, 0 < lam n := fun n => lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlam_nonneg : ∀ n, 0 ≤ lam n := fun n => le_of_lt (hlam_pos n)
  have hq_mem : ∀ n, q n ∈ PI I := fun n => PI_smul (hp n) (inv_nonneg.mpr (hlam_nonneg n))
  have hq_norm : ∀ n, ‖q n‖ ≤ 1 := by
    intro n
    have h1 : ‖q n‖ = (lam n)⁻¹ * ‖p n‖ := by
      simp only [q, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hlam_pos n)]
    rw [h1]
    calc (lam n)⁻¹ * ‖p n‖ ≤ (lam n)⁻¹ * lam n :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (inv_nonneg.mpr (hlam_nonneg n))
      _ = 1 := inv_mul_cancel₀ (ne_of_gt (hlam_pos n))
  have hqmem : ∀ n, ((lam n)⁻¹, q n) ∈
      Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Fin m → ℝ) 1 := by
    intro n
    refine ⟨⟨inv_nonneg.mpr (hlam_nonneg n), inv_le_one_of_one_le₀ (le_max_left _ _)⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hq_norm n
  obtain ⟨⟨μ, q₀⟩, _, φ, hφ, hlim⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : Fin m → ℝ) 1)).tendsto_subseq hqmem
  have hlim' : Tendsto (fun n => ((lam (φ n))⁻¹, q (φ n))) atTop (𝓝 μ ×ˢ 𝓝 q₀) := by
    rw [← nhds_prod_eq]
    exact hlim
  have hμ : Tendsto (fun n => (lam (φ n))⁻¹) atTop (𝓝 μ) := (tendsto_prod_iff'.mp hlim').1
  have hq₀ : Tendsto (fun n => q (φ n)) atTop (𝓝 q₀) := (tendsto_prod_iff'.mp hlim').2
  have hulim' : Tendsto (fun n => u (φ n)) atTop (𝓝 y) := hulim.comp hφ.tendsto_atTop
  have hWclosed : IsClosed (W : Set (Fin m → ℝ)) := Submodule.isClosed_of_finiteDimensional W
  have hμ_nonneg : 0 ≤ μ :=
    ge_of_tendsto hμ (Eventually.of_forall fun n => inv_nonneg.mpr (hlam_nonneg (φ n)))
  have hq₀_mem : q₀ ∈ PI I :=
    (isClosed_PI I).mem_of_tendsto hq₀ (Eventually.of_forall fun n => hq_mem (φ n))
  rcases eq_or_lt_of_le hμ_nonneg with hμ0 | hμpos
  · exfalso
    have hμ0' : Tendsto (fun n => (lam (φ n))⁻¹) atTop (𝓝 0) := hμ0 ▸ hμ
    have hsmall : Tendsto (fun n => (lam (φ n))⁻¹ • u (φ n)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      obtain ⟨M, hM⟩ := hulim'.norm.bddAbove_range
      have hzero : Tendsto (fun n => (lam (φ n))⁻¹ * M) atTop (𝓝 0) := by
        simpa using hμ0'.mul_const M
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hzero
      have hn : ‖u (φ n)‖ ≤ M := hM ⟨n, rfl⟩
      have h1 : ‖(lam (φ n))⁻¹ • u (φ n)‖ = (lam (φ n))⁻¹ * ‖u (φ n)‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hlam_pos (φ n))]
      rw [h1]
      exact mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr (hlam_nonneg (φ n)))
    have hneg : -q₀ ∈ W := by
      have hT : Tendsto (fun n => (lam (φ n))⁻¹ • u (φ n) - q (φ n)) atTop (𝓝 (-q₀)) := by
        simpa using hsmall.sub hq₀
      refine hWclosed.mem_of_tendsto hT (Eventually.of_forall fun n => ?_)
      have h1 := W.smul_mem ((lam (φ n))⁻¹) (hW (φ n))
      simpa [q, smul_sub] using h1
    have hnorm1 : ∀ᶠ n in atTop, ‖q (φ n)‖ = 1 := by
      have h1 : ∀ᶠ n in atTop, (lam (φ n))⁻¹ < 1 / 2 :=
        hμ0'.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [h1] with n hn
      have hbig : 2 < lam (φ n) := by
        have h2 : ((1 / 2 : ℝ))⁻¹ < lam (φ n) :=
          (inv_lt_comm₀ (hlam_pos (φ n)) (by norm_num)).mp hn
        norm_num at h2
        linarith
      have hplam : ‖p (φ n)‖ = lam (φ n) := by
        have h3 : 1 ≤ ‖p (φ n)‖ := by
          by_contra hlt
          have h4 : lam (φ n) = 1 := max_eq_left (le_of_not_ge hlt)
          linarith
        exact (max_eq_right h3).symm
      have h4 : ‖q (φ n)‖ = (lam (φ n))⁻¹ * ‖p (φ n)‖ := by
        simp only [q, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hlam_pos (φ n))]
      rw [h4, hplam, inv_mul_cancel₀ (ne_of_gt (hlam_pos (φ n)))]
    have hq₀norm : ‖q₀‖ = 1 := by
      have h1 : Tendsto (fun n => ‖q (φ n)‖) atTop (𝓝 ‖q₀‖) := hq₀.norm
      have h2 : Tendsto (fun n => ‖q (φ n)‖) atTop (𝓝 1) :=
        tendsto_const_nhds.congr' (hnorm1.mono fun n hn => hn.symm)
      exact tendsto_nhds_unique h1 h2
    have hq₀_ne : q₀ ≠ 0 := by
      intro h
      rw [h, norm_zero] at hq₀norm
      norm_num at hq₀norm
    exact hI ⟨q₀, hq₀_mem, by simpa using W.neg_mem hneg, hq₀_ne⟩
  · have hlam : Tendsto (fun n => lam (φ n)) atTop (𝓝 μ⁻¹) := by
      have h1 : Tendsto (fun n => ((lam (φ n))⁻¹)⁻¹) atTop (𝓝 μ⁻¹) :=
        Filter.Tendsto.inv₀ hμ (ne_of_gt hμpos)
      simpa using h1
    have hplim : Tendsto (fun n => p (φ n)) atTop (𝓝 (μ⁻¹ • q₀)) := by
      have hq : (fun n => p (φ n)) = (fun n => lam (φ n) • q (φ n)) := by
        funext n
        have h1 : lam (φ n) • q (φ n) = (lam (φ n) * (lam (φ n))⁻¹) • p (φ n) := by
          simp only [q, smul_smul]
        rw [h1, mul_inv_cancel₀ (ne_of_gt (hlam_pos (φ n))), one_smul]
      rw [hq]
      exact hlam.smul hq₀
    refine ⟨μ⁻¹ • q₀,
      (isClosed_PI I).mem_of_tendsto hplim (Eventually.of_forall fun n => hp (φ n)), ?_⟩
    have hT : Tendsto (fun n => u (φ n) - p (φ n)) atTop (𝓝 (y - μ⁻¹ • q₀)) := hulim'.sub hplim
    exact hWclosed.mem_of_tendsto hT (Eventually.of_forall fun n => hW (φ n))

/-- The sum of a submodule and the nonnegative orthant is closed. -/
lemma isClosed_add_pos (W : Submodule ℝ (Fin m → ℝ)) :
    IsClosed {y : Fin m → ℝ | ∃ p : Fin m → ℝ, (∀ i, 0 ≤ p i) ∧ y - p ∈ W} := by
  have hS : {y : Fin m → ℝ | ∃ p : Fin m → ℝ, (∀ i, 0 ≤ p i) ∧ y - p ∈ W} =
      ⋃ I ∈ {I : Finset (Fin m) | Good W I},
        {y : Fin m → ℝ | ∃ p : Fin m → ℝ, p ∈ PI I ∧ y - p ∈ W} := by
    ext y
    simp only [mem_setOf_eq, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨p, hp, hpW⟩
      obtain ⟨I, hI, p', hp', hp'W⟩ := exists_good ⟨p, hp, hpW⟩
      exact ⟨I, hI, p', hp', hp'W⟩
    · rintro ⟨I, _, p, hp, hpW⟩
      exact ⟨p, hp.1, hpW⟩
  rw [hS]
  exact (Set.toFinite _).isClosed_biUnion fun I hI => isClosed_add_PI hI

/-- Farkas' lemma in the form needed here. -/
theorem farkas {m : ℕ} (f : Fin m → (Fin 17 → ℝ × ℝ) → ℝ) (b : Fin m → ℝ)
    (hlin : ∀ (i : Fin m) (v w : Fin 17 → ℝ × ℝ) (c d : ℝ),
      f i (c • v + d • w) = c * f i v + d * f i w)
    (h : ∀ y : Fin m → ℝ, (∀ i, 0 ≤ y i) → (∀ v, ∑ i, y i * f i v = 0) →
      ∑ i, y i * b i ≤ 0) :
    ∃ x : Fin 17 → ℝ × ℝ, ∀ i, b i ≤ f i x := by
  let T : (Fin 17 → ℝ × ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun v i => f i v
      map_add' := fun v w => by
        funext i
        have := hlin i v w 1 1
        simpa using this
      map_smul' := fun c v => by
        funext i
        have := hlin i v v c 0
        simpa using this }
  let W : Submodule ℝ (Fin m → ℝ) := T.range
  let S : Set (Fin m → ℝ) := {y | ∃ p : Fin m → ℝ, (∀ i, 0 ≤ p i) ∧ y + p ∈ W}
  by_contra hcon
  have hbnot : b ∉ S := by
    rintro ⟨p, hp, hpW⟩
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hpW
    apply hcon
    refine ⟨x, fun i => ?_⟩
    have h1 : (T x) i = b i + p i := congr_fun hx i
    have h2 : 0 ≤ p i := hp i
    have h3 : (T x) i = f i x := rfl
    linarith
  have hSclosed : IsClosed S := by
    have hA : IsClosed {y : Fin m → ℝ | ∃ p : Fin m → ℝ, (∀ i, 0 ≤ p i) ∧ y - p ∈ W} :=
      isClosed_add_pos W
    have hpre : S = (fun y : Fin m → ℝ => -y) ⁻¹'
        {y : Fin m → ℝ | ∃ p : Fin m → ℝ, (∀ i, 0 ≤ p i) ∧ y - p ∈ W} := by
      ext y
      simp only [S, mem_preimage, mem_setOf_eq]
      constructor
      · rintro ⟨p, hp, hpW⟩
        refine ⟨p, hp, ?_⟩
        have h1 : -y - p = -(y + p) := by module
        rw [h1]
        exact W.neg_mem hpW
      · rintro ⟨p, hp, hpW⟩
        refine ⟨p, hp, ?_⟩
        have h1 : -y - p = -(y + p) := by module
        have h2 : -(y + p) ∈ W := h1 ▸ hpW
        have h3 : -(-(y + p)) = y + p := by module
        rw [← h3]
        exact W.neg_mem h2
    rw [hpre]
    exact hA.preimage continuous_neg
  have hSconv : Convex ℝ S := by
    rintro y₁ ⟨p₁, hp₁, hW₁⟩ y₂ ⟨p₂, hp₂, hW₂⟩ a c ha hc hac
    refine ⟨a • p₁ + c • p₂, fun i => ?_, ?_⟩
    · exact add_nonneg (mul_nonneg ha (hp₁ i)) (mul_nonneg hc (hp₂ i))
    · have h1 : (a • y₁ + c • y₂) + (a • p₁ + c • p₂) = a • (y₁ + p₁) + c • (y₂ + p₂) := by
        module
      rw [h1]
      exact W.add_mem (W.smul_mem a hW₁) (W.smul_mem c hW₂)
  obtain ⟨g, u, hgu, hub⟩ := geometric_hahn_banach_closed_point hSconv hSclosed hbnot
  have hzero : (0 : Fin m → ℝ) ∈ S := ⟨0, fun _ => le_rfl, by simp⟩
  have hu_pos : 0 < u := by
    have h1 := hgu 0 hzero
    simpa using h1
  have hcone : ∀ s ∈ S, ∀ t : ℝ, 0 ≤ t → t • s ∈ S := by
    rintro s ⟨p, hp, hpW⟩ t ht
    refine ⟨t • p, fun i => mul_nonneg ht (hp i), ?_⟩
    have h1 : t • s + t • p = t • (s + p) := by module
    rw [h1]
    exact W.smul_mem t hpW
  have hnonpos : ∀ s ∈ S, g s ≤ 0 := by
    intro s hs
    by_contra hpos
    have hpos : 0 < g s := lt_of_not_ge hpos
    have hmem : ((u + 1) / (g s)) • s ∈ S :=
      hcone s hs ((u + 1) / (g s)) (div_nonneg (by linarith) (le_of_lt hpos))
    have hlt := hgu _ hmem
    have hval : g (((u + 1) / (g s)) • s) = u + 1 := by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (ne_of_gt hpos)]
    linarith
  have hWzero : ∀ w ∈ W, g w = 0 := by
    intro w hw
    have h1 : g w ≤ 0 := hnonpos w ⟨0, fun _ => le_rfl, by simpa using hw⟩
    have h2 : g (-w) ≤ 0 := hnonpos (-w) ⟨0, fun _ => le_rfl, by simpa using W.neg_mem hw⟩
    have h3 : g (-w) = -g w := map_neg g w
    linarith
  have hgi : ∀ i : Fin m, 0 ≤ g (Pi.single i (1 : ℝ)) := by
    intro i
    have hmem : -(Pi.single i (1 : ℝ) : Fin m → ℝ) ∈ S := by
      refine ⟨Pi.single i (1 : ℝ), fun j => single_nonneg i j, ?_⟩
      have h1 : -(Pi.single i (1 : ℝ) : Fin m → ℝ) + Pi.single i (1 : ℝ) = 0 := by module
      rw [h1]
      exact W.zero_mem
    have h1 : g (-(Pi.single i (1 : ℝ) : Fin m → ℝ)) ≤ 0 := hnonpos _ hmem
    have h2 : g (-(Pi.single i (1 : ℝ) : Fin m → ℝ)) = -g (Pi.single i (1 : ℝ)) :=
      map_neg g _
    linarith
  set y : Fin m → ℝ := fun i => g (Pi.single i (1 : ℝ))
  have hdecomp : ∀ z : Fin m → ℝ, z = ∑ i : Fin m, z i • (Pi.single i (1 : ℝ) : Fin m → ℝ) := by
    intro z
    ext i
    simp [Pi.single_apply]
  have hgb : g b = ∑ i, b i * y i := by
    conv_lhs => rw [hdecomp b]
    simp [map_sum, map_smul, y]
  have hbal : ∀ v, ∑ i, y i * f i v = 0 := by
    intro v
    have hv : T v ∈ W := ⟨v, rfl⟩
    have h1 : g (T v) = 0 := hWzero (T v) hv
    have h2 : g (T v) = ∑ i, (T v) i * y i := by
      conv_lhs => rw [hdecomp (T v)]
      simp [map_sum, map_smul, y]
    have h3 : ∀ i, (T v) i = f i v := fun _ => rfl
    calc ∑ i, y i * f i v = ∑ i, (T v) i * y i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [h3]; ring
      _ = 0 := by linarith
  have hdem : ∑ i, y i * b i = g b := by
    rw [hgb]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hgbpos : 0 < g b := lt_trans hu_pos hub
  have hbad := h y (fun i => hgi i) hbal
  linarith

end Conjectures.Cuts.Taska4e0a5a1d1f97c7860bfc0bc_aux

theorem Conjectures.Cuts.Taska4e0a5a1d1f97c7860bfc0bc :
    let x1 : Type := Fin (17 : ℕ) → ℝ × ℝ; ∀ x2 ≤ (35 : ℕ), ∀ (x4 : Fin x2 → x1 → ℝ) (x5 : Fin x2 → ℝ), (∀ (x6 : Fin x2) (x7 x8 : x1) (x9 x10 : ℝ), x4 x6 (x9 • x7 + x10 • x8) = x9 * x4 x6 x7 + x10 * x4 x6 x8) → (∀ (x7 : Fin x2 → ℝ), (∀ (x8 : Fin x2), (0 : ℝ) ≤ x7 x8) → (∀ (x9 : x1), ∑ x10 : Fin x2, x7 x10 * x4 x10 x9 = (0 : ℝ)) → ∑ x10 : Fin x2, x7 x10 * x5 x10 ≤ (0 : ℝ)) → ∃ (x8 : x1), ∀ (x9 : Fin x2), x5 x9 ≤ x4 x9 x8 := by
  intro x1 x2 _ x4 x5 hlin h
  exact Conjectures.Cuts.Taska4e0a5a1d1f97c7860bfc0bc_aux.farkas x4 x5 hlin h
