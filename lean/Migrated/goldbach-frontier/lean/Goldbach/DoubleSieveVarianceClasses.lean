import Goldbach.DoubleSieveVarianceWindow
import Goldbach.MajorArcGRHAux
import Goldbach.ProgressionAuxWeights

/-! # Double sieve · V: characters, classes, progressions (PLAN §2.6, Step 7)

For `f = R' - ρ · unitDensity d` and a clipped window `W`:

* unit classes: `∑_{n ∈ W, n ≡ z} f(n) = T(z) + (d/φ(d)) · β(z)` with
  `T(z) = ∑_{n ∈ W, n ≡ z} R'(n) - φ(d)^{-1} ∑_{n ∈ W} ρ(n)` (orthogonality: `res_parseval`,
  then `char_window`) and `β(z) = d^{-1} ∑_W ρ - ∑_{n ∈ W, n ≡ z} ρ(n)`, at most
  `sup |ρ| + Var ρ` for every interval (`beta_le`; Abel summation against the counting function of
  the class, so the window need not consist of full blocks of length `d`);
* nonunit classes: `u_d = 0`; Cauchy–Schwarz inside each class (at most `H + 1` terms) and
  `∑_{(n,d)>1} R'(n)^2 ≤ 4·765² L³ x / Z` (`nonunit_energy_le`). -/

namespace Goldbach.DsV

open Finset
open scoped Classical

noncomputable section

attribute [local irreducible] K5

/-! ### Orthogonality of characters for a real sequence -/

private lemma sum_units_filter {m : ℕ} [NeZero m] {M : Type*}
    [AddCommMonoid M] (f : ZMod m → M) :
    ∑ u : (ZMod m)ˣ, f u = ∑ z ∈ (univ : Finset (ZMod m)).filter IsUnit, f z := by
  refine sum_bij (fun (u : (ZMod m)ˣ) _ => (u : ZMod m)) ?_ ?_ ?_ ?_
  · intro u _
    exact mem_filter.mpr ⟨mem_univ u.val, u.isUnit⟩
  · intro _ _ _ _ e
    exact Units.ext e
  · intro z hz
    obtain ⟨u, rfl⟩ := (mem_filter.mp hz).2
    exact ⟨u, mem_univ u, rfl⟩
  · intros
    rfl

private lemma sum_char_units {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) :
    ∑ z : (ZMod m)ˣ, χ z = if χ = 1 then (m.totient : ℂ) else 0 := by
  rw [sum_units_filter (fun z : ZMod m => χ z)]
  have h : ∑ z ∈ (univ : Finset (ZMod m)).filter IsUnit, χ z = ∑ z : ZMod m, χ z := by
    rw [Finset.sum_filter]
    exact sum_congr rfl fun z _ => by
      by_cases hz : IsUnit z
      · simp [hz]
      · simp [hz, MulChar.map_nonunit χ hz]
  rw [h]
  split_ifs with hc
  · subst χ
    rw [MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
  · exact MulChar.sum_eq_zero_of_ne_one hc

/-- Sum of a real sequence over a residue class in a finite set. -/
def resMass (d : ℕ) (r : ℕ → ℝ) (W : Finset ℕ) (z : ZMod d) : ℝ :=
  ∑ n ∈ W.filter (fun n : ℕ => (n : ZMod d) = z), r n

/-- The class sum centred by `c / φ(d)` on the unit classes. -/
def resErr (d : ℕ) (r : ℕ → ℝ) (c : ℝ) (W : Finset ℕ) (z : ZMod d) : ℝ :=
  resMass d r W z - if IsUnit z then c / d.totient else 0

/-- Orthogonality on the unit classes (the argument of `Progression.residue_error_parseval` for
an arbitrary real sequence and an arbitrary centre). -/
lemma res_parseval {d : ℕ} [NeZero d] (r : ℕ → ℝ) (c : ℝ) (W : Finset ℕ) :
    (d.totient : ℝ) * ∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit, (resErr d r c W z) ^ 2 =
      ∑ χ : DirichletCharacter ℂ d,
        ‖(∑ n ∈ W, ((r n : ℝ) : ℂ) * χ (n : ZMod d)) -
          (if χ = 1 then ((c : ℝ) : ℂ) else 0)‖ ^ 2 := by
  let F := fun z => (resErr d r c W z : ℂ)
  have hP := sum_norm_sq_gcoef F
  have hreal (z : (ZMod d)ˣ) : ‖F (z : ZMod d)‖ ^ 2 = (resErr d r c W z) ^ 2 := by
    simp [F, Complex.norm_real, sq_abs]
  rw [sum_congr rfl (fun z _ => hreal z),
    sum_units_filter (fun z => (resErr d r c W z) ^ 2)] at hP
  rw [← hP]
  refine sum_congr rfl fun χ _ => ?_
  have hχ : (starRingEnd ℂ) (gcoef F χ) =
      (∑ n ∈ W, ((r n : ℝ) : ℂ) * χ (n : ZMod d)) - (if χ = 1 then ((c : ℝ) : ℂ) else 0) := by
    rw [conj_gcoef]
    have hterm (z : (ZMod d)ˣ) :
        χ z * (starRingEnd ℂ) (F z) =
          χ z * (resMass d r W z : ℂ) - χ z * ((c : ℂ) / (d.totient : ℂ)) := by
      simp [F, resErr, z.isUnit, Complex.ofReal_sub, Complex.ofReal_div, mul_sub]
    rw [sum_congr rfl (fun z _ => hterm z), sum_sub_distrib, ← sum_mul, sum_char_units]
    congr 1
    · have hfull : ∑ z : (ZMod d)ˣ, χ z * (resMass d r W z : ℂ) =
          ∑ z : ZMod d, χ z * (resMass d r W z : ℂ) := by
        rw [sum_units_filter (fun z => χ z * (resMass d r W z : ℂ)), sum_filter]
        exact sum_congr rfl fun z _ => by
          by_cases hz : IsUnit z
          · simp [hz]
          · simp [hz, MulChar.map_nonunit χ hz]
      rw [hfull, ← sum_fiberwise_of_maps_to (g := fun n : ℕ => (n : ZMod d))
        (t := univ) (fun n _ => mem_univ (n : ZMod d))]
      refine sum_congr rfl fun z _ => ?_
      unfold resMass
      rw [Complex.ofReal_sum, mul_sum]
      refine sum_congr rfl fun n hn => ?_
      rw [(mem_filter.mp hn).2, mul_comm]
    · split_ifs
      · have ht : (d.totient : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos d)).ne'
        field_simp
      · simp
  rw [← hχ, Complex.norm_conj]

/-! ### Lattice comparison by the variation of the profile -/

lemma abel_bv (ρ c : ℕ → ℝ) (a : ℕ) : ∀ j : ℕ,
    ∑ n ∈ Ioc a (a + j), ρ n * c n =
      ρ (a + j + 1) * (∑ m ∈ Ioc a (a + j), c m) -
        ∑ n ∈ Ioc a (a + j), (ρ (n + 1) - ρ n) * ∑ m ∈ Ioc a n, c m := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have e : a + (j + 1) = a + j + 1 := by omega
    rw [e]
    simp only [Finset.sum_Ioc_succ_top (Nat.le_add_right a j)]
    rw [ih]
    ring

lemma partial_count_abs_le {d : ℕ} (hd : 0 < d) (r a n : ℕ) (han : a ≤ n) :
    |∑ m ∈ Ioc a n, ((1 : ℝ) - d * (if m ≡ r [MOD d] then 1 else 0))| ≤ d := by
  have h := ModelCount.card_modEq_Ioc_sub_abs_le a n d r hd han
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, Finset.sum_boole, Nat.card_Ioc,
    nsmul_eq_mul, mul_one, Nat.cast_sub han]
  have e : (n : ℝ) - a - d * (((Ioc a n).filter (fun m => m ≡ r [MOD d])).card : ℝ) =
      -(d : ℝ) * ((((Ioc a n).filter (fun m => m ≡ r [MOD d])).card : ℝ) - ((n : ℝ) - a) / d) := by
    field_simp
    ring
  rw [e, abs_mul, abs_neg, abs_of_pos hd']
  calc (d : ℝ) * _ ≤ d * 1 := mul_le_mul_of_nonneg_left h hd'.le
    _ = d := mul_one _

lemma lattice_le {d : ℕ} (hd : 0 < d) (ρ : ℕ → ℝ) (r a j : ℕ) {M V : ℝ} (hM : ∀ n, |ρ n| ≤ M)
    (hV : ∑ n ∈ Ioc a (a + j), |ρ (n + 1) - ρ n| ≤ V) :
    |(∑ n ∈ Ioc a (a + j), ρ n) -
        d * ∑ n ∈ (Ioc a (a + j)).filter (fun n => n ≡ r [MOD d]), ρ n| ≤ d * (M + V) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have e : (∑ n ∈ Ioc a (a + j), ρ n) -
      d * ∑ n ∈ (Ioc a (a + j)).filter (fun n => n ≡ r [MOD d]), ρ n =
      ∑ n ∈ Ioc a (a + j), ρ n * ((1 : ℝ) - d * (if n ≡ r [MOD d] then 1 else 0)) := by
    rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> ring
  rw [e, abel_bv]
  have hD : ∀ n ∈ Ioc a (a + j),
      |∑ m ∈ Ioc a n, ((1 : ℝ) - d * (if m ≡ r [MOD d] then 1 else 0))| ≤ d :=
    fun n hn => partial_count_abs_le hd r a n (mem_Ioc.mp hn).1.le
  have hD0 := partial_count_abs_le hd r a (a + j) (Nat.le_add_right a j)
  calc |ρ (a + j + 1) * (∑ m ∈ Ioc a (a + j), ((1 : ℝ) - d * (if m ≡ r [MOD d] then 1 else 0))) -
        ∑ n ∈ Ioc a (a + j), (ρ (n + 1) - ρ n) *
          ∑ m ∈ Ioc a n, ((1 : ℝ) - d * (if m ≡ r [MOD d] then 1 else 0))|
      ≤ |ρ (a + j + 1) * (∑ m ∈ Ioc a (a + j), ((1 : ℝ) - d * (if m ≡ r [MOD d] then 1 else 0)))| +
        |∑ n ∈ Ioc a (a + j), (ρ (n + 1) - ρ n) *
          ∑ m ∈ Ioc a n, ((1 : ℝ) - d * (if m ≡ r [MOD d] then 1 else 0))| := abs_sub _ _
    _ ≤ M * d + ∑ n ∈ Ioc a (a + j), |ρ (n + 1) - ρ n| * d := by
        apply add_le_add
        · rw [abs_mul]
          exact mul_le_mul (hM _) hD0 (abs_nonneg _) ((abs_nonneg _).trans (hM 0))
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hD n hn) (abs_nonneg _)
    _ = (d : ℝ) * (M + ∑ n ∈ Ioc a (a + j), |ρ (n + 1) - ρ n|) := by
        rw [← Finset.sum_mul]
        ring
    _ ≤ d * (M + V) := by
        apply mul_le_mul_of_nonneg_left _ hd'.le
        linarith

/-- A clipped window is an interval of length at most `h` inside `[1, N]`. -/
lemma cWin_eq (N h s : ℕ) :
    ∃ a j : ℕ, cWin N h s = Ioc a (a + j) ∧ j ≤ h ∧ a + j ≤ N := by
  refine ⟨min N (s - h), min N s - min N (s - h), ?_, by omega, by omega⟩
  unfold cWin
  congr 1
  omega

lemma filter_zmod_eq {d : ℕ} [NeZero d] (W : Finset ℕ) (z : ZMod d) :
    W.filter (fun n : ℕ => (n : ZMod d) = z) = W.filter (fun n => n ≡ z.val [MOD d]) := by
  ext n
  simp only [mem_filter, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]

/-- The class sums of the profile are within `sup |ρ| + Var ρ` of `1/d` times the window sum. -/
lemma beta_le {d : ℕ} [NeZero d] (ρ : ℕ → ℝ) {N h s : ℕ} {M V : ℝ} (hM : ∀ n, |ρ n| ≤ M)
    (hV : ∑ n ∈ Icc 1 N, |ρ (n + 1) - ρ n| ≤ V) (z : ZMod d) :
    |(∑ n ∈ cWin N h s, ρ n) / d - resMass d ρ (cWin N h s) z| ≤ M + V := by
  have hd : 0 < d := NeZero.pos d
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨a, j, hW, -, hN⟩ := cWin_eq N h s
  unfold resMass
  rw [filter_zmod_eq, hW]
  have hV' : ∑ n ∈ Ioc a (a + j), |ρ (n + 1) - ρ n| ≤ V := by
    refine le_trans ?_ hV
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      have := mem_Ioc.mp hn
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro n _ _
      exact abs_nonneg _
  have h := lattice_le hd ρ z.val a j hM hV'
  have e : (∑ n ∈ Ioc a (a + j), ρ n) / d -
      ∑ n ∈ (Ioc a (a + j)).filter (fun n => n ≡ z.val [MOD d]), ρ n =
      ((∑ n ∈ Ioc a (a + j), ρ n) -
        d * ∑ n ∈ (Ioc a (a + j)).filter (fun n => n ≡ z.val [MOD d]), ρ n) / d := by
    field_simp
  rw [e, abs_div, abs_of_pos hd', div_le_iff₀ hd']
  linarith

/-! ### The sequence and its class sums -/

/-- The sequence whose progression sums are bounded: `R' - ρ · unitDensity d`. -/
def seqV (τ : DSTable) (X d : ℕ) (n : ℕ) : ℂ :=
  ((dsR τ X n : ℝ) : ℂ) - ((dsRho τ X n : ℝ) : ℂ) * unitDensity d n

lemma dsStepR_eq (τ : DSTable) (X d : ℕ) (α : ℝ) :
    dsStepR τ X d α = expSum (seqV τ X d) (Y X) α := rfl

lemma classSum_unit (τ : DSTable) (X : ℕ) {d : ℕ} [NeZero d] (N h s : ℕ) {z : ZMod d}
    (hz : IsUnit z) :
    classSumW (seqV τ X d) N h s z =
      ((resErr d (dsR τ X) (∑ n ∈ cWin N h s, dsRho τ X n) (cWin N h s) z +
        (d : ℝ) / d.totient * ((∑ n ∈ cWin N h s, dsRho τ X n) / d -
          resMass d (dsRho τ X) (cWin N h s) z) : ℝ) : ℂ) := by
  have hφ : (d.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos d)).ne'
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hterm : ∀ n ∈ (cWin N h s).filter (fun n : ℕ => (n : ZMod d) = z),
      seqV τ X d n = ((dsR τ X n : ℝ) : ℂ) - ((dsRho τ X n : ℝ) : ℂ) * ((d : ℂ) / d.totient) := by
    intro n hn
    have hcop : n.Coprime d :=
      (ZMod.isUnit_iff_coprime n d).mp (by rw [(mem_filter.mp hn).2]; exact hz)
    unfold seqV unitDensity
    rw [if_pos hcop]
  unfold classSumW
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
  unfold resErr resMass
  rw [if_pos hz]
  have e : resMass d (dsR τ X) (cWin N h s) z - (∑ n ∈ cWin N h s, dsRho τ X n) / d.totient +
      (d : ℝ) / d.totient * ((∑ n ∈ cWin N h s, dsRho τ X n) / d -
        resMass d (dsRho τ X) (cWin N h s) z) =
      resMass d (dsR τ X) (cWin N h s) z -
        resMass d (dsRho τ X) (cWin N h s) z * ((d : ℝ) / d.totient) := by
    field_simp
    ring
  unfold resMass at e
  rw [e]
  push_cast
  rfl

lemma classSum_nonunit (τ : DSTable) (X : ℕ) {d : ℕ} [NeZero d] (N h s : ℕ) {z : ZMod d}
    (hz : ¬ IsUnit z) :
    classSumW (seqV τ X d) N h s z = ((resMass d (dsR τ X) (cWin N h s) z : ℝ) : ℂ) := by
  have hterm : ∀ n ∈ (cWin N h s).filter (fun n : ℕ => (n : ZMod d) = z),
      seqV τ X d n = ((dsR τ X n : ℝ) : ℂ) := by
    intro n hn
    have hcop : ¬ n.Coprime d := fun hc =>
      hz (by rw [← (mem_filter.mp hn).2]; exact (ZMod.isUnit_iff_coprime n d).mpr hc)
    unfold seqV unitDensity
    rw [if_neg hcop, mul_zero, sub_zero]
  unfold classSumW resMass
  rw [Finset.sum_congr rfl hterm, Complex.ofReal_sum]

/-! ### Nonunit classes -/

lemma nonunit_window_le (r : ℕ → ℝ) {d H : ℕ} [NeZero d] (N s : ℕ) (hH : 1 ≤ H) :
    ∑ z ∈ (univ : Finset (ZMod d)).filter (fun z => ¬ IsUnit z),
        (resMass d r (cWin N (d * H) s) z) ^ 2 ≤
      2 * (H : ℝ) * ∑ n ∈ (cWin N (d * H) s).filter (fun n => ¬ n.Coprime d), (r n) ^ 2 := by
  have hd : 0 < d := NeZero.pos d
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  obtain ⟨a, j, hW, hj, -⟩ := cWin_eq N (d * H) s
  have hcard : ∀ z : ZMod d,
      ((((cWin N (d * H) s).filter (fun n : ℕ => (n : ZMod d) = z)).card : ℕ) : ℝ) ≤ 2 * H := by
    intro z
    rw [filter_zmod_eq, hW]
    have h := ModelCount.card_modEq_Ioc_sub_abs_le a (a + j) d z.val hd (Nat.le_add_right a j)
    have h2 := (abs_le.mp h).2
    have hjr : ((a + j : ℕ) : ℝ) - a = j := by push_cast; ring
    rw [hjr] at h2
    have hjd : (j : ℝ) / d ≤ H := by
      rw [div_le_iff₀ hd']
      have : (j : ℝ) ≤ ((d * H : ℕ) : ℝ) := by exact_mod_cast hj
      push_cast at this
      linarith
    linarith
  have hpt : ∀ z : ZMod d, (resMass d r (cWin N (d * H) s) z) ^ 2 ≤
      2 * (H : ℝ) * ∑ n ∈ (cWin N (d * H) s).filter (fun n : ℕ => (n : ZMod d) = z), (r n) ^ 2 := by
    intro z
    unfold resMass
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    exact mul_le_mul_of_nonneg_right (hcard z) (Finset.sum_nonneg fun n _ => sq_nonneg _)
  calc ∑ z ∈ (univ : Finset (ZMod d)).filter (fun z => ¬ IsUnit z),
        (resMass d r (cWin N (d * H) s) z) ^ 2
      ≤ ∑ z ∈ (univ : Finset (ZMod d)).filter (fun z => ¬ IsUnit z), 2 * (H : ℝ) *
          ∑ n ∈ (cWin N (d * H) s).filter (fun n : ℕ => (n : ZMod d) = z), (r n) ^ 2 :=
        Finset.sum_le_sum fun z _ => hpt z
    _ = 2 * (H : ℝ) * ∑ n ∈ (cWin N (d * H) s).filter (fun n => ¬ n.Coprime d), (r n) ^ 2 := by
        rw [← Finset.mul_sum, sum_fiberwise_eq_sum_filter]
        congr 1
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext n
        simp [ZMod.isUnit_iff_coprime]

/-- Each integer lies in at most `h` of the clipped windows. -/
lemma sum_windows_le (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) (N h : ℕ) (P : ℕ → Prop)
    [DecidablePred P] :
    ∑ s ∈ range (h + N), ∑ n ∈ (cWin N h s).filter P, g n ≤
      (h : ℝ) * ∑ n ∈ (Icc 1 N).filter P, g n := by
  have hsub : ∀ s : ℕ, (cWin N h s).filter P =
      ((Icc 1 N).filter P).filter (fun n => n ∈ cWin N h s) := by
    intro s
    ext n
    simp only [mem_filter, mem_Icc, cWin, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hP⟩
      exact ⟨⟨⟨by omega, by omega⟩, hP⟩, h1, h2⟩
    · rintro ⟨⟨-, hP⟩, h1, h2⟩
      exact ⟨⟨h1, h2⟩, hP⟩
  simp_rw [hsub, Finset.sum_filter (fun n => n ∈ cWin N h _)]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hg n)
  have hsubset : (range (h + N)).filter (fun s => n ∈ cWin N h s) ⊆ Ico n (n + h) := by
    intro s hs
    have := (mem_filter.mp hs).2
    simp only [cWin, mem_Ioc] at this
    rw [mem_Ico]
    omega
  have hc := Finset.card_le_card hsubset
  rw [Nat.card_Ico] at hc
  have : n + h - n = h := by omega
  rw [this] at hc
  exact_mod_cast hc

/-- An integer with `R' ≠ 0` is at most `X` and has all prime factors `≥ Z`. -/
lemma dsR_ne_zero_factors {τ : DSTable} {X n : ℕ} (hX : 16 ≤ X) (h : dsR τ X n ≠ 0) :
    0 < n ∧ n ≤ X ∧ ∀ p : ℕ, p.Prime → p ∣ n → sr2Z X dsTheta ≤ p := by
  obtain ⟨h1, h2⟩ := DsM1.dsR_support hX h
  have hn0 : 0 < n := by omega
  refine ⟨hn0, h2, ?_⟩
  have hord : dsOrd τ X n ≠ 0 := by
    intro h0
    apply h
    unfold dsR
    rw [h0, mul_zero]
  rw [DsM1.dsOrd_eq] at hord
  obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hord
  have hmin : sr2Z X dsTheta ≤ min t.1 (min t.2.1 (min t.2.2.1 (min t.2.2.2.1 t.2.2.2.2))) := by
    by_contra hc
    exact hne (if_neg hc)
  simp only [le_min_iff] at hmin
  obtain ⟨m1, m2, m3, m4, m5⟩ := hmin
  intro p hp hpn
  have hmem : p ∈ n.primeFactorsList := (Nat.mem_primeFactorsList hn0.ne').mpr ⟨hp, hpn⟩
  have hmem' : p ∈ DsM1.tupList t := (DsM1.tupList_perm ht).mem_iff.mpr hmem
  simp only [DsM1.tupList, List.mem_cons, List.mem_nil_iff, or_false] at hmem'
  rcases hmem' with rfl | rfl | rfl | rfl | rfl <;> assumption

lemma card_bigprimes_le {X d : ℕ} (hd : 0 < d) (hdX : d ≤ X) :
    (((d.primeFactors.filter (fun p => sr2Z X dsTheta ≤ p)).card : ℕ) : ℝ) ≤ 2 * L X := by
  set S := d.primeFactors.filter (fun p => sr2Z X dsTheta ≤ p) with hS
  have hX : 0 < X := lt_of_lt_of_le hd hdX
  have h1 : 2 ^ S.card ≤ ∏ p ∈ S, p :=
    Finset.pow_card_le_prod S (fun p => p) 2 fun p hp =>
      (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
  have h2 : ∏ p ∈ S, p ≤ ∏ p ∈ d.primeFactors, p :=
    Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) fun p hp _ =>
      (Nat.prime_of_mem_primeFactors hp).one_le
  have h3 : ∏ p ∈ d.primeFactors, p ≤ d := Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)
  have h4 : (2 : ℝ) ^ S.card ≤ (X : ℝ) := by
    exact_mod_cast (h1.trans (h2.trans (h3.trans hdX)))
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have h5 := Real.log_le_log (by positivity) h4
  rw [Real.log_pow] at h5
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h6 : Real.log (X : ℝ) ≤ Real.log (2 * (X : ℝ)) := Real.log_le_log hXr (by linarith)
  have h7 : (S.card : ℝ) * (1 / 2) ≤ (S.card : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2.le (Nat.cast_nonneg _)
  unfold L x
  linarith

/-- PLAN Step 7 (c): `∑_{(n,d)>1} R'(n)^2 ≤ 4·765² L³ x / Z`. -/
lemma nonunit_energy_le {τ : DSTable} (hτ : dsTableOK τ) {X d : ℕ} (hX : 16 ≤ X) (hd : 0 < d)
    (hdX : d ≤ X) :
    ∑ n ∈ (Icc 1 (Y X)).filter (fun n => ¬ n.Coprime d), (dsR τ X n) ^ 2 ≤
      4 * 765 ^ 2 * L X ^ 3 * (x X / (sr2Z X dsTheta : ℝ)) := by
  obtain ⟨hZ, hZx, hx⟩ := zR_facts (show 3 ≤ X by omega)
  have hZ' : (2 : ℝ) ≤ (sr2Z X dsTheta : ℝ) := hZ
  have hZx' : (sr2Z X dsTheta : ℝ) ≤ x X := hZx
  have hZ0 : (0 : ℝ) < (sr2Z X dsTheta : ℝ) := by linarith
  have hZn : 0 < sr2Z X dsTheta := by exact_mod_cast hZ0
  have hx0 : 0 < x X := by linarith
  have hL : 1 ≤ L X := one_le_L (by omega)
  have hlog0 : 0 ≤ Real.log (x X) := Real.log_nonneg hx.le
  have hlogL : Real.log (x X) ≤ L X := by
    have : Real.log (x X) ≤ Real.log (2 * x X) := Real.log_le_log hx0 (by linarith)
    unfold L
    linarith
  set S := d.primeFactors.filter (fun p => sr2Z X dsTheta ≤ p) with hS
  set F := (Icc 1 (Y X)).filter (fun n => ¬ n.Coprime d) with hF
  set F' := F.filter (fun n => dsR τ X n ≠ 0) with hF'
  have hsq : ∀ n : ℕ, (dsR τ X n) ^ 2 ≤ (765 * L X) ^ 2 := by
    intro n
    apply pow_le_pow_left₀ (DsM1.dsR_nonneg τ X n)
    exact (DsM1.dsR_le hτ X n).trans (mul_le_mul_of_nonneg_left hlogL (by norm_num))
  have hsub : F' ⊆ S.biUnion (fun p => (Ioc 0 (0 + X)).filter (fun n => p ∣ n)) := by
    intro n hn
    obtain ⟨hnF, hne⟩ := mem_filter.mp hn
    obtain ⟨-, hcop⟩ := mem_filter.mp hnF
    obtain ⟨hn0, hnX, hfac⟩ := dsR_ne_zero_factors hX hne
    obtain ⟨p, hp, hpn, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    rw [Finset.mem_biUnion]
    refine ⟨p, mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpd, hd.ne'⟩, hfac p hp hpn⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hn0, by omega⟩, hpn⟩
  have hcardp : ∀ p ∈ S, ((((Ioc 0 (0 + X)).filter (fun n => p ∣ n)).card : ℕ) : ℝ) ≤
      2 * (x X / (sr2Z X dsTheta : ℝ)) := by
    intro p hp
    have hpZ : sr2Z X dsTheta ≤ p := (mem_filter.mp hp).2
    have hp0 : 0 < p := lt_of_lt_of_le hZn hpZ
    have hc := card_dvd_window 0 X p hp0
    have hpr : (sr2Z X dsTheta : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpZ
    have h1 : (X : ℝ) / p ≤ x X / (sr2Z X dsTheta : ℝ) := by
      unfold x
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg X) hZ0 hpr
    have h2 : (1 : ℝ) ≤ x X / (sr2Z X dsTheta : ℝ) := by
      rw [le_div_iff₀ hZ0]
      linarith
    linarith
  have hcardF : ((F'.card : ℕ) : ℝ) ≤ 2 * L X * (2 * (x X / (sr2Z X dsTheta : ℝ))) := by
    have h1 : F'.card ≤ ∑ p ∈ S, ((Ioc 0 (0 + X)).filter (fun n => p ∣ n)).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ((F'.card : ℕ) : ℝ) ≤
        ∑ p ∈ S, ((((Ioc 0 (0 + X)).filter (fun n => p ∣ n)).card : ℕ) : ℝ) := by
      exact_mod_cast h1
    calc ((F'.card : ℕ) : ℝ) ≤ ∑ p ∈ S, 2 * (x X / (sr2Z X dsTheta : ℝ)) :=
          h2.trans (Finset.sum_le_sum hcardp)
      _ = (S.card : ℝ) * (2 * (x X / (sr2Z X dsTheta : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * L X * (2 * (x X / (sr2Z X dsTheta : ℝ))) :=
          mul_le_mul_of_nonneg_right (card_bigprimes_le hd hdX) (by positivity)
  calc ∑ n ∈ F, (dsR τ X n) ^ 2 = ∑ n ∈ F', (dsR τ X n) ^ 2 :=
        (Finset.sum_filter_of_ne fun n _ hne => by
          intro h0
          apply hne
          rw [h0]
          norm_num).symm
    _ ≤ ∑ _n ∈ F', (765 * L X) ^ 2 := Finset.sum_le_sum fun n _ => hsq n
    _ = ((F'.card : ℕ) : ℝ) * (765 * L X) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * L X * (2 * (x X / (sr2Z X dsTheta : ℝ))) * (765 * L X) ^ 2 :=
        mul_le_mul_of_nonneg_right hcardF (sq_nonneg _)
    _ = 4 * 765 ^ 2 * L X ^ 3 * (x X / (sr2Z X dsTheta : ℝ)) := by ring

/-! ### All classes of all windows -/

/-- Unit classes of one window: the centred class sums and the lattice comparison. -/
lemma unit_window_le (τ : DSTable) (X : ℕ) {d : ℕ} [NeZero d] (N h s : ℕ) {Cρ : ℝ}
    (hρ1 : ∀ n, |dsRho τ X n| ≤ Cρ)
    (hρ2 : ∑ n ∈ Icc 1 N, |dsRho τ X (n + 1) - dsRho τ X n| ≤ Cρ) :
    ∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit, ‖classSumW (seqV τ X d) N h s z‖ ^ 2 ≤
      2 * (∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
        (resErr d (dsR τ X) (∑ n ∈ cWin N h s, dsRho τ X n) (cWin N h s) z) ^ 2) +
      (d : ℝ) * (2 * ((d : ℝ) / d.totient * (2 * Cρ)) ^ 2) := by
  have hq0 : 0 ≤ (d : ℝ) / d.totient := by positivity
  have hCρ : 0 ≤ Cρ := (abs_nonneg _).trans (hρ1 0)
  have hUcard : (((univ : Finset (ZMod d)).filter IsUnit).card : ℝ) ≤ d := by
    have : ((univ : Finset (ZMod d)).filter IsUnit).card ≤ d :=
      (card_filter_le _ _).trans_eq (by rw [card_univ, ZMod.card])
    exact_mod_cast this
  have hpt : ∀ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
      ‖classSumW (seqV τ X d) N h s z‖ ^ 2 ≤
        2 * (resErr d (dsR τ X) (∑ n ∈ cWin N h s, dsRho τ X n) (cWin N h s) z) ^ 2 +
          2 * ((d : ℝ) / d.totient * (2 * Cρ)) ^ 2 := by
    intro z hz
    have hzu : IsUnit z := (mem_filter.mp hz).2
    rw [classSum_unit τ X N h s hzu, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hβ := beta_le (dsRho τ X) (N := N) (h := h) (s := s) hρ1 hρ2 z
    generalize (∑ n ∈ cWin N h s, dsRho τ X n) / d - resMass d (dsRho τ X) (cWin N h s) z = β
      at hβ ⊢
    generalize resErr d (dsR τ X) (∑ n ∈ cWin N h s, dsRho τ X n) (cWin N h s) z = t
    generalize (d : ℝ) / d.totient = q at hq0 ⊢
    have hβ2 : (q * β) ^ 2 ≤ (q * (2 * Cρ)) ^ 2 := by
      rw [← sq_abs (q * β), abs_mul, abs_of_nonneg hq0]
      apply pow_le_pow_left₀ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hq0
      linarith
    nlinarith [sq_nonneg (t - q * β)]
  calc ∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit, ‖classSumW (seqV τ X d) N h s z‖ ^ 2
      ≤ ∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
          (2 * (resErr d (dsR τ X) (∑ n ∈ cWin N h s, dsRho τ X n) (cWin N h s) z) ^ 2 +
            2 * ((d : ℝ) / d.totient * (2 * Cρ)) ^ 2) := Finset.sum_le_sum hpt
    _ = 2 * (∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
          (resErr d (dsR τ X) (∑ n ∈ cWin N h s, dsRho τ X n) (cWin N h s) z) ^ 2) +
        (((univ : Finset (ZMod d)).filter IsUnit).card : ℝ) *
          (2 * ((d : ℝ) / d.totient * (2 * Cρ)) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right hUcard
          (show (0 : ℝ) ≤ 2 * ((d : ℝ) / d.totient * (2 * Cρ)) ^ 2 by positivity)
        linarith

/-- Nonunit classes of one window. -/
lemma nonunit_window_classes (τ : DSTable) (X : ℕ) {d H : ℕ} [NeZero d] (N s : ℕ)
    (hH : 1 ≤ H) :
    ∑ z ∈ (univ : Finset (ZMod d)).filter (fun z => ¬ IsUnit z),
        ‖classSumW (seqV τ X d) N (d * H) s z‖ ^ 2 ≤
      2 * (H : ℝ) * ∑ n ∈ (cWin N (d * H) s).filter (fun n => ¬ n.Coprime d),
        (dsR τ X n) ^ 2 := by
  have e : ∀ z ∈ (univ : Finset (ZMod d)).filter (fun z => ¬ IsUnit z),
      ‖classSumW (seqV τ X d) N (d * H) s z‖ ^ 2 =
        (resMass d (dsR τ X) (cWin N (d * H) s) z) ^ 2 := by
    intro z hz
    rw [classSum_nonunit τ X N (d * H) s (mem_filter.mp hz).2, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_congr rfl e]
  exact nonunit_window_le (dsR τ X) N s hH

/-- Orthogonality for one window: the centred unit class sums against the character sums of
`char_window`. -/
lemma pars_window (τ : DSTable) (X : ℕ) {d : ℕ} [NeZero d] (N h s : ℕ) :
    (d.totient : ℝ) * ∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
        (resErr d (dsR τ X) (∑ n ∈ cWin N h s, dsRho τ X n) (cWin N h s) z) ^ 2 =
      ∑ χ : DirichletCharacter ℂ d, ‖∑ n ∈ cWin N h s,
        (((dsR τ X n : ℝ) : ℂ) * χ (n : ZMod d) -
          (if χ = 1 then ((dsRho τ X n : ℝ) : ℂ) else 0))‖ ^ 2 := by
  rw [res_parseval]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [Finset.sum_sub_distrib]
  by_cases hχ : χ = 1
  · simp only [if_pos hχ]
    rw [Complex.ofReal_sum]
  · simp only [if_neg hχ, Finset.sum_const_zero]

/-- PLAN Step 7 (a): the centred unit class sums over all windows. -/
lemma unit_T_sum_le {C : ℝ} {K : ℕ} (hC : 0 < C) (hbox : BoxBound C K) {τ : DSTable}
    (hτ : dsTableOK τ) {X d H : ℕ} [NeZero d] (hX : 16 ≤ X) (hH : 1 ≤ H) (hspan : d * H ≤ X) :
    ∑ s ∈ range (d * H + Y X), ∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
        (resErr d (dsR τ X) (∑ n ∈ cWin (Y X) (d * H) s, dsRho τ X n)
          (cWin (Y X) (d * H) s) z) ^ 2 ≤
      (d : ℝ) * (3 * CW C * L X ^ (K + 3) *
        (x X * H + x X * (H : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ))) := by
  obtain ⟨hZ, hZx, hx⟩ := zR_facts (show 3 ≤ X by omega)
  have hZ' : (2 : ℝ) ≤ (sr2Z X dsTheta : ℝ) := hZ
  have hZ0 : (0 : ℝ) < (sr2Z X dsTheta : ℝ) := by linarith
  have hx0 : 0 < x X := by linarith
  have hL : 1 ≤ L X := one_le_L (by omega)
  have hd : 0 < d := NeZero.pos d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hdX : d ≤ X := (Nat.le_mul_of_pos_right d hH).trans hspan
  have hh1 : 1 ≤ d * H := Nat.mul_pos hd hH
  have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hCW := CW_pos hC
  have hqL : (d : ℝ) / d.totient ≤ 3 * L X := by
    have h1 := Progression.rowScale_le d hd
    have h2 : Real.log (d : ℝ) ≤ Real.log (2 * x X) := by
      apply Real.log_le_log hd0
      have : (d : ℝ) ≤ x X := by unfold x; exact_mod_cast hdX
      linarith
    have h3 : (1 : ℝ) + Real.log d ≤ L X := by unfold L; linarith
    exact h1.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))
  have hhr : ((d * H : ℕ) : ℝ) = (d : ℝ) * H := by push_cast; ring
  have hcharacterCard : Fintype.card (DirichletCharacter ℂ d) = d.totient := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hchar : (d.totient : ℝ) * ∑ s ∈ range (d * H + Y X),
      ∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
        (resErr d (dsR τ X) (∑ n ∈ cWin (Y X) (d * H) s, dsRho τ X n)
          (cWin (Y X) (d * H) s) z) ^ 2 ≤
      CW C * L X ^ (K + 2) * (d.totient * (x X * ((d * H : ℕ) : ℝ)) +
        x X * ((d * H : ℕ) : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ)) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun s _ => pars_window τ X (Y X) (d * H) s,
      Finset.sum_comm]
    calc ∑ χ : DirichletCharacter ℂ d, ∑ s ∈ range (d * H + Y X), ‖∑ n ∈ cWin (Y X) (d * H) s,
          (((dsR τ X n : ℝ) : ℂ) * χ (n : ZMod d) -
            (if χ = 1 then ((dsRho τ X n : ℝ) : ℂ) else 0))‖ ^ 2
        ≤ ∑ χ : DirichletCharacter ℂ d, CW C * L X ^ (K + 2) *
            (x X * ((d * H : ℕ) : ℝ) + (if χ = 1 then
              x X * (((d * H : ℕ) : ℝ)) ^ 2 / (sr2Z X dsTheta : ℝ) else 0)) :=
          Finset.sum_le_sum fun χ _ => char_window hC hbox hτ hX hdX χ hh1 hspan
      _ = CW C * L X ^ (K + 2) * (d.totient * (x X * ((d * H : ℕ) : ℝ)) +
            x X * ((d * H : ℕ) : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, card_univ,
            hcharacterCard, nsmul_eq_mul]
          have hone : ∑ χ : DirichletCharacter ℂ d, (if χ = 1 then
              x X * (((d * H : ℕ) : ℝ)) ^ 2 / (sr2Z X dsTheta : ℝ) else 0) =
              x X * ((d * H : ℕ) : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ) := by
            rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ d)]
            · rw [if_pos rfl]
            · intro χ _ hne
              rw [if_neg hne]
            · intro h1
              exact absurd (Finset.mem_univ _) h1
          rw [hone]
  have h1 : ∑ s ∈ range (d * H + Y X), ∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
        (resErr d (dsR τ X) (∑ n ∈ cWin (Y X) (d * H) s, dsRho τ X n)
          (cWin (Y X) (d * H) s) z) ^ 2 ≤
      CW C * L X ^ (K + 2) * (d.totient * (x X * ((d * H : ℕ) : ℝ)) +
        x X * ((d * H : ℕ) : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ)) / d.totient := by
    rw [le_div_iff₀ hφ, mul_comm]
    exact hchar
  refine h1.trans ?_
  have e : CW C * L X ^ (K + 2) * (d.totient * (x X * ((d * H : ℕ) : ℝ)) +
      x X * ((d * H : ℕ) : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ)) / d.totient =
      (d : ℝ) * (CW C * L X ^ (K + 2) * (x X * H + (d : ℝ) / d.totient *
        (x X * (H : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ)))) := by
    rw [hhr]
    field_simp
  rw [e]
  apply mul_le_mul_of_nonneg_left _ hd0.le
  have hA : 0 ≤ x X * (H : ℝ) := by positivity
  have hB : 0 ≤ x X * (H : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ) := by positivity
  have h3L : 1 ≤ 3 * L X := by linarith
  have hinner : x X * H + (d : ℝ) / d.totient * (x X * (H : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ)) ≤
      3 * L X * (x X * H + x X * (H : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ)) := by
    have t1 : x X * (H : ℝ) ≤ 3 * L X * (x X * H) := le_mul_of_one_le_left hA h3L
    have t2 : (d : ℝ) / d.totient * (x X * (H : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ)) ≤
        3 * L X * (x X * (H : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ)) :=
      mul_le_mul_of_nonneg_right hqL hB
    linarith
  calc CW C * L X ^ (K + 2) * (x X * H + (d : ℝ) / d.totient *
        (x X * (H : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ)))
      ≤ CW C * L X ^ (K + 2) * (3 * L X * (x X * H + x X * (H : ℝ) ^ 2 /
          (sr2Z X dsTheta : ℝ))) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = 3 * CW C * L X ^ (K + 3) * (x X * H + x X * (H : ℝ) ^ 2 /
          (sr2Z X dsTheta : ℝ)) := by ring

/-- The constant of `class_variance`. -/
def CT (C Cρ : ℝ) : ℝ := 6 * CW C + 216 * Cρ ^ 2 + 8 * 765 ^ 2

lemma CT_pos {C : ℝ} (hC : 0 < C) (Cρ : ℝ) : 0 < CT C Cρ := by
  unfold CT
  have := CW_pos hC
  positivity

/-- The final arithmetic of `class_variance`. -/
lemma class_arith (CWc Cρ : ℝ) {x L Z D Hr : ℝ} (K : ℕ) (hx : 0 < x) (hL : 1 ≤ L)
    (hZ : 0 < Z) (hD : 0 < D) (hH : 1 ≤ Hr) :
    2 * (D * (3 * CWc * L ^ (K + 3) * (x * Hr + x * Hr ^ 2 / Z))) +
        3 * x * (D * (2 * (3 * L * (2 * Cρ)) ^ 2)) +
        2 * Hr * (D * Hr * (4 * 765 ^ 2 * L ^ 3 * (x / Z))) ≤
      D * ((6 * CWc + 216 * Cρ ^ 2 + 8 * 765 ^ 2) * x * L ^ (K + 3) * (Hr + Hr ^ 2 / Z)) := by
  have hLK2 : L ^ 2 ≤ L ^ (K + 3) := pow_le_pow_right₀ hL (by omega)
  have hLK3 : L ^ 3 ≤ L ^ (K + 3) := pow_le_pow_right₀ hL (by omega)
  have hLpos : 0 ≤ L ^ (K + 3) := by positivity
  set A : ℝ := x * Hr with hA
  set B : ℝ := x * Hr ^ 2 / Z with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hxA : x ≤ A := by rw [hA]; exact le_mul_of_one_le_right hx.le hH
  have e1 : 2 * (D * (3 * CWc * L ^ (K + 3) * (A + B))) +
      3 * x * (D * (2 * (3 * L * (2 * Cρ)) ^ 2)) +
      2 * Hr * (D * Hr * (4 * 765 ^ 2 * L ^ 3 * (x / Z))) =
      D * (6 * CWc * (L ^ (K + 3) * (A + B)) + 216 * Cρ ^ 2 * (L ^ 2 * x) +
        8 * 765 ^ 2 * (L ^ 3 * B)) := by
    rw [hB]
    field_simp
    ring
  have e2 : D * ((6 * CWc + 216 * Cρ ^ 2 + 8 * 765 ^ 2) * x * L ^ (K + 3) * (Hr + Hr ^ 2 / Z)) =
      D * (6 * CWc * (L ^ (K + 3) * (A + B)) + 216 * Cρ ^ 2 * (L ^ (K + 3) * (A + B)) +
        8 * 765 ^ 2 * (L ^ (K + 3) * (A + B))) := by
    rw [hA, hB]
    ring
  rw [e1, e2]
  apply mul_le_mul_of_nonneg_left _ hD.le
  have t1 : L ^ 2 * x ≤ L ^ (K + 3) * (A + B) :=
    mul_le_mul hLK2 (by linarith) hx.le hLpos
  have t2 : L ^ 3 * B ≤ L ^ (K + 3) * (A + B) :=
    mul_le_mul hLK3 (by linarith) hB0 hLpos
  have c1 : 0 ≤ 216 * Cρ ^ 2 := by positivity
  have c2 : (0 : ℝ) ≤ 8 * 765 ^ 2 := by norm_num
  have u1 := mul_le_mul_of_nonneg_left t1 c1
  have u2 := mul_le_mul_of_nonneg_left t2 c2
  linarith

/-- PLAN §2.6, Step 7: the class sums of `R' - ρ · unitDensity d` over all clipped windows of
length `d · H` and all residue classes. -/
theorem class_variance {C : ℝ} {K : ℕ} (hC : 0 < C) (hbox : BoxBound C K) {τ : DSTable}
    (hτ : dsTableOK τ) {X d H : ℕ} [NeZero d] (hX : 16 ≤ X) (hH : 1 ≤ H) (hspan : d * H ≤ X)
    {Cρ : ℝ} (hρ1 : ∀ n, |dsRho τ X n| ≤ Cρ)
    (hρ2 : ∑ n ∈ Icc 1 (Y X), |dsRho τ X (n + 1) - dsRho τ X n| ≤ Cρ) :
    ∑ s ∈ range (d * H + Y X), ∑ z : ZMod d, ‖classSumW (seqV τ X d) (Y X) (d * H) s z‖ ^ 2 ≤
      (d : ℝ) * (CT C Cρ * x X * L X ^ (K + 3) *
        (H + (H : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ))) := by
  obtain ⟨hZ, hZx, hx⟩ := zR_facts (show 3 ≤ X by omega)
  have hZ' : (2 : ℝ) ≤ (sr2Z X dsTheta : ℝ) := hZ
  have hZ0 : (0 : ℝ) < (sr2Z X dsTheta : ℝ) := by linarith
  have hx0 : 0 < x X := by linarith
  have hL : 1 ≤ L X := one_le_L (by omega)
  have hd : 0 < d := NeZero.pos d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hdX : d ≤ X := (Nat.le_mul_of_pos_right d hH).trans hspan
  have hCρ : 0 ≤ Cρ := (abs_nonneg _).trans (hρ1 0)
  have hqL : (d : ℝ) / d.totient ≤ 3 * L X := by
    have h1 := Progression.rowScale_le d hd
    have h2 : Real.log (d : ℝ) ≤ Real.log (2 * x X) := by
      apply Real.log_le_log hd0
      have : (d : ℝ) ≤ x X := by unfold x; exact_mod_cast hdX
      linarith
    have h3 : (1 : ℝ) + Real.log d ≤ L X := by unfold L; linarith
    exact h1.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))
  have hq0 : 0 ≤ (d : ℝ) / d.totient := by positivity
  have hhr : ((d * H : ℕ) : ℝ) = (d : ℝ) * H := by push_cast; ring
  have hU1 := unit_T_sum_le hC hbox hτ hX hH hspan
  have hN1 : ∑ s ∈ range (d * H + Y X),
      ∑ n ∈ (cWin (Y X) (d * H) s).filter (fun n => ¬ n.Coprime d), (dsR τ X n) ^ 2 ≤
      ((d * H : ℕ) : ℝ) * (4 * 765 ^ 2 * L X ^ 3 * (x X / (sr2Z X dsTheta : ℝ))) :=
    (sum_windows_le (fun n => (dsR τ X n) ^ 2) (fun n => sq_nonneg _) (Y X) (d * H) _).trans
      (mul_le_mul_of_nonneg_left (nonunit_energy_le hτ hX hd hdX) (Nat.cast_nonneg _))
  have hcount : ((d * H + Y X : ℕ) : ℝ) ≤ 3 * x X := by
    have : d * H + Y X ≤ 3 * X := by unfold Y; omega
    unfold x
    exact_mod_cast this
  have hsplit : ∀ s : ℕ, ∑ z : ZMod d, ‖classSumW (seqV τ X d) (Y X) (d * H) s z‖ ^ 2 =
      (∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
        ‖classSumW (seqV τ X d) (Y X) (d * H) s z‖ ^ 2) +
      ∑ z ∈ (univ : Finset (ZMod d)).filter (fun z => ¬ IsUnit z),
        ‖classSumW (seqV τ X d) (Y X) (d * H) s z‖ ^ 2 := fun s =>
    (sum_filter_add_sum_filter_not _ _ _).symm
  have hlat : (d : ℝ) * (2 * ((d : ℝ) / d.totient * (2 * Cρ)) ^ 2) ≤
      (d : ℝ) * (2 * (3 * L X * (2 * Cρ)) ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hd0.le
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_right hqL (by positivity)
  calc ∑ s ∈ range (d * H + Y X), ∑ z : ZMod d,
        ‖classSumW (seqV τ X d) (Y X) (d * H) s z‖ ^ 2
      ≤ ∑ s ∈ range (d * H + Y X),
          ((2 * (∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
            (resErr d (dsR τ X) (∑ n ∈ cWin (Y X) (d * H) s, dsRho τ X n)
              (cWin (Y X) (d * H) s) z) ^ 2) +
            (d : ℝ) * (2 * ((d : ℝ) / d.totient * (2 * Cρ)) ^ 2)) +
          2 * (H : ℝ) * ∑ n ∈ (cWin (Y X) (d * H) s).filter (fun n => ¬ n.Coprime d),
            (dsR τ X n) ^ 2) := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [hsplit s]
        exact add_le_add (unit_window_le τ X (Y X) (d * H) s hρ1 hρ2)
          (nonunit_window_classes τ X (Y X) s hH)
    _ = 2 * (∑ s ∈ range (d * H + Y X), ∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
            (resErr d (dsR τ X) (∑ n ∈ cWin (Y X) (d * H) s, dsRho τ X n)
              (cWin (Y X) (d * H) s) z) ^ 2) +
          ((d * H + Y X : ℕ) : ℝ) * ((d : ℝ) * (2 * ((d : ℝ) / d.totient * (2 * Cρ)) ^ 2)) +
          2 * (H : ℝ) * ∑ s ∈ range (d * H + Y X),
            ∑ n ∈ (cWin (Y X) (d * H) s).filter (fun n => ¬ n.Coprime d), (dsR τ X n) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, card_range,
          nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * ((d : ℝ) * (3 * CW C * L X ^ (K + 3) *
            (x X * H + x X * (H : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ)))) +
          3 * x X * ((d : ℝ) * (2 * (3 * L X * (2 * Cρ)) ^ 2)) +
          2 * (H : ℝ) * ((d : ℝ) * H *
            (4 * 765 ^ 2 * L X ^ 3 * (x X / (sr2Z X dsTheta : ℝ)))) := by
        apply add_le_add
        · apply add_le_add
          · exact mul_le_mul_of_nonneg_left hU1 (by norm_num)
          · exact mul_le_mul hcount hlat (by positivity) (by positivity)
        · rw [← hhr]
          exact mul_le_mul_of_nonneg_left hN1 (by positivity)
    _ ≤ (d : ℝ) * (CT C Cρ * x X * L X ^ (K + 3) *
          (H + (H : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ))) := by
        unfold CT
        exact class_arith (CW C) Cρ K hx0 hL hZ0 hd0 hHr

end

end Goldbach.DsV
