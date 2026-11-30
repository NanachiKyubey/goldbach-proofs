import GRHCompact.Lib.General.Analysis.HolomorphicIntegral
import GRHCompact.New.RealPlace.FrameNorm

/-! Part of: Real-place Bessel integrals: band limits, energy and open-cell bound (see
New.Filling.FillingData).

This file: Definition of open-cell section, its domain, differentiability, norm and derivative
bounds. -/

noncomputable section


open Matrix Function Fin Metric Real Complex Norms.L2Operator Shape
variable {𝔰 : Shape} (x) (Z : 𝔰.FrameMat)

/-- For a complex n×n matrix Z, n = ϱ + 1 the length of the frame, the last diagonal entry ξ of
Z⁻¹. -/
def invCorner := Z⁻¹ 𝔰.top 𝔰.top

/-- The set Ω of invertible complex (ϱ+1)×(ϱ+1) matrices Z such that the last diagonal entry ξ
of Z⁻¹ satisfies |ξ| < 1. -/
def Shape.openCell := {Z : 𝔰.FrameMat | det Z ≠ 0 ∧ ‖invCorner Z‖ < 1}

/-- For a (ϱ+1)×(ϱ+1) complex matrix Z, the real number 1 − |ξ|², ξ the last diagonal entry of
Z⁻¹. -/
def cornerDefect := 1 - ‖invCorner Z‖ ^ 2

/-- Z lies in Ω (`Shape.openCell`), and ‖Z‖, ‖Z⁻¹‖ (operator norms) and δ^{−1/2} are at most P,
where δ = 1 − |ξ|², ξ the last diagonal entry of Z⁻¹. -/
def IsBoundedInCell P := Z ∈ openCell ∧ ‖Z⁻¹‖ ≤ P ∧ ‖Z‖ ≤ P ∧ (√(cornerDefect Z))⁻¹ ≤ P

/-- For a complex number x, the (ϱ+1)×(ϱ+1) diagonal matrix diag(1, …, 1, x). -/
def diagLast : 𝔰.FrameMat := diagonal (snoc 1 x)

variable (W := Zᴴ) (s := (1 - invCorner Z * invCorner W).sqrt)

/-- For Z and W (by default Zᴴ), the matrix with last row (0, …, 0, −1) and other entries
−(W⁻¹)_{a,last}(Z⁻¹)_{last,b}, halved unless b is last. -/
def sectionCoeff := diagLast (𝔰 := 𝔰) 0 - 1 - diagLast (𝔰 :=
  𝔰) 0 * W⁻¹ * (1 - diagLast (𝔰 := 𝔰) 2⁻¹) * Z⁻¹ * diagLast (𝔰 := 𝔰) 2

/-- The matrix (F·Y + F'·diag(1, …, 1, s))·Z, with F the frame, F' = (e*₁, …, e*_ϱ, x_{k₀}), Y =
`sectionCoeff`; its columns are the images of the frame under γ_Z. -/
def sectionFrame := (𝔰.frameCols * sectionCoeff Z W + 𝔰.dualFrameCols * @diagLast 𝔰 s) * Z

/-- The matrix 1 − FFᴴ − F'F'ᴴ + SFᴴ + (FW⁻¹ − S·Y(W, Z))·diag(1, …, 1, s⁻¹)·F'ᴴ, with S =
`sectionFrame`, Y = `sectionCoeff`; by default W = Zᴴ, s = √δ. -/
def sectionMatrix := 1 + (sectionFrame Z W - 𝔰.frameCols) * 𝔰.frameColsᴴ + ((𝔰.frameCols * W⁻¹ -
  sectionFrame Z W * sectionCoeff W Z) * @diagLast 𝔰 s⁻¹ - 𝔰.dualFrameCols) * 𝔰.dualFrameColsᴴ

variable {Z} (h : Z ∈ 𝔰.openCell)
attribute [local simp] gramDiscReal frameDisc cornerDefect mul_conj' forall_fin_succ' diagLast
  l2_opNorm_conjTranspose openCell invCorner
  dist_eq_norm isUnit_iff_isUnit_det slitPlane_ne_zero mem_slitPlane_of_norm_lt_one Complex.sqrt
attribute [local simp ←] conjTranspose_nonsing_inv ofReal_pow

lemma gramDiscReal_eq (h : det Z ≠ 0) : gramDiscReal Z = ‖det Z‖ ^ 2 * cornerDefect Z := by
  simp [Z.inv_def, adjugate_fin_succ_eq_det_submatrix', field]; rfl

lemma mem_openCell_iff :
  Z ∈ openCell ↔ 0 < gramDiscReal Z := by by_cases Z.det = 0 <;> simp_all [↓gramDiscReal_eq]

@[fun_prop] lemma continuous_gramDiscReal :
  Continuous (@gramDiscReal 𝔰) := by fun_prop [gramDiscReal, frameDisc, leadingMinor]

/-- The open cell, the domain of the double coset section, is an open set. -/
lemma isOpen_openCell : IsOpen 𝔰.openCell := by
  have hCell : 𝔰.openCell = gramDiscReal ⁻¹' Set.Ioi 0 := Set.ext fun _ ↦ mem_openCell_iff
  rw [hCell]
  exact isOpen_Ioi.preimage continuous_gramDiscReal

private lemma differentiable_diagLast : Differentiable ℂ (@diagLast 𝔰) := by
  repeat erw [differentiable_pi] <;> intro
  rename_i i j
  by_cases hij : i = j
  · subst j
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp only [diagLast, diagonal_apply_eq, snoc_last]
      exact differentiable_id
    · simpa only [diagLast, diagonal_apply_eq, snoc_castSucc, Pi.one_apply] using
        (differentiable_const (𝕜 := ℂ) (E := ℂ) (1 : ℂ))
  · simpa only [diagLast, diagonal_apply_ne _ hij] using
      (differentiable_const (𝕜 := ℂ) (E := ℂ) (0 : ℂ))

private lemma differentiableAt_matrixProduct
    {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {ι κ l : Type} [Fintype κ] [Fintype l]
    {f : D → Matrix ι κ ℂ}
    {g : D → Matrix κ l ℂ}
    {point : D}
    (hf : DifferentiableAt ℂ f point) (hg : DifferentiableAt ℂ g point) :
    DifferentiableAt ℂ (fun x ↦ f x * g x) point := by
  change DifferentiableAt ℂ (fun x (i : ι) (j : l) ↦ (f x * g x) i j) point
  erw [differentiableAt_pi]
  intro i
  erw [differentiableAt_pi]
  intro j
  change DifferentiableAt ℂ (fun x ↦ ∑ k, f x i k * g x k j) point
  change DifferentiableAt ℂ (fun x (i : ι) (k : κ) ↦ f x i k) point at hf
  change DifferentiableAt ℂ (fun x (k : κ) (j : l) ↦ g x k j) point at hg
  erw [differentiableAt_pi] at hf hg
  refine DifferentiableAt.fun_sum fun k _ ↦ ?_
  have hfi := hf i
  have hgk := hg k
  erw [differentiableAt_pi] at hfi hgk
  exact (hfi k).mul (hgk j)

include h

private lemma differentiableAt_frameInv : DifferentiableAt ℂ (fun A : 𝔰.FrameMat ↦ A⁻¹) Z := by
  have hZ : IsUnit Z := (Z.isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr h.1)
  simp only [nonsing_inv_eq_ringInverse]
  exact differentiableAt_inverse hZ

private lemma differentiableAt_cornerRoot (o : W ∈ openCell) :
    DifferentiableAt ℂ (fun x : 𝔰.FrameMat × 𝔰.FrameMat ↦
      (1 - invCorner x.1 * invCorner x.2).sqrt) (Z, W) := by
  let point : 𝔰.FrameMat × 𝔰.FrameMat := (Z, W)
  have invZ := (differentiableAt_frameInv h).comp point (differentiableAt_fst (𝕜 := ℂ))
  have invW := (differentiableAt_frameInv o).comp point (differentiableAt_snd (𝕜 := ℂ))
  have argument : DifferentiableAt ℂ
      (fun x ↦ 1 - invCorner x.1 * invCorner x.2) point := by
    unfold invCorner
    fun_prop
  have slit : 1 - invCorner Z * invCorner W ∈ slitPlane := by
    rw [sub_eq_add_neg]
    apply mem_slitPlane_of_norm_lt_one
    rw [norm_neg, norm_mul]
    simpa only [mul_one] using mul_lt_mul'' h.2 o.2 (norm_nonneg _) (norm_nonneg _)
  unfold Complex.sqrt
  fun_prop (disch := exact slit)

lemma differentiableAt_sectionMatrix_uncurry (o : W ∈ openCell) :
    DifferentiableAt ℂ (sectionMatrix · ·).uncurry (Z, W) := by
  let point : 𝔰.FrameMat × 𝔰.FrameMat := (Z, W)
  have invZ := (differentiableAt_frameInv h).comp point (differentiableAt_fst (𝕜 := ℂ))
  have invW := (differentiableAt_frameInv o).comp point (differentiableAt_snd (𝕜 := ℂ))
  have root := differentiableAt_cornerRoot W h o
  have slit : 1 - invCorner Z * invCorner W ∈ slitPlane := by
    rw [sub_eq_add_neg]
    apply mem_slitPlane_of_norm_lt_one
    rw [norm_neg, norm_mul]
    simpa only [mul_one] using mul_lt_mul'' h.2 o.2 (norm_nonneg _) (norm_nonneg _)
  have rootInv : DifferentiableAt ℂ
      (fun x ↦ (1 - invCorner x.1 * invCorner x.2).sqrt⁻¹) point :=
    root.inv (by
      change (1 - invCorner Z * invCorner W).sqrt ≠ 0
      exact cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero slit)))
  have coeff : DifferentiableAt ℂ (fun x ↦ sectionCoeff x.1 x.2) point := by
    unfold sectionCoeff
    fun_prop
  have coeffSwap : DifferentiableAt ℂ (fun x ↦ sectionCoeff x.2 x.1) point := by
    unfold sectionCoeff
    fun_prop
  have frame : DifferentiableAt ℂ (fun x ↦ sectionFrame x.1 x.2) point := by
    unfold sectionFrame
    have hd := (differentiable_diagLast (𝔰 := 𝔰)).differentiableAt.comp point root
    exact differentiableAt_matrixProduct
      ((differentiableAt_matrixProduct (differentiableAt_const _) coeff).add
        (differentiableAt_matrixProduct (differentiableAt_const _) hd)) differentiableAt_fst

  have hd := (differentiable_diagLast (𝔰 := 𝔰)).differentiableAt.comp point rootInv
  have leftTerm : DifferentiableAt ℂ
      (fun x ↦ (sectionFrame x.1 x.2 - 𝔰.frameCols) * 𝔰.frameColsᴴ) point :=
    differentiableAt_matrixProduct (frame.sub (differentiableAt_const _)) (differentiableAt_const _)
  have numerator : DifferentiableAt ℂ
      (fun x ↦ 𝔰.frameCols * x.2⁻¹ - sectionFrame x.1 x.2 * sectionCoeff x.2 x.1) point :=
    (differentiableAt_matrixProduct (differentiableAt_const _) invW).sub
      (differentiableAt_matrixProduct frame coeffSwap)
  have rightTerm :
      DifferentiableAt ℂ (fun x ↦
        ((𝔰.frameCols * x.2⁻¹ - sectionFrame x.1 x.2 * sectionCoeff x.2 x.1) *
          diagLast (1 - invCorner x.1 * invCorner x.2).sqrt⁻¹ -
          𝔰.dualFrameCols) * 𝔰.dualFrameColsᴴ) point :=
    differentiableAt_matrixProduct
      ((differentiableAt_matrixProduct numerator hd).sub (differentiableAt_const _))
      (differentiableAt_const _)
  exact (DifferentiableAt.add (differentiableAt_const _) leftTerm).add rightTerm

lemma cornerDefect_pos : 0 < cornerDefect Z := by aesop

@[simp] lemma sqrt_eq_sqrt_cornerDefect : (1 - invCorner Z * invCorner Zᴴ).sqrt = √(cornerDefect
  Z) := by simp_all [sqrt_eq_rpow, ofReal_cpow, le_of_lt]

/-- For Z in the open set Ω (Z invertible, with last diagonal entry of Z⁻¹ of absolute value
less than 1), the matrix-valued map `sectionMatrix`, as a function of its matrix argument,
is real-differentiable at Z. -/
lemma differentiableAt_sectionMatrix : DifferentiableAt ℝ sectionMatrix Z :=
  .comp Z (f := fun Z ↦ (Z, star Z))
  ((differentiableAt_sectionMatrix_uncurry Zᴴ h (by simpa)).restrictScalars ℝ) (by fun_prop)

omit h in
/-- Let r > 0, P ≥ 8, and let every y within r of Z lie in Ω with ‖y⁻¹‖, ‖y‖, δ(y)^{−1/2} ≤ P.
Then the matrix of γ_Z has norm ≤ P¹², and its real derivative in Z has norm ≤ 2P¹²/r. -/
lemma norm_sectionMatrix_le (_ : Z ∈ 𝔰.openCell) {P r} (hr : 0 < r) (hP : 8 ≤ P)
  (H : ∀ y ∈ ball Z r, IsBoundedInCell y P) :
  ‖sectionMatrix Z‖ ≤ P ^ 12 ∧ ‖fderiv ℝ sectionMatrix Z‖ ≤ 2 * P ^ 12 / r :=
  have b {x y} (hp : (x, y) ∈ ball (Z, Zᴴ) r) : _ ∧ ‖sectionMatrix x y‖ ≤ P ^ 12 := by
    simp [IsBoundedInCell, ← (y - _).l2_opNorm_conjTranspose] at hp H
    obtain ⟨⟨o, _, _, q⟩, _, o', _, -⟩ := H _ hp.1, (by simp [pi_norm_le_iff_of_nonempty] :
      ∀ s, ‖diagLast (𝔰 := 𝔰) s‖ ≤ 1 + ‖s‖), by simpa using H _ hp.2
    use differentiableAt_sectionMatrix_uncurry _ o o'; delta sectionMatrix sectionFrame
      sectionCoeff; trans; repeat' first
      | apply_assumption (transparency := .reducible) [mul_le_mul_of_nonneg, norm_add_le_of_le,
        norm_sub_le_of_le, norm_inclMatrix_le_one, (l2_opNorm_mul ..).trans] | positivity | simp
              [Injective, norm_cpow_of_imp, ← by simpa using sqrt_eq_rpow] | rfl
    grw [← (_ : 4⁻¹ * cornerDefect x ≤ ‖_‖), norm_sub_le, norm_mul, o.2, o'.2,
      sqrt_le_self_iff.2] <;> simp [o]; grw [q, ← sub_nonneg]
    obtain ⟨t, _, rfl⟩ := exists_nonneg_add_of_le hP; ring; bound
    grw [← norm_sub_norm_le, norm_mul, o'.2, norm_one]; nlinarith
  ⟨(b (by simpa)).2, norm_fderiv_le_of_lip' ℝ (by bound) (.mono (ball_mem_nhds Z hr) fun y ↦
    by simpa [two_mul, ← conjTranspose_sub] using
    norm_sub_le_of_holomorphic_bdd (Prod.rec @b) (y, yᴴ))⟩
