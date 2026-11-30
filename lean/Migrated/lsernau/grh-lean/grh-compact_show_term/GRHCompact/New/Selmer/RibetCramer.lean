import GRHCompact.Lib.General.LinearAlgebra.PartialDerivComm

/-! Part of: Ribet's method with congruent blocks and tied auxiliary primes (see
New.Selmer.RibetElement).

This file: Ribet's operator by Cramer's rule twice; normalising element; Amitsur for families. -/
seal Finset.univ Finset.sum Finset.prod


open Matrix Algebra Submodule Polynomial MonoidAlgebra Finset
variable {O Y σ G L R N Λ : Type*} [CommRing O] [Fintype σ] [Group G] [CommRing L] [Algebra O L]
  [CommRing R] [Algebra R L] {S : Subalgebra R (Y → L)} [Fintype N] [Ring Λ] [Algebra R Λ]

/-- The R-algebra isomorphism from N × N matrices whose entries are σ × σ matrices over L onto
(N × σ) × (N × σ) matrices over L, flattening blocks. -/
@[simps!] def blockFlattenAlgEquiv N [Fintype N] :
    Matrix N N (Matrix σ σ L) ≃ₐ[R] Matrix (N × σ) (N × σ) L :=
  { compRingEquiv .. with commutes' _ := (comp_diagonal_diagonal _).trans (diagonal_classical _) }

attribute [local simp] sub_mul det_apply' mul_assoc dotProduct add_mem Matrix.mul_apply

/-- Amitsur's formula for matrices: if all characteristic polynomials of ρ(w), w ∈ Λ, are
defined over R, so are those of square matrices over Λ read through ρ as block matrices.

Known result: Amitsur's formula for the characteristic polynomial of a sum (integrality
consequence). -/
lemma amitsur_charpoly_mem_matrix (ρ : Λ →ₐ[R] Matrix σ σ L) (c : ∀ w k, (ρ w).charpoly.coeff k ∈
    (algebraMap R L).range) (P : Matrix N N Λ) k :
    (comp N N σ σ L (P.map ρ)).charpoly.coeff k ∈ (algebraMap R L).range :=
  let φ := (blockFlattenAlgEquiv N).toAlgHom.comp ρ.mapMatrix; amitsur_charpoly_mem_of_span φ
    (top_unique fun P _ ↦ P.matrix_eq_sum_single ▸ sum_mem fun q _ ↦ subset_span fun k ↦ by
    erw [show φ _ = (φ 1).submatrix id (q, ·) * (φ P).submatrix (q, ·) id by
      ext ⟨i, j⟩ k
      by_cases h : q = i <;> simp [φ, Matrix.sum_apply, Matrix.single, ite_and, -map_sum,
        Matrix.one_apply, Prod.mk.injEq, h, eq_comm], ← coeff_X_pow_mul, charpoly_mul_comm',
      coeff_X_pow_mul', map_one, mul_submatrix_one 1]
    split; apply c (P q q); simp) P k

set_option maxHeartbeats 1000000 in
/-- Ribet's construction for representations u_x of O[G] with characteristic polynomials over S.
Let the O[G]-linear form V send the rows of M into 𝔞·V(w) plus the left ideal of r with all tr
u(rg) ∈ 𝒥. Some f ∈ S equals det u_x(M)·tr u_x(h) where u_x(𝔞h) = 0, and f·det u(V(w)) ∈ 𝒥. -/
lemma exists_ribet_element_cramer [Nonempty σ] (u : Y → O[G] →ₐ[O] Matrix σ σ O) (κ : O →+* S) (h₁ :
    (algebraMap S (Y → L)).comp κ = algebraMap ..) (h₂ : ∀ g k, (fun x ↦ ((u x (.single g 1)).map
    (algebraMap O L)).charpoly.coeff k) ∈ S) (𝒥 : Submodule S (Y → L)) w (V : _ →ₗ[O[G]] O[G]) β
    (hβ : ∀ x, β x = algebraMap O L (u x (V w)).det) : β ∈ S ∧ ∀ h (M : Matrix N N O[G]) {𝔞}, (∀ p,
    V (M p) ∈ span _ {r | ∀ g, (fun x ↦ algebraMap O _ (u x r * u x (.single g 1)).trace) ∈ 𝒥} ⊔
    .map (.mulRight O[G] (V w)) 𝔞) → ∃ f : S, (∀ x, (∀ m ∈ 𝔞, u x (m * h) = 0) → f.1 x =
    algebraMap O L (((comp ..) (M.map (u x))).det * (u x h).trace)) ∧ f.1 * β ∈ 𝒥 := by
  let ρ := lift S _ G (piRingEquiv.symm.toMonoidHom.comp (.pi ((lift ..).symm ∘
    (ofId O L).mapMatrix.comp ∘ u)))
  have c := amitsur_charpoly_mem_of_span ρ (eq_top_mono (span_mono (Set.range_subset_iff.2 fun g k ↦
    ⟨⟨_, h₂ g k⟩, by
      ext x
      simpa [ρ] using! congrArg (fun p ↦ p.coeff k)
        (charpoly_map (ρ (.single g 1)) (Pi.evalRingHom _ x))⟩)) (basis ..).span_eq)
  let ι := mapRingHom G κ
  have he x r i j : ρ (ι r) i j x = algebraMap O L (u x r i j) := by
    rw [lift_unique' (u x)]
    induction r using induction_linear <;> simp_all +zetaDelta [S.smul_def, RingHom.ext_iff]
  obtain ⟨η, ⟨_, H⟩, ⟨rfl⟩⟩ := exists_adjugate_of_charpoly_mem ρ c (ι (V w))
  use by convert H; simp [*, funext_iff], fun h M _ hM ↦ ?_
  choose m hm _ using by simpa [Submodule.mem_sup, ← eq_sub_iff_add_eq] using hM
  obtain ⟨W, ⟨_, F⟩, rfl, ⟨e⟩⟩ := exists_adjugate_of_charpoly_mem ((blockFlattenAlgEquiv
    N).toAlgHom.comp ρ.mapMatrix) (amitsur_charpoly_mem_matrix ρ c) (M.map ι)
  have e i j : ρ _ = ρ _ := ext (congrFun₂ e ⟨i, ·⟩ ⟨j, ·⟩)
  let a := (⟨_, F⟩ : S) • 1 - ι ∘ w ᵥ* W ⬝ᵥ ι ∘ m
  obtain ⟨⟨⟩, rfl⟩ := trace_eq_neg_charpoly_coeff (ρ _) ▸ neg_mem (c (a * ι h) _)
  use ⟨_, ‹_›⟩, by simp! +contextual [a, Matrix.trace, sum_mul, *, map_mul ρ, ← ι.map_mul, -map_mul,
    (algebraMap ..).map_mul, S.smul_def]
  have hsum : (∑ p, (ρ ((η * ι h * (ι ∘ w ᵥ* W) p) * ι (V (M p) - m p * V w))).trace) ∈ 𝒥 := by
    apply sum_mem
    intro p _
    refine span_induction (p := fun r _ ↦ ∀ b, (ρ (b * ι r)).trace ∈ 𝒥)
      (fun r g b ↦ ?_) ?_ ?_ ?_ (hm p) (η * ι h * (ι ∘ w ᵥ* W) p)
    · induction b using induction_on
      · convert g ‹_›
        simp [↓(u _ r).trace_mul_comm, ← he, ι, Matrix.trace]
      · rw [add_mul, map_add, trace_add]
        exact add_mem ‹_› ‹_›
      · rw [smul_mul_assoc, map_smul, trace_smul]
        exact smul_mem _ _ ‹_›
    all_goals simp +contextual [mul_add, add_mul, smul_mem, ← mul_assoc, ι.map_mul, -map_mul, *]
  convert hsum using 1
  simp [← trace_sum, ← mul_sum]; rw [trace_mul_comm, (_ : ∑ _, _ = ρ (a * ι (V w)))]
  ext; simp [(ρ η).trace_mul_comm, S.smul_def, *]; ring
  have hsingle (i : N) : (Pi.single i 1 : N → O[G]) = fun j ↦ if i = j then 1 else 0 := by
    ext j
    simp [Pi.single_apply, eq_comm]
  have hdot := (M.map ι).dotProduct_mulVec ((ι ∘ w) ᵥ* W) (fun p ↦ ι (V (Pi.single p 1)))
  rw [Matrix.vecMul_vecMul] at hdot
  simpa [mulVec, vecMul, *, V.pi_apply_eq_sum_univ w, V.pi_apply_eq_sum_univ (M _),
    Matrix.one_apply, hsingle, smul_sum, apply_ite, sum_mul, a, mul_sub,
    -Matrix.mul_apply]
    using congrArg ρ hdot

/-- The finitely supported function [γa] − y[a] + pΣ_g θ(g)[g] on G; paired with u − 1 it gives
(u(γa) − 1) − y(u(a) − 1) + pΣθ(g)(u(g) − 1). -/
noncomputable def ribetNormaliser (γ a : G) (y p : R) (θ : G →₀ ℕ) : G →₀ R :=
  .single (γ * a) 1 - .single a y + p • θ.linearCombination ℕ (.single · 1)
