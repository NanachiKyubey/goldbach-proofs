import Mathlib

/-! Compatibility shims for building this library with Lean 4.33.1 + Mathlib `0df444a` (v4.33.1).

The library was written for Lean 4.35.0 + Mathlib `56a0058`.  Each declaration below carries the
*newer* name of a core/Mathlib lemma that does not exist yet under that name in the older Mathlib,
and is proved from the older Mathlib.  Nothing here is new mathematics. -/

universe u

/-! ### Lean core: `if_pos`/`if_neg`/`dif_pos`/`dif_neg` under their newer names -/

theorem ite_eq_left {c : Prop} {h : Decidable c} (hc : c) {α : Sort u} {t e : α} :
    (ite c t e) = t := if_pos hc

theorem ite_eq_right {c : Prop} {h : Decidable c} (hnc : ¬c) {α : Sort u} {t e : α} :
    (ite c t e) = e := if_neg hnc

theorem dite_eq_left {c : Prop} {h : Decidable c} (hc : c) {α : Sort u} {t : c → α}
    {e : ¬c → α} : (dite c t e) = t hc := dif_pos hc

theorem dite_eq_right {c : Prop} {h : Decidable c} (hnc : ¬c) {α : Sort u} {t : c → α}
    {e : ¬c → α} : (dite c t e) = e hnc := dif_neg hnc

/-! ### `IsConcreteLE` (newer Mathlib moved the `SetLike` order lemmas into this namespace) -/

namespace IsConcreteLE

variable {A B : Type*} [SetLike A B]

theorem le_iff [LE A] [IsConcreteLE A B] {S T : A} : S ≤ T ↔ ∀ ⦃x : B⦄, x ∈ S → x ∈ T :=
  SetLike.le_def

theorem not_le_iff_exists [LE A] [IsConcreteLE A B] {p q : A} : ¬p ≤ q ↔ ∃ x ∈ p, x ∉ q :=
  SetLike.not_le_iff_exists

theorem lt_iff_le_and_exists [PartialOrder A] [IsConcreteLE A B] {p q : A} :
    p < q ↔ p ≤ q ∧ ∃ x ∈ q, x ∉ p :=
  SetLike.lt_iff_le_and_exists

theorem exists_of_lt [PartialOrder A] [IsConcreteLE A B] {p q : A} (h : p < q) :
    ∃ x ∈ q, x ∉ p :=
  SetLike.exists_of_lt h

end IsConcreteLE

/-! ### Matrices -/

namespace Matrix

variable {m K : Type*} [DecidableEq m] [Field K] [Fintype m]

/-- Newer name of `Matrix.linearIndependent_rows_iff_isUnit` (stated here for fields, as in the
older Mathlib; the newer Mathlib states it for Artinian rings). -/
theorem linearIndependent_row_iff_isUnit {A : Matrix m m K} :
    LinearIndependent K A.row ↔ IsUnit A := linearIndependent_rows_iff_isUnit

/-- Newer name of `Matrix.linearIndependent_cols_iff_isUnit` (stated here for fields, as in the
older Mathlib; the newer Mathlib states it for Artinian rings). -/
theorem linearIndependent_col_iff_isUnit {A : Matrix m m K} :
    LinearIndependent K A.col ↔ IsUnit A := linearIndependent_cols_iff_isUnit

end Matrix

/-! ### Torsion-free additive monoids

Newer Mathlib calls the class "`n • ·` is injective for `n ≠ 0`" `HasUniqueDiv`; in the older Mathlib
this very class is `IsAddTorsionFree`. -/

/-- Newer name of the older Mathlib's `IsAddTorsionFree` (same definition). -/
abbrev HasUniqueDiv (M : Type*) [AddMonoid M] := IsAddTorsionFree M

/-- Newer name of the older Mathlib's `IsMulTorsionFree` (same definition). -/
abbrev HasUniqueRoots (M : Type*) [Monoid M] := IsMulTorsionFree M

theorem HasUniqueDiv.of_isTorsionFree (R : Type*) (M : Type*) [Semiring R] [AddCommMonoid M]
    [Module R M] [Module.IsTorsionFree R M] [IsCancelMulZero R] [CharZero R] : HasUniqueDiv M :=
  IsAddTorsionFree.of_isTorsionFree R M

/-! ### Order and big operators -/

namespace Finset

alias prod_le_prod₀ := prod_le_prod
alias prod_le_one₀ := prod_le_one
alias one_le_prod₀ := one_le_prod
alias prod_le_prod_of_subset_of_one_le₀ := prod_le_prod_of_subset_of_one_le
alias prod_le_prod_of_subset_of_le_one₀ := prod_le_prod_of_subset_of_le_one
alias prod_lt_prod₀ := prod_lt_prod
alias prod_lt_prod_of_nonempty₀ := prod_lt_prod_of_nonempty

end Finset

namespace List

@[to_additive sum_le_length_nsmul]
alias prod_le_pow_length := prod_le_pow_card

end List

/-! ### Algebra -/

theorem multiplicity_eq_zero_of_not_dvd {α : Type*} [Monoid α] {a b : α} (h : ¬a ∣ b) :
    multiplicity a b = 0 :=
  multiplicity_eq_zero.2 h

theorem isIntegral_ratCast_iff {R K : Type*} [CommRing R] [DivisionRing K] [CharZero K]
    [Algebra R ℚ] [Algebra R K] [IsScalarTower R ℚ K] {q : ℚ} :
    IsIntegral R (q : K) ↔ IsIntegral R q :=
  isIntegral_algebraMap_iff (FaithfulSMul.algebraMap_injective ℚ K)

namespace PowerSeries

alias order_zero_of_isUnit := order_zero_of_unit

end PowerSeries

namespace MvPowerSeries

@[simp]
protected theorem inv_pow {σ k : Type*} [Field k] (φ : MvPowerSeries σ k) :
    ∀ n : ℕ, φ⁻¹ ^ n = (φ ^ n)⁻¹
  | 0 => by rw [pow_zero, pow_zero, inv_one]
  | n + 1 => by rw [pow_succ', pow_succ, MvPowerSeries.inv_pow φ n, MvPowerSeries.mul_inv_rev]

end MvPowerSeries

namespace LinearMap

@[simp] protected theorem coe_add {R S M M₂ : Type*} [Semiring R] [Semiring S] [AddCommMonoid M]
    [AddCommMonoid M₂] [Module R M] [Module S M₂] {σ₁₂ : R →+* S} (f g : M →ₛₗ[σ₁₂] M₂) :
    ⇑(f + g) = ⇑f + ⇑g := rfl

alias baseChange_eq_lTensor := baseChange_eq_ltensor

end LinearMap

/-! ### `WithZero.exp`: newer Mathlib simp-normalises `(exp a)⁻¹` to `exp (-a)` (lemma `inv_exp`),
the older one goes the other way (`exp_neg`).  As in `Lib.General.LinearAlgebra.Base`, naming a
lemma in `attribute [simp ←, simp]` erases it from the simp set for every importer. -/

set_option warning.simp.varHead false in
attribute [simp ←, simp] WithZero.exp_neg

namespace WithZero

@[simp] lemma inv_exp {G : Type*} [AddGroup G] (a : G) : (exp a)⁻¹ = exp (-a) := rfl

section

variable {G : Type*} [Preorder G] [AddMonoid G] {a : G}

@[simp] lemma exp_le_one_iff : exp a ≤ 1 ↔ a ≤ 0 := by rw [← exp_zero (M := G), exp_le_exp]

@[simp] lemma exp_lt_one_iff : exp a < 1 ↔ a < 0 := by rw [← exp_zero (M := G), exp_lt_exp]

@[simp] lemma one_le_exp_iff : 1 ≤ exp a ↔ 0 ≤ a := by rw [← exp_zero (M := G), exp_le_exp]

@[simp] lemma one_lt_exp_iff : 1 < exp a ↔ 0 < a := by rw [← exp_zero (M := G), exp_lt_exp]

end

end WithZero

/-! ### Category theory -/

namespace CategoryTheory.Limits

alias Pi.lift_comp_π := Pi.lift_π
alias Pi.lift_comp_π_assoc := Pi.lift_π_assoc
alias Pi.lift_comp_π_apply := Pi.lift_π_apply

end CategoryTheory.Limits

namespace CategoryTheory.Functor.Elements

universe w' v' u'

variable {C : Type u'} [Category.{v'} C] {F : C ⥤ Type w'}

/-- Newer name and argument list (implicit endpoints) of `CategoryOfElements.homMk`. -/
abbrev homMk {x y : F.Elements} (f : x.1 ⟶ y.1) (hf : F.map f x.2 = y.2 := by cat_disch) :
    x ⟶ y := CategoryOfElements.homMk x y f hf

end CategoryTheory.Functor.Elements

/-! ### Topological groups -/

@[to_additive]
theorem Subgroup.isClosed_of_discreteTopology {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] {H : Subgroup G} [DiscreteTopology H] :
    IsClosed (H : Set G) :=
  Subgroup.isClosed_of_discrete

@[to_additive]
alias Subgroup.tendsto_coe_cofinite_of_isDiscrete := Subgroup.tendsto_coe_cofinite_of_discrete

@[to_additive]
alias MonoidHom.tendsto_coe_cofinite_of_isDiscrete := MonoidHom.tendsto_coe_cofinite_of_discrete

/-! ### Tensor products -/

namespace TensorProduct

open scoped TensorProduct

/-- Newer induction principle for tensor products (no separate `zero` case); in the newer Mathlib
this is the default eliminator. -/
@[elab_as_elim, induction_eliminator]
protected theorem inductionOn {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] {motive : M ⊗[R] N → Prop} (z : M ⊗[R] N)
    (tmul : ∀ x y, motive <| x ⊗ₜ[R] y)
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.induction_on z (by simpa using tmul 0 0) tmul add

end TensorProduct

/-! ### Miscellaneous newer names -/

namespace HasEnoughRootsOfUnity

alias exists_isPrimitiveRoot := exists_primitiveRoot

end HasEnoughRootsOfUnity

namespace Set

variable {α : Type*} {s t : Set α}

/-- Newer name of the older Mathlib's `Equiv.setCongr`: equal sets are equivalent as types. -/
@[simps! apply symm_apply]
def equivOfEq (h : s = t) : s ≃ t := Equiv.setCongr h

end Set

namespace DoubleCoset

variable {G : Type*} [Group G]

@[simp]
lemma mk_mem_mul {H K : Subgroup G} (a : H) (g : G) : mk H K (a * g) = mk H K g := by
  rw [eq]
  exact ⟨_, H.inv_mem a.prop, 1, K.one_mem, by simp⟩

@[simp]
lemma mk_mul_mem {H K : Subgroup G} (b : K) (g : G) : mk H K (g * b) = mk H K g := by
  rw [eq]
  exact ⟨1, H.one_mem, _, K.inv_mem b.prop, by simp⟩

end DoubleCoset
