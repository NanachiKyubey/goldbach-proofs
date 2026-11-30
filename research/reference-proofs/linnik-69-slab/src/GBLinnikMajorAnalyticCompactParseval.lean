import GBLinnikMajorAnalyticCompactGauss
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

open Finset Complex Classical
open scoped ComplexConjugate
namespace GBLinnikMajorAnalyticCompactParseval
set_option maxHeartbeats 1000000

lemma matrix_parseval {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : κ → ι → ℂ) (x : ι → ℂ) (C : ℝ)
    (hw : ∀ i j, (∑ k, w k i*conj (w k j)) = if i=j then (C:ℂ) else 0) :
    (∑ k, ‖∑ i, w k i*x i‖^2) = C*∑ i, ‖x i‖^2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  calc
    _ = ∑ j, x i*conj (x j)*(∑ k, w k i*conj (w k j)) := by
      apply sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    _ = _ := by
      simp_rw [hw]
      rw [sum_eq_single i]
      · simp; ring
      · intro j _ h
        simp [show i≠j from Ne.symm h]
      · simp

lemma zmod_orthog (q : ℕ) [NeZero q] (u v : ZMod q) :
    (∑ a : ZMod q, ZMod.stdAddChar (a*u)*conj (ZMod.stdAddChar (a*v))) =
      if u=v then (q:ℂ) else 0 := by
  classical
  have he (a : ZMod q) :
      ZMod.stdAddChar (a*u)*conj (ZMod.stdAddChar (a*v)) =
      ZMod.stdAddChar (a*(u-v)) := by
    have hz : ‖ZMod.stdAddChar (a*v)‖=1 := by
      rw [ZMod.stdAddChar_apply, Circle.norm_coe]
    rw [← Complex.inv_eq_conj hz,← AddChar.map_neg_eq_inv,← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [he]
  by_cases huv : u=v
  · rw [if_pos huv,huv,sub_self]
    simp
  · rw [if_neg huv]
    have hNE := ZMod.isPrimitive_stdAddChar q (sub_ne_zero.mpr huv)
    have he := AddChar.sum_eq_zero_iff_ne_zero.mpr (show (ZMod.stdAddChar.mulShift (u-v)) ≠ 0 from hNE)
    simpa only [AddChar.mulShift_apply,mul_comm] using he

lemma unit_char_orthog (q : ℕ) [NeZero q] (u v : (ZMod q)ˣ) :
    (∑ χ : DirichletCharacter ℂ q, χ ((u:ZMod q)⁻¹)*conj (χ ((v:ZMod q)⁻¹))) =
    if u=v then (q.totient:ℂ) else 0 := by
  classical
  have hc (χ : DirichletCharacter ℂ q) :
      conj (χ ((v:ZMod q)⁻¹)) = χ ↑v := by
    have hn : ‖χ (↑(v⁻¹) : ZMod q)‖=1 :=
      Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity v⁻¹)
    rw [ZMod.inv_coe_unit]
    rw [← Complex.inv_eq_conj hn]
    have h0 : χ (↑(v⁻¹) : ZMod q) ≠ 0 := by intro h; rw [h,norm_zero] at hn; norm_num at hn
    have h1 : χ (↑(v⁻¹) : ZMod q)*χ (v:ZMod q)=1 := by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel,Units.val_one,map_one]
    calc
      _ = (χ (↑(v⁻¹) : ZMod q))⁻¹*(χ (↑(v⁻¹) : ZMod q)*χ (v:ZMod q)) := by rw [h1,mul_one]
      _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ h0,one_mul]
  simp_rw [hc]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit]
  simp only [Units.val_inj]

lemma unit_row_orthog (q : ℕ) [NeZero q] (χ ψ : DirichletCharacter ℂ q) :
    (∑ u : (ZMod q)ˣ, χ ((u:ZMod q)⁻¹)*conj (ψ ((u:ZMod q)⁻¹))) =
      if χ=ψ then (q.totient:ℂ) else 0 := by
  classical
  let t := χ⁻¹*ψ
  have hg (u : (ZMod q)ˣ) :
      χ ((u:ZMod q)⁻¹)*conj (ψ ((u:ZMod q)⁻¹)) = t (u:ZMod q) := by
    have hmap (α : DirichletCharacter ℂ q) :
        α ((u:ZMod q)⁻¹) = (α (u:ZMod q))⁻¹ := by
      rw [ZMod.inv_coe_unit]
      symm
      have hn : ‖α (u:ZMod q)‖=1 :=
        Complex.norm_eq_one_of_mem_rootsOfUnity (α.apply_mem_rootsOfUnity u)
      have h0 : α (u:ZMod q) ≠ 0 := by intro h; rw [h,norm_zero] at hn; norm_num at hn
      have h1 : α (u:ZMod q)*α (↑(u⁻¹) : ZMod q)=1 := by
        rw [← map_mul, ← Units.val_mul, mul_inv_cancel,Units.val_one,map_one]
      calc
        _ = (α (u:ZMod q))⁻¹*(α (u:ZMod q)*α (↑(u⁻¹) : ZMod q)) := by rw [h1,mul_one]
        _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ h0,one_mul]
    have hn : ‖ψ (u:ZMod q)‖=1 :=
      Complex.norm_eq_one_of_mem_rootsOfUnity (ψ.apply_mem_rootsOfUnity u)
    rw [hmap χ, hmap ψ, Complex.inv_eq_conj hn]
    rw [Complex.conj_conj]
    unfold t
    rw [MulChar.mul_apply,MulChar.inv_apply_eq_inv']
  simp_rw [hg]
  by_cases h : χ=ψ
  · rw [if_pos h]
    have ht : t=1 := by simp [t,h]
    rw [ht]
    simp only [MulChar.one_apply_coe, sum_const, card_univ, nsmul_eq_mul, mul_one, ZMod.card_units_eq_totient]
  · rw [if_neg h]
    have ht : t≠1 := by
      intro h'
      exact h (inv_mul_eq_one.mp h')
    obtain ⟨b,hb⟩ := MulChar.ne_one_iff.mp ht
    apply eq_zero_of_mul_eq_self_left hb
    simpa only [Finset.mul_sum, ← map_mul, ← Units.val_mul] using (Group.mulLeft_bijective b).sum_comp (fun v : (ZMod q)ˣ => t ↑v)

open GBLinnikMajorAnalyticCompactGauss

lemma packet_phase {q : ℕ} [NeZero q] (a : ℕ) (u : ZMod q) :
    phase q a u = ZMod.stdAddChar ((a:ZMod q)*u) := by
  have h : (a:ZMod q)*u=((a*u.val : ℕ):ZMod q) := by
    rw [Nat.cast_mul,ZMod.natCast_zmod_val]
  rw [h, ← Int.cast_natCast, ZMod.stdAddChar_coe]
  unfold phase GBLinnikFourier.wave
  push_cast
  congr 1
  ring

noncomputable def gaussMatrix {q : ℕ} [NeZero q] (a : ZMod q) (χ : DirichletCharacter ℂ q) : ℂ :=
    gauss (fun u => ZMod.stdAddChar (a*u)) χ

/-- Full numerator Parseval, stronger than the required reduced-numerator
upper bound by nonnegativity. Includes both primitive and induced characters. -/
theorem gauss_parseval (q : ℕ) [NeZero q] (x : DirichletCharacter ℂ q → ℂ) :
    (∑ a : ZMod q, ‖∑ χ, gaussMatrix a χ*x χ‖^2) =
      (q:ℝ)*(q.totient:ℝ)*∑ χ, ‖x χ‖^2 := by
  let g (u : (ZMod q)ˣ) := ∑ χ : DirichletCharacter ℂ q, χ ((u:ZMod q)⁻¹)*x χ
  have hf (a : ZMod q) :
      (∑ χ, gaussMatrix a χ*x χ) = ∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a*(u:ZMod q))*g u := by
    unfold gaussMatrix gauss g
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro χ _
    ring
  simp_rw [hf]
  have h1 := matrix_parseval (fun (a : ZMod q) (u : (ZMod q)ˣ) => ZMod.stdAddChar (a*(u:ZMod q)))
    g (q:ℝ) (by intro u v; simpa only [Complex.ofReal_natCast, Units.val_inj] using zmod_orthog q u.val v.val)
  rw [h1]
  have h2 := matrix_parseval (fun (u : (ZMod q)ˣ) (χ : DirichletCharacter ℂ q) => χ ((u:ZMod q)⁻¹))
    x (q.totient:ℝ) (by intro χ ψ; simpa only [Complex.ofReal_natCast] using unit_row_orthog q χ ψ)
  change (q:ℝ)*(∑ u, ‖g u‖^2) = _
  rw [show (∑ u, ‖g u‖^2) = _ from h2]
  ring

end GBLinnikMajorAnalyticCompactParseval
#print axioms GBLinnikMajorAnalyticCompactParseval.gauss_parseval


