import Goldbach.DoubleSieve5TypeI2ShellMasks
import Goldbach.DoubleSieve5TypeI2ShellCharacters
import Goldbach.DoubleSieve5LocalFourierAuxSide

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset MeasureTheory DS5Plan DoubleSieve5Poisson DoubleSieve5LocalFourier
open scoped Classical

noncomputable section

/-- Product-constrained atoms for a single prescribed mask. -/
def boxAtoms (X : ℕ) (b : TwoSmoothBox) (d v : DivisorTriple) : Finset (ℕ × ℕ × ℕ) :=
  ((maskedAtoms X d.1 v.1 b.short b.nCut) ×ˢ
    ((maskedAtoms X d.2.1 v.2.1 b.left b.vCut) ×ˢ
      (maskedAtoms X d.2.2 v.2.2 b.right b.wCut))).filter fun j =>
        ((tripleProduct j : ℕ) : ℝ) ∈ b.productCut ∧ tripleProduct j ≤ Y X

def atomWeight (b : TwoSmoothBox) (j : ℕ × ℕ × ℕ) : ℂ :=
  b.c j.1 * smooth b.leftLog j.2.1 * smooth b.rightLog j.2.2

theorem maskedBox_eq_atoms (X : ℕ) (b : TwoSmoothBox) (d v : DivisorTriple) (α : ℝ) :
    maskedBox X b d v α = ∑ j ∈ boxAtoms X b d v, atomWeight b j * e ((tripleProduct j : ℕ) * α) := by
  unfold boxAtoms maskedBox boxSumWith
  rw [Finset.sum_filter, Finset.sum_product]
  simp_rw [Finset.sum_product, maskedAtoms, Finset.sum_filter]
  have hpush (S : Finset ℕ) (p : Prop) [Decidable p] (f : ℕ → ℂ) :
      (if p then ∑ i ∈ S, f i else 0) = ∑ i ∈ S, if p then f i else 0 := by
    by_cases h : p <;> simp [h]
  simp_rw [hpush]
  refine sum_congr rfl fun n _ => sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
  simp only [← ite_and]
  simp only [tripleProduct, atomWeight, Nat.cast_mul, Prod.fst, Prod.snd]
  split_ifs <;> tauto

def dividedProduct (d j : ℕ × ℕ × ℕ) : ℕ :=
  (j.1 / d.1) * (j.2.1 / d.2.1) * (j.2.2 / d.2.2)

def dividedUnit (h : ℕ) (d j : ℕ × ℕ × ℕ) : (ZMod h)ˣ :=
  if hh : (dividedProduct d j).Coprime h
  then ZMod.unitOfCoprime (dividedProduct d j) hh else 1

private theorem mem_atoms_divisors {X : ℕ} {b : TwoSmoothBox} {d v j : DivisorTriple}
    (hj : j ∈ boxAtoms X b d v) :
    (d.1 ∣ j.1 ∧ d.2.1 ∣ j.2.1 ∧ d.2.2 ∣ j.2.2) ∧
    ((j.1 / d.1).Coprime v.1 ∧ (j.2.1 / d.2.1).Coprime v.2.1 ∧
      (j.2.2 / d.2.2).Coprime v.2.2) := by
  obtain ⟨h₀, h₁, h₂⟩ := by
    simpa only [boxAtoms, mem_filter, mem_product] using
      (show j ∈ ((maskedAtoms X d.1 v.1 b.short b.nCut) ×ˢ
        ((maskedAtoms X d.2.1 v.2.1 b.left b.vCut) ×ˢ
          (maskedAtoms X d.2.2 v.2.2 b.right b.wCut))) from (mem_filter.mp hj).1)
  have hn := (mem_filter.mp h₀).2.2
  have hu := (mem_filter.mp h₁).2.2
  have hw := (mem_filter.mp h₂).2.2
  exact ⟨⟨hn.1, hu.1, hw.1⟩, hn.2, hu.2, hw.2⟩

private theorem chart_reduced_phase {q h D : ℕ} [NeZero q] [NeZero h]
    (hh : h = q / q.gcd D) (hhq : h ∣ q) (a : (ZMod q)ˣ) (n : ℕ) :
    e (((D * n : ℕ) : ℝ) * (((a : ZMod q).val : ℝ) / q)) =
      ZMod.stdAddChar (((D / q.gcd D : ℕ) : ZMod h) * ((ZMod.unitsMap hhq a : (ZMod h)ˣ) : ZMod h) * (n : ZMod h)) := by
  let g := q.gcd D
  let u := (a : ZMod q).val
  have hq : g * h = q := by rw [hh]; exact Nat.mul_div_cancel_left' (Nat.gcd_dvd_left q D)
  have hD : g * (D / g) = D := Nat.mul_div_cancel_left' (Nat.gcd_dvd_right q D)
  have hu : ((ZMod.unitsMap hhq a : (ZMod h)ˣ) : ZMod h) = (u : ZMod h) := by
    change (ZMod.castHom hhq (ZMod h)) (a : ZMod q) = _
    conv_lhs => rw [← ZMod.natCast_zmod_val (a : ZMod q), map_natCast]
  rw [hu]
  have he :
      ZMod.stdAddChar (((D / g : ℕ) : ZMod h) * (u : ZMod h) * (n : ZMod h)) =
        e ((((D / g) * n : ℕ) : ℝ) * ((u : ℝ) / h)) := by
    rw [show ((D / g : ℕ) : ZMod h) * (u : ZMod h) * (n : ZMod h) =
      (u : ZMod h) * (((D / g) * n : ℕ) : ZMod h) by push_cast; ring]
    exact stdAddChar_mul_natCast h u _
  rw [he]
  congr 1
  have hqR : (q : ℝ) = (g : ℝ) * h := by exact_mod_cast hq.symm
  have hDR : (D : ℝ) = (g : ℝ) * (D / g : ℕ) := by exact_mod_cast hD.symm
  have hg : (g : ℝ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_left D (NeZero.pos q)).ne'
  have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne h
  push_cast
  rw [hqR, hDR]
  field_simp [hg, hh']
  rfl

/-- A masked box whose residual products are units at the reduced modulus has
the Haar-averaged character representation used by the projected local bound. -/
theorem maskedBox_chart_reduced {q h : ℕ} [NeZero q] [NeZero h]
    (X : ℕ) (b : TwoSmoothBox) (d v : DivisorTriple) (hh : h = q / q.gcd (tripleProduct d))
    (hhq : h ∣ q) (hv : h ∣ v.1 ∧ h ∣ v.2.1 ∧ h ∣ v.2.2) (β : ℝ) (a : (ZMod q)ˣ) :
    chart (maskedBox X b d v) β a =
      ∑ j ∈ boxAtoms X b d v, (atomWeight b j * e (β * (tripleProduct j : ℕ))) *
        ZMod.stdAddChar ((((tripleProduct d / q.gcd (tripleProduct d) : ℕ) : ZMod h)) *
          ((ZMod.unitsMap hhq a : (ZMod h)ˣ) : ZMod h) * (dividedUnit h d j : ZMod h)) := by
  rw [chart, maskedBox_eq_atoms]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨⟨h₀, h₁, h₂⟩, hn, hu, hw⟩ := mem_atoms_divisors hj
  have hc : (dividedProduct d j).Coprime h :=
    (((hn.coprime_dvd_right hv.1).mul_left (hu.coprime_dvd_right hv.2.1)).mul_left
      (hw.coprime_dvd_right hv.2.2))
  have hp : tripleProduct j = tripleProduct d * dividedProduct d j := calc
    _ = (d.1 * (j.1 / d.1)) * (d.2.1 * (j.2.1 / d.2.1)) * (d.2.2 * (j.2.2 / d.2.2)) := by
      rw [Nat.mul_div_cancel_left' h₀, Nat.mul_div_cancel_left' h₁, Nat.mul_div_cancel_left' h₂]
      rfl
    _ = _ := by dsimp [tripleProduct, dividedProduct]; ring
  simp only [dividedUnit, dif_pos hc, ZMod.coe_unitOfCoprime]
  have he := chart_reduced_phase hh hhq a (dividedProduct d j)
  rw [← hp] at he
  rw [mul_add, ModelMajor.e_add, he, mul_comm β]
  ring

/-- Local nonprincipal estimates of the size M give the original full-unit integrated
square bound, also when the reduced modulus is one. -/
theorem maskedBox_projected_arc_le {q h : ℕ} [NeZero q] [NeZero h]
    (X : ℕ) (b : TwoSmoothBox) (d v : DivisorTriple) (hh : h = q / q.gcd (tripleProduct d))
    (hhq : h ∣ q) (hv : h ∣ v.1 ∧ h ∣ v.2.1 ∧ h ∣ v.2.2) (M : ℝ) (hM : 0 ≤ M)
    (htwist : ∀ χ : DirichletCharacter ℂ h, χ ≠ 1 →
      (∫ β in Set.Icc (-deltaQ X q) (deltaQ X q),
        ‖∑ j ∈ boxAtoms X b d v, (atomWeight b j * e (β * (tripleProduct j : ℕ))) *
          χ (dividedUnit h d j : ZMod h)‖ ^ 2) ≤ M) :
    (∫ β in Set.Icc (-deltaQ X q) (deltaQ X q),
      ∑ a : (ZMod q)ˣ, ‖project (chart (maskedBox X b d v) β) a‖ ^ 2) ≤ (q : ℝ) * M := by
  let F (z : ZMod h) :=
    ZMod.stdAddChar ((((tripleProduct d / q.gcd (tripleProduct d) : ℕ) : ZMod h)) * z)
  have hc (i : ℕ × ℕ × ℕ) :
      Continuous (fun β : ℝ => atomWeight b i * e (β * (tripleProduct i : ℕ))) := by
    unfold e
    fun_prop
  have hF (a : (ZMod h)ˣ) : ‖F a‖ ≤ 1 := (norm_stdAddChar _ _).le
  have he (β : ℝ) :
      chart (maskedBox X b d v) β = fun a =>
        ∑ j ∈ boxAtoms X b d v, (atomWeight b j * e (β * (tripleProduct j : ℕ))) *
          F ((ZMod.unitsMap hhq a : (ZMod h)ˣ) * (dividedUnit h d j : ZMod h)) := by
    funext a
    rw [maskedBox_chart_reduced X b d v hh hhq hv]
    refine sum_congr rfl fun _ _ => ?_
    simp only [F, mul_assoc]
  simp_rw [he]
  refine (projected_character_arc_le hhq (boxAtoms X b d v) (dividedUnit h d)
    (fun i β => atomWeight b i * e (β * (tripleProduct i : ℕ))) F
    (deltaQ X q) M hM (fun i _ => hc i) hF htwist).trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le q)) hM

end

end Goldbach.DoubleSieve5TypeI2Shell
