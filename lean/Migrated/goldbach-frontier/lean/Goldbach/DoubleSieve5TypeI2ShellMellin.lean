import Goldbach.DoubleSieve5TypeI2ShellProjected
import Goldbach.DoubleSieve5TypeI2ShellLocal
import Goldbach.DoubleSieve5LocalFourierAuxMellin

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset MeasureTheory DS5Plan DoubleSieve5LocalFourier
open scoped Classical

noncomputable section

/-- The product indices before imposing the joint interval. -/
def uncutAtoms (X : ℕ) (b : TwoSmoothBox) (d v : DivisorTriple) : Finset (ℕ × ℕ × ℕ) :=
  (maskedAtoms X d.1 v.1 b.short b.nCut) ×ˢ
    ((maskedAtoms X d.2.1 v.2.1 b.left b.vCut) ×ˢ
      (maskedAtoms X d.2.2 v.2.2 b.right b.wCut))

def productSupport (X : ℕ) (b : TwoSmoothBox) (d v : DivisorTriple) : Finset ℕ :=
  (uncutAtoms X b d v).image tripleProduct

def twistedCoefficient (X : ℕ) (b : TwoSmoothBox) (d v : DivisorTriple)
    {h : ℕ} (χ : DirichletCharacter ℂ h) (n : ℕ) : ℂ :=
  ∑ j ∈ (uncutAtoms X b d v).filter (fun j => tripleProduct j = n),
    atomWeight b j * χ (dividedUnit h d j : ZMod h)

theorem productSupport_pos {X : ℕ} {b : TwoSmoothBox} {d v : DivisorTriple} {n : ℕ}
    (hn : n ∈ productSupport X b d v) : 0 < n := by
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hn
  obtain ⟨h₀, h₁, h₂⟩ := by simpa only [uncutAtoms, mem_product] using hj
  have hpos {D : ℝ} {d' v' u : ℕ} {s : Set ℝ} (hu : u ∈ maskedAtoms X d' v' D s) : 0 < u :=
    (mem_Icc.mp (mem_filter.mp (mem_filter.mp hu).1).1).1
  exact Nat.mul_pos (Nat.mul_pos (hpos h₀) (hpos h₁)) (hpos h₂)

theorem twisted_box_polynomial {X : ℕ} {b : TwoSmoothBox} (d v : DivisorTriple)
    {l r : ℝ} (hcut : b.productCut = Set.Ioc l r) (hr : r ≤ 2 * x X)
    {h : ℕ} (χ : DirichletCharacter ℂ h) (β : ℝ) :
    (∑ j ∈ boxAtoms X b d v, (atomWeight b j * e (β * (tripleProduct j : ℕ))) *
      χ (dividedUnit h d j : ZMod h)) =
      ∑ n ∈ (productSupport X b d v).filter (fun n : ℕ => (n : ℝ) ∈ Set.Ioc l r),
        twistedCoefficient X b d v χ n * e (β * n) := by
  let U := uncutAtoms X b d v
  let A := boxAtoms X b d v
  let I := (productSupport X b d v).filter (fun n : ℕ => (n : ℝ) ∈ Set.Ioc l r)
  have ha (j : ℕ × ℕ × ℕ) :
      j ∈ A ↔ j ∈ U ∧ ((tripleProduct j : ℕ) : ℝ) ∈ Set.Ioc l r := by
    change j ∈ U.filter (fun j => ((tripleProduct j : ℕ) : ℝ) ∈ b.productCut ∧
      tripleProduct j ≤ Y X) ↔ _
    rw [mem_filter, hcut]
    constructor
    · exact fun hh => ⟨hh.1, hh.2.1⟩
    · intro hh
      have hb := hh.2.2.trans hr
      exact ⟨hh.1, hh.2, by unfold x at hb; exact_mod_cast hb⟩
  have hmaps (j : ℕ × ℕ × ℕ) (hj : j ∈ A) : tripleProduct j ∈ I := by
    obtain ⟨hu, hi⟩ := (ha j).mp hj
    exact mem_filter.mpr ⟨mem_image.mpr ⟨j, hu, rfl⟩, hi⟩
  change (∑ j ∈ A, _) = ∑ n ∈ I, _
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun n hn => ?_
  have hI := (mem_filter.mp hn).2
  have heq : A.filter (fun j => tripleProduct j = n) = U.filter (fun j => tripleProduct j = n) := by
    ext j
    rw [mem_filter, mem_filter, ha]
    exact ⟨fun hh => ⟨hh.1.1, hh.2⟩, fun hh => ⟨⟨hh.1, hh.2 ▸ hI⟩, hh.2⟩⟩
  rw [heq, twistedCoefficient, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [(mem_filter.mp hj).2]
  ring

/-- From Mellin control on the uncut character product to the full projected
arc estimate, with the physical product cutoff imposed inside the transform. -/
theorem maskedBox_projected_of_mellin (A ε : ℝ) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X q h : ℕ) [NeZero q] [NeZero h] (b : TwoSmoothBox) (d v : DivisorTriple)
        (l r V : ℝ), 32 ≤ X → h = q / q.gcd (tripleProduct d) → h ∣ q →
        (h ∣ v.1 ∧ h ∣ v.2.1 ∧ h ∣ v.2.2) →
        b.productCut = Set.Ioc l r → x X / 8 ≤ l → r ≤ 2 * x X → l ≤ r →
        x X ^ (-A) ≤ V → 0 < deltaQ X q → deltaQ X q ≤ 1 →
        (∀ χ : DirichletCharacter ℂ h, χ ≠ 1 →
          (∑ n ∈ productSupport X b d v, ‖twistedCoefficient X b d v χ n‖) ≤ x X ^ A ∧
          ∀ t : ℝ, |t| ≤ x X ^ (4 : ℕ) →
            ‖∑ n ∈ productSupport X b d v, twistedCoefficient X b d v χ n *
              mellin ((n : ℝ) / x X) t‖ ≤ V) →
        (∫ β in Set.Icc (-deltaQ X q) (deltaQ X q),
          ∑ a : (ZMod q)ˣ, ‖project (chart (maskedBox X b d v) β) a‖ ^ 2) ≤
          C * q * V ^ 2 * x X ^ ε * deltaQ X q := by
  obtain ⟨C, hC, he⟩ := finite_joint_local_fourier A ε hA hε
  refine ⟨C, hC, fun X q h _ _ b d v l r V hX hrq hhq hv hcut hl hr hlr hV hΔ hΔ' hM => ?_⟩
  let M := C * V ^ 2 * x X ^ ε * deltaQ X q
  have hx : 0 ≤ x X := by unfold x; positivity
  have hM₀ : 0 ≤ M := by dsimp [M]; positivity
  have h := maskedBox_projected_arc_le X b d v hrq hhq hv M hM₀
  refine h ?_ |>.trans_eq (by dsimp [M]; ring)
  intro χ hχ
  simp_rw [twisted_box_polynomial d v hcut hr χ]
  obtain ⟨hvar, hm⟩ := hM χ hχ
  exact he X (productSupport X b d v) (twistedCoefficient X b d v χ) l r V
    (deltaQ X q) hX (fun _ hn => productSupport_pos hn) hl hr hlr hvar hV hΔ hΔ' hm

private theorem uncut_mellin_atoms (X : ℕ) (b : TwoSmoothBox) (d v : DivisorTriple)
    {h : ℕ} (χ : DirichletCharacter ℂ h) (t : ℝ) :
    (∑ n ∈ productSupport X b d v, twistedCoefficient X b d v χ n *
      DS5Plan.mellin ((n : ℝ) / x X) t) =
    ∑ j ∈ uncutAtoms X b d v, (atomWeight b j * χ (dividedUnit h d j : ZMod h)) *
      DS5Plan.mellin ((tripleProduct j : ℕ) / x X) t := by
  simp only [twistedCoefficient, sum_mul]
  rw [← sum_fiberwise_of_maps_to (t := productSupport X b d v)
    (g := tripleProduct) (fun j hj => mem_image.mpr ⟨j, hj, rfl⟩)]
  refine sum_congr rfl fun n _ => sum_congr rfl fun j hj => ?_
  rw [(mem_filter.mp hj).2]

/-- Factor the uncut atomic Mellin transform into its three original-unit twists. -/
theorem uncut_mellin_factor (X : ℕ) (b : TwoSmoothBox) (d v : DivisorTriple)
    {h : ℕ} (χ : DirichletCharacter ℂ h) (t : ℝ) (hX : 0 < x X)
    (hshort : 0 < b.short) (hleft : 0 < b.left) (hright : 0 < b.right)
    (hv : h ∣ v.1 ∧ h ∣ v.2.1 ∧ h ∣ v.2.2) :
    (∑ n ∈ productSupport X b d v, twistedCoefficient X b d v χ n *
      DS5Plan.mellin ((n : ℝ) / x X) t) =
      DS5Plan.mellin (b.short * b.left * b.right / x X) t *
      (∑ n ∈ maskedAtoms X d.1 v.1 b.short b.nCut,
        b.c n * χ ((n / d.1 : ℕ) : ZMod h) * DS5Plan.mellin ((n : ℝ) / b.short) t) *
      (∑ u ∈ maskedAtoms X d.2.1 v.2.1 b.left b.vCut,
        smooth b.leftLog u * χ ((u / d.2.1 : ℕ) : ZMod h) * DS5Plan.mellin ((u : ℝ) / b.left) t) *
      (∑ w ∈ maskedAtoms X d.2.2 v.2.2 b.right b.wCut,
        smooth b.rightLog w * χ ((w / d.2.2 : ℕ) : ZMod h) * DS5Plan.mellin ((w : ℝ) / b.right) t) := by
  rw [uncut_mellin_atoms]
  simp only [uncutAtoms, sum_product]
  have hdist (S U W : Finset ℕ) (f g k : ℕ → ℂ) (z : ℂ) :
      z * (∑ i ∈ S, f i) * (∑ j ∈ U, g j) * (∑ l ∈ W, k l) =
        ∑ i ∈ S, ∑ j ∈ U, ∑ l ∈ W, z * f i * g j * k l := by
    simp only [mul_assoc]
    rw [sum_mul, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul, mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [mul_sum]
  rw [hdist]
  refine sum_congr rfl fun n hn => sum_congr rfl fun u hu => sum_congr rfl fun w hw => ?_
  have hn' := (mem_filter.mp hn).2.2.2
  have hu' := (mem_filter.mp hu).2.2.2
  have hw' := (mem_filter.mp hw).2.2.2
  have hcop : (dividedProduct d (n, u, w)).Coprime h :=
    ((hn'.coprime_dvd_right hv.1).mul_left (hu'.coprime_dvd_right hv.2.1)).mul_left
      (hw'.coprime_dvd_right hv.2.2)
  have hp {D : ℝ} {d' v' j : ℕ} {s : Set ℝ} (hj : j ∈ maskedAtoms X d' v' D s) : 0 < (j : ℝ) :=
    Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp (mem_filter.mp hj).1).1).1
  have hf : ((tripleProduct (n, u, w) : ℕ) : ℝ) / x X =
      b.short * b.left * b.right / x X * ((n : ℝ) / b.short) *
        ((u : ℝ) / b.left) * ((w : ℝ) / b.right) := by
    simp only [tripleProduct, Nat.cast_mul]
    field_simp
  have he :
      DS5Plan.mellin (((tripleProduct (n, u, w) : ℕ) : ℝ) / x X) t =
        DS5Plan.mellin (b.short * b.left * b.right / x X) t *
        DS5Plan.mellin ((n : ℝ) / b.short) t *
        DS5Plan.mellin ((u : ℝ) / b.left) t * DS5Plan.mellin ((w : ℝ) / b.right) t := by
    have hn₀ := hp hn
    have hu₀ := hp hu
    have hw₀ := hp hw
    rw [hf, mellin_mul_pos (by positivity) (div_pos (hp hw) hright),
      mellin_mul_pos (by positivity) (div_pos (hp hu) hleft),
      mellin_mul_pos (by positivity) (div_pos (hp hn) hshort)]
  have hU : (dividedUnit h d (n, u, w) : ZMod h) = (dividedProduct d (n, u, w) : ZMod h) := by
    rw [dividedUnit, dif_pos hcop, ZMod.coe_unitOfCoprime]
  rw [hU, he]
  simp only [dividedProduct, atomWeight, Nat.cast_mul, map_mul]
  ring

end

end Goldbach.DoubleSieve5TypeI2Shell
