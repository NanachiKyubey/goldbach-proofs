import Conjectures.Goldbach.ArcMajorFloor
import Conjectures.Goldbach.B13BilateralVaughanReduction
import Conjectures.Goldbach.Type2MovingDiagonalMoment
import Mathlib

section Type2PacketReductionMoving

section
/-! Integrated energy on the complete denominator grid. The bound does not
depend on the number of Fourier coefficients in the packet. -/

open Finset MeasureTheory
open scoped Interval

namespace GoldbachType2PeriodicArcEnergy

noncomputable section

def grid (q : ℕ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ a ∈ range q, g (t + (a : ℝ) / q)

theorem continuous_grid (q : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (grid q g) := by
  unfold grid
  exact continuous_finsetSum _ fun _ _ => hg.comp (continuous_id.add continuous_const)

theorem grid_period (q : ℕ) (hq : 0 < q) {g : ℝ → ℝ}
    (hg : Function.Periodic g 1) : Function.Periodic (grid q g) (1 / (q : ℝ)) := by
  intro t
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  change (∑ a ∈ range (m + 1), g (t + 1 / ((m + 1 : ℕ) : ℝ) + a / ((m + 1 : ℕ) : ℝ))) =
    ∑ a ∈ range (m + 1), g (t + a / ((m + 1 : ℕ) : ℝ))
  let Q : ℝ := ((m + 1 : ℕ) : ℝ)
  change (∑ a ∈ range (m + 1), g (t + 1 / Q + a / Q)) =
    ∑ a ∈ range (m + 1), g (t + a / Q)
  have shift (a : ℕ) : t + 1 / Q + (a : ℝ) / Q = t + ((a + 1 : ℕ) : ℝ) / Q := by
    push_cast
    rw [add_div]
    ring
  simp_rw [shift]
  rw [sum_range_succ, sum_range_succ']
  have hQ : Q ≠ 0 := by dsimp [Q]; positivity
  rw [show ((m + 1 : ℕ) : ℝ) / Q = 1 by exact div_self hQ, hg t]
  simp

theorem grid_period_mass (q : ℕ) (hq : 0 < q) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ t in (0 : ℝ)..(1 / (q : ℝ)), grid q g t) = ∫ t in (0 : ℝ)..1, g t := by
  unfold grid
  have hint (a : ℕ) : IntervalIntegrable (fun t : ℝ => g (t + (a : ℝ)/q)) volume 0 (1/q) :=
    (hg.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum (fun a _ => hint a)]
  have step (a : ℕ) :
      (∫ t in (0 : ℝ)..(1 / (q : ℝ)), g (t + (a : ℝ) / q)) =
        ∫ t in ((a : ℝ) / q)..(((a + 1 : ℕ) : ℝ) / q), g t := by
    rw [intervalIntegral.integral_comp_add_right, zero_add]
    congr 1
    push_cast
    rw [add_div, add_comm]
  simp_rw [step]
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun a _ => hg.intervalIntegrable _ _)]
  simp [Nat.cast_ne_zero.mpr hq.ne']

theorem integral_le_periods {g : ℝ → ℝ} (hg : Continuous g) (hpos : ∀ t, 0 ≤ g t)
    {a b T : ℝ} (hab : a ≤ b) (hT : 0 < T) (hp : Function.Periodic g T) :
    (∫ t in a..b, g t) ≤ ((b - a) / T + 1) * ∫ t in (0 : ℝ)..T, g t := by
  let m := ⌊(b - a) / T⌋₊ + 1
  have hratio : 0 ≤ (b - a) / T := div_nonneg (sub_nonneg.mpr hab) hT.le
  have hm : (b - a) / T < (m : ℝ) := by
    simpa [m] using Nat.lt_floor_add_one ((b - a) / T)
  have hm' : (m : ℝ) ≤ (b - a) / T + 1 := by
    simpa [m] using add_le_add_right (Nat.floor_le hratio) 1
  have hb : b ≤ a + (m : ℝ) * T := by
    have := (div_lt_iff₀ hT).mp hm
    linarith
  calc
    _ ≤ ∫ t in a..(a + (m : ℝ) * T), g t :=
      intervalIntegral.integral_mono_interval le_rfl hab hb
        (Filter.Eventually.of_forall hpos) (hg.intervalIntegrable _ _)
    _ = (m : ℝ) * ∫ t in (0 : ℝ)..T, g t := by
      have h := hp.intervalIntegral_add_zsmul_eq (m : ℤ) a
        (fun s t => hg.intervalIntegrable s t)
      rw [hp.intervalIntegral_add_eq a 0, zero_add] at h
      simpa only [zsmul_eq_mul, Int.cast_natCast] using h
    _ ≤ _ := mul_le_mul_of_nonneg_right hm'
      (intervalIntegral.integral_nonneg hT.le fun t _ => hpos t)

theorem complete_grid_energy (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (hc : q.Coprime p)
    {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t)
    (hgper : Function.Periodic g 1) {r : ℝ} (hr : 0 ≤ r) :
    (∑ a ∈ range q, ∫ t in ((a : ℝ)/q-r)..((a : ℝ)/q+r), g ((p : ℝ)*t)) ≤
      (2*r*q + (p : ℝ)⁻¹) * ∫ t in (0 : ℝ)..1, g t := by
  let P : ℝ := p
  let Q : ℝ := q
  have hP : 0 < P := by dsimp [P]; exact_mod_cast hp
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast hq
  have shift (a : ℕ) :
      (∫ t in ((a : ℝ)/Q-r)..((a : ℝ)/Q+r), g (P*t)) =
        ∫ t in -r..r, g (P*((a : ℝ)/Q+t)) := by
    simpa only [sub_eq_add_neg] using
      (intervalIntegral.integral_comp_add_left (fun x => g (P*x)) ((a : ℝ)/Q)
        (a := -r) (b := r)).symm
  have scale (a : ℕ) :
      (∫ t in -r..r, g (P*((a : ℝ)/Q+t))) =
        P⁻¹ * ∫ t in (-P*r)..(P*r), g (t + P*((a : ℝ)/Q)) := by
    have h := intervalIntegral.integral_comp_mul_left (fun x => g (x + P*((a : ℝ)/Q)))
      (a := -r) (b := r) hP.ne'
    simpa only [mul_neg, neg_mul, smul_eq_mul, mul_add, add_comm] using h
  have reduce (a : ℕ) (t : ℝ) : g (t + P*(a / Q)) = g (t + (((p*a)%q : ℕ) : ℝ)/Q) := by
    have h : (((p*a)%q : ℕ) : ℝ) + Q * (((p*a)/q : ℕ) : ℝ) = P*a := by
      dsimp [P,Q]
      exact_mod_cast Nat.mod_add_div (p*a) q
    have h' : P*((a : ℝ)/Q) = (((p*a)%q : ℕ) : ℝ)/Q + (((p*a)/q : ℕ) : ℝ) := by
      field_simp
      linarith
    rw [h', ← add_assoc]
    simpa only [mul_one] using
      (hgper.nat_mul ((p*a)/q)) (t + (((p*a)%q : ℕ) : ℝ)/Q)
  change (∑ a ∈ range q, ∫ t in ((a : ℝ)/Q-r)..((a : ℝ)/Q+r), g (P*t)) ≤ _
  simp_rw [shift, scale, reduce]
  rw [← mul_sum]
  rw [GoldbachTransitionSquare.permuted_grid_sum p q hq hc
    (fun a => ∫ t in (-P*r)..(P*r), g (t + (a : ℝ)/Q))]
  have hint (a : ℕ) : IntervalIntegrable (fun t : ℝ => g (t + (a : ℝ)/Q)) volume (-P*r) (P*r) :=
    (hg.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_finsetSum (fun a _ => hint a)]
  change P⁻¹ * (∫ t in (-P*r)..(P*r), grid q g t) ≤ _
  have hle := integral_le_periods (continuous_grid q hg)
    (fun t => sum_nonneg fun i _ => hg0 (t + i / Q))
    (by nlinarith : -P*r ≤ P*r) (by positivity : 0 < 1/Q) (grid_period q hq hgper)
  rw [grid_period_mass q hq hg] at hle
  refine (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hP.le)).trans_eq ?_
  rw [← mul_assoc]
  congr 1
  change P⁻¹ * ((P*r - -P*r) / (1/Q) + 1) = 2*r*Q + P⁻¹
  field_simp
  ring

def cell (ρ : ℝ) (q a : ℕ) : Set ℝ :=
  Set.Icc ((a : ℝ)/q - ρ/(q : ℝ)) ((a : ℝ)/q + ρ/(q : ℝ))

theorem inclusive_grid_energy (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (hc : q.Coprime p)
    {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t)
    (hgper : Function.Periodic g 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∑ a ∈ range (q+1), ∫ t in cell ρ q a, g ((p : ℝ)*t)) ≤
      2*(2*ρ + (p : ℝ)⁻¹) * ∫ t in (0 : ℝ)..1, g t := by
  let r := ρ/(q:ℝ)
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hr : 0 ≤ r := div_nonneg hρ hq'.le
  have cellEq (a : ℕ) :
      (∫ t in cell ρ q a, g ((p : ℝ)*t)) =
        ∫ t in ((a : ℝ)/q-r)..((a : ℝ)/q+r), g ((p : ℝ)*t) := by
    rw [intervalIntegral.integral_of_le (by linarith : (a:ℝ)/q-r ≤ (a:ℝ)/q+r)]
    exact integral_Icc_eq_integral_Ioc
  have intShift : (∫ t in cell ρ q q, g ((p : ℝ)*t)) = ∫ t in cell ρ q 0, g ((p : ℝ)*t) := by
    rw [cellEq,cellEq]
    simp only [div_self hq'.ne', Nat.cast_zero, zero_div, zero_sub, zero_add]
    have h := intervalIntegral.integral_comp_add_left (fun t => g ((p:ℝ)*t))
      1 (a := -r) (b := r)
    have hper (t : ℝ) : g ((p:ℝ)*(1+t)) = g ((p:ℝ)*t) := by
      rw [mul_add, mul_one, add_comm]
      simpa only [mul_one] using hgper.nat_mul p ((p:ℝ)*t)
    simp only [hper] at h
    simpa only [sub_eq_add_neg] using h.symm
  have cell0 : (∫ t in cell ρ q 0, g ((p:ℝ)*t)) ≤
    ∑ a ∈ range q, ∫ t in cell ρ q a, g ((p:ℝ)*t) :=
      single_le_sum (f := fun a => ∫ t in cell ρ q a, g ((p:ℝ)*t))
        (fun a _ => integral_nonneg fun t => hg0 _) (mem_range.mpr hq)
  have hh := complete_grid_energy p q hp hq hc hg hg0 hgper hr
  simp_rw [← cellEq] at hh
  have hrr : 2*r*(q:ℝ) = 2*ρ := by dsimp [r]; field_simp
  rw [hrr] at hh
  rw [sum_range_succ,intShift]
  linarith

/-- A finite cover bounds every nonnegative continuous integral by the sum
of its integrals over the covering compact sets. -/
private theorem cover_energy {ι : Type*} [DecidableEq ι] (indices : Finset ι)
    (cells : ι → Set ℝ) (g : ℝ → ℝ) (hg : Continuous g) (hn : ∀ x, 0 ≤ g x)
    (hc : ∀ i ∈ indices, IsCompact (cells i)) (s : Set ℝ) (hs : MeasurableSet s)
    (hi : IntegrableOn g s) (cover : ∀ x ∈ s, ∃ i ∈ indices, x ∈ cells i) :
    (∫ x in s, g x) ≤ ∑ i ∈ indices, ∫ x in cells i, g x := by
  classical
  have intcell (i : ι) (h : i ∈ indices) : Integrable ((cells i).indicator g) :=
    (hg.continuousOn.integrableOn_compact (hc i h)).integrable_indicator (hc i h).measurableSet
  have eqsum : (∑ i ∈ indices, ∫ x in cells i, g x) =
      ∫ x, ∑ i ∈ indices, (cells i).indicator g x := by
    rw [integral_finsetSum indices intcell]
    exact sum_congr rfl fun i hi' => (integral_indicator (hc i hi').measurableSet).symm
  rw [← integral_indicator hs,eqsum]
  apply integral_mono (hi.integrable_indicator hs) (integrable_finsetSum _ intcell)
  intro x
  by_cases hx : x ∈ s
  · obtain ⟨i,hi',hx'⟩ := cover x hx
    rw [Set.indicator_of_mem hx]
    calc
      g x = (cells i).indicator g x := (Set.indicator_of_mem hx' _).symm
      _ ≤ _ := single_le_sum (fun j _ => Set.indicator_nonneg (fun _ _ => hn _) _) hi'
  · rw [Set.indicator_of_notMem hx]
    exact sum_nonneg (fun j _ => Set.indicator_nonneg (fun _ _ => hn _) _)

theorem arc_cover_energy (p : ℕ) (hp : 0 < p) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, 0 < q ∧ q.Coprime p) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t)
    (hgper : Function.Periodic g 1) {s : Set ℝ} (hs : MeasurableSet s)
    (hunit : s ⊆ Set.Icc (0 : ℝ) 1)
    (hcover : ∀ t ∈ s, ∃ q ∈ Q, ∃ a ≤ q, |t-(a : ℝ)/q| ≤ ρ/(q : ℝ)) :
    (∫ t in s, g ((p : ℝ)*t)) ≤ (Q.card : ℝ)* (2*(2*ρ + (p : ℝ)⁻¹)) *
      ∫ t in (0 : ℝ)..1, g t := by
  classical
  let indices := Q.sigma fun q => range (q+1)
  let cells := fun i : Σ _ : ℕ, ℕ => cell ρ i.1 i.2
  let f : ℝ → ℝ := fun t => g ((p : ℝ)*t)
  have hf : Continuous f := hg.comp (continuous_const.mul continuous_id)
  have hint : IntegrableOn f s :=
    (hf.continuousOn.integrableOn_compact (isCompact_Icc (α := ℝ) (a := 0) (b := 1))).mono_set hunit
  have hC : ∀ t ∈ s, ∃ i ∈ indices, t ∈ cells i := by
    intro t ht
    obtain ⟨q,hq,a,ha,habs⟩ := hcover t ht
    refine ⟨⟨q,a⟩,mem_sigma.mpr ⟨hq,mem_range.mpr (Nat.lt_succ_of_le ha)⟩,?_⟩
    obtain ⟨hlo,hhi⟩ := abs_le.mp habs
    change (a:ℝ)/q-ρ/(q:ℝ) ≤ t ∧ t ≤ (a:ℝ)/q+ρ/(q:ℝ)
    constructor <;> linarith
  calc
    _ ≤ ∑ i ∈ indices, ∫ x in cells i, f x :=
      cover_energy indices cells f hf (fun t => hg0 _) (fun _ _ => isCompact_Icc) s hs hint hC
    _ = ∑ q ∈ Q, ∑ a ∈ range (q+1), ∫ t in cell ρ q a, g ((p:ℝ)*t) := sum_sigma ..
    _ ≤ ∑ _q ∈ Q, 2*(2*ρ + (p : ℝ)⁻¹) * ∫ t in (0 : ℝ)..1, g t :=
      sum_le_sum fun q hq => inclusive_grid_energy p q hp (hQ q hq).1 (hQ q hq).2 hg hg0 hgper hρ
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

theorem wide_arc_energy (p B H n : ℕ) (hp : 0 < p)
    (hQ : ∀ q, 1 ≤ q → q ≤ B → q.Coprime p) {g : ℝ → ℝ}
    (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t) (hgper : Function.Periodic g 1) :
    (∫ t in (Set.Icc (0 : ℝ) 1 ∩ GoldbachTransitionSquare.wide n B H), g ((p : ℝ)*t)) ≤
      (B:ℝ) * (2*(2*(H:ℝ)/n + (p : ℝ)⁻¹)) * ∫ t in (0 : ℝ)..1, g t := by
  let Q := Icc (1:ℕ) B
  have h := arc_cover_energy p hp Q (fun q hq =>
    ⟨(mem_Icc.mp hq).1, hQ q (mem_Icc.mp hq).1 (mem_Icc.mp hq).2⟩)
    (show 0 ≤ (H:ℝ)/n by positivity) hg hg0 hgper
    (measurableSet_Icc.inter (GoldbachTransitionSquare.wide_measurable n B H)) Set.inter_subset_left
    (by
      intro t ht
      obtain ⟨q,a,hq,hB,ha,_,habs⟩ := ht.2
      exact ⟨q,mem_Icc.mpr ⟨hq,hB⟩,a,ha,by simpa only [div_div, mul_comm (n:ℝ)] using habs⟩)
  have hcard : Q.card = B := by simp [Q, Nat.card_Icc]
  rw [hcard] at h
  convert h using 1
  ring


end
end GoldbachType2PeriodicArcEnergy
end

section
/-! Farey separation improves the degree-free energy bound when the prime
cofactor is close to the maximum wide-arc denominator. -/

open Finset MeasureTheory
open scoped Interval

namespace GoldbachType2FareyShellEnergy

noncomputable section

theorem separated_count {ι : Type*} [DecidableEq ι] (S : Finset ι) (x : ι → ℝ)
    {D a b : ℝ} (hD : 0 < D) (hab : a ≤ b)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1/D ≤ |x i-x j|) :
    (((S.filter fun i => x i ∈ Set.Icc a b).card : ℕ) : ℝ) ≤ D*(b-a)+2 := by
  let T := S.filter fun i => x i ∈ Set.Icc a b
  let f := fun i => ⌊D*x i⌋
  have hinj : Set.InjOn f T := by
    intro i hi j hj hEq
    by_contra hne
    have hs := hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hne
    have hoi := Int.floor_le (D*x i)
    have hhi := Int.lt_floor_add_one (D*x i)
    have hoj := Int.floor_le (D*x j)
    have hhj := Int.lt_floor_add_one (D*x j)
    change ⌊D*x i⌋ = ⌊D*x j⌋ at hEq
    rw [hEq] at hoi hhi
    have hsmall : |D*x i-D*x j| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
    have hlarge := mul_le_mul_of_nonneg_left hs hD.le
    rw [show D*(1/D) = 1 by field_simp, ← abs_of_pos hD, ← abs_mul] at hlarge
    rw [← mul_sub] at hsmall
    linarith
  have hsub : T.image f ⊆ Icc ⌊D*a⌋ ⌊D*b⌋ := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have ht := (mem_filter.mp hi).2
    exact mem_Icc.mpr ⟨Int.floor_le_floor (mul_le_mul_of_nonneg_left ht.1 hD.le),
      Int.floor_le_floor (mul_le_mul_of_nonneg_left ht.2 hD.le)⟩
  have hcard := card_le_card hsub
  rw [card_image_of_injOn hinj,Int.card_Icc] at hcard
  have hcast : ((T.card:ℕ):ℝ) ≤ ((((⌊D*b⌋:ℤ)+1-⌊D*a⌋).toNat:ℕ):ℝ) := by exact_mod_cast hcard
  have hmono : ⌊D*a⌋ ≤ ⌊D*b⌋ := Int.floor_le_floor (mul_le_mul_of_nonneg_left hab hD.le)
  have hnat : 0 ≤ (⌊D*b⌋:ℤ)+1-⌊D*a⌋ := by omega
  have hconversion : ((((⌊D*b⌋:ℤ)+1-⌊D*a⌋).toNat:ℕ):ℝ) =
      (((⌊D*b⌋:ℤ)+1-⌊D*a⌋:ℤ):ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnat
  rw [hconversion,Int.cast_sub,Int.cast_add,Int.cast_one] at hcast
  have htop := Int.floor_le (D*b)
  have hbottom := Int.lt_floor_add_one (D*a)
  change (T.card:ℝ) ≤ _
  linarith

theorem periodic_mass_three {g : ℝ → ℝ} (hg : Continuous g) (hp : Function.Periodic g 1) :
    (∫ t in Set.Icc (-1:ℝ) 2, g t) = 3 * ∫ t in (0:ℝ)..1, g t := by
  have h := hp.intervalIntegral_add_zsmul_eq (3:ℤ) (-1:ℝ) (fun a b => hg.intervalIntegrable a b)
  rw [hp.intervalIntegral_add_eq (-1) 0,zero_add] at h
  have hend : (-1:ℝ) + (3:ℤ) • (1:ℝ) = 2 := by norm_num
  rw [hend] at h
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 2)]
  simpa only [zsmul_eq_mul,Int.cast_ofNat] using h

theorem separated_cell_mass {ι : Type*} [DecidableEq ι] (S : Finset ι) (c : ι → ℝ)
    {D r : ℝ} (hD : 0 < D) (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (hunit : ∀ i ∈ S, c i ∈ Set.Icc (0:ℝ) 1)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1/D ≤ |c i-c j|)
    {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t) (hgper : Function.Periodic g 1) :
    (∑ i ∈ S, ∫ t in (c i-r)..(c i+r), g t) ≤
      3*(2*D*r + 2) * ∫ t in (0:ℝ)..1, g t := by
  classical
  let A := fun i => Set.Icc (c i-r) (c i+r)
  let T := Set.Icc (-1:ℝ) 2
  let μ := volume.restrict T
  have hsub (i : ι) (hi : i ∈ S) : A i ⊆ T := by
    intro t ht
    obtain ⟨hcl,hcu⟩ := hunit i hi
    obtain ⟨htl,htu⟩ := ht
    change -1 ≤ t ∧ t ≤ 2
    change c i-r ≤ t at htl
    change t ≤ c i+r at htu
    constructor <;> linarith
  have hcont : Integrable g μ := hg.continuousOn.integrableOn_compact isCompact_Icc
  have hInt (i : ι) (_ : i ∈ S) : Integrable ((A i).indicator g) μ :=
    hcont.indicator measurableSet_Icc
  have hsum (i : ι) (hi : i ∈ S) : (∫ t, (A i).indicator g t ∂μ) =
      ∫ t in (c i-r)..(c i+r), g t := by
    rw [integral_indicator measurableSet_Icc]
    change (∫ t, g t ∂(volume.restrict T).restrict (A i)) = _
    rw [Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.mpr (hsub i hi)]
    rw [intervalIntegral.integral_of_le (by linarith : c i-r ≤ c i+r)]
    exact integral_Icc_eq_integral_Ioc
  have hpoint (t : ℝ) : ∑ i ∈ S, (A i).indicator g t ≤ (2*D*r+2)*g t := by
    have hm : ∀ i : ι, t ∈ A i ↔ c i ∈ Set.Icc (t-r) (t+r) := by
      intro i
      change (c i-r ≤ t ∧ t ≤ c i+r) ↔ (t-r ≤ c i ∧ c i ≤ t+r)
      constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith
    have hc := separated_count S c hD (by linarith : t-r≤t+r) hsep
    have hdif : D*((t+r)-(t-r))+2 = 2*D*r+2 := by ring
    rw [hdif] at hc
    simp only [Set.indicator,hm,← sum_filter, sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (hg0 t)
  calc
    _ = ∫ t, ∑ i ∈ S, (A i).indicator g t ∂μ := by
      rw [integral_finsetSum S hInt]
      exact sum_congr rfl fun i hi => (hsum i hi).symm
    _ ≤ ∫ t, (2*D*r+2) * g t ∂μ :=
      integral_mono (integrable_finsetSum _ hInt) (hcont.const_mul _) hpoint
    _ = _ := by
      rw [integral_const_mul]
      change (2*D*r+2)*(∫ t in T, g t) = _
      rw [periodic_mass_three hg hgper]
      ring

def reduced (q : ℕ) : Finset ℕ := (range q).filter fun a => a.Coprime q

def center (q a : ℕ) : ℝ := (a:ℝ)/q

def arcMass (g : ℝ → ℝ) (r : ℝ) (q a : ℕ) : ℝ :=
  ∫ t in (center q a-r)..(center q a+r), g t

theorem center_unit {q a : ℕ} (hq : 0<q) (ha : a<q) : center q a ∈ Set.Icc (0:ℝ) 1 := by
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  refine ⟨by unfold center; positivity, (div_le_one hq').mpr ?_⟩
  exact_mod_cast ha.le

theorem reduced_fraction_separation {a b q s : ℕ} (hq : 0<q) (hs : 0<s)
    (ha : a.Coprime q) (hb : b.Coprime s) (hne : (q,a) ≠ (s,b)) :
    1/((q:ℝ)*s) ≤ |center q a-center s b| := by
  have hcross : a*s ≠ b*q := by
    intro h
    have hqs : q ∣ s := ha.symm.dvd_of_dvd_mul_left (h.symm ▸ dvd_mul_left q b)
    have hsq : s ∣ q := hb.symm.dvd_of_dvd_mul_left (h ▸ dvd_mul_left s a)
    obtain rfl := Nat.dvd_antisymm hqs hsq
    exact hne (Prod.ext rfl (Nat.mul_right_cancel hq h))
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hs' : (0:ℝ)<s := by exact_mod_cast hs
  have hnum : (1:ℝ) ≤ |(a:ℝ)*s-(b:ℝ)*q| := by
    rcases lt_or_gt_of_ne hcross with h | h
    · have h' : (a:ℝ)*s+1 ≤ (b:ℝ)*q := by exact_mod_cast Nat.succ_le_of_lt h
      exact le_trans (by linarith) (neg_le_abs _)
    · have h' : (b:ℝ)*q+1 ≤ (a:ℝ)*s := by exact_mod_cast Nat.succ_le_of_lt h
      exact le_trans (by linarith) (le_abs_self _)
  have hfrac : center q a-center s b = ((a:ℝ)*s-(b:ℝ)*q)/((q:ℝ)*s) := by
    unfold center
    field_simp
  rw [hfrac,abs_div,abs_of_pos (mul_pos hq' hs')]
  exact div_le_div_of_nonneg_right hnum (mul_pos hq' hs').le

theorem scale_reduced_grid (p q : ℕ) (hp : 0<p) (hq : 0<q) (hc : q.Coprime p)
    {g : ℝ → ℝ} (hgper : Function.Periodic g 1) (r : ℝ) :
    (∑ a ∈ reduced q, arcMass (fun t => g ((p:ℝ)*t)) r q a) =
      (p:ℝ)⁻¹ * ∑ a ∈ reduced q, arcMass g ((p:ℝ)*r) q a := by
  classical
  let σ : ℕ → ℕ := fun a => (p*a)%q
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hcop (a : ℕ) : (σ a).Coprime q ↔ a.Coprime q := by
    have h0 (b : ℕ) : (Nat.mod b q).Coprime q ↔ b.Coprime q := by
      change Nat.gcd (Nat.mod b q) q = 1 ↔ Nat.gcd b q = 1
      have hg : Nat.gcd (Nat.mod b q) q = Nat.gcd q b := (Nat.gcd_rec q b).symm
      rw [hg,Nat.gcd_comm q b]
    exact (h0 (p*a)).trans (Nat.coprime_mul_iff_left.trans (and_iff_right hc.symm))
  have hSub : (reduced q).image σ ⊆ reduced q := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), (hcop a).mpr (mem_filter.mp ha).2⟩
  have hInj : Set.InjOn σ (reduced q : Set ℕ) := by
    intro a ha b hb he
    have he' : p*a ≡ p*b [MOD q] := he
    have h := Nat.ModEq.cancel_left_of_coprime hc he'
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ha).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hb).1)] using h
  have hImage : (reduced q).image σ = reduced q :=
    eq_of_subset_of_card_le hSub (by rw [card_image_of_injOn hInj])
  have move (a : ℕ) : arcMass (fun t => g ((p:ℝ)*t)) r q a =
      (p:ℝ)⁻¹ * arcMass g ((p:ℝ)*r) q (σ a) := by
    have hcast : ((σ a:ℕ):ℝ)+(q:ℝ)*(((p*a)/q:ℕ):ℝ) = (p:ℝ)*a := by
      exact_mod_cast Nat.mod_add_div (p*a) q
    have hcenter : (p:ℝ)*center q a = center q (σ a) + (((p*a)/q:ℕ):ℝ) := by
      unfold center
      field_simp
      linarith
    unfold arcMass
    rw [intervalIntegral.integral_comp_mul_left g hp'.ne']
    simp only [smul_eq_mul,mul_sub,mul_add,hcenter]
    have hlo : center q (σ a)+(((p*a)/q:ℕ):ℝ)-(p:ℝ)*r =
        center q (σ a)-(p:ℝ)*r+(((p*a)/q:ℕ):ℝ) := by ring
    have hhi : center q (σ a)+(((p*a)/q:ℕ):ℝ)+(p:ℝ)*r =
        center q (σ a)+(p:ℝ)*r+(((p*a)/q:ℕ):ℝ) := by ring
    rw [hlo,hhi,← intervalIntegral.integral_comp_add_right]
    have hper : (fun t => g (t+(((p*a)/q:ℕ):ℝ))) = g := by
      funext t
      simpa only [mul_one] using (hgper.nat_mul ((p*a)/q)) t
    rw [hper]
  calc
    _ = ∑ a ∈ reduced q, (p:ℝ)⁻¹ * arcMass g ((p:ℝ)*r) q (σ a) :=
      sum_congr rfl fun a _ => move a
    _ = (p:ℝ)⁻¹ * ∑ a ∈ (reduced q).image σ, arcMass g ((p:ℝ)*r) q a := by
      rw [← mul_sum,sum_image hInj]
    _ = _ := by rw [hImage]

theorem shell_energy (p D : ℕ) (hp : 0<p) (hD : 0<D) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, D≤q ∧ q<2*D ∧ q.Coprime p) {ρ : ℝ} (hρ : 0≤ρ)
    (hscale : (p:ℝ)*ρ ≤ 1) {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ t, 0≤g t)
    (hgper : Function.Periodic g 1) :
    (∑ q ∈ Q, ∑ a ∈ reduced q, arcMass (fun t => g ((p:ℝ)*t)) (ρ/q) q a) ≤
      (24*(D:ℝ)*ρ+6/(p:ℝ)) * ∫ t in (0:ℝ)..1, g t := by
  classical
  let R := (p:ℝ)*ρ/(D:ℝ)
  let sep := (2*(D:ℝ))^2
  let pts := Q.sigma reduced
  let x := fun i : Σ _ : ℕ, ℕ => center i.1 i.2
  have hd' : (0:ℝ)<D := by exact_mod_cast hD
  have hd1 : (1:ℝ)≤D := by exact_mod_cast hD
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hR1 : R ≤ 1 := (div_le_one hd').mpr (hscale.trans hd1)
  have hsep0 : 0 < sep := by dsimp [sep]; positivity
  have hpt (i : Σ _ : ℕ, ℕ) (hi : i ∈ pts) :
      D ≤ i.1 ∧ i.1 < 2*D ∧ i.2 < i.1 ∧ i.2.Coprime i.1 := by
    obtain ⟨hq,ha⟩ := mem_sigma.mp hi
    obtain ⟨hlo,hhi,_⟩ := hQ i.1 hq
    exact ⟨hlo,hhi,mem_range.mp (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  have hunit (i : Σ _ : ℕ, ℕ) (hi : i ∈ pts) : x i ∈ Set.Icc (0:ℝ) 1 :=
    center_unit (hD.trans_le (hpt i hi).1) (hpt i hi).2.2.1
  have hsep (i : Σ _ : ℕ, ℕ) (hi : i ∈ pts) (j : Σ _ : ℕ, ℕ) (hj : j ∈ pts) (hne : i≠j) :
      1/sep ≤ |x i-x j| := by
    obtain ⟨hi0,hi1,_,hi3⟩ := hpt i hi
    obtain ⟨hj0,hj1,_,hj3⟩ := hpt j hj
    have hpi : (0:ℝ) < i.1 := by exact_mod_cast hD.trans_le hi0
    have hpj : (0:ℝ) < j.1 := by exact_mod_cast hD.trans_le hj0
    have hip : (i.1:ℝ) ≤ 2*(D:ℝ) := by exact_mod_cast hi1.le
    have hjp : (j.1:ℝ) ≤ 2*(D:ℝ) := by exact_mod_cast hj1.le
    have hdvd : (i.1:ℝ)*(j.1:ℝ) ≤ sep := by
      simpa [sep,pow_two] using mul_le_mul hip hjp hpj.le (show 0≤2*(D:ℝ) by positivity)
    have hmod : (i.1,i.2) ≠ (j.1,j.2) := by
      intro he
      exact hne (by cases i; cases j; simpa using he)
    apply (div_le_div_of_nonneg_left (by norm_num) (mul_pos hpi hpj) hdvd).trans
    exact reduced_fraction_separation (hD.trans_le hi0) (hD.trans_le hj0) hi3 hj3 hmod
  have hM := separated_cell_mass pts x hsep0 hR0 hR1 hunit hsep hg hg0 hgper
  have reduce (q : ℕ) (hq : q ∈ Q) :
      (∑ a ∈ reduced q, arcMass (fun t => g ((p:ℝ)*t)) (ρ/q) q a) ≤
      (p:ℝ)⁻¹ * ∑ a ∈ reduced q, arcMass g R q a := by
    obtain ⟨hlo,_,hc⟩ := hQ q hq
    rw [scale_reduced_grid p q hp (hD.trans_le hlo) hc hgper]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hp'.le)
    apply sum_le_sum
    intro a _
    have hq' : (0:ℝ)<q := by exact_mod_cast hD.trans_le hlo
    have hlo' : (D:ℝ)≤q := by exact_mod_cast hlo
    have hle : (p:ℝ)*(ρ/q) ≤ R := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_left (by positivity) hd' hlo'
    have h0 : 0≤(p:ℝ)*(ρ/q) := by positivity
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall hg0) (hg.intervalIntegrable _ _)
  calc
    _ ≤ ∑ q ∈ Q, (p:ℝ)⁻¹ * ∑ a ∈ reduced q, arcMass g R q a := sum_le_sum reduce
    _ = (p:ℝ)⁻¹ * ∑ i ∈ pts, ∫ t in (x i-R)..(x i+R), g t := by
      rw [←mul_sum,sum_sigma]
      rfl
    _ ≤ (p:ℝ)⁻¹ * (3*(2*sep*R+2) * ∫ t in (0:ℝ)..1, g t) :=
      mul_le_mul_of_nonneg_left hM (inv_nonneg.mpr hp'.le)
    _ = _ := by
      rw [←mul_assoc]
      congr 1
      dsimp [R,sep]
      field_simp
      ring


end
end GoldbachType2FareyShellEnergy
end

section
/-! Sum the complete-grid bounds and the stronger Farey-shell bounds over any
subset of denominators coprime to the peak frequency. -/

open Finset MeasureTheory GoldbachType2FareyShellEnergy
open scoped Interval

namespace GoldbachType2DyadicArcBudget

noncomputable section

def baseMass (g : ℝ → ℝ) : ℝ := ∫ t in (0:ℝ)..1, g t

theorem baseMass_nonneg {g : ℝ → ℝ} (hg0 : ∀ t, 0≤g t) : 0 ≤ baseMass g :=
  intervalIntegral.integral_nonneg (by norm_num) (fun t _ => hg0 t)

def denMass (p : ℕ) (ρ : ℝ) (g : ℝ → ℝ) (q : ℕ) : ℝ :=
  ∑ a ∈ reduced q, arcMass (fun t => g ((p:ℝ)*t)) (ρ/(q:ℝ)) q a

theorem pow2_budget (p : ℕ) (hp : 0<p) {ρ : ℝ} (hρ : 0≤ρ)
    (hscale : (p:ℝ)*ρ≤1) {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ t, 0≤g t)
    (hgper : Function.Periodic g 1) (k : ℕ) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, 1≤q ∧ q<2^k ∧ q.Coprime p) :
    (∑ q ∈ Q, denMass p ρ g q) ≤
      (24*((2:ℝ)^k-1)*ρ+6*(k:ℝ)/(p:ℝ))*baseMass g := by
  induction k generalizing Q with
  | zero =>
      have hE : Q=∅ := eq_empty_iff_forall_notMem.mpr (fun q hq => by
        obtain ⟨h0,h1,_⟩ := hQ q hq
        norm_num at h1
        omega)
      simp [hE]
  | succ k ih =>
      let D : ℕ := 2^k
      let L := Q.filter fun q => q<D
      let H := Q.filter fun q => ¬q<D
      have hL := ih L (fun q hq => ⟨(hQ q (mem_filter.mp hq).1).1,(mem_filter.mp hq).2,
        (hQ q (mem_filter.mp hq).1).2.2⟩)
      have hH : ∀ q ∈ H, D≤q ∧ q<2*D ∧ q.Coprime p := by
        intro q hq
        obtain ⟨hm,hlo⟩ := mem_filter.mp hq
        obtain ⟨_,hupper,hc⟩ := hQ q hm
        exact ⟨le_of_not_gt hlo, by simpa [D,pow_succ,Nat.mul_comm] using hupper,hc⟩
      have hh := shell_energy p D hp (by dsimp [D]; positivity) H hH hρ hscale hg hg0 hgper
      have hsplit := (sum_filter_add_sum_filter_not Q (fun q => q<D) (denMass p ρ g)).symm
      change (∑ q ∈ Q, denMass p ρ g q) = (∑ q ∈ L, denMass p ρ g q) + ∑ q ∈ H, denMass p ρ g q at hsplit
      rw [hsplit]
      refine (add_le_add hL hh).trans_eq ?_
      simp only [baseMass,D,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_succ,pow_succ]
      ring

theorem complete_denominator_budget (p q : ℕ) (hp : 0<p) (hq : 0<q)
    (hc : q.Coprime p) {ρ : ℝ} (hρ : 0≤ρ) {g : ℝ → ℝ} (hg : Continuous g)
    (hg0 : ∀ t, 0≤g t) (hgper : Function.Periodic g 1) :
    denMass p ρ g q ≤ (2*ρ+(p:ℝ)⁻¹)*baseMass g := by
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hr : 0 ≤ ρ/(q:ℝ) := div_nonneg hρ hq'.le
  have hn (a : ℕ) : 0 ≤ arcMass (fun t => g ((p:ℝ)*t)) (ρ/(q:ℝ)) q a := by
    unfold arcMass
    exact intervalIntegral.integral_nonneg (by linarith) (fun t _ => hg0 _)
  have h := GoldbachType2PeriodicArcEnergy.complete_grid_energy p q hp hq hc hg hg0 hgper hr
  have hfactor : 2*(ρ/(q:ℝ))*(q:ℝ) = 2*ρ := by field_simp
  rw [hfactor] at h
  apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ => hn a))
  exact h

theorem denominator_budget (p B : ℕ) (hp : 0<p) (hB : 0<B) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, 1≤q ∧ q≤B ∧ q.Coprime p) {ρ : ℝ} (hρ : 0≤ρ)
    {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ t, 0≤g t) (hgper : Function.Periodic g 1) :
    (∑ q ∈ Q, denMass p ρ g q) ≤
      (48*(B:ℝ)*ρ+6*((Nat.log 2 B+1:ℕ):ℝ)/(p:ℝ))*baseMass g := by
  by_cases hs : (p:ℝ)*ρ≤1
  · let k := Nat.log 2 B+1
    have hh : B<2^k := Nat.lt_pow_succ_log_self (by norm_num) B
    have hb : (2:ℝ)^k ≤ 2*(B:ℝ) := by
      have ht : 2^k ≤ 2*B := by
        dsimp [k]
        rw [pow_succ,mul_comm _ 2]
        exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hB.ne')
      exact_mod_cast ht
    have he := pow2_budget p hp hρ hs hg hg0 hgper k Q (fun q hq =>
      ⟨(hQ q hq).1,(hQ q hq).2.1.trans_lt hh,(hQ q hq).2.2⟩)
    refine he.trans (mul_le_mul_of_nonneg_right ?_ (baseMass_nonneg hg0))
    change 24*((2:ℝ)^k-1)*ρ+6*(k:ℝ)/(p:ℝ) ≤ 48*(B:ℝ)*ρ+6*(k:ℝ)/(p:ℝ)
    refine add_le_add ?_ le_rfl
    calc
      _ ≤ (24*(2*(B:ℝ)))*ρ := mul_le_mul_of_nonneg_right (by linarith) hρ
      _ = _ := by ring
  · have hp' : (0:ℝ)<p := by exact_mod_cast hp
    have hpρ : (p:ℝ)⁻¹≤ρ := by
      have h := (div_le_iff₀ hp').mpr (by nlinarith : 1≤ρ*(p:ℝ))
      simpa [one_div] using h
    have hQcard : Q.card≤B := by
      have hh : Q ⊆ Icc 1 B := fun q hq => mem_Icc.mpr ⟨(hQ q hq).1,(hQ q hq).2.1⟩
      simpa [Nat.card_Icc] using card_le_card hh
    calc
      _ ≤ ∑ _q ∈ Q, (3*ρ)*baseMass g := by
        refine sum_le_sum fun q hq => (complete_denominator_budget p q hp (hQ q hq).1 (hQ q hq).2.2
          hρ hg hg0 hgper).trans (mul_le_mul_of_nonneg_right (by linarith) (baseMass_nonneg hg0))
      _ = (Q.card:ℝ)*((3*ρ)*baseMass g) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (B:ℝ)*((3*ρ)*baseMass g) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hQcard) (mul_nonneg (by positivity) (baseMass_nonneg hg0))
      _ ≤ _ := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (baseMass_nonneg hg0)
        have hh : (0:ℝ) ≤ 6*((Nat.log 2 B+1:ℕ):ℝ)/(p:ℝ) := by positivity
        nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) B) hρ]


end
end GoldbachType2DyadicArcBudget
end

section
/-! Eventual Farey separation turns the wide-arc mask into an exact sum of
centered arc integrals. One rational center represents both unit endpoints. -/

open Finset MeasureTheory GoldbachType2FareyShellEnergy
open scoped Interval

namespace GoldbachType2ExactWideArcIntegral

noncomputable section

def arcs (B : ℕ) (ρ : ℝ) : Set ℝ := {t | ∃ q a : ℕ,
  1≤q ∧ q≤B ∧ a≤q ∧ a.Coprime q ∧ |t-center q a| ≤ ρ/(q:ℝ)}

theorem arcs_measurable (B : ℕ) (ρ : ℝ) : MeasurableSet (arcs B ρ) := by
  classical
  have hEq : arcs B ρ = ⋃ q : ℕ, ⋃ a : ℕ,
      if 1≤q ∧ q≤B ∧ a≤q ∧ a.Coprime q then
        {t | |t-center q a| ≤ ρ/(q:ℝ)} else ∅ := by
    ext t
    simp only [arcs,Set.mem_ofPred_eq,Set.mem_iUnion]
    constructor
    · rintro ⟨q,a,hq,hB,ha,hcop,h⟩
      have ht : 1≤q ∧ q≤B ∧ a≤q ∧ a.Coprime q := ⟨hq,hB,ha,hcop⟩
      exact ⟨q,a,by rwa [ite_eq_left ht]⟩
    · rintro ⟨q,a,h⟩
      split_ifs at h with hh
      · exact ⟨q,a,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2,h⟩
      · exact False.elim h
  rw [hEq]
  apply MeasurableSet.iUnion
  intro q
  apply MeasurableSet.iUnion
  intro a
  split_ifs
  · exact measurableSet_le ((continuous_id.sub continuous_const).abs.measurable) measurable_const
  · exact MeasurableSet.empty

def nums (q : ℕ) : Finset ℕ := (range (q+1)).filter fun a => a.Coprime q

def points (B : ℕ) : Finset (Σ _ : ℕ, ℕ) := (Icc 1 B).sigma nums

def clip (ρ : ℝ) (i : Σ _ : ℕ, ℕ) : Set ℝ :=
  Set.Icc (max 0 (center i.1 i.2-ρ/(i.1:ℝ))) (min 1 (center i.1 i.2+ρ/(i.1:ℝ)))

def interval (f : ℝ → ℂ) (ρ : ℝ) (q a : ℕ) : ℂ :=
  ∫ t in (center q a-ρ/(q:ℝ))..(center q a+ρ/(q:ℝ)), f t

theorem mem_points {B : ℕ} {q a : ℕ} :
    (⟨q,a⟩ : Σ _ : ℕ, ℕ) ∈ points B ↔ 1≤q ∧ q≤B ∧ a≤q ∧ a.Coprime q := by
  simp [points,nums,and_assoc]

theorem mem_clip {ρ t : ℝ} {q a : ℕ} :
    t ∈ clip ρ ⟨q,a⟩ ↔ t ∈ Set.Icc (0:ℝ) 1 ∧ |t-center q a| ≤ ρ/(q:ℝ) := by
  unfold clip
  rw [abs_le]
  simp only [Set.mem_Icc, max_le_iff, le_min_iff]
  constructor <;> rintro ⟨⟨h₀,h₁⟩,h₂,h₃⟩ <;> exact ⟨⟨h₀, by linarith⟩, by linarith, by linarith⟩

theorem wide_eq_union (B : ℕ) (ρ : ℝ) :
    Set.Icc (0:ℝ) 1 ∩ arcs B ρ = ⋃ i ∈ points B, clip ρ i := by
  ext t
  constructor
  · rintro ⟨ht,q,a,hq,hB,ha,hcop,hab⟩
    exact Set.mem_iUnion.mpr ⟨⟨q,a⟩,Set.mem_iUnion.mpr
      ⟨mem_points.mpr ⟨hq,hB,ha,hcop⟩,mem_clip.mpr ⟨ht,hab⟩⟩⟩
  · intro ht
    obtain ⟨⟨q,a⟩,ht⟩ := Set.mem_iUnion.mp ht
    obtain ⟨hi,ht⟩ := Set.mem_iUnion.mp ht
    obtain ⟨hunit,hab⟩ := mem_clip.mp ht
    obtain ⟨hq,hB,ha,hcop⟩ := mem_points.mp hi
    exact ⟨hunit,q,a,hq,hB,ha,hcop,hab⟩

theorem clips_disjoint (B : ℕ) {ρ : ℝ} (hρ : 0≤ρ) (hsep : 2*(B:ℝ)*ρ<1) :
    Set.Pairwise (points B : Set (Σ _ : ℕ, ℕ)) (fun i j => Disjoint (clip ρ i) (clip ρ j)) := by
  intro i hi j hj hne
  rcases i with ⟨q,a⟩
  rcases j with ⟨s,b⟩
  obtain ⟨hq,hB,_,ha⟩ := mem_points.mp hi
  obtain ⟨hs,hB',_,hb⟩ := mem_points.mp hj
  have hpair : (q,a) ≠ (s,b) := by
    intro he
    exact hne (by obtain ⟨rfl,rfl⟩ := Prod.mk.inj he; rfl)
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hs' : (0:ℝ)<s := by exact_mod_cast hs
  have hBq : (q:ℝ)≤B := by exact_mod_cast hB
  have hBs : (s:ℝ)≤B := by exact_mod_cast hB'
  apply Set.disjoint_left.mpr
  intro t ht hu
  have hl := reduced_fraction_separation hq hs ha hb hpair
  have ht' := (mem_clip.mp ht).2
  have hu' := (mem_clip.mp hu).2
  have hub : |center q a-center s b| ≤ ρ/(q:ℝ)+ρ/(s:ℝ) := by
    calc
      _ = |(center q a-t)+(t-center s b)| := by ring_nf
      _ ≤ |center q a-t|+|t-center s b| := abs_add_le ..
      _ ≤ _ := by rw [abs_sub_comm (center q a) t]; exact add_le_add ht' hu'
  have hh : 1 ≤ ρ*((q:ℝ)+s) := by
    have h := mul_le_mul_of_nonneg_right (hl.trans hub) (mul_pos hq' hs').le
    have hlhs : (1/((q:ℝ)*s))*((q:ℝ)*s) = 1 := by field_simp
    have hrhs : (ρ/(q:ℝ)+ρ/(s:ℝ))*((q:ℝ)*s) = ρ*((q:ℝ)+s) := by field_simp; ring
    rwa [hlhs,hrhs] at h
  have hh' : ρ*((q:ℝ)+s) ≤ 2*(B:ℝ)*ρ := by
    calc
      _ ≤ ρ*(2*(B:ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hρ
      _ = _ := by ring
  linarith

theorem nums_eq_reduced {q : ℕ} (hq : q ≠ 1) : nums q = reduced q := by
  ext a
  simp only [nums,reduced,mem_filter,mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨hle,hcop⟩
    refine ⟨lt_of_le_of_ne hle ?_,hcop⟩
    rintro rfl
    exact hq (by simpa using hcop)
  · exact fun h => ⟨h.1.le,h.2⟩

theorem clip_interior {q a : ℕ} (hq : 1<q) (ha : a<q) (hc : a.Coprime q)
    {ρ : ℝ} (hρ : ρ<1) : clip ρ ⟨q,a⟩ =
      Set.Icc (center q a-ρ/(q:ℝ)) (center q a+ρ/(q:ℝ)) := by
  have hp : 0<a := by
    by_contra! h
    have ha0 : a=0 := by omega
    rw [ha0] at hc
    have : q=1 := by simpa using hc
    omega
  have hq' : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have ha' : (1:ℝ)≤a := by exact_mod_cast hp
  have hlast : (a:ℝ)+1≤q := by exact_mod_cast ha
  have hlo : 0≤center q a-ρ/(q:ℝ) := by
    unfold center
    rw [← sub_div]
    exact div_nonneg (by linarith) hq'.le
  have hhi : center q a+ρ/(q:ℝ)≤1 := by
    unfold center
    rw [←add_div]
    exact (div_le_one hq').mpr (by linarith)
  simp only [clip,max_eq_right hlo,min_eq_right hhi]

theorem exact_denominator (q : ℕ) (hq : 0<q) {ρ : ℝ} (hρ : 0≤ρ) (hρ' : ρ<1)
    {f : ℝ → ℂ} (hf : Continuous f) (hper : Function.Periodic f 1) :
    (∑ a ∈ nums q, ∫ t in clip ρ ⟨q,a⟩, f t) =
      ∑ a ∈ reduced q, interval f ρ q a := by
  by_cases h : q=1
  · subst q
    have hnums : nums 1 = {0,1} := by decide
    have hred : reduced 1 = {0} := by decide
    have hclip0 : clip ρ ⟨1,0⟩ = Set.Icc 0 ρ := by
      simp [clip,center,max_eq_left (by linarith : -ρ ≤ 0),min_eq_right hρ'.le]
    have hclip1 : clip ρ ⟨1,1⟩ = Set.Icc (1-ρ) 1 := by
      simp [clip,center,max_eq_right (by linarith : 0 ≤ 1-ρ),min_eq_left (by linarith : 1≤1+ρ)]
    rw [hnums,hred,sum_insert (by decide),sum_singleton,sum_singleton,hclip0,hclip1]
    simp only [interval,center,Nat.cast_zero,Nat.cast_one,div_one,zero_sub,zero_add]
    rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hρ, ← intervalIntegral.integral_of_le (by linarith : 1-ρ≤1)]
    have hshift : (∫ t in (1-ρ)..(1:ℝ), f t) = ∫ t in -ρ..(0:ℝ), f t := by
      have hh := intervalIntegral.integral_comp_add_right f 1 (a := -ρ) (b := 0)
      have he : (fun t => f (t+1)) = f := funext hper
      change (∫ t in -ρ..(0:ℝ), (fun t => f (t+1)) t) = ∫ t in (-ρ+1)..(0+1), f t at hh
      rw [he,zero_add,show -ρ+1 = 1-ρ by ring] at hh
      exact hh.symm
    rw [hshift,add_comm,intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  · rw [nums_eq_reduced h]
    refine sum_congr rfl fun a ha => ?_
    obtain ⟨ha',hc⟩ := mem_filter.mp ha
    have hq' : (0:ℝ)<q := by exact_mod_cast hq
    have hrad := div_nonneg hρ hq'.le
    rw [clip_interior (by omega) (mem_range.mp ha') hc hρ',interval,
      intervalIntegral.integral_of_le (by linarith : center q a-ρ/(q:ℝ) ≤ center q a+ρ/(q:ℝ))]
    exact integral_Icc_eq_integral_Ioc

theorem exact_major (B : ℕ) (hB : 0<B) {ρ : ℝ} (hρ : 0≤ρ) (hsep : 2*(B:ℝ)*ρ<1)
    {f : ℝ → ℂ} (hf : Continuous f) (hper : Function.Periodic f 1) :
    (∫ t in Set.Icc (0:ℝ) 1 ∩ arcs B ρ, f t) =
      ∑ q ∈ Icc 1 B, ∑ a ∈ reduced q, interval f ρ q a := by
  have hB' : (1:ℝ)≤B := by exact_mod_cast hB
  have hρ' : ρ<1 := by nlinarith
  rw [wide_eq_union,integral_biUnion_finset (μ:=volume) (s:=clip ρ) (f:=f) (points B)
    (fun _ _ => measurableSet_Icc) (clips_disjoint B hρ hsep)
    (fun _ _ => hf.continuousOn.integrableOn_compact isCompact_Icc)]
  rw [points,sum_sigma]
  exact sum_congr rfl fun q hq => exact_denominator q (mem_Icc.mp hq).1 hρ hρ' hf hper

theorem exact_deep (B : ℕ) (hB : 0<B) {ρ : ℝ} (hρ : 0≤ρ) (hsep : 2*(B:ℝ)*ρ<1)
    {f : ℝ → ℂ} (hf : Continuous f) (hper : Function.Periodic f 1) :
    (∫ t in (0:ℝ)..1, (arcs B ρ)ᶜ.indicator f t) =
      (∫ t in (0:ℝ)..1, f t) - ∑ q ∈ Icc 1 B, ∑ a ∈ reduced q, interval f ρ q a := by
  have hA := arcs_measurable B ρ
  have hInt : IntegrableOn f (Set.Icc (0:ℝ) 1) :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  have hpart := integral_inter_add_sdiff hA hInt
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  rw [integral_indicator hA.compl,Measure.restrict_restrict hA.compl,Set.inter_comm]
  change (∫ t in Set.Icc (0:ℝ) 1 \ arcs B ρ, f t) = _
  rw [← exact_major B hB hρ hsep hf hper,eq_sub_iff_add_eq,add_comm]
  exact hpart


end
end GoldbachType2ExactWideArcIntegral
end

section
/-! A fixed-frequency twist cancels the complete translates of a periodic
prime packet. Reduced numerators leave exactly the omitted coarse grid. -/

open Finset MeasureTheory
open scoped Interval

namespace GoldbachType2SignedResonantArcs

noncomputable section

def centered (f : ℝ → ℂ) (r c : ℝ) : ℂ := ∫ t in (c-r)..(c+r), f t

def gridArc (f : ℝ → ℂ) (r : ℝ) (q a : ℕ) : ℂ := centered f r ((a : ℝ) / q)

theorem centered_translate (f : ℝ → ℂ) (r c y : ℝ) :
    centered f r (c+y) = centered (fun t => f (t+y)) r c := by
  unfold centered
  rw [intervalIntegral.integral_comp_add_right]
  congr 1 <;> ring

theorem centered_periodic {f : ℝ → ℂ} (hf : Function.Periodic f 1) (r : ℝ) :
    Function.Periodic (centered f r) 1 := by
  intro c
  have he : (fun t => f (t+1)) = f := funext hf
  rw [centered_translate,he]

theorem centered_twisted {f : ℝ → ℂ} {δ : ℝ} {z : ℂ}
    (h : ∀ t, f (t+δ) = z * f t) (r c : ℝ) :
    centered f r (c+δ) = z * centered f r c := by
  rw [centered_translate]
  unfold centered
  simp_rw [h,intervalIntegral.integral_const_mul]

theorem complete_resonant_grid_zero {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {f : ℝ → ℂ} (hf : Function.Periodic f 1) {z : ℂ} (hz : z ≠ 1)
    (h : ∀ t, f (t+1/(p : ℝ)) = z * f t) (r : ℝ) :
    (∑ a ∈ (range (p*q)).filter (fun a => a.Coprime q), gridArc f r (p*q) a) = 0 := by
  classical
  let d := p*q
  let S := (range d).filter fun a => a.Coprime q
  let shift := fun a : ℕ => (a+q)%d
  have hd : 0 < d := Nat.mul_pos hp hq
  have hP : 0 < (p:ℝ) := by exact_mod_cast hp
  have hQ : 0 < (q:ℝ) := by exact_mod_cast hq
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  have shift_mod (a : ℕ) : shift a % q = a % q := by
    dsimp [shift]
    rw [Nat.mod_mod_of_dvd _ (show q ∣ d by exact dvd_mul_left q p)]
    simp
  have coprime_shift (a : ℕ) : (shift a).Coprime q ↔ a.Coprime q := by
    change Nat.gcd (shift a) q = 1 ↔ Nat.gcd a q = 1
    rw [Nat.gcd_comm (shift a) q, Nat.gcd_comm a q, Nat.gcd_rec q (shift a), Nat.gcd_rec q a, shift_mod]
  have himg : S.image shift ⊆ S := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd), (coprime_shift b).mpr (mem_filter.mp hb).2⟩
  have hinj : Set.InjOn shift S := by
    intro a ha b hb hEq
    have hEq' : a+q ≡ b+q [MOD d] := hEq
    have hab := Nat.ModEq.add_right_cancel' q hEq'
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ha).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hb).1)] using hab
  have hperm : S.image shift = S := eq_of_subset_of_card_le himg (by rw [card_image_of_injOn hinj])
  have move (a : ℕ) : gridArc f r d (shift a) = z * gridArc f r d a := by
    have hs : ((a : ℝ) + q) = (shift a : ℝ) + (d : ℝ)*(((a+q)/d : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div (a+q) d).symm
    have hqD : (q:ℝ)/d = 1/(p:ℝ) := by
      push_cast [d]
      field_simp
    have hs' : (shift a : ℝ)/d + (((a+q)/d : ℕ) : ℝ) = (a : ℝ)/d + 1/(p:ℝ) := by
      rw [← hqD, ← add_div]
      field_simp
      linarith
    have hper (c : ℝ) : centered f r (c + (((a+q)/d : ℕ) : ℝ)) = centered f r c := by
      simpa only [mul_one] using (centered_periodic hf r).nat_mul ((a+q)/d) c
    unfold gridArc
    rw [← hper ((shift a : ℝ)/d),hs',centered_twisted h]
  let s : ℂ := ∑ a ∈ S, gridArc f r d a
  have hs : s = z*s := by
    calc
      s = ∑ a ∈ S.image shift, gridArc f r d a := by rw [hperm]
      _ = ∑ a ∈ S, gridArc f r d (shift a) := sum_image hinj
      _ = z*s := by
        unfold s
        rw [mul_sum]
        exact sum_congr rfl fun a _ => move a
  by_contra! hne
  change s ≠ 0 at hne
  apply hz
  apply mul_right_cancel₀ hne
  simpa using hs.symm

theorem reduced_add_omitted_eq_complete {p q : ℕ} (hp : p.Prime) (hq : 0<q) (hc : p.Coprime q)
    (f : ℝ → ℂ) (r : ℝ) :
    (∑ a ∈ (range (p*q)).filter (fun a => a.Coprime (p*q)), gridArc f r (p*q) a) +
      (∑ b ∈ (range q).filter (fun b => b.Coprime q), gridArc f r q b) =
        ∑ a ∈ (range (p*q)).filter (fun a => a.Coprime q), gridArc f r (p*q) a := by
  classical
  let d := p*q
  let full := (range d).filter (fun a => a.Coprime q)
  let reduced := (range d).filter (fun a => a.Coprime d)
  let omitted := (range d).filter (fun a => a.Coprime q ∧ p ∣ a)
  have hr : full.filter (fun a => a.Coprime p) = reduced := by
    ext a
    simp only [full,reduced,d,mem_filter,Nat.coprime_mul_iff_right]
    tauto
  have ho : full.filter (fun a => ¬ a.Coprime p) = omitted := by
    ext a
    simp only [full,omitted,mem_filter]
    rw [show a.Coprime p ↔ ¬ p ∣ a from by rw [Nat.coprime_comm]; exact hp.coprime_iff_not_dvd]
    tauto
  have hz' : (∑ a ∈ reduced, gridArc f r d a) + (∑ a ∈ omitted, gridArc f r d a) =
      ∑ a ∈ full, gridArc f r d a := by
    rw [← hr,← ho,sum_filter_add_sum_filter_not]
  have himg : omitted = ((range q).filter (fun b => b.Coprime q)).image (fun b => p*b) := by
    ext a
    simp only [omitted,mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨ha,hcop,b,rfl⟩
      refine ⟨b,⟨Nat.lt_of_mul_lt_mul_left ha,?_⟩,rfl⟩
      exact (Nat.coprime_mul_iff_left.mp hcop).2
    · rintro ⟨b,⟨hb,hcop⟩,rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_left hb hp.pos,Nat.coprime_mul_iff_left.mpr ⟨hc,hcop⟩,dvd_mul_right _ _⟩
  have hfin : (∑ a ∈ omitted, gridArc f r d a) =
      ∑ b ∈ (range q).filter (fun b => b.Coprime q), gridArc f r q b := by
    have hinj : Function.Injective (fun b : ℕ => p*b) := fun _ _ hEq => Nat.eq_of_mul_eq_mul_left hp.pos hEq
    rw [himg,sum_image hinj.injOn]
    refine sum_congr rfl fun a _ => ?_
    unfold gridArc
    congr 1
    have hpn : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hqn : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    push_cast [d]
    field_simp
  rw [hfin] at hz'
  exact hz'

theorem reduced_resonant_grid {p q : ℕ} (hp : p.Prime) (hq : 0 < q) (hc : p.Coprime q)
    {f : ℝ → ℂ} (hf : Function.Periodic f 1) {z : ℂ} (hz : z ≠ 1)
    (h : ∀ t, f (t+1/(p : ℝ)) = z * f t) (r : ℝ) :
    (∑ a ∈ (range (p*q)).filter (fun a => a.Coprime (p*q)), gridArc f r (p*q) a) =
      -(∑ b ∈ (range q).filter (fun b => b.Coprime q), gridArc f r q b) := by
  have he := reduced_add_omitted_eq_complete hp hq hc f r
  rw [complete_resonant_grid_zero hp.pos hq hf hz h r] at he
  exact eq_neg_of_add_eq_zero_left he

open DyadicMixedB4Fourier

def twist (p n : ℕ) (G : ℝ → ℂ) (t : ℝ) : ℂ := G ((p:ℝ)*t) * mode (-(n:ℤ)) t

theorem twist_periodic (p n : ℕ) {G : ℝ → ℂ} (hG : Function.Periodic G 1) :
    Function.Periodic (twist p n G) 1 := by
  intro t
  unfold twist
  rw [mul_add, mul_one, periodic_mode (-(n:ℤ)) t]
  have h := (hG.nat_mul p) ((p:ℝ)*t)
  simpa only [mul_one] using congrArg (fun z => z * mode (-(n:ℤ)) t) h

theorem twist_multiplier {p n : ℕ} (hp : 0 < p) {G : ℝ → ℂ} (hG : Function.Periodic G 1) (t : ℝ) :
    twist p n G (t+1/(p:ℝ)) = mode (-(n:ℤ)) (1/(p:ℝ)) * twist p n G t := by
  have hPn : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hone : (p:ℝ)*(1/(p:ℝ)) = 1 := by field_simp
  unfold twist
  rw [mul_add,hone,hG,GoldbachTransitionSquare.mode_translate]
  ring

theorem twist_multiplier_ne_one {p n : ℕ} (hp : 0 < p) (hn : ¬ p ∣ n) :
    mode (-(n:ℤ)) (1/(p:ℝ)) ≠ 1 := by
  intro h
  unfold mode frequency at h
  obtain ⟨m,hm⟩ := Complex.exp_eq_one_iff.mp h
  have he := congrArg Complex.im hm
  have hPr : 0 < (p:ℝ) := by exact_mod_cast hp
  norm_num [Complex.mul_im,Complex.mul_re] at he
  have he' : (2*Real.pi)* (-(n:ℝ)/(p:ℝ)) = (2*Real.pi)*(m:ℝ) := by linear_combination he
  have hz : -(n:ℝ)/(p:ℝ) = (m:ℝ) := mul_left_cancel₀ (by positivity : (2*Real.pi:ℝ) ≠ 0) he'
  have hI : -(n:ℤ) = (p:ℤ)*(m:ℤ) := by
    exact_mod_cast (mul_comm (m:ℝ) (p:ℝ) ▸ (div_eq_iff hPr.ne').mp hz)
  have hI' : (p:ℤ) ∣ (n:ℤ) := ⟨-m,by rw [mul_neg]; omega⟩
  exact hn (Int.natCast_dvd_natCast.mp hI')

theorem reduced_resonant_twist {p q n : ℕ} (hp : p.Prime) (hq : 0 < q) (hc : p.Coprime q)
    (hn : ¬ p ∣ n) {G : ℝ → ℂ} (hG : Function.Periodic G 1) (r : ℝ) :
    (∑ a ∈ (range (p*q)).filter (fun a => a.Coprime (p*q)), gridArc (twist p n G) r (p*q) a) =
      -(∑ b ∈ (range q).filter (fun b => b.Coprime q), gridArc (twist p n G) r q b) :=
  reduced_resonant_grid hp hq hc (twist_periodic p n hG)
    (twist_multiplier_ne_one hp.pos hn) (twist_multiplier hp.pos hG) r


end
end GoldbachType2SignedResonantArcs
end

section
/-! Equal prime cofactors contribute a power saving after the prescribed wide
arcs are removed. The main bound below is independent of packet degree. -/

open Finset MeasureTheory DyadicMixedB4Fourier GoldbachType2SignedResonantArcs
  GoldbachType2ExactWideArcIntegral GoldbachType2DyadicArcBudget GoldbachType2FareyShellEnergy
open scoped Interval

namespace GoldbachType2DiagonalArcRemoval

noncomputable section

def masked (B : ℕ) (ρ : ℝ) (p n : ℕ) (G : ℝ → ℂ) : ℂ :=
  ∫ t in (0:ℝ)..1, (arcs B ρ)ᶜ.indicator (twist p n G) t

def packetMass (G : ℝ → ℂ) : ℝ := baseMass fun t => ‖G t‖

def constants (B : ℕ) (ρ : ℝ) (p : ℕ) : ℝ :=
  48*(B:ℝ)*ρ+6*((Nat.log 2 B+1:ℕ):ℝ)/(p:ℝ)

theorem continuous_twist (p n : ℕ) {G : ℝ → ℂ} (hG : Continuous G) :
    Continuous (twist p n G) :=
  (hG.comp (continuous_const.mul continuous_id)).mul (continuous_mode _)

theorem norm_twist (p n : ℕ) (G : ℝ → ℂ) (t : ℝ) :
    ‖twist p n G t‖ = ‖G ((p:ℝ)*t)‖ := by
  simp [twist,GoldbachTransitionSquare.mode_norm_one]

set_option maxHeartbeats 600000 in
theorem full_twist_zero {p n : ℕ} (hp : 0<p) (hn : ¬p∣n) {G : ℝ → ℂ}
    (hGper : Function.Periodic G 1) : (∫ t in (0:ℝ)..1, twist p n G t) = 0 := by
  let f := twist p n G
  let δ := 1/(p:ℝ)
  let z := mode (-(n:ℤ)) δ
  have hz : z ≠ 1 := twist_multiplier_ne_one hp hn
  have hf := twist_periodic p n hGper
  have hshift := intervalIntegral.integral_comp_add_right f δ (a := 0) (b := 1)
  have hper := hf.intervalIntegral_add_eq δ 0
  simp only [zero_add] at hshift hper
  rw [add_comm (1:ℝ) δ,hper] at hshift
  have hmult : (fun t => f (t+δ)) = (fun t => z*f t) := by
    funext t
    exact twist_multiplier hp hGper t
  change (∫ t in (0:ℝ)..1, (fun t => f (t+δ)) t) = _ at hshift
  rw [hmult,intervalIntegral.integral_const_mul] at hshift
  let s := ∫ t in (0:ℝ)..1, f t
  have hs : z*s = 1*s := hshift.trans (one_mul s).symm
  change s = 0
  by_contra hne
  exact hz (mul_right_cancel₀ hne hs)

theorem full_scaled_mass {p : ℕ} (hp : 0<p) {g : ℝ → ℝ} (hg : Continuous g)
    (hgper : Function.Periodic g 1) :
    (∫ t in (0:ℝ)..1, g ((p:ℝ)*t)) = baseMass g := by
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [intervalIntegral.integral_comp_mul_left g hp',smul_eq_mul,mul_zero,mul_one]
  have h := hgper.intervalIntegral_add_zsmul_eq (p:ℤ) (0:ℝ) (fun a b => hg.intervalIntegrable a b)
  simp only [zero_add,zsmul_eq_mul,mul_one,Int.cast_natCast] at h
  rw [h,←mul_assoc,inv_mul_cancel₀ hp',one_mul]
  rfl

theorem masked_le_mass {p : ℕ} (hp : 0<p) (n B : ℕ) (ρ : ℝ) {G : ℝ → ℂ}
    (hG : Continuous G) (hGper : Function.Periodic G 1) : ‖masked B ρ p n G‖ ≤ packetMass G := by
  have hA := (arcs_measurable B ρ).compl
  let f := twist p n G
  let g := fun t => ‖G t‖
  have hg := hG.norm
  have hgper : Function.Periodic g 1 := fun t => congrArg norm (hGper t)
  have hf := continuous_twist p n hG
  have hi : IntervalIntegrable ((arcs B ρ)ᶜ.indicator f) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hf.intervalIntegrable 0 1)).indicator hA
  have hI : Continuous (fun t => g ((p:ℝ)*t)) := hg.comp (continuous_const.mul continuous_id)
  unfold masked
  calc
    _ ≤ ∫ t in (0:ℝ)..1, ‖(arcs B ρ)ᶜ.indicator f t‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0:ℝ)..1, g ((p:ℝ)*t) := by
      apply intervalIntegral.integral_mono_on zero_le_one hi.norm (hI.intervalIntegrable 0 1)
      intro t _
      by_cases h : t∈(arcs B ρ)ᶜ
      · rw [Set.indicator_of_mem h]
        exact (norm_twist p n G t).le
      · rw [Set.indicator_of_notMem h,norm_zero]
        exact norm_nonneg _
    _ = _ := full_scaled_mass hp hg hgper

def denIntegral (p n q : ℕ) (ρ : ℝ) (G : ℝ → ℂ) : ℂ :=
  ∑ a ∈ reduced q, interval (twist p n G) ρ q a

theorem den_norm_le (p n q : ℕ) (hq : 0<q) {ρ : ℝ} (hρ : 0≤ρ) (G : ℝ → ℂ) :
    ‖denIntegral p n q ρ G‖ ≤ denMass p ρ (fun t => ‖G t‖) q := by
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hr := div_nonneg hρ hq'.le
  unfold denIntegral denMass
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  unfold interval arcMass
  refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans_eq ?_
  simp_rw [norm_twist]

theorem nonresonant_norm_bound {p n B : ℕ} (hp : 0<p) (hB : 0<B)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 1≤q ∧ q≤B ∧ q.Coprime p) {ρ : ℝ} (hρ : 0≤ρ)
    {G : ℝ → ℂ} (hG : Continuous G) (hGper : Function.Periodic G 1) :
    ‖∑ q ∈ Q, denIntegral p n q ρ G‖ ≤ constants B ρ p * packetMass G := by
  refine (norm_sum_le _ _).trans ((sum_le_sum fun q hq => den_norm_le p n q (hQ q hq).1 hρ G).trans ?_)
  exact denominator_budget p B hp hB Q hQ hρ hG.norm (fun _ => norm_nonneg _)
    (fun t => congrArg norm (hGper t))

theorem resonant_index_set {p B : ℕ} (hp : p.Prime) :
    ((Icc 1 B).filter fun q => ¬q.Coprime p) =
      (Icc 1 (B/p)).image (fun j => p*j) := by
  ext q
  simp only [mem_filter,mem_Icc,mem_image]
  have hcop : ¬q.Coprime p ↔ p∣q := by
    rw [Nat.coprime_comm,hp.coprime_iff_not_dvd,not_not]
  rw [hcop]
  constructor
  · rintro ⟨⟨hq0,hqB⟩,j,rfl⟩
    have hj0 : 1≤j := by
      by_contra! hh
      have hj : j=0 := by omega
      simp [hj] at hq0
    exact ⟨j,⟨hj0,(Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [mul_comm] using hqB)⟩,rfl⟩
  · rintro ⟨j,⟨hj0,hjB⟩,rfl⟩
    refine ⟨⟨Nat.mul_pos hp.pos hj0,?_⟩,dvd_mul_right _ _⟩
    simpa [mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hjB

theorem resonant_denom {p n j : ℕ} (hp : p.Prime) (hj : 0<j) (hcop : p.Coprime j)
    (hn : ¬p∣n) (ρ : ℝ) {G : ℝ → ℂ} (hGper : Function.Periodic G 1) :
    denIntegral p n (p*j) ρ G = -denIntegral p n j (ρ/(p:ℝ)) G := by
  have h := reduced_resonant_twist hp hj hcop hn hGper (ρ/((p*j:ℕ):ℝ))
  have hdiv : (ρ/(p:ℝ))/(j:ℝ) = ρ/((p*j:ℕ):ℝ) := by rw [div_div,Nat.cast_mul]
  unfold denIntegral interval
  rw [hdiv]
  exact h

theorem resonant_norm_bound {p n B : ℕ} (hp : p.Prime) (hB : 0<B) (hsize : B < p*p)
    (hn : ¬p∣n) {ρ : ℝ} (hρ : 0≤ρ) {G : ℝ → ℂ} (hG : Continuous G)
    (hGper : Function.Periodic G 1) :
    ‖∑ q ∈ (Icc 1 B).filter (fun q => ¬q.Coprime p), denIntegral p n q ρ G‖ ≤
      constants B ρ p * packetMass G := by
  have hp' : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hp1 : (1:ℝ)≤p := by exact_mod_cast hp.pos
  have hK : ∀ j ∈ Icc 1 (B/p), 1≤j ∧ j≤B/p ∧ j.Coprime p := by
    intro j hj
    obtain ⟨h0,h1⟩ := mem_Icc.mp hj
    have hprod := (Nat.le_div_iff_mul_le hp.pos).mp h1
    have hlt : j<p := by
      by_contra! hc
      have h := Nat.mul_le_mul_right p hc
      omega
    refine ⟨h0,h1, (hp.coprime_iff_not_dvd.mpr ?_).symm⟩
    intro h
    exact (not_le_of_gt hlt) (Nat.le_of_dvd h0 h)
  have himg := resonant_index_set (B:=B) hp
  have hinj : Function.Injective (fun j : ℕ => p*j) := fun _ _ he => Nat.mul_left_cancel hp.pos he
  rw [himg,sum_image hinj.injOn]
  have hfun (j : ℕ) (hj : j ∈ Icc 1 (B/p)) :
      denIntegral p n (p*j) ρ G = -denIntegral p n j (ρ/(p:ℝ)) G :=
    resonant_denom hp (hK j hj).1 (hK j hj).2.2.symm hn ρ hGper
  rw [sum_congr rfl hfun, sum_neg_distrib, norm_neg]
  have hρ' : 0≤ρ/(p:ℝ) := div_nonneg hρ hp'.le
  by_cases hk : 0<B/p
  · refine (nonresonant_norm_bound hp.pos hk _ hK hρ' hG hGper).trans ?_
    apply mul_le_mul_of_nonneg_right _ (baseMass_nonneg (fun _ => norm_nonneg _))
    unfold constants
    have hdiv : ((B/p:ℕ):ℝ)≤B := by exact_mod_cast Nat.div_le_self B p
    have hlog : Nat.log 2 (B/p)≤Nat.log 2 B :=
      Nat.le_log_of_pow_le (by norm_num) ((Nat.pow_log_le_self 2 hk.ne').trans (Nat.div_le_self B p))
    have hlog' : ((Nat.log 2 (B/p)+1:ℕ):ℝ)≤((Nat.log 2 B+1:ℕ):ℝ) := by exact_mod_cast Nat.add_le_add_right hlog 1
    have hρle : ρ/(p:ℝ)≤ρ := (div_le_iff₀ hp').mpr (le_mul_of_one_le_right hρ hp1)
    gcongr
  · have hzero : B/p=0 := Nat.eq_zero_of_not_pos hk
    rw [hzero]
    simp only [Icc_eq_empty_of_lt (by decide : (0:ℕ)<1),sum_empty,norm_zero]
    exact mul_nonneg (by unfold constants; positivity) (baseMass_nonneg (fun _ => norm_nonneg _))

theorem masked_signed_row_bound {p n B : ℕ} (hp : p.Prime) (hB : 0<B) (hsize : B < p*p)
    (hn : ¬p∣n) {ρ : ℝ} (hρ : 0≤ρ) (hsep : 2*(B:ℝ)*ρ<1)
    {G : ℝ → ℂ} (hG : Continuous G) (hGper : Function.Periodic G 1) :
    ‖masked B ρ p n G‖ ≤ 2*constants B ρ p * packetMass G := by
  unfold masked
  rw [exact_deep B hB hρ hsep (continuous_twist p n hG) (twist_periodic p n hGper),
    full_twist_zero hp.pos hn hGper,zero_sub,norm_neg]
  change ‖∑ q ∈ Icc 1 B, denIntegral p n q ρ G‖ ≤ _
  let Q : Finset ℕ := Icc 1 B
  have hs := (sum_filter_add_sum_filter_not Q (fun q => q.Coprime p) (fun q => denIntegral p n q ρ G)).symm
  rw [hs]
  have hl : ‖∑ q ∈ Q.filter (fun q => q.Coprime p), denIntegral p n q ρ G‖ ≤
      constants B ρ p*packetMass G := nonresonant_norm_bound hp.pos hB _
    (fun q hq => ⟨(mem_Icc.mp (mem_filter.mp hq).1).1,
      (mem_Icc.mp (mem_filter.mp hq).1).2,(mem_filter.mp hq).2⟩) hρ hG hGper
  have hr := resonant_norm_bound hp hB hsize hn hρ hG hGper
  exact (norm_add_le ..).trans ((add_le_add hl hr).trans_eq (by ring))

theorem packetMass_nonneg (G : ℝ → ℂ) : 0 ≤ packetMass G :=
  baseMass_nonneg fun _ => norm_nonneg _

theorem masked_prime_sum_bound (n B K : ℕ) (hB : 0<B) {ρ : ℝ} (hρ : 0≤ρ)
    (hsep : 2*(B:ℝ)*ρ<1) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ K<p ∧ B<p*p) (G : ℕ → ℝ → ℂ)
    (hG : ∀ p ∈ P, Continuous (G p)) (hGper : ∀ p ∈ P, Function.Periodic (G p) 1) :
    ‖∑ p ∈ P, masked B ρ p n (G p)‖ ≤
      (∑ p ∈ P.filter (fun p => p∣n), packetMass (G p)) +
        2*constants B ρ (K+1) * ∑ p ∈ P, packetMass (G p) := by
  let A := P.filter fun p => p∣n
  let D := P.filter fun p => ¬p∣n
  let W := 2*constants B ρ (K+1)
  have hW : 0≤W := by dsimp [W,constants]; positivity
  have heq : (∑ p ∈ P, masked B ρ p n (G p)) =
      (∑ p ∈ A, masked B ρ p n (G p)) + ∑ p ∈ D, masked B ρ p n (G p) :=
    (sum_filter_add_sum_filter_not P (fun p => p∣n) (fun p => masked B ρ p n (G p))).symm
  have hl : ‖∑ p ∈ A, masked B ρ p n (G p)‖ ≤ ∑ p ∈ A, packetMass (G p) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
    have hp' := (mem_filter.mp hp).1
    exact masked_le_mass (hP p hp').1.pos n B ρ (hG p hp') (hGper p hp')
  have hr : ‖∑ p ∈ D, masked B ρ p n (G p)‖ ≤ W*∑ p ∈ P, packetMass (G p) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ p ∈ D, W*packetMass (G p) := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hp',hpn⟩ := mem_filter.mp hp
        obtain ⟨hPrime,hK,hsize⟩ := hP p hp'
        refine (masked_signed_row_bound hPrime hB hsize hpn hρ hsep (hG p hp') (hGper p hp')).trans ?_
        apply mul_le_mul_of_nonneg_right _ (packetMass_nonneg (G p))
        have hK' : (0:ℝ)<((K+1:ℕ):ℝ) := by positivity
        have hp0 : ((K+1:ℕ):ℝ)≤p := by exact_mod_cast hK
        have hdiv : 6*((Nat.log 2 B+1:ℕ):ℝ)/(p:ℝ)≤6*((Nat.log 2 B+1:ℕ):ℝ)/((K+1:ℕ):ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hK' hp0
        unfold W constants
        linarith
      _ = W * ∑ p ∈ D, packetMass (G p) := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun p _ _ => packetMass_nonneg (G p))) hW
  rw [heq]
  exact (norm_add_le ..).trans (add_le_add hl hr)


end
end GoldbachType2DiagonalArcRemoval
end

section
/-! Application of the degree-free signed row estimate to the actual
Vaughan-band coefficients used by the B23 and B33 masks. -/

open Finset MeasureTheory DyadicMixedB4Fourier GoldbachTransitionSquare
  GoldbachType2DiagonalArcRemoval GoldbachType2SignedResonantArcs
open scoped Interval

namespace GoldbachType2ActualDiagonal

noncomputable section

def packetCoeff (U L B p a : ℕ) : ℂ :=
  if L<a ∧ a≤B ∧ U<p then ((lowMoebiusWeight U a * Real.log p : ℝ) : ℂ) else 0

def packet (n U L B p : ℕ) (t : ℝ) : ℂ :=
  ∑ a ∈ range (n/p+1), packetCoeff U L B p a * mode (a:ℤ) t

def packetPair (n U L B L' B' p : ℕ) (t : ℝ) : ℂ :=
  packet n U L B p t * packet n U L' B' p t

def primesAbove (n K : ℕ) : Finset ℕ := (Icc 1 n).filter fun p => p.Prime ∧ K<p

def equalPrimeValue (n U L B L' B' Q K : ℕ) (ρ : ℝ) : ℂ :=
  ∑ p ∈ primesAbove n K, masked Q ρ p n (packetPair n U L B L' B' p)

theorem continuous_packet (n U L B p : ℕ) : Continuous (packet n U L B p) := by
  unfold packet
  exact continuous_finsetSum _ fun a _ => continuous_const.mul (continuous_mode (a:ℤ))

theorem periodic_packet (n U L B p : ℕ) : Function.Periodic (packet n U L B p) 1 := by
  intro t
  unfold packet
  exact sum_congr rfl fun a _ => congrArg (fun z => packetCoeff U L B p a*z) (periodic_mode (a:ℤ) t)

theorem continuous_packetPair (n U L B L' B' p : ℕ) : Continuous (packetPair n U L B L' B' p) :=
  (continuous_packet n U L B p).mul (continuous_packet n U L' B' p)

theorem periodic_packetPair (n U L B L' B' p : ℕ) :
    Function.Periodic (packetPair n U L B L' B' p) 1 := by
  intro t
  unfold packetPair
  rw [periodic_packet n U L B p t,periodic_packet n U L' B' p t]

theorem packetCoeff_le {n U L B p a : ℕ} {T : ℝ} (hT : 0≤T) (hp : p∈Icc 1 n)
    (ha : a≤n) (hdiv : ∀ a≤n, (a.divisors.card:ℝ)≤T) :
    ‖packetCoeff U L B p a‖ ≤ T*Real.log n := by
  obtain ⟨hp1,hpn⟩ := mem_Icc.mp hp
  have hp1' : (1:ℝ)≤p := by exact_mod_cast hp1
  have hn' : (1:ℝ)≤n := by exact_mod_cast hp1.trans hpn
  have hlog := Real.log_nonneg hp1'
  unfold packetCoeff
  split_ifs
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg hlog]
    exact mul_le_mul ((abs_lowMoebiusWeight_le U a).trans (hdiv a ha))
      (Real.log_le_log (zero_lt_one.trans_le hp1') (by exact_mod_cast hpn)) hlog hT
  · rw [norm_zero]
    exact mul_nonneg hT (Real.log_nonneg hn')

theorem packet_energy_bound (n U L B p : ℕ) {T : ℝ} (hT : 0≤T) (hp : p∈Icc 1 n)
    (hdiv : ∀ a≤n, (a.divisors.card:ℝ)≤T) :
    (∫ t in (0:ℝ)..1, ‖packet n U L B p t‖^2) ≤ ((n/p+1:ℕ):ℝ)*(T*Real.log n)^2 := by
  change (∫ t in (0:ℝ)..1, ‖∑ a ∈ range (n/p+1), packetCoeff U L B p a * mode (a:ℤ) t‖^2) ≤ _
  rw [parseval_real (n/p+1) (packetCoeff U L B p)]
  have ht : 0 ≤ T*Real.log n := mul_nonneg hT (Real.log_nonneg (by exact_mod_cast (mem_Icc.mp hp).1.trans (mem_Icc.mp hp).2))
  calc
    _ ≤ ∑ _a ∈ range (n/p+1), (T*Real.log n)^2 := by
      refine sum_le_sum fun a ha => ?_
      have hain : a≤n := (Nat.le_of_lt_succ (mem_range.mp ha)).trans (Nat.div_le_self n p)
      exact pow_le_pow_left₀ (norm_nonneg _) (packetCoeff_le hT hp hain hdiv) 2
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_range]

theorem packetPair_mass_bound (n U L B L' B' p : ℕ) {T : ℝ} (hT : 0≤T) (hp : p∈Icc 1 n)
    (hdiv : ∀ a≤n, (a.divisors.card:ℝ)≤T) :
    packetMass (packetPair n U L B L' B' p) ≤ ((n/p+1:ℕ):ℝ)*(T*Real.log n)^2 := by
  let f := packet n U L B p
  let g := packet n U L' B' p
  let en := ((n/p+1:ℕ):ℝ)*(T*Real.log n)^2
  have hf : Continuous f := continuous_packet ..
  have hg : Continuous g := continuous_packet ..
  have hi : IntervalIntegrable (fun t => ‖f t‖^2) volume 0 1 := (hf.norm.pow 2).intervalIntegrable 0 1
  have hj : IntervalIntegrable (fun t => ‖g t‖^2) volume 0 1 := (hg.norm.pow 2).intervalIntegrable 0 1
  have he := packet_energy_bound n U L B p hT hp hdiv
  have he' := packet_energy_bound n U L' B' p hT hp hdiv
  change packetMass (fun t => f t*g t) ≤ en
  calc
    _ ≤ ∫ t in (0:ℝ)..1, (1/2:ℝ)*(‖f t‖^2+‖g t‖^2) := by
      apply intervalIntegral.integral_mono_on zero_le_one
        ((hf.mul hg).norm.intervalIntegrable 0 1) ((hi.add hj).const_mul _)
      intro t _
      change ‖f t*g t‖ ≤ (1/2:ℝ)*(‖f t‖^2+‖g t‖^2)
      rw [norm_mul]
      nlinarith [sq_nonneg (‖f t‖-‖g t‖)]
    _ = (1/2:ℝ)*((∫ t in (0:ℝ)..1, ‖f t‖^2)+(∫ t in (0:ℝ)..1, ‖g t‖^2)) := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hi hj]
    _ ≤ _ := by
      have h := add_le_add he he'
      change (∫ t in (0:ℝ)..1, ‖f t‖^2)+(∫ t in (0:ℝ)..1, ‖g t‖^2) ≤ en+en at h
      linarith

theorem divisor_row_le {n p : ℕ} (hp : p∈Icc 1 n) :
    ((n/p+1:ℕ):ℝ) ≤ (2:ℝ)*n/p := by
  obtain ⟨h0,h1⟩ := mem_Icc.mp hp
  have hp' : (0:ℝ)<p := by exact_mod_cast h0
  have hpn : (p:ℝ)≤n := by exact_mod_cast h1
  have hx : ((n/p:ℕ):ℝ) ≤ (n:ℝ)/p := (le_div_iff₀ hp').mpr (by exact_mod_cast Nat.div_mul_le_self n p)
  have hy : (1:ℝ) ≤ (n:ℝ)/p := (le_div_iff₀ hp').mpr (by simpa using hpn)
  push_cast
  rw [mul_div_assoc]
  linarith

theorem packet_mass_total (n U L B L' B' K : ℕ) {T : ℝ} (hT : 0≤T)
    (hdiv : ∀ a≤n, (a.divisors.card:ℝ)≤T) :
    (∑ p ∈ primesAbove n K, packetMass (packetPair n U L B L' B' p)) ≤
      (2*(n:ℝ)*(1+Real.log n))*(T*Real.log n)^2 := by
  let W := (T*Real.log n)^2
  have hW : 0≤W := sq_nonneg _
  have key (p : ℕ) (hp : p∈primesAbove n K) :
      packetMass (packetPair n U L B L' B' p) ≤ (2*(n:ℝ)/p)*W :=
    (packetPair_mass_bound n U L B L' B' p hT (mem_filter.mp hp).1 hdiv).trans
      (mul_le_mul_of_nonneg_right (divisor_row_le (mem_filter.mp hp).1) hW)
  have sumInv : (∑ p ∈ Icc 1 n, (p:ℝ)⁻¹) ≤ 1+Real.log n := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log n
  calc
    _ ≤ ∑ p ∈ primesAbove n K, (2*(n:ℝ)/p)*W := sum_le_sum key
    _ ≤ ∑ p ∈ Icc 1 n, (2*(n:ℝ)/p)*W :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => mul_nonneg (by positivity) hW)
    _ = (2*(n:ℝ)*W)*(∑ p ∈ Icc 1 n, (p:ℝ)⁻¹) := by
      rw [mul_sum]
      exact sum_congr rfl fun p _ => by ring
    _ ≤ (2*(n:ℝ)*W)*(1+Real.log n) :=
      mul_le_mul_of_nonneg_left sumInv (mul_nonneg (by positivity) hW)
    _ = _ := by dsimp [W]; ring

theorem packet_mass_divisors (n U L B L' B' K : ℕ) (hn : 0<n) {T : ℝ} (hT : 0≤T)
    (hdiv : ∀ a≤n, (a.divisors.card:ℝ)≤T) :
    (∑ p ∈ (primesAbove n K).filter (fun p => p∣n), packetMass (packetPair n U L B L' B' p)) ≤
      (2*(n:ℝ)/((K+1:ℕ):ℝ)) * T * (T*Real.log n)^2 := by
  let A := (primesAbove n K).filter (fun p => p∣n)
  let W := (T*Real.log n)^2
  have hW : 0≤W := sq_nonneg _
  have hA : A ⊆ n.divisors := fun p hp => Nat.mem_divisors.mpr ⟨(mem_filter.mp hp).2,hn.ne'⟩
  have hcard : (A.card:ℝ)≤T := (by exact_mod_cast card_le_card hA : (A.card:ℝ)≤n.divisors.card).trans (hdiv n le_rfl)
  have key (p : ℕ) (hp : p∈A) : packetMass (packetPair n U L B L' B' p) ≤
      (2*(n:ℝ)/((K+1:ℕ):ℝ))*W := by
    obtain ⟨hh,_⟩ := mem_filter.mp hp
    obtain ⟨hpI,_,hK⟩ := mem_filter.mp hh
    have hK' : ((K+1:ℕ):ℝ)≤p := by exact_mod_cast hK
    have heq := (divisor_row_le hpI).trans
      (div_le_div_of_nonneg_left (by positivity : 0≤2*(n:ℝ)) (by positivity) hK')
    exact (packetPair_mass_bound n U L B L' B' p hT hpI hdiv).trans (mul_le_mul_of_nonneg_right heq hW)
  calc
    _ ≤ ∑ _p ∈ A, (2*(n:ℝ)/((K+1:ℕ):ℝ))*W := sum_le_sum key
    _ = (A.card:ℝ)*((2*(n:ℝ)/((K+1:ℕ):ℝ))*W) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ T*((2*(n:ℝ)/((K+1:ℕ):ℝ))*W) := mul_le_mul_of_nonneg_right hcard (mul_nonneg (by positivity) hW)
    _ = _ := by dsimp [W]; ring

theorem finite_equalPrime_bound (n U L B L' B' Q K : ℕ) (hn : 0<n) (hQ : 0<Q)
    (hK : Q < (K+1)*(K+1)) {ρ : ℝ} (hρ : 0≤ρ) (hsep : 2*(Q:ℝ)*ρ<1)
    {T : ℝ} (hT : 0≤T) (hdiv : ∀ a≤n, (a.divisors.card:ℝ)≤T) :
    ‖equalPrimeValue n U L B L' B' Q K ρ‖ ≤
      (2*(n:ℝ)/((K+1:ℕ):ℝ)) * T * (T*Real.log n)^2 +
      (2*constants Q ρ (K+1))*((2*(n:ℝ)*(1+Real.log n))*(T*Real.log n)^2) := by
  have hpK (p : ℕ) (hp : p∈primesAbove n K) : p.Prime ∧ K<p ∧ Q<p*p := by
    obtain ⟨_,hprime,hpK⟩ := mem_filter.mp hp
    exact ⟨hprime,hpK,hK.trans_le (Nat.mul_le_mul hpK hpK)⟩
  unfold equalPrimeValue
  refine (masked_prime_sum_bound n Q K hQ hρ hsep (primesAbove n K) hpK
      (packetPair n U L B L' B') (fun p _ => continuous_packetPair n U L B L' B' p)
      (fun p _ => periodic_packetPair n U L B L' B' p)).trans ?_
  exact add_le_add (packet_mass_divisors n U L B L' B' K hn hT hdiv)
      (mul_le_mul_of_nonneg_left (packet_mass_total n U L B L' B' K hT hdiv) (by unfold constants; positivity))

def centralEnd (n : ℕ) : ℕ := ⌊(n:ℝ)^(2/3:ℝ)⌋₊

def transitionPrimeCut (n : ℕ) : ℕ := ⌊(n:ℝ)^(7/12:ℝ)⌋₊

def radiusNumerator (n : ℕ) : ℕ := 256*cutoffB n*(Nat.log 2 (n+2))^2

def radius (n : ℕ) : ℝ := (radiusNumerator n:ℝ)/n

theorem arcs_eq_frozen (n : ℕ) :
    GoldbachType2ExactWideArcIntegral.arcs (cutoffB n) (radius n) = wide n (cutoffB n) (radiusNumerator n) := by
  ext t
  simp [GoldbachType2ExactWideArcIntegral.arcs,GoldbachType2FareyShellEnergy.center,wide,radius,div_div,
    mul_comm (n:ℝ)]

private theorem log2_le_four_log (n : ℕ) (hn : 2≤n) : (Nat.log 2 (n+2):ℝ) ≤ 4*Real.log n := by
  have hb := Real.natLog_le_logb (n+2) 2
  rw [Real.logb] at hb
  push_cast at hb
  have h2 : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hx : (2:ℝ)≤n := by exact_mod_cast hn
  have hs : (n:ℝ)+2 ≤ (n:ℝ)^2 := by
    nlinarith [mul_nonneg (show (0:ℝ)≤n-2 by linarith) (show (0:ℝ)≤n+1 by positivity)]
  have hl := Real.log_le_log (by positivity : 0<(n:ℝ)+2) hs
  norm_num [Real.log_pow] at hl
  have hd := (le_div_iff₀ (by linarith : 0<Real.log 2)).mp hb
  have hm := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 (n+2)))
  linarith

private theorem fixed_divisor_envelope : ∃ C : ℝ, 1≤C ∧ ∀ n m : ℕ, m≤n →
    (m.divisors.card:ℝ) ≤ C*(n:ℝ)^(1/240:ℝ) := by
  obtain ⟨C,hC,hdiv⟩ := divisorPower 240 (by decide)
  refine ⟨C^(1/240:ℝ),Real.one_le_rpow hC (by norm_num),?_⟩
  intro n m hmn
  by_cases hm : 0 < m
  · have hc0 : 0≤C := zero_le_one.trans hC
    have hmnR : (m:ℝ)≤n := by exact_mod_cast hmn
    have hs := (hdiv m hm).trans (mul_le_mul_of_nonneg_left hmnR hc0)
    have hr := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg m.divisors.card) 240) hs
      (show (0:ℝ)≤1/240 by norm_num)
    rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg m.divisors.card),
      Real.mul_rpow hc0 (Nat.cast_nonneg n)] at hr
    norm_num at hr
    exact hr
  · have hz : m=0 := by omega
    simp only [hz,Nat.divisors_zero,card_empty,Nat.cast_zero]
    positivity

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1800000 in
theorem eventual_equalPrime_saving : ∃ C : ℝ, 0<C ∧ ∃ N : ℕ,
    ∀ n ≥ N, ∀ U L A L' A' K : ℕ, cutoffL n≤K →
      ‖equalPrimeValue n U L A L' A' (cutoffB n) K (radius n)‖ ≤ C*(n:ℝ)^(31/40:ℝ) := by
  obtain ⟨D,hD,hdiv⟩ := fixed_divisor_envelope
  let C₀ : ℝ := 235929600
  let C₁ : ℝ := 96*C₀+12*961
  let C₂ : ℝ := (240*D)^2
  let C := 2*D*C₂+482*C₁*C₂
  refine ⟨C,by dsimp [C,C₁,C₀,C₂]; positivity, (1000000000:ℕ)^240,?_⟩
  intro n hn U L A L' A' K hK0
  have hn2 : 2≤n := le_trans
    ((show (2:ℕ)≤1000000000 by decide).trans (Nat.le_self_pow (by decide : (240:ℕ)≠0) _)) hn
  have hn1R : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hn0R : (0:ℝ)<n := zero_lt_one.trans_le hn1R
  let z := (n:ℝ)^(1/240:ℝ)
  have hz : 1≤z := Real.one_le_rpow hn1R (by norm_num)
  have hz0 : 0<z := zero_lt_one.trans_le hz
  have zp (a : ℕ) : z^a = (n:ℝ)^((a:ℝ)/240) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1
    ring
  have zm {a b : ℕ} (h : a≤b) : z^a≤z^b := pow_le_pow_right₀ hz h
  have z240 : z^240 = (n:ℝ) := by rw [zp]; norm_num
  have hzBig : (1000000000:ℝ)≤z := by
    by_contra! hh
    have h := pow_lt_pow_left₀ hh hz0.le (by decide : (240:ℕ)≠0)
    rw [z240] at h
    have hh' : (1000000000:ℝ)^240≤n := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using (Nat.cast_le (α:=ℝ)).mpr hn
    exact (not_lt_of_ge hh') h
  let Q := cutoffB n
  let ρ := radius n
  let T := D*z
  have hQ : 0 < Q := by
    change 1≤⌊(n:ℝ)^(1/3:ℝ)⌋₊
    exact (Nat.one_le_floor_iff ((n:ℝ)^(1/3:ℝ))).mpr (Real.one_le_rpow hn1R (by norm_num))
  have hQz : (Q:ℝ)≤z^80 := by
    have h := Nat.floor_le (show (0:ℝ)≤(n:ℝ)^(1/3:ℝ) by positivity)
    rw [zp]; norm_num
    exact h
  have hQn : Q≤n := by exact_mod_cast hQz.trans ((zm (by decide : 80≤240)).trans_eq z240)
  have hK : z^60 ≤ ((K+1:ℕ):ℝ) := by
    have h := (Nat.lt_floor_add_one ((n:ℝ)^(1/4:ℝ))).le
    rw [zp]; norm_num
    exact h.trans (by exact_mod_cast (Nat.add_le_add_right hK0 1))
  have hKlarge : Q < (K+1)*(K+1) := by
    have hQ60 : (Q:ℝ) ≤ z^80 := hQz
    have hs : z^80 < z^120 := pow_lt_pow_right₀ (by linarith) (by decide)
    have hmul := mul_le_mul hK hK (show 0≤z^60 by positivity) (by positivity : 0≤((K+1:ℕ):ℝ))
    have ht : (Q:ℝ) < ((K+1:ℕ):ℝ)*((K+1:ℕ):ℝ) :=
      hQ60.trans_lt (hs.trans_le (by rw [show z^120=z^60*z^60 by ring]; exact hmul))
    exact_mod_cast ht
  have hlog0 := Real.log_nonneg hn1R
  have hlog : Real.log n ≤ 240*z :=
    (Real.log_le_rpow_div (x:=(n:ℝ)) hn0R.le (by norm_num : (0:ℝ)<1/240)).trans_eq (by dsimp [z]; ring)
  have hlog2 : (Nat.log 2 (n+2):ℝ) ≤ 960*z := by linarith [log2_le_four_log n hn2]
  have hlogQ : ((Nat.log 2 Q+1:ℕ):ℝ) ≤ 961*z := by
    have hl0 : Nat.log 2 Q ≤ Nat.log 2 (n+2) :=
      Nat.le_log_of_pow_le (by norm_num) ((Nat.pow_log_le_self 2 hQ.ne').trans (hQn.trans (by omega)))
    have he : (Nat.log 2 Q:ℝ) <= (Nat.log 2 (n+2):ℝ) := by exact_mod_cast hl0
    push_cast
    linarith
  have hρ : 0≤ρ := by dsimp [ρ,radius]; positivity
  have hR : (Q:ℝ)*ρ ≤ C₀/z^78 := by
    have hB2 := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) Q) hQz 2
    have hl2 := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 (n+2))) hlog2 2
    calc
      _ = (256*(Q:ℝ)^2*(Nat.log 2 (n+2):ℝ)^2)/z^240 := by
        rw [z240]
        dsimp [ρ,radius,radiusNumerator,Q]
        push_cast
        ring
      _ ≤ (256*(z^80)^2*(960*z)^2)/z^240 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hB2 (by norm_num)) hl2 (by positivity) (by positivity)
      _ = _ := by dsimp [C₀]; field_simp; ring
  have hsep : 2*(Q:ℝ)*ρ<1 := by
    have hp : (1000000000:ℝ)≤z^78 := hzBig.trans (by simpa using zm (by decide : 1≤78))
    have hh : 2*C₀/z^78<1 := (div_lt_iff₀ (by positivity)).mpr (by dsimp [C₀]; linarith)
    calc
      2*(Q:ℝ)*ρ = 2*((Q:ℝ)*ρ) := by ring
      _ ≤ 2*(C₀/z^78) := mul_le_mul_of_nonneg_left hR (by norm_num)
      _ = 2*C₀/z^78 := by ring
      _ < 1 := hh
  have hc : 2*constants Q ρ (K+1) ≤ C₁/z^59 := by
    have ha : (Q:ℝ)*ρ ≤ C₀/z^59 := hR.trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (zm (by decide : 59≤78)))
    have hb : 12*((Nat.log 2 Q+1:ℕ):ℝ)/((K+1:ℕ):ℝ) ≤ (12*961)/z^59 := by
      calc
        _ ≤ 12*(961*z)/((K+1:ℕ):ℝ) := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlogQ (by norm_num)) (by positivity)
        _ ≤ 12*(961*z)/z^60 := div_le_div_of_nonneg_left (by positivity) (by positivity) hK
        _ = _ := by field_simp
    have hh := add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ)≤96)) hb
    have hlhs : 2*constants Q ρ (K+1) = 96*((Q:ℝ)*ρ)+12*((Nat.log 2 Q+1:ℕ):ℝ)/((K+1:ℕ):ℝ) := by
      unfold constants
      ring
    have hrhs : C₁/z^59 = 96*(C₀/z^59)+12*961/z^59 := by dsimp [C₁]; ring
    rwa [← hlhs,← hrhs] at hh
  have hT : 0≤T := by dsimp [T]; positivity
  have hTdiv (m : ℕ) (hm : m≤n) : (m.divisors.card:ℝ) ≤ T := hdiv n m hm
  have hW : (T*Real.log n)^2 ≤ C₂*z^4 := by
    have h := pow_le_pow_left₀ (mul_nonneg hT hlog0) (mul_le_mul_of_nonneg_left hlog hT) 2
    exact h.trans_eq (by dsimp [C₂,T]; ring)
  have htotal : (2*(n:ℝ)*(1+Real.log n))*(T*Real.log n)^2 ≤ 482*C₂*z^245 := by
    have hh : 1+Real.log n ≤ 241*z := by linarith
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hh (by positivity : 0≤2*(n:ℝ))) hW
      (sq_nonneg _) (by positivity : 0≤2*(n:ℝ)*(241*z))
    exact h.trans_eq (by rw [←z240]; ring)
  have hsingle : 2*(n:ℝ)/((K+1:ℕ):ℝ) ≤ 2*z^180 := by
    calc
      _ ≤ 2*(n:ℝ)/z^60 := div_le_div_of_nonneg_left (by positivity) (by positivity) hK
      _ = _ := by rw [←z240]; field_simp
  have hexception : (2*(n:ℝ)/((K+1:ℕ):ℝ))*T*(T*Real.log n)^2 ≤ 2*D*C₂*z^185 := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_right hsingle hT) hW (sq_nonneg _)
      (by positivity : 0≤(2*z^180)*T)
    exact h.trans_eq (by dsimp [T]; ring)
  have hmain := finite_equalPrime_bound n U L A L' A' Q K (by omega) hQ hKlarge hρ hsep hT hTdiv
  change _ ≤ C*(n:ℝ)^(31/40:ℝ)
  refine hmain.trans (le_trans (add_le_add hexception (mul_le_mul hc htotal (by positivity)
    (by dsimp [C₁,C₀]; positivity))) ?_)
  have hm : (C₁/z^59)*(482*C₂*z^245) = (482*C₁*C₂)*z^186 := by field_simp
  rw [hm]
  have hE : 2*D*C₂*z^185 ≤ 2*D*C₂*z^186 := mul_le_mul_of_nonneg_left (zm (by decide)) (by positivity)
  have hz186 : z^186=(n:ℝ)^(31/40:ℝ) := by rw [zp]; norm_num
  rw [←hz186]
  exact (add_le_add hE le_rfl).trans_eq (by dsimp [C]; ring)

def b33Diagonal (n : ℕ) : ℂ := equalPrimeValue n (cutoffU n) (cutoffB n) (centralEnd n)
  (cutoffB n) (centralEnd n) (cutoffB n) (cutoffL n) (radius n)

def b23Diagonal (n : ℕ) : ℂ := equalPrimeValue n (cutoffU n) (cutoffL n) (cutoffB n)
  (cutoffB n) (centralEnd n) (cutoffB n) (transitionPrimeCut n) (radius n)

theorem b23_b33_equalPrime_saving : ∃ C : ℝ, 0<C ∧ ∃ N : ℕ, ∀ n ≥ N,
    ‖b23Diagonal n‖ ≤ C*(n:ℝ)^(31/40:ℝ) ∧ ‖b33Diagonal n‖ ≤ C*(n:ℝ)^(31/40:ℝ) := by
  obtain ⟨C,hC,N,hN⟩ := eventual_equalPrime_saving
  refine ⟨C,hC,max N 1,?_⟩
  intro n hn
  have hn0 : N≤n := (le_max_left _ _).trans hn
  have h1 : (1:ℝ)≤n := by exact_mod_cast (le_max_right N 1).trans hn
  have hk : cutoffL n ≤ transitionPrimeCut n :=
    Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num))
  exact ⟨hN n hn0 _ _ _ _ _ _ hk,hN n hn0 _ _ _ _ _ _ le_rfl⟩


end
end GoldbachType2ActualDiagonal
end

section
/-! Bounded weighted removal of proper prime powers and small prime factors
from a Vaughan band, with the improvement needed for a band as long as n^(2/3). -/

open Finset MeasureTheory GoldbachTransitionSquare
open scoped Interval

namespace GoldbachType2SparsePrimeTrim

noncomputable section

def primePast (K b : ℕ) : ℝ := if K<b then primeWeight b else 0

def primeBefore (K b : ℕ) : ℝ := if b≤K then primeWeight b else 0

theorem abs_primePast_le (K b : ℕ) : |primePast K b| ≤ ArithmeticFunction.vonMangoldt b := by
  unfold primePast
  split_ifs
  · exact abs_primeWeight_le b
  · simp [ArithmeticFunction.vonMangoldt_nonneg]

theorem abs_primeBefore_le (K b : ℕ) : |primeBefore K b| ≤ ArithmeticFunction.vonMangoldt b := by
  unfold primeBefore
  split_ifs
  · exact abs_primeWeight_le b
  · simp [ArithmeticFunction.vonMangoldt_nonneg]

theorem band_diff (U L B K m : ℕ) :
    band U L B ArithmeticFunction.vonMangoldt m - band U L B (primePast K) m =
      band U L B properWeight m + band U L B (primeBefore K) m := by
  rw [band_prime_split U L B m]
  have hp : primeWeight = fun b => primePast K b + primeBefore K b := by
    funext b
    by_cases H : K<b
    · simp [primePast,primeBefore,H,not_le_of_gt H]
    · simp [primePast,primeBefore,H,le_of_not_gt H]
  rw [hp,band_add]
  ring

theorem inv_sqrt_sum (B : ℕ) : ∑ a ∈ Icc 1 B, (Real.sqrt (a:ℝ))⁻¹ ≤ 2*Real.sqrt B := by
  induction B with
  | zero => simp
  | succ B ih =>
      rw [show ∑ a ∈ Icc 1 B.succ, (Real.sqrt (a:ℝ))⁻¹ =
          (∑ a ∈ Icc 1 B, (Real.sqrt (a:ℝ))⁻¹)+(Real.sqrt (B.succ:ℝ))⁻¹ by
        exact sum_Icc_succ_top (by omega) _]
      have hp : 0<Real.sqrt (B.succ:ℝ) := Real.sqrt_pos.2 (by positivity)
      have hstep : (Real.sqrt (B.succ:ℝ))⁻¹ ≤ 2*(Real.sqrt (B.succ:ℝ)-Real.sqrt B) := by
        rw [← one_div,div_le_iff₀ hp]
        have h1 : (Real.sqrt (B.succ:ℝ))^2 = (B:ℝ)+1 := by
          rw [Real.sq_sqrt (by positivity)]; push_cast; ring
        have h2 : (Real.sqrt (B:ℝ))^2 = (B:ℝ) := Real.sq_sqrt (by positivity)
        nlinarith [sq_nonneg (Real.sqrt (B.succ:ℝ)-Real.sqrt B)]
      linarith

theorem proper_hyperbola_sqrt (n B : ℕ) (hn : 1≤n) :
    (∑ m ∈ Icc 1 n, ∑ a ∈ m.divisors, if a≤B then properWeight (m/a) else 0) ≤
      (4*Real.sqrt n*Real.sqrt B)*Real.log n := by
  rw [finite_divisor_hyperbola n (fun a b => if a≤B then properWeight b else 0)]
  let A := 2*Real.sqrt n*Real.log n
  have hln := Real.log_nonneg (show (1:ℝ)≤n by exact_mod_cast hn)
  have hA : 0≤A := by dsimp [A]; positivity
  have localBound (a : ℕ) (ha : a∈Icc 1 n) :
      (∑ b ∈ Icc 1 (n/a), properWeight b) ≤ A*(Real.sqrt (a:ℝ))⁻¹ := by
    obtain ⟨ha1,han⟩ := mem_Icc.mp ha
    have ha' : (0:ℝ)<a := by exact_mod_cast ha1
    have hapos : 1≤n/a := Nat.div_pos han ha1
    have hlog : Real.log ((n/a:ℕ):ℝ) ≤ Real.log n :=
      Real.log_le_log (by exact_mod_cast hapos) (by exact_mod_cast Nat.div_le_self n a)
    have hs : Real.sqrt ((n/a:ℕ):ℝ) ≤ Real.sqrt n / Real.sqrt a := by
      rw [← Real.sqrt_div' _ ha'.le]
      exact Real.sqrt_le_sqrt ((le_div_iff₀ ha').mpr (by exact_mod_cast Nat.div_mul_le_self n a))
    calc
      _ ≤ 2*Real.sqrt ((n/a:ℕ):ℝ)*Real.log ((n/a:ℕ):ℝ) := properWeight_sum_le (n/a) hapos
      _ ≤ 2*(Real.sqrt n / Real.sqrt a)*Real.log n := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) hlog
          (Real.log_nonneg (by exact_mod_cast hapos)) (by positivity)
      _ = _ := by dsimp [A]; ring
  calc
    _ ≤ ∑ a ∈ Icc 1 n, if a≤B then A*(Real.sqrt (a:ℝ))⁻¹ else 0 := by
      refine sum_le_sum fun a ha => ?_
      by_cases h : a≤B
      · simpa only [ite_eq_left h] using localBound a ha
      · simp [h]
    _ ≤ ∑ a ∈ Icc 1 B, A*(Real.sqrt (a:ℝ))⁻¹ := by
      rw [←sum_filter]
      exact sum_le_sum_of_subset_of_nonneg
        (fun a ha => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩)
        (fun _ _ _ => by positivity)
    _ = A*(∑ a ∈ Icc 1 B, (Real.sqrt (a:ℝ))⁻¹) := (mul_sum ..).symm
    _ ≤ A*(2*Real.sqrt B) := mul_le_mul_of_nonneg_left (inv_sqrt_sum B) hA
    _ = _ := by dsimp [A]; ring

theorem band_proper_l1_sqrt (n U L B : ℕ) (hn : 1≤n) {T : ℝ} (hT : 0≤T)
    (hdiv : ∀ a≤n, (a.divisors.card:ℝ)≤T) :
    ∑ m ∈ Icc 1 n, |band U L B properWeight m| ≤
      T*(4*Real.sqrt n*Real.sqrt B*Real.log n) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (proper_hyperbola_sqrt n B hn) hT)
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  rw [← Real.norm_eq_abs,band]
  refine (norm_sum_le _ _).trans ?_
  rw [sum_filter,mul_sum]
  refine sum_le_sum fun a ha => ?_
  have divBound := (abs_lowMoebiusWeight_le U a).trans
    (hdiv a ((Nat.le_of_dvd (mem_Icc.mp hm).1 (Nat.dvd_of_mem_divisors ha)).trans (mem_Icc.mp hm).2))
  by_cases hb : L < a ∧ a≤B ∧ U < m/a
  · simp only [ite_eq_left hb,ite_eq_left hb.2.1,norm_mul,Real.norm_eq_abs,
      abs_of_nonneg (properWeight_nonneg _)]
    exact mul_le_mul_of_nonneg_right divBound (properWeight_nonneg _)
  · simp only [ite_eq_right hb]
    split_ifs
    · exact mul_nonneg hT (properWeight_nonneg _)
    · simp

theorem band_proper_l2_sqrt (n U L B : ℕ) (hn : 1≤n) {T : ℝ} (hT : 0≤T)
    (hdiv : ∀ a≤n, (a.divisors.card:ℝ)≤T) :
    ∑ m ∈ range (n+1), (band U L B properWeight m)^2 ≤
      (T^2*Real.log n)*(T*(4*Real.sqrt n*Real.sqrt B*Real.log n)) := by
  have hparts : range (n+1) = insert 0 (Icc 1 n) := by
    ext m; simp only [mem_range,mem_insert,mem_Icc]; omega
  rw [hparts,sum_insert (by simp)]
  simp only [band,Nat.divisors_zero,filter_empty,sum_empty,zero_pow (by decide : 2 ≠ 0),zero_add]
  change (∑ m ∈ Icc 1 n, (band U L B properWeight m)^2) ≤ _
  have hlog := Real.log_nonneg (show (1:ℝ)≤n by exact_mod_cast hn)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (band_proper_l1_sqrt n U L B hn hT hdiv) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  rw [← sq_abs,sq]
  exact mul_le_mul_of_nonneg_right
    (band_uniform_bound n U L B m (mem_Icc.mp hm).2 hn hdiv abs_properWeight_le) (abs_nonneg _)

theorem band_before_eq_zero {m B K : ℕ} (U L : ℕ) (hm : B*K < m) :
    band U L B (primeBefore K) m = 0 := by
  unfold band
  refine sum_eq_zero fun a ha => ?_
  obtain ⟨had,_,hB,_⟩ := mem_filter.mp ha
  have hmul : (m/a)*a = m := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors had)
  have hn : ¬m/a≤K := by
    intro h
    have z := Nat.mul_le_mul hB h
    rw [mul_comm a (m/a),hmul] at z
    exact (not_le_of_gt hm) z
  simp only [primeBefore,ite_eq_right hn,mul_zero]

theorem band_before_l2 (n U L B K : ℕ) (hn : 1≤n) {T : ℝ}
    (hdiv : ∀ a≤n, (a.divisors.card:ℝ)≤T) :
    ∑ m ∈ range (n+1), (band U L B (primeBefore K) m)^2 ≤
      ((B*K+1:ℕ):ℝ)*(T^2*Real.log n)^2 := by
  let S := (range (n+1)).filter fun m => m≤B*K
  let V := (T^2*Real.log n)^2
  have hs : (∑ m ∈ range (n+1), (band U L B (primeBefore K) m)^2) =
      ∑ m ∈ S, (band U L B (primeBefore K) m)^2 := by
    unfold S
    rw [sum_filter]
    refine sum_congr rfl fun m hm => ?_
    by_cases ha : m≤B*K
    · simp [ha]
    · simp [ha,band_before_eq_zero U L (lt_of_not_ge ha)]
  have hcard : S.card ≤ B*K+1 := by
    have hS : S ⊆ range (B*K+1) := fun m hm => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hm).2)
    simpa using card_le_card hS
  rw [hs]
  calc
    _ ≤ ∑ _m ∈ S, V := by
      refine sum_le_sum fun m hm => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (band_uniform_bound n U L B m
        (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hm).1)) hn hdiv (abs_primeBefore_le K)) 2
    _ = (S.card:ℝ)*V := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)

def energy (n : ℕ) (w : ℕ → ℝ) : ℝ := ∑ m ∈ range (n+1), (w m)^2

theorem trim_l2 (n U L B K : ℕ) (hn : 1≤n) {T : ℝ} (hT : 0≤T)
    (hdiv : ∀ a≤n, (a.divisors.card:ℝ)≤T) :
    energy n (fun m => band U L B ArithmeticFunction.vonMangoldt m - band U L B (primePast K) m) ≤
      2*((T^2*Real.log n)*(T*(4*Real.sqrt n*Real.sqrt B*Real.log n)) +
        ((B*K+1:ℕ):ℝ)*(T^2*Real.log n)^2) := by
  unfold energy
  simp_rw [band_diff]
  calc
    _ ≤ ∑ m ∈ range (n+1), 2*((band U L B properWeight m)^2+(band U L B (primeBefore K) m)^2) := by
      refine sum_le_sum fun m _ => ?_
      nlinarith [sq_nonneg (band U L B properWeight m-band U L B (primeBefore K) m)]
    _ ≤ _ := by
      rw [←mul_sum,sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add (band_proper_l2_sqrt n U L B hn hT hdiv)
        (band_before_l2 n U L B K hn hdiv)) (by norm_num)

theorem pair_symm (s : Set ℝ) (n : ℕ) (u v : ℕ → ℝ) :
    pairIntegral s n u v = pairIntegral s n v u := by
  unfold pairIntegral
  simp only [mul_comm (fourierSum n u _) (fourierSum n v _)]

theorem pair_sub_left (s : Set ℝ) (hs : MeasurableSet s) (n : ℕ) (u u' v : ℕ → ℝ) :
    pairIntegral s n u v - pairIntegral s n u' v = pairIntegral s n (fun k => u k-u' k) v := by
  unfold pairIntegral
  rw [←intervalIntegral.integral_sub (integrable_pair s hs n u v) (integrable_pair s hs n u' v)]
  apply intervalIntegral.integral_congr
  intro t _
  by_cases ht : t∈s
  · simp only [Set.indicator_of_mem ht,fourierSum_sub]
    ring
  · simp only [Set.indicator_of_notMem ht,sub_zero]

theorem pair_perturbation (s : Set ℝ) (hs : MeasurableSet s) (n : ℕ) (u u' v v' : ℕ → ℝ) :
    pairIntegral s n u v - pairIntegral s n u' v' = pairIntegral s n (fun k => u k-u' k) v +
      pairIntegral s n (fun k => v k-v' k) u' := by
  calc
    _ = (pairIntegral s n u v-pairIntegral s n u' v) +
        (pairIntegral s n u' v-pairIntegral s n u' v') := by ring
    _ = _ := by
      rw [pair_sub_left s hs n u u' v,pair_symm s n u' v,pair_symm s n u' v',pair_sub_left s hs n]

theorem pair_norm_sqrt (s : Set ℝ) (hs : MeasurableSet s) (n : ℕ) {u v : ℕ → ℝ}
    {A B : ℝ} (hA0 : 0<A) (hB0 : 0<B) (hA : energy n u≤A) (hB : energy n v≤B) :
    ‖pairIntegral s n u v‖ ≤ Real.sqrt A*Real.sqrt B := by
  let ratio := Real.sqrt B/Real.sqrt A
  have ha := Real.sqrt_pos.2 hA0
  have hb := Real.sqrt_pos.2 hB0
  have hratio : 0<ratio := div_pos hb ha
  have h := pairIntegral_le_energy s hs n u v hratio
  refine h.trans (le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hA hratio.le) (mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr hratio.le))) (by norm_num)) ?_)
  apply le_of_eq
  calc
    (1/2:ℝ)*(ratio*A+ratio⁻¹*B) = (1/2:ℝ)*(ratio*(Real.sqrt A)^2 + ratio⁻¹*(Real.sqrt B)^2) := by
      rw [Real.sq_sqrt hA0.le,Real.sq_sqrt hB0.le]
    _ = _ := by unfold ratio; field_simp; ring

theorem pair_perturbation_sqrt (s : Set ℝ) (hs : MeasurableSet s) (n : ℕ) {u u' v v' : ℕ → ℝ}
    {A B : ℝ} (hA0 : 0<A) (hB0 : 0<B) (hu : energy n (fun k => u k-u' k) ≤ A)
    (hv : energy n (fun k => v k-v' k) ≤ A) (hu' : energy n u'≤B) (hv' : energy n v≤B) :
    ‖pairIntegral s n u v - pairIntegral s n u' v'‖ ≤ 2*Real.sqrt A*Real.sqrt B := by
  rw [pair_perturbation s hs n]
  exact (norm_add_le ..).trans ((add_le_add (pair_norm_sqrt s hs n hA0 hB0 hu hv')
    (pair_norm_sqrt s hs n hA0 hB0 hv hu')).trans_eq (by ring))


end
end GoldbachType2SparsePrimeTrim
end

section
/-! An explicit sublinear loss for trimming the two transition/core Vaughan
bands before resolving the equal-prime contributions. -/

open Finset MeasureTheory GoldbachTransitionSquare GoldbachType2SparsePrimeTrim
  GoldbachType2ActualDiagonal

namespace GoldbachType2TrimSaving

noncomputable section

private theorem divisor_envelope : ∃ D : ℝ, 1≤D ∧ ∀ n m : ℕ, m≤n →
    (m.divisors.card:ℝ) ≤ D*(n:ℝ)^(1/576:ℝ) := by
  obtain ⟨C,hC,hdiv⟩ := divisorPower 576 (by decide)
  refine ⟨C^(1/576:ℝ),Real.one_le_rpow hC (by norm_num),?_⟩
  intro n m hmn
  by_cases hm : 0 < m
  · have hc0 : 0≤C := zero_le_one.trans hC
    have hmnR : (m:ℝ)≤n := by exact_mod_cast hmn
    have hs := (hdiv m hm).trans (mul_le_mul_of_nonneg_left hmnR hc0)
    have hr := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg m.divisors.card) 576) hs
      (show (0:ℝ)≤1/576 by norm_num)
    rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg m.divisors.card),
      Real.mul_rpow hc0 (Nat.cast_nonneg n)] at hr
    norm_num at hr
    exact hr
  · have hz : m=0 := by omega
    simp only [hz,Nat.divisors_zero,card_empty,Nat.cast_zero]
    positivity

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1800000 in
theorem pair_trim_saving : ∃ C : ℝ, 0<C ∧ ∀ (s : Set ℝ), MeasurableSet s →
    ∀ (n U L B K L' B' K' : ℕ), 1≤n →
    (B:ℝ)≤(n:ℝ)^(2/3:ℝ) → (B':ℝ)≤(n:ℝ)^(2/3:ℝ) →
    ((B*K:ℕ):ℝ)≤(n:ℝ)^(11/12:ℝ) → ((B'*K':ℕ):ℝ)≤(n:ℝ)^(11/12:ℝ) →
    ‖pairIntegral s n (band U L B ArithmeticFunction.vonMangoldt) (band U L' B' ArithmeticFunction.vonMangoldt) -
      pairIntegral s n (band U L B (primePast K)) (band U L' B' (primePast K'))‖ ≤ C*(n:ℝ)^(31/32:ℝ) := by
  obtain ⟨D,hD,hDdiv⟩ := divisor_envelope
  let H : ℝ := 576*D^2
  let C₀ : ℝ := 2*(H*2304*D+2*H^2)
  let C₁ : ℝ := 2*H^2
  have hC₀ : 0<C₀ := by dsimp [C₀,H]; positivity
  have hC₁ : 0<C₁ := by dsimp [C₁,H]; positivity
  refine ⟨2*Real.sqrt C₀*Real.sqrt C₁,by positivity,?_⟩
  intro s hs n U L B K L' B' K' hn hB hB' hBK hBK'
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := zero_lt_one.trans_le hn1
  let z := (n:ℝ)^(1/576:ℝ)
  let T := D*z
  have hz : 1≤z := Real.one_le_rpow hn1 (by norm_num)
  have hz0 : 0<z := zero_lt_one.trans_le hz
  have zp (a : ℕ) : z^a = (n:ℝ)^((a:ℝ)/576) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hn0.le]
    congr 1
    ring
  have z576 : z^576 = (n:ℝ) := by rw [zp]; norm_num
  have z384 : z^384 = (n:ℝ)^(2/3:ℝ) := by rw [zp]; norm_num
  have z528 : z^528 = (n:ℝ)^(11/12:ℝ) := by rw [zp]; norm_num
  have z558 : z^558 = (n:ℝ)^(31/32:ℝ) := by rw [zp]; norm_num
  have hlog0 : 0≤Real.log n := Real.log_nonneg hn1
  have hlog := (Real.log_le_rpow_div (x:=(n:ℝ)) hn0.le (by norm_num : (0:ℝ)<1/576)).trans_eq
    (show (n:ℝ)^(1/576:ℝ)/(1/576:ℝ)=576*z by dsimp [z]; ring)
  have hsqrtn : Real.sqrt n = z^288 := by
    rw [show (n:ℝ)=(z^288)^2 by rw [←z576]; ring, Real.sqrt_sq (by positivity)]
  have hT : 0≤T := by dsimp [T]; positivity
  have hdiv (m : ℕ) (hm : m≤n) : (m.divisors.card:ℝ)≤T := hDdiv n m hm
  have hW0 : 0≤T^2*Real.log n := mul_nonneg (sq_nonneg _) hlog0
  have hW : T^2*Real.log n ≤ H*z^3 := by
    exact (mul_le_mul_of_nonneg_left hlog (sq_nonneg T)).trans_eq (by dsimp [H,T]; ring)
  have hW2 : (T^2*Real.log n)^2 ≤ H^2*z^6 :=
    (pow_le_pow_left₀ hW0 hW 2).trans_eq (by ring)
  have htotal (L B : ℕ) {w : ℕ → ℝ} (hw : ∀ b, |w b|≤ArithmeticFunction.vonMangoldt b) :
      energy n (band U L B w) ≤ C₁*z^582 := by
    have hnp : ((n+1:ℕ):ℝ) ≤ 2*z^576 := by
      push_cast
      rw [←z576]
      linarith [one_le_pow₀ hz (n := 576)]
    refine (band_l2 n U L B hn hdiv hw).trans ?_
    exact (mul_le_mul hnp hW2 (sq_nonneg _) (by positivity)).trans_eq (by dsimp [C₁]; ring)
  have hdrop (L B K : ℕ) (hB : (B:ℝ)≤(n:ℝ)^(2/3:ℝ)) (hBK : ((B*K:ℕ):ℝ)≤(n:ℝ)^(11/12:ℝ)) :
      energy n (fun m => band U L B ArithmeticFunction.vonMangoldt m-band U L B (primePast K) m) ≤ C₀*z^534 := by
    have hsqrtB : Real.sqrt B ≤ z^192 := by
      rw [←z384] at hB
      exact (Real.sqrt_le_sqrt hB).trans_eq (by
        rw [show z^384=(z^192)^2 by ring, Real.sqrt_sq (by positivity)])
    have hnB : ((B*K+1:ℕ):ℝ)≤2*z^528 := by
      have hb1 : ((B*K:ℕ):ℝ)≤z^528 := hBK.trans_eq z528.symm
      rw [Nat.cast_add,Nat.cast_one]
      linarith [one_le_pow₀ hz (n := 528)]
    have hP : T*(4*Real.sqrt n*Real.sqrt B*Real.log n) ≤ 2304*D*z^482 := by
      have h1 := mul_le_mul_of_nonneg_left hsqrtB (show 0≤4*Real.sqrt n by positivity)
      have h2 := mul_le_mul h1 hlog hlog0 (show 0≤4*Real.sqrt n*z^192 by positivity)
      exact (mul_le_mul_of_nonneg_left h2 hT).trans_eq (by rw [hsqrtn]; dsimp [T]; ring)
    have hL1 : (T^2*Real.log n)*(T*(4*Real.sqrt n*Real.sqrt B*Real.log n)) ≤ H*2304*D*z^534 := by
      have hmul := mul_le_mul hW hP (show 0≤T*(4*Real.sqrt n*Real.sqrt B*Real.log n) by positivity)
        (show 0≤H*z^3 by positivity)
      calc
        _ ≤ H*z^3*(2304*D*z^482) := hmul
        _ = H*2304*D*z^485 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (by decide)) (by positivity)
    have hL2 : ((B*K+1:ℕ):ℝ)*(T^2*Real.log n)^2 ≤ 2*H^2*z^534 :=
      (mul_le_mul hnB hW2 (sq_nonneg _) (by positivity)).trans_eq (by ring)
    refine (trim_l2 n U L B K hn hT hdiv).trans ?_
    exact (mul_le_mul_of_nonneg_left (add_le_add hL1 hL2) (by norm_num : (0:ℝ)≤2)).trans_eq (by dsimp [C₀]; ring)
  have hMang (b : ℕ) : |ArithmeticFunction.vonMangoldt b|≤ArithmeticFunction.vonMangoldt b :=
    (abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg).le
  refine (pair_perturbation_sqrt s hs n (by positivity : 0<C₀*z^534) (by positivity : 0<C₁*z^582)
    (hdrop L B K hB hBK) (hdrop L' B' K' hB' hBK') (htotal L B (abs_primePast_le K))
    (htotal L' B' hMang)).trans_eq ?_
  rw [Real.sqrt_mul hC₀.le,Real.sqrt_mul hC₁.le,
    show z^534=(z^267)^2 by ring,show z^582=(z^291)^2 by ring,
    Real.sqrt_sq (show 0≤z^267 by positivity),Real.sqrt_sq (show 0≤z^291 by positivity),←z558]
  ring

def frozenDeep (n : ℕ) : Set ℝ := (wide n (cutoffB n) (radiusNumerator n))ᶜ

def full23 (n : ℕ) : ℂ := pairIntegral (frozenDeep n) n
  (band (cutoffU n) (cutoffL n) (cutoffB n) ArithmeticFunction.vonMangoldt)
  (band (cutoffU n) (cutoffB n) (centralEnd n) ArithmeticFunction.vonMangoldt)

def full33 (n : ℕ) : ℂ := pairIntegral (frozenDeep n) n
  (band (cutoffU n) (cutoffB n) (centralEnd n) ArithmeticFunction.vonMangoldt)
  (band (cutoffU n) (cutoffB n) (centralEnd n) ArithmeticFunction.vonMangoldt)

def prime23 (n : ℕ) : ℂ := pairIntegral (frozenDeep n) n
  (band (cutoffU n) (cutoffL n) (cutoffB n) (primePast (transitionPrimeCut n)))
  (band (cutoffU n) (cutoffB n) (centralEnd n) (primePast (cutoffL n)))

def prime33 (n : ℕ) : ℂ := pairIntegral (frozenDeep n) n
  (band (cutoffU n) (cutoffB n) (centralEnd n) (primePast (cutoffL n)))
  (band (cutoffU n) (cutoffB n) (centralEnd n) (primePast (cutoffL n)))

theorem b23_b33_trim_saving : ∃ C : ℝ, 0<C ∧ ∀ n ≥ 1,
    ‖full23 n-prime23 n‖ ≤ C*(n:ℝ)^(31/32:ℝ) ∧
    ‖full33 n-prime33 n‖ ≤ C*(n:ℝ)^(31/32:ℝ) := by
  obtain ⟨C,hC,h⟩ := pair_trim_saving
  refine ⟨C,hC,?_⟩
  intro n hn
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn1
  have hB : (cutoffB n:ℝ)≤(n:ℝ)^(1/3:ℝ) := Nat.floor_le (by positivity)
  have hA : (centralEnd n:ℝ)≤(n:ℝ)^(2/3:ℝ) := Nat.floor_le (by positivity)
  have hK : (transitionPrimeCut n:ℝ)≤(n:ℝ)^(7/12:ℝ) := Nat.floor_le (by positivity)
  have hK' : (cutoffL n:ℝ)≤(n:ℝ)^(1/4:ℝ) := Nat.floor_le (by positivity)
  have hB' := hB.trans (Real.rpow_le_rpow_of_exponent_le hn1 (show (1/3:ℝ)≤2/3 by norm_num))
  have hP : ((cutoffB n*transitionPrimeCut n:ℕ):ℝ)≤(n:ℝ)^(11/12:ℝ) := by
    rw [Nat.cast_mul]
    exact (mul_le_mul hB hK (by positivity) (by positivity)).trans_eq (by rw [← Real.rpow_add hn0]; norm_num)
  have hP' : ((centralEnd n*cutoffL n:ℕ):ℝ)≤(n:ℝ)^(11/12:ℝ) := by
    rw [Nat.cast_mul]
    exact (mul_le_mul hA hK' (by positivity) (by positivity)).trans_eq (by rw [← Real.rpow_add hn0]; norm_num)
  have hs : MeasurableSet (frozenDeep n) := (wide_measurable ..).compl
  exact ⟨h _ hs n _ _ _ _ _ _ _ hn hB' hA hP hP',h _ hs n _ _ _ _ _ _ _ hn hA hA hP' hP'⟩


end
end GoldbachType2TrimSaving
end

section
/-! Exact packet decomposition of the trimmed Vaughan weights. This
justifies treating the same-prime contribution as a subterm of the original
mixed and self Fourier pairings. -/

open Finset MeasureTheory GoldbachTransitionSquare DyadicMixedB4Fourier
  GoldbachType2SparsePrimeTrim GoldbachType2ActualDiagonal GoldbachType2DiagonalArcRemoval
open scoped Interval

namespace GoldbachType2PacketDecomposition

noncomputable section

theorem hyperbola_comm {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → ℕ → R) :
    (∑ a ∈ Icc 1 n, ∑ p ∈ Icc 1 (n/a), f a p) =
      ∑ p ∈ Icc 1 n, ∑ a ∈ Icc 1 (n/p), f a p := by
  classical
  have hside (a : ℕ) (ha : a∈Icc 1 n) :
      Icc 1 (n/a) = (Icc 1 n).filter (fun p => a*p≤n) := by
    ext p
    simp only [mem_Icc,mem_filter]
    have apos : 0<a := (mem_Icc.mp ha).1
    constructor
    · rintro ⟨h0,h1⟩
      have hp := (Nat.le_div_iff_mul_le apos).mp h1
      exact ⟨⟨h0,h1.trans (Nat.div_le_self n a)⟩,by simpa only [mul_comm] using hp⟩
    · rintro ⟨⟨h0,_⟩,h1⟩
      exact ⟨h0,(Nat.le_div_iff_mul_le apos).mpr (by simpa [mul_comm] using h1)⟩
  calc
    _ = ∑ a ∈ Icc 1 n, ∑ p ∈ Icc 1 n, if a*p≤n then f a p else 0 := by
      refine sum_congr rfl fun a ha => ?_
      rw [hside a ha,sum_filter]
    _ = ∑ p ∈ Icc 1 n, ∑ a ∈ Icc 1 n, if a*p≤n then f a p else 0 := sum_comm
    _ = _ := by
      refine sum_congr rfl fun p hp => ?_
      rw [hside p hp,sum_filter]
      exact sum_congr rfl fun a _ => by rw [mul_comm a p]

theorem phase_mode_nat (a p : ℕ) (t : ℝ) :
    phase ((a:ℝ)*(p:ℝ)*t) = mode (a:ℤ) ((p:ℝ)*t) := by
  unfold phase mode frequency
  push_cast
  congr 1
  ring

theorem phase_mode_neg (n : ℕ) (t : ℝ) : phase (-(n:ℝ)*t) = mode (-(n:ℤ)) t := by
  unfold phase mode frequency
  push_cast
  congr 1
  ring

theorem range_eq_zero_Icc (n : ℕ) : range (n+1) = insert 0 (Icc 1 n) := by
  ext m
  simp only [mem_range,mem_insert,mem_Icc]
  omega

theorem trimmed_packet_sum (n U L B K : ℕ) (t : ℝ) :
    fourierSum n (band U L B (primePast K)) t =
      ∑ p ∈ primesAbove n K, packet n U L B p ((p:ℝ)*t) := by
  classical
  let f (a p : ℕ) : ℂ := if L<a ∧ a≤B ∧ U<p then
    ((lowMoebiusWeight U a * primePast K p : ℝ):ℂ)*phase ((a:ℝ)*(p:ℝ)*t) else 0
  have hf (m : ℕ) : ((band U L B (primePast K) m:ℝ):ℂ)*phase ((m:ℝ)*t) =
      ∑ a ∈ m.divisors, f a (m/a) := by
    unfold band
    rw [Complex.ofReal_sum,sum_mul,sum_filter]
    refine sum_congr rfl fun a ha => ?_
    have hNat : a*(m/a) = m := by
      rw [mul_comm]
      exact Nat.div_mul_cancel (Nat.dvd_of_mem_divisors ha)
    have hReal : (a:ℝ)*((m/a:ℕ):ℝ) = m := by exact_mod_cast hNat
    by_cases h : L < a ∧ a≤B ∧ U < m/a
    · simp only [f,ite_eq_left h,hReal]
    · simp only [f,ite_eq_right h]
  have hz : band U L B (primePast K) 0=0 := by simp [band]
  have group (p : ℕ) : (∑ a ∈ Icc 1 (n/p), f a p) =
      if p.Prime ∧ K<p then packet n U L B p ((p:ℝ)*t) else 0 := by
    by_cases hp : p.Prime ∧ K<p
    · rw [ite_eq_left hp,packet,range_eq_zero_Icc,sum_insert (by simp)]
      have hzero : packetCoeff U L B p 0=0 := by simp [packetCoeff]
      rw [hzero,zero_mul,zero_add]
      refine sum_congr rfl fun a _ => ?_
      by_cases h : L<a ∧ a≤B ∧ U<p
      · simp only [f,packetCoeff,ite_eq_left h,primePast,ite_eq_left hp.2,primeWeight,ite_eq_left hp.1]
        rw [phase_mode_nat]
      · simp only [f,packetCoeff,ite_eq_right h,zero_mul]
    · rw [ite_eq_right hp]
      have hweight : primePast K p=0 := by
        classical
        by_cases h : K<p
        · have h' : ¬p.Prime := fun hp' => hp ⟨hp',h⟩
          simp [primePast,primeWeight,h,h']
        · simp [primePast,h]
      refine sum_eq_zero fun a _ => ?_
      simp [f,hweight]
  calc
    _ = ∑ m ∈ Icc 1 n, ∑ a ∈ m.divisors, f a (m/a) := by
      unfold fourierSum
      rw [range_eq_zero_Icc,sum_insert (by simp),hz,Complex.ofReal_zero,zero_mul,zero_add]
      exact sum_congr rfl fun m _ => hf m
    _ = ∑ a ∈ Icc 1 n, ∑ p ∈ Icc 1 (n/a), f a p := finite_divisor_hyperbola n f
    _ = ∑ p ∈ Icc 1 n, ∑ a ∈ Icc 1 (n/p), f a p := hyperbola_comm n f
    _ = ∑ p ∈ Icc 1 n, if p.Prime ∧ K<p then packet n U L B p ((p:ℝ)*t) else 0 := by
      exact sum_congr rfl fun p _ => group p
    _ = _ := (sum_filter ..).symm

def maskedPair (s : Set ℝ) (n p q : ℕ) (F G : ℝ → ℂ) : ℂ :=
  ∫ t in (0:ℝ)..1, s.indicator (fun t => F ((p:ℝ)*t)*G ((q:ℝ)*t)*mode (-(n:ℤ)) t) t

theorem maskedPair_integrable (s : Set ℝ) (hs : MeasurableSet s) (n p q : ℕ) {F G : ℝ → ℂ}
    (hF : Continuous F) (hG : Continuous G) :
    IntervalIntegrable (s.indicator (fun t => F ((p:ℝ)*t)*G ((q:ℝ)*t)*mode (-(n:ℤ)) t)) volume 0 1 := by
  have hc : Continuous (fun t : ℝ => F ((p:ℝ)*t)*G ((q:ℝ)*t)*mode (-(n:ℤ)) t) :=
    ((hF.comp (continuous_const.mul continuous_id)).mul
        (hG.comp (continuous_const.mul continuous_id))).mul (continuous_mode _)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hc.intervalIntegrable 0 1)).indicator hs

theorem trimmed_pairs (s : Set ℝ) (hs : MeasurableSet s) (n U L B L' B' K K' : ℕ) :
    pairIntegral s n (band U L B (primePast K)) (band U L' B' (primePast K')) =
      ∑ i ∈ primesAbove n K ×ˢ primesAbove n K',
        maskedPair s n i.1 i.2 (packet n U L B i.1) (packet n U L' B' i.2) := by
  let P := primesAbove n K ×ˢ primesAbove n K'
  let F p := packet n U L B p
  let G q := packet n U L' B' q
  let g (i : ℕ×ℕ) (t : ℝ) := F i.1 ((i.1:ℝ)*t)*G i.2 ((i.2:ℝ)*t)*mode (-(n:ℤ)) t
  have hi (i : ℕ×ℕ) (_ : i∈P) : IntervalIntegrable (s.indicator (g i)) volume 0 1 :=
    maskedPair_integrable s hs n i.1 i.2 (continuous_packet ..) (continuous_packet ..)
  change _ = ∑ i ∈ P, ∫ t in (0:ℝ)..1, s.indicator (g i) t
  rw [← intervalIntegral.integral_finsetSum hi]
  unfold pairIntegral
  apply intervalIntegral.integral_congr
  intro t _
  by_cases ht : t∈s
  · simp only [Set.indicator_of_mem ht,trimmed_packet_sum,phase_mode_neg]
    dsimp only [P,g,F,G]
    rw [sum_mul_sum,sum_mul,sum_product]
    simp_rw [sum_mul]
  · simp only [Set.indicator_of_notMem ht,sum_const_zero]

def distinctValue (n U L B L' B' K K' Q : ℕ) (ρ : ℝ) : ℂ :=
  ∑ i ∈ (primesAbove n K ×ˢ primesAbove n K').filter (fun i => i.1≠i.2),
    maskedPair (GoldbachType2ExactWideArcIntegral.arcs Q ρ)ᶜ n i.1 i.2
      (packet n U L B i.1) (packet n U L' B' i.2)

theorem trimmed_diagonal_distinct (n U L B L' B' K K' Q : ℕ) (ρ : ℝ) :
    pairIntegral (GoldbachType2ExactWideArcIntegral.arcs Q ρ)ᶜ n (band U L B (primePast K))
      (band U L' B' (primePast K')) = equalPrimeValue n U L B L' B' Q (max K K') ρ +
      distinctValue n U L B L' B' K K' Q ρ := by
  classical
  let s := (GoldbachType2ExactWideArcIntegral.arcs Q ρ)ᶜ
  let P := primesAbove n K ×ˢ primesAbove n K'
  let f (i : ℕ×ℕ) := maskedPair s n i.1 i.2 (packet n U L B i.1) (packet n U L' B' i.2)
  have hImg : P.filter (fun i => i.1=i.2) =
      (primesAbove n (max K K')).image (fun p => (p,p)) := by
    ext i
    rcases i with ⟨p,q⟩
    simp only [P,mem_filter,mem_product,mem_image,primesAbove,Prod.mk.injEq,max_lt_iff]
    constructor
    · rintro ⟨⟨hp,hq⟩,rfl⟩
      exact ⟨p,⟨hp.1,hp.2.1,hp.2.2,hq.2.2⟩,rfl,rfl⟩
    · rintro ⟨r,hr,rfl,rfl⟩
      exact ⟨⟨⟨hr.1,hr.2.1,hr.2.2.1⟩,⟨hr.1,hr.2.1,hr.2.2.2⟩⟩,rfl⟩
  have hinj : Function.Injective (fun p : ℕ => (p,p)) := fun _ _ he => congrArg Prod.fst he
  have hs := (sum_filter_add_sum_filter_not P (fun i => i.1=i.2) f).symm
  rw [hImg,sum_image hinj.injOn] at hs
  rw [trimmed_pairs s (GoldbachType2ExactWideArcIntegral.arcs_measurable Q ρ).compl]
  exact hs


end
end GoldbachType2PacketDecomposition
end

section
/-! The frozen B23 and B33 propositions reduce to the retained distinct-prime
coefficients with a uniform O(n^(31/32)) error. -/

open Filter Topology GoldbachTransitionSquare GoldbachType2ActualDiagonal
  GoldbachType2TrimSaving GoldbachType2PacketDecomposition

namespace GoldbachType2VerifiedReduction

noncomputable section

def distinct23 (n : ℕ) : ℂ := distinctValue n (cutoffU n) (cutoffL n) (cutoffB n)
  (cutoffB n) (centralEnd n) (transitionPrimeCut n) (cutoffL n) (cutoffB n) (radius n)

def distinct33 (n : ℕ) : ℂ := distinctValue n (cutoffU n) (cutoffB n) (centralEnd n)
  (cutoffB n) (centralEnd n) (cutoffL n) (cutoffL n) (cutoffB n) (radius n)

theorem prime23_split (n : ℕ) (hn : 1≤n) : prime23 n = b23Diagonal n + distinct23 n := by
  have h1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hk : cutoffL n ≤ transitionPrimeCut n :=
    Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num))
  unfold prime23 frozenDeep
  rw [←arcs_eq_frozen,trimmed_diagonal_distinct,max_eq_left hk]
  rfl

theorem prime33_split (n : ℕ) : prime33 n = b33Diagonal n + distinct33 n := by
  unfold prime33 frozenDeep
  rw [←arcs_eq_frozen,trimmed_diagonal_distinct,max_self]
  rfl

theorem distinct_power_saving : ∃ C : ℝ, 0<C ∧ ∃ N : ℕ, ∀ n ≥ N,
    ‖full23 n-distinct23 n‖ ≤ C*(n:ℝ)^(31/32:ℝ) ∧
    ‖full33 n-distinct33 n‖ ≤ C*(n:ℝ)^(31/32:ℝ) := by
  obtain ⟨C₀,hC₀,htrim⟩ := b23_b33_trim_saving
  obtain ⟨C₁,hC₁,N,hdiag⟩ := b23_b33_equalPrime_saving
  refine ⟨C₀+C₁,by positivity,max 1 N,?_⟩
  intro n hn
  have hn1 : 1≤n := (le_max_left 1 N).trans hn
  have hnN : N≤n := (le_max_right 1 N).trans hn
  have hnR : (1:ℝ)≤n := by exact_mod_cast hn1
  have hp : (n:ℝ)^(31/40:ℝ)≤(n:ℝ)^(31/32:ℝ) := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
  have hsmall := mul_le_mul_of_nonneg_left hp hC₁.le
  have step (f g d o : ℂ) (he : g=d+o) (hfg : ‖f-g‖≤C₀*(n:ℝ)^(31/32:ℝ))
      (hd : ‖d‖≤C₁*(n:ℝ)^(31/40:ℝ)) : ‖f-o‖≤(C₀+C₁)*(n:ℝ)^(31/32:ℝ) := by
    have heq : f-o = (f-g)+d := by rw [he]; ring
    rw [heq]
    exact (norm_add_le ..).trans ((add_le_add hfg (hd.trans hsmall)).trans_eq (by ring))
  exact ⟨step _ _ _ _ (prime23_split n hn1) (htrim n hn1).1 (hdiag n hnN).1,
    step _ _ _ _ (prime33_split n) (htrim n hn1).2 (hdiag n hnN).2⟩

theorem little_error_of_power {f g : ℕ → ℂ}
    (h : ∃ C : ℝ, 0<C ∧ ∃ N : ℕ, ∀ n ≥ N, ‖f n-g n‖ ≤ C*(n:ℝ)^(31/32:ℝ))
    (e : ℝ) (he : 0<e) : ∀ᶠ n : ℕ in atTop, ‖f n-g n‖ ≤ e*(n:ℝ) := by
  obtain ⟨C,_,N,hC⟩ := h
  have hlim : Tendsto (fun n : ℕ => C*(n:ℝ)^(-(1/32):ℝ)) atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/32):ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/32)).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa only [mul_zero] using (tendsto_const_nhds (x:=C)).mul hh
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop N,hlim.eventually_lt_const he] with n hn hN hsmall
  have hpos : 0<(n:ℝ) := by exact_mod_cast hn
  refine (hC n hN).trans ?_
  calc
    _ = (C*(n:ℝ)^(-(1/32):ℝ))*(n:ℝ) := by
      rw [mul_assoc,show (31/32:ℝ)=-(1/32:ℝ)+1 by norm_num,Real.rpow_add hpos,Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall.le hpos.le

theorem b23_error_eventually (e : ℝ) (he : 0<e) :
    ∀ᶠ n : ℕ in atTop, ‖full23 n-distinct23 n‖ ≤ e*(n:ℝ) := by
  obtain ⟨C,hC,N,hN⟩ := distinct_power_saving
  exact little_error_of_power ⟨C,hC,N,fun n hn => (hN n hn).1⟩ e he

theorem b33_error_eventually (e : ℝ) (he : 0<e) :
    ∀ᶠ n : ℕ in atTop, ‖full33 n-distinct33 n‖ ≤ e*(n:ℝ) := by
  obtain ⟨C,hC,N,hN⟩ := distinct_power_saving
  exact little_error_of_power ⟨C,hC,N,fun n hn => (hN n hn).2⟩ e he

def signedEven (f : ℕ → ℂ) : Prop := ∀ e : ℝ, 0<e → ∃ N : ℕ, ∀ n ≥ N,
  Even n → -(e*(n:ℝ))≤(f n).re

theorem signedEven_transfer {f g : ℕ → ℂ}
    (herr : ∀ e : ℝ, 0<e → ∀ᶠ n : ℕ in atTop, ‖f n-g n‖≤e*(n:ℝ)) : signedEven g → signedEven f := by
  intro hg e he
  obtain ⟨N,hN⟩ := hg (e/2) (half_pos he)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (herr (e/2) (half_pos he))
  refine ⟨max N M, fun n hn hEven => ?_⟩
  have h1 := hN n ((le_max_left ..).trans hn) hEven
  have h2 := hM n ((le_max_right ..).trans hn)
  have h3 := Complex.abs_re_le_norm (f n-g n)
  have h4 := (neg_le_abs (f n-g n).re).trans (h3.trans h2)
  rw [Complex.sub_re] at h4
  linarith

theorem b23_iff_distinct : smallEven full23 ↔ smallEven distinct23 := by
  constructor
  · apply smallEven_transfer
    intro e he
    filter_upwards [b23_error_eventually e he] with n hn
    simpa only [norm_sub_rev (distinct23 n) (full23 n)] using hn
  · exact smallEven_transfer b23_error_eventually

theorem b33_iff_distinct : signedEven full33 ↔ signedEven distinct33 := by
  constructor
  · apply signedEven_transfer
    intro e he
    filter_upwards [b33_error_eventually e he] with n hn
    simpa only [norm_sub_rev (distinct33 n) (full33 n)] using hn
  · exact signedEven_transfer b33_error_eventually


end
end GoldbachType2VerifiedReduction
end
end Type2PacketReductionMoving

section Type2SmallDenominatorArcIdentity

open Finset MeasureTheory GoldbachType2FareyShellEnergy
open scoped Interval

namespace GoldbachType2ExactWideArcIntegral

def arcsAbove (B C : ℕ) (ρ : ℝ) : Set ℝ := {t | ∃ q a : ℕ,
  C<q ∧ q≤B ∧ a≤q ∧ a.Coprime q ∧ |t-center q a| ≤ ρ/(q:ℝ)}

theorem small_mask_eq (B C : ℕ) {ρ : ℝ} (hρ : 0≤ρ) (hsep : 2*(B:ℝ)*ρ<1) :
    Set.Icc (0:ℝ) 1 ∩ (arcs B ρ \ arcsAbove B C ρ) =
      Set.Icc (0:ℝ) 1 ∩ arcs (min C B) ρ := by
  ext t
  constructor
  · rintro ⟨ht,⟨⟨q,a,hq,hB,ha,hcop,hr⟩,hHigh⟩⟩
    have hC : q≤C := Nat.le_of_not_gt fun h => hHigh ⟨q,a,h,hB,ha,hcop,hr⟩
    exact ⟨ht,q,a,hq,le_min hC hB,ha,hcop,hr⟩
  · rintro ⟨ht,q,a,hq,hCB,ha,hcop,hr⟩
    have hC := hCB.trans (min_le_left C B)
    have hQB := hCB.trans (min_le_right C B)
    refine ⟨ht,⟨⟨q,a,hq,hQB,ha,hcop,hr⟩,?_⟩⟩
    rintro ⟨s,b,hs,hSB,hb,hsCop,hsRad⟩
    have hqIn : (⟨q,a⟩ : Σ _ : ℕ, ℕ) ∈ points B := mem_points.mpr ⟨hq,hQB,ha,hcop⟩
    have hsIn : (⟨s,b⟩ : Σ _ : ℕ, ℕ) ∈ points B :=
      mem_points.mpr ⟨by omega,hSB,hb,hsCop⟩
    have nePair : (⟨q,a⟩ : Σ _ : ℕ, ℕ) ≠ ⟨s,b⟩ := by
      intro he
      have hqs : q=s := congrArg Sigma.fst he
      omega
    exact Set.disjoint_left.mp (clips_disjoint B hρ hsep hqIn hsIn nePair)
      (mem_clip.mpr ⟨ht,hr⟩) (mem_clip.mpr ⟨ht,hsRad⟩)

theorem exact_small_denominator_sum (B C : ℕ) (hB : 0<B) (hC : 0<C)
    {ρ : ℝ} (hρ : 0≤ρ) (hsep : 2*(B:ℝ)*ρ<1)
    {f : ℝ → ℂ} (hf : Continuous f) (hper : Function.Periodic f 1) :
    (∫ t in (0:ℝ)..1, (arcs B ρ \ arcsAbove B C ρ).indicator f t) =
      ∑ q ∈ Icc 1 (min C B), ∑ a ∈ reduced q, interval f ρ q a := by
  have hI (t : ℝ) (ht : t ∈ Set.uIcc (0:ℝ) 1) :
      t ∈ arcs B ρ \ arcsAbove B C ρ ↔ t ∈ arcs (min C B) ρ := by
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)] at ht
    have hm := Set.ext_iff.mp (small_mask_eq B C hρ hsep) t
    simpa only [Set.mem_inter_iff,ht,true_and] using hm
  calc
    _ = ∫ t in (0:ℝ)..1, (arcs (min C B) ρ).indicator f t := by
      apply intervalIntegral.integral_congr
      intro t ht
      by_cases h : t ∈ arcs (min C B) ρ
      · rw [Set.indicator_of_mem ((hI t ht).mpr h),Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem (fun h' => h ((hI t ht).mp h')),
          Set.indicator_of_notMem h]
    _ = ∫ t in Set.Icc (0:ℝ) 1 ∩ arcs (min C B) ρ, f t := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
        ← integral_Icc_eq_integral_Ioc, integral_indicator (arcs_measurable _ _),
        Measure.restrict_restrict (arcs_measurable _ _),Set.inter_comm]
    _ = _ := by
      have hcast : (min C B:ℕ) ≤ B := min_le_right _ _
      have hle : (↑(min C B):ℝ) ≤ B := by exact_mod_cast hcast
      exact exact_major (min C B) (lt_min hC hB) hρ (by nlinarith) hf hper


end GoldbachType2ExactWideArcIntegral
end Type2SmallDenominatorArcIdentity

section Type2B33ArcSplit

open Finset MeasureTheory GoldbachType2FareyShellEnergy GoldbachType2ExactWideArcIntegral
open scoped Interval

namespace GoldbachType2B33ArcSplit

noncomputable section

def centreIntegral (f : ℝ → ℂ) (w : ℕ → ℝ) (q a : ℕ) : ℂ :=
  ∫ β in -(w q)..(w q), f (center q a+β)

def outerIntegral (f : ℝ → ℂ) (ρ : ℝ) (w : ℕ → ℝ) (q a : ℕ) : ℂ :=
  (∫ β in -(ρ/(q:ℝ))..-(w q), f (center q a+β)) +
    (∫ β in (w q)..(ρ/(q:ℝ)), f (center q a+β))

private theorem split_interval {f : ℝ → ℂ} (hf : Continuous f)
    (ρ : ℝ) (w : ℕ → ℝ) (q a : ℕ) :
    interval f ρ q a = centreIntegral f w q a + outerIntegral f ρ w q a := by
  let h (β : ℝ) := f (center q a+β)
  have hh : Continuous h := hf.comp (continuous_const.add continuous_id)
  let l := -(ρ/(q:ℝ))
  let u := ρ/(q:ℝ)
  let x := -(w q)
  let y := w q
  have h₁ : (∫ t in l..x, h t)+(∫ t in x..y, h t)=(∫ t in l..y, h t) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hh.intervalIntegrable _ _) (hh.intervalIntegrable _ _)
  have h₂ : (∫ t in l..y, h t)+(∫ t in y..u, h t)=(∫ t in l..u, h t) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hh.intervalIntegrable _ _) (hh.intervalIntegrable _ _)
  have ht : (∫ t in l..u, h t) = interval f ρ q a := by
    change (∫ t in l..u, f (center q a+t)) = _
    rw [intervalIntegral.integral_comp_add_left f]
    rfl
  rw [←ht,←h₂,←h₁]
  change _ = (∫ t in x..y, h t)+((∫ t in l..x, h t)+(∫ t in y..u, h t))
  abel

/-- Split the exact small-denominator mask on the lifted unit circle. -/
theorem exact_centre_outer (B C : ℕ) (hB : 0<B) (hC : 0<C) (hCB : C≤B)
    {ρ : ℝ} (hρ : 0≤ρ) (hsep : 2*(B:ℝ)*ρ<1)
    {f : ℝ → ℂ} (hf : Continuous f) (hper : Function.Periodic f 1) (w : ℕ → ℝ) :
    (∫ t in (0:ℝ)..1, (arcs B ρ \ arcsAbove B C ρ).indicator f t) =
      (∑ q ∈ Icc 1 C, ∑ a ∈ reduced q, centreIntegral f w q a) +
        (∑ q ∈ Icc 1 C, ∑ a ∈ reduced q, outerIntegral f ρ w q a) := by
  rw [exact_small_denominator_sum B C hB hC hρ hsep hf hper,min_eq_left hCB]
  simp_rw [split_interval hf ρ w,Finset.sum_add_distrib]


end
end GoldbachType2B33ArcSplit
end Type2B33ArcSplit

section Type2B23B33ShortMobiusMomentBundle

section
/-! The rational sample spacing useful for the B33 pointwise bound. These
lemmas use q/2-sized short-factor blocks, with q the Dirichlet denominator
strictly beyond the frozen wide cutoff. -/

open Finset DyadicMixedB4Fourier GoldbachTransitionSquare
open TypeTwoDiagonal (blockSum dyadic_prefix_bound)

namespace GoldbachType2RationalPrefix

noncomputable section

theorem deep_rational_approximation (n B H D : ℕ) (hn : 0<n) (hD : 0<D)
    (hbound : 1/((D:ℝ)+1)≤(H:ℝ)/n)
    {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) (hdeep : t∉wide n B H) :
    ∃ q a : ℕ, 0<q ∧ B<q ∧ q≤D ∧ a≤q ∧ a.Coprime q ∧
      |t-(a:ℝ)/q|≤1/((q:ℝ)^2) := by
  obtain ⟨r,he,hr⟩ := Real.exists_rat_abs_sub_le_and_den_le t hD
  let q := r.den
  have hq : 0<q := r.pos
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  rw [Rat.cast_def] at he
  change |t-(r.num:ℝ)/(q:ℝ)|≤1/(((D:ℝ)+1)*(q:ℝ)) at he
  have hnear := mul_le_mul_of_nonneg_right he hq'.le
  rw [← abs_of_pos hq', ← abs_mul, abs_of_pos hq', sub_mul, div_mul_cancel₀ _ hq'.ne'] at hnear
  have habs : |t*(q:ℝ)-(r.num:ℝ)| < 1 := by
    apply hnear.trans_lt
    have hEq : (1/(((D:ℝ)+1)*(q:ℝ)))*(q:ℝ) = 1/((D:ℝ)+1) := by field_simp
    rw [hEq,div_lt_one (by positivity)]
    have hD' : (0:ℝ)<D := by exact_mod_cast hD
    linarith
  have ht0 : 0≤t*(q:ℝ) := mul_nonneg ht.1 hq'.le
  have ht1 : t*(q:ℝ)≤q := by simpa using mul_le_mul_of_nonneg_right ht.2 hq'.le
  obtain ⟨hl,hu⟩ := abs_lt.mp habs
  have ha0 : 0≤r.num := by
    have he' : (-1:ℤ)<r.num := by exact_mod_cast (show (-1:ℝ)<(r.num:ℝ) by linarith)
    omega
  have ha1 : r.num≤q := by
    have he' : r.num<(q:ℤ)+1 := by exact_mod_cast (show (r.num:ℝ)<(q:ℝ)+1 by linarith)
    omega
  let a := r.num.natAbs
  have ha : (a:ℤ)=r.num := by unfold a; rw [Int.natCast_natAbs, abs_of_nonneg ha0]
  have ha' : (a:ℝ)=(r.num:ℝ) := by exact_mod_cast ha
  have ha_le : a≤q := by exact_mod_cast ha.le.trans ha1
  have hac : a.Coprime q := r.reduced
  rw [← ha'] at he
  have hqB : B<q := by
    by_contra! hqB
    apply hdeep
    refine ⟨q,a,hq,hqB,ha_le,hac,he.trans ?_⟩
    have hh := div_le_div_of_nonneg_right hbound hq'.le
    simpa only [div_div,mul_comm (n:ℝ) (q:ℝ)] using hh
  refine ⟨q,a,hq,hqB,hr,ha_le,hac,he.trans ?_⟩
  have hqD : (q:ℝ)≤D := by exact_mod_cast hr
  rw [pow_two]
  apply div_le_div_of_nonneg_left (by norm_num) (mul_pos hq' hq')
  exact mul_le_mul_of_nonneg_right (by linarith) hq'.le

theorem rational_distance {q c d : ℕ} (hq : 0<q) (hc : c.Coprime q) (hd : 0<d) (hdiam : 2*d≤q)
    {t : ℝ} (ht : |t-(c:ℝ)/q|≤1/((q:ℝ)^2)) (j : ℤ) :
    1/(2*(q:ℝ)) ≤ |(d:ℝ)*t-(j:ℝ)| := by
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hdiam' : 2*(d:ℝ)≤(q:ℝ) := by exact_mod_cast hdiam
  have hne : (d:ℤ)*(c:ℤ)-j*(q:ℤ) ≠ 0 := by
    intro h
    have hz : (q:ℤ)∣(d:ℤ)*(c:ℤ) := ⟨j,by linarith [sub_eq_zero.mp h,mul_comm j (q:ℤ)]⟩
    rw [←Nat.cast_mul] at hz
    have hz' : q∣d*c := Int.natCast_dvd_natCast.mp hz
    have hqd : q∣d := hc.symm.dvd_of_dvd_mul_right hz'
    have hle := Nat.le_of_dvd hd hqd
    omega
  have hInt := Int.one_le_abs hne
  have hmult : (1:ℝ)≤|(d:ℝ)*(c:ℝ)-(j:ℝ)*(q:ℝ)| := by exact_mod_cast hInt
  have hrat : 1/(q:ℝ)≤|(d:ℝ)*((c:ℝ)/q)-(j:ℝ)| := by
    have hEq : (d:ℝ)*((c:ℝ)/q)-(j:ℝ) = ((d:ℝ)*(c:ℝ)-(j:ℝ)*(q:ℝ))/(q:ℝ) := by field_simp
    rw [hEq,abs_div,abs_of_pos hq']
    exact div_le_div_of_nonneg_right hmult hq'.le
  have herr0 := mul_le_mul_of_nonneg_left ht hd'.le
  have herr1 : (d:ℝ)*(1/((q:ℝ)^2)) ≤ 1/(2*(q:ℝ)) := by
    rw [←mul_div_assoc,mul_one]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul,pow_two]
    have hi := mul_le_mul_of_nonneg_right hdiam' hq'.le
    nlinarith only [hi]
  have herr : |(d:ℝ)*t-(d:ℝ)*((c:ℝ)/q)|≤1/(2*(q:ℝ)) := by
    rw [←mul_sub,abs_mul,abs_of_pos hd']
    exact herr0.trans herr1
  have hTri : |(d:ℝ)*((c:ℝ)/q)-(j:ℝ)|≤|(d:ℝ)*t-(j:ℝ)|+|(d:ℝ)*t-(d:ℝ)*((c:ℝ)/q)| := by
    rw [abs_sub_comm ((d:ℝ)*t) ((d:ℝ)*((c:ℝ)/q))]
    simpa only [add_comm] using abs_sub_le ((d:ℝ)*((c:ℝ)/q)) ((d:ℝ)*t) (j:ℝ)
  have hh : 1/(q:ℝ) = 2*(1/(2*(q:ℝ))) := by field_simp
  rw [hh] at hrat
  linarith

theorem rational_orbit_spacing {q c : ℕ} (hq : 0<q) (hc : c.Coprime q)
    {t : ℝ} (ht : |t-(c:ℝ)/q|≤1/((q:ℝ)^2)) (A : Finset ℕ)
    (hspan : ∀ a∈A, ∀ b∈A, 2*(a-b)≤q) :
    (A : Set ℕ).Pairwise (fun a b => 1/(2*(q:ℝ))≤|orbitPoint t a-orbitPoint t b|) := by
  have ordered (a b : ℕ) (ha : a∈A) (hb : b∈A) (horder : b<a) :
      1/(2*(q:ℝ))≤|orbitPoint t a-orbitPoint t b| := by
    let d := a-b
    let j := ⌊(a:ℝ)*t⌋-⌊(b:ℝ)*t⌋
    have hd : 0<d := Nat.sub_pos_of_lt horder
    have he := rational_distance hq hc hd (hspan a ha b hb) ht j
    have hsub : ((d:ℕ):ℝ)=(a:ℝ)-(b:ℝ) := Nat.cast_sub horder.le
    have hj : (j:ℝ) = ((⌊(a:ℝ)*t⌋:ℤ):ℝ)-((⌊(b:ℝ)*t⌋:ℤ):ℝ) := Int.cast_sub ..
    have hEq : (d:ℝ)*t-(j:ℝ) = orbitPoint t a-orbitPoint t b := by
      rw [hsub,hj]
      unfold orbitPoint Int.fract
      ring
    rwa [hEq] at he
  intro a ha b hb hne
  by_cases horder : b<a
  · exact ordered a b ha hb horder
  · rw [abs_sub_comm]
    exact ordered b a hb ha (by omega)

theorem rational_sample_sieve {q c : ℕ} (hq : 0<q) (hc : c.Coprime q)
    {t : ℝ} (ht : |t-(c:ℝ)/q|≤1/((q:ℝ)^2)) (A : Finset ℕ)
    (hspan : ∀ a∈A, ∀ b∈A, 2*(a-b)≤q) (N : ℕ) (v : ℕ → ℂ) :
    (∑ a ∈ A, ‖∑ j ∈ range N, v j*mode (j:ℤ) ((a:ℝ)*t)‖^2) ≤
      (6*(q:ℝ)+6*(1+2*Real.pi*(N:ℝ)))*(∑ j ∈ range N, ‖v j‖^2) := by
  classical
  let r : ℝ := 1/(4*(q:ℝ))
  let X := A.image (orbitPoint t)
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hr : 0<r := by dsimp [r]; positivity
  have hr1 : r≤1 := by dsimp [r]; exact (div_le_one (by positivity)).mpr (by linarith)
  have hsep := rational_orbit_spacing hq hc ht A hspan
  have hInj : Set.InjOn (orbitPoint t) A := by
    intro a ha b hb hh
    by_contra hne
    have hl := hsep ha hb hne
    change 1/(2*(q:ℝ))≤|orbitPoint t a-orbitPoint t b| at hl
    rw [hh,sub_self,abs_zero] at hl
    exact (not_le_of_gt (by positivity : 0<1/(2*(q:ℝ)))) hl
  have hXunit : (X:Set ℝ)⊆Set.Icc 0 1 := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have hR : 2*r=1/(2*(q:ℝ)) := by dsimp [r]; field_simp; ring
  have hXsep : (X:Set ℝ).Pairwise (fun x y => 2*r≤|x-y|) := by
    intro x hx y hy hne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [hR]
    exact hsep ha hb (fun h => hne (congrArg (orbitPoint t) h))
  have hs := additive_large_sieve N v X hr hr1 hXunit hXsep
  have hC : 3/(2*r)=6*(q:ℝ) := by rw [hR]; field_simp; ring
  rw [hC] at hs
  unfold X at hs
  rw [sum_image hInj] at hs
  refine le_trans ?_ hs
  apply le_of_eq
  refine sum_congr rfl fun a _ => ?_
  have hp := (periodic_mode_sum N v).sub_zsmul_eq (x:=(a:ℝ)*t) ⌊(a:ℝ)*t⌋
  simpa only [orbitPoint,Int.fract,zsmul_eq_mul,mul_one] using congrArg (fun z : ℂ => ‖z‖^2) hp.symm

theorem rational_prefix_sieve {q c : ℕ} (hq : 0<q) (hc : c.Coprime q)
    {t : ℝ} (ht : |t-(c:ℝ)/q|≤1/((q:ℝ)^2)) (A : Finset ℕ)
    (hspan : ∀ a∈A, ∀ b∈A, 2*(a-b)≤q) (k : ℕ) (v : ℕ → ℂ) (cut : ℕ → ℕ) :
    (∑ a ∈ A, ‖∑ j ∈ range (min (2^k) (cut a)), v j*mode (j:ℤ) ((a:ℝ)*t)‖^2) ≤
      ((k:ℝ)+1)^2*(6*(q:ℝ)+6*(1+2*Real.pi*((2^k:ℕ):ℝ)))*(∑ j ∈ range (2^k), ‖v j‖^2) := by
  classical
  let N : ℕ := 2^k
  let C : ℝ := 6*(q:ℝ)+6*(1+2*Real.pi*(N:ℝ))
  let F (a j : ℕ) := v j*mode (j:ℤ) ((a:ℝ)*t)
  let G (j : ℕ) := ‖v j‖^2
  have hC : 0≤C := by dsimp [C]; positivity
  have reindex {V : Type} [AddCommMonoid V] (w : ℕ → V) {l r : ℕ} (hr : r≤N) :
      (∑ j ∈ range N, if j∈Ico l r then w j else 0) = blockSum w l r := by
    rw [← sum_filter]
    have he : (range N).filter (fun j => j∈Ico l r)=Ico l r :=
      filter_mem_eq_inter.trans (inter_eq_right.mpr (fun j hj => mem_range.mpr ((mem_Ico.mp hj).2.trans_le hr)))
    rw [he]
    rfl
  have h (S : Finset ℕ) (hS : S⊆A) (l r : ℕ) (hr : r≤N) :
      (∑ a ∈ S, ‖blockSum (F a) l r‖^2) ≤ C*blockSum G l r := by
    let w j := if j∈Ico l r then v j else 0
    have hw (a : ℕ) : (∑ j ∈ range N, w j*mode (j:ℤ) ((a:ℝ)*t)) = blockSum (F a) l r := by
      calc
        _ = ∑ j ∈ range N, if j∈Ico l r then F a j else 0 := by
          refine sum_congr rfl fun j _ => ?_
          by_cases hj : j∈Ico l r
          · simp only [w,F,ite_eq_left hj]
          · simp only [w,F,ite_eq_right hj,zero_mul]
        _ = _ := reindex (F a) hr
    have hE : (∑ j ∈ range N, ‖w j‖^2) = blockSum G l r := by
      calc
        _ = ∑ j ∈ range N, if j∈Ico l r then G j else 0 := by
          refine sum_congr rfl fun j _ => ?_
          by_cases hj : j∈Ico l r
          · simp only [w,G,ite_eq_left hj]
          · simp only [w,G,ite_eq_right hj,norm_zero,zero_pow (by decide : 2≠0)]
        _ = _ := reindex G hr
    have hs := rational_sample_sieve hq hc ht S (fun a ha b hb => hspan a (hS ha) b (hS hb)) N w
    simpa only [hw,hE,C] using hs
  have main := dyadic_prefix_bound A F G (fun _ => sq_nonneg _) N C hC h cut k 0 A
    (fun _ h' => h') (by dsimp [N]; omega)
  simpa only [blockSum,zero_add,Nat.Ico_zero_eq_range,F,G,C,N] using main


end
end GoldbachType2RationalPrefix
end

section
/-! Long short-factor intervals are partitioned into q/2-spanning blocks at
the Dirichlet denominator. This gives a q + P cost per block. -/

open Finset DyadicMixedB4Fourier GoldbachType2RationalPrefix

namespace GoldbachType2RationalBlockBudget

noncomputable section

def blockWidth (q : ℕ) := q/2+1

def blockCount (q M : ℕ) := M/(blockWidth q)+1

def samplePrefix (k : ℕ) (v : ℕ → ℂ) (cut a : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ range (min (2^k) cut), v j*mode (j:ℤ) ((a:ℝ)*t)

def blockCost (q M k : ℕ) : ℝ := (blockCount q M:ℝ)*((k:ℝ)+1)^2*
  (6*(q:ℝ)+6*(1+2*Real.pi*((2^k:ℕ):ℝ)))

theorem block_label_partition {R : Type*} [AddCommMonoid R] (A : Finset ℕ) (s M q : ℕ)
    (hA : ∀ a∈A, s≤a ∧ a<s+M) (f : ℕ → R) :
    (∑ a ∈ A, f a) = ∑ i ∈ range (blockCount q M),
      ∑ a ∈ A.filter (fun a => i=(a-s)/(blockWidth q)), f a := by
  classical
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  have hw : 0<blockWidth q := Nat.succ_pos _
  have hle : a-s≤M := by have hh := hA a ha; omega
  have hmem : (a-s)/(blockWidth q) ∈ range (blockCount q M) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle))
  simp [hmem]

theorem same_block_span (A : Finset ℕ) (s M q i : ℕ) (hA : ∀ a∈A, s≤a ∧ a<s+M) :
    ∀ a ∈ A.filter (fun a => i=(a-s)/(blockWidth q)),
    ∀ b ∈ A.filter (fun a => i=(a-s)/(blockWidth q)), 2*(a-b)≤q := by
  intro a ha b hb
  obtain ⟨haA,haI⟩ := mem_filter.mp ha
  obtain ⟨hbA,hbI⟩ := mem_filter.mp hb
  let W := blockWidth q
  have hW : 0<W := Nat.succ_pos _
  have hL (x : ℕ) (hx : x∈A) (hh : i=(x-s)/W) : x = s+W*i+(x-s)%W := by
    have h := Nat.mod_add_div (x-s) W
    rw [← hh] at h
    have hlow := (hA x hx).1
    omega
  have ha' := hL a haA haI
  have hb' := hL b hbA hbI
  have haR : (a-s)%W < W := Nat.mod_lt _ hW
  have hd : a-b≤q/2 := by
    have h0 : (a-s)%W≤q/2 := by change (a-s)%W < q/2+1 at haR; omega
    omega
  have hh := Nat.mul_le_mul_left 2 hd
  have hq := Nat.div_mul_le_self q 2
  omega

theorem interval_prefix_sieve {q c : ℕ} (hq : 0<q) (hc : c.Coprime q)
    {t : ℝ} (ht : |t-(c:ℝ)/q|≤1/((q:ℝ)^2)) (A : Finset ℕ) (s M k : ℕ)
    (hA : ∀ a∈A, s≤a ∧ a<s+M) (v : ℕ → ℂ) (cut : ℕ → ℕ) :
    (∑ a ∈ A, ‖samplePrefix k v (cut a) a t‖^2) ≤
      blockCost q M k*(∑ j ∈ range (2^k), ‖v j‖^2) := by
  rw [block_label_partition A s M q hA]
  calc
    _ ≤ ∑ _i ∈ range (blockCount q M),
        ((k:ℝ)+1)^2*(6*(q:ℝ)+6*(1+2*Real.pi*((2^k:ℕ):ℝ)))*(∑ j ∈ range (2^k), ‖v j‖^2) := by
      refine sum_le_sum fun i _ => ?_
      exact rational_prefix_sieve hq hc ht _ (same_block_span A s M q i hA) k v cut
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul,blockCost]; ring

theorem weighted_interval_prefix {q c : ℕ} (hq : 0<q) (hc : c.Coprime q)
    {t : ℝ} (ht : |t-(c:ℝ)/q|≤1/((q:ℝ)^2)) (A : Finset ℕ) (s M k : ℕ)
    (hA : ∀ a∈A, s≤a ∧ a<s+M) (u v : ℕ → ℂ) (cut : ℕ → ℕ) :
    ‖∑ a ∈ A, u a * samplePrefix k v (cut a) a t‖^2 ≤
      (∑ a ∈ A, ‖u a‖^2)*blockCost q M k*(∑ j ∈ range (2^k), ‖v j‖^2) := by
  have hNorm := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le A
    (fun a => u a*samplePrefix k v (cut a) a t)) 2
  simp only [norm_mul] at hNorm
  have hCS := sum_mul_sq_le_sq_mul_sq A (fun a => ‖u a‖) (fun a => ‖samplePrefix k v (cut a) a t‖)
  have hS := interval_prefix_sieve hq hc ht A s M k hA v cut
  exact hNorm.trans (hCS.trans ((mul_le_mul_of_nonneg_left hS
    (sum_nonneg fun a _ => sq_nonneg _)).trans_eq (by ring)))

theorem blockCount_le (q M : ℕ) (hq : 0<q) : (blockCount q M:ℝ) ≤ 1+2*(M:ℝ)/q := by
  have hW : 0<blockWidth q := Nat.succ_pos _
  have hWr : (0:ℝ)<blockWidth q := by exact_mod_cast hW
  have hqr : (0:ℝ)<q := by exact_mod_cast hq
  have hNat : q≤2*blockWidth q := by unfold blockWidth; omega
  have hn : ((M/blockWidth q:ℕ):ℝ)≤(M:ℝ)/(blockWidth q:ℝ) :=
    (le_div_iff₀ hWr).mpr (by exact_mod_cast Nat.div_mul_le_self M (blockWidth q))
  have hh : (M:ℝ)/(blockWidth q:ℝ)≤2*(M:ℝ)/q := by
    apply (div_le_div_iff₀ hWr hqr).mpr
    have h := mul_le_mul_of_nonneg_left (show (q:ℝ)≤2*(blockWidth q:ℝ) by exact_mod_cast hNat)
      (show (0:ℝ)≤M by positivity)
    linarith
  unfold blockCount
  push_cast
  linarith [hn.trans hh]


end
end GoldbachType2RationalBlockBudget
end

section
/-! Numeric form of the estimate for initial segments. The weighted hyperbola
has a short length M, a long length cap P, and MP of the size of the target. -/

open Finset DyadicMixedB4Fourier GoldbachType2RationalBlockBudget

namespace GoldbachType2RationalSlab

noncomputable section

theorem normalized_slab {q c P M : ℕ} (hq : 0<q) (hc : c.Coprime q) (hP : 0<P)
    {t x W : ℝ} (ht : |t-(c:ℝ)/q|≤1/((q:ℝ)^2)) (hx : 1≤x) (_hW : 0≤W)
    (hqlo : x≤2*(q:ℝ)) (hqhi : (q:ℝ)≤3*x^2)
    (hM : (M:ℝ)≤2*x^2) (hPcap : (P:ℝ)≤2*x^2) (hMP : (M:ℝ)*(P:ℝ)≤2*x^3)
    (A : Finset ℕ) (s : ℕ) (hA : ∀ a∈A, s≤a ∧ a<s+M)
    (u v : ℕ → ℂ) (hu : ∀ a∈A, ‖u a‖≤W) (hv : ∀ j, ‖v j‖≤W)
    (cut : ℕ → ℕ) (hcut : ∀ a∈A, cut a≤P) :
    ‖∑ a ∈ A, u a*(∑ j ∈ range (cut a), v j*mode (j:ℤ) ((a:ℝ)*t))‖^2 ≤
      6528*x^5*(((Nat.log 2 P:ℕ):ℝ)+2)^2*W^4 := by
  let k := Nat.log 2 P+1
  let N : ℕ := 2^k
  have hx0 : 0<x := zero_lt_one.trans_le hx
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hP' : (0:ℝ)<P := by exact_mod_cast hP
  have hPN : P≤N := (Nat.lt_pow_succ_log_self (by norm_num) P).le
  have hN2 : N≤2*P := by
    dsimp [N,k]
    rw [pow_succ,Nat.mul_comm _ 2]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hP.ne')
  have hN2' : (N:ℝ)≤2*(P:ℝ) := by exact_mod_cast hN2
  have hAcard : A.card≤M := by
    have hsub : A⊆Ico s (s+M) := fun a ha => mem_Ico.mpr (hA a ha)
    have h := card_le_card hsub
    simpa only [Nat.card_Ico,Nat.add_sub_cancel_left] using h
  have size_u : (∑ a ∈ A, ‖u a‖^2)≤(M:ℝ)*W^2 := by
    calc
      _ ≤ ∑ _a ∈ A, W^2 := sum_le_sum fun a ha => pow_le_pow_left₀ (norm_nonneg _) (hu a ha) 2
      _ = (A.card:ℝ)*W^2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hAcard) (sq_nonneg _)
  have size_v : (∑ j ∈ range N, ‖v j‖^2)≤(2*(P:ℝ))*W^2 := by
    calc
      _ ≤ ∑ _j ∈ range N, W^2 := sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hv j) 2
      _ = (N:ℝ)*W^2 := by rw [sum_const,nsmul_eq_mul,card_range]
      _ ≤ _ := mul_le_mul_of_nonneg_right hN2' (sq_nonneg _)
  have hcost₁ : 6*(q:ℝ)+6*(1+2*Real.pi*(N:ℝ))≤96*((q:ℝ)+(P:ℝ)) := by
    have hPiN : 2*Real.pi*(N:ℝ)≤16*(P:ℝ) := by
      have hh : (2*Real.pi)*(N:ℝ)≤8*(2*(P:ℝ)) :=
        mul_le_mul (by nlinarith [Real.pi_lt_four]) hN2' (Nat.cast_nonneg N) (by norm_num)
      linarith
    linarith
  have hdiv : 2*(M:ℝ)*(P:ℝ)/q≤8*x^2 := by
    apply (div_le_iff₀ hq').mpr
    have h1 := mul_le_mul_of_nonneg_left hMP (by norm_num : (0:ℝ)≤2)
    have h2 := mul_le_mul_of_nonneg_left hqlo (show 0≤4*x^2 by positivity)
    nlinarith only [h1,h2]
  have hcost₂ : (1+2*(M:ℝ)/q)*((q:ℝ)+(P:ℝ))≤17*x^2 := by
    have heq : (1+2*(M:ℝ)/q)*((q:ℝ)+(P:ℝ)) = (q:ℝ)+(P:ℝ)+2*(M:ℝ)+2*(M:ℝ)*(P:ℝ)/q := by
      field_simp
      ring
    rw [heq]
    linarith
  have hcost : blockCost q M k ≤ 1632*x^2*((k:ℝ)+1)^2 := by
    have hb : 0≤(blockCount q M:ℝ) := Nat.cast_nonneg _
    have hs : 0≤6*(q:ℝ)+6*(1+2*Real.pi*(N:ℝ)) := by positivity
    have hj := mul_le_mul (blockCount_le q M hq) hcost₁ hs (by positivity : 0≤1+2*(M:ℝ)/q)
    have hEq : (1+2*(M:ℝ)/q)*(96*((q:ℝ)+(P:ℝ))) = 96*((1+2*(M:ℝ)/q)*((q:ℝ)+(P:ℝ))) := by ring
    rw [hEq] at hj
    have z := mul_le_mul_of_nonneg_right (hj.trans (mul_le_mul_of_nonneg_left hcost₂ (by norm_num)))
      (sq_nonneg ((k:ℝ)+1))
    calc
      _ = ((blockCount q M:ℝ)*(6*(q:ℝ)+6*(1+2*Real.pi*(N:ℝ))))*((k:ℝ)+1)^2 := by
        unfold blockCost
        ring
      _ ≤ 96*(17*x^2)*((k:ℝ)+1)^2 := z
      _ = _ := by ring
  have hsum (a : ℕ) (ha : a∈A) : samplePrefix k v (cut a) a t =
      ∑ j ∈ range (cut a), v j*mode (j:ℤ) ((a:ℝ)*t) := by
    unfold samplePrefix
    rw [min_eq_right ((hcut a ha).trans hPN)]
  have main := weighted_interval_prefix hq hc ht A s M k hA u v cut
  have he : (∑ a ∈ A, u a*samplePrefix k v (cut a) a t) =
      ∑ a ∈ A, u a*(∑ j ∈ range (cut a), v j*mode (j:ℤ) ((a:ℝ)*t)) :=
    sum_congr rfl fun a ha => congrArg (u a * ·) (hsum a ha)
  rw [he] at main
  refine main.trans ?_
  have hcost0 : 0≤blockCost q M k := by unfold blockCost; positivity
  have hb := mul_le_mul (mul_le_mul size_u hcost hcost0 (by positivity)) size_v
    (sum_nonneg fun j _ => sq_nonneg _) (by positivity)
  calc
    _ ≤ ((M:ℝ)*W^2)*(1632*x^2*((k:ℝ)+1)^2)*(2*(P:ℝ)*W^2) := hb
    _ = ((M:ℝ)*(P:ℝ))*(3264*x^2*((k:ℝ)+1)^2*W^4) := by ring
    _ ≤ (2*x^3)*(3264*x^2*((k:ℝ)+1)^2*W^4) :=
      mul_le_mul_of_nonneg_right hMP (by positivity)
    _ = _ := by dsimp [k]; push_cast; ring


end
end GoldbachType2RationalSlab
end

section
/-! Dyadic division of the outer divisor gives the central-band hyperbola
bound without a separate split by which factor is shorter. -/

open Finset DyadicMixedB4Fourier GoldbachType2RationalSlab

namespace GoldbachType2NormalizedHyperbola

noncomputable section

def prefixHyperbola (n A : ℕ) (u v : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ a ∈ Icc 1 A, u a*(∑ b ∈ range (min A (n/a)+1), v b*mode (b:ℤ) ((a:ℝ)*t))

theorem log_mono {a b : ℕ} (ha : 0<a) (hab : a≤b) : Nat.log 2 a≤Nat.log 2 b :=
  Nat.le_log_of_pow_le (by norm_num) ((Nat.pow_log_le_self 2 ha.ne').trans hab)

theorem dyadic_shell_partition {V : Type*} [AddCommMonoid V] (A : ℕ) (f : ℕ → V) :
    (∑ a ∈ Icc 1 A, f a) = ∑ k ∈ range (Nat.log 2 A+1),
      ∑ a ∈ (Icc 1 A).filter (fun a => k=Nat.log 2 a), f a := by
  classical
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  have h := log_mono (mem_Icc.mp ha).1 (mem_Icc.mp ha).2
  have hmem : Nat.log 2 a∈range (Nat.log 2 A+1) := mem_range.mpr (Nat.lt_succ_of_le h)
  simp [hmem]

theorem finite_sq_sum {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ S, f i‖^2≤(S.card:ℝ)*∑ i ∈ S, ‖f i‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S f) 2
  have hcs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => ‖f i‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hcs
  exact h.trans hcs

set_option maxHeartbeats 1000000 in
theorem hyperbola_rational_bound (n A q c : ℕ) (hA0 : 0<A) (hAn : A≤n)
    (hq : 0<q) (hc : c.Coprime q) {t x W : ℝ} (ht : |t-(c:ℝ)/q|≤1/((q:ℝ)^2))
    (hx : 1≤x) (hn : (n:ℝ)≤x^3) (hA : (A:ℝ)≤x^2) (hW : 0≤W)
    (hqlo : x≤2*(q:ℝ)) (hqhi : (q:ℝ)≤3*x^2)
    (u v : ℕ → ℂ) (hu : ∀ a, ‖u a‖≤W) (hv : ∀ b, ‖v b‖≤W) :
    ‖prefixHyperbola n A u v t‖^2≤6528*x^5*(((Nat.log 2 (n+1):ℕ):ℝ)+2)^4*W^4 := by
  classical
  let S := range (Nat.log 2 A+1)
  let L := (Nat.log 2 (n+1):ℝ)+2
  let f (a : ℕ) := u a*(∑ b ∈ range (min A (n/a)+1), v b*mode (b:ℤ) ((a:ℝ)*t))
  let g (k : ℕ) := ∑ a ∈ (Icc 1 A).filter (fun a => k=Nat.log 2 a), f a
  have hL : 0≤L := by dsimp [L]; positivity
  have hx0 : 0<x := zero_lt_one.trans_le hx
  have hx23 : x^2≤x^3 := pow_le_pow_right₀ hx (by decide)
  have shell (k : ℕ) (hk : k∈S) : ‖g k‖^2≤6528*x^5*L^2*W^4 := by
    let M : ℕ := 2^k
    let P : ℕ := min A (n/M)+1
    let T := (Icc 1 A).filter (fun a => k=Nat.log 2 a)
    have hM0 : 0<M := by dsimp [M]; positivity
    have hP0 : 0<P := Nat.succ_pos _
    have hMA : M≤A := (Nat.pow_le_pow_right (by norm_num : 0<2) (Nat.le_of_lt_succ (mem_range.mp hk))).trans
      (Nat.pow_log_le_self 2 hA0.ne')
    have hM : (M:ℝ)≤x^2 := (by exact_mod_cast hMA : (M:ℝ)≤A).trans hA
    have hP : (P:ℝ)≤2*x^2 := by
      have hn : P≤A+1 := Nat.succ_le_succ (min_le_left _ _)
      have hr : (P:ℝ)≤(A:ℝ)+1 := by exact_mod_cast hn
      nlinarith only [hr,hA,one_le_pow₀ hx (n := 2)]
    have hMP : (M:ℝ)*(P:ℝ)≤2*x^3 := by
      have h₀ : M*(min A (n/M))≤n := (Nat.mul_le_mul_left M (min_le_right _ _)).trans
        (by simpa only [Nat.mul_comm] using Nat.div_mul_le_self n M)
      have h₁ : M*P≤n+M := by dsimp [P]; rw [Nat.mul_add,mul_one]; omega
      have h₂ : (M:ℝ)*(P:ℝ)≤(n:ℝ)+(M:ℝ) := by exact_mod_cast h₁
      linarith only [h₂,hn,hM,hx23]
    have hwidth (a : ℕ) (ha : a∈T) : M≤a ∧ a<M+M := by
      obtain ⟨hia,hk'⟩ := mem_filter.mp ha
      have hp := Nat.pow_log_le_self 2 (Nat.ne_of_gt (mem_Icc.mp hia).1)
      have hq := Nat.lt_pow_succ_log_self (by norm_num : 1<2) a
      rw [←hk'] at hp hq
      exact ⟨hp,by simpa only [M,pow_succ,mul_two] using hq⟩
    have hcut (a : ℕ) (ha : a∈T) : min A (n/a)+1≤P := by
      dsimp [P]
      apply Nat.succ_le_succ
      have hd : n/a≤n/M := (Nat.le_div_iff_mul_le hM0).mpr
        ((Nat.mul_le_mul_left (n/a) (hwidth a ha).1).trans (Nat.div_mul_le_self n a))
      exact min_le_min_left A hd
    have hh := normalized_slab hq hc hP0 ht hx hW hqlo hqhi (hM.trans (by nlinarith)) hP hMP T M
      hwidth u v (fun a _ => hu a) hv (fun a => min A (n/a)+1) hcut
    have hPn : P≤n+1 := (Nat.succ_le_succ (min_le_left _ _)).trans (Nat.succ_le_succ hAn)
    have hlog : (Nat.log 2 P:ℝ)+2≤L := by
      have h := log_mono hP0 hPn
      dsimp [L]
      exact add_le_add (by exact_mod_cast h) le_rfl
    have hsq := pow_le_pow_left₀ (show 0≤(Nat.log 2 P:ℝ)+2 by positivity) hlog 2
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity))
  have hcard : (S.card:ℝ)≤L := by
    have h := log_mono hA0 (hAn.trans (Nat.le_succ _))
    have h' : (Nat.log 2 A:ℝ)≤(Nat.log 2 (n+1):ℝ) := by exact_mod_cast h
    dsimp [S,L]
    rw [card_range,Nat.cast_add,Nat.cast_one]
    linarith
  change ‖∑ a ∈ Icc 1 A, f a‖^2≤_
  rw [dyadic_shell_partition A f]
  change ‖∑ k ∈ S, g k‖^2≤_
  calc
    _ ≤ (S.card:ℝ)*∑ k ∈ S, ‖g k‖^2 := finite_sq_sum S g
    _ ≤ (S.card:ℝ)*∑ _k ∈ S, 6528*x^5*L^2*W^4 :=
      mul_le_mul_of_nonneg_left (sum_le_sum shell) (Nat.cast_nonneg _)
    _ = (S.card:ℝ)^2*(6528*x^5*L^2*W^4) := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ L^2*(6528*x^5*L^2*W^4) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) (by positivity)
    _ = _ := by dsimp [L]; ring


end
end GoldbachType2NormalizedHyperbola
end

section
/-! Pointwise control for the full central Vaughan band on the frozen deep
arcs. A Dirichlet denominator above the wide cutoff preserves the n^(5/3)
square bound up to the divisor and logarithm envelopes. -/

open Finset GoldbachTransitionSquare DyadicMixedB4Fourier
  GoldbachType2RationalPrefix GoldbachType2NormalizedHyperbola

namespace GoldbachType2CentralDeepBound

noncomputable section

def centralEnd (n : ℕ) : ℕ := ⌊(n:ℝ)^(2/3:ℝ)⌋₊

def centralWeight (n : ℕ) : ℕ → ℝ :=
  band (cutoffU n) (cutoffB n) (centralEnd n) ArithmeticFunction.vonMangoldt

def mobFactor (n a : ℕ) : ℂ :=
  if cutoffB n<a ∧ a≤centralEnd n then (lowMoebiusWeight (cutoffU n) a:ℝ) else 0

def mangFactor (n b : ℕ) : ℂ :=
  if cutoffU n<b ∧ b≤centralEnd n then (ArithmeticFunction.vonMangoldt b:ℝ) else 0

def cubeScale (n : ℕ) : ℝ := (n:ℝ)^(1/3:ℝ)

theorem cubeScale_pow (n k : ℕ) : (cubeScale n)^k = (n:ℝ)^((k:ℝ)/3) := by
  unfold cubeScale
  rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg n)]
  congr 1
  ring

theorem cubeScale_cube (n : ℕ) : (cubeScale n)^3 = (n:ℝ) := by rw [cubeScale_pow]; norm_num

theorem centralEnd_le_self (n : ℕ) (hn : 1≤n) : centralEnd n≤n := by
  have h := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤n by exact_mod_cast hn)
    (show (2/3:ℝ)≤1 by norm_num)
  rw [Real.rpow_one] at h
  unfold centralEnd
  exact Nat.floor_le_of_le h

theorem cofactor_le_centralEnd {n a : ℕ} (hn : 1≤n) (ha : cutoffB n<a) : n/a≤centralEnd n := by
  let x := cubeScale n
  have hx : 1≤x := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hx0 : 0<x := zero_lt_one.trans_le hx
  have h_a : x < (a:ℝ) := by
    have he : x<((cutoffB n:ℕ):ℝ)+1 := Nat.lt_floor_add_one _
    exact he.trans_le (by exact_mod_cast Nat.succ_le_of_lt ha)
  have hmul : ((n/a:ℕ):ℝ)*(a:ℝ)≤(n:ℝ) := by exact_mod_cast Nat.div_mul_le_self n a
  have hb : ((n/a:ℕ):ℝ)≤x^2 := by
    have hh := (mul_le_mul_of_nonneg_left h_a.le (Nat.cast_nonneg (α:=ℝ) (n/a))).trans hmul
    rw [← cubeScale_cube n] at hh
    change ((n/a:ℕ):ℝ)*x≤x^3 at hh
    rw [show x^3=x^2*x by ring] at hh
    exact le_of_mul_le_mul_right hh hx0
  unfold centralEnd
  exact Nat.le_floor (hb.trans_eq (by dsimp [x]; rw [cubeScale_pow]; norm_num))

theorem phase_mul_mode (a b : ℕ) (t : ℝ) : phase (((a*b:ℕ):ℝ)*t)=mode (b:ℤ) ((a:ℝ)*t) := by
  unfold phase mode frequency
  push_cast
  congr 1
  ring

theorem central_definition (n : ℕ) (hn : 1≤n) (t : ℝ) :
    fourierSum n (centralWeight n) t = prefixHyperbola n (centralEnd n) (mobFactor n) (mangFactor n) t := by
  classical
  let U := cutoffU n
  let B := cutoffB n
  let A := centralEnd n
  let f (a b : ℕ) : ℂ := if B<a ∧ a≤A ∧ U<b then
    (((lowMoebiusWeight U a*ArithmeticFunction.vonMangoldt b:ℝ):ℂ)*phase (((a*b:ℕ):ℝ)*t)) else 0
  have hAn : A≤n := centralEnd_le_self n hn
  have hRow (m : ℕ) : (centralWeight n m:ℂ)*phase ((m:ℝ)*t) = ∑ a ∈ m.divisors, f a (m/a) := by
    unfold centralWeight band
    rw [Complex.ofReal_sum,sum_mul,sum_filter]
    refine sum_congr rfl fun a ha => ?_
    have hm : a*(m/a)=m := by rw [mul_comm]; exact Nat.div_mul_cancel (Nat.dvd_of_mem_divisors ha)
    by_cases h : B < a ∧ a≤A ∧ U < m/a
    · have h' : cutoffB n<a ∧ a≤centralEnd n ∧ cutoffU n < m/a := h
      simp only [f,ite_eq_left h,ite_eq_left h',hm,U]
    · have h' : ¬(cutoffB n<a ∧ a≤centralEnd n ∧ cutoffU n < m/a) := h
      simp only [f,ite_eq_right h,ite_eq_right h']
  have rangeForm (k : ℕ) : range (k+1) = insert 0 (Icc 1 k) := by
    ext m
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  have hzero : centralWeight n 0=0 := by simp [centralWeight,band]
  have hsub : Icc 1 A⊆Icc 1 n := fun a ha => mem_Icc.mpr ⟨(mem_Icc.mp ha).1,(mem_Icc.mp ha).2.trans hAn⟩
  calc
    _ = ∑ m ∈ Icc 1 n, ∑ a ∈ m.divisors, f a (m/a) := by
      unfold fourierSum
      rw [rangeForm n,sum_insert (by simp),hzero,Complex.ofReal_zero,zero_mul,zero_add]
      exact sum_congr rfl fun m _ => hRow m
    _ = ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 (n/a), f a b := finite_divisor_hyperbola n f
    _ = ∑ a ∈ Icc 1 A, ∑ b ∈ Icc 1 (n/a), f a b := by
      symm
      refine sum_subset hsub fun a ha hout => ?_
      have hA : ¬a≤A := fun hh => hout (mem_Icc.mpr ⟨(mem_Icc.mp ha).1,hh⟩)
      exact sum_eq_zero fun b _ => by simp [f,hA]
    _ = _ := by
      unfold prefixHyperbola
      refine sum_congr rfl fun a ha => ?_
      have haA := (mem_Icc.mp ha).2
      by_cases hBa : B<a
      · have hbA : n/a≤A := cofactor_le_centralEnd hn hBa
        rw [min_eq_right hbA,rangeForm (n/a),sum_insert (by simp)]
        have hz : mangFactor n 0=0 := by simp [mangFactor]
        rw [hz,zero_mul,zero_add,mul_sum]
        refine sum_congr rfl fun b hb => ?_
        have hBA := (mem_Icc.mp hb).2.trans hbA
        by_cases hU : U<b
        · have hf : B<a ∧ a≤A ∧ U<b := ⟨hBa,haA,hU⟩
          have hma : cutoffB n<a ∧ a≤centralEnd n := ⟨hBa,haA⟩
          have hmb : cutoffU n<b ∧ b≤centralEnd n := ⟨hU,hBA⟩
          simp only [f,mobFactor,mangFactor,ite_eq_left hf,ite_eq_left hma,
            ite_eq_left hmb,phase_mul_mode,Complex.ofReal_mul]
          ring
        · simp [f,mangFactor,hU,U]
      · have hm : mobFactor n a=0 := by simp [mobFactor,hBa,B]
        rw [hm,zero_mul]
        exact sum_eq_zero fun b _ => by simp [f,hBa]

theorem deep_denominator_box (n : ℕ) (hn : 2≤n) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1)
    (hdeep : t∉wide n (cutoffB n) (arcHeight n)) :
    ∃ q c : ℕ, 0<q ∧ c.Coprime q ∧ cubeScale n≤2*(q:ℝ) ∧ (q:ℝ)≤3*(cubeScale n)^2 ∧
      |t-(c:ℝ)/q|≤1/((q:ℝ)^2) := by
  let B := cutoffB n
  let H := arcHeight n
  let x := cubeScale n
  have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hx : 1≤x := Real.one_le_rpow (by exact_mod_cast (show 1≤n by omega)) (by norm_num)
  have hx0 : 0<x := zero_lt_one.trans_le hx
  have hB : 1≤B := (Nat.one_le_floor_iff x).mpr hx
  have hBr : (1:ℝ)≤B := by exact_mod_cast hB
  have hBx : x≤2*(B:ℝ) := by
    have h := Nat.lt_floor_add_one x
    change x<(B:ℝ)+1 at h
    linarith
  have hHB : B≤H := by
    have hl : 1≤Nat.log 2 (n+2) := Nat.log_pos (by decide) (by omega)
    change B≤256*B*(Nat.log 2 (n+2))^2
    have hm := Nat.mul_le_mul (show B≤256*B by omega) (Nat.pow_le_pow_left hl 2)
    simpa using hm
  have hH' : (0:ℝ)<H := by exact_mod_cast hB.trans hHB
  let D := ⌈(n:ℝ)/(H:ℝ)⌉₊
  have hDa : (n:ℝ)/(H:ℝ)≤(D:ℝ) := Nat.le_ceil _
  have hD0 : 0<D := by
    by_contra! hh
    have he : D=0 := by omega
    rw [he,Nat.cast_zero] at hDa
    exact (not_le_of_gt (div_pos hnR hH')) hDa
  have hdir : 1/((D:ℝ)+1)≤(H:ℝ)/n := by
    apply (div_le_div_iff₀ (by positivity) hnR).mpr
    have he := (div_le_iff₀ hH').mp hDa
    nlinarith only [he,hH']
  obtain ⟨q,c,hq,hqB,hqD,_,hc,ht'⟩ := deep_rational_approximation n B H D (by omega) hD0 hdir ht hdeep
  refine ⟨q,c,hq,hc,hBx.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hqB.le) (by norm_num)),?_,ht'⟩
  have hHlo : x≤2*(H:ℝ) := hBx.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hHB) (by norm_num))
  have hratio : (n:ℝ)/(H:ℝ)≤2*x^2 := by
    apply (div_le_iff₀ hH').mpr
    have hh := mul_le_mul_of_nonneg_left hHlo (sq_nonneg x)
    have he : x^3=(n:ℝ) := cubeScale_cube n
    nlinarith only [hh,he]
  have hD1 : (D:ℝ)<(n:ℝ)/(H:ℝ)+1 := Nat.ceil_lt_add_one (div_nonneg hnR.le hH'.le)
  have hDr : (q:ℝ)≤D := by exact_mod_cast hqD
  linarith [one_le_pow₀ hx (n := 2)]

theorem central_pointwise_finite (n : ℕ) (hn : 2≤n) (T : ℝ) (hT : 0≤T)
    (hdiv : ∀ m≤n, (m.divisors.card:ℝ)≤T) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1)
    (hdeep : t∉wide n (cutoffB n) (arcHeight n)) :
    ‖fourierSum n (centralWeight n) t‖^2≤6528*(n:ℝ)^(5/3:ℝ)*
      ((Nat.log 2 (n+1):ℝ)+2)^4*(max T (Real.log n))^4 := by
  have hn1 : 1≤n := by omega
  have hAn := centralEnd_le_self n hn1
  have hA0 : 0<centralEnd n := (Nat.one_le_floor_iff ((n:ℝ)^(2/3:ℝ))).mpr
    (Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num))
  let x := cubeScale n
  have hx : 1≤x := Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
  have hA : (centralEnd n:ℝ)≤x^2 := by
    have hh : x^2=(n:ℝ)^(2/3:ℝ) := by dsimp [x]; rw [cubeScale_pow]; norm_num
    rw [hh]
    exact Nat.floor_le (by positivity)
  let W := max T (Real.log n)
  have hW : 0≤W := hT.trans (le_max_left _ _)
  have hu (a : ℕ) : ‖mobFactor n a‖≤W := by
    unfold mobFactor
    split_ifs with hh
    · rw [Complex.norm_real,Real.norm_eq_abs]
      exact (abs_lowMoebiusWeight_le ..).trans ((hdiv a (hh.2.trans hAn)).trans (le_max_left _ _))
    · simpa only [norm_zero] using hW
  have hv (b : ℕ) : ‖mangFactor n b‖≤W := by
    unfold mangFactor
    split_ifs with hh
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      refine ArithmeticFunction.vonMangoldt_le_log.trans (le_trans ?_ (le_max_right _ _))
      exact Real.log_le_log (by exact_mod_cast (Nat.zero_le _).trans_lt hh.1) (by exact_mod_cast hh.2.trans hAn)
    · simpa only [norm_zero] using hW
  obtain ⟨q,c,hq,hc,hqlo,hqhi,ht'⟩ := deep_denominator_box n hn ht hdeep
  rw [central_definition n hn1]
  have hb := hyperbola_rational_bound n _ q c hA0 hAn hq hc ht' hx (cubeScale_cube n).symm.le hA hW hqlo hqhi
    (mobFactor n) (mangFactor n) hu hv
  exact hb.trans_eq (by rw [show x^5=(n:ℝ)^(5/3:ℝ) by dsimp [x]; rw [cubeScale_pow]; norm_num])

theorem log2_succ_le_four_log (n : ℕ) (hn : 2≤n) : (Nat.log 2 (n+1):ℝ)≤4*Real.log n := by
  have h := Real.natLog_le_logb (n+1) 2
  rw [Real.logb] at h
  push_cast at h
  have h₂ : (1/2:ℝ)≤Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hN : (2:ℝ)≤n := by exact_mod_cast hn
  have hs : (n:ℝ)+1≤(n:ℝ)^2 := by nlinarith [mul_nonneg (show (0:ℝ)≤n-2 by linarith) (show (0:ℝ)≤n+1 by positivity)]
  have hl := Real.log_le_log (by positivity : 0<(n:ℝ)+1) hs
  norm_num [Real.log_pow] at hl
  have hd := (le_div_iff₀ (by linarith : 0<Real.log 2)).mp h
  have hm := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 (n+1)))
  linarith

theorem central_pointwise_power : ∃ C : ℝ, 0<C ∧ ∀ n ≥ 2,
    ∀ t∈Set.Icc (0:ℝ) 1, t∉wide n (cutoffB n) (arcHeight n) →
      ‖fourierSum n (centralWeight n) t‖^2≤C*(n:ℝ)^(641/384:ℝ) := by
  obtain ⟨D,hD,hdiv⟩ := TypeTwoDiagonal.fine_divisor_envelope
  let C : ℝ := 6528*12290^4*(D+3072)^4
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro n hn t ht hdeep
  let z := TypeTwoDiagonal.scale n
  have hn0 : 0<n := by omega
  have hnR : (0:ℝ)<n := by exact_mod_cast hn0
  have hz : 1≤z := TypeTwoDiagonal.scale_one hn0
  have hlog : Real.log n≤3072*z :=
    (Real.log_le_rpow_div (x:=(n:ℝ)) hnR.le (by norm_num : (0:ℝ)<1/3072)).trans_eq (by
      dsimp [z,TypeTwoDiagonal.scale]
      ring)
  have hlogN : (Nat.log 2 (n+1):ℝ)+2≤12290*z := by linarith [log2_succ_le_four_log n hn]
  have hz8 : z^8=(n:ℝ)^(1/384:ℝ) := by dsimp [z]; rw [TypeTwoDiagonal.scale_power]; norm_num
  have hT : 0≤D*z := by positivity
  have hMax : max (D*z) (Real.log n)≤(D+3072)*z := by
    apply max_le
    · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · exact hlog.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hh := central_pointwise_finite n hn (D*z) hT (hdiv n) ht hdeep
  refine hh.trans ?_
  calc
    _ ≤ 6528*(n:ℝ)^(5/3:ℝ)*(12290*z)^4*((D+3072)*z)^4 := by
      have h0 : 0 ≤ max (D*z) (Real.log n) := hT.trans (le_max_left _ _)
      have h1 := pow_le_pow_left₀ h0 hMax 4
      have h2 := pow_le_pow_left₀ (show 0≤(Nat.log 2 (n+1):ℝ)+2 by positivity) hlogN 4
      exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h1 (by positivity) (by positivity)
    _ = C*((n:ℝ)^(5/3:ℝ)*z^8) := by dsimp [C]; ring
    _ = _ := by rw [hz8,← Real.rpow_add hnR]; norm_num


end
end GoldbachType2CentralDeepBound
end

section
/-! Moving-mask moment estimate for the actual central band. This adapts the
accepted B22 coefficient-freezing interface to the full von Mangoldt weight
and the B33 cutoffs. -/

open Finset MeasureTheory GoldbachTransitionSquare TypeTwoDiagonal GoldbachType2CentralDeepBound
open scoped Interval

namespace GoldbachType2CentralMomentClasses

noncomputable section

def params (n : ℕ) : BandParams := ⟨n,cutoffU n,cutoffB n,centralEnd n,cutoffL n⟩

def fullPad (P : BandParams) (m : ℕ) : ℝ := if m ≤ P.top then
  band P.mob P.lo P.hi ArithmeticFunction.vonMangoldt m else 0

def spectrum (N : ℕ) (P : BandParams) : ℝ → ℂ := fourierSum N (fullPad P)

def centralValue (n : ℕ) : ℂ := pairIntegral (deep n) n (centralWeight n) (centralWeight n)

theorem params_ordered {n m : ℕ} (h : n ≤ m) : Below (params n) (params m) := by
  refine ⟨h,?_,?_,?_,?_⟩ <;>
    exact Nat.floor_le_floor (Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast h) (by norm_num))

theorem params_positive {n : ℕ} (h : 0 < n) : Below ⟨1,1,1,1,1⟩ (params n) := by
  refine ⟨h,?_,?_,?_,?_⟩ <;>
    exact (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow (by exact_mod_cast h) (by norm_num))

theorem fullPad_eq_off_changes {N m : ℕ} (P Q : BandParams) (hmN : m ≤ N)
    (hout : m ∉ changes N P Q) : fullPad P m=fullPad Q m := by
  classical
  by_cases h0 : m=0
  · subst m
    simp [fullPad,band]
  have hm : m ∈ Ioc 0 N := mem_Ioc.mpr ⟨Nat.pos_of_ne_zero h0,hmN⟩
  simp only [changes,mem_union,not_or] at hout
  obtain ⟨⟨⟨⟨ht,hu⟩,hl⟩,hb⟩,_⟩ := hout
  have top : m ≤ P.top ↔ m ≤ Q.top := by simp only [mem_Ioc] at ht; omega
  unfold fullPad
  rw [if_congr top rfl rfl]
  by_cases hq : m ≤ Q.top
  · simp only [ite_eq_left hq,band]
    have membership (a : ℕ) (ha : a ∈ m.divisors) :
        (P.lo < a ∧ a ≤ P.hi ∧ P.mob < m/a) ↔ (Q.lo < a ∧ a ≤ Q.hi ∧ Q.mob < m/a) := by
      have hdiv := Nat.dvd_of_mem_divisors ha
      have hlo := same_side hm hl hdiv
      have hhi := same_side hm hb hdiv
      have hmo := same_side hm hu (Nat.div_dvd_of_dvd hdiv)
      omega
    rw [filter_congr membership]
    refine sum_congr rfl fun a ha => ?_
    have hdiv := Nat.dvd_of_mem_divisors (mem_filter.mp ha).1
    congr 1
    unfold lowMoebiusWeight
    congr 1
    apply filter_congr
    intro d hd
    have h := same_side hm hu ((Nat.dvd_of_mem_divisors hd).trans hdiv)
    omega
  · simp [hq]

theorem fullPad_l2_change {N M : ℕ} (P Q : BandParams) {W : ℝ}
    (hp : ∀ m ≤ N, |fullPad P m| ≤ W) (hq : ∀ m ≤ N, |fullPad Q m| ≤ W)
    (hchanges : M*(changes N P Q).card ≤ 5*N) :
    (M:ℝ)*(∑ m ∈ range (N+1), (fullPad P m-fullPad Q m)^2) ≤ 20*(N:ℝ)*W^2 := by
  classical
  let F := (range (N+1)).filter fun m => m ∈ changes N P Q
  have hsum : (∑ m ∈ range (N+1), (fullPad P m-fullPad Q m)^2) ≤ (F.card:ℝ)*4*W^2 := by
    calc
      _ ≤ ∑ m ∈ range (N+1), if m ∈ changes N P Q then 4*W^2 else 0 := by
        refine sum_le_sum fun m hm => ?_
        have mn := Nat.le_of_lt_succ (mem_range.mp hm)
        split_ifs with h
        · have ha := (abs_sub (fullPad P m) (fullPad Q m)).trans (add_le_add (hp m mn) (hq m mn))
          have hh := pow_le_pow_left₀ (abs_nonneg _) ha 2
          rw [sq_abs] at hh
          linarith only [hh]
        · rw [fullPad_eq_off_changes P Q mn h]
          simp
      _ = _ := by rw [←sum_filter,sum_const,nsmul_eq_mul]; change (F.card:ℝ)*(4*W^2)=_; ring
  have hcard : F.card ≤ (changes N P Q).card := card_le_card (fun m hm => (mem_filter.mp hm).2)
  have hc : (M:ℝ)*(F.card:ℝ) ≤ 5*(N:ℝ) := by exact_mod_cast (Nat.mul_le_mul_left M hcard).trans hchanges
  have hi := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α:=ℝ) M)
  have hj := mul_le_mul_of_nonneg_right hc (sq_nonneg W)
  nlinarith only [hi,hj]

theorem spectrum_actual {N n : ℕ} (hn : n ≤ N) :
    spectrum N (params n)=fourierSum n (centralWeight n) := by
  funext t
  unfold spectrum fourierSum
  have sub : range (n+1)⊆range (N+1) := range_subset_range.mpr (Nat.succ_le_succ hn)
  calc
    _ = ∑ m ∈ range (n+1), (fullPad (params n) m:ℂ)*GoldbachTransitionSquare.phase ((m:ℝ)*t) := by
      symm
      apply sum_subset sub
      intro m _ hm
      have hg : ¬m ≤ n := fun h => hm (mem_range.mpr (Nat.lt_succ_of_le h))
      simp [fullPad,params,hg]
    _ = _ := by
      refine sum_congr rfl fun m hm => ?_
      simp [fullPad,params,centralWeight,Nat.le_of_lt_succ (mem_range.mp hm)]

theorem spectrum_mass (N : ℕ) (P : BandParams) : mass Set.univ (spectrum N P) =
    ∑ m ∈ range (N+1), (fullPad P m)^2 := by
  unfold mass spectrum unitMeasure
  rw [Set.indicator_univ,←intervalIntegral.integral_of_le zero_le_one]
  exact GoldbachTransitionFourier.continuous_parseval N (fullPad P)

theorem spectrum_mass_sub (N : ℕ) (P Q : BandParams) :
    mass Set.univ (fun t => spectrum N P t-spectrum N Q t) =
      ∑ m ∈ range (N+1), (fullPad P m-fullPad Q m)^2 := by
  unfold mass spectrum unitMeasure
  simp only [Set.indicator_univ,←fourierSum_sub]
  rw [←intervalIntegral.integral_of_le zero_le_one]
  exact GoldbachTransitionFourier.continuous_parseval N _

theorem spectrum_energy (N : ℕ) (P : BandParams) {W : ℝ} (hW : ∀ m ≤ N, |fullPad P m| ≤ W) :
    mass Set.univ (spectrum N P) ≤ ((N:ℝ)+1)*W^2 := by
  rw [spectrum_mass]
  calc
    _ ≤ ∑ _m ∈ range (N+1), W^2 := by
      refine sum_le_sum fun m hm => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hW m (Nat.le_of_lt_succ (mem_range.mp hm))) 2
    _ = _ := by simp [sum_const,nsmul_eq_mul]

theorem coefficient_spectrum {N n : ℕ} (h : n ≤ N) :
    centralValue n=coefficient (deep n) (fun t => (spectrum N (params n) t)^2) n := by
  rw [spectrum_actual h]
  unfold centralValue pairIntegral coefficient
  rw [intervalIntegral.integral_of_le zero_le_one]
  simp only [pow_two]
  rfl

theorem full_cell_moment (k M N : ℕ) (hk : 32 ≤ k) (hM : 0 < M) (S : Finset ℕ)
    (hS : ∀ i ∈ S, octave k ≤ i ∧ i ≤ 8*octave k) (hN : ∀ i ∈ S, i ≤ N)
    (P : BandParams) (T W s : ℝ) (hT : 0 < T) (hs : 0 < s)
    (hW : ∀ m ≤ N, |fullPad P m| ≤ W) (hWn : ∀ i ∈ S, ∀ m ≤ N, |fullPad (params i) m| ≤ W)
    (hchanges : ∀ i ∈ S, M*(changes N (params i) P).card ≤ 5*N)
    (hcap : ∀ i ∈ S, ∀ t ∈ Set.Ioc (0:ℝ) 1, t ∈ deep i → ‖spectrum N (params i) t‖ ≤ T) :
    (∑ i ∈ S, ‖centralValue i‖^2) ≤ 2*(S.card:ℝ)*(freezeCost N M W s)^2+
      2*logCost k*T^2*(((N:ℝ)+1)*W^2) := by
  let y := spectrum N P
  let g := fun t => (clip T (y t))^2
  have hy : Continuous y := continuous_fourierSum ..
  have hg : Continuous g := ((clip_continuous hT).comp hy).pow 2
  have ey := spectrum_energy N P hW
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have err (i : ℕ) (hi : i ∈ S) : ‖centralValue i-coefficient (deep i) g i‖ ≤ freezeCost N M W s := by
    have ex := spectrum_energy N (params i) (hWn i hi)
    have d : mass Set.univ (fun t => spectrum N (params i) t-y t) ≤ 20*(N:ℝ)*W^2/M := by
      rw [le_div_iff₀ hM',mul_comm,spectrum_mass_sub]
      exact fullPad_l2_change (params i) P (hWn i hi) hW (hchanges i hi)
    have hd : MeasurableSet (deep i) := (wide_measurable ..).compl
    rw [coefficient_spectrum (hN i hi)]
    apply (clipped_coefficient_error (deep i) hd (spectrum N (params i)) y (continuous_fourierSum ..)
      hy i hT hs (hcap i hi)).trans
    apply add_le_add (mul_le_mul_of_nonneg_left d (by positivity)) (mul_le_mul_of_nonneg_left _ (by positivity))
    change mass Set.univ (spectrum N (params i))+mass Set.univ y ≤ _
    linarith only [ex,ey]
  have sumB := block_bessel k hk S hS g hg
  change _ ≤ logCost k*mass Set.univ g at sumB
  have L : 0 ≤ logCost k := by unfold logCost; positivity
  have massB := (mass_clipped_square hT y hy).trans (mul_le_mul_of_nonneg_left ey (sq_nonneg T))
  calc
    _ ≤ ∑ i ∈ S, 2*((freezeCost N M W s)^2+‖coefficient (deep i) g i‖^2) := by
      refine sum_le_sum fun i hi => (sq_triangle (centralValue i) (coefficient (deep i) g i)).trans ?_
      gcongr
      exact err i hi
    _ = 2*((S.card:ℝ)*(freezeCost N M W s)^2+∑ i ∈ S, ‖coefficient (deep i) g i‖^2) := by
      rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
    _ ≤ _ := by nlinarith only [sumB.trans (mul_le_mul_of_nonneg_left massB L)]

theorem power_floor_ratio {X i : ℕ} (hX : 0 < X) (hi : i ≤ 8*X) {e : ℝ} (he : 0 ≤ e) (h₁ : e ≤ 1) :
    ⌊(i:ℝ)^e⌋₊ ≤ 16*⌊(X:ℝ)^e⌋₊ := by
  let z := (X:ℝ)^e
  let a := ⌊z⌋₊
  have hz : 1 ≤ z := Real.one_le_rpow (by exact_mod_cast hX) he
  have ha : 1 ≤ a := (Nat.one_le_floor_iff z).mpr hz
  have haR : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hza : z ≤ 2*(a:ℝ) := by
    have hh : z < (a:ℝ)+1 := Nat.lt_floor_add_one z
    linarith
  have hpow : (8:ℝ)^e ≤ 8 := (Real.rpow_le_rpow_of_exponent_le (by norm_num) h₁).trans_eq (Real.rpow_one _)
  have hi' : (i:ℝ) ≤ 8*(X:ℝ) := by exact_mod_cast hi
  have hs : (⌊(i:ℝ)^e⌋₊:ℝ) ≤ 16*(a:ℝ) := by
    calc
      _ ≤ (i:ℝ)^e := Nat.floor_le (by positivity)
      _ ≤ (8*(X:ℝ))^e := Real.rpow_le_rpow (Nat.cast_nonneg i) hi' he
      _ = (8:ℝ)^e*z := Real.mul_rpow (by norm_num) (Nat.cast_nonneg X)
      _ ≤ 8*z := mul_le_mul_of_nonneg_right hpow (zero_le_one.trans hz)
      _ ≤ 16*(a:ℝ) := (mul_le_mul_of_nonneg_left hza (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by ring)
  exact_mod_cast hs

theorem label_bound (M X i : ℕ) (hX : 0 < X) (hi : i ≤ 8*X) : label M (params X) (params i) ≤ 80*M := by
  have hb {a b : ℕ} (ha : 0 < a) (hle : b ≤ 16*a) : bucket M a b ≤ 16*M := by
    unfold bucket
    calc
      _ ≤ (M*(16*a))/a := Nat.div_le_div_right (Nat.mul_le_mul_left _ hle)
      _ = _ := by rw [show M*(16*a)=(16*M)*a by ring,Nat.mul_div_cancel _ ha]
  obtain ⟨ht,hu,hlo,hhi,hp⟩ := params_positive hX
  have hTop := hb ht (show (params i).top ≤ 16*(params X).top by change i ≤ 16*X; omega)
  have hU : bucket M (params X).mob (params i).mob ≤ 16*M :=
    hb hu (power_floor_ratio hX hi (show (0:ℝ) ≤ 1/16 by norm_num) (by norm_num))
  have hLo : bucket M (params X).lo (params i).lo ≤ 16*M :=
    hb hlo (power_floor_ratio hX hi (show (0:ℝ) ≤ 1/3 by norm_num) (by norm_num))
  have hHi : bucket M (params X).hi (params i).hi ≤ 16*M :=
    hb hhi (power_floor_ratio hX hi (show (0:ℝ) ≤ 2/3 by norm_num) (by norm_num))
  have hP : bucket M (params X).primeLo (params i).primeLo ≤ 16*M :=
    hb hp (power_floor_ratio hX hi (show (0:ℝ) ≤ 1/4 by norm_num) (by norm_num))
  unfold label buckets
  dsimp only
  omega

theorem same_label_changes {k M i j : ℕ} (hi : octave k ≤ i) (hj : octave k ≤ j)
    (he : label M (params (octave k)) (params i)=label M (params (octave k)) (params j)) :
    M*(changes (8*octave k) (params i) (params j)).card ≤ 5*(8*octave k) := by
  apply changes_count (params (octave k)) _ _ (params_ordered hi) (params_ordered hj)
    (params_positive (by unfold octave; positivity)) (by change octave k ≤ 8*octave k; omega)
  rcases le_total i j with h | h
  · exact ordered_buckets (params_ordered h) he
  · exact (ordered_buckets (params_ordered h) he.symm).symm

theorem full_class_moment (k M : ℕ) (hk : 32 ≤ k) (hM : 0 < M) (S : Finset ℕ)
    (hS : ∀ i ∈ S, octave k ≤ i ∧ i ≤ 8*octave k) (T W s : ℝ) (hT : 0 < T) (hs : 0 < s)
    (hW : ∀ i ∈ S, ∀ m ≤ 8*octave k, |fullPad (params i) m| ≤ W)
    (hcap : ∀ i ∈ S, ∀ t ∈ Set.Ioc (0:ℝ) 1, t ∈ deep i → ‖spectrum (8*octave k) (params i) t‖ ≤ T) :
    (∑ i ∈ S, ‖centralValue i‖^2) ≤ 2*(S.card:ℝ)*(freezeCost (8*octave k) M W s)^2+
      (80*(M:ℝ)+1)*(2*logCost k*T^2*((((8*octave k:ℕ):ℝ)+1)*W^2)) := by
  classical
  let N := 8*octave k
  let key (i : ℕ) := label M (params (octave k)) (params i)
  let B := range (80*M+1)
  let G (j : ℕ) := S.filter (fun i => key i=j)
  let err := (freezeCost N M W s)^2
  let cost := 2*logCost k*T^2*(((N:ℝ)+1)*W^2)
  have hX : 0 < octave k := by unfold octave; positivity
  have maps : ∀ i ∈ S, key i ∈ B := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (label_bound M _ i hX (hS i hi).2))
  have each (j : ℕ) : (∑ i ∈ G j, ‖centralValue i‖^2) ≤ 2*((G j).card:ℝ)*err+cost := by
    by_cases h : (G j).Nonempty
    · obtain ⟨a,ha⟩ := h
      have ha' := (mem_filter.mp ha).1
      apply full_cell_moment k M N hk hM (G j) (fun i hi => hS i (mem_filter.mp hi).1)
        (fun i hi => (hS i (mem_filter.mp hi).1).2) (params a) T W s hT hs (hW a ha')
        (fun i hi => hW i (mem_filter.mp hi).1) _ (fun i hi => hcap i (mem_filter.mp hi).1)
      intro i hi
      exact same_label_changes (hS i (mem_filter.mp hi).1).1 (hS a ha').1
        ((mem_filter.mp hi).2.trans (mem_filter.mp ha).2.symm)
    · have empty := not_nonempty_iff_eq_empty.mp h
      rw [empty,sum_empty,card_empty,Nat.cast_zero,mul_zero,zero_mul,zero_add]
      dsimp [cost,logCost]
      positivity
  have total : (∑ j ∈ B, ((G j).card:ℝ))=(S.card:ℝ) := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (s:=S) (t:=B) (f:=key) maps).symm
  calc
    _ = ∑ j ∈ B, ∑ i ∈ G j, ‖centralValue i‖^2 := (sum_fiberwise_of_maps_to maps _).symm
    _ ≤ ∑ j ∈ B, (2*((G j).card:ℝ)*err+cost) := sum_le_sum (fun j _ => each j)
    _ = _ := by
      rw [sum_add_distrib,←sum_mul,←mul_sum,total,sum_const,nsmul_eq_mul]
      simp [err,cost,N,B]


end
end GoldbachType2CentralMomentClasses
end

section
/-! The moving-mask B23 argument clips only the central-band factor. The
transition-band factor needs its ordinary unmasked Parseval energy. -/

open Finset MeasureTheory GoldbachTransitionSquare TypeTwoDiagonal GoldbachType2CentralDeepBound
  GoldbachType2CentralMomentClasses
open scoped Interval

namespace GoldbachType2MixedMomentClasses

noncomputable section

def transitionParams (P : BandParams) : BandParams := ⟨P.top,P.mob,P.primeLo,P.lo,1⟩

def transitionWeight (n : ℕ) : ℕ → ℝ :=
  band (cutoffU n) (cutoffL n) (cutoffB n) ArithmeticFunction.vonMangoldt

def mixedValue (n : ℕ) : ℂ := pairIntegral (deep n) n (transitionWeight n) (centralWeight n)

theorem transition_changes_subset (N : ℕ) (P Q : BandParams) :
    changes N (transitionParams P) (transitionParams Q)⊆changes N P Q := by
  intro m hm
  simp only [changes,transitionParams,mem_union] at hm ⊢
  have hzero : crossedMultiples N 1 1 = ∅ := by simp [crossedMultiples]
  simp only [hzero,notMem_empty,or_false] at hm
  tauto

theorem transition_spectrum_actual {N n : ℕ} (hn : n ≤ N) :
    spectrum N (transitionParams (params n))=fourierSum n (transitionWeight n) := by
  funext t
  unfold GoldbachType2CentralMomentClasses.spectrum fourierSum
  have sub : range (n+1)⊆range (N+1) := range_subset_range.mpr (Nat.succ_le_succ hn)
  calc
    _ = ∑ m ∈ range (n+1), (fullPad (transitionParams (params n)) m:ℂ)*GoldbachTransitionSquare.phase ((m:ℝ)*t) := by
      symm
      apply sum_subset sub
      intro m _ hm
      have hg : ¬m ≤ n := fun h => hm (mem_range.mpr (Nat.lt_succ_of_le h))
      simp [fullPad,transitionParams,params,hg]
    _ = _ := by
      refine sum_congr rfl fun m hm => ?_
      simp [fullPad,transitionParams,params,transitionWeight,Nat.le_of_lt_succ (mem_range.mp hm)]

theorem coefficient_mixed_spectra {N n : ℕ} (h : n ≤ N) :
    mixedValue n = coefficient (deep n)
      (fun t => spectrum N (transitionParams (params n)) t*spectrum N (params n) t) n := by
  rw [transition_spectrum_actual h,spectrum_actual h]
  unfold mixedValue pairIntegral coefficient
  rw [intervalIntegral.integral_of_le zero_le_one]
  rfl

theorem mixed_clipped_mass {T : ℝ} (hT : 0 < T) {u v : ℝ → ℂ} (hu : Continuous u) (hv : Continuous v) :
    mass Set.univ (fun t => u t*clip T (v t)) ≤ T^2*mass Set.univ u := by
  have hc := (clip_continuous hT).comp hv
  simp only [mass,Set.indicator_univ,←integral_const_mul]
  apply integral_mono (continuous_unit_integrable ((hu.mul hc).norm.pow 2))
    (continuous_unit_integrable (continuous_const.mul (hu.norm.pow 2)))
  intro t
  change ‖u t*clip T (v t)‖^2 ≤ T^2*‖u t‖^2
  rw [norm_mul,mul_pow,mul_comm _ (‖clip T (v t)‖^2)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (clip_bounds hT (v t)).1 2) (sq_nonneg _)

theorem clipped_mixed_error (A : Set ℝ) (hA : MeasurableSet A)
    (x₂ x₃ y₂ y₃ : ℝ → ℂ) (hx₂ : Continuous x₂) (hx₃ : Continuous x₃)
    (hy₂ : Continuous y₂) (hy₃ : Continuous y₃) (n : ℕ) {T s : ℝ} (hT : 0 < T) (hs : 0 < s)
    (bound : ∀ t ∈ Set.Ioc (0:ℝ) 1, t ∈ A → ‖x₃ t‖ ≤ T) :
    ‖coefficient A (fun t => x₂ t*x₃ t) n-coefficient A (fun t => y₂ t*clip T (y₃ t)) n‖ ≤ 
      2*s*(mass Set.univ (fun t => x₂ t-y₂ t)+mass Set.univ (fun t => x₃ t-y₃ t))+
        s⁻¹*(mass Set.univ x₃+mass Set.univ y₂) := by
  let g t := clip T (y₃ t)
  let phi := TypeTwoDiagonal.phase n
  let b t := 2*s*(‖x₂ t-y₂ t‖^2+‖x₃ t-y₃ t‖^2)+s⁻¹*(‖x₃ t‖^2+‖y₂ t‖^2)
  have hg : Continuous g := (clip_continuous hT).comp hy₃
  have hphi : Continuous phi := by
    change Continuous (TypeTwoDiagonal.phase n)
    unfold TypeTwoDiagonal.phase
    fun_prop
  have hb : Continuous b := by dsimp [b]; fun_prop
  have hfun (t : ℝ) (ht : t ∈ Set.Ioc (0:ℝ) 1) (ha : t ∈ A) :
      ‖(x₂ t*x₃ t-y₂ t*g t)*phi t‖ ≤ b t := by
    have hPhi : ‖phi t‖=1 := GoldbachTransitionSquare.norm_phase _
    have hEq : x₂ t*x₃ t-y₂ t*g t = (x₂ t-y₂ t)*x₃ t+y₂ t*(x₃ t-g t) := by ring
    rw [norm_mul,hPhi,mul_one,hEq]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul]
    have h₃ : ‖x₃ t-g t‖ ≤ 2*‖x₃ t-y₃ t‖ := clip_near hT (y:=y₃ t) (bound t ht ha)
    have hmul := mul_le_mul_of_nonneg_left h₃ (norm_nonneg (y₂ t))
    have hy₁ := GoldbachTransitionFourier.scaled_young (x:=‖x₂ t-y₂ t‖) (y:=‖x₃ t‖) hs
    have hy₂ := GoldbachTransitionFourier.scaled_young (x:=2*‖x₃ t-y₃ t‖) (y:=‖y₂ t‖) hs
    dsimp [b]
    nlinarith only [hmul,hy₁,hy₂,mul_nonneg hs.le (sq_nonneg ‖x₂ t-y₂ t‖),
      mul_nonneg (inv_nonneg.mpr hs.le) (sq_nonneg ‖x₃ t‖),
      mul_nonneg (inv_nonneg.mpr hs.le) (sq_nonneg ‖y₂ t‖)]
  have hX : Integrable (A.indicator (fun t => x₂ t*x₃ t*phi t)) unitMeasure :=
    (continuous_unit_integrable ((hx₂.mul hx₃).mul hphi)).indicator hA
  have hG : Integrable (A.indicator (fun t => y₂ t*g t*phi t)) unitMeasure :=
    (continuous_unit_integrable ((hy₂.mul hg).mul hphi)).indicator hA
  unfold coefficient
  change ‖(∫ t, A.indicator (fun u => x₂ u*x₃ u*phi u) t ∂unitMeasure)-
    ∫ t, A.indicator (fun u => y₂ u*g u*phi u) t ∂unitMeasure‖ ≤ _
  rw [←integral_sub hX hG]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi : (∫ t, ‖A.indicator (fun u => x₂ u*x₃ u*phi u) t-
      A.indicator (fun u => y₂ u*g u*phi u) t‖ ∂unitMeasure) ≤ ∫ t,b t ∂unitMeasure := by
    apply integral_mono_ae (hX.sub hG).norm (continuous_unit_integrable hb)
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with t ht
    change ‖A.indicator (fun u => x₂ u*x₃ u*phi u) t-
      A.indicator (fun u => y₂ u*g u*phi u) t‖ ≤ b t
    by_cases hm : t ∈ A
    · simp only [Set.indicator_of_mem hm,←sub_mul]
      exact hfun t ht hm
    · simp only [Set.indicator_of_notMem hm,sub_self,norm_zero]
      dsimp [b]
      positivity
  refine hi.trans_eq ?_
  simp only [mass,Set.indicator_univ,b]
  rw [integral_add,integral_const_mul,integral_const_mul,integral_add,integral_add] <;>
    apply continuous_unit_integrable <;> fun_prop

theorem mixed_cell_moment (k M N : ℕ) (hk : 32 ≤ k) (hM : 0 < M) (S : Finset ℕ)
    (hS : ∀ i ∈ S, octave k ≤ i ∧ i ≤ 8*octave k) (hN : ∀ i ∈ S, i ≤ N)
    (P : BandParams) (T W s : ℝ) (hT : 0 < T) (hs : 0 < s)
    (hW₃ : ∀ m ≤ N, |fullPad P m| ≤ W) (hW₂ : ∀ m ≤ N, |fullPad (transitionParams P) m| ≤ W)
    (hWn₃ : ∀ i ∈ S, ∀ m ≤ N, |fullPad (params i) m| ≤ W)
    (hWn₂ : ∀ i ∈ S, ∀ m ≤ N, |fullPad (transitionParams (params i)) m| ≤ W)
    (hchanges : ∀ i ∈ S, M*(changes N (params i) P).card ≤ 5*N)
    (hcap : ∀ i ∈ S, ∀ t ∈ Set.Ioc (0:ℝ) 1, t ∈ deep i → ‖spectrum N (params i) t‖ ≤ T) :
    (∑ i ∈ S, ‖mixedValue i‖^2) ≤ 8*(S.card:ℝ)*(freezeCost N M W s)^2+
      2*logCost k*T^2*(((N:ℝ)+1)*W^2) := by
  let y₂ := spectrum N (transitionParams P)
  let y₃ := spectrum N P
  let g := fun t => y₂ t*clip T (y₃ t)
  let D := 20*(N:ℝ)*W^2/M
  let E := ((N:ℝ)+1)*W^2
  have hy₂ : Continuous y₂ := continuous_fourierSum ..
  have hy₃ : Continuous y₃ := continuous_fourierSum ..
  have hg : Continuous g := hy₂.mul ((clip_continuous hT).comp hy₃)
  have ey₂ : mass Set.univ y₂ ≤ E := spectrum_energy N (transitionParams P) hW₂
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have err (i : ℕ) (hi : i ∈ S) : ‖mixedValue i-coefficient (deep i) g i‖ ≤ 2*freezeCost N M W s := by
    let x₂ := spectrum N (transitionParams (params i))
    let x₃ := spectrum N (params i)
    have ex₃ : mass Set.univ x₃ ≤ E := spectrum_energy N (params i) (hWn₃ i hi)
    have d₃ : mass Set.univ (fun t => x₃ t-y₃ t) ≤ D := by
      dsimp only [D,x₃,y₃]
      rw [le_div_iff₀ hM',mul_comm,spectrum_mass_sub]
      exact fullPad_l2_change (params i) P (hWn₃ i hi) hW₃ (hchanges i hi)
    have d₂ : mass Set.univ (fun t => x₂ t-y₂ t) ≤ D := by
      dsimp only [D,x₂,y₂]
      rw [le_div_iff₀ hM',mul_comm,spectrum_mass_sub]
      have hcard := card_le_card (transition_changes_subset N (params i) P)
      exact fullPad_l2_change (transitionParams (params i)) (transitionParams P) (hWn₂ i hi) hW₂
        ((Nat.mul_le_mul_left M hcard).trans (hchanges i hi))
    have hd : MeasurableSet (deep i) := (wide_measurable ..).compl
    rw [coefficient_mixed_spectra (hN i hi)]
    refine (clipped_mixed_error (deep i) hd x₂ x₃ y₂ y₃ (continuous_fourierSum ..) (continuous_fourierSum ..)
      hy₂ hy₃ i hT hs (hcap i hi)).trans ?_
    have h := add_le_add (mul_le_mul_of_nonneg_left (add_le_add d₂ d₃) (show 0 ≤ 2*s by positivity))
      (mul_le_mul_of_nonneg_left (add_le_add ex₃ ey₂) (inv_nonneg.mpr hs.le))
    refine h.trans ?_
    have repr : 2*freezeCost N M W s=2*s*(D+D)+s⁻¹*(E+E)+s⁻¹*(2*E) := by
      dsimp [freezeCost,D,E]
      ring
    rw [repr]
    exact le_add_of_nonneg_right (by dsimp [E]; positivity)
  have sumB := block_bessel k hk S hS g hg
  change _ ≤ logCost k*mass Set.univ g at sumB
  have L : 0 ≤ logCost k := by unfold logCost; positivity
  have massB := (mixed_clipped_mass hT hy₂ hy₃).trans (mul_le_mul_of_nonneg_left ey₂ (sq_nonneg T))
  calc
    _ ≤ ∑ i ∈ S, 2*((2*freezeCost N M W s)^2+‖coefficient (deep i) g i‖^2) := by
      refine sum_le_sum fun i hi => (sq_triangle (mixedValue i) (coefficient (deep i) g i)).trans ?_
      gcongr
      exact err i hi
    _ = 2*((S.card:ℝ)*(2*freezeCost N M W s)^2+∑ i ∈ S, ‖coefficient (deep i) g i‖^2) := by
      rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
    _ ≤ _ := by nlinarith only [sumB.trans (mul_le_mul_of_nonneg_left massB L)]

theorem mixed_class_moment (k M : ℕ) (hk : 32 ≤ k) (hM : 0 < M) (S : Finset ℕ)
    (hS : ∀ i ∈ S, octave k ≤ i ∧ i ≤ 8*octave k) (T W s : ℝ) (hT : 0 < T) (hs : 0 < s)
    (hW₃ : ∀ i ∈ S, ∀ m ≤ 8*octave k, |fullPad (params i) m| ≤ W)
    (hW₂ : ∀ i ∈ S, ∀ m ≤ 8*octave k, |fullPad (transitionParams (params i)) m| ≤ W)
    (hcap : ∀ i ∈ S, ∀ t ∈ Set.Ioc (0:ℝ) 1, t ∈ deep i → ‖spectrum (8*octave k) (params i) t‖ ≤ T) :
    (∑ i ∈ S, ‖mixedValue i‖^2) ≤ 8*(S.card:ℝ)*(freezeCost (8*octave k) M W s)^2+
      (80*(M:ℝ)+1)*(2*logCost k*T^2*((((8*octave k:ℕ):ℝ)+1)*W^2)) := by
  classical
  let N := 8*octave k
  let key (i : ℕ) := label M (params (octave k)) (params i)
  let B := range (80*M+1)
  let G (j : ℕ) := S.filter (fun i => key i=j)
  let err := (freezeCost N M W s)^2
  let cost := 2*logCost k*T^2*(((N:ℝ)+1)*W^2)
  have hX : 0 < octave k := by unfold octave; positivity
  have maps : ∀ i ∈ S, key i ∈ B := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (label_bound M _ i hX (hS i hi).2))
  have each (j : ℕ) : (∑ i ∈ G j, ‖mixedValue i‖^2) ≤ 8*((G j).card:ℝ)*err+cost := by
    by_cases h : (G j).Nonempty
    · obtain ⟨a,ha⟩ := h
      have ha' := (mem_filter.mp ha).1
      apply mixed_cell_moment k M N hk hM (G j) (fun i hi => hS i (mem_filter.mp hi).1)
        (fun i hi => (hS i (mem_filter.mp hi).1).2) (params a) T W s hT hs (hW₃ a ha') (hW₂ a ha')
        (fun i hi => hW₃ i (mem_filter.mp hi).1) (fun i hi => hW₂ i (mem_filter.mp hi).1) _
        (fun i hi => hcap i (mem_filter.mp hi).1)
      intro i hi
      exact same_label_changes (hS i (mem_filter.mp hi).1).1 (hS a ha').1
        ((mem_filter.mp hi).2.trans (mem_filter.mp ha).2.symm)
    · have empty := not_nonempty_iff_eq_empty.mp h
      rw [empty,sum_empty,card_empty,Nat.cast_zero,mul_zero,zero_mul,zero_add]
      dsimp [cost,logCost]
      positivity
  have total : (∑ j ∈ B, ((G j).card:ℝ))=(S.card:ℝ) := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (s:=S) (t:=B) (f:=key) maps).symm
  calc
    _ = ∑ j ∈ B, ∑ i ∈ G j, ‖mixedValue i‖^2 := (sum_fiberwise_of_maps_to maps _).symm
    _ ≤ ∑ j ∈ B, (8*((G j).card:ℝ)*err+cost) := sum_le_sum (fun j _ => each j)
    _ = _ := by
      rw [sum_add_distrib,←sum_mul,←mul_sum,total,sum_const,nsmul_eq_mul]
      simp [err,cost,N,B]


end
end GoldbachType2MixedMomentClasses
end

section
open Finset TypeTwoDiagonal

namespace GoldbachType2CentralSecondMoment

theorem double_interval_of_octave (f : ℕ → ℂ) (K a : ℝ) (hK : 0 ≤ K) (ha : 0 ≤ a)
    (block : ∀ k ≥ 32, ∀ Q : Finset ℕ, (∀ i ∈ Q, octave k ≤ i ∧ i ≤ 8*octave k) →
      (∑ i ∈ Q, ‖f i‖^2) ≤ K*((8*octave k:ℕ):ℝ)^a) :
    ∀ X : ℕ, 2^96 ≤ X →
      (∑ i ∈ Icc X (2*X), ‖f i‖^2) ≤ (K*((8:ℝ)^a+(16:ℝ)^a))*(X:ℝ)^a := by
  intro X hX
  have hXpos : 0 < X := (show (0:ℕ) < 2^96 by decide).trans_le hX
  let k := Nat.log 8 X
  have oct (r : ℕ) : octave r=8^r := by rw [octave_eq,pow_mul]; rfl
  have hk : 32 ≤ k := (Nat.le_log_iff_pow_le (by decide) hXpos.ne').mpr hX
  have hlo : octave k ≤ X := by rw [oct]; exact Nat.pow_log_le_self _ hXpos.ne'
  have hhi : X < 8*octave k := by
    simpa [oct,k,pow_succ,mul_comm] using (Nat.lt_pow_succ_log_self (by decide : 1 < 8) X)
  let S := Icc X (2*X)
  let L := S.filter (fun i => i ≤ 8*octave k)
  let R := S.filter (fun i => ¬i ≤ 8*octave k)
  have transfer (j : ℕ) (hj : 32 ≤ j) (Q : Finset ℕ) (c : ℕ)
      (hQ : ∀ i ∈ Q, octave j ≤ i ∧ i ≤ 8*octave j) (hscale : 8*octave j ≤ c*X) :
      (∑ i ∈ Q, ‖f i‖^2) ≤ K*(c:ℝ)^a*(X:ℝ)^a := by
    refine (block j hj Q hQ).trans ?_
    have hp := Real.rpow_le_rpow (show (0:ℝ) ≤ (8*octave j:ℕ) by positivity)
      (show ((8*octave j:ℕ):ℝ) ≤ (c:ℝ)*X by exact_mod_cast hscale) ha
    rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at hp
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hp hK
  have hL : (∑ i ∈ L, ‖f i‖^2) ≤ K*(8:ℝ)^a*(X:ℝ)^a := by
    apply transfer k hk L 8 _ (Nat.mul_le_mul_left 8 hlo)
    intro i hi
    obtain ⟨hm,hu⟩ := mem_filter.mp hi
    exact ⟨hlo.trans (mem_Icc.mp hm).1,hu⟩
  have hR : (∑ i ∈ R, ‖f i‖^2) ≤ K*(16:ℝ)^a*(X:ℝ)^a := by
    rcases R.eq_empty_or_nonempty with he | ⟨i,hi⟩
    · rw [he,sum_empty]; positivity
    obtain ⟨hm,hu⟩ := mem_filter.mp hi
    have hsc : 8*octave (k+1) ≤ 16*X := by
      rw [octave_succ]
      have := (mem_Icc.mp hm).2
      omega
    apply transfer (k+1) (by omega) R 16 _ hsc
    intro j hj
    obtain ⟨hj1,hj2⟩ := mem_filter.mp hj
    rw [octave_succ]
    have := (mem_Icc.mp hj1).2
    omega
  change (∑ i ∈ S, ‖f i‖^2) ≤ _
  rw [←sum_filter_add_sum_filter_not S (fun i => i ≤ 8*octave k)]
  exact (add_le_add hL hR).trans_eq (by ring)

end GoldbachType2CentralSecondMoment
end

section
/-! Chord bound and the geometric interval bound for the Type I
rearrangement of the central factor. -/

open Finset GoldbachTransitionSquare DyadicMixedB4Fourier

namespace GoldbachType2GeometricChord

noncomputable section

def gap (x : ℝ) : ℝ := min (Int.fract x) (1-Int.fract x)

def truncatedInverse (Y d : ℝ) : ℝ := if d=0 then Y else min Y (1/(2*d))

theorem truncated_le (Y d : ℝ) : truncatedInverse Y d ≤ Y := by
  unfold truncatedInverse
  split <;> simp

theorem truncated_nonneg {Y d : ℝ} (hY : 0 ≤ Y) (hd : 0 ≤ d) :
    0 ≤ truncatedInverse Y d := by
  unfold truncatedInverse
  split <;> positivity

theorem truncated_le_inverse (Y : ℝ) {d : ℝ} (hd : 0 < d) :
    truncatedInverse Y d ≤ 1/(2*d) := by
  simp only [truncatedInverse,ite_eq_right hd.ne',min_le_right]

theorem phase_add (x y : ℝ) : phase (x+y)=phase x*phase y := by
  unfold phase
  rw [←Complex.exp_add]
  push_cast
  congr 1
  ring

theorem phase_nat_mul (x : ℝ) (h : ℕ) : phase ((h:ℝ)*x)=phase x^h := by
  induction h with
  | zero => simp [phase]
  | succ h ih => rw [Nat.cast_succ,add_mul,one_mul,phase_add,ih,pow_succ]

theorem phase_fract (x : ℝ) : phase (Int.fract x)=phase x := by
  have h : phase=mode (1:ℤ) := by
    funext t
    unfold phase mode frequency
    push_cast
    congr 1
    ring
  rw [h]
  simpa only [Int.fract,zsmul_eq_mul,mul_one] using (periodic_mode (1:ℤ)).sub_zsmul_eq (x:=x) ⌊x⌋

theorem gap_nonneg (x : ℝ) : 0 ≤ gap x :=
  le_min (Int.fract_nonneg _) (sub_nonneg.mpr (Int.fract_lt_one _).le)

theorem gap_le_half (x : ℝ) : gap x ≤ 1/2 := by
  have ha := min_le_left (Int.fract x) (1-Int.fract x)
  have hb := min_le_right (Int.fract x) (1-Int.fract x)
  unfold gap
  linarith

theorem chord_lower (x : ℝ) : 4*gap x ≤ ‖phase x-1‖ := by
  rw [←phase_fract x]
  have hnorm : ‖phase (Int.fract x)-1‖=‖2*Real.sin (Real.pi*Int.fract x)‖ := by
    have hp : phase (Int.fract x)=Complex.exp (Complex.I*(↑(2*Real.pi*Int.fract x):ℂ)) := by
      unfold phase
      rw [mul_comm]
    rw [hp,Complex.norm_exp_I_mul_ofReal_sub_one,
      show 2*Real.pi*Int.fract x/2=Real.pi*Int.fract x by ring]
  have hsin : Real.sin (Real.pi*gap x)=Real.sin (Real.pi*Int.fract x) := by
    unfold gap
    rcases le_total (Int.fract x) (1-Int.fract x) with ha | hb
    · rw [min_eq_left ha]
    · rw [min_eq_right hb,show Real.pi*(1-Int.fract x)=Real.pi-Real.pi*Int.fract x by ring,
        Real.sin_pi_sub]
  have h₁ : 0 ≤ 2*gap x := mul_nonneg (by norm_num) (gap_nonneg _)
  have h₂ : 2*gap x ≤ 1 := by linarith [gap_le_half x]
  have hs := Real.le_sin_mul h₁ h₂
  rw [show Real.pi/2*(2*gap x)=Real.pi*gap x by ring,hsin] at hs
  rw [hnorm,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  linarith

theorem geometric_interval_le (x Y : ℝ) {l r : ℕ} (hcount : ((r-l:ℕ):ℝ) ≤ Y) :
    ‖∑ h ∈ Ico l r, phase ((h:ℝ)*x)‖ ≤ truncatedInverse Y (gap x) := by
  by_cases hLR : l ≤ r
  swap
  · rw [Ico_eq_empty_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hLR)),sum_empty,norm_zero]
    exact truncated_nonneg ((Nat.cast_nonneg _).trans hcount) (gap_nonneg _)
  let S := ∑ h ∈ Ico l r, phase ((h:ℝ)*x)
  have hsize : ‖S‖ ≤ Y := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_phase,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico]
    exact hcount
  by_cases hd : gap x=0
  · simpa only [truncatedInverse,ite_eq_left hd] using hsize
  have hg : 0 < gap x := (gap_nonneg x).lt_of_ne (Ne.symm hd)
  simp only [truncatedInverse,ite_eq_right hd]
  refine le_min hsize ?_
  have hgeom : S*(phase x-1)=phase x^r-phase x^l := by
    simpa only [S,phase_nat_mul] using geom_sum_Ico_mul (phase x) hLR
  have htr := norm_sub_le (phase x^r) (phase x^l)
  simp only [norm_pow,norm_phase,one_pow] at htr
  have hh : ‖S‖*(4*gap x) ≤ 2 := by
    have hm := mul_le_mul_of_nonneg_left (chord_lower x) (norm_nonneg S)
    rw [←norm_mul,hgeom] at hm
    exact hm.trans (by norm_num at htr ⊢; exact htr)
  exact (le_div_iff₀ (mul_pos (by norm_num) hg)).mpr (by linarith only [hh])


end
end GoldbachType2GeometricChord
end

section
/-! The truncated reciprocal weight of points in a rational sample
block is bounded by two harmonic sums and two end contributions. -/

open Finset DyadicMixedB4Fourier GoldbachTransitionSquare GoldbachType2RationalPrefix GoldbachType2RationalBlockBudget
  GoldbachType2GeometricChord

namespace GoldbachType2ReciprocalSpacing

noncomputable section

theorem one_side {ι : Type*} (A : Finset ι) (x : ι → ℝ) {q : ℕ} (hq : 0 < q)
    {Y : ℝ} (hY : 0 ≤ Y) (hx : ∀ i ∈ A, x i ∈ Set.Icc (0:ℝ) 1)
    (hsep : (A:Set ι).Pairwise (fun i j => 1/(2*(q:ℝ)) ≤ |x i-x j|)) :
    (∑ i ∈ A, truncatedInverse Y (x i)) ≤ Y+(q:ℝ)*(1+Real.log (2*(q:ℝ))) := by
  classical
  let k (i : ι) := ⌊2*(q:ℝ)*x i⌋₊
  let w (j : ℕ) : ℝ := if j=0 then Y else (q:ℝ)/(j:ℝ)
  let R := Icc 0 (2*q)
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hq₂ : 0 < 2*(q:ℝ) := by positivity
  have hb (i : ι) (hi : i ∈ A) : (k i:ℝ) ≤ 2*(q:ℝ)*x i ∧ 2*(q:ℝ)*x i < (k i:ℝ)+1 :=
    ⟨Nat.floor_le (mul_nonneg hq₂.le (hx i hi).1),Nat.lt_floor_add_one _⟩
  have inj : Set.InjOn k A := by
    intro i hi j hj hk
    by_contra hne
    have hlarge := (div_le_iff₀ hq₂).mp (show 1/(2*(q:ℝ)) ≤ |x i-x j| from hsep hi hj hne)
    have hi := hb i hi
    have hj := hb j hj
    rw [hk] at hi
    have hsmall : |2*(q:ℝ)*x i-2*(q:ℝ)*x j| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
    rw [←mul_sub,abs_mul,abs_of_pos hq₂] at hsmall
    linarith
  have hRange : A.image k ⊆ R := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    refine mem_Icc.mpr ⟨Nat.zero_le _,Nat.floor_le_of_le ?_⟩
    push_cast
    simpa using mul_le_mul_of_nonneg_left (hx i hi).2 hq₂.le
  have hTerm (i : ι) (hi : i ∈ A) : truncatedInverse Y (x i) ≤ w (k i) := by
    by_cases hk : k i=0
    · simpa only [w,ite_eq_left hk] using truncated_le Y (x i)
    have hk' : (0:ℝ) < k i := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hx' : 0 < x i := by
      have hh : 0 < 2*(q:ℝ)*x i := hk'.trans_le (hb i hi).1
      exact pos_of_mul_pos_right hh hq₂.le
    rw [show w (k i)=(q:ℝ)/(k i:ℝ) by simp [w,hk]]
    refine (truncated_le_inverse Y hx').trans ((div_le_div_iff₀ (mul_pos (by norm_num) hx') hk').mpr ?_)
    nlinarith only [(hb i hi).1]
  have hzero : (0:ℕ) ∉ Icc 1 (2*q) := by simp
  have hR : R=insert 0 (Icc 1 (2*q)) := by
    ext j
    have hNat : 0 ≤ j := Nat.zero_le _
    simp only [R,mem_Icc,mem_insert]
    omega
  have hHarm : (∑ j ∈ Icc 1 (2*q), (j:ℝ)⁻¹) ≤ 1+Real.log (2*(q:ℝ)) := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Nat.cast_mul,Nat.cast_ofNat]
      using harmonic_le_one_add_log (2*q)
  calc
    _ ≤ ∑ i ∈ A, w (k i) := sum_le_sum hTerm
    _ = ∑ j ∈ A.image k, w j := (sum_image inj).symm
    _ ≤ ∑ j ∈ R, w j := sum_le_sum_of_subset_of_nonneg hRange fun j _ _ => by dsimp [w]; positivity
    _ = Y+(q:ℝ)*(∑ j ∈ Icc 1 (2*q), (j:ℝ)⁻¹) := by
      rw [hR,sum_insert hzero,mul_sum]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      have hne := Nat.ne_of_gt (mem_Icc.mp hj).1
      simp [w,hne,div_eq_mul_inv]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hHarm hq'.le) _

theorem short_block {q c : ℕ} (hq : 0 < q) (hc : c.Coprime q) {t : ℝ}
    (ht : |t-(c:ℝ)/q| ≤ 1/((q:ℝ)^2)) (A : Finset ℕ) {Y : ℝ} (hY : 0 ≤ Y)
    (hspan : ∀ a ∈ A, ∀ b ∈ A, 2*(a-b) ≤ q) :
    (∑ a ∈ A, truncatedInverse Y (gap ((a:ℝ)*t))) ≤ 2*Y+2*(q:ℝ)*(1+Real.log (2*(q:ℝ))) := by
  let x (a : ℕ) := orbitPoint t a
  have hx (a : ℕ) (_ : a ∈ A) : x a ∈ Set.Icc (0:ℝ) 1 := ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have hsep : (A:Set ℕ).Pairwise (fun a b => 1/(2*(q:ℝ)) ≤ |x a-x b|) :=
    rational_orbit_spacing hq hc ht A hspan
  have href (a : ℕ) (ha : a ∈ A) : 1-x a ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [(hx a ha).2],by linarith [(hx a ha).1]⟩
  have hrefsep : (A:Set ℕ).Pairwise (fun a b => 1/(2*(q:ℝ)) ≤ |1-x a-(1-x b)|) := by
    intro a ha b hb hab
    simpa only [show 1-x a-(1-x b)= -(x a-x b) by ring,abs_neg] using hsep ha hb hab
  have hp (a : ℕ) (ha : a ∈ A) : truncatedInverse Y (gap ((a:ℝ)*t)) ≤
      truncatedInverse Y (x a)+truncatedInverse Y (1-x a) := by
    change truncatedInverse Y (min (x a) (1-x a)) ≤ _
    rcases le_total (x a) (1-x a) with h | h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (truncated_nonneg hY (href a ha).1)
    · rw [min_eq_right h]
      exact le_add_of_nonneg_left (truncated_nonneg hY (hx a ha).1)
  calc
    _ ≤ ∑ a ∈ A, (truncatedInverse Y (x a)+truncatedInverse Y (1-x a)) := sum_le_sum hp
    _ ≤ (Y+(q:ℝ)*(1+Real.log (2*(q:ℝ))))+(Y+(q:ℝ)*(1+Real.log (2*(q:ℝ)))) := by
      rw [sum_add_distrib]
      exact add_le_add (one_side A x hq hY hx hsep) (one_side A _ hq hY href hrefsep)
    _ = _ := by ring

theorem interval_bound {q c : ℕ} (hq : 0 < q) (hc : c.Coprime q) {t : ℝ}
    (ht : |t-(c:ℝ)/q| ≤ 1/((q:ℝ)^2)) (A : Finset ℕ) (s M : ℕ)
    (hA : ∀ a ∈ A, s ≤ a ∧ a < s+M) {Y : ℝ} (hY : 0 ≤ Y) :
    (∑ a ∈ A, truncatedInverse Y (gap ((a:ℝ)*t))) ≤
      (1+2*(M:ℝ)/(q:ℝ))*(2*Y+2*(q:ℝ)*(1+Real.log (2*(q:ℝ)))) := by
  have hq₂ : (1:ℝ) ≤ 2*(q:ℝ) := by
    have h₁ : (1:ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hlog := Real.log_nonneg hq₂
  let C := 2*Y+2*(q:ℝ)*(1+Real.log (2*(q:ℝ)))
  rw [block_label_partition A s M q hA]
  calc
    _ ≤ ∑ _i ∈ range (blockCount q M), C := by
      refine sum_le_sum fun i _ => ?_
      exact short_block hq hc ht _ hY (same_block_span A s M q i hA)
    _ = (blockCount q M:ℝ)*C := by simp [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (blockCount_le q M hq) (by dsimp [C]; positivity)


end
end GoldbachType2ReciprocalSpacing
end

section
/-! Exact short-Möbius rearrangement of the central factor. -/

open Finset ArithmeticFunction GoldbachTransitionSquare GoldbachType2CentralDeepBound
  GoldbachType2NormalizedHyperbola

namespace GoldbachType2CentralShortRows

noncomputable section

theorem high_eq_neg_low (U a : ℕ) (ha : a ≠ 1) :
    lowMoebiusWeight U a= -(∑ d ∈ a.divisors.filter (fun d => d ≤ U), ((moebius d:ℤ):ℝ)) := by
  have hZ : (∑ d ∈ a.divisors, (moebius d:ℤ)) = 0 := by
    rw [←coe_mul_zeta_apply,moebius_mul_coe_zeta,one_apply_ne ha]
  have hR : ∑ d ∈ a.divisors, ((moebius d:ℤ):ℝ) = 0 := by exact_mod_cast hZ
  have h := sum_filter_add_sum_filter_not a.divisors (fun d => U < d) (fun d => ((moebius d:ℤ):ℝ))
  simp only [not_lt] at h
  unfold lowMoebiusWeight
  linarith

def shortTerm (n U B A d h b : ℕ) (t : ℝ) : ℂ :=
  if d ≤ U ∧ B < d*h ∧ U < b ∧ b ≤ A ∧ (d*h)*b ≤ n then
    (((moebius d:ℤ):ℂ)*(vonMangoldt b:ℂ))*phase (((d*h*b:ℕ):ℝ)*t)
  else 0

def shortInterval (n B A m d : ℕ) : Finset ℕ := Icc (B/d+1) (min (A/d) (n/m))

def shortRow (n U B A m : ℕ) (t : ℝ) : ℂ :=
  ∑ d ∈ m.divisors.filter (fun d => d ≤ U ∧ U < m/d ∧ m/d ≤ A),
    (((moebius d:ℤ):ℂ)*(vonMangoldt (m/d):ℂ))*
      (∑ h ∈ shortInterval n B A m d, phase ((h:ℝ)*((m:ℝ)*t)))

theorem divisor_rows (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    let U := cutoffU n
    let B := cutoffB n
    let A := centralEnd n
    fourierSum n (centralWeight n) t =
      -(∑ a ∈ Icc 1 A, ∑ d ∈ a.divisors, ∑ b ∈ Icc 1 A, shortTerm n U B A d (a/d) b t) := by
  classical
  intro U B A
  have hB : 1 ≤ B := (Nat.one_le_floor_iff _).mpr
    (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))
  have rangeForm (k : ℕ) : range (k+1)=insert 0 (Icc 1 k) := by
    ext b
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  rw [central_definition n hn t]
  unfold prefixHyperbola
  rw [←sum_neg_distrib]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  have haA : a ≤ A := (mem_Icc.mp ha).2
  have ha0 : 0 < a := (mem_Icc.mp ha).1
  have dEq (d : ℕ) (hd : d ∈ a.divisors) : d*(a/d)=a := by
    rw [mul_comm,Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]
  by_cases haB : B < a
  · have hane : a ≠ 1 := by omega
    have hmob : mobFactor n a = -(∑ d ∈ a.divisors.filter (fun d => d ≤ U), ((moebius d:ℤ):ℂ)) := by
      unfold mobFactor
      rw [ite_eq_left (show cutoffB n < a ∧ a ≤ centralEnd n from ⟨haB,haA⟩),high_eq_neg_low U a hane]
      push_cast
      rfl
    have hsubset : Icc 1 (min A (n/a)) ⊆ Icc 1 A :=
      fun b hb => mem_Icc.mpr ⟨(mem_Icc.mp hb).1,(mem_Icc.mp hb).2.trans (min_le_left ..)⟩
    have mangZero : mangFactor n 0=0 := by simp [mangFactor]
    rw [hmob,neg_mul,rangeForm (min A (n/a)),sum_insert (by simp),mangZero,zero_mul,zero_add,mul_sum]
    apply congrArg Neg.neg
    calc
      _ = ∑ b ∈ Icc 1 (min A (n/a)), ∑ d ∈ a.divisors, shortTerm n U B A d (a/d) b t := by
        refine sum_congr rfl fun b hb => ?_
        have hbA := (mem_Icc.mp (hsubset hb)).2
        have hba : a*b ≤ n := by
          rw [mul_comm]
          exact (Nat.le_div_iff_mul_le ha0).mp ((mem_Icc.mp hb).2.trans (min_le_right ..))
        rw [sum_mul,sum_filter]
        refine sum_congr rfl fun d hd => ?_
        by_cases hU : U < b
        · have hMB : cutoffU n < b ∧ b ≤ centralEnd n := ⟨hU,hbA⟩
          by_cases hdU : d ≤ U
          · simp only [hdU,ite_true,mangFactor,ite_eq_left hMB,shortTerm,dEq d hd,haB,hU,hbA,hba,and_self]
            rw [phase_mul_mode]
            ring
          · simp [shortTerm,hdU]
        · have hMB : ¬(cutoffU n < b ∧ b ≤ centralEnd n) := fun h => hU h.1
          simp [shortTerm,mangFactor,hU,hMB]
      _ = _ := by
        refine sum_subset hsubset fun b hb hb' => ?_
        have hno : ¬a*b ≤ n := by
          intro h
          have hu : b ≤ n/a := (Nat.le_div_iff_mul_le ha0).mpr (by rwa [mul_comm])
          exact hb' (mem_Icc.mpr ⟨(mem_Icc.mp hb).1,le_min (mem_Icc.mp hb).2 hu⟩)
        exact sum_eq_zero fun d hd => by simp [shortTerm,dEq d hd,hno]
  · have hm : mobFactor n a=0 := by simp [mobFactor,show ¬cutoffB n < a from haB]
    rw [hm,zero_mul]
    symm
    rw [neg_eq_zero]
    exact sum_eq_zero fun b _ => sum_eq_zero fun d hd => by simp [shortTerm,dEq d hd,haB]

theorem shortTerm_row (n U B A d b : ℕ) (hd : 0 < d) (t : ℝ) :
    (∑ h ∈ Icc 1 (A/d), shortTerm n U B A d h b t) =
      if d ≤ U ∧ U < b ∧ b ≤ A then
        (((moebius d:ℤ):ℂ)*(vonMangoldt b:ℂ))*
          (∑ h ∈ shortInterval n B A (d*b) d, phase ((h:ℝ)*((d*b:ℕ):ℝ)*t))
      else 0 := by
  classical
  by_cases hU : d ≤ U ∧ U < b ∧ b ≤ A
  · have hb : 0 < b := (Nat.zero_le U).trans_lt hU.2.1
    have hdb : 0 < d*b := Nat.mul_pos hd hb
    rw [ite_eq_left hU,mul_sum]
    have heq : (Icc 1 (A/d)).filter (fun h => B < d*h ∧ (d*h)*b ≤ n) =
        shortInterval n B A (d*b) d := by
      ext h
      simp only [shortInterval,mem_filter,mem_Icc,le_min_iff]
      have hk : B < d*h ↔ B/d < h := by
        rw [mul_comm]
        exact (Nat.div_lt_iff_lt_mul hd).symm
      have hlim : (d*h)*b ≤ n ↔ h ≤ n/(d*b) := by
        rw [Nat.le_div_iff_mul_le hdb,show d*h*b=h*(d*b) by ring]
      constructor
      · rintro ⟨⟨_,hA⟩,hB,hn⟩
        exact ⟨Nat.succ_le_of_lt (hk.mp hB),hA,hlim.mp hn⟩
      · rintro ⟨hB,hA,hn⟩
        have hone : 1 ≤ B/d+1 := Nat.succ_pos _
        exact ⟨⟨hone.trans hB,hA⟩,hk.mpr (Nat.lt_of_succ_le hB),hlim.mpr hn⟩
    rw [←heq,sum_filter]
    refine sum_congr rfl fun h _ => ?_
    have hphase : (((d*h*b:ℕ):ℝ)*t)=(h:ℝ)*((d*b:ℕ):ℝ)*t := by push_cast; ring
    simp only [shortTerm,hU.1,hU.2.1,hU.2.2,true_and,hphase]
  · rw [ite_eq_right hU]
    refine sum_eq_zero fun h _ => ?_
    exact ite_eq_right (fun hh => hU ⟨hh.1,hh.2.2.1,hh.2.2.2.1⟩)

theorem central_short_expansion (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    let U := cutoffU n
    let B := cutoffB n
    let A := centralEnd n
    fourierSum n (centralWeight n) t = -(∑ m ∈ Icc 1 (U*A), shortRow n U B A m t) := by
  classical
  intro U B A
  have hA : 1 ≤ A := (Nat.one_le_floor_iff _).mpr
    (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))
  have hUA : U ≤ A := Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hn) (show (1/16:ℝ) ≤ 2/3 by norm_num))
  rw [divisor_rows n hn t]
  apply congrArg Neg.neg
  rw [finite_divisor_hyperbola A (fun d h => ∑ b ∈ Icc 1 A, shortTerm n U B A d h b t)]
  let G (d b : ℕ) : ℂ := if d ≤ U ∧ U < b ∧ b ≤ A then
      (((moebius d:ℤ):ℂ)*(vonMangoldt b:ℂ))*
        (∑ h ∈ shortInterval n B A (d*b) d, phase ((h:ℝ)*((d*b:ℕ):ℝ)*t))
      else 0
  have hdSub : Icc 1 U ⊆ Icc 1 A :=
    fun d hd => mem_Icc.mpr ⟨(mem_Icc.mp hd).1,(mem_Icc.mp hd).2.trans hUA⟩
  have hdSub' : Icc 1 U ⊆ Icc 1 (U*A) :=
    fun d hd => mem_Icc.mpr ⟨(mem_Icc.mp hd).1,(mem_Icc.mp hd).2.trans
      (by simpa using Nat.mul_le_mul_left U hA)⟩
  calc
    _ = ∑ d ∈ Icc 1 A, ∑ b ∈ Icc 1 A, G d b := by
      refine sum_congr rfl fun d hd => ?_
      rw [sum_comm]
      exact sum_congr rfl fun b _ => shortTerm_row n U B A d b (mem_Icc.mp hd).1 t
    _ = ∑ d ∈ Icc 1 U, ∑ b ∈ Icc 1 A, G d b := by
      symm
      refine sum_subset hdSub fun d hd hnot => ?_
      have hdU : ¬d ≤ U := fun h => hnot (mem_Icc.mpr ⟨(mem_Icc.mp hd).1,h⟩)
      exact sum_eq_zero fun b _ => by simp [G,hdU]
    _ = ∑ d ∈ Icc 1 U, ∑ b ∈ Icc 1 (U*A/d), G d b := by
      refine sum_congr rfl fun d hd => ?_
      have hd0 := (mem_Icc.mp hd).1
      have hAdiv : A ≤ U*A/d := (Nat.le_div_iff_mul_le hd0).mpr (by
        simpa only [mul_comm] using Nat.mul_le_mul_right A (mem_Icc.mp hd).2)
      refine sum_subset (fun b hb => mem_Icc.mpr ⟨(mem_Icc.mp hb).1,(mem_Icc.mp hb).2.trans hAdiv⟩)
        fun b hb hnot => ?_
      have hbU : ¬b ≤ A := fun h => hnot (mem_Icc.mpr ⟨(mem_Icc.mp hb).1,h⟩)
      simp [G,hbU]
    _ = ∑ d ∈ Icc 1 (U*A), ∑ b ∈ Icc 1 (U*A/d), G d b := by
      refine sum_subset hdSub' fun d hd hnot => ?_
      have hdU : ¬d ≤ U := fun h => hnot (mem_Icc.mpr ⟨(mem_Icc.mp hd).1,h⟩)
      exact sum_eq_zero fun b _ => by simp [G,hdU]
    _ = ∑ m ∈ Icc 1 (U*A), ∑ d ∈ m.divisors, G d (m/d) :=
      (finite_divisor_hyperbola (U*A) G).symm
    _ = _ := by
      refine sum_congr rfl fun m _ => ?_
      unfold shortRow
      rw [sum_filter]
      refine sum_congr rfl fun d hd => ?_
      have hdeq : d*(m/d)=m := by
        rw [mul_comm,Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]
      simp only [G,hdeq]
      split_ifs
      · congr 1
        refine sum_congr rfl fun h _ => ?_
        congr 1
        ring
      · rfl


end
end GoldbachType2CentralShortRows
end

section
/-! A shorter Möbius expansion reduces the deep pointwise exponent for the
central Type II factor. -/

open Finset ArithmeticFunction GoldbachTransitionSquare GoldbachType2CentralDeepBound
  GoldbachType2NormalizedHyperbola GoldbachType2CentralShortRows
  GoldbachType2GeometricChord GoldbachType2ReciprocalSpacing
open TypeTwoDiagonal (scale scale_one scale_power fine_divisor_envelope)

namespace GoldbachType2CentralShortDeep

noncomputable section

theorem short_row_le (n U B A m M : ℕ) (hn : 1 ≤ n) (hM : 0 < M) (hMm : M ≤ m)
    (hAn : A ≤ n) {T : ℝ} (hcard : (m.divisors.card:ℝ) ≤ T) (t : ℝ) :
    ‖shortRow n U B A m t‖ ≤ T*Real.log n*
      truncatedInverse (min (A:ℝ) ((n:ℝ)/(M:ℝ))) (gap ((m:ℝ)*t)) := by
  classical
  let Y := min (A:ℝ) ((n:ℝ)/(M:ℝ))
  let w := truncatedInverse Y (gap ((m:ℝ)*t))
  let S := m.divisors.filter (fun d => d ≤ U ∧ U < m/d ∧ m/d ≤ A)
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hw : 0 ≤ w := truncated_nonneg hY (gap_nonneg _)
  have hlog : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hMR : (0:ℝ) < M := by exact_mod_cast hM
  have hdiv : ((n/m:ℕ):ℝ) ≤ (n:ℝ)/(M:ℝ) := by
    apply (le_div_iff₀ hMR).mpr
    have h := (Nat.mul_le_mul_left (n/m) hMm).trans (Nat.div_mul_le_self n m)
    exact_mod_cast h
  have hgeom (d : ℕ) :
      ‖∑ h ∈ shortInterval n B A m d, phase ((h:ℝ)*((m:ℝ)*t))‖ ≤ w := by
    unfold shortInterval
    rw [←Finset.Ico_succ_right_eq_Icc]
    apply geometric_interval_le
    change ((min (A/d) (n/m)+1-(B/d+1):ℕ):ℝ) ≤ Y
    have hNat : min (A/d) (n/m)+1-(B/d+1) ≤ min (A/d) (n/m) := by
      simpa only [Nat.add_sub_add_right] using (Nat.sub_le (min (A/d) (n/m)) (B/d))
    refine le_min ?_ ?_
    · exact_mod_cast hNat.trans ((min_le_left ..).trans (Nat.div_le_self A d))
    · exact (show ((min (A/d) (n/m)+1-(B/d+1):ℕ):ℝ) ≤ ((n/m:ℕ):ℝ) by
        exact_mod_cast hNat.trans (min_le_right ..)).trans hdiv
  have hcoef (d : ℕ) (hd : d ∈ S) : ‖((moebius d:ℤ):ℂ)*(vonMangoldt (m/d):ℂ)‖ ≤ Real.log n := by
    have hb := (mem_filter.mp hd).2
    have hb0 : 0 < m/d := (Nat.zero_le U).trans_lt hb.2.1
    have hbA : m/d ≤ n := hb.2.2.trans hAn
    have hμ : |((moebius d:ℤ):ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=d))
    rw [norm_mul,Complex.norm_intCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
    calc
      _ ≤ 1*vonMangoldt (m/d) := mul_le_mul_of_nonneg_right hμ vonMangoldt_nonneg
      _ ≤ _ := by
        rw [one_mul]
        exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hb0) (by exact_mod_cast hbA))
  have hS : (S.card:ℝ) ≤ T := (by
    exact_mod_cast card_le_card (filter_subset (fun d => d ≤ U ∧ U < m/d ∧ m/d ≤ A) m.divisors) :
    (S.card:ℝ) ≤ m.divisors.card).trans hcard
  calc
    _ ≤ ∑ d ∈ S, ‖((moebius d:ℤ):ℂ)*(vonMangoldt (m/d):ℂ)‖*
        ‖∑ h ∈ shortInterval n B A m d, phase ((h:ℝ)*((m:ℝ)*t))‖ := by
      simpa only [shortRow,norm_mul] using norm_sum_le S (fun d =>
        (((moebius d:ℤ):ℂ)*(vonMangoldt (m/d):ℂ))*
          (∑ h ∈ shortInterval n B A m d, phase ((h:ℝ)*((m:ℝ)*t))))
    _ ≤ ∑ _d ∈ S, Real.log n*w := by
      refine sum_le_sum fun d hd => ?_
      exact mul_le_mul (hcoef d hd) (hgeom d) (norm_nonneg _) hlog
    _ = (S.card:ℝ)*(Real.log n*w) := by simp [sum_const,nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hS (mul_nonneg hlog hw)).trans_eq (by ring)

set_option maxHeartbeats 1500000 in
theorem central_short_finite (n : ℕ) (hn : 2 ≤ n) {T : ℝ} (hT : 0 ≤ T)
    (hdiv : ∀ m ≤ n, (m.divisors.card:ℝ) ≤ T) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hdeep : t ∉ wide n (cutoffB n) (arcHeight n)) :
    ‖fourierSum n (centralWeight n) t‖ ≤
      20*((Nat.log 2 (n+1):ℝ)+2)*(1+Real.log (6*(n:ℝ)))*T*Real.log n*(n:ℝ)^(35/48:ℝ) := by
  classical
  let U := cutoffU n
  let B := cutoffB n
  let A := centralEnd n
  let P := U*A
  let R := (n:ℝ)^(35/48:ℝ)
  let x := cubeScale n
  have hn' : 1 ≤ n := by omega
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnR1 : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hU0 : 0 < U := (Nat.one_le_floor_iff _).mpr
    (Real.one_le_rpow hnR1 (by norm_num))
  have hA0 : 0 < A := (Nat.one_le_floor_iff _).mpr
    (Real.one_le_rpow hnR1 (by norm_num))
  have hP0 : 0 < P := Nat.mul_pos hU0 hA0
  have hAn : A ≤ n := centralEnd_le_self n hn'
  have hA : (A:ℝ) ≤ x^2 := by
    dsimp [x]
    rw [cubeScale_pow]
    exact Nat.floor_le (by positivity)
  have hPR : (P:ℝ) ≤ R := by
    change ((U*A:ℕ):ℝ) ≤ _
    rw [Nat.cast_mul]
    have hu : (U:ℝ) ≤ (n:ℝ)^(1/16:ℝ) := Nat.floor_le (by positivity)
    have ha : (A:ℝ) ≤ (n:ℝ)^(2/3:ℝ) := Nat.floor_le (by positivity)
    exact (mul_le_mul hu ha (Nat.cast_nonneg A) (by positivity)).trans_eq (by
      dsimp [R]; rw [←Real.rpow_add hnR]; norm_num)
  have hRn : R ≤ n := (Real.rpow_le_rpow_of_exponent_le hnR1
    (show (35/48:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
  have hPn : P ≤ n := by exact_mod_cast hPR.trans hRn
  have hxR : x^2 ≤ R := by
    dsimp [R,x]
    rw [cubeScale_pow]
    exact Real.rpow_le_rpow_of_exponent_le hnR1 (by norm_num)
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hLogn : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg hnR1
  obtain ⟨q,c,hq,hc,hqLo,hqHi,hnear⟩ := deep_denominator_box n hn ht hdeep
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hqHiR : (q:ℝ) ≤ 3*R := hqHi.trans (mul_le_mul_of_nonneg_left hxR (by norm_num))
  have hdivR : (n:ℝ)/(q:ℝ) ≤ 2*R := by
    refine (div_le_iff₀ hqR).mpr ?_
    have h₁ := mul_le_mul_of_nonneg_left hqLo (sq_nonneg x)
    have h₂ := mul_le_mul_of_nonneg_right hxR hqR.le
    have hc := cubeScale_cube n
    change x^3=(n:ℝ) at hc
    nlinarith only [h₁,h₂,hc]
  let L := 1+Real.log (2*(q:ℝ))
  let L' := 1+Real.log (6*(n:ℝ))
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg (show (1:ℝ) ≤ 2*q by linarith)]
  have hLL : L ≤ L' := by
    dsimp [L,L']
    apply add_le_add_right
    apply Real.log_le_log (by positivity)
    linarith [mul_le_mul_of_nonneg_left hRn (by norm_num : (0:ℝ) ≤ 3)]
  have hL' : 0 ≤ L' := zero_le_one.trans (hL.trans hLL)
  rw [central_short_expansion n hn' t,norm_neg,dyadic_shell_partition]
  let S := range (Nat.log 2 P+1)
  have each (k : ℕ) (hk : k ∈ S) :
      ‖∑ m ∈ (Icc 1 P).filter (fun m => k=Nat.log 2 m), shortRow n U B A m t‖ ≤
        T*Real.log n*(20*R*L') := by
    let M := 2^k
    let C := (Icc 1 P).filter (fun m => k=Nat.log 2 m)
    let Y := min (A:ℝ) ((n:ℝ)/(M:ℝ))
    have hM0 : 0 < M := by dsimp [M]; positivity
    have hMY : (M:ℝ)*Y ≤ n := by
      dsimp [Y]
      have hh := mul_le_mul_of_nonneg_left (min_le_right (A:ℝ) ((n:ℝ)/(M:ℝ))) (Nat.cast_nonneg M)
      rwa [mul_div_cancel₀ _ (by exact_mod_cast hM0.ne' : (M:ℝ) ≠ 0)] at hh
    have hY0 : 0 ≤ Y := by dsimp [Y]; positivity
    have hYR : Y ≤ R := (min_le_left ..).trans (hA.trans hxR)
    have hMP : M ≤ P := (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_of_lt_succ (mem_range.mp hk))).trans (Nat.pow_log_le_self 2 hP0.ne')
    have hMR : (M:ℝ) ≤ R := (by exact_mod_cast hMP : (M:ℝ) ≤ P).trans hPR
    have hwidth (m : ℕ) (hm : m ∈ C) : M ≤ m ∧ m < M+M := by
      obtain ⟨hin,hk'⟩ := mem_filter.mp hm
      have hp := Nat.pow_log_le_self 2 (Nat.ne_of_gt (mem_Icc.mp hin).1)
      have hq := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
      rw [←hk'] at hp hq
      exact ⟨hp,by simpa only [M,pow_succ,mul_two] using hq⟩
    have hrec : (∑ m ∈ C, truncatedInverse Y (gap ((m:ℝ)*t))) ≤ 20*R*L' := by
      have rr := interval_bound hq hc hnear C M M hwidth hY0
      change _ ≤ (1+2*(M:ℝ)/(q:ℝ))*(2*Y+2*(q:ℝ)*L) at rr
      have hm : (M:ℝ)*Y/(q:ℝ) ≤ 2*R := (div_le_div_of_nonneg_right hMY hqR.le).trans hdivR
      calc
        _ ≤ _ := rr
        _ = 2*Y+2*(q:ℝ)*L+4*((M:ℝ)*Y/(q:ℝ))+4*(M:ℝ)*L := by field_simp; ring
        _ ≤ 2*R+2*(3*R)*L+4*(2*R)+4*R*L := by gcongr
        _ ≤ 20*R*L := by nlinarith only [mul_le_mul_of_nonneg_left hL hR0]
        _ ≤ _ := mul_le_mul_of_nonneg_left hLL (by positivity)
    calc
      _ ≤ ∑ m ∈ C, ‖shortRow n U B A m t‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ C, T*Real.log n*truncatedInverse Y (gap ((m:ℝ)*t)) := by
        refine sum_le_sum fun m hm => short_row_le n U B A m M hn' hM0 (hwidth m hm).1 hAn
          (hdiv m ((mem_Icc.mp (mem_filter.mp hm).1).2.trans hPn)) t
      _ ≤ _ := by
        rw [←mul_sum]
        exact mul_le_mul_of_nonneg_left hrec (mul_nonneg hT hLogn)
  have hCard : (S.card:ℝ) ≤ (Nat.log 2 (n+1):ℝ)+2 := by
    have hh := log_mono hP0 (hPn.trans (Nat.le_succ _))
    dsimp [S]
    rw [card_range]
    push_cast
    have h : (Nat.log 2 P:ℝ) ≤ Nat.log 2 (n+1) := by exact_mod_cast hh
    linarith
  calc
    _ ≤ ∑ k ∈ S, ‖∑ m ∈ (Icc 1 P).filter (fun m => k=Nat.log 2 m), shortRow n U B A m t‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _k ∈ S, T*Real.log n*(20*R*L') := sum_le_sum each
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hCard (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 1300000 in
theorem central_short_pointwise_power : ∃ C : ℝ, 0 < C ∧ ∀ n ≥ 2,
    ∀ t ∈ Set.Icc (0:ℝ) 1, t ∉ wide n (cutoffB n) (arcHeight n) →
      ‖fourierSum n (centralWeight n) t‖^2 ≤ C*(n:ℝ)^(35/24+1/384:ℝ) := by
  obtain ⟨D,hD,hdiv⟩ := fine_divisor_envelope
  let K : ℝ := 20*12290*3080*D*3072
  refine ⟨K^2,by dsimp [K]; positivity,?_⟩
  intro n hn t ht hdeep
  let z := scale n
  let R := (n:ℝ)^(35/48:ℝ)
  have hn0 : 0 < n := by omega
  have hnR : (0:ℝ) < n := by exact_mod_cast hn0
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hz : 1 ≤ z := scale_one hn0
  have hlog : Real.log n ≤ 3072*z :=
    (Real.log_le_rpow_div (x:=(n:ℝ)) hnR.le (by norm_num : (0:ℝ) < 1/3072)).trans_eq (by
      dsimp [z,scale]
      ring)
  have hlogN : (Nat.log 2 (n+1):ℝ)+2 ≤ 12290*z := by linarith [log2_succ_le_four_log n hn]
  have hlogL : 1+Real.log (6*(n:ℝ)) ≤ 3080*z := by
    rw [Real.log_mul (by norm_num : (6:ℝ) ≠ 0) hnR.ne']
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)
    linarith
  have hLog6 : 0 ≤ 1+Real.log (6*(n:ℝ)) := by
    have hh : (1:ℝ) ≤ 6*(n:ℝ) := by linarith
    linarith [Real.log_nonneg hh]
  have hlog0 : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg hn1
  have point := central_short_finite n hn (T:=D*z) (by positivity) (hdiv n) ht hdeep
  have hN : ‖fourierSum n (centralWeight n) t‖ ≤ K*(z^4*R) := by
    refine point.trans ?_
    calc
      _ ≤ 20*(12290*z)*(3080*z)*(D*z)*(3072*z)*R := by gcongr
      _ = _ := by dsimp [K]; ring
  have h8 : z^8=(n:ℝ)^(1/384:ℝ) := by dsimp [z]; rw [scale_power]; norm_num
  have hR : R^2=(n:ℝ)^(35/24:ℝ) := by
    dsimp [R]
    rw [←Real.rpow_natCast,←Real.rpow_mul hnR.le]
    norm_num
  calc
    _ ≤ (K*(z^4*R))^2 := pow_le_pow_left₀ (norm_nonneg _) hN 2
    _ = K^2*(R^2*z^8) := by ring
    _ = _ := by rw [hR,h8,←Real.rpow_add hnR]


end
end GoldbachType2CentralShortDeep
end

section
/-! The short Möbius expansion improves the dyadic B23 and B33 moment exponent. -/

open Finset GoldbachTransitionSquare TypeTwoDiagonal GoldbachType2CentralDeepBound
  GoldbachType2CentralMomentClasses GoldbachType2MixedMomentClasses GoldbachType2CentralShortDeep

namespace GoldbachType2CentralShortSecondMoment

noncomputable section

def momentExponent : ℝ := 131/48+3/512

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem joint_octave_bound : ∃ C : ℝ, 0 < C ∧ ∀ k ≥ 32, ∀ (S : Finset ℕ),
    (∀ i ∈ S, octave k ≤ i ∧ i ≤ 8*octave k) →
      (∑ i ∈ S, ‖centralValue i‖^2) ≤ C*((8*octave k:ℕ):ℝ)^momentExponent ∧
      (∑ i ∈ S, ‖mixedValue i‖^2) ≤ C*((8*octave k:ℕ):ℝ)^momentExponent := by
  obtain ⟨K,hK,hpoint⟩ := central_short_pointwise_power
  obtain ⟨D,hD,hdiv⟩ := fine_divisor_envelope
  let A : ℝ := 3072*D^2
  let C : ℝ := 16*(84*A^2)^2+324*logConstant*K*A^2
  refine ⟨C,by dsimp [C,A,logConstant]; positivity,?_⟩
  intro k hk S hS
  let N := 8*octave k
  let z := scale N
  let M := ⌊z^832⌋₊
  let s := z^416
  let T := Real.sqrt (K*z^4488)
  let W := A*z^3
  have hN : 0 < N := by dsimp [N,octave]; positivity
  have hN1 : 1 ≤ N := hN
  have hz : 1 ≤ z := scale_one hN
  have hz0 : 0 < z := zero_lt_one.trans_le hz
  have zN : z^3072=(N:ℝ) := scale_exact N
  have mono {a b : ℕ} (hab : a ≤ b) : z^a ≤ z^b := pow_le_pow_right₀ hz hab
  have hM : 0 < M := (Nat.one_le_floor_iff _).mpr (one_le_pow₀ hz)
  have hMR : (0:ℝ) < M := by exact_mod_cast hM
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hMu : (M:ℝ) ≤ z^832 := Nat.floor_le (by positivity)
  have hMl : z^832 ≤ 2*(M:ℝ) := by linarith [Nat.lt_floor_add_one (z^832)]
  have hs : 0 < s := pow_pos hz0 _
  have hT : 0 < T := Real.sqrt_pos.mpr (by positivity)
  have hA : 0 < A := by dsimp [A]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hlogK : 0 ≤ logConstant := by unfold logConstant; positivity
  have hlogCost : 0 ≤ logCost k := by unfold logCost; positivity
  have htwo : 2 ≤ octave k := by
    rw [octave_eq]
    simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 1 ≤ 3*k by omega)
  have hlog : Real.log (N:ℝ) ≤ 3072*z :=
    (Real.log_le_rpow_div (x:=(N:ℝ)) (Nat.cast_nonneg N) (by norm_num : (0:ℝ) < 1/3072)).trans_eq (by
      dsimp [z,scale]
      ring)
  have hpad (P : BandParams) (m : ℕ) (hm : m ≤ N) : |fullPad P m| ≤ W := by
    by_cases hmi : m ≤ P.top
    · have hmang : ∀ b, |ArithmeticFunction.vonMangoldt b| ≤ ArithmeticFunction.vonMangoldt b :=
        fun b => (abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg).le
      have hh := band_uniform_bound N P.mob P.lo P.hi m hm hN1
        (hdiv N) hmang
      change |band P.mob P.lo P.hi ArithmeticFunction.vonMangoldt m| ≤ (D*z)^2*Real.log N at hh
      have hb := (mul_le_mul_of_nonneg_left hlog (sq_nonneg (D*z))).trans_eq (show (D*z)^2*(3072*z)=W by dsimp [W,A]; ring)
      simpa only [fullPad,ite_eq_left hmi] using hh.trans hb
    · simpa only [fullPad,ite_eq_right hmi,abs_zero] using hW
  have hT2 : T^2=K*z^4488 := Real.sq_sqrt (by positivity)
  have hcap (i : ℕ) (hi : i ∈ S) (t : ℝ) (ht : t ∈ Set.Ioc (0:ℝ) 1) (hd : t ∈ deep i) :
      ‖spectrum N (params i) t‖ ≤ T := by
    have hi2 : 2 ≤ i := htwo.trans (hS i hi).1
    have hin : i ≤ N := (hS i hi).2
    have huv : (i:ℝ) ≤ N := by exact_mod_cast hin
    have hq : (i:ℝ)^(35/24+1/384:ℝ) ≤ z^4488 := by
      refine (Real.rpow_le_rpow (Nat.cast_nonneg i) huv (by norm_num)).trans_eq ?_
      dsimp [z]
      rw [scale_power]
      norm_num
    rw [spectrum_actual hin]
    have ht' : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
    exact Real.le_sqrt_of_sq_le ((hpoint i hi2 t ht' hd).trans (mul_le_mul_of_nonneg_left hq hK.le))
  have hcard : S.card ≤ N+1 := by
    have hsub : S⊆range (N+1) := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (hS i hi).2)
    simpa only [card_range] using card_le_card hsub
  have hNp : (N:ℝ)+1 ≤ 2*z^3072 := by
    rw [zN]
    have h : (1:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hcardR : (S.card:ℝ) ≤ 2*z^3072 := (by exact_mod_cast hcard : (S.card:ℝ) ≤ (N:ℝ)+1).trans hNp
  have hfirst : 20*(N:ℝ)*W^2/(M:ℝ) ≤ 40*A^2*z^2246 := by
    apply (div_le_iff₀ hMR).mpr
    calc
      _ = (20*A^2*z^2246)*z^832 := by rw [←zN]; dsimp [W]; ring
      _ ≤ (20*A^2*z^2246)*(2*(M:ℝ)) := mul_le_mul_of_nonneg_left hMl (by positivity)
      _ = _ := by ring
  have hsecond : s⁻¹*(2*((N:ℝ)+1)*W^2) ≤ 4*A^2*z^2662 := by
    rw [inv_mul_eq_div,div_le_iff₀ hs]
    calc
      _ ≤ 2*(2*z^3072)*W^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hNp (by norm_num)) (sq_nonneg W)
      _ = _ := by dsimp [s,W]; ring
  have hfreeze : freezeCost N M W s ≤ 84*A^2*z^2662 := by
    have h := add_le_add (mul_le_mul_of_nonneg_left hfirst (show 0 ≤ 2*s by positivity)) hsecond
    exact h.trans_eq (by dsimp [s]; ring)
  have hfreeze0 : 0 ≤ freezeCost N M W s := by unfold freezeCost; positivity
  have herror : 2*(S.card:ℝ)*(freezeCost N M W s)^2 ≤ 4*(84*A^2)^2*z^8402 := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hcardR (by norm_num : (0:ℝ) ≤ 2))
      (pow_le_pow_left₀ hfreeze0 hfreeze 2) (sq_nonneg _) (by positivity : 0 ≤ 2*(2*z^3072))
    calc
      _ ≤ 2*(2*z^3072)*(84*A^2*z^2662)^2 := h
      _ = 4*(84*A^2)^2*z^8396 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mono (by decide)) (by positivity)
  have hlabels : 80*(M:ℝ)+1 ≤ 81*z^832 := by linarith [one_le_pow₀ hz (n:=832)]
  have hl : logCost k ≤ logConstant*z^4 := block_log_cost k
  have hw : ((N:ℝ)+1)*W^2 ≤ (2*z^3072)*W^2 := mul_le_mul_of_nonneg_right hNp (sq_nonneg _)
  have hh : 2*logCost k*T^2*(((N:ℝ)+1)*W^2) ≤ 4*logConstant*K*A^2*z^7570 := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg T)
    have h₂ := mul_le_mul h₁ hw (by positivity : 0 ≤ ((N:ℝ)+1)*W^2)
      (by positivity : 0 ≤ 2*(logConstant*z^4)*T^2)
    exact h₂.trans_eq (by rw [hT2]; dsimp [W]; ring)
  have hcoarse : (80*(M:ℝ)+1)*(2*logCost k*T^2*(((N:ℝ)+1)*W^2)) ≤ 324*logConstant*K*A^2*z^8402 := by
    calc
      _ ≤ (81*z^832)*(4*logConstant*K*A^2*z^7570) := mul_le_mul hlabels hh (by positivity) (by positivity)
      _ = 324*logConstant*K*A^2*z^8402 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mono (by decide)) (by positivity)
  have hzExp : z^8402=(N:ℝ)^momentExponent := by dsimp [z,momentExponent]; rw [scale_power]; norm_num
  have herror₃ : 2*(S.card:ℝ)*(freezeCost N M W s)^2 ≤ 16*(84*A^2)^2*z^8402 :=
    herror.trans (by gcongr; norm_num)
  have herror₂ : 8*(S.card:ℝ)*(freezeCost N M W s)^2 ≤ 16*(84*A^2)^2*z^8402 :=
    by convert mul_le_mul_of_nonneg_left herror (by norm_num : (0:ℝ) ≤ 4) using 1 <;> ring
  have hsum : 16*(84*A^2)^2*z^8402+324*logConstant*K*A^2*z^8402 =
      C*(N:ℝ)^momentExponent := by rw [←hzExp]; dsimp [C]; ring
  constructor
  · exact (full_class_moment k M hk hM S hS T W s hT hs (fun i _ => hpad (params i)) hcap).trans
      ((add_le_add herror₃ hcoarse).trans_eq hsum)
  · exact (mixed_class_moment k M hk hM S hS T W s hT hs (fun i _ => hpad (params i))
      (fun i _ => hpad (transitionParams (params i))) hcap).trans
      ((add_le_add herror₂ hcoarse).trans_eq hsum)

theorem joint_second_moment : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2^96 ≤ X →
    (∑ n ∈ Icc X (2*X), (‖centralValue n‖^2+‖mixedValue n‖^2)) ≤ C*(X:ℝ)^momentExponent := by
  obtain ⟨C,hC,h⟩ := joint_octave_bound
  let a := momentExponent
  have ha : 0 ≤ a := by norm_num [a,momentExponent]
  let K := C*((8:ℝ)^a+(16:ℝ)^a)
  refine ⟨2*K,by dsimp [K]; positivity,?_⟩
  intro X hX
  have h₃ := GoldbachType2CentralSecondMoment.double_interval_of_octave centralValue C a hC.le ha (fun k hk Q hQ => (h k hk Q hQ).1) X hX
  have h₂ := GoldbachType2CentralSecondMoment.double_interval_of_octave mixedValue C a hC.le ha (fun k hk Q hQ => (h k hk Q hQ).2) X hX
  rw [sum_add_distrib]
  exact (add_le_add h₃ h₂).trans_eq (by change K*(X:ℝ)^a+K*(X:ℝ)^a=2*K*(X:ℝ)^a; ring)


end
end GoldbachType2CentralShortSecondMoment
end

section
/-! Converting a second moment of moving Fourier coefficients into a bound
on the number of large coefficients. -/

open Finset

namespace GoldbachType2MomentExceptional

noncomputable section

def largeCoefficients (J : ℕ → ℂ) (X : ℕ) (b : ℝ) : Finset ℕ :=
  (Icc X (2*X)).filter fun n => (X:ℝ)^b ≤ ‖J n‖

theorem large_card_le_of_moment (J : ℕ → ℂ) {X : ℕ} (hX : 0 < X) (b a C : ℝ)
    (hM : (∑ n ∈ Icc X (2*X), ‖J n‖^2) ≤ C*(X:ℝ)^a) :
    ((largeCoefficients J X b).card:ℝ) ≤ C*(X:ℝ)^(a-2*b) := by
  let S := largeCoefficients J X b
  have hX' : (0:ℝ) < X := by exact_mod_cast hX
  have hB : (0:ℝ) < (X:ℝ)^b := Real.rpow_pos_of_pos hX' _
  have hsq : ((X:ℝ)^b)^2=(X:ℝ)^(2*b) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hX'.le]
    norm_num [mul_comm]
  have hone : (∑ n ∈ S, ((X:ℝ)^b)^2) ≤ ∑ n ∈ S, ‖J n‖^2 := by
    refine sum_le_sum fun n hn => ?_
    exact pow_le_pow_left₀ hB.le (mem_filter.mp hn).2 2
  have hsub : S ⊆ Icc X (2*X) := fun _ hn => (mem_filter.mp hn).1
  have htwo := sum_le_sum_of_subset_of_nonneg hsub (f:=fun n => ‖J n‖^2)
    (fun n _ _ => sq_nonneg ‖J n‖)
  have hcnt := hone.trans (htwo.trans hM)
  rw [sum_const,nsmul_eq_mul,hsq] at hcnt
  calc
    ((S.card:ℕ):ℝ) ≤ C*(X:ℝ)^a/(X:ℝ)^(2*b) :=
      (le_div_iff₀ (Real.rpow_pos_of_pos hX' _)).mpr hcnt
    _ = C*(X:ℝ)^(a-2*b) := by rw [mul_div_assoc,←Real.rpow_sub hX']


end
end GoldbachType2MomentExceptional
end

section
/-! The joint Type II moment and exception estimate stated directly with the
published cutoffs, arc mask, and full von Mangoldt weights. -/

open Finset GoldbachType2CentralMomentClasses GoldbachType2MixedMomentClasses
  GoldbachType2CentralShortSecondMoment GoldbachType2MomentExceptional
open scoped Interval

namespace GoldbachType2FrozenJointShortMoment

noncomputable section

theorem joint_moment_and_exceptions : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2^96 ≤ X →
    (∑ n ∈ Icc X (2*X), (‖centralValue n‖^2+‖mixedValue n‖^2)) ≤ C*(X:ℝ)^momentExponent ∧
      (((Icc X (2*X)).filter (fun n => (X:ℝ)^(23/24:ℝ) ≤ ‖centralValue n‖ ∨
        (X:ℝ)^(23/24:ℝ) ≤ ‖mixedValue n‖)).card:ℝ) ≤ C*(X:ℝ)^(13/16+3/512:ℝ) := by
  obtain ⟨C,hC,hMom⟩ := joint_second_moment
  refine ⟨C,hC,?_⟩
  intro X hX
  refine ⟨hMom X hX,?_⟩
  let J (n : ℕ) : ℂ := (max ‖centralValue n‖ ‖mixedValue n‖ : ℝ)
  have hnorm (n : ℕ) : ‖J n‖ = max ‖centralValue n‖ ‖mixedValue n‖ := by
    simp [J,abs_of_nonneg ((norm_nonneg (centralValue n)).trans (le_max_left _ _))]
  have hle : (∑ n ∈ Icc X (2*X), ‖J n‖^2) ≤ C*(X:ℝ)^momentExponent := by
    refine (sum_le_sum (fun n _ => ?_)).trans (hMom X hX)
    rw [hnorm]
    rcases le_total ‖centralValue n‖ ‖mixedValue n‖ with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have hX' : 0 < X := (show (0:ℕ) < 2^96 by decide).trans_le hX
  have h := large_card_le_of_moment J hX' (23/24) momentExponent C hle
  have he : momentExponent-2*(23/24)=13/16+3/512 := by norm_num [momentExponent]
  simpa only [largeCoefficients,hnorm,le_max_iff,he] using h

end
end GoldbachType2FrozenJointShortMoment

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
/-- On the original B23 and B33 masks, the full von Mangoldt integrals
have a power-saving dyadic second moment and an exceptional set of density zero. -/
theorem Conjectures.Goldbach.Type2B23B33ShortMobiusSecondMoment :
    let E := fun t : ℝ => Complex.exp (((2*Real.pi*t:ℝ):ℂ)*Complex.I)
    let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊
    let B₃ := fun n : ℕ => ⌊(n:ℝ)^(2/3:ℝ)⌋₊
    let H : ℕ → ℕ := fun n => 256*B₂ n*(Nat.log 2 (n+2))^2
    let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B₂ n ∧ a ≤ q ∧ a.Coprime q ∧
      |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}
    let C := fun (n L A m : ℕ) =>
      ∑ a ∈ m.divisors.filter (fun a => L < a ∧ a ≤ A ∧ U n < m/a),
        (∑ d ∈ a.divisors.filter (fun d => U n < d), ((ArithmeticFunction.moebius d:ℤ):ℝ))*
          ArithmeticFunction.vonMangoldt (m/a)
    let S := fun (n L A : ℕ) (t : ℝ) =>
      ∑ m ∈ range (n+1), (C n L A m:ℂ)*E ((m:ℝ)*t)
    let J := fun (n L A L' A' : ℕ) =>
      ∫ t in (0:ℝ)..1, (W n)ᶜ.indicator (fun x => S n L A x*S n L' A' x*E (-(n:ℝ)*x)) t
    let J₂₃ := fun n => J n (B₁ n) (B₂ n) (B₂ n) (B₃ n)
    let J₃₃ := fun n => J n (B₂ n) (B₃ n) (B₂ n) (B₃ n)
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 2^96 ≤ X →
      (∑ n ∈ Icc X (2*X), (‖J₃₃ n‖^2+‖J₂₃ n‖^2)) ≤ K*(X:ℝ)^(131/48+3/512:ℝ) ∧
      (((Icc X (2*X)).filter (fun n => (X:ℝ)^(23/24:ℝ) ≤ ‖J₃₃ n‖ ∨
        (X:ℝ)^(23/24:ℝ) ≤ ‖J₂₃ n‖)).card:ℝ) ≤ K*(X:ℝ)^(13/16+3/512:ℝ) := by
  exact GoldbachType2FrozenJointShortMoment.joint_moment_and_exceptions

end
end Type2B23B33ShortMobiusMomentBundle

section Type2GeometricContinuous

/-! Uniform local comparison of a geometric row and its continuous
interval transform. -/

open Finset MeasureTheory GoldbachTransitionSquare GoldbachType2GeometricChord
open scoped Interval

namespace GoldbachType2GeometricContinuous

noncomputable section

def row (l r : ℕ) (z : ℝ) : ℂ := ∑ k ∈ Ico l r, phase ((k:ℝ)*z)

def continuousRow (l r : ℕ) (z : ℝ) : ℂ := ∫ t in (l:ℝ)..(r:ℝ), phase (z*t)

def unitPulse (z : ℝ) : ℂ := ∫ t in (0:ℝ)..1, phase (z*t)

theorem phase_chord_norm (x : ℝ) : ‖phase x-1‖=‖2*Real.sin (Real.pi*x)‖ := by
  have hp : phase x=Complex.exp (Complex.I*(↑(2*Real.pi*x):ℂ)) := by
    unfold phase
    rw [mul_comm]
  rw [hp,Complex.norm_exp_I_mul_ofReal_sub_one,show 2*Real.pi*x/2=Real.pi*x by ring]

theorem phase_chord_upper (x : ℝ) : ‖phase x-1‖ ≤ 2*Real.pi*|x| := by
  rw [phase_chord_norm,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have h := mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x:=Real.pi*x)) (by norm_num : (0:ℝ) ≤ 2)
  rwa [abs_mul,abs_of_pos Real.pi_pos,←mul_assoc] at h

theorem pulse_sub_one_le (z : ℝ) : ‖1-unitPulse z‖ ≤ 2*Real.pi*|z| := by
  have hc : Continuous (fun t : ℝ => phase (z*t)) := by unfold phase; fun_prop
  have he : 1-unitPulse z = ∫ t in (0:ℝ)..1, (1:ℂ)-phase (z*t) := by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1) (hc.intervalIntegrable 0 1)]
    simp [unitPulse]
  rw [he]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
    (f:=fun t => (1:ℂ)-phase (z*t)) (C:=2*Real.pi*|z|) (by
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [norm_sub_rev]
      refine (phase_chord_upper (z*t)).trans ?_
      rw [abs_mul,abs_of_nonneg ht.1.le,←mul_assoc]
      exact mul_le_of_le_one_right (by positivity) ht.2)
  simpa using h

theorem gap_eq_abs {z : ℝ} (h : |z| ≤ 1/2) : gap z=|z| := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  by_cases hz : 0 ≤ z
  · have hf : ⌊z⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hz,by linarith⟩
    rw [gap,Int.fract,hf,Int.cast_zero,sub_zero,abs_of_nonneg hz,min_eq_left (by linarith)]
  · have hn : z < 0 := lt_of_not_ge hz
    have hf : ⌊z⌋ = -1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    rw [gap,Int.fract,hf,Int.cast_neg,Int.cast_one,min_eq_right (by linarith),abs_of_neg hn]
    ring

theorem row_mul_abs_le (l r : ℕ) {z : ℝ} (hz : |z| ≤ 1/2) :
    ‖row l r z‖*|z| ≤ 1/2 := by
  by_cases h : z=0
  · simp [h]
  have h0 : 0 < |z| := abs_pos.mpr h
  have hh := geometric_interval_le z ((r-l:ℕ):ℝ) (l:=l) (r:=r) le_rfl
  rw [gap_eq_abs hz] at hh
  have hg := hh.trans (truncated_le_inverse _ h0)
  have hp := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) h0)).mp hg
  unfold row
  linarith only [hp]

theorem continuous_eq_row_mul (l r : ℕ) (h : l ≤ r) (z : ℝ) :
    continuousRow l r z=row l r z*unitPulse z := by
  have hc : Continuous (fun t : ℝ => phase (z*t)) := by unfold phase; fun_prop
  have hi (k : ℕ) (_ : k ∈ Set.Ico l r) :
      IntervalIntegrable (fun t : ℝ => phase (z*t)) volume (k:ℝ) ((k+1:ℕ):ℝ) :=
    hc.intervalIntegrable _ _
  have hrow (k : ℕ) :
      (∫ t in (k:ℝ)..((k+1:ℕ):ℝ), phase (z*t)) = phase ((k:ℝ)*z)*unitPulse z := by
    calc
      _ = ∫ t in (0:ℝ)..1, phase (z*(t+(k:ℝ))) := by
        simpa only [zero_add,Nat.cast_succ,add_comm (1:ℝ)] using
          (intervalIntegral.integral_comp_add_right (a:=(0:ℝ)) (b:=1) (fun t => phase (z*t)) (k:ℝ)).symm
      _ = _ := by
        unfold unitPulse
        rw [←intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [mul_add,phase_add,mul_comm z (k:ℝ),mul_comm]
  unfold continuousRow row
  rw [←intervalIntegral.sum_integral_adjacent_intervals_Ico (a:=fun k => (k:ℝ)) h hi]
  simp_rw [hrow,sum_mul]

theorem row_continuous_error (l r : ℕ) (h : l ≤ r) {z : ℝ} (hz : |z| ≤ 1/2) :
    ‖row l r z-continuousRow l r z‖ ≤ Real.pi := by
  rw [continuous_eq_row_mul l r h z,show row l r z-row l r z*unitPulse z=
    row l r z*(1-unitPulse z) by ring,norm_mul]
  calc
    _ ≤ ‖row l r z‖*(2*Real.pi*|z|) := mul_le_mul_of_nonneg_left (pulse_sub_one_le z) (norm_nonneg _)
    _ = (2*Real.pi)*(‖row l r z‖*|z|) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (row_mul_abs_le l r hz) (by positivity)).trans_eq (by ring)


end
end GoldbachType2GeometricContinuous
end Type2GeometricContinuous

section Type2RationalRowApproximation

open Finset MeasureTheory GoldbachTransitionSquare GoldbachType2GeometricChord
  GoldbachType2GeometricContinuous

namespace GoldbachType2RationalRowApproximation

noncomputable section

private theorem integer_gap_lower {x D : ℝ} (h : ∀ k : ℤ, D≤|x-(k:ℝ)|) :
    D≤gap x := by
  apply le_min
  · have he := h ⌊x⌋
    change D≤|Int.fract x| at he
    exact he.trans_eq (abs_of_nonneg (Int.fract_nonneg x))
  · have he := h (⌊x⌋+1)
    push_cast at he
    rw [show x-(((⌊x⌋:ℤ):ℝ)+1)=Int.fract x-1 by unfold Int.fract; ring] at he
    have hn : Int.fract x-1≤0 := by linarith [Int.fract_lt_one x]
    rw [abs_of_nonpos hn] at he
    linarith

/-- A row whose rational frequency is nonintegral has a denominator-sized
bound throughout a half-spacing neighbourhood of that centre. -/
theorem nonresonant_row (m a q l u : ℕ) (hq : 0<q) (hdiv : ¬q∣m*a)
    {β : ℝ} (hβ : |(m:ℝ)*β|≤1/(2*(q:ℝ))) :
    ‖GoldbachType2GeometricContinuous.row l u ((m:ℝ)*((a:ℝ)/(q:ℝ)+β))‖≤q := by
  let x := (m:ℝ)*((a:ℝ)/(q:ℝ)+β)
  have hq₀ : (0:ℝ)<q := by exact_mod_cast hq
  have hq₂ : 0<2*(q:ℝ) := by positivity
  have hG : 1/(2*(q:ℝ))≤gap x := by
    apply integer_gap_lower
    intro k
    let z : ℤ := ((m*a:ℕ):ℤ)-(q:ℤ)*k
    have hz : z≠0 := by
      intro hz
      have hh : (q:ℤ)∣((m*a:ℕ):ℤ) := ⟨k,sub_eq_zero.mp hz⟩
      exact hdiv (by exact_mod_cast hh)
    have hz₁ : (1:ℝ)≤|(z:ℝ)| := by rw [←Int.cast_abs]; exact_mod_cast Int.one_le_abs hz
    have he : (z:ℝ)/(q:ℝ) = (m:ℝ)*((a:ℝ)/(q:ℝ))-(k:ℝ) := by
      dsimp [z]
      push_cast
      field_simp
    have hbase : 1/(q:ℝ)≤|(m:ℝ)*((a:ℝ)/(q:ℝ))-(k:ℝ)| := by
      rw [←he,abs_div,abs_of_pos hq₀]
      exact div_le_div_of_nonneg_right hz₁ hq₀.le
    have htri : |(m:ℝ)*((a:ℝ)/(q:ℝ))-(k:ℝ)|≤|x-(k:ℝ)|+|(m:ℝ)*β| := by
      rw [show (m:ℝ)*((a:ℝ)/(q:ℝ))-(k:ℝ) =
        (x-(k:ℝ))+(-(m:ℝ)*β) by unfold x; ring]
      simpa only [neg_mul,abs_neg] using abs_add_le (x-(k:ℝ)) (-((m:ℝ)*β))
    linarith only [hbase,htri,hβ,show 1/(q:ℝ)=2*(1/(2*(q:ℝ))) by ring]
  have hG₀ : 0<gap x := (by positivity : 0<1/(2*(q:ℝ))).trans_le hG
  have h := geometric_interval_le x ((u-l:ℕ):ℝ) (l:=l) (r:=u) le_rfl
  refine (h.trans (truncated_le_inverse _ hG₀)).trans ?_
  have hOne := (div_le_iff₀ hq₂).mp hG
  exact (div_le_iff₀ (by positivity : 0<2*gap x)).mpr (by nlinarith only [hOne])

private theorem phase_integer_nat (k : ℕ) : phase (k:ℝ)=1 := by
  rw [←phase_fract]
  simp [phase]

/-- At a resonant rational centre the integral part of the frequency
drops out of the whole row. -/
theorem resonant_row_eq (m a q l u : ℕ) (hq : 0<q) (hdiv : q∣m*a) (β : ℝ) :
    GoldbachType2GeometricContinuous.row l u ((m:ℝ)*((a:ℝ)/(q:ℝ)+β)) =
      GoldbachType2GeometricContinuous.row l u ((m:ℝ)*β) := by
  obtain ⟨k,hk⟩ := hdiv
  have he : (m:ℝ)*(a:ℝ)/(q:ℝ)=(k:ℝ) := by
    have hq₀ : (0:ℝ)<q := by exact_mod_cast hq
    apply (div_eq_iff hq₀.ne').2
    exact_mod_cast (hk.trans (Nat.mul_comm _ _))
  unfold GoldbachType2GeometricContinuous.row
  apply sum_congr rfl
  intro j _
  have hs : (j:ℝ)*((m:ℝ)*((a:ℝ)/(q:ℝ)+β)) =
      ((j*k:ℕ):ℝ)+(j:ℝ)*((m:ℝ)*β) := by
    rw [Nat.cast_mul,←he]
    ring
  rw [hs,phase_add,phase_integer_nat,one_mul]


private theorem rounding_endpoints (d k : ℕ) (hd : 0<d) :
    (k:ℝ) ≤ (d:ℝ)*((k/d+1:ℕ):ℝ) ∧
      (d:ℝ)*((k/d+1:ℕ):ℝ)-(k:ℝ)≤d := by
  have he : (Nat.mod k d:ℝ)+(d:ℝ)*((k/d:ℕ):ℝ)=(k:ℝ) := by
    exact_mod_cast Nat.mod_add_div k d
  have h₀ : (0:ℝ)≤(Nat.mod k d:ℝ) := by positivity
  have h₁ : (Nat.mod k d:ℝ)<d := by exact_mod_cast Nat.mod_lt k hd
  push_cast
  constructor <;> nlinarith

private theorem phase_norm (x : ℝ) : ‖phase x‖=1 := by
  unfold phase
  exact Complex.norm_exp_ofReal_mul_I _

/-- Replacing a resonant rounded row by the continuous interval with the
original endpoints costs a uniform constant. -/
theorem scaled_row_error (d B C : ℕ) (hd : 0<d) (hBC : B≤C)
    {β : ℝ} (hβ : |(d:ℝ)*β|≤1/2) :
    ‖GoldbachType2GeometricContinuous.row (B/d+1) (C/d+1) ((d:ℝ)*β) -
      ((d:ℝ)⁻¹ • (∫ x in (B:ℝ)..(C:ℝ), phase (β*x)))‖ ≤ Real.pi+2 := by
  let l := B/d+1
  let u := C/d+1
  let a := (d:ℝ)*(l:ℝ)
  let b := (d:ℝ)*(u:ℝ)
  let f (x : ℝ) := phase (β*x)
  have hd₀ : (0:ℝ)<d := by exact_mod_cast hd
  have hlu : l≤u := Nat.succ_le_succ (Nat.div_le_div_right hBC)
  have ha : (B:ℝ)≤a ∧ a-(B:ℝ)≤d := rounding_endpoints d B hd
  have hb : (C:ℝ)≤b ∧ b-(C:ℝ)≤d := rounding_endpoints d C hd
  have hc : Continuous f := by unfold f phase; fun_prop
  have hw : continuousRow l u ((d:ℝ)*β) = (d:ℝ)⁻¹ • ∫ x in a..b, f x := by
    unfold continuousRow
    have he : (fun t : ℝ => phase ((d:ℝ)*β*t)) = fun t => f ((d:ℝ)*t) := by
      funext t
      unfold f
      congr 1
      ring
    rw [he,intervalIntegral.integral_comp_mul_left f hd₀.ne']
  have hf : (∫ x in a..b, f x) - (∫ x in (B:ℝ)..(C:ℝ), f x) =
       (∫ x in (C:ℝ)..b, f x) - (∫ x in (B:ℝ)..a, f x) := by
    have h₁ := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ:=volume) (B:ℝ) a) (hc.intervalIntegrable (μ:=volume) a b)
    have h₂ := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ:=volume) (B:ℝ) (C:ℝ))
      (hc.intervalIntegrable (μ:=volume) (C:ℝ) b)
    rw [←h₂] at h₁
    linear_combination h₁
  have hInt (x y : ℝ) (hxy : x≤y) :
      ‖∫ t in x..y, f t‖ ≤ y-x := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=x) (b:=y) (f:=f) (C:=1) (fun t _ => le_of_eq (phase_norm (β*t)))
    simpa only [one_mul,abs_of_nonneg (sub_nonneg.mpr hxy)] using h
  have he : ‖continuousRow l u ((d:ℝ)*β)-
      ((d:ℝ)⁻¹ • (∫ x in (B:ℝ)..(C:ℝ), f x))‖≤2 := by
    rw [hw,←smul_sub,hf,norm_smul,Real.norm_of_nonneg (by positivity : 0≤(d:ℝ)⁻¹)]
    calc
      _ ≤ (d:ℝ)⁻¹*(‖∫ x in (C:ℝ)..b, f x‖+‖∫ x in (B:ℝ)..a, f x‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ ≤ (d:ℝ)⁻¹*((d:ℝ)+d) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add ((hInt _ _ hb.1).trans hb.2) ((hInt _ _ ha.1).trans ha.2)
      _ = _ := by field_simp; norm_num
  calc
    _ ≤ ‖GoldbachType2GeometricContinuous.row l u ((d:ℝ)*β)-continuousRow l u ((d:ℝ)*β)‖+
        ‖continuousRow l u ((d:ℝ)*β) - ((d:ℝ)⁻¹ • (∫ x in (B:ℝ)..(C:ℝ), f x))‖ := by
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add (row_continuous_error l u hlu hβ) he


end
end GoldbachType2RationalRowApproximation
end Type2RationalRowApproximation

section Type2SignedSparse

/-! A linear-threshold exception count for the original B33 coefficient
and the signed distinct-prime residual. -/

open Finset Filter Topology MeasureTheory GoldbachTransitionSquare
  GoldbachType2CentralMomentClasses GoldbachType2CentralShortSecondMoment
open scoped Interval

namespace GoldbachType2SignedSparse

noncomputable section

def negativeEven (f : ℕ → ℂ) (δ : ℝ) (X : ℕ) : Finset ℕ :=
  (Icc X (2*X)).filter (fun n => Even n ∧ (f n).re ≤ -(δ*(n:ℝ)))

theorem negative_even_card_le (F G : ℕ → ℂ) {δ : ℝ} (hδ : 0 < δ) {X : ℕ} (hX : 0 < X)
    (a C : ℝ) (hM : (∑ n ∈ Icc X (2*X), ‖F n‖^2) ≤ C*(X:ℝ)^a)
    (herr : ∀ n ≥ X, ‖F n-G n‖ ≤ (δ/2)*(n:ℝ)) :
    ((negativeEven G δ X).card:ℝ) ≤ C/(δ/2)^2*(X:ℝ)^(a-2) := by
  let S := negativeEven G δ X
  let r := δ/2
  have hR : 0 < r := half_pos hδ
  have hXR : (0:ℝ) < X := by exact_mod_cast hX
  have hc (n : ℕ) (hn : n ∈ S) : r*(X:ℝ) ≤ ‖F n‖ := by
    obtain ⟨hi,he⟩ := mem_filter.mp hn
    have hx : X ≤ n := (mem_Icc.mp hi).1
    have hRe := (le_abs_self (F n-G n).re).trans
      ((Complex.abs_re_le_norm (F n-G n)).trans (herr n hx))
    rw [Complex.sub_re] at hRe
    have hF : r*(n:ℝ) ≤ -(F n).re := by dsimp [r]; linarith [he.2]
    calc
      _ ≤ r*(n:ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hx) hR.le
      _ ≤ -(F n).re := hF
      _ ≤ |(F n).re| := neg_le_abs _
      _ ≤ _ := Complex.abs_re_le_norm _
  have hone : (∑ n ∈ S, (r*(X:ℝ))^2) ≤ ∑ n ∈ S, ‖F n‖^2 := by
    refine sum_le_sum fun n hn => pow_le_pow_left₀ (by positivity) (hc n hn) 2
  have hsub : S ⊆ Icc X (2*X) := fun _ hn => (mem_filter.mp hn).1
  have htwo := sum_le_sum_of_subset_of_nonneg hsub (f:=fun n => ‖F n‖^2)
    (fun n _ _ => sq_nonneg ‖F n‖)
  have hC := hone.trans (htwo.trans hM)
  rw [sum_const,nsmul_eq_mul] at hC
  calc
    ((S.card:ℕ):ℝ) ≤ C*(X:ℝ)^a/(r*(X:ℝ))^2 :=
      (le_div_iff₀ (sq_pos_of_pos (mul_pos hR hXR))).mpr hC
    _ = (C/r^2)*((X:ℝ)^a/(X:ℝ)^((2:ℕ):ℝ)) := by
      rw [Real.rpow_natCast,mul_pow]
      field_simp
    _ = _ := by
      rw [←Real.rpow_sub hXR]
      norm_num [r]

open GoldbachType2ActualDiagonal (centralEnd radiusNumerator b33Diagonal primesAbove packet arcs_eq_frozen)
open GoldbachType2TrimSaving (full33)
open GoldbachType2VerifiedReduction (distinct33 b33_error_eventually)
open GoldbachType2PacketDecomposition (distinctValue maskedPair maskedPair_integrable phase_mode_neg)

theorem full33_central (n : ℕ) : full33 n=centralValue n := rfl

theorem signed_even_counts (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X ≥ N,
      ((negativeEven full33 δ X).card:ℝ) ≤ C*(X:ℝ)^(35/48+3/512:ℝ) ∧
      ((negativeEven distinct33 δ X).card:ℝ) ≤ C*(X:ℝ)^(35/48+3/512:ℝ) := by
  obtain ⟨C,hC,hMom⟩ := joint_second_moment
  obtain ⟨N,hErr⟩ := eventually_atTop.mp (b33_error_eventually (δ/2) (half_pos hδ))
  refine ⟨C/(δ/2)^2,by positivity,max (2^96) N,?_⟩
  intro X hX
  have hX96 : 2^96 ≤ X := (le_max_left ..).trans hX
  have hXN : N ≤ X := (le_max_right ..).trans hX
  have hX0 : 0 < X := (show (0:ℕ) < 2^96 by decide).trans_le hX96
  have hM : (∑ n ∈ Icc X (2*X), ‖full33 n‖^2) ≤ C*(X:ℝ)^momentExponent := by
    refine (sum_le_sum fun n _ => ?_).trans (hMom X hX96)
    rw [full33_central]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hE : momentExponent-2=35/48+3/512 := by norm_num [momentExponent]
  constructor
  · have hSame (n : ℕ) (_ : X ≤ n) : ‖full33 n-full33 n‖ ≤ (δ/2)*(n:ℝ) := by
      rw [sub_self,norm_zero]
      positivity
    simpa only [hE] using negative_even_card_le full33 full33 hδ hX0 momentExponent C hM hSame
  · have hOther (n : ℕ) (hn : X ≤ n) : ‖full33 n-distinct33 n‖ ≤ (δ/2)*(n:ℝ) := hErr n (hXN.trans hn)
    simpa only [hE] using negative_even_card_le full33 distinct33 hδ hX0 momentExponent C hM hOther

theorem packet_sub_diag (P : Finset ℕ) (R : ℕ → ℂ) :
    (∑ p ∈ P, R p)*(∑ p ∈ P, R p)-(∑ p ∈ P, R p*R p) =
      ∑ i ∈ (P ×ˢ P).filter (fun i => i.1 ≠ i.2), R i.1*R i.2 := by
  classical
  let G (i : ℕ×ℕ) := R i.1*R i.2
  have hIdx : (P ×ˢ P).filter (fun i => i.1=i.2) = P.image (fun p => (p,p)) := by
    ext i
    rcases i with ⟨a,b⟩
    constructor
    · intro hi
      simp only [mem_filter,mem_product] at hi
      obtain ⟨⟨ha,_⟩,rfl⟩ := hi
      exact mem_image.mpr ⟨a,ha,rfl⟩
    · intro hi
      obtain ⟨p,hp,h⟩ := mem_image.mp hi
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,hp⟩,rfl⟩
  have hInj : Function.Injective (fun p : ℕ => (p,p)) := fun _ _ h => congrArg Prod.fst h
  have hSum := (sum_filter_add_sum_filter_not (P ×ˢ P) (fun i => i.1=i.2) G).symm
  rw [hIdx,sum_image hInj.injOn] at hSum
  change (∑ i ∈ P ×ˢ P, G i) = (∑ p ∈ P, R p*R p)+_ at hSum
  rw [sum_mul_sum,←sum_product']
  change (∑ i ∈ P ×ˢ P, G i)-(∑ p ∈ P, R p*R p)=_
  rw [hSum,add_sub_cancel_left]

def centralRow (n p : ℕ) (t : ℝ) : ℂ :=
  packet n (cutoffU n) (cutoffB n) (centralEnd n) p ((p:ℝ)*t)

def residual33 (n : ℕ) : ℂ :=
  ∫ t in (0:ℝ)..1, (deep n).indicator (fun x =>
    ((∑ p ∈ primesAbove n (cutoffL n), centralRow n p x)*
      (∑ p ∈ primesAbove n (cutoffL n), centralRow n p x)-
      (∑ p ∈ primesAbove n (cutoffL n), centralRow n p x*centralRow n p x))*phase (-(n:ℝ)*x)) t

theorem residual33_eq_distinct (n : ℕ) : residual33 n = distinct33 n := by
  classical
  unfold residual33 distinct33 distinctValue
  rw [arcs_eq_frozen]
  let P := (primesAbove n (cutoffL n) ×ˢ primesAbove n (cutoffL n)).filter (fun i => i.1 ≠ i.2)
  let f (i : ℕ×ℕ) (t : ℝ) := centralRow n i.1 t*centralRow n i.2 t*DyadicMixedB4Fourier.mode (-(n:ℤ)) t
  have integ (i : ℕ×ℕ) (_ : i ∈ P) :
      IntervalIntegrable ((deep n).indicator (f i)) volume 0 1 :=
    maskedPair_integrable _ ((wide_measurable ..).compl) n i.1 i.2
      (GoldbachType2ActualDiagonal.continuous_packet ..) (GoldbachType2ActualDiagonal.continuous_packet ..)
  change _ = ∑ i ∈ P, ∫ t in (0:ℝ)..1, (deep n).indicator (f i) t
  rw [←intervalIntegral.integral_finsetSum integ]
  refine intervalIntegral.integral_congr fun t _ => ?_
  by_cases h : t ∈ deep n
  · simp only [Set.indicator_of_mem h]
    rw [packet_sub_diag,phase_mode_neg,sum_mul]
  · simp only [Set.indicator_of_notMem h,sum_const_zero]

theorem centralRow_frozen (n p : ℕ) (t : ℝ) :
    centralRow n p t = ∑ a ∈ range (n/p+1),
      (if cutoffB n < a ∧ a ≤ centralEnd n ∧ cutoffU n < p then
        ((lowMoebiusWeight (cutoffU n) a*Real.log (p:ℝ):ℝ):ℂ) else 0)*
          phase ((a:ℝ)*(p:ℝ)*t) := by
  unfold centralRow packet
  refine sum_congr rfl fun a _ => ?_
  have h : phase ((a:ℝ)*(p:ℝ)*t) = DyadicMixedB4Fourier.mode (a:ℤ) ((p:ℝ)*t) := by
    unfold phase DyadicMixedB4Fourier.mode DyadicMixedB4Fourier.frequency
    push_cast
    congr 1
    ring
  rw [h]
  by_cases ha : cutoffB n < a ∧ a ≤ centralEnd n ∧ cutoffU n < p <;>
    simp [ha,GoldbachType2ActualDiagonal.packetCoeff]


end
end GoldbachType2SignedSparse

set_option maxHeartbeats 1400000 in
/-- The signed exceptional sets for the original B33 integral and for the
distinct-prime packet residual on the same frozen mask. -/
theorem Conjectures.Goldbach.Type2B33FrozenSignedExceptionBound :
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
    let K := fun (n : ℕ) (r : ℝ) => ⌊(n:ℝ)^r⌋₊
    let M := fun (n a : ℕ) => ∑ d ∈ a.divisors with K n (1/16) < d, ((ArithmeticFunction.moebius d:ℤ):ℝ)
    let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ K n (1/3) ∧ a ≤ q ∧ a.Coprime q ∧
      |t-(a:ℝ)/q| ≤ ((256*K n (1/3)*(Nat.log 2 (n+2))^2:ℕ):ℝ)/((q:ℝ)*(n:ℝ))}
    let F := fun n : ℕ => (Icc 1 n).filter (fun p => p.Prime ∧ K n (1/4) < p)
    let R := fun (n p : ℕ) (t : ℝ) => ∑ a ∈ range (n/p+1),
      (if K n (1/3) < a ∧ a ≤ K n (2/3) ∧ K n (1/16) < p then
        ((M n a*Real.log (p:ℝ):ℝ):ℂ) else 0)*E ((a:ℝ)*(p:ℝ)*t)
    let J := fun (s : Set ℝ) (n : ℕ) (f : ℝ → ℂ) =>
      ∫ t in (0:ℝ)..1, s.indicator (fun x => f x*E (-(n:ℝ)*x)) t
    let D := fun (n : ℕ) (t : ℝ) => ∑ p ∈ F n, R n p t*R n p t
    let T := fun (n : ℕ) (t : ℝ) => ∑ p ∈ F n, R n p t
    let A := fun (n m : ℕ) =>
      ∑ a ∈ m.divisors with K n (1/3) < a ∧ a ≤ K n (2/3) ∧ K n (1/16) < m/a,
        M n a*ArithmeticFunction.vonMangoldt (m/a)
    let S := fun (n : ℕ) (t : ℝ) => ∑ m ∈ range (n+1), (A n m:ℂ)*E ((m:ℝ)*t)
    let U := fun n => J (W n)ᶜ n (fun t => S n t*S n t)
    let V := fun n => J (W n)ᶜ n (fun t => T n t*T n t-D n t)
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X ≥ N,
      (((Icc X (2*X)).filter (fun n => Even n ∧ (U n).re ≤ -(δ*(n:ℝ)))).card:ℝ) ≤
        C*(X:ℝ)^(35/48+3/512:ℝ) ∧
      (((Icc X (2*X)).filter (fun n => Even n ∧ (V n).re ≤ -(δ*(n:ℝ)))).card:ℝ) ≤
        C*(X:ℝ)^(35/48+3/512:ℝ) := by
  intro E K M W F R J D T A S U V δ hδ
  obtain ⟨C,hC,N,h⟩ := GoldbachType2SignedSparse.signed_even_counts δ hδ
  refine ⟨C,hC,N,?_⟩
  intro X hX
  have hv (n : ℕ) : V n = GoldbachType2VerifiedReduction.distinct33 n := by
    rw [←GoldbachType2SignedSparse.residual33_eq_distinct]
    unfold GoldbachType2SignedSparse.residual33
    simp_rw [GoldbachType2SignedSparse.centralRow_frozen]
    rfl
  constructor
  · exact (h X hX).1
  · simp_rw [hv]
    exact (h X hX).2

end Type2SignedSparse

section Type2ShortPrimePackets

/-! Short-Möbius packet expansion and the unique retained-prime label
for each outer product. -/

open Finset ArithmeticFunction GoldbachTransitionSquare GoldbachType2CentralShortRows
  GoldbachType2CentralDeepBound
open GoldbachType2SignedSparse (centralRow centralRow_frozen)

namespace GoldbachType2ShortPrimePackets

noncomputable section

theorem retained_label_unique {d e p q U : ℕ} (_hd : 0 < d) (he : 0 < e)
    (_hdU : d ≤ U) (heU : e ≤ U) (hp : p.Prime) (hq : q.Prime)
    (hpU : U < p) (hqU : U < q) (hEq : d*p=e*q) : d=e ∧ p=q := by
  have hpq : p=q := by
    by_contra h
    have hdiv : p ∣ e*q := hEq ▸ dvd_mul_left p d
    rcases hp.dvd_mul.mp hdiv with he' | hq'
    · exact (not_le_of_gt (heU.trans_lt hpU)) (Nat.le_of_dvd he he')
    · exact (hp.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp hq).mpr h)) hq'
  subst q
  exact ⟨Nat.eq_of_mul_eq_mul_right hp.pos hEq,rfl⟩

theorem gcd_of_distinct_labels {d e p q U : ℕ} (hd : 0 < d) (he : 0 < e)
    (hdU : d ≤ U) (heU : e ≤ U) (hp : p.Prime) (hq : q.Prime)
    (hpU : U < p) (hqU : U < q) (hpq : p ≠ q) :
    (d*p).gcd (e*q)=d.gcd e := by
  have hpE : p.Coprime e := (hp.coprime_iff_not_dvd).mpr fun h =>
    (not_le_of_gt (heU.trans_lt hpU)) (Nat.le_of_dvd he h)
  have hqD : q.Coprime d := (hq.coprime_iff_not_dvd).mpr fun h =>
    (not_le_of_gt (hdU.trans_lt hqU)) (Nat.le_of_dvd hd h)
  have hPQ := (Nat.coprime_primes hp hq).mpr hpq
  let g := (d*p).gcd (e*q)
  have hgd : g ∣ d*p := Nat.gcd_dvd_left _ _
  have hge : g ∣ e*q := Nat.gcd_dvd_right _ _
  have hpG : p.Coprime g := (hpE.mul_right hPQ).coprime_dvd_right hge
  have hqG : q.Coprime g := (hqD.mul_right hPQ.symm).coprime_dvd_right hgd
  exact Nat.dvd_antisymm
    (Nat.dvd_gcd (hpG.symm.dvd_of_dvd_mul_right hgd) (hqG.symm.dvd_of_dvd_mul_right hge))
    (Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) p)
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) q))

theorem packet_vanish_above (n p : ℕ) (hn : 1 ≤ n) (hA : centralEnd n < p) (t : ℝ) :
    centralRow n p t=0 := by
  rw [centralRow_frozen]
  refine sum_eq_zero fun a ha => ?_
  have hao : a ≤ n/p := Nat.le_of_lt_succ (mem_range.mp ha)
  have hNo : ¬(cutoffB n < a ∧ a ≤ centralEnd n ∧ cutoffU n < p) := by
    intro h
    have ham : a*p ≤ n := (Nat.le_div_iff_mul_le (show 0 < p by omega)).mp hao
    have ha0 : 0 < a := (Nat.zero_le _).trans_lt h.1
    have hpdiv : p ≤ n/a := (Nat.le_div_iff_mul_le ha0).mpr (by simpa only [mul_comm] using ham)
    exact (not_le_of_gt hA) (hpdiv.trans (cofactor_le_centralEnd hn h.1))
  have hNo' : ¬(cutoffB n < a ∧ a ≤ GoldbachType2ActualDiagonal.centralEnd n ∧ cutoffU n < p) := hNo
  simp only [ite_eq_right hNo',zero_mul]

set_option maxHeartbeats 1500000 in
theorem short_packet (n p : ℕ) (hn : 1 ≤ n) (hp : p.Prime)
    (hU : cutoffU n < p) (hA : p ≤ centralEnd n) (t : ℝ) :
    let U := cutoffU n
    let B := cutoffB n
    let A := centralEnd n
    centralRow n p t= -(∑ d ∈ Icc 1 U, (((moebius d:ℤ):ℂ)*((Real.log (p:ℝ)):ℂ))*
      (∑ h ∈ shortInterval n B A (d*p) d, phase ((h:ℝ)*((d*p:ℕ):ℝ)*t))) := by
  classical
  intro U B A
  have hB : 1 ≤ B := (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))
  have hUA : U ≤ A := hU.le.trans hA
  have hAp : p ≤ A := hA
  have hUp : U < p := hU
  let raw (a : ℕ) : ℂ := (if B < a ∧ a ≤ A ∧ U < p then
    ((lowMoebiusWeight U a*Real.log (p:ℝ):ℝ):ℂ) else 0)*phase ((a:ℝ)*(p:ℝ)*t)
  have hf : centralRow n p t= ∑ a ∈ range (n/p+1), raw a := centralRow_frozen n p t
  have hD (a d : ℕ) (hd : d ∈ a.divisors) : d*(a/d)=a := by
    rw [mul_comm,Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]
  have hRow (a : ℕ) (ha : a ∈ Icc 1 (min A (n/p))) : raw a=
      -(∑ d ∈ a.divisors, shortTerm n U B A d (a/d) p t) := by
    have haA := (mem_Icc.mp ha).2.trans (min_le_left ..)
    have haN := (mem_Icc.mp ha).2.trans (min_le_right ..)
    have hmul : a*p ≤ n := (Nat.le_div_iff_mul_le hp.pos).mp haN
    by_cases hba : B < a
    · have hne : a ≠ 1 := by omega
      have hval : vonMangoldt p = Real.log (p:ℝ) := vonMangoldt_apply_prime hp
      simp only [raw,hba,haA,hUp,and_self,ite_true]
      rw [high_eq_neg_low U a hne]
      push_cast
      rw [neg_mul,neg_mul]
      apply congrArg Neg.neg
      rw [sum_mul,sum_mul,sum_filter]
      refine sum_congr rfl fun d hd => ?_
      by_cases hu : d ≤ U
      · simp [shortTerm,hD a d hd,hba,hUp,hAp,hmul,hu,hval]
      · simp [shortTerm,hu]
    · have hf : raw a=0 := by simp [raw,hba]
      rw [hf]
      symm
      rw [neg_eq_zero]
      exact sum_eq_zero fun d hd => by simp [shortTerm,hD a d hd,hba]
  have hR : range (n/p+1)=insert 0 (Icc 1 (n/p)) :=
    GoldbachType2PacketDecomposition.range_eq_zero_Icc _
  have hz : raw 0=0 := by simp [raw]
  have hSub₁ : Icc 1 (min A (n/p)) ⊆ Icc 1 (n/p) :=
    fun a ha => mem_Icc.mpr ⟨(mem_Icc.mp ha).1,(mem_Icc.mp ha).2.trans (min_le_right ..)⟩
  have hSub₂ : Icc 1 (min A (n/p)) ⊆ Icc 1 A :=
    fun a ha => mem_Icc.mpr ⟨(mem_Icc.mp ha).1,(mem_Icc.mp ha).2.trans (min_le_left ..)⟩
  have hExpr : centralRow n p t= -(∑ a ∈ Icc 1 A, ∑ d ∈ a.divisors, shortTerm n U B A d (a/d) p t) := by
    rw [hf,hR,sum_insert (by simp),hz,zero_add]
    calc
      _ = ∑ a ∈ Icc 1 (min A (n/p)), raw a := by
        symm
        refine sum_subset hSub₁ fun a ha hn => ?_
        have hNo : ¬a ≤ A := fun hh => hn (mem_Icc.mpr ⟨(mem_Icc.mp ha).1,le_min hh (mem_Icc.mp ha).2⟩)
        simp [raw,hNo]
      _ = -(∑ a ∈ Icc 1 (min A (n/p)), ∑ d ∈ a.divisors, shortTerm n U B A d (a/d) p t) := by
        rw [←sum_neg_distrib]
        exact sum_congr rfl hRow
      _ = _ := by
        apply congrArg Neg.neg
        refine sum_subset hSub₂ fun a ha hn => ?_
        have hNo : ¬a*p ≤ n := fun h => hn (mem_Icc.mpr ⟨(mem_Icc.mp ha).1,
          le_min (mem_Icc.mp ha).2 ((Nat.le_div_iff_mul_le hp.pos).mpr h)⟩)
        exact sum_eq_zero fun d hd => by simp [shortTerm,hD a d hd,hNo]
  rw [hExpr,finite_divisor_hyperbola A (fun d h => shortTerm n U B A d h p t)]
  apply congrArg Neg.neg
  have hSub : Icc 1 U ⊆ Icc 1 A := fun d hd => mem_Icc.mpr ⟨(mem_Icc.mp hd).1,(mem_Icc.mp hd).2.trans hUA⟩
  calc
    _ = ∑ d ∈ Icc 1 U, ∑ h ∈ Icc 1 (A/d), shortTerm n U B A d h p t := by
      symm
      refine sum_subset hSub fun d hd hn => sum_eq_zero fun h _ => ?_
      have hu : ¬d ≤ U := fun h => hn (mem_Icc.mpr ⟨(mem_Icc.mp hd).1,h⟩)
      simp [shortTerm,hu]
    _ = _ := by
      refine sum_congr rfl fun d hd => ?_
      rw [shortTerm_row n U B A d p (mem_Icc.mp hd).1]
      simp only [ite_eq_left (show d ≤ U ∧ U < p ∧ p ≤ A from ⟨(mem_Icc.mp hd).2,hU,hA⟩),
        vonMangoldt_apply_prime hp]


end
end GoldbachType2ShortPrimePackets
end Type2ShortPrimePackets

section Type2SmallDenominatorRamanujan

open Finset
open B13BilateralVaughanReductionProof

namespace GoldbachType2SmallDenominator

private theorem reciprocal_square_tail (P R : ℕ) (hP : 0 < P) :
    (∑ k ∈ Ioc P R, (1 : ℝ)/(k:ℝ)^2) ≤ 1/(P:ℝ) := by
  have strong (R : ℕ) (hR : P ≤ R) :
      (∑ k ∈ Ioc P R, (1 : ℝ)/(k:ℝ)^2) ≤ 1/(P:ℝ)-1/(R:ℝ) := by
    induction R with
    | zero => omega
    | succ R ih =>
      rcases eq_or_lt_of_le hR with he | hlt
      · subst P
        simp
      · have hr : P ≤ R := by omega
        have hset : Ioc P (R+1) = insert (R+1) (Ioc P R) := by
          ext k
          simp only [mem_Ioc,mem_insert]
          omega
        have hr0 : (0:ℝ) < R := by exact_mod_cast (hP.trans_le hr)
        have hterm : (1:ℝ)/((R:ℝ)+1)^2 ≤ 1/(R:ℝ)-1/((R:ℝ)+1) := by
          have hr1 : (0:ℝ) < (R:ℝ)+1 := by positivity
          rw [div_sub_div _ _ hr0.ne' hr1.ne']
          apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
          ring_nf
          nlinarith
        rw [hset,sum_insert (by simp)]
        push_cast
        linarith [ih hr,hterm]
  by_cases hPR : P ≤ R
  · exact (strong R hPR).trans (sub_le_self _ (by positivity))
  · have e : Ioc P R = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      have h := mem_Ioc.mp hk
      omega
    rw [e,sum_empty]
    positivity

private theorem reciprocal_square_from_one (R : ℕ) :
    (∑ k ∈ Icc 1 R, (1 : ℝ)/(k:ℝ)^2) ≤ 2 := by
  by_cases hR : 1 ≤ R
  · have he : Icc 1 R = insert 1 (Ioc 1 R) := by
      ext k
      simp only [mem_Icc,mem_insert,mem_Ioc]
      omega
    rw [he,sum_insert (by simp)]
    norm_num
    have hh := reciprocal_square_tail 1 R (by decide)
    norm_num at hh
    linarith
  · have he : Icc 1 R = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      have h := mem_Icc.mp hk
      omega
    simp [he]

private theorem divisor_coefficient_tail (P R d : ℕ) (hP : 0<P) (hd : 0<d) :
    (∑ q ∈ (Ioc P R).filter (fun q => d∣q), (d:ℝ)/(q:ℝ)^2) ≤ 2/(P:ℝ) := by
  let S := (Ioc P R).filter (fun q => d∣q)
  let V := S.image (fun q => q/d)
  have he (q : ℕ) (hq : q ∈ S) : q/d*d = q :=
    Nat.div_mul_cancel (mem_filter.mp hq).2
  have hI : Set.InjOn (fun q : ℕ => q/d) (S : Set ℕ) := by
    intro q hq q' hq' hh
    change q ∈ S at hq
    change q' ∈ S at hq'
    change q/d = q'/d at hh
    rw [←he q hq,←he q' hq',hh]
  have hJ (k : ℕ) (hk : k ∈ V) : k ∈ Icc 1 R ∧ P<k*d := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hk
    have h := mem_Ioc.mp (mem_filter.mp hq).1
    have hzero : 0<q := hP.trans h.1
    have hdiv := (mem_filter.mp hq).2
    refine ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hzero hdiv) hd,
      (Nat.div_le_self _ _).trans h.2⟩,?_⟩
    rw [he q hq]
    exact h.1
  have e :
      (∑ q ∈ S, (d:ℝ)/(q:ℝ)^2) =
        (1/(d:ℝ))*∑ k ∈ V, (1:ℝ)/(k:ℝ)^2 := by
    rw [Finset.mul_sum,Finset.sum_image hI]
    apply sum_congr rfl
    intro q hq
    have hh : (q:ℝ) = ((q/d:ℕ):ℝ)*(d:ℝ) := by
      exact_mod_cast (he q hq).symm
    have hq0 : (0:ℝ)<q := by exact_mod_cast hP.trans (mem_Ioc.mp (mem_filter.mp hq).1).1
    have hd0 : (0:ℝ)<d := by exact_mod_cast hd
    have ht : (0:ℝ)<((q/d:ℕ):ℝ) := by
      exact_mod_cast (Nat.div_pos (Nat.le_of_dvd (by exact_mod_cast hq0) (mem_filter.mp hq).2) hd)
    rw [hh]
    field_simp
  rw [e]
  have hd0 : (0:ℝ)<d := by exact_mod_cast hd
  have hP0 : (0:ℝ)<P := by exact_mod_cast hP
  by_cases hPd : d ≤ P
  · have hD : 0<P/d := Nat.div_pos hPd hd
    have hsub : V ⊆ Ioc (P/d) R := by
      intro k hk
      obtain ⟨hh,hkk⟩ := hJ k hk
      exact mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr hkk,(mem_Icc.mp hh).2⟩
    have hbound := (sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity)).trans
      (reciprocal_square_tail (P/d) R hD)
    refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans ?_
    have htarget : P ≤ 2*d*(P/d) := by
      have hk := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (P/d))
      have hle : P/d+1 ≤ 2*(P/d) := by omega
      exact (Nat.le_of_lt hk).trans (by
        calc
          _ ≤ (2*(P/d))*d := Nat.mul_le_mul_right d hle
          _ = _ := by ring)
    have htarget' : (P:ℝ) ≤ 2*(d:ℝ)*((P/d:ℕ):ℝ) := by exact_mod_cast htarget
    have hD0 : (0:ℝ)<((P/d:ℕ):ℝ) := by exact_mod_cast hD
    rw [one_div_mul_one_div]
    exact (div_le_div_iff₀ (by positivity) hP0).mpr (by simpa [mul_assoc] using htarget')
  · have hsub : V ⊆ Icc 1 R := fun k hk => (hJ k hk).1
    have hbound := (sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity)).trans
      (reciprocal_square_from_one R)
    refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans ?_
    have hp : (P:ℝ)≤d := by exact_mod_cast Nat.le_of_lt (Nat.lt_of_not_ge hPd)
    calc
      _ = 2/(d:ℝ) := by ring
      _ ≤ 2/(P:ℝ) := div_le_div_of_nonneg_left (by norm_num) hP0 hp

/-- Summing the absolute Ramanujan coefficients above a cutoff costs one divisor
factor and a reciprocal of the cutoff, uniformly in the upper endpoint. -/
theorem ramanujan_reciprocal_square_tail (n P R : ℕ) (hn : 0<n) (hP : 0<P) :
    (∑ q ∈ Ioc P R, ‖DyadicMixedB4ArcCenters.ramanujan q (n:ℤ)‖/(q:ℝ)^2) ≤
      2*(n.divisors.card:ℝ)/(P:ℝ) := by
  classical
  calc
    _ ≤ ∑ q ∈ Ioc P R, ∑ d ∈ n.divisors, if d∣q then (d:ℝ)/(q:ℝ)^2 else 0 := by
      apply sum_le_sum
      intro q hq
      have hq1 : 1<q := by have hqP := (mem_Ioc.mp hq).1; omega
      letI : NeZero q := ⟨by omega⟩
      obtain h := DyadicMixedB4Ramanujan.norm_ramanujan_le_divisor_sum hq1 n
      rw [Nat.sum_div_divisors (f := fun d : ℕ => if d∣n then (d:ℝ) else 0)] at h
      refine (div_le_div_of_nonneg_right h (sq_nonneg _)).trans ?_
      rw [Finset.sum_div]
      have he :
          (∑ d ∈ q.divisors, (if d∣n then (d:ℝ) else 0)/(q:ℝ)^2) =
            ∑ d ∈ q.divisors.filter (fun d => d∣n), (d:ℝ)/(q:ℝ)^2 := by
        rw [sum_filter]
        apply sum_congr rfl
        intro d _
        by_cases hd : d∣n <;> simp [hd]
      rw [he]
      have eq : q.divisors.filter (fun d => d∣n) = n.divisors.filter (fun d => d∣q) := by
        ext d
        simp [Nat.mem_divisors,show q≠0 by omega,hn.ne',and_comm]
      rw [eq,sum_filter]
    _ = ∑ d ∈ n.divisors, ∑ q ∈ Ioc P R, if d∣q then (d:ℝ)/(q:ℝ)^2 else 0 := sum_comm
    _ ≤ ∑ _ ∈ n.divisors, 2/(P:ℝ) := by
      apply sum_le_sum
      intro d hd
      rw [←sum_filter]
      exact divisor_coefficient_tail P R d hP (Nat.pos_of_mem_divisors hd)
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring


noncomputable def moebiusMultiples (U q : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 U).filter (fun d => q ∣ d), (ArithmeticFunction.moebius d : ℝ)/(d:ℝ)

theorem moebiusMultiples_abs_le (U q : ℕ) (hq : 0<q) :
    |moebiusMultiples U q| ≤ (1+Real.log U)/(q:ℝ) := by
  let S := (Icc 1 U).filter (fun d => q ∣ d)
  let V := S.image (fun d => d/q)
  have he (d : ℕ) (hd : d ∈ S) : d/q*q=d := Nat.div_mul_cancel (mem_filter.mp hd).2
  have hI : Set.InjOn (fun d : ℕ => d/q) (S : Set ℕ) := by
    intro d hd k hk h
    change d/q=k/q at h
    exact (he d hd).symm.trans ((congrArg (fun v => v*q) h).trans (he k hk))
  have hsub : V ⊆ Icc 1 U := by
    intro k hk
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hk
    obtain ⟨hd',hdq⟩ := mem_filter.mp hd
    obtain ⟨hd1,hdU⟩ := mem_Icc.mp hd'
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd1 hdq) hq,
      (Nat.div_le_self _ _).trans hdU⟩
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  calc
    _ ≤ ∑ d ∈ S, (d:ℝ)⁻¹ := by
      unfold moebiusMultiples
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply sum_le_sum
      intro d hd
      have hd0 : (0:ℝ)≤d := by positivity
      have h : |(ArithmeticFunction.moebius d:ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
      rw [abs_div,abs_of_nonneg hd0,←one_div]
      exact div_le_div_of_nonneg_right h hd0
    _ = (∑ k ∈ V, (k:ℝ)⁻¹)/(q:ℝ) := by
      rw [Finset.sum_div,Finset.sum_image hI]
      apply sum_congr rfl
      intro d hd
      have hh : (d:ℝ) = ((d/q:ℕ):ℝ)*(q:ℝ) := by exact_mod_cast (he d hd).symm
      rw [hh,mul_inv_rev,div_eq_mul_inv,mul_comm]
    _ ≤ (1+Real.log U)/(q:ℝ) := by
      apply div_le_div_of_nonneg_right _ hq0.le
      refine (sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity)).trans ?_
      simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
        harmonic_le_one_add_log U

/-- The large-denominator portion of the signed near-centre main has an explicit
power-saving factor from its Ramanujan coefficients. -/
theorem near_center_moebius_weight_tail (n P R U : ℕ) (hn : 0<n) (hP : 0<P) :
    (∑ q ∈ Ioc P R,
      ‖DyadicMixedB4ArcCenters.ramanujan q (n:ℤ)‖*(moebiusMultiples U q)^2) ≤
      (1+Real.log U)^2*(2*(n.divisors.card:ℝ)/(P:ℝ)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ramanujan_reciprocal_square_tail n P R hn hP)
    (sq_nonneg _))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro q hq
  have hq' : 0<q := hP.trans (mem_Ioc.mp hq).1
  calc
    _ ≤ ‖DyadicMixedB4ArcCenters.ramanujan q (n:ℤ)‖*((1+Real.log U)/(q:ℝ))^2 := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (moebiusMultiples_abs_le U q hq') 2
    _ = _ := by rw [div_pow]; ring


/-- Use one complete residue system at the endpoint modulus. The two
representatives of the unit-interval endpoints together form one arc. -/
noncomputable def completeRamanujan (q n : ℕ) : ℂ :=
  if q=1 then 1 else DyadicMixedB4ArcCenters.ramanujan q (n:ℤ)

private theorem completeRamanujan_norm_le (q n : ℕ) (hq : 0<q) :
    ‖completeRamanujan q n‖ ≤ q := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hq) with h | h
  · have he : q=1 := h.symm
    simp [completeRamanujan,he]
  · let _ : NeZero q := ⟨hq.ne'⟩
    unfold completeRamanujan
    rw [ite_eq_right (ne_of_gt h)]
    exact DyadicMixedB4RamanujanError.norm_ramanujan_le_modulus h (n:ℤ)

/-- A uniform reciprocal Möbius estimate up through D suffices for the remaining
small-denominator part of the total Ramanujan-weighted coefficient bound. -/
theorem near_center_weight_cutoff (n D R U : ℕ) (hn : 0<n) (hD : 0<D) (B : ℝ)
    (hB : ∀ q ∈ Icc 1 (min D R), |moebiusMultiples U q| ≤ B/(q:ℝ)) :
    (∑ q ∈ Icc 1 R, ‖completeRamanujan q n‖*(moebiusMultiples U q)^2) ≤
      B^2*(1+Real.log D) + (1+Real.log U)^2*(2*(n.divisors.card:ℝ)/(D:ℝ)) := by
  let S := Icc 1 (min D R)
  let V := Ioc D R
  have hs : Icc 1 R = S ∪ V := by
    ext q
    simp only [S,V,mem_Icc,mem_Ioc,mem_union,le_min_iff]
    omega
  have hd : Disjoint S V := by
    apply Finset.disjoint_left.mpr
    intro q hq hv
    have h := (mem_Icc.mp hq).2.trans (min_le_left D R)
    exact (not_lt_of_ge h) (mem_Ioc.mp hv).1
  have hLow : (∑ q ∈ S, ‖completeRamanujan q n‖*(moebiusMultiples U q)^2) ≤
      B^2*(1+Real.log D) := by
    have hTerm : (∑ q ∈ S, ‖completeRamanujan q n‖*(moebiusMultiples U q)^2) ≤
        B^2*(∑ q ∈ S, (q:ℝ)⁻¹) := by
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro q hq
      have hpos : 0<q := (mem_Icc.mp hq).1
      have hpos' : (0:ℝ)<q := by exact_mod_cast hpos
      calc
        _ ≤ (q:ℝ)*(moebiusMultiples U q)^2 :=
          mul_le_mul_of_nonneg_right (completeRamanujan_norm_le q n hpos) (sq_nonneg _)
        _ ≤ (q:ℝ)*(B/(q:ℝ))^2 := by
          apply mul_le_mul_of_nonneg_left _ hpos'.le
          rw [←sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hB q hq) 2
        _ = _ := by field_simp
    refine hTerm.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    have hsub : S ⊆ Icc 1 D := by
      intro q hq
      exact mem_Icc.mpr ⟨(mem_Icc.mp hq).1,(mem_Icc.mp hq).2.trans (min_le_left D R)⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by positivity)).trans ?_
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
      harmonic_le_one_add_log D
  have hHigh : (∑ q ∈ V, ‖completeRamanujan q n‖*(moebiusMultiples U q)^2) ≤
      (1+Real.log U)^2*(2*(n.divisors.card:ℝ)/(D:ℝ)) := by
    have he : (∑ q ∈ V, ‖completeRamanujan q n‖*(moebiusMultiples U q)^2) =
        ∑ q ∈ V, ‖DyadicMixedB4ArcCenters.ramanujan q (n:ℤ)‖*(moebiusMultiples U q)^2 := by
      apply sum_congr rfl
      intro q hq
      have hLt := (mem_Ioc.mp hq).1
      have hne : q≠1 := by omega
      rw [completeRamanujan,ite_eq_right hne]
    rw [he]
    exact near_center_moebius_weight_tail n D R U hn hD
  rw [hs,sum_union hd]
  exact add_le_add hLow hHigh


end GoldbachType2SmallDenominator
end Type2SmallDenominatorRamanujan

section Type2B33NearCentrePackets

open Finset MeasureTheory ArithmeticFunction GoldbachTransitionSquare
  GoldbachType2CentralDeepBound GoldbachType2CentralShortRows GoldbachType2ShortPrimePackets
  GoldbachType2RationalRowApproximation GoldbachType2SmallDenominator
open scoped Interval

namespace GoldbachType2B33NearCentre

noncomputable section

private theorem fixed_endpoints (n B A d p : ℕ) :
    shortInterval n B A (d*p) d =
      Ico (B/d+1) ((min A (n/p))/d+1) := by
  rw [Finset.Ico_add_one_right_eq_Icc,shortInterval]
  congr 1
  have he : n/(d*p)=(n/p)/d := by rw [Nat.div_div_eq_div_mul,mul_comm]
  rw [he]
  rcases le_total A (n/p) with h|h
  · rw [min_eq_left h,min_eq_left (Nat.div_le_div_right h)]
  · rw [min_eq_right h,min_eq_right (Nat.div_le_div_right h)]

set_option maxHeartbeats 1000000 in
/-- The actual prime packet near a small rational has a numerator-independent
continuous main. The error is explicit and uniform over the numerator. -/
theorem packet_model (n p q a : ℕ) (hn : 1≤n) (hp : p.Prime)
    (hUp : cutoffU n<p) (hpA : p≤centralEnd n) (hq : 0<q) (hqp : q<p)
    (ha : a.Coprime q) (hB : cutoffB n ≤ min (centralEnd n) (n/p))
    {β : ℝ}
    (hβ : ∀ d∈Icc 1 (cutoffU n),
      |((d*p:ℕ):ℝ)*β|≤1/(2*(q:ℝ))) :
    let H : ℂ := intervalIntegral (fun t : ℝ => phase ((p:ℝ)*β*t))
      (cutoffB n:ℝ) ((min (centralEnd n) (n/p):ℕ):ℝ) volume
    ‖GoldbachType2SignedSparse.centralRow n p ((a:ℝ)/(q:ℝ)+β) +
      (moebiusMultiples (cutoffU n) q:ℂ)*(Real.log (p:ℝ):ℂ)*H‖ ≤
      (Real.pi+2)*(cutoffU n:ℝ)*(q:ℝ)*Real.log (p:ℝ) := by
  intro H
  let U := cutoffU n
  let B := cutoffB n
  let A := centralEnd n
  let C := min A (n/p)
  let S := Icc 1 U
  let row₁ (d : ℕ) := GoldbachType2GeometricContinuous.row (B/d+1) (C/d+1)
    (((d*p:ℕ):ℝ)*((a:ℝ)/(q:ℝ)+β))
  let row₂ (d : ℕ) := if q∣d then (d:ℝ)⁻¹ • H else 0
  let w (d : ℕ) := ((moebius d:ℤ):ℂ)*(Real.log (p:ℝ):ℂ)
  have hq₀ : (0:ℝ)<q := by exact_mod_cast hq
  have hq₁ : (1:ℝ)≤q := by exact_mod_cast (show 1≤q from hq)
  have hp₁ : (1:ℝ)≤p := by exact_mod_cast hp.one_lt.le
  have hLog : 0≤Real.log (p:ℝ) := Real.log_nonneg hp₁
  have hcp : p.Coprime q := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq hqp)
  have hcar : q.Coprime (p*a) := hcp.symm.mul_right ha.symm
  have hrow₁ : GoldbachType2SignedSparse.centralRow n p ((a:ℝ)/(q:ℝ)+β) =
      -(∑ d∈S, w d*row₁ d) := by
    have h := short_packet n p hn hp hUp hpA ((a:ℝ)/(q:ℝ)+β)
    dsimp only at h
    rw [h]
    apply congrArg Neg.neg
    apply sum_congr rfl
    intro d hd
    unfold w row₁
    refine congrArg (fun z : ℂ => (((moebius d:ℤ):ℂ)*(Real.log (p:ℝ):ℂ))*z) ?_
    rw [fixed_endpoints]
    unfold GoldbachType2GeometricContinuous.row
    exact sum_congr rfl fun k _ => by rw [mul_assoc]
  have hrow₂ :
      (moebiusMultiples U q:ℂ)*(Real.log (p:ℝ):ℂ)*H = ∑ d∈S, w d*row₂ d := by
    unfold moebiusMultiples
    rw [Complex.ofReal_sum,Finset.sum_mul,Finset.sum_mul,Finset.sum_filter]
    apply sum_congr rfl
    intro d hd
    by_cases hqD : q∣d
    · simp only [row₂, ite_eq_left hqD, div_eq_mul_inv, Complex.ofReal_mul,
        Complex.ofReal_intCast, Complex.ofReal_natCast, w, Complex.real_smul, Complex.ofReal_inv]
      ring
    · simp [row₂,hqD]
  have he (d : ℕ) (hd : d∈S) : ‖row₁ d-row₂ d‖ ≤ (Real.pi+2)*(q:ℝ) := by
    have hd₀ : 0<d := (mem_Icc.mp hd).1
    have hNear := hβ d hd
    by_cases hqD : q∣d
    · have hprod : q∣(d*p)*a := (dvd_mul_of_dvd_left hqD p).trans (dvd_mul_right _ _)
      have hhalf : |((d*p:ℕ):ℝ)*β|≤1/2 :=
        hNear.trans (by
          apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
          linarith)
      have hscale : |(d:ℝ)*((p:ℝ)*β)|≤1/2 := by
        rwa [←mul_assoc,←Nat.cast_mul]
      have hMain := scaled_row_error d B C hd₀ hB hscale
      unfold row₁ row₂
      rw [resonant_row_eq (d*p) a q _ _ hq hprod β,ite_eq_left hqD]
      refine ?_ 
      have heq : ((d*p:ℕ):ℝ)*β=(d:ℝ)*((p:ℝ)*β) := by push_cast; ring
      rw [heq]
      exact hMain.trans (le_mul_of_one_le_right (by positivity) hq₁)
    · have hnd : ¬q∣(d*p)*a := by
        intro h
        have h' : q∣d*(p*a) := by rwa [←Nat.mul_assoc]
        exact hqD (hcar.dvd_of_dvd_mul_right h')
      unfold row₁ row₂
      rw [ite_eq_right hqD,sub_zero]
      exact (nonresonant_row (d*p) a q _ _ hq hnd hNear).trans
        (le_mul_of_one_le_left hq₀.le (by linarith [Real.pi_pos]))
  rw [hrow₁,hrow₂]
  have hS :
      -(∑ d∈S, w d*row₁ d)+(∑ d∈S, w d*row₂ d) =
      -(∑ d∈S, w d*(row₁ d-row₂ d)) := by
    simp_rw [mul_sub,Finset.sum_sub_distrib]
    ring
  rw [hS,norm_neg]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _d∈S, Real.log (p:ℝ)*((Real.pi+2)*(q:ℝ)) := by
      apply sum_le_sum
      intro d hd
      rw [norm_mul]
      have hm : ‖((moebius d:ℤ):ℂ)‖≤1 := by
        rw [Complex.norm_intCast,←Int.cast_abs]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
      have hw : ‖w d‖≤Real.log (p:ℝ) := by
        dsimp only [w]
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hLog]
        exact mul_le_of_le_one_left hLog hm
      exact mul_le_mul hw (he d hd) (norm_nonneg _) hLog
    _ = _ := by
      simp only [S,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
      ring


/-- Replacing a family of packets in its off-diagonal square costs a
linear cross term and the square of the total replacement error. -/
theorem product_replacement {ι : Type*} [DecidableEq ι] (S : Finset ι) (x y : ι → ℂ) :
    ‖(∑ p∈S, ∑ q∈S.erase p, x p*x q) -
      (∑ p∈S, ∑ q∈S.erase p, y p*y q)‖≤
      2*(∑ p∈S, ‖y p‖)*(∑ p∈S, ‖x p-y p‖)+(∑ p∈S, ‖x p-y p‖)^2 := by
  let A (p : ι) := ‖y p‖
  let E (p : ι) := ‖x p-y p‖
  have h (p q : ι) : ‖x p*x q-y p*y q‖ ≤
      A p*E q+E p*A q+E p*E q := by
    have he : x p*x q-y p*y q =
        (y p*(x q-y q)+(x p-y p)*y q)+(x p-y p)*(x q-y q) := by ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le (y p*(x q-y q)) ((x p-y p)*y q)) le_rfl).trans_eq ?_
    simp only [A,E,norm_mul]
  rw [←Finset.sum_sub_distrib]
  simp_rw [←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ p∈S, ∑ q∈S, (A p*E q+E p*A q+E p*E q) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
      refine (norm_sum_le _ _).trans ((sum_le_sum (fun q _ => h p q)).trans ?_)
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by
        intro q _ _
        unfold A E
        positivity)
    _ = _ := by
      simp only [Finset.sum_add_distrib, ←Finset.sum_mul_sum, A,E]
      ring


end
end GoldbachType2B33NearCentre
end Type2B33NearCentrePackets

section Type2OrdinaryMobiusBootstrap

open Finset Filter MeasureTheory ArithmeticFunction
open scoped BigOperators ArithmeticFunction.zeta

namespace GoldbachOrdinaryMobius

noncomputable section

def coeff : ArithmeticFunction ℂ := ArithmeticFunction.moebius
def mangoldt : ArithmeticFunction ℂ := ⟨fun n => ArithmeticFunction.vonMangoldt n, by simp⟩
def centered : ArithmeticFunction ℂ := mangoldt - ζ

def muPrefix (y : ℝ) : ℂ := ∑ n ∈ Finset.Icc 0 ⌊y⌋₊, coeff n

def primeError (X : ℕ) : ℂ := ∑ n ∈ Finset.Ioc 0 X, centered n

def PrimeSaving : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∃ T : ℝ, 1 < T ∧
    ∀ X : ℕ, T ≤ (X : ℝ) → ‖primeError X‖ ≤ C * X * (Real.log X) ^ (-A)

private theorem coeff_abs (n : ℕ) : ‖coeff n‖ ≤ 1 := by
  change ‖(ArithmeticFunction.moebius n:ℂ)‖ ≤ 1
  rw [Complex.norm_intCast,← Int.cast_abs]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n))

private theorem centered_abs (n : ℕ) (hn : 0 < n) :
    ‖centered n‖ ≤ ArithmeticFunction.vonMangoldt n + 1 := by
  change ‖(ArithmeticFunction.vonMangoldt n:ℂ)-(ζ n:ℂ)‖ ≤ _
  rw [ArithmeticFunction.zeta_apply_ne hn.ne']
  exact (norm_sub_le _ _).trans_eq (by
    simp [Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg])

private theorem prefix_nat (n : ℕ) :
    muPrefix (n:ℝ) = ∑ u ∈ Finset.Ioc 0 n, coeff u := by
  rw [muPrefix,Nat.floor_natCast,← Finset.insert_left_Ioc (Nat.zero_le n),
    Finset.sum_insert (by simp),ArithmeticFunction.map_zero,zero_add]

private theorem prefix_trivial {y : ℝ} (hy : 0 ≤ y) : ‖muPrefix y‖ ≤ y := by
  have he : muPrefix y = muPrefix (⌊y⌋₊:ℝ) := by
    simp only [muPrefix,Nat.floor_natCast]
  rw [he,prefix_nat]
  calc
    _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, ‖coeff n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Ioc 0 ⌊y⌋₊, (1 : ℝ) := Finset.sum_le_sum fun n _ => coeff_abs n
    _ = (⌊y⌋₊ : ℝ) := by simp
    _ ≤ y := Nat.floor_le hy

private def logMultiply (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => f n * (Real.log (n : ℝ) : ℂ), by simp⟩

private theorem logMultiply_apply (f : ArithmeticFunction ℂ) (n : ℕ) :
    logMultiply f n = f n * (Real.log (n : ℝ) : ℂ) := rfl

private theorem logMultiply_mul (f g : ArithmeticFunction ℂ) :
    logMultiply (f * g) = logMultiply f * g + f * logMultiply g := by
  ext n
  simp only [logMultiply_apply, add_apply, ArithmeticFunction.mul_apply,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hp₁ : (p.1 : ℝ) ≠ 0 := by exact_mod_cast Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp
  have hp₂ : (p.2 : ℝ) ≠ 0 := by exact_mod_cast Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp
  rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, Nat.cast_mul, Real.log_mul hp₁ hp₂,
    Complex.ofReal_add]
  ring

private theorem logMultiply_one : logMultiply 1 = 0 := by
  ext n
  by_cases hn : n = 1 <;> simp [logMultiply_apply,hn]

private theorem coeff_mul_zeta : coeff * (ζ : ArithmeticFunction ℂ) = 1 :=
  ArithmeticFunction.coe_moebius_mul_coe_zeta

private theorem logMultiply_zeta :
    logMultiply (ζ : ArithmeticFunction ℂ) = mangoldt * ζ := by
  ext n
  by_cases hn : n=0
  · simp [hn]
  · have h := DFunLike.congr_fun ArithmeticFunction.vonMangoldt_mul_zeta n
    rw [ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.log_apply] at h
    rw [logMultiply_apply]
    change ((ζ n:ℕ):ℂ)*(Real.log (n:ℝ):ℂ) =
      (mangoldt * (ζ:ArithmeticFunction ℂ)) n
    rw [ArithmeticFunction.zeta_apply_ne hn,Nat.cast_one,one_mul,ArithmeticFunction.coe_mul_zeta_apply]
    change (Real.log (n:ℝ):ℂ) = ∑ i ∈ n.divisors, (ArithmeticFunction.vonMangoldt i:ℂ)
    exact_mod_cast h.symm

private theorem logMultiply_coeff : logMultiply coeff = -(coeff * mangoldt) := by
  have h : (logMultiply coeff + coeff*mangoldt) * (ζ : ArithmeticFunction ℂ) = 0 := by
    rw [add_mul,mul_assoc,←logMultiply_zeta,←logMultiply_mul,coeff_mul_zeta,logMultiply_one]
  have h' := congrArg (fun x : ArithmeticFunction ℂ => x*coeff) h
  change ((logMultiply coeff + coeff*mangoldt) * (ζ : ArithmeticFunction ℂ))*coeff =
    0*coeff at h'
  rw [mul_assoc,mul_comm (ζ : ArithmeticFunction ℂ) coeff,coeff_mul_zeta,mul_one,zero_mul] at h'
  exact eq_neg_of_add_eq_zero_left h'

/-- Centering removes the principal main term exactly. Its contribution to the
logarithmically weighted Möbius sum is the scalar one. -/
theorem centered_hyperbola (X K : ℕ) (hX : 0 < X) (hKX : K ≤ X) :
    (∑ n ∈ Finset.Ioc 0 X, coeff n * (Real.log (n : ℝ) : ℂ)) =
      -(1 + ((∑ m ∈ Finset.Ioc 0 K, centered m * muPrefix (X/m:ℕ)) +
        ∑ d ∈ Finset.Ioc 0 X, coeff d * (primeError (X/d)-primeError (min K (X/d))))) := by
  let G₀ : ArithmeticFunction ℂ := ⟨fun n => if n ≤ K then centered n else 0, by simp⟩
  let G₁ := centered - G₀
  have hG : coeff * mangoldt = 1 + (G₀ * coeff + coeff * G₁) := by
    calc
      _ = coeff * (ζ + centered) := by rw [centered]; ring
      _ = _ := by dsimp [G₁]; rw [mul_add,coeff_mul_zeta]; ring
  have hslice (n : ℕ) : (Finset.Ioc 0 n).filter (fun u => u ≤ K) = Finset.Ioc 0 (min K n) := by
    ext u
    simp only [Finset.mem_filter,Finset.mem_Ioc,le_min_iff]
    tauto
  have hprefix₀ (n : ℕ) :
      (∑ u ∈ Finset.Ioc 0 n, G₀ u) = primeError (min K n) := by
    change (∑ u ∈ Finset.Ioc 0 n, if u ≤ K then centered u else 0) = _
    rw [←Finset.sum_filter,hslice]
    rfl
  have hprefix₁ (n : ℕ) :
      (∑ u ∈ Finset.Ioc 0 n, G₁ u) = primeError n-primeError (min K n) := by
    simp only [G₁,sub_apply,Finset.sum_sub_distrib,hprefix₀,primeError]
  have hsm : (∑ n ∈ Finset.Ioc 0 X, (G₀*coeff) n) =
      ∑ m ∈ Finset.Ioc 0 K, centered m * muPrefix (X/m:ℕ) := by
    rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
    simp only [←prefix_nat]
    change (∑ m ∈ Finset.Ioc 0 X, (if m ≤ K then centered m else 0)*muPrefix (X/m:ℕ)) = _
    simp_rw [ite_mul,zero_mul]
    rw [←Finset.sum_filter,hslice,min_eq_left hKX]
  have hlg : (∑ n ∈ Finset.Ioc 0 X, (coeff*G₁) n) =
       ∑ d ∈ Finset.Ioc 0 X, coeff d * (primeError (X/d)-primeError (min K (X/d))) := by
    rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
    simp only [hprefix₁]
  have hOne : (∑ n ∈ Finset.Ioc 0 X, (1 : ArithmeticFunction ℂ) n) = 1 := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro n _ hn
      simp [hn]
    · intro h
      exact False.elim (h (Finset.mem_Ioc.mpr ⟨Nat.zero_lt_one,hX⟩))
  calc
    _ = ∑ n ∈ Finset.Ioc 0 X, logMultiply coeff n := by simp only [logMultiply_apply]
    _ = -(∑ n ∈ Finset.Ioc 0 X, (coeff*mangoldt) n) := by
      simp [logMultiply_coeff,Finset.sum_neg_distrib]
    _ = _ := by
      rw [hG]
      simp only [add_apply,Finset.sum_add_distrib,hOne,hsm,hlg]

-- Adapted from the accepted ShortAPMobiusBootstrap finite Abel argument.
private theorem mangoldt_reciprocal (K : ℕ) (hK : 0 < K) :
    (∑ m ∈ Finset.Ioc 0 K, ArithmeticFunction.vonMangoldt m / (m : ℝ)) ≤
      Real.log K + (Real.log 4 + 4) := by
  let Mang := ArithmeticFunction.vonMangoldt
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hconv : (∑ m ∈ Finset.Ioc 0 K, Mang m * (K / m : ℕ)) =
      ∑ n ∈ Finset.Ioc 0 K, Real.log (n : ℝ) := by
    calc
      _ = ∑ m ∈ Finset.Ioc 0 K, Mang m * ∑ u ∈ Finset.Ioc 0 (K / m), (ζ u : ℝ) := by
        apply Finset.sum_congr rfl
        intro m _
        congr 1
        calc
          _ = ∑ _u ∈ Finset.Ioc 0 (K / m), (1 : ℝ) := by simp
          _ = _ := by
            apply Finset.sum_congr rfl
            intro u hu
            simp [ArithmeticFunction.zeta_apply_ne ((Finset.mem_Ioc.mp hu).1.ne')]
      _ = ∑ n ∈ Finset.Ioc 0 K, (Mang * (ζ : ArithmeticFunction ℝ)) n := by
        rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
        simp
      _ = _ := by simp [Mang, ArithmeticFunction.log_apply]
  have hpsi : (∑ m ∈ Finset.Ioc 0 K, Mang m) ≤ (Real.log 4 + 4) * K := by
    simpa [Mang, Chebyshev.psi] using Chebyshev.psi_le_const_mul_self hKr.le
  have hlogs : (∑ n ∈ Finset.Ioc 0 K, Real.log (n : ℝ)) ≤ (K : ℝ) * Real.log K := by
    calc
      _ ≤ ∑ _n ∈ Finset.Ioc 0 K, Real.log (K : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        rcases Finset.mem_Ioc.mp hn with ⟨hn, hnK⟩
        exact Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hnK)
      _ = _ := by simp
  apply le_of_mul_le_mul_left _ hKr
  calc
    _ = ∑ m ∈ Finset.Ioc 0 K, Mang m * ((K : ℝ) / (m : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      change (K : ℝ) * (Mang m / (m : ℝ)) = Mang m * ((K : ℝ) / (m : ℝ))
      ring
    _ ≤ ∑ m ∈ Finset.Ioc 0 K, Mang m * (((K / m : ℕ) : ℝ) + 1) := by
      apply Finset.sum_le_sum
      intro m _
      apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
      have h := Nat.lt_floor_add_one ((K : ℝ) / (m : ℝ))
      rw [Nat.floor_div_eq_div] at h
      exact h.le
    _ = (∑ n ∈ Finset.Ioc 0 K, Real.log (n : ℝ)) + ∑ m ∈ Finset.Ioc 0 K, Mang m := by
      simp only [mul_add, Finset.sum_add_distrib, hconv, mul_one]
    _ ≤ (K : ℝ) * Real.log K + (Real.log 4 + 4) * K := add_le_add hlogs hpsi
    _ = _ := by ring

private theorem log_abel_bound
    (X : ℕ) {a U : ℝ} (ha : 1 ≤ a) (haX : a ≤ X) (hU : 0 ≤ U)
    (hprefix : ∀ y ∈ Set.Icc a (X : ℝ), ‖muPrefix y‖ ≤ U * y) :
    ‖muPrefix (X : ℝ)‖ * Real.log X ≤
      ‖∑ n ∈ Finset.Ioc 0 X, coeff n * (Real.log (n : ℝ) : ℂ)‖ +
        a + U * X := by
  let f (y : ℝ) : ℂ := Real.log y
  let g (y : ℝ) : ℂ := (y⁻¹ : ℝ) * muPrefix y
  have hX : (1 : ℝ) ≤ X := ha.trans haX
  have hd (y : ℝ) (hy : y ∈ Set.Icc 1 (X : ℝ)) :
      HasDerivAt f (y⁻¹ : ℝ) y :=
    (Real.hasDerivAt_log (by linarith [hy.1])).ofReal_comp
  have hd₁ (y : ℝ) (hy : y ∈ Set.Icc 1 (X : ℝ)) : deriv f y = (y⁻¹ : ℝ) :=
    (hd y hy).deriv
  have hc : ContinuousOn (deriv f) (Set.Icc 1 (X : ℝ)) := by
    refine (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_id.inv₀ (fun y hy => show y ≠ 0 by linarith [hy.1]))).congr hd₁
  have hfint : IntegrableOn (deriv f) (Set.Icc 1 (X : ℝ)) volume :=
    hc.integrableOn_compact isCompact_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul (coeff) zero_le_one hX
    (fun y hy => (hd y hy).differentiableAt) hfint
  have hchange : (∫ y in Set.Ioc 1 (X : ℝ), deriv f y * muPrefix y) =
      ∫ y in Set.Ioc 1 (X : ℝ), g y :=
    setIntegral_congr_fun measurableSet_Ioc (fun y hy => by rw [hd₁ y (Set.Ioc_subset_Icc_self hy)])
  have hgi : IntegrableOn g (Set.Ioc 1 (X : ℝ)) volume := by
    have hi := (integrableOn_mul_sum_Icc (m := 0) (coeff) zero_le_one hfint).mono_set
      (Set.Ioc_subset_Icc_self : Set.Ioc 1 (X : ℝ) ⊆ Set.Icc 1 (X : ℝ))
    refine hi.congr_fun (fun y hy => ?_) measurableSet_Ioc
    change deriv f y * muPrefix y = g y
    rw [hd₁ y (Set.Ioc_subset_Icc_self hy)]
  have hgsplit : (∫ y in Set.Ioc 1 (X : ℝ), g y) =
      (∫ y in Set.Ioc 1 a, g y) + ∫ y in Set.Ioc a (X : ℝ), g y := by
    have h₁ : IntervalIntegrable g volume 1 a :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).2
        (hgi.mono_set (Set.Ioc_subset_Ioc_right haX))
    have h₂ : IntervalIntegrable g volume a (X : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le haX).2
        (hgi.mono_set (Set.Ioc_subset_Ioc_left ha))
    rw [← intervalIntegral.integral_of_le ha, ← intervalIntegral.integral_of_le haX,
      intervalIntegral.integral_add_adjacent_intervals h₁ h₂, intervalIntegral.integral_of_le hX]
  have hlow : ‖∫ y in Set.Ioc 1 a, g y‖ ≤ a := by
    have h := norm_setIntegral_le_of_norm_le_const
      (show volume (Set.Ioc (1 : ℝ) a) < ⊤ from measure_Ioc_lt_top)
      (f := g) (C := 1) (fun y hy => by
        have hy₀ : 0 < y := zero_lt_one.trans hy.1
        dsimp only [g]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy₀)]
        exact (mul_le_mul_of_nonneg_left (prefix_trivial hy₀.le)
          (inv_nonneg.mpr hy₀.le)).trans_eq (inv_mul_cancel₀ hy₀.ne'))
    rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr ha), one_mul] at h
    linarith
  have hhigh : ‖∫ y in Set.Ioc a (X : ℝ), g y‖ ≤ U * X := by
    have h := norm_setIntegral_le_of_norm_le_const
      (show volume (Set.Ioc a (X : ℝ)) < ⊤ from measure_Ioc_lt_top)
      (f := g) (C := U) (fun y hy => by
        have hy₀ : 0 < y := zero_lt_one.trans (ha.trans_lt hy.1)
        dsimp only [g]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy₀)]
        exact (mul_le_mul_of_nonneg_left (hprefix y (Set.Ioc_subset_Icc_self hy))
          (inv_nonneg.mpr hy₀.le)).trans_eq (by field_simp))
    rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr haX)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hU)
  have he : (Real.log (X : ℝ) : ℂ) * muPrefix (X : ℝ) =
      (∑ n ∈ Finset.Ioc 0 X, coeff n * (Real.log (n : ℝ) : ℂ)) +
        ∫ y in Set.Ioc 1 (X : ℝ), g y := by
    have h1 : Finset.Ioc 1 X ⊆ Finset.Ioc 0 X := Finset.Ioc_subset_Ioc_left (by norm_num)
    have hs : (∑ n ∈ Finset.Ioc 1 X, f n * coeff n) =
        ∑ n ∈ Finset.Ioc 0 X, coeff n * (Real.log (n : ℝ) : ℂ) := by
      simp only [f, mul_comm]
      refine Finset.sum_subset h1 fun n hn hn' => ?_
      have : n = 1 := by
        simp only [Finset.mem_Ioc] at hn hn'
        omega
      simp [this]
    have habel' : (∑ n ∈ Finset.Ioc 1 X, f n * coeff n) =
        (Real.log (X : ℝ) : ℂ) * muPrefix (X : ℝ) -
         ∫ y in Set.Ioc 1 (X : ℝ), deriv f y * muPrefix y := by
      simpa [f, muPrefix, mul_comm] using habel
    rw [← hs, habel', hchange, sub_add_cancel]
  have hf : ‖(Real.log (X : ℝ) : ℂ)‖ = Real.log X := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hX)]
  rw [← hf, ← norm_mul, mul_comm, he, hgsplit]
  calc
    _ ≤ ‖∑ n ∈ Finset.Ioc 0 X, coeff n * (Real.log (n : ℝ) : ℂ)‖ +
        (‖∫ y in Set.Ioc 1 a, g y‖ + ‖∫ y in Set.Ioc a (X : ℝ), g y‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ _ := by linarith

private theorem harmonic_prefix (X : ℕ) :
    (∑ d ∈ Finset.Ioc 0 X, (d:ℝ)⁻¹) ≤ 1+Real.log X := by
  have he : Finset.Ioc 0 X = Finset.Icc 1 X := by
    ext d
    simp only [Finset.mem_Ioc,Finset.mem_Icc,Nat.succ_le_iff]
  rw [he]
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
    harmonic_le_one_add_log X

private theorem weighted_bound (X K : ℕ) (hX : 0<X) (hK : 0<K) (hKX : K≤X)
    {U ε : ℝ} (hU : 0≤U) (hε : 0≤ε)
    (hμ : ∀ m ∈ Finset.Ioc 0 K, ‖muPrefix ((X / m : ℕ) : ℝ)‖ ≤ U*(X/m:ℕ))
    (hΛ : ∀ y : ℕ, K≤y → y≤X → ‖primeError y‖ ≤ ε*y) :
    ‖∑ n ∈ Finset.Ioc 0 X, coeff n*(Real.log (n:ℝ):ℂ)‖ ≤
      1+U*X*(2*Real.log K+(Real.log 4+5))+2*ε*X*(1+Real.log X) := by
  let sm := ∑ m ∈ Finset.Ioc 0 K, centered m*muPrefix (X/m:ℕ)
  let lg := ∑ d ∈ Finset.Ioc 0 X, coeff d*(primeError (X/d)-primeError (min K (X/d)))
  have hFloor (d : ℕ) : ((X / d : ℕ):ℝ) ≤ (X:ℝ)/(d:ℝ) := by
    rw [←Nat.floor_div_eq_div (K:=ℝ)]
    exact Nat.floor_le (by positivity)
  have hs : ‖sm‖ ≤ U*X*(2*Real.log K+(Real.log 4+5)) := by
    calc
      _ ≤ ∑ m ∈ Finset.Ioc 0 K, ‖centered m*muPrefix (X/m:ℕ)‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.Ioc 0 K, (U*X)*
          (ArithmeticFunction.vonMangoldt m/(m:ℝ)+(m:ℝ)⁻¹) := by
        apply Finset.sum_le_sum
        intro m hm
        have hm₀ := (Finset.mem_Ioc.mp hm).1
        have hv := ArithmeticFunction.vonMangoldt_nonneg (n:=m)
        rw [norm_mul]
        calc
          _ ≤ (ArithmeticFunction.vonMangoldt m+1)*(U*((X/m:ℕ):ℝ)) :=
            mul_le_mul (centered_abs m hm₀) (hμ m hm) (norm_nonneg _) (by positivity)
          _ ≤ (ArithmeticFunction.vonMangoldt m+1)*(U*((X:ℝ)/(m:ℝ))) := by
            gcongr
            exact hFloor m
          _ = _ := by rw [div_eq_mul_inv,div_eq_mul_inv]; ring
      _ ≤ _ := by
        rw [←Finset.mul_sum,Finset.sum_add_distrib]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [mangoldt_reciprocal K hK, harmonic_prefix K]
  have hl : ‖lg‖ ≤ 2*ε*X*(1+Real.log X) := by
    calc
      _ ≤ ∑ d ∈ Finset.Ioc 0 X,
          ‖coeff d*(primeError (X/d)-primeError (min K (X/d)))‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ Finset.Ioc 0 X, (2*ε*(X:ℝ))*(d:ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro d _
        let y := X/d
        have hyX : y≤X := Nat.div_le_self _ _
        change ‖coeff d*(primeError y-primeError (min K y))‖ ≤ _
        rcases le_total y K with h | h
        · rw [min_eq_right h,sub_self,mul_zero,norm_zero]
          positivity
        · rw [min_eq_left h,norm_mul]
          have hyK : (K:ℝ)≤y := by exact_mod_cast h
          have hΔ := (norm_sub_le (primeError y) (primeError K)).trans
            (add_le_add (hΛ y h hyX) (hΛ K le_rfl hKX))
          calc
            _ ≤ ‖primeError y-primeError K‖ :=
              mul_le_of_le_one_left (norm_nonneg _) (coeff_abs d)
            _ ≤ 2*ε*y := hΔ.trans (by nlinarith [mul_le_mul_of_nonneg_left hyK hε])
            _ ≤ (2*ε)*((X:ℝ)/(d:ℝ)) :=
              mul_le_mul_of_nonneg_left (hFloor d) (by positivity)
            _ = _ := by rw [div_eq_mul_inv]; ring
      _ ≤ _ := by
        rw [←Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (harmonic_prefix X) (by positivity)
  rw [centered_hyperbola X K hX hKX,norm_neg]
  change ‖(1:ℂ)+(sm+lg)‖ ≤ _
  exact (norm_add_le _ _).trans (by
    rw [norm_one]
    linarith only [(norm_add_le sm lg),hs,hl])

def PrefixSaving (s : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ‖muPrefix (X:ℝ)‖ ≤ C*X/(Real.log X)^s

set_option maxHeartbeats 1200000 in
private theorem bootstrap {s : ℝ} (hs : 0 ≤ s) (hPrime : PrimeSaving) (ih : PrefixSaving s) :
    PrefixSaving (s + 1 / 2) := by
  obtain ⟨C₁, hC₁, h₁⟩ := ih
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp h₁
  obtain ⟨C₂, hC₂, T₂, hT₂, hSW⟩ :=
    hPrime (2 * (s + 2)) (by positivity)
  let A := C₁ * (4 : ℝ) ^ s
  let H := 2 + 2 * Real.log 2 + (Real.log 4 + 5)
  refine ⟨A * H + 4 * C₂ + (2 + A), by dsimp [A, H]; positivity, ?_⟩
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hYt := Real.tendsto_exp_atTop.comp (Real.tendsto_sqrt_atTop.comp hlog)
  have hat := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hsmallR : ∀ᶠ x : ℝ in atTop, ‖Real.log x ^ s‖ ≤ 1 * ‖x ^ (1 / 2 : ℝ)‖ :=
    (isLittleO_log_rpow_rpow_atTop s
      (by norm_num : 0 < (1 / 2 : ℝ))).bound (by norm_num : (0 : ℝ) < 1)
  have hsmall := tendsto_natCast_atTop_atTop.eventually hsmallR
  filter_upwards [hlog.eventually (eventually_ge_atTop (16 : ℝ)),
    hYt.eventually (eventually_ge_atTop (max 2 T₂)),
    hat.eventually (eventually_ge_atTop (max 2 ((T₁ : ℝ) + 1))),
    hsmall, eventually_ge_atTop (1 : ℕ)] with X hlogX hY ha hsmall hX
  let L := Real.log (X : ℝ)
  let R := Real.sqrt L
  let Y := Real.exp R
  let K := ⌈Y⌉₊
  let a := Real.sqrt (X : ℝ)
  let P := L ^ s
  let U := A / P
  let ε := C₂ / (P * L^2)
  change 16 ≤ L at hlogX
  change max 2 T₂ ≤ Y at hY
  change max 2 ((T₁ : ℝ) + 1) ≤ a at ha
  have hX₀ : (0 : ℝ) < X := by exact_mod_cast hX
  have ha₀ : 0 < a := Real.sqrt_pos.mpr hX₀
  have haX : a ≤ (X : ℝ) := by
    apply (Real.sqrt_le_left hX₀.le).2
    have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
    nlinarith [mul_nonneg hX₀.le (sub_nonneg.mpr hx)]
  have ha2 : 2 ≤ a := (le_max_left _ _).trans ha
  have hL : 0 < L := by linarith
  have hR₀ : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = L := Real.sq_sqrt hL.le
  have hR4 : 4 ≤ R := by
    apply Real.le_sqrt_of_sq_le
    linarith
  have hR : 1 ≤ R := by linarith
  have hP : 0 < P := Real.rpow_pos_of_pos hL _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hY2 : 2 ≤ Y := (le_max_left _ _).trans hY
  have hYK : Y ≤ K := Nat.le_ceil _
  have hK' : (K : ℝ) ≤ Y + 1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ Y)).le
  have hKr : (0 : ℝ) < K := by linarith
  have hK : 0 < K := by exact_mod_cast hKr
  have hLa : Real.log a = L / 2 := Real.log_sqrt hX₀.le
  have hKa : (K : ℝ) ≤ a := calc
    _ ≤ Y + 1 := hK'
    _ ≤ Y * Y := by nlinarith [mul_nonneg (by linarith : 0 ≤ Y) (sub_nonneg.mpr hY2)]
    _ = Real.exp (2 * R) := by dsimp [Y]; rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (Real.log a) := by
      rw [hLa, Real.exp_le_exp]
      nlinarith [mul_nonneg hR₀ (sub_nonneg.mpr hR4)]
    _ = a := Real.exp_log ha₀
  have hKX : K ≤ X := by exact_mod_cast hKa.trans haX
  have hprefix (y : ℝ) (hy : a ≤ y) : ‖muPrefix y‖ ≤ U * y := by
    let n := ⌊y⌋₊
    have hy₀ : 0 < y := ha₀.trans_le hy
    have hfloor : (n : ℝ) ≤ y := Nat.floor_le hy₀.le
    have hn' : y < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hn₂ : a / 2 ≤ (n : ℝ) := by
      linarith
    have hn₀ : (0 : ℝ) < n := by linarith
    have hnT : T₁ ≤ n := by
      have hT : (T₁ : ℝ) ≤ n := by linarith [(le_max_right 2 ((T₁ : ℝ) + 1)).trans ha]
      exact_mod_cast hT
    have hnL : L / 4 ≤ Real.log (n : ℝ) := calc
      _ ≤ Real.log (a / 2) := by
        rw [Real.log_div ha₀.ne' (by norm_num), hLa]
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      _ ≤ _ := Real.log_le_log (by positivity) hn₂
    have hL4 : 0 < L / 4 := by positivity
    have hnorm := hT₁ n hnT
    have he : muPrefix y = muPrefix (n : ℝ) := by
      unfold muPrefix
      rw [Nat.floor_natCast]
    rw [he]
    calc
      _ ≤ C₁ * n / (Real.log (n : ℝ)) ^ s := hnorm
      _ ≤ C₁ * y / (L / 4) ^ s :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hfloor hC₁.le)
          (Real.rpow_pos_of_pos hL4 _) (Real.rpow_le_rpow hL4.le hnL hs)
      _ = U * y := by
        dsimp [U, A, P]
        rw [Real.div_rpow hL.le (by norm_num : (0 : ℝ) ≤ 4)]
        field_simp
  have hμ (m : ℕ) (hm : m ∈ Finset.Ioc 0 K) :
      ‖muPrefix ((X / m : ℕ) : ℝ)‖ ≤ U * ((X / m : ℕ) : ℝ) := by
    obtain ⟨hm₀, hmK⟩ := Finset.mem_Ioc.mp hm
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm₀
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    -- Leave one unit of room before flooring the quotient.
    have hma' : (m : ℝ) + 1 ≤ a := by
      -- Extra room follows by keeping one step in the exponential comparison.
      have hY' : (K : ℝ) + 1 ≤ Y * Y := by
        nlinarith [mul_nonneg (by linarith : 0 ≤ Y + 1) (sub_nonneg.mpr hY2)]
      have hYa : Y * Y ≤ a := by
        calc
          _ = Real.exp (2 * R) := by dsimp [Y]; rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (Real.log a) := by
            rw [hLa, Real.exp_le_exp]
            nlinarith [mul_nonneg hR₀ (sub_nonneg.mpr hR4)]
          _ = a := Real.exp_log ha₀
      have hm' : (m : ℝ) ≤ K := by exact_mod_cast hmK
      linarith
    apply hprefix
    have hquo : a + 1 ≤ (X : ℝ) / (m : ℝ) := by
      apply (le_div_iff₀ hmr).2
      have hh := mul_nonneg (show 0 ≤ a - (m : ℝ) - 1 by linarith)
        (show 0 ≤ a + 1 by positivity)
      nlinarith [show a ^ 2 = (X : ℝ) from Real.sq_sqrt hX₀.le]
    linarith [Nat.lt_floor_add_one ((X : ℝ) / (m : ℝ))]
  have hΛ (y : ℕ) (hyK : K ≤ y) (_ : y ≤ X) :
      ‖primeError y‖ ≤ ε * y := by
    have hy : Y ≤ (y : ℝ) := hYK.trans (by exact_mod_cast hyK)
    have hyL : R ≤ Real.log (y : ℝ) := by
      simpa [Y] using Real.log_le_log (Real.exp_pos R) hy
    have hpow : (Real.log (y : ℝ)) ^ (-(2 * (s + 2))) ≤ (P * L^2)⁻¹ := by
      refine (Real.rpow_le_rpow_of_nonpos (by linarith : 0 < R) hyL (by linarith)).trans_eq ?_
      dsimp [R, P]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL.le,
        show (1 / 2 : ℝ) * -(2 * (s + 2)) = -(s + 2) by ring,
        Real.rpow_neg hL.le, Real.rpow_add hL, Real.rpow_two]
    calc
      _ ≤ C₂ * y * (Real.log (y : ℝ)) ^ (-(2 * (s + 2))) :=
        hSW y ((le_max_right _ _).trans (hY.trans hy))
      _ ≤ C₂ * y * (P * L^2)⁻¹ := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by dsimp [ε]; rw [div_eq_mul_inv]; ring
  have hlogK : 2 * Real.log K + (Real.log 4 + 5) ≤ H * R := calc
    _ ≤ 2 * Real.log (2 * Y) + (Real.log 4 + 5) := by
      linarith only [Real.log_le_log hKr (by linarith : (K:ℝ) ≤ 2*Y)]
    _ = 2 * R + (2 * Real.log 2 + (Real.log 4 + 5)) := by
      dsimp [Y]; rw [Real.log_mul (by norm_num) (Real.exp_pos R).ne', Real.log_exp]; ring
    _ ≤ _ := by
      dsimp [H]
      nlinarith [mul_nonneg (by positivity : 0 ≤ 2*Real.log 2 + (Real.log 4 + 5))
        (sub_nonneg.mpr hR)]
  have hW := weighted_bound X K (show 0 < X from hX) hK hKX hU hε hμ hΛ
  have habel := log_abel_bound X (by linarith) haX hU
    (fun y hy => hprefix y hy.1)
  have hscale : a ≤ (X : ℝ) / P := by
    change ‖(Real.log (X : ℝ)) ^ s‖ ≤ 1 * ‖(X : ℝ) ^ (1 / 2 : ℝ)‖ at hsmall
    rw [Real.norm_of_nonneg hP.le, one_mul, ← Real.sqrt_eq_rpow,
      Real.norm_of_nonneg ha₀.le] at hsmall
    apply (le_div_iff₀ hP).2
    exact (mul_le_mul_of_nonneg_left hsmall ha₀.le).trans_eq
      (by rw [← pow_two, Real.sq_sqrt hX₀.le])
  have hbigΛ : 2 * ε * X * (1 + L) ≤ 4 * C₂ * X / P * R := calc
    _ ≤ 2 * ε * X * (2 * L^2) := by
      gcongr
      nlinarith [mul_nonneg hL.le (show 0 ≤ L - 1 by linarith)]
    _ = 4 * C₂ * X / P := by dsimp [ε]; field_simp; norm_num
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hR
  have hsum : ‖muPrefix (X : ℝ)‖ * L ≤
      (A * H + 4 * C₂ + (2 + A)) * X / P * R := by
    have h₀ : U * (X : ℝ) * (2 * Real.log K + (Real.log 4 + 5)) ≤ (A * H) * X / P * R :=
      (mul_le_mul_of_nonneg_left hlogK (show 0 ≤ U * (X : ℝ) by positivity)).trans_eq
        (by dsimp [U]; ring)
    have h₁ : 1 + a + U * (X : ℝ) ≤ ((2 + A) * X / P) * R := by
      have hOne : 1 ≤ (X:ℝ)/P := (by linarith : 1≤a).trans hscale
      calc
        _ ≤ (X : ℝ) / P + (X : ℝ) / P + U * X := add_le_add (add_le_add hOne hscale) le_rfl
        _ = (2 + A) * X / P := by dsimp [U]; ring
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hR
    calc
      _ ≤ _ := habel
      _ ≤ U * X * (2 * Real.log K + (Real.log 4 + 5)) +
          2 * ε * X * (1 + L) + (1+a+U*X) := by
        linarith only [hW]
      _ ≤ ((A * H) * X / P * R + 4 * C₂ * X / P * R) +
          ((2 + A) * X / P * R) := add_le_add (add_le_add h₀ hbigΛ) h₁
      _ = _ := by ring
  have hdenom : L ^ (s + 1 / 2) = P * R := by rw [Real.rpow_add hL, ← Real.sqrt_eq_rpow]
  rw [show Real.log (X : ℝ) = L from rfl, hdenom]
  apply (le_div_iff₀ (by positivity : 0 < P * R)).2
  have hRpos : 0 < R := by linarith
  apply le_of_mul_le_mul_right _ hRpos
  calc
    _ = (‖muPrefix (X : ℝ)‖ * L) * P := by
      rw [← hR2]; ring
    _ ≤ ((A * H + 4 * C₂ + (2 + A)) * X / P * R) * P :=
      mul_le_mul_of_nonneg_right hsum hP.le
    _ = _ := by field_simp


private theorem half_integer_saving (hPrime : PrimeSaving) (r : ℕ) :
    PrefixSaving ((r : ℝ) / 2) := by
  induction r with
  | zero =>
      refine ⟨1,zero_lt_one,Filter.Eventually.of_forall ?_⟩
      intro X
      simpa using prefix_trivial (Nat.cast_nonneg X)
  | succ r ih =>
      rw [Nat.cast_succ,add_div]
      exact bootstrap (by positivity) hPrime ih

/-- Quantitative principal prime cancellation gives arbitrary logarithmic
saving for the ordinary summatory Möbius function. -/
theorem prefix_arbitrary_log_saving (hPrime : PrimeSaving) (s : ℝ) :
    PrefixSaving s := by
  obtain ⟨r,hr⟩ := exists_nat_ge (2*s)
  have hr' : s ≤ (r:ℝ)/2 := by linarith
  obtain ⟨C,hC,h⟩ := half_integer_saving hPrime r
  refine ⟨C,hC,?_⟩
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h,hlog.eventually (eventually_ge_atTop (1:ℝ))] with X hX hL
  exact hX.trans (div_le_div_of_nonneg_left (by positivity)
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _) (Real.rpow_le_rpow_of_exponent_le hL hr'))

end


end GoldbachOrdinaryMobius
end Type2OrdinaryMobiusBootstrap

section Type2OrdinaryMobiusReciprocal

open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction.zeta

namespace GoldbachOrdinaryMobius

noncomputable section

def muReciprocal (X : ℕ) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 X, coeff n/(n:ℂ)

private theorem norm_coeff (n : ℕ) : ‖coeff n‖ ≤ 1 := by
  change ‖(ArithmeticFunction.moebius n:ℂ)‖≤1
  rw [Complex.norm_intCast,←Int.cast_abs]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n))

private theorem nat_prefix (n : ℕ) :
    muPrefix (n:ℝ) = ∑ u ∈ Finset.Ioc 0 n, coeff u := by
  unfold muPrefix
  rw [Nat.floor_natCast,←Finset.insert_left_Ioc (Nat.zero_le n),Finset.sum_insert (by simp),
    ArithmeticFunction.map_zero,zero_add]

private theorem interval_prefix (D N : ℕ) (hDN : D≤N) :
    (∑ n ∈ Finset.Ioc D N, coeff n) = muPrefix (N:ℝ)-muPrefix (D:ℝ) := by
  rw [nat_prefix,nat_prefix,←Finset.sum_Ioc_consecutive coeff (Nat.zero_le D) hDN]
  ring

private theorem zeta_sum (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (ζ : ArithmeticFunction ℂ) n) = (N:ℂ) := by
  calc
    _ = ∑ _ ∈ Ioc 0 N, (1:ℂ) := by
      apply sum_congr rfl
      intro n hn
      change ((ζ n:ℕ):ℂ)=1
      rw [ArithmeticFunction.zeta_apply_ne ((mem_Ioc.mp hn).1.ne'),Nat.cast_one]
    _ = _ := by simp

private theorem total_floor (N : ℕ) (hN : 0<N) :
    (∑ n ∈ Ioc 0 N, coeff n*((N/n:ℕ):ℂ)) = 1 := by
  simp_rw [←zeta_sum]
  rw [←ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  change (∑ n ∈ Ioc 0 N, ((ArithmeticFunction.moebius : ArithmeticFunction ℂ)*
    (ζ : ArithmeticFunction ℂ)) n) = 1
  rw [ArithmeticFunction.coe_moebius_mul_coe_zeta,Finset.sum_eq_single 1]
  · simp
  · intro n _ hn
    simp [hn]
  · intro h
    exact False.elim (h (mem_Ioc.mpr ⟨by decide,hN⟩))

private theorem tail_floor (N D : ℕ) (_hDN : D≤N) :
    (∑ n ∈ Ioc D N, coeff n*((N/n:ℕ):ℂ)) =
      ∑ k ∈ Ioc 0 (N/(D+1)), ∑ n ∈ Ioc D (N/k), coeff n := by
  let a : ArithmeticFunction ℂ := ⟨fun n => if D<n then coeff n else 0,by simp⟩
  have tail (X : ℕ) : (∑ n ∈ Ioc 0 X, a n) = ∑ n ∈ Ioc D X, coeff n := by
    change (∑ n ∈ Ioc 0 X, if D<n then coeff n else 0) = _
    rw [←Finset.sum_filter]
    congr 1
    ext n
    simp only [mem_filter,mem_Ioc]
    omega
  calc
    _ = ∑ n ∈ Ioc 0 N, a n*((N/n:ℕ):ℂ) := by
      symm
      have hsub : Ioc D N ⊆ Ioc 0 N := Ioc_subset_Ioc_left (Nat.zero_le D)
      calc
        _ = ∑ n ∈ Ioc D N, a n*((N/n:ℕ):ℂ) := by
          symm
          apply sum_subset hsub
          intro n hn hnot
          have hh : ¬D<n := by
            intro h
            exact hnot (mem_Ioc.mpr ⟨h,(mem_Ioc.mp hn).2⟩)
          simp [a,hh]
        _ = _ := by
          apply sum_congr rfl
          intro n hn
          simp [a,(mem_Ioc.mp hn).1]
    _ = ∑ n ∈ Ioc 0 N, (a*(ζ : ArithmeticFunction ℂ)) n := by
      simp_rw [←zeta_sum]
      rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
    _ = ∑ k ∈ Ioc 0 N, ∑ n ∈ Ioc D (N/k), coeff n := by
      rw [mul_comm a,ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
      apply sum_congr rfl
      intro k hk
      have hk₀ := (mem_Ioc.mp hk).1.ne'
      rw [tail]
      change ((ζ k:ℕ):ℂ)*_ = _
      rw [ArithmeticFunction.zeta_apply_ne hk₀,Nat.cast_one,one_mul]
    _ = _ := by
      symm
      apply sum_subset (Ioc_subset_Ioc_right (Nat.div_le_self _ _))
      intro k hk hnot
      have hk₀ := (mem_Ioc.mp hk).1
      have hcut : N/(D+1)<k := by
        exact Nat.lt_of_not_ge (fun h => hnot (mem_Ioc.mpr ⟨hk₀,h⟩))
      have hmul := (Nat.div_lt_iff_lt_mul (show 0<D+1 by omega)).mp hcut
      have hn : N/k≤D := by
        have hlt : N/k<D+1 := (Nat.div_lt_iff_lt_mul hk₀).mpr (by simpa [mul_comm] using hmul)
        omega
      rw [Finset.Ioc_eq_empty_of_le hn,Finset.sum_empty]

private theorem abel_discrete (a f : ℕ → ℂ) (D N : ℕ) (hDN : D<N) :
    (∑ n ∈ Ioc D N, a n*f n) =
      (∑ n ∈ Ioc D N, a n)*f N +
        ∑ k ∈ Ico (D+1) N, (∑ n ∈ Ioc D k, a n)*(f k-f (k+1)) := by
  have h := Nat.succ_le_of_lt hDN
  induction N,h using Nat.le_induction with
  | base =>
      have e : Ioc D (D+1) = {D+1} := by ext n; simp only [mem_Ioc,mem_singleton]; omega
      rw [e,Finset.sum_singleton,Finset.sum_singleton]
      simp
  | succ n hn ih =>
      rw [Finset.sum_Ioc_succ_top (by omega : D≤n),ih (by omega),
        Finset.sum_Ico_succ_top hn,Finset.sum_Ioc_succ_top (by omega : D≤n)]
      ring

private theorem inverse_telescoping (D N : ℕ) (hDN : D<N) :
    (∑ k ∈ Ico (D+1) N, ((k:ℝ)⁻¹-((k+1:ℕ):ℝ)⁻¹)) =
      ((D+1:ℕ):ℝ)⁻¹-(N:ℝ)⁻¹ := by
  have h := Nat.succ_le_of_lt hDN
  induction N,h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top hn,ih (by omega)]
      ring

private theorem tail_reciprocal (D N : ℕ) {W : ℝ} (hDN : D<N) (_hW : 0≤W)
    (h : ∀ k ∈ Icc D N, ‖muPrefix (k:ℝ)‖ ≤ W) :
    ‖∑ n ∈ Ioc D N, coeff n/(n:ℂ)‖ ≤ 2*W/((D+1:ℕ):ℝ) := by
  have hD (j : ℕ) (hDj : D≤j) (hjN : j≤N) :
      ‖∑ n ∈ Ioc D j, coeff n‖ ≤ 2*W := by
    rw [interval_prefix _ _ hDj]
    exact (norm_sub_le _ _).trans
      ((add_le_add (h _ (mem_Icc.mpr ⟨hDj,hjN⟩)) (h _ (mem_Icc.mpr ⟨le_rfl,hDN.le⟩))).trans_eq
        (by ring))
  have hMono (k : ℕ) (hk : k∈Ico (D+1) N) :
      0≤(k:ℝ)⁻¹-((k+1:ℕ):ℝ)⁻¹ := by
    have hp : (0:ℝ)<k := by
      exact_mod_cast (show 0<k by have := (mem_Ico.mp hk).1; omega)
    apply sub_nonneg.mpr
    exact inv_anti₀ hp (by exact_mod_cast Nat.le_succ k)
  simp_rw [div_eq_mul_inv]
  rw [abel_discrete coeff (fun n => (n:ℂ)⁻¹) D N hDN]
  refine (norm_add_le _ _).trans ?_
  have hn : ‖(∑ n ∈ Ioc D N, coeff n)*(N:ℂ)⁻¹‖ ≤ 2*W*(N:ℝ)⁻¹ := by
    rw [norm_mul,norm_inv,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (hD N hDN.le le_rfl) (by positivity)
  have hi :
      ‖∑ k ∈ Ico (D+1) N, (∑ n ∈ Ioc D k, coeff n)*((k:ℂ)⁻¹-((k+1:ℕ):ℂ)⁻¹)‖ ≤
        2*W*(((D+1:ℕ):ℝ)⁻¹-(N:ℝ)⁻¹) := by
    refine (norm_sum_le _ _).trans ?_
    rw [←inverse_telescoping D N hDN,Finset.mul_sum]
    apply sum_le_sum
    intro k hk
    rw [norm_mul]
    have hk₀ : D≤k := by have := (mem_Ico.mp hk).1; omega
    have hkN : k≤N := (mem_Ico.mp hk).2.le
    have he :
        ‖(k:ℂ)⁻¹-((k+1:ℕ):ℂ)⁻¹‖ = (k:ℝ)⁻¹-((k+1:ℕ):ℝ)⁻¹ := by
      rw [show (k:ℂ)⁻¹-((k+1:ℕ):ℂ)⁻¹ =
        ((↑((k:ℝ)⁻¹-((k+1:ℕ):ℝ)⁻¹)):ℂ) by push_cast; rfl,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hMono k hk)]
    rw [he]
    exact mul_le_mul_of_nonneg_right (hD k hk₀ hkN) (hMono k hk)
  calc
    _ ≤ 2*W*(N:ℝ)⁻¹ + 2*W*(((D+1:ℕ):ℝ)⁻¹-(N:ℝ)⁻¹) := add_le_add hn hi
    _ = _ := by ring

private theorem norm_tail_floor (N D : ℕ) {W : ℝ} (hDN : D≤N) (_hW : 0≤W)
    (h : ∀ k ∈ Icc D N, ‖muPrefix (k:ℝ)‖ ≤ W) :
    ‖∑ n ∈ Ioc D N, coeff n*((N/n:ℕ):ℂ)‖ ≤ 2*W*((N/(D+1):ℕ):ℝ) := by
  rw [tail_floor N D hDN]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Ioc 0 (N/(D+1)), 2*W := by
      apply sum_le_sum
      intro k hk
      have hk₀ := (mem_Ioc.mp hk).1
      have hk' := (mem_Ioc.mp hk).2
      have hm := (Nat.le_div_iff_mul_le (show 0<D+1 by omega)).mp hk'
      have hn : D≤N/k := by
        have hlt := (Nat.le_div_iff_mul_le hk₀).mpr (by simpa [mul_comm] using hm)
        omega
      rw [interval_prefix _ _ hn]
      exact (norm_sub_le _ _).trans
        ((add_le_add (h _ (mem_Icc.mpr ⟨hn,Nat.div_le_self _ _⟩))
          (h _ (mem_Icc.mpr ⟨le_rfl,hDN⟩))).trans_eq (by ring))
    _ = _ := by simp [mul_comm]

/-- A finite quantitative transfer from the ordinary Möbius sum to its
reciprocal sum. The cutoff D separates round-off from controlled prefixes. -/
theorem reciprocal_of_cutoff (D N : ℕ) (hDN : D<N) {W : ℝ} (hW : 0≤W)
    (h : ∀ k ∈ Icc D N, ‖muPrefix (k:ℝ)‖ ≤ W) :
    ‖muReciprocal N‖ ≤ (1+(D:ℝ))/(N:ℝ)+4*W/((D+1:ℕ):ℝ) := by
  let f (d : ℕ) := coeff d * ((N:ℂ)/(d:ℂ)-((N/d:ℕ):ℂ))
  have hn : 0<N := Nat.zero_le D |>.trans_lt hDN
  have hn' : (0:ℝ)<N := by exact_mod_cast hn
  have hId : (N:ℂ)*muReciprocal N = 1+∑ d ∈ Ioc 0 N, f d := by
    rw [←total_floor N hn,muReciprocal,Finset.mul_sum,←Finset.sum_add_distrib]
    apply sum_congr rfl
    intro d hd
    dsimp [f]
    ring
  have hFrac (d : ℕ) : 0≤(N:ℝ)/(d:ℝ)-((N/d:ℕ):ℝ) ∧
      (N:ℝ)/(d:ℝ)-((N/d:ℕ):ℝ)≤1 := by
    rw [←Nat.floor_div_eq_div (K:=ℝ)]
    have hy : 0≤(N:ℝ)/(d:ℝ) := by positivity
    exact ⟨sub_nonneg.mpr (Nat.floor_le hy),
      by linarith [Nat.lt_floor_add_one ((N:ℝ)/(d:ℝ))]⟩
  have hLow : ‖∑ d ∈ Ioc 0 D, f d‖ ≤ D := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _d ∈ Ioc 0 D, (1:ℝ) := by
        apply sum_le_sum
        intro d _
        unfold f
        rw [norm_mul]
        have hh : ‖(N:ℂ)/(d:ℂ)-((N/d:ℕ):ℂ)‖ =
            (N:ℝ)/(d:ℝ)-((N/d:ℕ):ℝ) := by
          rw [show (N:ℂ)/(d:ℂ)-((N/d:ℕ):ℂ) =
            ((↑((N:ℝ)/(d:ℝ)-((N/d:ℕ):ℝ))):ℂ) by push_cast; rfl,
            Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hFrac d).1]
        rw [hh]
        exact (mul_le_mul (norm_coeff d) (hFrac d).2 (hFrac d).1
          (by norm_num : (0:ℝ)≤1)).trans_eq (by norm_num)
      _ = _ := by simp
  have hHiExpr : (∑ d ∈ Ioc D N, f d) =
      (N:ℂ)*(∑ d ∈ Ioc D N, coeff d/(d:ℂ)) -
        ∑ d ∈ Ioc D N, coeff d*((N/d:ℕ):ℂ) := by
    rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro d hd
    dsimp [f]
    ring
  have hq : ((N/(D+1):ℕ):ℝ) ≤ (N:ℝ)/((D+1:ℕ):ℝ) := by
    rw [←Nat.floor_div_eq_div (K:=ℝ)]
    exact Nat.floor_le (by positivity)
  have hHi : ‖∑ d ∈ Ioc D N, f d‖ ≤ 4*W*(N:ℝ)/((D+1:ℕ):ℝ) := by
    rw [hHiExpr]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Complex.norm_natCast]
    calc
      _ ≤ (N:ℝ)*(2*W/((D+1:ℕ):ℝ)) + 2*W*((N/(D+1):ℕ):ℝ) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (tail_reciprocal D N hDN hW h)
          (Nat.cast_nonneg _)) (norm_tail_floor N D hDN.le hW h)
      _ ≤ (N:ℝ)*(2*W/((D+1:ℕ):ℝ)) + 2*W*((N:ℝ)/((D+1:ℕ):ℝ)) := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hq (show 0≤2*W by positivity))
      _ = _ := by ring
  have hb := (norm_add_le (1:ℂ) (∑ d ∈ Ioc 0 N, f d))
  rw [←hId,norm_mul,Complex.norm_natCast,norm_one,
    ←Finset.sum_Ioc_consecutive f (Nat.zero_le D) hDN.le] at hb
  have hall := hb.trans (add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add hLow hHi)))
  apply le_of_mul_le_mul_left _ hn'
  calc
    _ ≤ _ := hall
    _ = _ := by field_simp <;> ring


/-- The ordinary reciprocal Möbius sum has the same arbitrary logarithmic
saving. The finite floor identity establishes the limit zero without an
additional boundary-value argument for the zeta function. -/
theorem reciprocal_arbitrary_log_saving (hPrime : PrimeSaving) (a : ℝ) (ha : 0≤a) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      ‖muReciprocal N‖ ≤ C/(Real.log (N:ℝ))^a := by
  let b := 2*a
  obtain ⟨A,hA,hSaving⟩ := prefix_arbitrary_log_saving hPrime b
  obtain ⟨T,hT⟩ := eventually_atTop.mp hSaving
  let C := 2+8*(A*2^b)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  have hLog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hSqrt := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hLittle : ∀ᶠ x : ℝ in atTop,
      ‖Real.log x ^ a‖ ≤ (1/4:ℝ)*‖x^(1/2:ℝ)‖ :=
    (isLittleO_log_rpow_rpow_atTop a (by norm_num : (0:ℝ)<1/2)).bound (by norm_num)
  filter_upwards [hLog.eventually (eventually_ge_atTop (1:ℝ)),
      hSqrt.eventually (eventually_ge_atTop (max 2 (T:ℝ))),
      tendsto_natCast_atTop_atTop.eventually hLittle,
      eventually_ge_atTop (1:ℕ)] with N hL hS hsmall hN
  let L := Real.log (N:ℝ)
  let P := L^a
  let S := Real.sqrt (N:ℝ)
  let Y := (N:ℝ)/(2*P)
  let D := ⌊Y⌋₊
  let W := (A*2^b)*(N:ℝ)/L^b
  change 1≤L at hL
  change max 2 (T:ℝ)≤S at hS
  change ‖P‖≤(1/4:ℝ)*‖(N:ℝ)^(1/2:ℝ)‖ at hsmall
  have hN₀ : (0:ℝ)<N := by exact_mod_cast hN
  have hL₀ : 0<L := zero_lt_one.trans_le hL
  have hP : 1≤P := Real.one_le_rpow hL ha
  have hP₀ : 0<P := zero_lt_one.trans_le hP
  have hS₀ : 0<S := Real.sqrt_pos.mpr hN₀
  have hS2 : S^2=(N:ℝ) := Real.sq_sqrt hN₀.le
  have hS' : 2≤S := (le_max_left _ _).trans hS
  rw [←Real.sqrt_eq_rpow,Real.norm_of_nonneg hP₀.le,Real.norm_of_nonneg hS₀.le] at hsmall
  have hY₀ : 0<Y := by dsimp [Y]; positivity
  have hYD : (D:ℝ)≤Y := Nat.floor_le hY₀.le
  have hDY : Y<((D+1:ℕ):ℝ) := by simpa using Nat.lt_floor_add_one Y
  have hSY : 2*S≤Y := by
    apply (le_div_iff₀ (show 0<2*P by positivity)).2
    nlinarith only [hS2,mul_le_mul_of_nonneg_left hsmall hS₀.le]
  have hSD : S≤(D:ℝ) := by push_cast at hDY; linarith
  have hYmax : Y≤(N:ℝ)/2 := by
    dsimp [Y]
    exact div_le_div_of_nonneg_left hN₀.le (by norm_num) (by linarith)
  have hDN : D<N := by
    exact_mod_cast (show (D:ℝ)<N from hYD.trans_lt (hYmax.trans_lt (by linarith)))
  have hW : 0≤W := by dsimp [W]; positivity
  have hBound (k : ℕ) (hk : k∈Icc D N) : ‖muPrefix (k:ℝ)‖≤W := by
    obtain ⟨hkD,hkN⟩ := mem_Icc.mp hk
    have hSk : S≤(k:ℝ) := hSD.trans (by exact_mod_cast hkD)
    have hkT : T≤k := by exact_mod_cast ((le_max_right _ _).trans (hS.trans hSk))
    have hLogk : L/2≤Real.log (k:ℝ) := by
      simpa [S,Real.log_sqrt hN₀.le,L] using Real.log_le_log hS₀ hSk
    calc
      _ ≤ A*k/(Real.log (k:ℝ))^b := hT k hkT
      _ ≤ A*N/(L/2)^b := div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hkN) hA.le)
        (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) hLogk (by dsimp [b]; positivity))
      _ = W := by
        dsimp [W]
        rw [Real.div_rpow hL₀.le (by norm_num : (0:ℝ)≤2)]
        field_simp
  have hP_leN : P≤(N:ℝ) := by
    nlinarith only [hS2,hsmall,mul_nonneg (show 0≤S-1 by linarith) hS₀.le]
  have hDterm : (1+(D:ℝ))/(N:ℝ) ≤ 2/P := by
    rw [add_div,show (2:ℝ)/P=1/P+1/P by ring]
    refine add_le_add (div_le_div_of_nonneg_left (by norm_num) hP₀ hP_leN) ?_
    apply (div_le_div_iff₀ hN₀ hP₀).2
    have h' : (D:ℝ)* (2*P)≤N :=
      (le_div_iff₀ (show 0<2*P by positivity)).1 hYD
    nlinarith only [h',show 0≤(D:ℝ)*P from by positivity]
  have hTail : 4*W/((D+1:ℕ):ℝ)≤(8*(A*2^b))/P := by
    calc
      _ ≤ 4*W/Y := div_le_div_of_nonneg_left (by positivity) hY₀ hDY.le
      _ = _ := by
        dsimp [Y,W]
        have he : L^b=P*P := by
          unfold P b
          rw [show 2*a=a+a by ring,Real.rpow_add hL₀]
        rw [he]
        field_simp <;> norm_num
  exact (reciprocal_of_cutoff D N hDN hW hBound).trans
    ((add_le_add hDterm hTail).trans_eq (by dsimp [C]; ring))


end
end GoldbachOrdinaryMobius
end Type2OrdinaryMobiusReciprocal

section Type2RestrictedMobiusConvolution

open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta

namespace GoldbachOrdinaryMobius

noncomputable section

def restricted (r : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n.Coprime r then coeff n else 0,by simp⟩

def smooth (r : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n≠0 ∧ n.primeFactors⊆r.primeFactors then 1 else 0,by simp⟩

private theorem coeff_multiplicative : coeff.IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_moebius.intCast

private theorem restricted_multiplicative (r : ℕ) : (restricted r).IsMultiplicative := by
  constructor
  · simp [restricted,coeff]
  · intro m n h
    have he := coeff_multiplicative.map_mul_of_coprime h
    change (if (m*n).Coprime r then coeff (m*n) else 0) =
      (if m.Coprime r then coeff m else 0)*(if n.Coprime r then coeff n else 0)
    have hCondition : (m*n).Coprime r ↔ m.Coprime r ∧ n.Coprime r :=
      by simp only [Nat.coprime_mul_iff_left]
    by_cases hm : m.Coprime r
    · by_cases hn : n.Coprime r
      · have hc : (m*n).Coprime r := hCondition.mpr ⟨hm,hn⟩
        rw [if_pos hc,if_pos hm,if_pos hn,he]
      · have hc : ¬(m*n).Coprime r := fun h' => hn (hCondition.mp h').2
        rw [if_neg hc,if_neg hn,mul_zero]
    · have hc : ¬(m*n).Coprime r := fun h' => hm (hCondition.mp h').1
      rw [if_neg hc,if_neg hm,zero_mul]

private theorem smooth_multiplicative (r : ℕ) : (smooth r).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [smooth],?_⟩
  intro m n hm hn _
  by_cases h₁ : m.primeFactors⊆r.primeFactors <;>
    by_cases h₂ : n.primeFactors⊆r.primeFactors <;>
      simp [smooth,hm,hn,Nat.primeFactors_mul hm hn,Finset.union_subset_iff,h₁,h₂]

private theorem smooth_on_prime_power {p r j : ℕ} (hp : p.Prime) (hr : 0<r) :
    smooth r (p^j) = if j=0 ∨ p∣r then 1 else 0 := by
  by_cases hj : j=0
  · simp [hj,smooth]
  · simp [smooth,hj,hp.ne_zero,Nat.primeFactors_prime_pow hj hp,
      Nat.mem_primeFactors,hp,hr.ne']

/-- Excluding the primes of r equals convolution with the indicator of
integers supported on those primes. -/
theorem restricted_convolution (r : ℕ) (hr : 0<r) :
    restricted r = smooth r * coeff := by
  have hm := (smooth_multiplicative r).mul coeff_multiplicative
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    (restricted_multiplicative r) _ hm).mpr
  intro p j hp
  by_cases hj : j=0
  · simp [hj,(restricted_multiplicative r).1,hm.1]
  by_cases hd : p∣r
  · have hc : ¬(p^j).Coprime r := by
      intro h
      have h' : p.Coprime r := h.of_dvd_left (dvd_pow_self p hj)
      exact (hp.coprime_iff_not_dvd.mp h') hd
    have he : (smooth r*coeff) (p^j) = ((ζ:ArithmeticFunction ℂ)*coeff) (p^j) := by
      simp only [ArithmeticFunction.mul_apply]
      apply sum_congr rfl
      intro z hz
      have hmul := (Nat.mem_divisorsAntidiagonal.mp hz).1
      have hz₀ := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hz
      have hzP : z.1∣p^j := ⟨z.2,hmul.symm⟩
      obtain ⟨k,hk,hk'⟩ := (Nat.dvd_prime_pow hp).mp hzP
      have he1 : smooth r z.1 = 1 := by
        rw [hk',smooth_on_prime_power hp hr]
        simp [hd]
      change smooth r z.1*coeff z.2 = ((ζ z.1:ℕ):ℂ)*coeff z.2
      rw [he1,ArithmeticFunction.zeta_apply_ne hz₀,Nat.cast_one]
    rw [he,show ((ζ:ArithmeticFunction ℂ)*coeff) = 1 from
      ArithmeticFunction.coe_zeta_mul_coe_moebius]
    have hh : p^j≠1 := ne_of_gt (one_lt_pow₀ hp.one_lt hj)
    rw [ArithmeticFunction.one_apply_ne hh]
    simp [restricted,hc]
  · have hc : (p^j).Coprime r := (hp.coprime_iff_not_dvd.mpr hd).pow_left _
    have he : (smooth r*coeff) (p^j) = ((1:ArithmeticFunction ℂ)*coeff) (p^j) := by
      simp only [ArithmeticFunction.mul_apply]
      apply sum_congr rfl
      intro z hz
      have hmul := (Nat.mem_divisorsAntidiagonal.mp hz).1
      have hzP : z.1∣p^j := ⟨z.2,hmul.symm⟩
      obtain ⟨k,hk,hk'⟩ := (Nat.dvd_prime_pow hp).mp hzP
      have e : smooth r z.1 = (1:ArithmeticFunction ℂ) z.1 := by
        rw [hk',smooth_on_prime_power hp hr]
        by_cases hz₀ : k=0
        · simp [hz₀]
        · have hp' : p^k≠1 := ne_of_gt (one_lt_pow₀ hp.one_lt hz₀)
          rw [ArithmeticFunction.one_apply_ne hp']
          simp [hz₀,hd]
      rw [e]
    rw [he,one_mul]
    simp [restricted,hc]

private def reciprocalCoeff (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => f n/(n:ℂ),by simp⟩

private theorem reciprocalCoeff_mul (f g : ArithmeticFunction ℂ) :
    reciprocalCoeff (f*g) = reciprocalCoeff f * reciprocalCoeff g := by
  ext n
  change (f*g) n/(n:ℂ) = _
  rw [ArithmeticFunction.mul_apply,Finset.sum_div,ArithmeticFunction.mul_apply]
  apply sum_congr rfl
  intro z hz
  have he : z.1*z.2=n := (Nat.mem_divisorsAntidiagonal.mp hz).1
  change f z.1*g z.2/(n:ℂ) = (f z.1/(z.1:ℂ))*(g z.2/(z.2:ℂ))
  rw [←he,Nat.cast_mul,div_mul_div_comm]

theorem restricted_reciprocal_convolution (r Y : ℕ) (hr : 0<r) :
    (∑ n ∈ Ioc 0 Y, restricted r n/(n:ℂ)) =
      ∑ b ∈ (Ioc 0 Y).filter (fun b => b.primeFactors⊆r.primeFactors),
        muReciprocal (Y/b)/(b:ℂ) := by
  change (∑ n ∈ Ioc 0 Y, reciprocalCoeff (restricted r) n) = _
  rw [restricted_convolution r hr,reciprocalCoeff_mul,ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  have e (b : ℕ) (hb : b∈Ioc 0 Y) :
      reciprocalCoeff (smooth r) b * (∑ n ∈ Ioc 0 (Y/b), reciprocalCoeff coeff n) =
        if b.primeFactors⊆r.primeFactors then muReciprocal (Y/b)/(b:ℂ) else 0 := by
    have h₀ := (mem_Ioc.mp hb).1.ne'
    change (if b≠0 ∧ b.primeFactors⊆r.primeFactors then (1:ℂ) else 0)/(b:ℂ) *
      muReciprocal (Y/b) = _
    by_cases hs : b.primeFactors⊆r.primeFactors
    · simp [h₀,hs]
      ring
    · simp [hs]
  rw [sum_congr rfl e,←Finset.sum_filter]


end
end GoldbachOrdinaryMobius
end Type2RestrictedMobiusConvolution

section Type2SmoothReciprocalBound

open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction.zeta

namespace GoldbachOrdinaryMobius

noncomputable section

private def negativeWeight : ArithmeticFunction ℝ :=
  ⟨fun n => (n:ℝ)^(-(3/4):ℝ),by simp [Real.zero_rpow (by norm_num : (-(3/4):ℝ)≠0)]⟩

private theorem negativeWeight_mult : negativeWeight.IsMultiplicative := by
  constructor
  · simp [negativeWeight]
  · intro m n _
    change ((m*n:ℕ):ℝ)^(-(3/4):ℝ)=(m:ℝ)^(-(3/4):ℝ)*(n:ℝ)^(-(3/4):ℝ)
    rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]

private def eulerFactor (p : ℕ) : ℝ := (1-(p:ℝ)^(-(3/4):ℝ))⁻¹

private theorem factor_lt_one {p : ℕ} (hp : p.Prime) : (p:ℝ)^(-(3/4):ℝ)<1 := by
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by norm_num)

private theorem prime_power_le {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (negativeWeight*(ζ:ArithmeticFunction ℝ)) (p^k) ≤ eulerFactor p := by
  rw [ArithmeticFunction.coe_mul_zeta_apply,Nat.sum_divisors_prime_pow hp]
  have ht : 0≤(p:ℝ)^(-(3/4):ℝ) := by positivity
  have hs := hasSum_geometric_of_lt_one ht (factor_lt_one hp)
  calc
    _ = ∑ j ∈ range (k+1), (((p:ℝ)^(-(3/4):ℝ))^j) := by
      apply sum_congr rfl
      intro j _
      change ((p^j:ℕ):ℝ)^(-(3/4):ℝ)=((p:ℝ)^(-(3/4):ℝ))^j
      rw [Nat.cast_pow, ←Real.rpow_natCast_mul (by positivity),←Real.rpow_mul_natCast (by positivity)]
      congr 1
      ring
    _ ≤ _ := hs.summable.sum_le_tsum _ (fun j _ => by positivity) |>.trans_eq hs.tsum_eq


private theorem prime_uniform_euler : ∃ A : ℝ, 1≤A ∧
    (∀ p : ℕ, p.Prime → 0≤eulerFactor p ∧ eulerFactor p≤A) := by
  let z := (2:ℝ)^(-(3/4):ℝ)
  let A := (1-z)⁻¹
  have hz : 0≤z ∧ z<1 := ⟨by positivity, factor_lt_one Nat.prime_two⟩
  have hd : 0<1-z := sub_pos.mpr hz.2
  refine ⟨A,?_,?_⟩
  · change 1≤(1-z)⁻¹
    rw [←one_div]
    exact (le_div_iff₀ hd).mpr (by linarith [hz.1])
  · intro p hp
    have hp' : z≥(p:ℝ)^(-(3/4):ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<2)
        (by exact_mod_cast hp.two_le) (by norm_num)
    unfold eulerFactor
    refine ⟨inv_nonneg.mpr (by linarith),?_⟩
    exact inv_anti₀ hd (by linarith)

private theorem euler_prod_power : ∃ C : ℝ, 0<C ∧ ∀ r : ℕ, 0<r →
    (∏ p ∈ r.primeFactors, eulerFactor p) ≤ C*(r:ℝ)^(1/16:ℝ) := by
  obtain ⟨A,hA,h⟩ := prime_uniform_euler
  have hPow : Tendsto (fun x : ℝ => x^(1/16:ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  obtain ⟨H,hH⟩ := eventually_atTop.mp
    ((hPow.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop A))
  refine ⟨A^H,pow_pos (zero_lt_one.trans_le hA) _,?_⟩
  intro r hr
  let S := r.primeFactors.filter (fun p => p<H)
  let T := r.primeFactors.filter (fun p => ¬p<H)
  have hST : (∏ p ∈ S, eulerFactor p)*(∏ p ∈ T, eulerFactor p) =
      ∏ p ∈ r.primeFactors, eulerFactor p :=
    Finset.prod_filter_mul_prod_filter_not _ _ _
  have hS : (∏ p ∈ S, eulerFactor p) ≤ A^H := by
    calc
      _ ≤ ∏ _p ∈ S, A :=
        prod_le_prod₀ (fun p hp => (h p (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)).1)
          (fun p hp => (h p (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)).2)
      _ = A^S.card := by simp
      _ ≤ _ := pow_le_pow_right₀ hA (by
        have hh : S⊆range H := fun p hp => mem_range.mpr (mem_filter.mp hp).2
        simpa using card_le_card hh)
  have hT : (∏ p ∈ T, eulerFactor p) ≤ (r:ℝ)^(1/16:ℝ) := by
    calc
      _ ≤ ∏ p ∈ T, (p:ℝ)^(1/16:ℝ) := by
        refine prod_le_prod₀ (fun p hp => (h p (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)).1) ?_
        intro p hp
        exact (h p (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)).2.trans
          (hH p (Nat.le_of_not_gt (mem_filter.mp hp).2))
      _ = ((∏ p ∈ T, p : ℕ):ℝ)^(1/16:ℝ) := by
        rw [Nat.cast_prod,Real.finsetProd_rpow]
        exact fun p _ => Nat.cast_nonneg p
      _ ≤ _ := by
        have hDvd : (∏ p ∈ T, p) ∣ r :=
          (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans
            (Nat.prod_primeFactors_dvd r)
        exact Real.rpow_le_rpow (by positivity)
          (by exact_mod_cast Nat.le_of_dvd hr hDvd) (by norm_num)
  rw [←hST]
  exact mul_le_mul hS hT
    (prod_nonneg (fun p hp => (h p (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)).1))
    (by positivity)

/-- Uniform over the excluded primes. The constant allows finitely many
small Euler factors and all larger factors cost at most one sixteenth
of the corresponding prime power. -/
theorem smooth_reciprocal_weight_sum :
    ∃ C : ℝ, 0<C ∧ ∀ r Y : ℕ, 0<r → 0<Y →
      (∑ b ∈ (Ioc 0 Y).filter (fun b => b.primeFactors⊆r.primeFactors),
        (b:ℝ)^(-(3/4):ℝ)) ≤ C*(r:ℝ)^(1/16:ℝ) := by
  obtain ⟨C,hC,h⟩ := euler_prod_power
  refine ⟨C,hC,?_⟩
  intro r Y hr hY
  let S := (Ioc 0 Y).filter (fun b => b.primeFactors⊆r.primeFactors)
  let f := negativeWeight*(ζ : ArithmeticFunction ℝ)
  have hs : S⊆(r^Y).divisors := by
    intro b hb
    obtain ⟨hYb,hsupp⟩ := mem_filter.mp hb
    obtain ⟨hb₀,hbY⟩ := mem_Ioc.mp hYb
    have hdiv := (Nat.dvd_pow_self_iff hb₀.ne' hr.ne').mpr hsupp
    exact Nat.mem_divisors.mpr
      ⟨hdiv.trans (pow_dvd_pow r hbY),pow_ne_zero _ hr.ne'⟩
  have hf : f.IsMultiplicative :=
    negativeWeight_mult.mul (ArithmeticFunction.isMultiplicative_zeta.natCast)
  have hpow : r^Y≠0 := pow_ne_zero _ hr.ne'
  calc
    _ ≤ ∑ b ∈ (r^Y).divisors, (b:ℝ)^(-(3/4):ℝ) :=
      sum_le_sum_of_subset_of_nonneg hs (fun b _ _ => by positivity)
    _ = f (r^Y) := by
      unfold f
      rw [ArithmeticFunction.coe_mul_zeta_apply]
      rfl
    _ = ∏ p ∈ r.primeFactors, f (p^((r^Y).factorization p)) := by
      rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization f hf hpow,
        Finsupp.prod, Nat.support_factorization, Nat.primeFactors_pow _ hY.ne']
    _ ≤ ∏ p ∈ r.primeFactors, eulerFactor p := by
      refine prod_le_prod₀ (fun p _ => ?_) (fun p hp => prime_power_le (Nat.prime_of_mem_primeFactors hp) _)
      change 0 ≤ (negativeWeight*(ζ:ArithmeticFunction ℝ)) (p^((r^Y).factorization p))
      rw [ArithmeticFunction.coe_mul_zeta_apply]
      exact sum_nonneg (by intro b _; change 0≤(b:ℝ)^(-(3/4):ℝ); positivity)
    _ ≤ _ := h r hr


end
end GoldbachOrdinaryMobius
end Type2SmoothReciprocalBound

section Type2MobiusPrimeInput

open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction.zeta

namespace GoldbachOrdinaryMobius

private theorem primeError_modulus_one (X : ℕ) :
    primeError X = OAI.LargePrimeGaps.primeCharacterError (X:ℝ)
      (1 : DirichletCharacter ℂ 1) := by
  have char_one (n : ℕ) : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
    rw [Subsingleton.elim (n : ZMod 1) 1,map_one]
  have hz : (∑ n ∈ Ioc 0 X, (ζ : ArithmeticFunction ℂ) n) = (X:ℂ) := by
    calc
      _ = ∑ _n ∈ Ioc 0 X, (1:ℂ) := by
        apply sum_congr rfl
        intro n hn
        change ((ζ n:ℕ):ℂ) = 1
        rw [ArithmeticFunction.zeta_apply_ne ((mem_Ioc.mp hn).1.ne'),Nat.cast_one]
      _ = _ := by simp
  unfold primeError centered OAI.LargePrimeGaps.primeCharacterError
    OAI.LargePrimeGaps.primeCharacterPrefix
  simp only [sub_apply,Finset.sum_sub_distrib,hz,Nat.floor_natCast,char_one,one_mul,ite_true,
    Complex.ofReal_natCast]
  rfl

/-- The accepted Siegel--Walfisz result includes the primitive character at
modulus one, whose prime sum is centred by X. -/
theorem ordinary_prime_saving : PrimeSaving := by
  intro A hA
  obtain ⟨C,hC,T,hT,h⟩ :=
    OAI.LargePrimeGaps.siegelWalfisz A 1 hA zero_lt_one
  refine ⟨C,hC,max T (Real.exp 1),hT.trans_le (le_max_left _ _),?_⟩
  intro X hX
  have hX₀ : (0:ℝ)<X := (Real.exp_pos 1).trans_le ((le_max_right _ _).trans hX)
  have hL : 1≤Real.log (X:ℝ) :=
    (Real.le_log_iff_exp_le hX₀).2 ((le_max_right _ _).trans hX)
  have hQ : ((1:ℕ):ℝ)≤(Real.log (X:ℝ))^(1:ℝ) := by simpa using hL
  have hχ : (1:DirichletCharacter ℂ 1).IsPrimitive := by
    change (1:DirichletCharacter ℂ 1).conductor = 1
    exact DirichletCharacter.conductor_one
  rw [primeError_modulus_one]
  exact h X ((le_max_left _ _).trans hX) 1 (by decide) hQ _ hχ

theorem ordinary_mobius_prefix_saving (s : ℝ) : PrefixSaving s :=
  prefix_arbitrary_log_saving ordinary_prime_saving s


end GoldbachOrdinaryMobius
end Type2MobiusPrimeInput

section Type2RestrictedMobiusSaving

open Finset Filter ArithmeticFunction

namespace GoldbachOrdinaryMobius

noncomputable section

private theorem harmonic_Ioc (Y : ℕ) :
    (∑ b ∈ Ioc 0 Y, (b:ℝ)⁻¹) ≤ 1+Real.log (Y:ℝ) := by
  have h : Ioc 0 Y=Icc 1 Y := by
    ext b
    simp only [mem_Ioc,mem_Icc,Nat.succ_le_iff]
  rw [h]
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
    harmonic_le_one_add_log Y

private theorem reciprocal_trivial (Y : ℕ) :
    ‖muReciprocal Y‖ ≤ 1+Real.log (Y:ℝ) := by
  unfold muReciprocal
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (fun b _ => ?_)).trans (harmonic_Ioc Y)
  rw [norm_div,Complex.norm_natCast,←one_div]
  have hμ : ‖coeff b‖≤1 := by
    change ‖(ArithmeticFunction.moebius b:ℂ)‖≤1
    rw [Complex.norm_intCast,←Int.cast_abs]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=b))
  exact div_le_div_of_nonneg_right hμ (by positivity)

/-- Uniform reciprocal Möbius saving when the integer of excluded prime
factors is at most the summation endpoint. -/
theorem restricted_reciprocal_log_saving (a : ℝ) (ha : 0≤a) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ Y : ℕ in atTop, ∀ r : ℕ, 0<r → r≤Y →
      ‖∑ k ∈ Ioc 0 Y, restricted r k/(k:ℂ)‖ ≤ C/(Real.log (Y:ℝ))^a := by
  obtain ⟨A,hA,hOrd⟩ :=
    reciprocal_arbitrary_log_saving ordinary_prime_saving (a+1) (by positivity)
  obtain ⟨T,hT⟩ := eventually_atTop.mp hOrd
  obtain ⟨C₀,hC₀,hSmooth⟩ := smooth_reciprocal_weight_sum
  let C := 2*(A*4^(a+1))+2*C₀
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp ht
  have hsqrt := Real.tendsto_sqrt_atTop.comp ht
  have hlogpow : ∀ᶠ x : ℝ in atTop, ‖Real.log x ^ (a+1)‖≤1*‖x^(1/16:ℝ)‖ :=
    (isLittleO_log_rpow_rpow_atTop (a+1) (by norm_num : (0:ℝ)<1/16)).bound (by norm_num)
  filter_upwards [hlog.eventually (eventually_ge_atTop (4:ℝ)),
      hsqrt.eventually (eventually_ge_atTop (max 2 ((T:ℝ)+1))),
      ht.eventually hlogpow,eventually_ge_atTop (1:ℕ)] with Y hL hS hsmall hY
  intro r hr hrY
  let L := Real.log (Y:ℝ)
  let S := Real.sqrt (Y:ℝ)
  let R := ⌊S⌋₊
  let U := (Ioc 0 Y).filter (fun b => b.primeFactors⊆r.primeFactors)
  let U₀ := U.filter (fun b => b≤R)
  let U₁ := U.filter (fun b => ¬b≤R)
  change 4≤L at hL
  change max 2 ((T:ℝ)+1)≤S at hS
  have hY₀ : (0:ℝ)<Y := by exact_mod_cast hY
  have hL₀ : 0<L := by linarith
  have hS₀ : 0<S := Real.sqrt_pos.mpr hY₀
  have hS2 : S^2=(Y:ℝ) := Real.sq_sqrt hY₀.le
  have h2 : (2:ℝ)≤S := (le_max_left _ _).trans hS
  have hLogS : Real.log S=L/2 := Real.log_sqrt hY₀.le
  have hPow : L^(a+1)≤(Y:ℝ)^(1/16:ℝ) := by
    change ‖L^(a+1)‖≤1*‖(Y:ℝ)^(1/16:ℝ)‖ at hsmall
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hL₀.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hY₀.le _),one_mul] using hsmall
  have hSmall (b : ℕ) (hb : b∈U₀) :
      ‖muReciprocal (Y/b)‖≤(A*4^(a+1))/L^(a+1) := by
    obtain ⟨hbU,hbR⟩ := mem_filter.mp hb
    have hb₀ : (0:ℝ)<b := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hbU).1).1
    have hbS : (b:ℝ)≤S := (by exact_mod_cast hbR : (b:ℝ)≤R).trans (Nat.floor_le hS₀.le)
    let z := Y/b
    have hsDiv : S≤(Y:ℝ)/(b:ℝ) := by
      apply (le_div_iff₀ hb₀).2
      nlinarith only [hS2,mul_le_mul_of_nonneg_left hbS hS₀.le]
    have hSz : S<(z:ℝ)+1 := by
      have ht := Nat.lt_floor_add_one ((Y:ℝ)/(b:ℝ))
      rw [Nat.floor_div_eq_div] at ht
      exact hsDiv.trans_lt ht
    have hTz : T≤z := by
      have ht := (le_max_right 2 ((T:ℝ)+1)).trans hS
      exact_mod_cast (show (T:ℝ)≤z by linarith)
    have hShalf : S/2≤(z:ℝ) := by linarith
    have hLogz : L/4≤Real.log (z:ℝ) := calc
      _ ≤ Real.log (S/2) := by
        rw [Real.log_div hS₀.ne' (by norm_num),hLogS]
        linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
      _ ≤ _ := Real.log_le_log (by positivity) hShalf
    calc
      _ ≤ A/(Real.log (z:ℝ))^(a+1) := hT z hTz
      _ ≤ A/(L/4)^(a+1) := div_le_div_of_nonneg_left hA.le
        (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_le_rpow (by positivity) hLogz (by positivity))
      _ = _ := by
        rw [Real.div_rpow hL₀.le (by norm_num : (0:ℝ)≤4)]
        field_simp
  have hLow : (∑ b ∈ U₀, ‖muReciprocal (Y/b) / (b:ℂ)‖) ≤
      2*(A*4^(a+1))/L^a := by
    calc
      _ ≤ ((A*4^(a+1))/L^(a+1))*∑ b ∈ U₀, (b:ℝ)⁻¹ := by
        rw [Finset.mul_sum]
        apply sum_le_sum
        intro b hb
        rw [norm_div,Complex.norm_natCast,div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (hSmall b hb) (by positivity)
      _ ≤ ((A*4^(a+1))/L^(a+1))*(2*L) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hsub : U₀⊆Ioc 0 Y := fun b hb => (mem_filter.mp (mem_filter.mp hb).1).1
        refine (sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => by positivity)).trans ?_
        linarith only [harmonic_Ioc Y,hL]
      _ = _ := by rw [Real.rpow_add hL₀,Real.rpow_one]; field_simp
  have hLargeWeight : (∑ b ∈ U₁, (b:ℝ)⁻¹) ≤ C₀*(Y:ℝ)^(-(1/16):ℝ) := by
    calc
      _ ≤ (Y:ℝ)^(-(1/8):ℝ)*∑ b ∈ U₁, (b:ℝ)^(-(3/4):ℝ) := by
        rw [Finset.mul_sum]
        apply sum_le_sum
        intro b hb
        have hbS : S<(b:ℝ) := (Nat.floor_lt hS₀.le).mp (Nat.lt_of_not_ge (mem_filter.mp hb).2)
        have hB₀ : (0:ℝ)<b := hS₀.trans hbS
        calc
          _ = (b:ℝ)^(-(1/4):ℝ)*(b:ℝ)^(-(3/4):ℝ) := by
            rw [←Real.rpow_add hB₀,show -(1/4:ℝ) + -(3/4) = -1 by ring,Real.rpow_neg_one]
          _ ≤ S^(-(1/4):ℝ)*(b:ℝ)^(-(3/4):ℝ) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hS₀ hbS.le (by norm_num))
              (by positivity)
          _ = _ := by
            dsimp [S]
            rw [Real.sqrt_eq_rpow,←Real.rpow_mul hY₀.le]
            congr 2
            ring
      _ ≤ (Y:ℝ)^(-(1/8):ℝ)*(C₀*(r:ℝ)^(1/16:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun b _ _ => by positivity)).trans ?_
        exact hSmooth r Y hr hY
      _ ≤ (Y:ℝ)^(-(1/8):ℝ)*(C₀*(Y:ℝ)^(1/16:ℝ)) := by gcongr
      _ = _ := by
        rw [mul_left_comm,←Real.rpow_add hY₀,show -(1/8:ℝ)+1/16=-(1/16) by ring]
  have hHigh : (∑ b ∈ U₁, ‖muReciprocal (Y/b)/(b:ℂ)‖)≤2*C₀/L^a := by
    calc
      _ ≤ (2*L)*∑ b ∈ U₁, (b:ℝ)⁻¹ := by
        rw [Finset.mul_sum]
        apply sum_le_sum
        intro b hb
        obtain ⟨hbU,_⟩ := mem_filter.mp hb
        obtain ⟨hb₀,hbY⟩ := mem_Ioc.mp (mem_filter.mp hbU).1
        have hk : 0<Y/b := Nat.div_pos hbY hb₀
        have hLogk : Real.log ((Y/b:ℕ):ℝ)≤L :=
          Real.log_le_log (by exact_mod_cast hk) (by exact_mod_cast Nat.div_le_self Y b)
        rw [norm_div,Complex.norm_natCast,div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right ((reciprocal_trivial _).trans (by linarith)) (by positivity)
      _ ≤ (2*L)*(C₀*(Y:ℝ)^(-(1/16):ℝ)) := mul_le_mul_of_nonneg_left hLargeWeight (by positivity)
      _ ≤ _ := by
        rw [Real.rpow_neg hY₀.le]
        have hp : ((Y:ℝ)^(1/16:ℝ))⁻¹≤(L^(a+1))⁻¹ :=
          inv_anti₀ (by positivity) hPow
        calc
          _ ≤ (2*L)*(C₀*(L^(a+1))⁻¹) := by gcongr
          _ = _ := by rw [Real.rpow_add hL₀,Real.rpow_one]; field_simp
  rw [restricted_reciprocal_convolution r Y hr]
  refine (norm_sum_le _ _).trans ?_
  rw [←Finset.sum_filter_add_sum_filter_not U (fun b => b≤R)]
  exact (add_le_add hLow hHigh).trans_eq (by dsimp [C]; ring)


end
end GoldbachOrdinaryMobius
end Type2RestrictedMobiusSaving

section Type2B33UniformMobiusWeights

open Finset Filter ArithmeticFunction GoldbachType2SmallDenominator

namespace GoldbachOrdinaryMobius

noncomputable section

private theorem coeff_multiple (q k : ℕ) :
    coeff (q*k) = coeff q*restricted q k := by
  by_cases h : k.Coprime q
  · have hm : coeff.IsMultiplicative := ArithmeticFunction.isMultiplicative_moebius.intCast
    rw [hm.map_mul_of_coprime h.symm]
    simp [restricted,h]
  · have hsf : ¬Squarefree (q*k) := fun hn => h (Nat.coprime_of_squarefree_mul hn).symm
    have hzero : coeff (q*k)=0 := by
      change ((ArithmeticFunction.moebius (q*k):ℤ):ℂ)=0
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf,Int.cast_zero]
    rw [hzero]
    simp [restricted,h]

/-- Reindex the Möbius weight actually used by the B33 near-centre term.
The integer division U/q is retained. -/
theorem moebiusMultiples_reindex (U q : ℕ) (hq : 0<q) :
    (moebiusMultiples U q:ℂ) =
      (coeff q/(q:ℂ))*∑ k ∈ Ioc 0 (U/q), restricted q k/(k:ℂ) := by
  let S := (Icc 1 U).filter (fun d => q∣d)
  have he (d : ℕ) (hd : d∈S) : d/q*q=d := Nat.div_mul_cancel (mem_filter.mp hd).2
  have hInj : Set.InjOn (fun d : ℕ => d/q) (S : Set ℕ) := by
    intro d hd k hk h
    change d/q=k/q at h
    exact (he d hd).symm.trans ((congrArg (fun p => p*q) h).trans (he k hk))
  have hImage : S.image (fun d => d/q) = Ioc 0 (U/q) := by
    ext k
    rw [mem_image,mem_Ioc]
    constructor
    · rintro ⟨d,hd,rfl⟩
      obtain ⟨hd',hdq⟩ := mem_filter.mp hd
      obtain ⟨hd₀,hdU⟩ := mem_Icc.mp hd'
      exact ⟨Nat.div_pos (Nat.le_of_dvd hd₀ hdq) hq,Nat.div_le_div_right hdU⟩
    · rintro ⟨hk₀,hkU⟩
      refine ⟨k*q,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hk₀ hq,?_⟩,dvd_mul_left _ _⟩,?_⟩
      · exact (Nat.le_div_iff_mul_le hq).mp hkU
      · exact Nat.mul_div_cancel k hq
  unfold moebiusMultiples
  change (↑(∑ d∈S, (ArithmeticFunction.moebius d:ℝ)/(d:ℝ)):ℂ) = _
  rw [Complex.ofReal_sum,Finset.mul_sum,←hImage,Finset.sum_image hInj]
  apply sum_congr rfl
  intro d hd
  push_cast
  change coeff d/(d:ℂ) = (coeff q/(q:ℂ))*(restricted q (d/q)/(↑(d/q:ℕ):ℂ))
  have hDen : (d:ℂ)=((d/q:ℕ):ℂ)*(q:ℂ) := by exact_mod_cast (he d hd).symm
  have hNum : coeff d=coeff q*restricted q (d/q) := by
    have h := coeff_multiple q (d/q)
    rw [mul_comm q,he d hd] at h
    exact h
  rw [hDen,hNum,div_mul_div_comm,mul_comm ((d/q:ℕ):ℂ)]

/-- The integer cutoffs used in B33 have a single logarithmic saving, uniform
in every denominator below the n^(1/32) cutoff. -/
theorem b33_moebius_low_denominators (a : ℝ) (ha : 0≤a) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ q : ℕ, 0<q → q≤⌊(n:ℝ)^(1/32:ℝ)⌋₊ →
        |moebiusMultiples ⌊(n:ℝ)^(1/16:ℝ)⌋₊ q| ≤
          (C/(Real.log (n:ℝ))^a)/(q:ℝ) := by
  obtain ⟨A,hA,h⟩ := restricted_reciprocal_log_saving a ha
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  refine ⟨A*64^a,by positivity,?_⟩
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hPow : Tendsto (fun n : ℕ => (n:ℝ)^(1/32:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/32)).comp ht
  have hLog := Real.tendsto_log_atTop.comp ht
  filter_upwards [hPow.eventually (eventually_ge_atTop (max 4 (4*(T:ℝ)))),
    hLog.eventually (eventually_ge_atTop (64*Real.log 4+1:ℝ)),
    eventually_ge_atTop (1:ℕ)] with n hH hL hn
  intro q hq hqB
  let H := (n:ℝ)^(1/32:ℝ)
  let U := ⌊(n:ℝ)^(1/16:ℝ)⌋₊
  let Y := U/q
  let L := Real.log (n:ℝ)
  change max 4 (4*(T:ℝ))≤H at hH
  change 64*Real.log 4+1≤L at hL
  have hL₀ : 0<L := by linarith [Real.log_nonneg (show (1:ℝ)≤4 by norm_num)]
  have hn₀ : (0:ℝ)<n := by exact_mod_cast hn
  have hH₀ : 0<H := Real.rpow_pos_of_pos hn₀ _
  have hH4 : 4≤H := (le_max_left _ _).trans hH
  have hH2 : H^2=(n:ℝ)^(1/16:ℝ) := by
    dsimp [H]
    rw [←Real.rpow_mul_natCast hn₀.le]
    norm_num
  have hQ : (q:ℝ)≤H := (by exact_mod_cast hqB : (q:ℝ)≤⌊H⌋₊).trans (Nat.floor_le hH₀.le)
  have hQ₀ : (0:ℝ)<q := by exact_mod_cast hq
  have hqY : q≤Y := by
    apply (Nat.le_div_iff_mul_le hq).2
    apply (Nat.le_floor_iff (Real.rpow_nonneg hn₀.le _)).2
    push_cast
    rw [←hH2]
    simpa only [pow_two] using pow_le_pow_left₀ hQ₀.le hQ 2
  have hU : H^2/2≤(U:ℝ) := by
    have hnU := Nat.lt_floor_add_one ((n:ℝ)^(1/16:ℝ))
    change (n:ℝ)^(1/16:ℝ)<(U:ℝ)+1 at hnU
    nlinarith only [hH2,hnU,mul_nonneg (show 0≤H-2 by linarith) hH₀.le,hH4]
  have hY' : H/4≤(Y:ℝ) := by
    have he : H/2≤(U:ℝ)/(q:ℝ) := by
      apply (le_div_iff₀ hQ₀).2
      nlinarith only [hU,mul_le_mul_of_nonneg_left hQ hH₀.le]
    have ht := Nat.lt_floor_add_one ((U:ℝ)/(q:ℝ))
    rw [Nat.floor_div_eq_div] at ht
    change (U:ℝ)/(q:ℝ)<(Y:ℝ)+1 at ht
    linarith
  have hTY : T≤Y := by
    have hh := (le_max_right 4 (4*(T:ℝ))).trans hH
    exact_mod_cast (show (T:ℝ)≤Y by linarith)
  have hLogY : L/64≤Real.log (Y:ℝ) := by
    have he := Real.log_le_log (by positivity : 0<H/4) hY'
    rw [Real.log_div hH₀.ne' (by norm_num)] at he
    have hE : Real.log H=(1/32:ℝ)*L := Real.log_rpow hn₀ _
    rw [hE] at he
    linarith
  have hW := hT Y hTY q hq hqY
  change |moebiusMultiples U q|≤_
  rw [←Real.norm_eq_abs,←Complex.norm_real,moebiusMultiples_reindex U q hq,
    norm_mul,norm_div,Complex.norm_natCast]
  have hMq : ‖coeff q‖≤1 := by
    change ‖(ArithmeticFunction.moebius q:ℂ)‖≤1
    rw [Complex.norm_intCast,←Int.cast_abs]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=q))
  calc
    _ ≤ (1/(q:ℝ))*(A/(Real.log (Y:ℝ))^a) :=
      mul_le_mul (div_le_div_of_nonneg_right hMq hQ₀.le) hW (norm_nonneg _) (by positivity)
    _ ≤ (1/(q:ℝ))*(A/(L/64)^a) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_left hA.le (Real.rpow_pos_of_pos (by positivity) _)
      exact Real.rpow_le_rpow (by positivity) hLogY ha
    _ = _ := by
      rw [Real.div_rpow hL₀.le (by norm_num : (0:ℝ)≤64)]
      change _ = ((A*64^a)/L^a)/(q:ℝ)
      field_simp


/-- The exact Ramanujan and short-Möbius coefficient sum in the B33
near-centre main has arbitrary logarithmic saving. This includes
denominator one and is uniform in the upper endpoint. -/
theorem b33_ramanujan_weight_saving (a : ℝ) (ha : 0≤a) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ R : ℕ,
      (∑ q ∈ Icc 1 R, ‖completeRamanujan q n‖ *
        (moebiusMultiples ⌊(n:ℝ)^(1/16:ℝ)⌋₊ q)^2) ≤ C/(Real.log (n:ℝ))^a := by
  let s := (a+1)/2
  obtain ⟨A,hA,hSmall⟩ := b33_moebius_low_denominators s (by dsimp [s]; positivity)
  obtain ⟨B,hB,hτ⟩ := B13BilateralVaughanReductionProof.DyadicMixedB4FinalGrowth.divisor_envelope
  let C := 2*A^2+16*B
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := Real.tendsto_log_atTop.comp ht
  have hDgrow : Tendsto (fun n : ℕ => (n:ℝ)^(1/32:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/32)).comp ht
  have hSmallLog : ∀ᶠ x : ℝ in atTop, ‖Real.log x ^ (a+2)‖≤1*‖x^(3/128:ℝ)‖ :=
    (isLittleO_log_rpow_rpow_atTop (a+2) (by norm_num : (0:ℝ)<3/128)).bound (by norm_num)
  filter_upwards [hSmall,hLog.eventually (eventually_ge_atTop (1:ℝ)),
    hDgrow.eventually (eventually_ge_atTop (2:ℝ)),ht.eventually hSmallLog,
    eventually_ge_atTop (1:ℕ)] with n hSmall hL hGrow hAbs hn
  intro R
  let L := Real.log (n:ℝ)
  let H := (n:ℝ)^(1/32:ℝ)
  let D := ⌊H⌋₊
  let U := ⌊(n:ℝ)^(1/16:ℝ)⌋₊
  change 1≤L at hL
  change 2≤H at hGrow
  have hn₀ : (0:ℝ)<n := by exact_mod_cast hn
  have hn₁ : (1:ℝ)≤n := by exact_mod_cast hn
  have hL₀ : 0<L := zero_lt_one.trans_le hL
  have hH₀ : 0<H := by linarith
  have hD : H/2≤(D:ℝ) := by
    have hd := Nat.lt_floor_add_one H
    change H < (D:ℝ)+1 at hd
    linarith
  have hD₀ : (0:ℝ)<D := (by positivity : 0<H/2).trans_le hD
  have hDpos : 0<D := by exact_mod_cast hD₀
  have hU₁ : 1≤U :=
    (Nat.one_le_floor_iff ((n:ℝ)^(1/16:ℝ))).mpr
      (Real.one_le_rpow hn₁ (by norm_num))
  have hU₀ : 0<U := hU₁
  have hUreal : (0:ℝ)<U := by exact_mod_cast hU₀
  have hDsmall : (D:ℝ)≤n :=
    (Nat.floor_le hH₀.le).trans (by
      dsimp [H]
      simpa using Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num : (1/32:ℝ)≤1))
  have hUsmall : (U:ℝ)≤n :=
    (Nat.floor_le (by positivity : 0≤(n:ℝ)^(1/16:ℝ))).trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num : (1/16:ℝ)≤1))
  have hLD := Real.log_le_log hD₀ hDsmall
  have hLU := Real.log_le_log hUreal hUsmall
  have hUone : (1:ℝ)≤U := by exact_mod_cast hU₀
  have hlogU_nonneg := Real.log_nonneg hUone
  have hQ (q : ℕ) (hq : q∈Icc 1 (min D R)) :
      |moebiusMultiples U q| ≤ (A/L^s)/(q:ℝ) :=
    hSmall q (mem_Icc.mp hq).1 ((mem_Icc.mp hq).2.trans (min_le_left _ _))
  have hmain := near_center_weight_cutoff n D R U (by omega) hDpos (A/L^s) hQ
  have hlow : (A/L^s)^2*(1+Real.log D) ≤ 2*A^2/L^a := by
    calc
      _ ≤ (A/L^s)^2*(2*L) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = _ := by
        have he : (L^s)^2 = L^(a+1) := by
          rw [←Real.rpow_mul_natCast hL₀.le]
          congr 1
          dsimp [s]
          ring
        rw [div_pow,he,Real.rpow_add hL₀,Real.rpow_one]
        field_simp
  have hτ' : (n.divisors.card:ℝ)≤B*(n:ℝ)^(1/128:ℝ) :=
    (hτ n n le_rfl).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)) (by linarith))
  have hRatio : 2*(n.divisors.card:ℝ)/(D:ℝ) ≤ 4*B*(n:ℝ)^(-(3/128):ℝ) := by
    calc
      _ ≤ 2*(B*(n:ℝ)^(1/128:ℝ))/(H/2) :=
        div_le_div₀ (by positivity) (by gcongr) (by positivity) hD
      _ = _ := by
        have hR : (n:ℝ)^(1/128:ℝ)/H=(n:ℝ)^(-(3/128):ℝ) := by
          dsimp [H]
          rw [←Real.rpow_sub hn₀]
          congr 1
          ring
        rw [show 2*(B*(n:ℝ)^(1/128:ℝ))/(H/2) =
          4*B*((n:ℝ)^(1/128:ℝ)/H) by ring,hR]
  have hPow : L^(a+2)≤(n:ℝ)^(3/128:ℝ) := by
    change ‖L^(a+2)‖≤1*‖(n:ℝ)^(3/128:ℝ)‖ at hAbs
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hL₀.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn₀.le _),one_mul] using hAbs
  have hTail : (1+Real.log U)^2*(2*(n.divisors.card:ℝ)/(D:ℝ))≤16*B/L^a := by
    have hlog2 : (1+Real.log U)^2≤(2*L)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc
      _ ≤ (2*L)^2*(4*B*(n:ℝ)^(-(3/128):ℝ)) :=
        mul_le_mul hlog2 hRatio (by positivity) (by positivity)
      _ ≤ (2*L)^2*(4*B*(L^(a+2))⁻¹) := by
        rw [Real.rpow_neg hn₀.le]
        have hInv := inv_anti₀ (Real.rpow_pos_of_pos hL₀ (a+2)) hPow
        gcongr
      _ = _ := by
        rw [Real.rpow_add hL₀,Real.rpow_two]
        field_simp
        ring
  change _≤C/L^a
  exact hmain.trans ((add_le_add hlow hTail).trans_eq (by dsimp [C]; ring))


end
end GoldbachOrdinaryMobius
end Type2B33UniformMobiusWeights

section Type2B33SignedCentreMain

open Finset MeasureTheory Filter GoldbachTransitionSquare
open GoldbachType2FareyShellEnergy GoldbachType2GeometricChord GoldbachType2SmallDenominator
open B13BilateralVaughanReductionProof
open scoped Interval

namespace GoldbachType2B33SignedCentre

noncomputable section

private theorem phase_norm (x : ℝ) : ‖GoldbachTransitionSquare.phase x‖=1 := by
  unfold GoldbachTransitionSquare.phase
  exact Complex.norm_exp_ofReal_mul_I _

/-- The sign in the Fourier coefficient and the identification of the two
endpoints at denominator one are accounted for in the exact numerator sum. -/
theorem numerator_sum_norm (n q : ℕ) (hq : 0<q) :
    ‖∑ a ∈ reduced q, GoldbachTransitionSquare.phase (-(n:ℝ)*((a:ℝ)/(q:ℝ)))‖ =
      ‖completeRamanujan q n‖ := by
  by_cases h : q=1
  · subst q
    have he : reduced 1 = {0} := by decide
    rw [he,sum_singleton,phase_norm,completeRamanujan]
    simp
  · have hq' : 1<q := by omega
    have hn :
        (∑ a ∈ reduced q, GoldbachTransitionSquare.phase (-(n:ℝ)*((a:ℝ)/(q:ℝ)))) =
          DyadicMixedB4ArcCenters.ramanujan q (-(n:ℤ)) := by
      rw [DyadicMixedB4ArcCenters.ramanujan,
        DyadicMixedB4Ramanujan.numSet_eq_coprime_filter hq']
      unfold reduced
      apply sum_congr rfl
      intro a ha
      push_cast
      rfl
    rw [hn,completeRamanujan,ite_eq_right h]
    exact DyadicMixedB4Ramanujan.norm_ramanujan_neg q (n:ℤ)

def translatedMain (n R : ℕ) (w : ℕ → ℝ) (F : ℕ → ℝ → ℂ) : ℂ :=
  ∑ q ∈ Icc 1 R,
    ∑ a ∈ reduced q,
      ∫ β in -(w q)..(w q),
        ((moebiusMultiples ⌊(n:ℝ)^(1/16:ℝ)⌋₊ q:ℝ):ℂ)^2 *
          F q β * GoldbachTransitionSquare.phase (-(n:ℝ)*((a:ℝ)/(q:ℝ)+β))

def centreIntegral (n : ℕ) (w : ℕ → ℝ) (F : ℕ → ℝ → ℂ) (q : ℕ) : ℂ :=
  ∫ β in -(w q)..(w q), F q β*GoldbachTransitionSquare.phase (-(n:ℝ)*β)

theorem translated_main_le (n R : ℕ) (w : ℕ → ℝ) (F : ℕ → ℝ → ℂ) {H : ℝ}
    (h : ∀ q ∈ Icc 1 R, ‖centreIntegral n w F q‖≤H) :
    ‖translatedMain n R w F‖≤
      H*(∑ q ∈ Icc 1 R, ‖completeRamanujan q n‖*
          (moebiusMultiples ⌊(n:ℝ)^(1/16:ℝ)⌋₊ q)^2) := by
  unfold translatedMain
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro q hq
  let P := moebiusMultiples ⌊(n:ℝ)^(1/16:ℝ)⌋₊ q
  let A (a : ℕ) := GoldbachTransitionSquare.phase (-(n:ℝ)*((a:ℝ)/(q:ℝ)))
  let V := centreIntegral n w F q
  have he (a : ℕ) :
      (∫ β in -(w q)..(w q), (P:ℂ)^2 * F q β *
        GoldbachTransitionSquare.phase (-(n:ℝ)*((a:ℝ)/(q:ℝ)+β))) =
        A a*((P:ℂ)^2*V) := by
    unfold V centreIntegral
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro β _
    dsimp only
    rw [mul_add,GoldbachType2GeometricChord.phase_add]
    unfold A
    ring
  have hs :
      (∑ a ∈ reduced q, ∫ β in -(w q)..(w q), (P:ℂ)^2 * F q β *
        GoldbachTransitionSquare.phase (-(n:ℝ)*((a:ℝ)/(q:ℝ)+β))) =
        (∑ a ∈ reduced q, A a)*((P:ℂ)^2*V) := by
    rw [Finset.sum_mul]
    exact sum_congr rfl fun a _ => he a
  change ‖∑ a ∈ reduced q, ∫ β in -(w q)..(w q), (P:ℂ)^2 * F q β *
    GoldbachTransitionSquare.phase (-(n:ℝ)*((a:ℝ)/(q:ℝ)+β))‖ ≤ _
  rw [hs]
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hA : ‖∑ a ∈ reduced q, A a‖=‖completeRamanujan q n‖ :=
    numerator_sum_norm n q (mem_Icc.mp hq).1
  rw [hA]
  calc
    _ ≤ ‖completeRamanujan q n‖*(P^2*H) := by gcongr; exact h q hq
    _ = _ := by ring

/-- Once the continuous packet product has its ordinary logarithmic mass
bound, the signed near-centre main is sublinear with any logarithmic
saving. The Fourier coefficient and the denominator sum are exact. -/
theorem signed_centre_main_saving (a : ℝ) (ha : 0≤a)
    (w : ℕ → ℕ → ℝ) (F : ℕ → ℕ → ℝ → ℂ) (R : ℕ → ℕ)
    {A : ℝ} (hA : 0<A)
    (h : ∀ᶠ n : ℕ in atTop, ∀ q∈Icc 1 (R n),
      ‖centreIntegral n (w n) (F n) q‖≤A*n*(Real.log (n:ℝ))^4) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      ‖translatedMain n (R n) (w n) (F n)‖ ≤ C*n/(Real.log (n:ℝ))^a := by
  obtain ⟨B,hB,hWeights⟩ := GoldbachOrdinaryMobius.b33_ramanujan_weight_saving (a+4) (by positivity)
  refine ⟨A*B,by positivity,?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h,hWeights,hLog.eventually (eventually_ge_atTop (1:ℝ))] with n hn hW hLn
  let L := Real.log (n:ℝ)
  have hL : 0<L := zero_lt_one.trans_le hLn
  calc
    _ ≤ _ := translated_main_le n (R n) (w n) (F n) hn
    _ ≤ (A*(n:ℝ)*L^4)*(B/L^(a+4)) :=
      mul_le_mul_of_nonneg_left (hW (R n)) (by positivity)
    _ = _ := by
      change _ = A*B*(n:ℝ)/L^a
      rw [Real.rpow_add hL,Real.rpow_ofNat]
      field_simp


end
end GoldbachType2B33SignedCentre
end Type2B33SignedCentreMain

section Type2B33ContinuousMainMass

open Finset MeasureTheory Filter GoldbachTransitionSquare
open GoldbachType2CentralDeepBound GoldbachType2B33SignedCentre
open scoped Interval

namespace GoldbachType2B33ContinuousMain

noncomputable section

private theorem phase_norm (x : ℝ) : ‖phase x‖=1 := by
  unfold phase
  exact Complex.norm_exp_ofReal_mul_I _

private theorem integral_phase_length (z a b : ℝ) (hab : a≤b) :
    ‖∫ t in a..b, phase (z*t)‖≤b-a := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=a) (b:=b) (f:=fun t => phase (z*t)) (C:=1)
    (fun t _ => le_of_eq (phase_norm (z*t)))
  simpa only [one_mul,abs_of_nonneg (sub_nonneg.mpr hab)] using h

private theorem integral_phase_inverse {z : ℝ} (hz : z≠0) (a b : ℝ) :
    ‖∫ t in a..b, phase (z*t)‖≤|z|⁻¹ := by
  let c : ℂ := ((2*Real.pi*z:ℝ):ℂ)*Complex.I
  have hc₀ : c≠0 := by
    apply mul_ne_zero _ Complex.I_ne_zero
    exact_mod_cast mul_ne_zero (mul_ne_zero (by norm_num : (2:ℝ)≠0) Real.pi_ne_zero) hz
  have hf (t : ℝ) : phase (z*t)=Complex.exp (c*(t:ℂ)) := by
    unfold phase c
    congr 1
    push_cast
    ring
  have hnorm : ‖c‖=2*Real.pi*|z| := by
    unfold c
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_of_pos (by positivity : 0<2*Real.pi)]
  simp_rw [hf]
  rw [integral_exp_mul_complex hc₀,←hf b,←hf a,norm_div,hnorm]
  have hz₀ := abs_pos.mpr hz
  calc
    _ ≤ (2:ℝ)/(2*Real.pi*|z|) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (norm_sub_le _ _).trans_eq (by rw [phase_norm,phase_norm]; norm_num)
    _ ≤ _ := by
      apply (div_le_iff₀ (by positivity : 0<2*Real.pi*|z|)).2
      rw [show |z|⁻¹*(2*Real.pi*|z|) = 2*Real.pi by field_simp]
      linarith [Real.pi_gt_three]

private theorem folded_tail_mass (c w : ℝ) (hc : 0<c) (hw : 0≤w) :
    (∫ β in -w..w, (c+|β|)^(-2:ℝ)) ≤ 2/c := by
  let f (β : ℝ) := (c+|β|)^(-2:ℝ)
  have hC : Continuous f := by
    unfold f
    apply Continuous.rpow_const (continuous_const.add continuous_abs)
    intro x
    left
    exact (add_pos_of_pos_of_nonneg hc (abs_nonneg x)).ne'
  have hneg : (∫ β in -w..(0:ℝ), f β) = ∫ β in 0..w, f β := by
    have h := intervalIntegral.integral_comp_neg (a:=(0:ℝ)) (b:=w) f
    have he : ∀ x, f (-x)=f x := by intro x; simp [f]
    simpa only [neg_zero,he] using h.symm
  have hpos : (∫ β in (0:ℝ)..w, f β) ≤ 1/c := by
    have hEq : (∫ β in (0:ℝ)..w, f β) = ∫ x in c..(c+w), x^(-2:ℝ) := by
      calc
        _ = ∫ β in (0:ℝ)..w, (c+β)^(-2:ℝ) := by
          apply intervalIntegral.integral_congr
          intro β hβ
          have hb : 0≤β := (Set.mem_Icc.mp (by simpa [Set.uIcc_of_le hw] using hβ)).1
          simp [f,abs_of_nonneg hb]
        _ = _ := by
          simpa only [add_zero] using
            (intervalIntegral.integral_comp_add_left (a:=(0:ℝ)) (b:=w) (fun x : ℝ => x^(-2:ℝ)) c)
    rw [hEq,integral_rpow (Or.inr ⟨by norm_num,?_⟩)]
    · have hcw : 0<c+w := by linarith
      norm_num only [show (-2:ℝ)+1= -1 by norm_num,Real.rpow_neg_one,div_neg,div_one,one_div]
      linarith [show 0≤(c+w)⁻¹ by positivity]
    · rw [Set.uIcc_of_le (by linarith : c≤c+w)]
      intro h
      exact (not_le_of_gt hc) (Set.mem_Icc.mp h).1
  change (∫ β in -w..w, f β)≤2/c
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (hC.intervalIntegrable (μ:=volume) (-w) 0) (hC.intervalIntegrable (μ:=volume) 0 w),hneg]
  calc
    _ ≤ 1/c+1/c := add_le_add hpos hpos
    _ = _ := by ring

def retained (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun p => p.Prime ∧ ⌊(n:ℝ)^(1/4:ℝ)⌋₊<p)

def wave (n p : ℕ) (β : ℝ) : ℂ :=
  let B := cutoffB n
  let C := min (centralEnd n) (n/p)
  if B≤C then (Real.log (p:ℝ):ℂ)*∫ t in (B:ℝ)..(C:ℝ), phase ((p:ℝ)*β*t)
  else 0

def product (n : ℕ) (β : ℝ) : ℂ :=
  ∑ p ∈ retained n, ∑ q ∈ (retained n).erase p, wave n p β * wave n q β

private theorem continuous_wave (n p : ℕ) : Continuous (wave n p) := by
  unfold wave
  dsimp only
  split_ifs
  · apply continuous_const.mul
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold phase
    fun_prop
  · exact continuous_const

theorem continuous_product (n : ℕ) : Continuous (product n) := by
  unfold product
  exact continuous_finsetSum _ (fun p _ =>
    continuous_finsetSum _ (fun q _ => (continuous_wave n p).mul (continuous_wave n q)))

private theorem wave_envelope (n p : ℕ) (hn : 0<n) (hp : 1≤p) (β : ℝ) :
    ‖wave n p β‖ ≤ (2/((n:ℝ)⁻¹+|β|))*(Real.log (p:ℝ)/(p:ℝ)) := by
  let c := (n:ℝ)⁻¹
  have hn₀ : (0:ℝ)<n := by exact_mod_cast hn
  have hp₀ : (0:ℝ)<p := by exact_mod_cast hp
  have hpl : 0≤Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  have hden : 0<c+|β| := add_pos_of_pos_of_nonneg (inv_pos.mpr hn₀) (abs_nonneg _)
  have habs : 0≤|β| := abs_nonneg _
  unfold wave
  dsimp only
  split_ifs with hC
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hpl]
    have hBound : ‖∫ t in (cutoffB n:ℝ)..((min (centralEnd n) (n/p):ℕ):ℝ),
        phase ((p:ℝ)*β*t)‖ ≤
        (2/(c+|β|))/(p:ℝ) := by
      by_cases h : |β|≤c
      · have hc : (n:ℝ)≤2/(c+|β|) := by
          apply (le_div_iff₀ hden).2
          have hi : (n:ℝ)*c=1 := mul_inv_cancel₀ hn₀.ne'
          nlinarith [mul_le_mul_of_nonneg_left h hn₀.le]
        refine (integral_phase_length _ _ _ (by exact_mod_cast hC)).trans ?_
        refine le_trans ?_ (div_le_div_of_nonneg_right hc hp₀.le)
        have ht : ((n/p:ℕ):ℝ)≤(n:ℝ)/(p:ℝ) := by
          rw [←Nat.floor_div_eq_div (K:=ℝ)]
          exact Nat.floor_le (by positivity)
        exact (sub_le_self _ (by positivity)).trans
          ((by exact_mod_cast min_le_right (centralEnd n) (n/p) :
            ((min (centralEnd n) (n/p):ℕ):ℝ)≤(n/p:ℕ)).trans ht)
      · have hh : c < |β| := lt_of_not_ge h
        have hβ₀ : 0 < |β| := (inv_pos.mpr hn₀).trans hh
        have hβ : β≠0 := abs_pos.mp hβ₀
        have hs := integral_phase_inverse (mul_ne_zero hp₀.ne' hβ) (cutoffB n:ℝ)
          ((min (centralEnd n) (n/p):ℕ):ℝ)
        refine hs.trans ?_
        rw [abs_mul,abs_of_pos hp₀, mul_inv_rev,div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply (le_div_iff₀ hden).2
        have hi : |β|⁻¹ * |β| = 1 := inv_mul_cancel₀ hβ₀.ne'
        nlinarith [mul_le_mul_of_nonneg_left hh.le (inv_nonneg.mpr hβ₀.le)]
    exact (mul_le_mul_of_nonneg_left hBound hpl).trans_eq (by
      change Real.log (p:ℝ)*(2/(c+|β|)/(p:ℝ)) =
        (2/(c+|β|))*(Real.log (p:ℝ)/(p:ℝ))
      ring)
  · simp only [norm_zero]
    exact mul_nonneg (div_nonneg (by norm_num) hden.le) (div_nonneg hpl hp₀.le)

theorem total_wave_envelope (n : ℕ) (hn : 0<n) (hL : 1≤Real.log (n:ℝ)) (β : ℝ) :
    (∑ p ∈ retained n, ‖wave n p β‖) ≤
      4*(Real.log (n:ℝ))^2/((n:ℝ)⁻¹+|β|) := by
  let L := Real.log (n:ℝ)
  let c := (n:ℝ)⁻¹
  have hn₀ : (0:ℝ)<n := by exact_mod_cast hn
  have hden : 0<c+|β| := add_pos_of_pos_of_nonneg (inv_pos.mpr hn₀) (abs_nonneg _)
  have hs : retained n⊆Icc 1 n := filter_subset _ _
  have hH : (∑ p ∈ retained n, Real.log (p:ℝ)/(p:ℝ)) ≤ 2*L^2 := by
    calc
      _ ≤ ∑ p ∈ retained n, L*((p:ℝ)⁻¹) := by
        apply sum_le_sum
        intro p hp
        have hp' := mem_Icc.mp (hs hp)
        rw [div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact Real.log_le_log (by exact_mod_cast hp'.1) (by exact_mod_cast hp'.2)
      _ = L*(∑ p∈retained n, (p:ℝ)⁻¹) := (Finset.mul_sum ..).symm
      _ ≤ L*(1+L) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
        simpa only [L,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
          harmonic_le_one_add_log n
      _ ≤ _ := by
        nlinarith only [mul_nonneg (show 0≤L by linarith) (show 0≤L-1 by linarith)]
  calc
    _ ≤ ∑ p ∈ retained n, (2/(c+|β|))*(Real.log (p:ℝ)/(p:ℝ)) :=
      sum_le_sum (fun p hp => wave_envelope n p hn (mem_Icc.mp (hs hp)).1 β)
    _ ≤ (2/(c+|β|))*(2*L^2) := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hH (by positivity)
    _ = _ := by change _ = 4*L^2/(c+|β|); ring

private theorem product_envelope (n : ℕ) (hn : 0<n) (hL : 1≤Real.log (n:ℝ)) (β : ℝ) :
    ‖product n β‖ ≤ 16*(Real.log (n:ℝ))^4*((n:ℝ)⁻¹+|β|)^(-2:ℝ) := by
  let L := Real.log (n:ℝ)
  let S := retained n
  let C := (n:ℝ)⁻¹+|β|
  have hn₀ : (0:ℝ)<n := by exact_mod_cast hn
  have hC : 0<C := add_pos_of_pos_of_nonneg (inv_pos.mpr hn₀) (abs_nonneg _)
  have h0 : 0≤∑ p ∈ S, ‖wave n p β‖ := sum_nonneg (fun _ _ => norm_nonneg _)
  have hSum : (∑ p ∈ S, ‖wave n p β‖) ≤ 4*L^2/C := total_wave_envelope n hn hL β
  calc
    _ ≤ ∑ p ∈ S, ∑ q ∈ S, ‖wave n p β‖*‖wave n q β‖ := by
      unfold product
      refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
      refine (norm_sum_le _ _).trans ?_
      simp_rw [norm_mul]
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)
    _ = (∑ p ∈ S, ‖wave n p β‖)^2 := by rw [pow_two,Finset.sum_mul_sum]
    _ ≤ (4*L^2/C)^2 := pow_le_pow_left₀ h0 hSum 2
    _ = _ := by
      change _ = 16*L^4*C^(-2:ℝ)
      rw [Real.rpow_neg hC.le,Real.rpow_two]
      ring

/-- Absolute mass of the actual continuous distinct-prime packet product.
It is uniform in the chosen nonnegative window and does not use any
cancellation in the packet labels. -/
theorem actual_centre_mass (n q : ℕ) (hn : 0<n) (hL : 1≤Real.log (n:ℝ))
    (w : ℕ→ℝ) (hw : 0≤w q) :
    ‖centreIntegral n w (fun _ => product n) q‖ ≤
      32*(n:ℝ)*(Real.log (n:ℝ))^4 := by
  let L := Real.log (n:ℝ)
  let c := (n:ℝ)⁻¹
  let V (β : ℝ) := product n β*phase (-(n:ℝ)*β)
  have hn₀ : (0:ℝ)<n := by exact_mod_cast hn
  have hc : 0<c := inv_pos.mpr hn₀
  have hv : Continuous V := by
    have hPhase : Continuous (fun β : ℝ => phase (-(n:ℝ)*β)) := by unfold phase; fun_prop
    exact (continuous_product n).mul hPhase
  have he : Continuous (fun β => 16*L^4*(c+|β|)^(-2:ℝ)) := by
    apply continuous_const.mul
    apply Continuous.rpow_const (continuous_const.add continuous_abs)
    intro x
    left
    exact (add_pos_of_pos_of_nonneg hc (abs_nonneg x)).ne'
  have hab : -(w q)≤w q := by linarith
  change ‖∫ β in -(w q)..w q, V β‖ ≤ _
  calc
    _ ≤ ∫ β in -(w q)..w q, ‖V β‖ := intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ β in -(w q)..w q, 16*L^4*(c+|β|)^(-2:ℝ) := by
      apply intervalIntegral.integral_mono hab (hv.norm.intervalIntegrable _ _) (he.intervalIntegrable _ _)
      intro x
      change ‖product n x*phase (-(n:ℝ)*x)‖≤_
      rw [norm_mul,phase_norm,mul_one]
      exact product_envelope n hn hL x
    _ ≤ 16*L^4*(2/c) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (folded_tail_mass c (w q) hc hw) (by positivity)
    _ = _ := by
      change _ = 32*(n:ℝ)*L^4
      unfold c
      simp [div_eq_mul_inv]
      ring

/-- The exact signed main for B33 has arbitrary logarithmic saving, for all
nonnegative near-centre half-widths. -/
theorem actual_signed_centre_main (a : ℝ) (ha : 0≤a)
    (w : ℕ→ℕ→ℝ) (R : ℕ→ℕ) (hw : ∀ n q : ℕ, 0≤w n q) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
       ‖translatedMain n (R n) (w n) (fun _ => product n)‖ ≤
         C*(n:ℝ)/(Real.log (n:ℝ))^a := by
  apply signed_centre_main_saving a ha w (fun n _ => product n) R (A:=32) (by norm_num)
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [he.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_ge_atTop (1:ℕ)] with n hnL hn
  intro q _
  exact actual_centre_mass n q hn hnL (w n) (hw _ _)


end
end GoldbachType2B33ContinuousMain
end Type2B33ContinuousMainMass

section Type2B33NearCentreError

open Finset Filter MeasureTheory GoldbachTransitionSquare GoldbachType2CentralDeepBound
open GoldbachType2B33ContinuousMain GoldbachType2SmallDenominator
open GoldbachType2SignedSparse (centralRow)
open scoped Interval

namespace GoldbachType2B33NearCentre

noncomputable section

def actualCross (n : ℕ) (t : ℝ) : ℂ :=
  ∑ p∈retained n, ∑ q∈(retained n).erase p, centralRow n p t*centralRow n q t

/-- The off-diagonal sum equals the square minus the equal-prime terms,
with precisely the retained-prime cutoff of the frozen statement. -/
theorem actual_cross_identity (n : ℕ) (t : ℝ) :
    actualCross n t =
      (∑ p∈retained n, centralRow n p t)*(∑ p∈retained n, centralRow n p t) -
        ∑ p∈retained n, centralRow n p t*centralRow n p t := by
  rw [Finset.sum_mul_sum]
  have h (p : ℕ) (hp : p∈retained n) :
      (∑ q∈retained n, centralRow n p t*centralRow n q t) =
      (∑ q∈(retained n).erase p, centralRow n p t*centralRow n q t)+centralRow n p t*centralRow n p t :=
    (Finset.sum_erase_add _ (fun q => centralRow n p t*centralRow n q t) hp).symm
  rw [sum_congr rfl h,Finset.sum_add_distrib,add_sub_cancel_right,actualCross]

private theorem no_interval (n p : ℕ) (h : min (centralEnd n) (n/p)≤cutoffB n)
    (t : ℝ) : centralRow n p t=0 := by
  rw [GoldbachType2SignedSparse.centralRow_frozen]
  apply sum_eq_zero
  intro a ha
  have haN := Nat.le_of_lt_succ (mem_range.mp ha)
  have h' : ¬(cutoffB n<a ∧ a≤GoldbachType2ActualDiagonal.centralEnd n ∧ cutoffU n<p) := by
    intro hc
    exact (not_lt_of_ge ((le_min hc.2.1 haN).trans h)) hc.1
  rw [ite_eq_right h',zero_mul]

private theorem empty_continuous (n p : ℕ) (h : min (centralEnd n) (n/p)≤cutoffB n)
    (β : ℝ) : wave n p β=0 := by
  unfold wave
  dsimp only
  by_cases hb : cutoffB n ≤ min (centralEnd n) (n/p)
  · rw [ite_eq_left hb,le_antisymm hb h,intervalIntegral.integral_same,mul_zero]
  · rw [ite_eq_right hb]

private theorem interval_empty_above (n p : ℕ) (hn : 1≤n) (hp : 0<p)
    (h : centralEnd n<p) : min (centralEnd n) (n/p)≤cutoffB n := by
  by_contra! hb
  let b := min (centralEnd n) (n/p)
  have hb₀ : 0<b := (Nat.zero_le (cutoffB n)).trans_lt hb
  have hbP : b*p≤n := (Nat.le_div_iff_mul_le hp).mp (min_le_right _ _)
  have hpN : p≤n/b := (Nat.le_div_iff_mul_le hb₀).mpr (by simpa [mul_comm] using hbP)
  exact (not_le_of_gt h) (hpN.trans (cofactor_le_centralEnd hn hb))

def aggregateError (n q : ℕ) : ℝ :=
  (Real.pi+2)*(cutoffU n:ℝ)*(centralEnd n:ℝ)*(q:ℝ)*Real.log (n:ℝ)

/-- Pointwise error for the exact distinct-prime product near a rational
centre. The factor carrying the Möbius cancellation is left intact. -/
theorem near_centre_product_error (n q a : ℕ) (hn : 1≤n)
    (hL : 1≤Real.log (n:ℝ)) (hq : 0<q)
    (hqB : q≤⌊(n:ℝ)^(1/8:ℝ)⌋₊) (ha : a.Coprime q) {β : ℝ}
    (hβ : ∀ d∈Icc 1 (cutoffU n), ∀ p≤centralEnd n,
      |((d*p:ℕ):ℝ)*β|≤1/(2*(q:ℝ))) :
    let b := moebiusMultiples (cutoffU n) q
    ‖actualCross n ((a:ℝ)/(q:ℝ)+β) - (b:ℂ)^2*product n β‖≤
      2 * |b| * (4*(n:ℝ)*(Real.log (n:ℝ))^2)*aggregateError n q+(aggregateError n q)^2 := by
  intro b
  let S := retained n
  let U := cutoffU n
  let A := centralEnd n
  let t := (a:ℝ)/(q:ℝ)+β
  let x (p : ℕ) := centralRow n p t
  let y (p : ℕ) := -(b:ℂ)*wave n p β
  let L := Real.log (n:ℝ)
  let E := aggregateError n q
  have hnR : (1:ℝ)≤n := by exact_mod_cast hn
  have hn₀ : (0:ℝ)<n := zero_lt_one.trans_le hnR
  have hUp : U≤⌊(n:ℝ)^(1/4:ℝ)⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num))
  have hqP : q≤⌊(n:ℝ)^(1/4:ℝ)⌋₊ :=
    hqB.trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)))
  have hErr (p : ℕ) (hp : p∈S) (hpA : p≤A) :
      ‖x p-y p‖≤(Real.pi+2)*(U:ℝ)*(q:ℝ)*L := by
    have hpr := (mem_filter.mp hp).2.1
    have hpl := (mem_filter.mp hp).2.2
    have hpN := (mem_Icc.mp (mem_filter.mp hp).1).2
    have hLogP : Real.log (p:ℝ)≤L :=
      Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hpN)
    by_cases hI : cutoffB n ≤ min (centralEnd n) (n/p)
    · have he := packet_model n p q a hn hpr (hUp.trans_lt hpl) hpA hq (hqP.trans_lt hpl)
        ha hI (fun d hd => hβ d hd p hpA)
      dsimp only at he
      have hx : x p-y p =
          centralRow n p t+(b:ℂ)*(Real.log (p:ℝ):ℂ)*
            (∫ u in (cutoffB n:ℝ)..((min (centralEnd n) (n/p):ℕ):ℝ), phase ((p:ℝ)*β*u)) := by
        unfold x y wave
        dsimp only
        rw [ite_eq_left hI]
        ring
      rw [hx]
      exact he.trans (mul_le_mul_of_nonneg_left hLogP (by positivity))
    · have hEmpty := le_of_lt (lt_of_not_ge hI)
      dsimp only [x,y]
      rw [no_interval n p hEmpty,empty_continuous n p hEmpty,mul_zero,sub_zero,norm_zero]
      positivity
  have hAbove (p : ℕ) (hp : p∈S) (hpA : ¬p≤A) : x p-y p=0 := by
    have hpr := (mem_filter.mp hp).2.1
    have hEmpty := interval_empty_above n p hn hpr.pos (Nat.lt_of_not_ge hpA)
    dsimp only [x,y]
    rw [no_interval n p hEmpty,empty_continuous n p hEmpty,mul_zero,sub_zero]
  have hAllE : (∑ p∈S, ‖x p-y p‖)≤E := by
    let S₀ := S.filter (fun p => p≤A)
    have hSame : (∑ p∈S, ‖x p-y p‖)=(∑ p∈S₀, ‖x p-y p‖) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro p hp hp'
      have he : ¬p≤A := fun h => hp' (mem_filter.mpr ⟨hp,h⟩)
      rw [hAbove p hp he,norm_zero]
    have hcard : S₀.card≤A := by
      have hsub : S₀⊆Icc 1 A := by
        intro p hp
        exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1).1,
          (mem_filter.mp hp).2⟩
      simpa using card_le_card hsub
    rw [hSame]
    calc
      _ ≤ ∑ _p∈S₀, (Real.pi+2)*(U:ℝ)*(q:ℝ)*L :=
        sum_le_sum (fun p hp => hErr p (mem_filter.mp hp).1 (mem_filter.mp hp).2)
      _ ≤ (A:ℝ)*((Real.pi+2)*(U:ℝ)*(q:ℝ)*L) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = _ := by unfold E aggregateError; unfold L U A; ring
  have hAllY : (∑ p∈S, ‖y p‖) ≤ |b| * (4*(n:ℝ)*L^2) := by
    have hTotal := total_wave_envelope n (Nat.zero_lt_succ 0 |>.trans_le hn) hL β
    have hbWave : (∑ p∈S, ‖wave n p β‖)≤4*(n:ℝ)*L^2 := by
      refine hTotal.trans ?_
      have hc : 0<(n:ℝ)⁻¹+|β| := by positivity
      apply (div_le_iff₀ hc).2
      have hi : (n:ℝ)*(n:ℝ)⁻¹=1 := mul_inv_cancel₀ hn₀.ne'
      nlinarith only [hi,show 0≤4*(n:ℝ)*L^2*|β| by positivity]
    simp only [y,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hbWave (abs_nonneg _)
  have hYeq :
      (∑ p∈S, ∑ q∈S.erase p, y p*y q) = (b:ℂ)^2*product n β := by
    unfold product
    change _ = (b:ℂ)^2*(∑ p∈S, ∑ q∈S.erase p, wave n p β*wave n q β)
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro p _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro q _
    unfold y
    ring
  rw [←hYeq]
  refine (product_replacement S x y).trans ?_
  apply add_le_add
  · calc
      _ ≤ (2*(|b| * (4*(n:ℝ)*L^2)))*E :=
        mul_le_mul (mul_le_mul_of_nonneg_left hAllY (show (0:ℝ)≤2 by norm_num)) hAllE
          (sum_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
      _ = _ := by unfold L E; ring
  · exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => norm_nonneg _)) hAllE 2


end
end GoldbachType2B33NearCentre
end Type2B33NearCentreError

section Type2B33NearCentreIntegral

open Finset Filter MeasureTheory GoldbachTransitionSquare GoldbachType2CentralDeepBound
open GoldbachType2FareyShellEnergy GoldbachType2B33ContinuousMain GoldbachType2B33SignedCentre
  GoldbachType2SmallDenominator
open scoped Interval

namespace GoldbachType2B33NearCentre

noncomputable section

def nearWidth (n q : ℕ) : ℝ := (n:ℝ)^(-(6/7):ℝ)/(q:ℝ)

def nearSum (n : ℕ) : ℂ :=
  ∑ q ∈ Icc 1 ⌊(n:ℝ)^(1/8:ℝ)⌋₊, ∑ a ∈ reduced q,
    ∫ β in -(nearWidth n q)..(nearWidth n q),
      actualCross n ((a:ℝ)/(q:ℝ)+β)*phase (-(n:ℝ)*((a:ℝ)/(q:ℝ)+β))

private theorem width_nonneg (n q : ℕ) : 0≤nearWidth n q := by
  unfold nearWidth
  positivity

private theorem norm_phase (t : ℝ) : ‖phase t‖=1 := by
  unfold phase
  exact Complex.norm_exp_ofReal_mul_I _

theorem continuous_actualCross (n : ℕ) : Continuous (actualCross n) := by
  have hc (p : ℕ) : Continuous (GoldbachType2SignedSparse.centralRow n p) := by
    change Continuous (fun t => GoldbachType2SignedSparse.centralRow n p t)
    simp_rw [GoldbachType2SignedSparse.centralRow_frozen]
    apply continuous_finsetSum
    intro a ha
    refine continuous_const.mul ?_
    unfold phase
    fun_prop
  unfold actualCross
  exact continuous_finsetSum _ (fun p _ =>
    continuous_finsetSum _ (fun q _ => (hc p).mul (hc q)))

private theorem outer_product_bound (n d p : ℕ) (hn : 1≤n)
    (hd : d≤cutoffU n) (hp : p≤centralEnd n) :
    ((d*p:ℕ):ℝ)≤(n:ℝ)^(35/48:ℝ) := by
  have hd' : (d:ℝ)≤(n:ℝ)^(1/16:ℝ) :=
    (by exact_mod_cast hd : (d:ℝ)≤cutoffU n).trans (Nat.floor_le (by positivity))
  have hp' : (p:ℝ)≤(n:ℝ)^(2/3:ℝ) :=
    (by exact_mod_cast hp : (p:ℝ)≤centralEnd n).trans (Nat.floor_le (by positivity))
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  rw [Nat.cast_mul]
  calc
    _ ≤ (n:ℝ)^(1/16:ℝ)*(n:ℝ)^(2/3:ℝ) := by gcongr
    _ = _ := by rw [←Real.rpow_add hn',show 1/16+2/3=(35/48:ℝ) by norm_num]

private theorem point_error_budget (n q a : ℕ) (hn : 1≤n)
    (hL : 1≤Real.log (n:ℝ)) (hq : 0<q) (hqB : q≤⌊(n:ℝ)^(1/8:ℝ)⌋₊)
    (ha : a.Coprime q) (η : ℝ) (hη : |η|≤nearWidth n q)
    (hmargin : (n:ℝ)^(-(43/336):ℝ)≤1/2) :
    let K := Real.pi+2
    ‖actualCross n ((a:ℝ)/(q:ℝ)+η) -
        (moebiusMultiples (cutoffU n) q:ℂ)^2*product n η‖≤
      (16*K+K^2)*(n:ℝ)^(83/48:ℝ)*(Real.log (n:ℝ))^4 := by
  intro K
  let L := Real.log (n:ℝ)
  let U := cutoffU n
  let A := centralEnd n
  let E := aggregateError n q
  let b := moebiusMultiples U q
  have hn₁ : (1:ℝ)≤n := by exact_mod_cast hn
  have hn₀ : (0:ℝ)<n := zero_lt_one.trans_le hn₁
  have hq₀ : (0:ℝ)<q := by exact_mod_cast hq
  have hK : 0≤K := by positivity
  have hU : 1≤U := (Nat.one_le_floor_iff ((n:ℝ)^(1/16:ℝ))).mpr
    (Real.one_le_rpow hn₁ (by norm_num))
  have hU₀ : (0:ℝ)<U := by exact_mod_cast (show 0<U from hU)
  have hUn : (U:ℝ)≤n := (Nat.floor_le (by positivity : 0≤(n:ℝ)^(1/16:ℝ))).trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num : (1/16:ℝ)≤1))
  have hb : |b|≤2*L/(q:ℝ) :=
    (moebiusMultiples_abs_le U q hq).trans (div_le_div_of_nonneg_right
      (by linarith only [Real.log_le_log hU₀ hUn,hL]) hq₀.le)
  have hB : ∀ d∈Icc 1 U, ∀ p≤A, |((d*p:ℕ):ℝ)*η|≤1/(2*(q:ℝ)) := by
    intro d hd p hp
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      _ ≤ (n:ℝ)^(35/48:ℝ)*nearWidth n q :=
        mul_le_mul (outer_product_bound n d p hn (mem_Icc.mp hd).2 hp) hη
          (abs_nonneg _) (by positivity)
      _ = (n:ℝ)^(-(43/336):ℝ)/(q:ℝ) := by
        unfold nearWidth
        rw [←mul_div_assoc,←Real.rpow_add hn₀,show 35/48 + -(6/7) = -(43/336:ℝ) by norm_num]
      _ ≤ _ := by
        have hs := div_le_div_of_nonneg_right hmargin hq₀.le
        convert hs using 1
        ring
  have hErr := near_centre_product_error n q a hn hL hq hqB ha hB
  dsimp only at hErr
  have hE : E≤K*(n:ℝ)^(35/48:ℝ)*(q:ℝ)*L := by
    have e := outer_product_bound n U A hn le_rfl le_rfl
    rw [Nat.cast_mul] at e
    change K*(U:ℝ)*(A:ℝ)*(q:ℝ)*L≤_
    rw [mul_assoc K]
    gcongr
  have hl : 2 * |b| * (4*(n:ℝ)*L^2)*E ≤ 16*K*(n:ℝ)^(83/48:ℝ)*L^4 := by
    have hE₀ : 0≤E := by unfold E aggregateError; positivity
    calc
      _ ≤ 2*(2*L/(q:ℝ))*(4*(n:ℝ)*L^2)*(K*(n:ℝ)^(35/48:ℝ)*(q:ℝ)*L) := by gcongr
      _ = _ := by
        have he : (n:ℝ)*(n:ℝ)^(35/48:ℝ)=(n:ℝ)^(83/48:ℝ) := by
          nth_rw 1 [←Real.rpow_one (n:ℝ)]
          rw [←Real.rpow_add hn₀]
          congr 1
          norm_num
        rw [←he]
        field_simp
        ring
  have hqR : (q:ℝ)≤(n:ℝ)^(1/8:ℝ) :=
    (by exact_mod_cast hqB : (q:ℝ)≤⌊(n:ℝ)^(1/8:ℝ)⌋₊).trans (Nat.floor_le (by positivity))
  have hs : E^2≤K^2*(n:ℝ)^(83/48:ℝ)*L^4 := by
    calc
      _ ≤ (K*(n:ℝ)^(35/48:ℝ)*((n:ℝ)^(1/8:ℝ))*L^2)^2 := by
        apply pow_le_pow_left₀ (by unfold E aggregateError; positivity) _ _
        refine hE.trans ?_
        have hLL : L≤L^2 := by nlinarith only [mul_nonneg (show 0≤L by linarith) (show 0≤L-1 by linarith)]
        gcongr
      _ = K^2*(n:ℝ)^(41/24:ℝ)*L^4 := by
        have he : ((n:ℝ)^(35/48:ℝ))^2*((n:ℝ)^(1/8:ℝ))^2 =
            (n:ℝ)^(41/24:ℝ) := by
          rw [←Real.rpow_mul_natCast hn₀.le,←Real.rpow_mul_natCast hn₀.le,←Real.rpow_add hn₀]
          congr 1
          norm_num
        rw [←he]
        ring
      _ ≤ _ := by
        have hp := Real.rpow_le_rpow_of_exponent_le hn₁ (show (41/24:ℝ)≤83/48 by norm_num)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (sq_nonneg K)) (by positivity)
  exact hErr.trans ((add_le_add hl hs).trans_eq (by ring))

private theorem translated_error (n : ℕ) (hn : 1≤n) (hL : 1≤Real.log (n:ℝ))
    (hMargin : (n:ℝ)^(-(43/336):ℝ)≤1/2) :
    let K := Real.pi+2
    let R := ⌊(n:ℝ)^(1/8:ℝ)⌋₊
    ‖nearSum n-translatedMain n R (nearWidth n) (fun _ => product n)‖≤
      2*(16*K+K^2)*(n:ℝ)^(335/336:ℝ)*(Real.log (n:ℝ))^4 := by
  intro K R
  let L := Real.log (n:ℝ)
  let V := (16*K+K^2)*(n:ℝ)^(83/48:ℝ)*L^4
  let Z := (n:ℝ)^(-(6/7):ℝ)
  have hn₀ : (0:ℝ)<n := by exact_mod_cast hn
  have hZ : 0≤Z := by positivity
  have hV : 0≤V := by dsimp [V,K]; positivity
  unfold nearSum translatedMain
  rw [←Finset.sum_sub_distrib]
  simp_rw [←Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _q ∈ Icc 1 R, 2*Z*V := by
      apply sum_le_sum
      intro q hq
      have hq₀ : 0<q := (mem_Icc.mp hq).1
      have hqReal : (0:ℝ)<q := by exact_mod_cast hq₀
      let w := nearWidth n q
      have hw : 0≤w := width_nonneg n q
      let B := (moebiusMultiples (cutoffU n) q:ℂ)^2
      have hIndividual (a : ℕ) (ha : a∈reduced q) :
          ‖(∫ β in -w..w, actualCross n ((a:ℝ)/(q:ℝ)+β)*
            phase (-(n:ℝ)*((a:ℝ)/(q:ℝ)+β))) -
            (∫ β in -w..w, B*product n β*
              phase (-(n:ℝ)*((a:ℝ)/(q:ℝ)+β)))‖ ≤ (2*w)*V := by
        let f (β : ℝ) := actualCross n ((a:ℝ)/(q:ℝ)+β)
        let g (β : ℝ) := B*product n β
        let e (β : ℝ) := phase (-(n:ℝ)*((a:ℝ)/(q:ℝ)+β))
        have hf : Continuous f :=
          (continuous_actualCross n).comp (continuous_const.add continuous_id)
        have hg : Continuous g := continuous_const.mul (continuous_product n)
        have he : Continuous e := by unfold e phase; fun_prop
        change ‖(∫ β in -w..w, f β*e β)-(∫ β in -w..w, g β*e β)‖≤_
        have hfI : IntervalIntegrable (fun β => f β*e β) volume (-w) w :=
          (hf.mul he).intervalIntegrable _ _
        have hgI : IntervalIntegrable (fun β => g β*e β) volume (-w) w :=
          (hg.mul he).intervalIntegrable _ _
        rw [←intervalIntegral.integral_sub hfI hgI]
        have hb : -w≤w := by linarith
        have hh := intervalIntegral.norm_integral_le_of_norm_le_const
          (a:=-w) (b:=w) (f:=fun β => f β*e β-g β*e β) (C:=V) (by
            intro η hη
            change ‖f η*e η-g η*e η‖≤V
            rw [←sub_mul,norm_mul,show ‖e η‖=1 from norm_phase _,mul_one]
            have hη' := Set.mem_Ioc.mp (by simpa only [Set.uIoc_of_le hb] using hη)
            have habs : |η|≤w := abs_le.mpr ⟨hη'.1.le,hη'.2⟩
            have hcop := (mem_filter.mp ha).2
            exact point_error_budget n q a hn hL hq₀ (mem_Icc.mp hq).2 hcop η habs hMargin)
        rw [abs_of_nonneg (sub_nonneg.mpr hb)] at hh
        exact hh.trans_eq (by ring)
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _a ∈ reduced q, (2*w)*V := sum_le_sum hIndividual
        _ = ((reduced q).card:ℝ)*((2*w)*V) := by simp [nsmul_eq_mul]
        _ ≤ (q:ℝ)*((2*w)*V) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (card_le_card (filter_subset (fun a => a.Coprime q) (range q))).trans_eq
            (Finset.card_range q)
        _ = _ := by
          unfold w nearWidth Z
          field_simp
    _ = 2*Z*V*(R:ℝ) := by simp [nsmul_eq_mul,mul_comm]
    _ ≤ 2*Z*V*(n:ℝ)^(1/8:ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity)
    _ = _ := by
      have hPow : Z*(n:ℝ)^(83/48:ℝ)*(n:ℝ)^(1/8:ℝ)=(n:ℝ)^(335/336:ℝ) := by
        unfold Z
        rw [←Real.rpow_add hn₀,←Real.rpow_add hn₀]
        congr 1
        norm_num
      change _ = 2*(16*K+K^2)*(n:ℝ)^(335/336:ℝ)*L^4
      rw [←hPow]
      unfold V
      ring

/-- The original B33 coefficient on the near-centre part of the small
wide arcs is sublinear, after the signed sum over all numerators. -/
theorem near_sum_sublinear (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ‖nearSum n‖≤ε*(n:ℝ) := by
  let R (n : ℕ) := ⌊(n:ℝ)^(1/8:ℝ)⌋₊
  let K := Real.pi+2
  let D := 2*(16*K+K^2)
  have hD : 0<D := by dsimp [D,K]; positivity
  obtain ⟨C,hC,hMain⟩ := actual_signed_centre_main 1 (by norm_num) nearWidth R width_nonneg
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := Real.tendsto_log_atTop.comp ht
  have hDecay : Tendsto (fun x : ℝ => x^(-(43/336):ℝ)) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hTail : Tendsto (fun x : ℝ => (Real.log x)^4/x^(1/336:ℝ)) atTop (nhds 0) := by
    simpa only [Real.rpow_ofNat] using
      (isLittleO_log_rpow_rpow_atTop (4:ℝ) (by norm_num : (0:ℝ)<1/336)).tendsto_div_nhds_zero
  filter_upwards [hMain,hLog.eventually (eventually_ge_atTop (max 1 (2*C/ε))),
    (hDecay.comp ht).eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    (hTail.comp ht).eventually_lt_const (show 0<ε/(2*D) by positivity),
    eventually_ge_atTop (1:ℕ)] with n hMain hL hMargin hTail hn
  have hL' : 1≤Real.log (n:ℝ) := (le_max_left _ _).trans hL
  have hLog₀ : 0<Real.log (n:ℝ) := zero_lt_one.trans_le hL'
  have hn₀ : (0:ℝ)<n := by exact_mod_cast hn
  have hN' : 0<(n:ℝ)^(1/336:ℝ) := Real.rpow_pos_of_pos hn₀ _
  have hErr := translated_error n hn hL' hMargin.le
  have hErr' : D*(n:ℝ)^(335/336:ℝ)*(Real.log (n:ℝ))^4≤ε/2*(n:ℝ) := by
    have h := (div_lt_iff₀ hN').mp hTail
    have h' := mul_le_mul_of_nonneg_left h.le (show 0≤D*(n:ℝ)^(335/336:ℝ) by positivity)
    have hN : (n:ℝ)^(335/336:ℝ)*(n:ℝ)^(1/336:ℝ)=(n:ℝ) := by
      rw [←Real.rpow_add hn₀,show 335/336+1/336=(1:ℝ) by norm_num,Real.rpow_one]
    calc
      _ ≤ (D*(n:ℝ)^(335/336:ℝ))*(ε/(2*D)*(n:ℝ)^(1/336:ℝ)) := h'
      _ = ε/2*((n:ℝ)^(335/336:ℝ)*(n:ℝ)^(1/336:ℝ)) := by field_simp
      _ = _ := by rw [hN]
  have hMain' : C*(n:ℝ)/(Real.log (n:ℝ))^ (1:ℝ)≤ ε/2*(n:ℝ) := by
    rw [Real.rpow_one]
    apply (div_le_iff₀ hLog₀).2
    have hδ := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hL)
    change 2*C ≤ Real.log (n:ℝ)*ε at hδ
    have hh : C ≤ ε/2*Real.log (n:ℝ) := by linarith only [hδ]
    exact (mul_le_mul_of_nonneg_right hh hn₀.le).trans_eq (by ring)
  let M := translatedMain n (R n) (nearWidth n) (fun _ => product n)
  have he : ‖nearSum n‖≤‖nearSum n-M‖+‖M‖ := by
    simpa only [sub_add_cancel] using norm_add_le (nearSum n-M) M
  exact he.trans ((add_le_add (hErr.trans hErr') (hMain.trans hMain')).trans_eq (by ring))


end
end GoldbachType2B33NearCentre
end Type2B33NearCentreIntegral

section Type2WideDisjointThreshold

/-! An explicit endpoint where the frozen wide arcs satisfy the reduced
Farey disjointness criterion. -/

open GoldbachTransitionSquare GoldbachType2CentralDeepBound

namespace GoldbachType2WideDisjointThreshold

private theorem dyadic_log_numerics (j : ℕ) (hj : 22 ≤ j) :
    512*(3*j+4)^2 < 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    have h₁ : (3*(j+1)+4)^2 ≤ 2*(3*j+4)^2 := by
      have hjs : (22:ℤ) ≤ j := by exact_mod_cast hj
      have hsq : 0 ≤ (j:ℤ)^2 := sq_nonneg _
      have hp : ((3:ℤ)*((j:ℤ)+1)+4)^2 ≤ 2*(3*(j:ℤ)+4)^2 := by nlinarith
      exact_mod_cast hp
    rw [pow_succ]
    calc
      _ ≤ 512*(2*(3*j+4)^2) := Nat.mul_le_mul_left _ h₁
      _ = (512*(3*j+4)^2)*2 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (by decide)

theorem exact_arc_separation (n : ℕ) (hn : 2^66 ≤ n) :
    2*(cutoffB n:ℝ)*((arcHeight n:ℝ)/(n:ℝ)) < 1 := by
  let k := Nat.log 2 n
  let j := k/3
  let x := cubeScale n
  let l := Nat.log 2 (n+2)
  have hn0 : 0 < n := (show 0 < 2^66 by decide).trans_le hn
  have hnR : (0:ℝ) < n := by exact_mod_cast hn0
  have hk : 66 ≤ k := (Nat.le_log_iff_pow_le (by decide) hn0.ne').2 hn
  have hj : 22 ≤ j := by dsimp [j]; omega
  have hkj : 3*j ≤ k := by dsimp [j]; omega
  have hk' : k+1 ≤ 3*j+3 := by dsimp [j]; omega
  have h₁ : 2^(3*j) ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hkj).trans (Nat.pow_log_le_self 2 hn0.ne')
  have h₂ : n < 2^(3*j+3) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) hk')
  have hl : l ≤ 3*j+4 := by
    have hp : n+2 ≤ 2^(3*j+4) := by
      rw [show 3*j+4=3*j+3+1 by omega,pow_succ]
      have hq : 1 ≤ (2:ℕ)^(3*j+3) := (show 0 < (2:ℕ)^(3*j+3) by positivity)
      omega
    exact Nat.log_mono_right hp |>.trans_eq (Nat.log_pow (by decide : 1 < 2) _)
  have hSmall : 512*l^2 < 2^j :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 2)).trans_lt (dyadic_log_numerics j hj)
  have hx0 : 0 < x := Real.rpow_pos_of_pos hnR _
  have hxPower : ((2^j:ℕ):ℝ) ≤ x := by
    by_contra! h
    have hp := pow_lt_pow_left₀ h hx0.le (by decide : (3:ℕ) ≠ 0)
    rw [show x^3=(n:ℝ) from cubeScale_cube n,←Nat.cast_pow] at hp
    have hNat : n < (2^j)^3 := by exact_mod_cast hp
    rw [←pow_mul,mul_comm] at hNat
    exact (not_lt_of_ge h₁) hNat
  have hSmallR : 512*(l:ℝ)^2 < x := (by exact_mod_cast hSmall : 512*(l:ℝ)^2 < ((2^j:ℕ):ℝ)).trans_le hxPower
  have hB : (cutoffB n:ℝ) ≤ x := Nat.floor_le (by positivity)
  rw [←mul_div_assoc,div_lt_one hnR]
  calc
    _ = 512*(cutoffB n:ℝ)^2*(l:ℝ)^2 := by unfold arcHeight; push_cast; dsimp [l]; ring
    _ ≤ 512*x^2*(l:ℝ)^2 := by gcongr
    _ = x^2*(512*(l:ℝ)^2) := by ring
    _ < x^3 := by simpa only [pow_succ] using mul_lt_mul_of_pos_left hSmallR (sq_pos_of_pos hx0)
    _ = _ := cubeScale_cube n


end GoldbachType2WideDisjointThreshold
end Type2WideDisjointThreshold

section Type2B33FrozenArcSplit

open Finset Filter MeasureTheory GoldbachTransitionSquare GoldbachType2CentralDeepBound
  GoldbachType2FareyShellEnergy GoldbachType2B33NearCentre GoldbachType2B33ArcSplit
  GoldbachType2ExactWideArcIntegral GoldbachType2WideDisjointThreshold DyadicMixedB4Fourier
open GoldbachType2SignedSparse (centralRow centralRow_frozen)
open scoped Interval

namespace GoldbachType2B33FrozenArcSplit

noncomputable section

def radius (n : ℕ) : ℝ := (arcHeight n:ℝ)/(n:ℝ)

def denominatorCutoff (n : ℕ) : ℕ := ⌊(n:ℝ)^(1/8:ℝ)⌋₊

def signedCross (n : ℕ) (t : ℝ) : ℂ :=
  actualCross n t*phase (-(n:ℝ)*t)

def masked (n : ℕ) : ℂ :=
  ∫ t in (0:ℝ)..1,
    (arcs (cutoffB n) (radius n) \ arcsAbove (cutoffB n) (denominatorCutoff n) (radius n)).indicator
      (signedCross n) t

def outerSum (n : ℕ) : ℂ :=
  ∑ q∈Icc 1 (denominatorCutoff n), ∑ a∈reduced q,
    outerIntegral (signedCross n) (radius n) (nearWidth n) q a

private theorem phase_integer (k : ℤ) : Function.Periodic (fun t : ℝ => phase ((k:ℝ)*t)) 1 := by
  intro t
  change phase ((k:ℝ)*(t+1))=phase ((k:ℝ)*t)
  rw [mul_add,mul_one,GoldbachType2GeometricChord.phase_add]
  have hk : phase (k:ℝ) = 1 := by
    unfold phase
    convert Complex.exp_int_mul_two_pi_mul_I k using 2
    push_cast
    ring
  rw [hk,mul_one]

private theorem periodic_cross (n : ℕ) : Function.Periodic (actualCross n) 1 := by
  have hp (p : ℕ) : Function.Periodic (centralRow n p) 1 := by
    intro t
    rw [centralRow_frozen,centralRow_frozen]
    apply sum_congr rfl
    intro a ha
    refine congrArg (fun z : ℂ => _*z) ?_
    simpa only [Int.cast_mul,Int.cast_natCast,mul_assoc] using
      phase_integer ((a:ℤ)*(p:ℤ)) t
  intro t
  unfold actualCross
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [hp p t,hp q t]

theorem signed_continuous (n : ℕ) : Continuous (signedCross n) := by
  unfold signedCross
  exact (continuous_actualCross n).mul (by unfold phase; fun_prop)

theorem signed_periodic (n : ℕ) : Function.Periodic (signedCross n) 1 := by
  intro t
  unfold signedCross
  rw [periodic_cross n t]
  congr 1
  simpa only [Int.cast_neg,Int.cast_natCast] using phase_integer (-(n:ℤ)) t

theorem original_mask_split (n : ℕ) (hn : 2^66 ≤ n) :
    masked n = nearSum n + outerSum n := by
  have hn₁ : 1≤n := (show 1≤2^66 by decide).trans hn
  have hnR : (1:ℝ)≤n := by exact_mod_cast hn₁
  have hC : 0<denominatorCutoff n := (Nat.one_le_floor_iff _).mpr
    (Real.one_le_rpow hnR (by norm_num))
  have hCB : denominatorCutoff n≤cutoffB n := Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num))
  have hB := hC.trans_le hCB
  exact exact_centre_outer (cutoffB n) (denominatorCutoff n) hB hC hCB (by positivity)
    (exact_arc_separation n hn) (signed_continuous n) (signed_periodic n) (nearWidth n)


end
end GoldbachType2B33FrozenArcSplit
end Type2B33FrozenArcSplit

section Type2B33OuterReciprocal

open Finset GoldbachType2NormalizedHyperbola GoldbachType2GeometricChord
  GoldbachType2ReciprocalSpacing

namespace GoldbachType2B33OuterReciprocal

noncomputable section

def weight (n A m : ℕ) (t : ℝ) : ℝ :=
  truncatedInverse (min (A:ℝ) ((n:ℝ)/(m:ℝ))) (gap ((m:ℝ)*t))

theorem weight_nonneg (n A m : ℕ) (t : ℝ) : 0 ≤ weight n A m t :=
  truncated_nonneg (by positivity) (gap_nonneg _)

theorem weight_reflect (n A m : ℕ) (t : ℝ) : weight n A m (1-t)=weight n A m t := by
  unfold weight gap
  have h : Int.fract ((m:ℝ)*(1-t))=Int.fract (-((m:ℝ)*t)) := by
    rw [show (m:ℝ)*(1-t)=((m:ℤ):ℝ)+(-((m:ℝ)*t)) by push_cast; ring, Int.fract_intCast_add]
  rw [h]
  by_cases hz : Int.fract ((m:ℝ)*t)=0
  · rw [Int.fract_neg_eq_zero.mpr hz,hz]
  · rw [Int.fract_neg hz,sub_sub_cancel, min_comm (1-Int.fract ((m:ℝ)*t))]

private theorem cut_mono {x : ℝ} {Y Z : ℝ} (hYZ : Y ≤ Z) :
    truncatedInverse Y x ≤ truncatedInverse Z x := by
  by_cases h : x = 0
  · simpa only [truncatedInverse,ite_eq_left h] using hYZ
  · simpa only [truncatedInverse,ite_eq_right h] using min_le_min_right (1/(2*x)) hYZ

/-- General rational-approximation bound for the short-row geometric
weights. All dependence on the approximating denominator is explicit. -/
theorem reciprocal_sum (n A P q c : ℕ) (hAP : A ≤ P) (hP : 0<P)
    (hq : 0<q) (hc : c.Coprime q) {t : ℝ} (ht : |t-(c:ℝ)/(q:ℝ)|≤1/(q:ℝ)^2) :
    (∑ m ∈ Icc 1 P, weight n A m t) ≤
      6*((Nat.log 2 P:ℝ)+1)*(1+Real.log (2*(q:ℝ)))*
        ((P:ℝ)+(q:ℝ)+(n:ℝ)/(q:ℝ)) := by
  let L := 1+Real.log (2*(q:ℝ))
  let B := 6*L*((P:ℝ)+(q:ℝ)+(n:ℝ)/(q:ℝ))
  have hq₀ : (0:ℝ)<q := by exact_mod_cast hq
  have hq₁ : (1:ℝ)≤q := by exact_mod_cast hq
  have hL : 1≤L := by
    unfold L
    linarith [Real.log_nonneg (show (1:ℝ)≤2*(q:ℝ) by linarith)]
  have hL₀ : 0≤L := zero_le_one.trans hL
  rw [dyadic_shell_partition]
  calc
    _ ≤ ∑ _k ∈ range (Nat.log 2 P+1), B := by
      apply sum_le_sum
      intro k hk
      let M := 2^k
      let S := (Icc 1 P).filter (fun m => k=Nat.log 2 m)
      let Y := min (A:ℝ) ((n:ℝ)/(M:ℝ))
      have hM : 0<M := by dsimp [M]; positivity
      have hMR : (0:ℝ)<M := by exact_mod_cast hM
      have hY : 0≤Y := by dsimp [Y]; positivity
      have hSpan (m : ℕ) (hm : m∈S) : M ≤ m ∧ m<M+M := by
        obtain ⟨hin,hk'⟩ := mem_filter.mp hm
        have hlo := Nat.pow_log_le_self 2 (Nat.ne_of_gt (mem_Icc.mp hin).1)
        have hhi := Nat.lt_pow_succ_log_self (by norm_num : 1<2) m
        rw [←hk'] at hlo hhi
        exact ⟨hlo,by simpa only [M,pow_succ,mul_two] using hhi⟩
      have hYp : Y≤(P:ℝ) := (min_le_left ..).trans (by exact_mod_cast hAP)
      have hMP : (M:ℝ)≤P := by
        exact_mod_cast (Nat.pow_le_pow_right (by norm_num : 0<2)
          (Nat.le_of_lt_succ (mem_range.mp hk))).trans (Nat.pow_log_le_self 2 hP.ne')
      have hnY : (M:ℝ)*Y≤n := by
        have h := mul_le_mul_of_nonneg_left
          (show Y≤(n:ℝ)/(M:ℝ) from min_le_right ..) hMR.le
        rwa [mul_div_cancel₀ _ hMR.ne'] at h
      have hY₁ : Y≤L*(P:ℝ) := hYp.trans (le_mul_of_one_le_left (by positivity) hL)
      have hN : (M:ℝ)*Y/(q:ℝ)≤L*((n:ℝ)/(q:ℝ)) :=
        (div_le_div_of_nonneg_right hnY hq₀.le).trans
          (le_mul_of_one_le_left (by positivity) hL)
      calc
        _ ≤ ∑ m ∈ S, truncatedInverse Y (gap ((m:ℝ)*t)) := by
          apply sum_le_sum
          intro m hm
          unfold weight
          apply cut_mono
          have hh : (M:ℝ) ≤ m := by exact_mod_cast (hSpan m hm).1
          exact min_le_min_left _ (div_le_div_of_nonneg_left (by positivity) hMR hh)
        _ ≤ (1+2*(M:ℝ)/(q:ℝ))*(2*Y+2*(q:ℝ)*L) :=
          interval_bound hq hc ht S M M hSpan hY
        _ = 2*Y+2*(q:ℝ)*L+4*((M:ℝ)*Y/(q:ℝ))+4*(M:ℝ)*L := by
          field_simp
          ring
        _ ≤ B := by
          unfold B
          nlinarith only [hY₁,hN,mul_le_mul_of_nonneg_right hMP hL₀,
            show 0≤(q:ℝ)*L by positivity,show 0≤L*((n:ℝ)/(q:ℝ)) by positivity]
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
      unfold B L
      ring


end
end GoldbachType2B33OuterReciprocal
end Type2B33OuterReciprocal

section Type2B33OuterPackets

open Finset ArithmeticFunction GoldbachTransitionSquare GoldbachType2CentralDeepBound
  GoldbachType2ShortPrimePackets GoldbachType2CentralShortRows GoldbachType2GeometricChord
  GoldbachType2B33OuterReciprocal GoldbachType2B33ContinuousMain
open GoldbachType2SignedSparse (centralRow)

namespace GoldbachType2B33OuterPackets

noncomputable section

private theorem short_geometry (n B A m d : ℕ) (hm : 0 < m) (t : ℝ) :
    ‖∑ h ∈ shortInterval n B A m d, phase ((h : ℝ) * ((m : ℝ) * t))‖ ≤ weight n A m t := by
  unfold shortInterval weight
  rw [←Finset.Ico_succ_right_eq_Icc]
  apply geometric_interval_le
  change ((min (A/d) (n/m)+1-(B/d+1):ℕ):ℝ) ≤ _
  have hNat : min (A/d) (n/m)+1-(B/d+1) ≤ min (A/d) (n/m) := by
    simpa only [Nat.add_sub_add_right] using (Nat.sub_le (min (A/d) (n/m)) (B/d))
  refine le_min ?_ ?_
  · exact_mod_cast hNat.trans ((min_le_left ..).trans (Nat.div_le_self A d))
  · have hmR : (0:ℝ) < m := by exact_mod_cast hm
    apply (le_div_iff₀ hmR).mpr
    exact_mod_cast (Nat.mul_le_mul_right m (hNat.trans (min_le_right ..))).trans
      (Nat.div_mul_le_self n m)

set_option maxHeartbeats 1500000 in
/-- Each outer product (dp) carries at most one retained prime label.
This bounds the sum of the absolute prime packets by ordinary short rows. -/
theorem absolute_packet_sum (n : ℕ) (hn : 1≤n) (t : ℝ) :
    (∑ p∈retained n, ‖centralRow n p t‖) ≤ Real.log (n:ℝ)*
      (∑ m∈Icc 1 (cutoffU n*centralEnd n), weight n (centralEnd n) m t) := by
  classical
  let U := cutoffU n
  let A := centralEnd n
  let B := cutoffB n
  let S := (retained n).filter fun p => p≤A
  let Z := Icc 1 U
  let L := Real.log (n:ℝ)
  let W (m : ℕ) := weight n A m t
  have hL : 0≤L := Real.log_nonneg (by exact_mod_cast hn)
  have hU : U≤⌊(n:ℝ)^(1/4:ℝ)⌋₊ := by
    exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num))
  have hp (p : ℕ) (hp : p∈S) : p.Prime ∧ U<p ∧ p≤A ∧ p≤n := by
    obtain ⟨hp,ha⟩ := mem_filter.mp hp
    obtain ⟨hp,hpr,hpl⟩ := mem_filter.mp hp
    exact ⟨hpr,hU.trans_lt hpl,ha,(mem_Icc.mp hp).2⟩
  have hS : (∑ p∈retained n, ‖centralRow n p t‖)=(∑ p∈S, ‖centralRow n p t‖) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro p hp hpS
    have hh : A<p := lt_of_not_ge (fun h => hpS (mem_filter.mpr ⟨hp,h⟩))
    rw [packet_vanish_above n p hn hh,norm_zero]
  have hrow (p : ℕ) (hpS : p∈S) : ‖centralRow n p t‖ ≤ ∑ d∈Z, L*W (d*p) := by
    obtain ⟨hpr,hup,hpa,hpn⟩ := hp p hpS
    have hdef := short_packet n p hn hpr hup hpa t
    dsimp only at hdef
    rw [hdef,norm_neg]
    refine (norm_sum_le _ _).trans ?_
    apply sum_le_sum
    intro d hd
    have hd₀ : 0<d := (mem_Icc.mp hd).1
    have hm : 0<d*p := Nat.mul_pos hd₀ hpr.pos
    have hμ : |((moebius d:ℤ):ℝ)|≤1 := by exact_mod_cast (abs_moebius_le_one (n:=d))
    have hlog₀ : 0≤Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
    have hlog : Real.log (p:ℝ)≤L :=
      Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hpn)
    have hw : ‖((moebius d:ℤ):ℂ)*(Real.log (p:ℝ):ℂ)‖≤L := by
      rw [norm_mul,Complex.norm_intCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hlog₀]
      exact (mul_le_of_le_one_left hlog₀ hμ).trans hlog
    rw [norm_mul]
    exact mul_le_mul hw (by simpa only [mul_assoc] using short_geometry n B A (d*p) d hm t)
      (norm_nonneg _) hL
  let pairs := S.sigma (fun _ => Z)
  let label (x : Σ _ : ℕ, ℕ) := x.2*x.1
  have hInj : Set.InjOn label pairs := by
    rintro ⟨p,d⟩ h₁ ⟨q,e⟩ h₂ he
    obtain ⟨hpS,hd⟩ := mem_sigma.mp h₁
    obtain ⟨hqS,he'⟩ := mem_sigma.mp h₂
    have hdU := mem_Icc.mp hd
    have heU := mem_Icc.mp he'
    have hij : d=e ∧ p=q := retained_label_unique hdU.1 heU.1 hdU.2 heU.2
      (hp p hpS).1 (hp q hqS).1 (hp p hpS).2.1 (hp q hqS).2.1 he
    obtain ⟨hd',hp'⟩ := hij
    subst q
    subst e
    rfl
  have hImage : pairs.image label ⊆ Icc 1 (U*A) := by
    intro m hm
    obtain ⟨⟨p,d⟩,h,rfl⟩ := mem_image.mp hm
    obtain ⟨hpS,hd⟩ := mem_sigma.mp h
    have hdU := mem_Icc.mp hd
    exact mem_Icc.mpr ⟨Nat.mul_pos hdU.1 (hp p hpS).1.pos,Nat.mul_le_mul hdU.2 (hp p hpS).2.2.1⟩
  rw [hS]
  calc
    _ ≤ ∑ p∈S, ∑ d∈Z, L*W (d*p) := sum_le_sum hrow
    _ = ∑ z∈pairs, L*W (label z) := Finset.sum_sigma' S (fun _ => Z) (fun p d => L*W (d*p))
    _ = ∑ m∈pairs.image label, L*W m := (Finset.sum_image (f:=fun m => L*W m) hInj).symm
    _ ≤ ∑ m∈Icc 1 (U*A), L*W m :=
      sum_le_sum_of_subset_of_nonneg hImage (fun m _ _ => mul_nonneg hL (weight_nonneg n A m t))
    _ = _ := (Finset.mul_sum _ _ _).symm


end
end GoldbachType2B33OuterPackets
end Type2B33OuterPackets

section Type2B33OuterRational

/-! A rational immediately to the right of a reduced fraction, with prescribed scale. -/

namespace GoldbachType2B33OuterRational

theorem right_neighbour (a r : ℕ) (hr : 0 < r) (ha : a.Coprime r)
    {β : ℝ} (hβ : 0 < β) (hQ : 2*(r:ℝ) ≤ 1/((r:ℝ)*β)) :
    ∃ (c q : ℕ), 0 < q ∧ c.Coprime q ∧
      1/(2*(r:ℝ)*β) ≤ (q:ℝ) ∧ (q:ℝ) ≤ 1/((r:ℝ)*β) ∧
      |(a:ℝ)/(r:ℝ)+β-(c:ℝ)/(q:ℝ)| ≤ 1/(q:ℝ)^2 := by
  let Q : ℝ := 1/((r:ℝ)*β)
  let A := Nat.gcdA a r
  let B := Nat.gcdB a r
  let k : ℤ := ⌊(Q+(A:ℝ))/(r:ℝ)⌋
  let q₀ : ℤ := (r:ℤ)*k-A
  let c₀ : ℤ := (a:ℤ)*k+B
  have hr' : (0:ℝ)<r := by exact_mod_cast hr
  have hQ₀ : 0<Q := by dsimp [Q]; positivity
  have hk := Int.floor_le ((Q+(A:ℝ))/(r:ℝ))
  have hk' := Int.lt_floor_add_one ((Q+(A:ℝ))/(r:ℝ))
  change (k:ℝ) ≤ _ at hk
  change _ < (k:ℝ)+1 at hk'
  have hq₀ : (q₀:ℝ) ≤ Q := by
    have hk := (le_div_iff₀ hr').mp hk
    simp only [q₀,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    linarith only [hk]
  have hq₁ : Q < (q₀:ℝ)+(r:ℝ) := by
    have hk' := (div_lt_iff₀ hr').mp hk'
    simp only [q₀,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    linarith only [hk']
  have hq₂ : Q/2 ≤ (q₀:ℝ) := by linarith only [hq₁,hQ]
  have hq' : 0<(q₀:ℝ) := (by positivity : 0<Q/2).trans_le hq₂
  have hq₀int : 0 < q₀ := by exact_mod_cast hq'
  have hBez : (a:ℤ)*A+(r:ℤ)*B=1 := by
    have h := Nat.gcd_eq_gcd_ab a r
    rwa [ha.gcd_eq_one,Nat.cast_one,eq_comm] at h
  have hdet : c₀*(r:ℤ)-(a:ℤ)*q₀=1 := by
    calc
      _ = (a:ℤ)*A+(r:ℤ)*B := by dsimp [c₀,q₀]; ring
      _ = 1 := hBez
  have hc₀int : 0 ≤ c₀ := by
    by_contra! h
    have h₁ := mul_neg_of_neg_of_pos h (by exact_mod_cast hr : (0:ℤ)<r)
    have h₂ := mul_nonneg (Int.natCast_nonneg a) hq₀int.le
    omega
  let q := q₀.toNat
  let c := c₀.toNat
  have hqeq : (q:ℤ)=q₀ := Int.toNat_of_nonneg hq₀int.le
  have hceq : (c:ℤ)=c₀ := Int.toNat_of_nonneg hc₀int
  have hqR : (q:ℝ)=(q₀:ℝ) := by exact_mod_cast hqeq
  have hqpos : 0<(q:ℝ) := hqR ▸ hq'
  have hdet' : (c:ℤ)*(r:ℤ)-(a:ℤ)*(q:ℤ)=1 := by simpa only [hqeq,hceq] using hdet
  have hdetR : (c:ℝ)*(r:ℝ)-(a:ℝ)*(q:ℝ)=1 := by exact_mod_cast hdet'
  refine ⟨c,q,by exact_mod_cast hqpos,
    Nat.isCoprime_iff_coprime.mp ⟨r,-(a:ℤ),by linarith only [hdet']⟩,?_,?_,?_⟩
  · rw [hqR]
    exact le_of_eq_of_le (by dsimp [Q]; ring) hq₂
  · rw [hqR]
    exact hq₀
  have hrel : (c:ℝ)/(q:ℝ)-(a:ℝ)/(r:ℝ)=1/((r:ℝ)*(q:ℝ)) := by
    field_simp
    nlinarith only [hdetR]
  have hβQ : β=1/((r:ℝ)*Q) := by
    dsimp [Q]
    field_simp
  have hqQ : (q:ℝ)≤Q := hqR ▸ hq₀
  have hdiff : |(a:ℝ)/(r:ℝ)+β-(c:ℝ)/(q:ℝ)|=
      (Q-(q:ℝ))/((r:ℝ)*Q*(q:ℝ)) := by
    rw [show (a:ℝ)/(r:ℝ)+β-(c:ℝ)/(q:ℝ)=
      β-((c:ℝ)/(q:ℝ)-(a:ℝ)/(r:ℝ)) by ring,hrel,hβQ]
    rw [show 1/((r:ℝ)*Q)-1/((r:ℝ)*(q:ℝ))=
      -((Q-(q:ℝ))/((r:ℝ)*Q*(q:ℝ))) by field_simp; ring, abs_neg]
    exact abs_of_nonneg (by positivity : 0 ≤ (Q-(q:ℝ))/((r:ℝ)*Q*(q:ℝ)))
  rw [hdiff,div_le_div_iff₀ (by positivity) (by positivity),one_mul,pow_two]
  have hErr : Q-(q:ℝ) ≤ r := by rw [hqR]; linarith only [hq₁]
  calc
    _ ≤ (r:ℝ)*((q:ℝ)*q) := mul_le_mul_of_nonneg_right hErr (by positivity)
    _ ≤ (r:ℝ)*(Q*(q:ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hqQ hqpos.le) hr'.le
    _ = _ := by ring


/-- On the left of a reduced fraction the reflected angle has a positive
offset, with the same denominator size bounds. -/
theorem reflected_neighbour (a r : ℕ) (hr : 0 < r) (har : a ≤ r)
    (ha : a.Coprime r) {β : ℝ} (hβ : β < 0)
    (hQ : 2*(r:ℝ) ≤ 1/((r:ℝ)*|β|)) :
    ∃ (c q : ℕ), 0 < q ∧ c.Coprime q ∧
      1/(2*(r:ℝ)*|β|) ≤ (q:ℝ) ∧ (q:ℝ) ≤ 1/((r:ℝ)*|β|) ∧
      |1-((a:ℝ)/(r:ℝ)+β)-(c:ℝ)/(q:ℝ)| ≤ 1/(q:ℝ)^2 := by
  rw [abs_of_neg hβ] at hQ ⊢
  have hc : (r-a).Coprime r := (Nat.coprime_self_sub_left har).mpr ha
  have hr' : (0:ℝ)<r := by exact_mod_cast hr
  have he : (((r-a:ℕ):ℝ)/(r:ℝ))+(-β)=1-((a:ℝ)/(r:ℝ)+β) := by
    rw [Nat.cast_sub har]
    field_simp
    ring
  simpa only [he] using right_neighbour (r-a) r hr hc (neg_pos.mpr hβ) hQ


end GoldbachType2B33OuterRational
end Type2B33OuterRational

section Type2B33OuterEnvelope

open Finset GoldbachTransitionSquare GoldbachType2CentralDeepBound
  GoldbachType2NormalizedHyperbola GoldbachType2B33ContinuousMain
  GoldbachType2B33OuterReciprocal GoldbachType2B33OuterPackets GoldbachType2B33OuterRational
open GoldbachType2SignedSparse (centralRow)

namespace GoldbachType2B33OuterEnvelope

noncomputable section

theorem log_double_le (n : ℕ) (hn : 2≤n) :
    Real.log (2*(n:ℝ))≤2*Real.log (n:ℝ) := by
  have hn₂ : (2:ℝ)≤n := by exact_mod_cast hn
  rw [Real.log_mul (by norm_num) (by positivity)]
  linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hn₂]

private theorem lower_cutoff_power (n : ℕ) (hn : 1≤n) :
    (1≤cutoffU n) ∧ (0<centralEnd n) ∧
      ((cutoffU n*centralEnd n:ℕ):ℝ)≤(n:ℝ)^(35/48:ℝ) := by
  have hn₁ : (1:ℝ)≤n := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn₁
  refine ⟨(Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hn₁ (by norm_num)),
    (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hn₁ (by norm_num)),?_⟩
  rw [Nat.cast_mul]
  calc
    _ ≤ (n:ℝ)^(1/16:ℝ)*(n:ℝ)^(2/3:ℝ) := by
      exact mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
        (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [←Real.rpow_add hn₀,show 1/16+2/3=(35/48:ℝ) by norm_num]

/-- Uniform summation of the exact prime packets on both sides of a small
denominator arc, away from a centre interval of width (n^{-6/7}/r). -/
theorem exterior_packet_envelope (n r a : ℕ) (hn : 2≤n)
    (hL : 1≤Real.log (n:ℝ)) (hr : 0<r) (ha : a.Coprime r) (har : a≤r)
    {ρ β : ℝ} (hρ : ρ≤(n:ℝ)^(-(5/8):ℝ)) (hSep : 2*(r:ℝ)*ρ≤1)
    (hLo : (n:ℝ)^(-(6/7):ℝ)/(r:ℝ) ≤ |β|) (hHi : |β|≤ρ/(r:ℝ)) :
    (∑ p∈retained n, ‖centralRow n p ((a:ℝ)/(r:ℝ)+β)‖) ≤
      270*(Real.log (n:ℝ))^3*((n:ℝ)^(35/48:ℝ)+1/((r:ℝ)*|β|)) := by
  let L := Real.log (n:ℝ)
  let X := (n:ℝ)^(35/48:ℝ)
  let P := cutoffU n*centralEnd n
  let Q := 1/((r:ℝ)*|β|)
  let t := (a:ℝ)/(r:ℝ)+β
  have hn₁ : 1≤n := by omega
  have hnR : (1:ℝ)≤n := by exact_mod_cast hn₁
  have hn₀ := zero_lt_one.trans_le hnR
  have hr' : (0:ℝ)<r := by exact_mod_cast hr
  have hβ₀ : 0 < |β| := (by positivity : 0<(n:ℝ)^(-(6/7):ℝ)/(r:ℝ)).trans_le hLo
  have hRβ : 0 < (r:ℝ)*|β| := mul_pos hr' hβ₀
  have hQ : 2*(r:ℝ)≤Q := by
    have hb := (le_div_iff₀ hr').mp hHi
    unfold Q
    apply (le_div_iff₀ hRβ).mpr
    exact (mul_le_mul_of_nonneg_left (by simpa only [mul_comm] using hb)
      (show 0≤2*(r:ℝ) by positivity)).trans hSep
  have hQhi : Q≤(n:ℝ)^(6/7:ℝ) := by
    have hh := (div_le_iff₀ hr').mp hLo
    have hInv := one_div_le_one_div_of_le (by positivity) hh
    have heq : 1/(n:ℝ)^(-(6/7):ℝ)=(n:ℝ)^(6/7:ℝ) := by
      rw [Real.rpow_neg hn₀.le, one_div,inv_inv]
    simpa only [Q,heq,mul_comm |β| (r:ℝ)] using hInv
  obtain ⟨c,q,hq,hc,hqLo,hqHi,hclose⟩ :
      ∃ (c q : ℕ), 0<q ∧ c.Coprime q ∧ 1/(2*(r:ℝ)*|β|)≤(q:ℝ) ∧
        (q:ℝ)≤Q ∧ (|t-(c:ℝ)/(q:ℝ)|≤1/(q:ℝ)^2 ∨
          |1-t-(c:ℝ)/(q:ℝ)|≤1/(q:ℝ)^2) := by
    by_cases hb : 0<β
    · obtain ⟨c,q,hq,hc,hl,hu,hnear⟩ := right_neighbour a r hr ha hb (by
        simpa only [Q,abs_of_pos hb] using hQ)
      exact ⟨c,q,hq,hc,by simpa only [abs_of_pos hb] using hl,
        by simpa only [Q,abs_of_pos hb] using hu,Or.inl hnear⟩
    · have hb' : β<0 := lt_of_le_of_ne (le_of_not_gt hb) (abs_pos.mp hβ₀)
      obtain ⟨c,q,hq,hc,hl,hu,hnear⟩ := reflected_neighbour a r hr har ha hb' hQ
      exact ⟨c,q,hq,hc,hl,hu,Or.inr hnear⟩
  have hq₀ : (0:ℝ)<q := by exact_mod_cast hq
  have hqN : (q:ℝ)≤n := (hqHi.trans hQhi).trans
    ((Real.rpow_le_rpow_of_exponent_le hnR (by norm_num : (6/7:ℝ)≤1)).trans_eq (Real.rpow_one _))
  have hqL : 1+Real.log (2*(q:ℝ))≤3*L := by
    have h := (Real.log_le_log (by positivity : 0<2*(q:ℝ))
      (mul_le_mul_of_nonneg_left hqN (by norm_num))).trans (log_double_le n hn)
    linarith only [h,hL]
  obtain ⟨hU,hA,hPX⟩ := lower_cutoff_power n hn₁
  have hAP : centralEnd n≤P := Nat.le_mul_of_pos_left _ hU
  have hP : 0<P := Nat.mul_pos hU hA
  have hPN : P≤n := by
    exact_mod_cast hPX.trans ((Real.rpow_le_rpow_of_exponent_le hnR
      (by norm_num : (35/48:ℝ)≤1)).trans_eq (Real.rpow_one _))
  have hPL : (Nat.log 2 P:ℝ)+1≤5*L := by
    have h : (Nat.log 2 P:ℝ)≤Nat.log 2 (n+1) := by
      exact_mod_cast log_mono hP (hPN.trans (Nat.le_succ _))
    linarith only [h,log2_succ_le_four_log n hn,hL]
  have hNq : (n:ℝ)/(q:ℝ)≤2*X := by
    have hX : (n:ℝ)^(3/8:ℝ)≤X := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
    have h := one_div_le_one_div_of_le (by positivity : 0<1/(2*(r:ℝ)*|β|)) hqLo
    have h' : 1/(q:ℝ)≤2*(r:ℝ)*|β| := by rwa [one_div_one_div] at h
    calc
      _ ≤ (n:ℝ)*(2*(r:ℝ)*|β|) := by
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left h' hn₀.le
      _ ≤ 2*(n:ℝ)*ρ := by
        have hb := (le_div_iff₀ hr').mp hHi
        nlinarith only [mul_le_mul_of_nonneg_left hb (show 0≤2*(n:ℝ) by positivity)]
      _ ≤ 2*((n:ℝ)^(3/8:ℝ)) := by
        calc
          _ ≤ 2*(n:ℝ)*((n:ℝ)^(-(5/8):ℝ)) := mul_le_mul_of_nonneg_left hρ (by positivity)
          _ = _ := by
            rw [mul_assoc]
            nth_rw 1 [←Real.rpow_one (n:ℝ)]
            rw [←Real.rpow_add hn₀]
            norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hX (by norm_num)
  have hBound := absolute_packet_sum n hn₁ t
  have hRec :
      (∑ m∈Icc 1 P, weight n (centralEnd n) m t)≤
        6*((Nat.log 2 P:ℝ)+1)*(1+Real.log (2*(q:ℝ)))*
          ((P:ℝ)+(q:ℝ)+(n:ℝ)/(q:ℝ)) := by
    rcases hclose with hnear|hnear
    · exact reciprocal_sum n (centralEnd n) P q c hAP hP hq hc hnear
    · simpa only [weight_reflect] using reciprocal_sum n (centralEnd n) P q c hAP hP hq hc hnear
  have hTotal : ((P:ℝ)+(q:ℝ)+(n:ℝ)/(q:ℝ))≤3*(X+Q) := by
    dsimp [Q] at hqHi
    linarith only [hPX,hqHi,hNq,show 0≤Q by positivity]
  refine hBound.trans ((mul_le_mul_of_nonneg_left hRec (show 0≤L by linarith)).trans ?_)
  calc
    _ ≤ L*(6*(5*L)*(3*L)*(3*(X+Q))) := by
      have hqlog : 0≤1+Real.log (2*(q:ℝ)) := by
        have h : (1:ℝ)≤q := by exact_mod_cast hq
        linarith [Real.log_nonneg (show (1:ℝ)≤2*(q:ℝ) by linarith)]
      gcongr
    _ = _ := by change _ = 270*L^3*(X+Q); ring


end
end GoldbachType2B33OuterEnvelope
end Type2B33OuterEnvelope

section Type2B33OuterMass

open MeasureTheory
open scoped Interval

namespace GoldbachType2B33OuterMass

private theorem one_side (f : ℝ → ℂ) (hf : Continuous f) {w v q K X : ℝ}
    (hw : 0<w) (hwv : w≤v) (hq : 0<q) (hK : 0≤K)
    (hbound : ∀ β ∈ Set.Icc w v, ‖f β‖≤K*(X^2+1/(q^2*β^2))) :
    ‖∫ β in w..v, f β‖≤K*(v*X^2+1/(q^2*w)) := by
  let g (β : ℝ) := 1/(q^2*β^2)
  have hg : ContinuousOn g (Set.uIcc w v) := by
    rw [Set.uIcc_of_le hwv]
    unfold g
    apply continuousOn_const.div (continuousOn_const.mul (continuous_id.pow 2).continuousOn)
    intro β hβ
    have hb : 0<β := hw.trans_le (Set.mem_Icc.mp hβ).1
    change q^2*β^2≠0
    exact mul_ne_zero (pow_ne_zero _ hq.ne') (pow_ne_zero _ hb.ne')
  have hgI : IntervalIntegrable g volume w v := hg.intervalIntegrable
  have h₀ : (0:ℝ)∉Set.uIcc w v := by
    rw [Set.uIcc_of_le hwv]
    exact fun h => (not_le_of_gt hw) (Set.mem_Icc.mp h).1
  have hInt : (∫ β in w..v, g β)≤1/(q^2*w) := by
    have he : ∀ β : ℝ, g β=(q^2)⁻¹*β^(-2:ℤ) := by
      intro β
      unfold g
      rw [show (-2:ℤ)=-((2:ℕ):ℤ) by norm_num,zpow_neg,zpow_natCast,one_div,mul_inv]
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul,integral_zpow (Or.inr ⟨by norm_num,h₀⟩)]
    norm_num only [show (-2:ℤ)+1= -1 by norm_num,zpow_neg_one,Int.cast_neg,Int.cast_one,div_neg,div_one]
    have h₁ : 0≤v⁻¹ := by have := hw.trans_le hwv; positivity
    calc
      _ ≤ (q^2)⁻¹*w⁻¹ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by rw [one_div,mul_inv]
  have hconst : IntervalIntegrable (fun _ : ℝ => X^2) volume w v :=
    continuous_const.intervalIntegrable _ _
  calc
    _ ≤ ∫ β in w..v, ‖f β‖ := intervalIntegral.norm_integral_le_integral_norm hwv
    _ ≤ ∫ β in w..v, K*(X^2+g β) := by
      apply intervalIntegral.integral_mono_on hwv (hf.norm.intervalIntegrable _ _)
        ((hconst.add hgI).const_mul K)
      exact hbound
    _ = K*((v-w)*X^2+∫ β in w..v, g β) := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hconst hgI,
        intervalIntegral.integral_const,smul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hK
      exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg X)) hInt

/-- Integrate a constant term and a reciprocal-square term over the two
outer pieces of a symmetric interval. -/
theorem both_sides (f : ℝ → ℂ) (hf : Continuous f) {w v q K X : ℝ}
    (hw : 0<w) (hwv : w≤v) (hq : 0<q) (hK : 0≤K)
    (hbound : ∀ β : ℝ, w≤|β| → |β|≤v → ‖f β‖≤K*(X^2+1/(q^2*β^2))) :
    ‖(∫ β in -v..-w, f β)+(∫ β in w..v, f β)‖≤
      2*K*(v*X^2+1/(q^2*w)) := by
  have hp := one_side f hf hw hwv hq hK (X:=X) (by
    intro β hβ
    have hpos : 0≤β := hw.le.trans hβ.1
    exact hbound β (by simpa only [abs_of_nonneg hpos] using hβ.1)
      (by simpa only [abs_of_nonneg hpos] using hβ.2))
  have hm := one_side (fun β => f (-β)) (hf.comp continuous_neg) hw hwv hq hK (X:=X) (by
    intro β hβ
    have hpos : 0≤β := hw.le.trans hβ.1
    simpa only [neg_pow_two] using
      hbound (-β) (by simpa only [abs_neg,abs_of_nonneg hpos] using hβ.1)
        (by simpa only [abs_neg,abs_of_nonneg hpos] using hβ.2))
  rw [intervalIntegral.integral_comp_neg] at hm
  exact (norm_add_le _ _).trans ((add_le_add hm hp).trans_eq (by ring))


end GoldbachType2B33OuterMass
end Type2B33OuterMass

section Type2B33OuterIntegral

open Finset Filter MeasureTheory GoldbachTransitionSquare GoldbachType2CentralDeepBound
  GoldbachType2FareyShellEnergy GoldbachType2B33NearCentre GoldbachType2B33ArcSplit
  GoldbachType2B33FrozenArcSplit GoldbachType2WideDisjointThreshold
  GoldbachType2B33OuterEnvelope GoldbachType2B33OuterMass GoldbachType2B33ContinuousMain
open GoldbachType2SignedSparse (centralRow)
open scoped Interval

namespace GoldbachType2B33OuterIntegral

noncomputable section

private theorem exact_radius_lower (n : ℕ) (hn : 2≤n) :
    (n:ℝ)^(-(6/7):ℝ)≤radius n := by
  have hn₁ : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  have hB₁ : 1≤cutoffB n := (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hn₁ (by norm_num))
  have hBR : (1:ℝ)≤cutoffB n := by exact_mod_cast hB₁
  have hfloor := Nat.lt_floor_add_one ((n:ℝ)^(1/3:ℝ))
  have hB : (n:ℝ)^(1/3:ℝ)≤2*(cutoffB n:ℝ) := by
    change (n:ℝ)^(1/3:ℝ)<(cutoffB n:ℝ)+1 at hfloor
    linarith
  have hlog : 1≤Nat.log 2 (n+2) :=
    Nat.le_log_of_pow_le (by norm_num) (by simp)
  have hH : 2*cutoffB n≤arcHeight n := by
    unfold arcHeight
    calc
      _ ≤ 256*cutoffB n := by omega
      _ = (256*cutoffB n)*1 := by simp
      _ ≤ _ := Nat.mul_le_mul_left _ (one_le_pow₀ hlog)
  unfold radius
  apply (le_div_iff₀ hn₀).mpr
  have hPow : (n:ℝ)^(-(6/7):ℝ)*(n:ℝ)=(n:ℝ)^(1/7:ℝ) := by
    nth_rw 2 [←Real.rpow_one (n:ℝ)]
    rw [←Real.rpow_add hn₀]
    congr 1
    norm_num
  rw [hPow]
  exact (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num : (1/7:ℝ)≤1/3)).trans
    (hB.trans (by exact_mod_cast hH))

private theorem radius_upper :
    ∀ᶠ n : ℕ in atTop, radius n≤(n:ℝ)^(-(5/8):ℝ) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun x : ℝ => (Real.log x)^2/x^(1/24:ℝ)) atTop (nhds 0) := by
    simpa only [Real.rpow_ofNat] using
      (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1/24)).tendsto_div_nhds_zero
  filter_upwards [(h0.comp ht).eventually_lt_const (by norm_num : (0:ℝ)<1/16384),
    eventually_ge_atTop (2:ℕ)] with n hSmall hn
  have hn₁ : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  have hLn : 0≤Real.log (n:ℝ) := Real.log_nonneg hn₁
  have hN : Real.log ((n+1:ℕ):ℝ)≤2*Real.log (n:ℝ) := by
    apply (Real.log_le_log (by positivity) ?_).trans (log_double_le n hn)
    push_cast
    linarith
  have hlg : (Nat.log 2 (n+2):ℝ)≤8*Real.log (n:ℝ) := by
    have hh := log2_succ_le_four_log (n+1) (by omega)
    linarith only [hh,hN]
  have hCut : (cutoffB n:ℝ)≤(n:ℝ)^(1/3:ℝ) := Nat.floor_le (by positivity)
  have hA : (arcHeight n:ℝ)≤16384*(n:ℝ)^(1/3:ℝ)*(Real.log (n:ℝ))^2 := by
    have hcast : (arcHeight n:ℝ)=256*(cutoffB n:ℝ)*(Nat.log 2 (n+2):ℝ)^2 := by
      unfold arcHeight
      push_cast
      rfl
    rw [hcast]
    calc
      _ ≤ 256*((n:ℝ)^(1/3:ℝ))*(8*Real.log (n:ℝ))^2 := by gcongr
      _ = _ := by ring
  have hSmall' : 16384*(Real.log (n:ℝ))^2≤(n:ℝ)^(1/24:ℝ) := by
    have h := (div_lt_iff₀ (by positivity : 0<(n:ℝ)^(1/24:ℝ))).mp hSmall
    linarith only [h]
  have hPow : (n:ℝ)^(-(5/8):ℝ)*(n:ℝ)=(n:ℝ)^(3/8:ℝ) := by
    nth_rw 2 [←Real.rpow_one (n:ℝ)]
    rw [←Real.rpow_add hn₀]
    congr 1
    norm_num
  unfold radius
  apply (div_le_iff₀ hn₀).mpr
  rw [hPow]
  calc
    _ ≤ (n:ℝ)^(1/3:ℝ)*(16384*(Real.log (n:ℝ))^2) := hA.trans_eq (by ring)
    _ ≤ (n:ℝ)^(1/3:ℝ)*(n:ℝ)^(1/24:ℝ) := mul_le_mul_of_nonneg_left hSmall' (by positivity)
    _ = _ := by rw [←Real.rpow_add hn₀,show 1/3+1/24=(3/8:ℝ) by norm_num]

private theorem cross_bound (n : ℕ) (t : ℝ) :
    ‖signedCross n t‖ ≤ (∑ p ∈ retained n, ‖centralRow n p t‖)^2 := by
  have hp : ‖phase (-(n:ℝ)*t)‖=1 := by unfold phase; exact Complex.norm_exp_ofReal_mul_I _
  rw [signedCross,norm_mul,hp,mul_one]
  unfold actualCross
  calc
    _ ≤ ∑ p∈retained n, ∑ q∈retained n, ‖centralRow n p t‖*‖centralRow n q t‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
      refine (norm_sum_le _ _).trans ?_
      simp_rw [norm_mul]
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)
    _ = _ := by rw [pow_two,Finset.sum_mul_sum]

private theorem exterior_cross_envelope (n q a : ℕ) (hn : 2≤n)
    (hL : 1≤Real.log (n:ℝ)) (hq : 0<q) (ha : a.Coprime q) (har : a≤q)
    {ρ β : ℝ} (hρ : ρ≤(n:ℝ)^(-(5/8):ℝ)) (hSep : 2*(q:ℝ)*ρ≤1)
    (hLo : nearWidth n q≤ |β|) (hHi : |β|≤ρ/(q:ℝ)) :
    ‖signedCross n ((a:ℝ)/(q:ℝ)+β)‖ ≤
      (2*(270:ℝ)^2*(Real.log (n:ℝ))^6)*
        (((n:ℝ)^(35/48:ℝ))^2+1/((q:ℝ)^2*β^2)) := by
  let t := (a:ℝ)/(q:ℝ)+β
  let X := (n:ℝ)^(35/48:ℝ)
  let L := Real.log (n:ℝ)
  let Q := 1/((q:ℝ)*|β|)
  have henv := exterior_packet_envelope n q a hn hL hq ha har hρ hSep hLo hHi
  have hSquare := pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) henv 2
  have hQ : Q^2=1/((q:ℝ)^2*β^2) := by
    unfold Q
    rw [div_pow,mul_pow,sq_abs,one_pow]
  have hs : (X+Q)^2≤2*(X^2+Q^2) := by
    nlinarith only [sq_nonneg (X-Q)]
  calc
    _ ≤ (270*L^3*(X+Q))^2 := (cross_bound n t).trans hSquare
    _ = (270:ℝ)^2*L^6*(X+Q)^2 := by ring
    _ ≤ (270:ℝ)^2*L^6*(2*(X^2+Q^2)) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by change _=(2*(270:ℝ)^2*L^6)*(X^2+1/((q:ℝ)^2*β^2)); rw [←hQ]; ring

set_option maxHeartbeats 1800000 in
private theorem exterior_sum_raw (n : ℕ) (hn : 2^66≤n) (hL : 1≤Real.log (n:ℝ))
    (hρ : radius n≤(n:ℝ)^(-(5/8):ℝ)) :
    ‖outerSum n‖ ≤ (denominatorCutoff n:ℝ)*
      (2*(2*(270:ℝ)^2*(Real.log (n:ℝ))^6)*
        (radius n*((n:ℝ)^(35/48:ℝ))^2+((n:ℝ)^(-(6/7):ℝ))⁻¹)) := by
  let X := (n:ℝ)^(35/48:ℝ)
  let Z := (n:ℝ)^(-(6/7):ℝ)
  let R := denominatorCutoff n
  let K := 2*(270:ℝ)^2*(Real.log (n:ℝ))^6
  have hn₂ : 2≤n := (show 2≤2^66 by decide).trans hn
  have hn₁ : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  have hX : 0≤X := by unfold X; positivity
  have hZ : 0<Z := by unfold Z; positivity
  have hK : 0≤K := by unfold K; positivity
  have hρ₀ : 0≤radius n := by unfold radius; positivity
  have hRB : R≤cutoffB n := Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num))
  unfold outerSum
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _q ∈ Icc 1 R, 2*K*(radius n*X^2+Z⁻¹) := by
      apply sum_le_sum
      intro q hq
      have hq₀ : 0<q := (mem_Icc.mp hq).1
      have hqR : (0:ℝ)<q := by exact_mod_cast hq₀
      have hqB : (q:ℝ)≤cutoffB n := by exact_mod_cast (mem_Icc.mp hq).2.trans hRB
      let w := nearWidth n q
      let v := radius n/(q:ℝ)
      have hw : 0<w := by unfold w nearWidth; positivity
      have hwv : w≤v := div_le_div_of_nonneg_right (exact_radius_lower n hn₂) hqR.le
      have hv : 0≤v := hw.le.trans hwv
      have hSep : 2*(q:ℝ)*radius n≤1 := by
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqB (by norm_num))
          hρ₀).trans (exact_arc_separation n hn).le
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _a∈reduced q, 2*K*(v*X^2+1/((q:ℝ)^2*w)) := by
          apply sum_le_sum
          intro a ha
          have ha' := mem_filter.mp ha
          let f (β : ℝ) := signedCross n ((a:ℝ)/(q:ℝ)+β)
          have hf : Continuous f := (signed_continuous n).comp (continuous_const.add continuous_id)
          change ‖(∫ β in -v.. -w, f β)+(∫ β in w..v, f β)‖ ≤ _
          exact both_sides f hf hw hwv hqR hK (X:=X) fun _ hLo hHi =>
            exterior_cross_envelope n q a hn₂ hL hq₀ ha'.2
              (Nat.le_of_lt (mem_range.mp ha'.1)) hρ hSep hLo hHi
        _ = ((reduced q).card:ℝ)*(2*K*(v*X^2+1/((q:ℝ)^2*w))) := by simp [nsmul_eq_mul]
        _ ≤ (q:ℝ)*(2*K*(v*X^2+1/((q:ℝ)^2*w))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (card_le_card (filter_subset (fun a => a.Coprime q) (range q))).trans_eq
            (Finset.card_range q)
        _ = _ := by
          unfold v w nearWidth
          change (q:ℝ)*(2*K*(radius n/q*X^2+1/((q:ℝ)^2*(Z/q))))=_
          field_simp
    _ = _ := by
      simp [nsmul_eq_mul,Nat.card_Icc,R,K,X,Z]

set_option maxHeartbeats 1300000 in
theorem exterior_budget (n : ℕ) (hn : 2^66≤n) (hL : 1≤Real.log (n:ℝ))
    (hρ : radius n≤(n:ℝ)^(-(5/8):ℝ)) :
    ‖outerSum n‖≤8*(270:ℝ)^2*(Real.log (n:ℝ))^6*(n:ℝ)^(55/56:ℝ) := by
  let X := (n:ℝ)^(35/48:ℝ)
  let Z := (n:ℝ)^(-(6/7):ℝ)
  let R := denominatorCutoff n
  let K := 2*(270:ℝ)^2*(Real.log (n:ℝ))^6
  have hn₁ : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  have hR : (R:ℝ)≤(n:ℝ)^(1/8:ℝ) := Nat.floor_le (by positivity)
  have hρ₀ : 0≤radius n := by unfold radius; positivity
  have hK : 0≤2*K := by unfold K; positivity
  calc
    _ ≤ (R:ℝ)*(2*K*(radius n*X^2+Z⁻¹)) := exterior_sum_raw n hn hL hρ
    _ ≤ (n:ℝ)^(1/8:ℝ)*(2*K*((n:ℝ)^(-(5/8):ℝ)*X^2+Z⁻¹)) := by
      have he := add_le_add (mul_le_mul_of_nonneg_right hρ (sq_nonneg X)) (le_refl (Z⁻¹))
      exact mul_le_mul hR (mul_le_mul_of_nonneg_left he hK) (by positivity) (by positivity)
    _ = 2*K*((n:ℝ)^(23/24:ℝ)+(n:ℝ)^(55/56:ℝ)) := by
      have hA : (n:ℝ)^(1/8:ℝ)*((n:ℝ)^(-(5/8):ℝ)*X^2)=(n:ℝ)^(23/24:ℝ) := by
        unfold X
        rw [←Real.rpow_mul_natCast hn₀.le,←Real.rpow_add hn₀,←Real.rpow_add hn₀]
        congr 1
        norm_num
      have hB : (n:ℝ)^(1/8:ℝ)*Z⁻¹=(n:ℝ)^(55/56:ℝ) := by
        unfold Z
        rw [←Real.rpow_neg hn₀.le,←Real.rpow_add hn₀]
        congr 1
        norm_num
      calc
        _ = 2*K*((n:ℝ)^(1/8:ℝ)*((n:ℝ)^(-(5/8):ℝ)*X^2)+(n:ℝ)^(1/8:ℝ)*Z⁻¹) := by ring
        _ = _ := congrArg (fun z : ℝ => 2*K*z) (congrArg₂ (·+·) hA hB)
    _ ≤ _ := by
      have hh := Real.rpow_le_rpow_of_exponent_le hn₁ (show (23/24:ℝ)≤55/56 by norm_num)
      exact (mul_le_mul_of_nonneg_left (add_le_add hh (le_refl ((n:ℝ)^(55/56:ℝ)))) hK).trans_eq
        (by unfold K; ring)

theorem outer_sublinear (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ‖outerSum n‖≤ε*(n:ℝ) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp ht
  have h0 : Tendsto (fun x : ℝ => (Real.log x)^6/x^(1/56:ℝ)) atTop (nhds 0) := by
    simpa only [Real.rpow_ofNat] using
      (isLittleO_log_rpow_rpow_atTop (6:ℝ) (by norm_num : (0:ℝ)<1/56)).tendsto_div_nhds_zero
  let D := 8*(270:ℝ)^2
  have hD : 0<D := by unfold D; norm_num
  filter_upwards [hlog.eventually (eventually_ge_atTop 1),radius_upper,
    (h0.comp ht).eventually_lt_const (show 0<ε/D by positivity),eventually_ge_atTop (2^66:ℕ)]
    with n hL hρ hSmall hn
  have hn₀ : (0:ℝ)<n := by exact_mod_cast (show 0<n from (by decide : 0<2^66).trans_le hn)
  have hp : 0<(n:ℝ)^(1/56:ℝ) := by positivity
  have hS : D*(Real.log (n:ℝ))^6≤ε*(n:ℝ)^(1/56:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hp).mp hSmall).le hD.le
    exact hh.trans_eq (by field_simp)
  have he : (n:ℝ)^(1/56:ℝ)*(n:ℝ)^(55/56:ℝ)=(n:ℝ) := by
    rw [←Real.rpow_add hn₀,show 1/56+55/56=(1:ℝ) by norm_num,Real.rpow_one]
  exact (exterior_budget n hn hL hρ).trans
    ((mul_le_mul_of_nonneg_right hS (by positivity)).trans_eq (by rw [mul_assoc,he]))

theorem masked_sublinear (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ‖masked n‖≤ε*(n:ℝ) := by
  filter_upwards [near_sum_sublinear (ε/2) (half_pos hε),
    outer_sublinear (ε/2) (half_pos hε),eventually_ge_atTop (2^66:ℕ)]
    with n hNear hOuter hn
  rw [original_mask_split n hn]
  exact (norm_add_le _ _).trans ((add_le_add hNear hOuter).trans_eq (by ring))


end
end GoldbachType2B33OuterIntegral
end Type2B33OuterIntegral

section Type2B33FrozenTarget

open Finset Filter MeasureTheory GoldbachTransitionSquare GoldbachType2CentralDeepBound
  GoldbachType2FareyShellEnergy GoldbachType2ExactWideArcIntegral GoldbachType2B33NearCentre
  GoldbachType2B33ContinuousMain GoldbachType2B33FrozenArcSplit GoldbachType2B33OuterIntegral
open GoldbachType2SignedSparse (centralRow centralRow_frozen)
open scoped Interval

set_option maxHeartbeats 1000000 in
theorem Conjectures.Cuts.Task86753171b92083da03d1e8e0 : (by
  classical
  exact have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x1) : ℂ) * Complex.I); have x2 : ℕ → ℝ → ℕ := fun (x2 : ℕ) (x3 : ℝ) => ⌊(↑x2 : ℝ) ^ x3⌋₊; have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => ∑ x5 ∈ x4.divisors with x2 x3 (1 / 16 : ℝ) < x5, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x5) : ℝ); have x4 : ℕ → ℕ → Set ℝ := fun (x4 x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), x5 < x7 ∧ x7 ≤ x2 x4 (1 / 3 : ℝ) ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - (↑x8 : ℝ) / (↑x7 : ℝ)| ≤ (↑((256 : ℕ) * x2 x4 (1 / 3 : ℝ) * Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x7 : ℝ) * (↑x4 : ℝ))}; have x5 : ℕ → Finset ℕ := fun (x5 : ℕ) => {x6 ∈ Finset.Icc (1 : ℕ) x5 | Nat.Prime x6 ∧ x2 x5 (1 / 4 : ℝ) < x6}; have x6 : ℕ → ℕ → ℝ → ℂ := fun (x6 x7 : ℕ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x6 / x7 + (1 : ℕ)), (if x2 x6 (1 / 3 : ℝ) < x9 ∧ x9 ≤ x2 x6 (2 / 3 : ℝ) ∧ x2 x6 (1 / 16 : ℝ) < x7 then (↑(x3 x6 x9 * Real.log (↑x7 : ℝ)) : ℂ) else (0 : ℂ)) * x1 ((↑x9 : ℝ) * (↑x7 : ℝ) * x8); have x7 : Set ℝ → ℕ → (ℝ → ℂ) → ℂ := fun (x7 : Set ℝ) (x8 : ℕ) (x9 : ℝ → ℂ) => ∫ (x10 : ℝ) in (0 : ℝ)..(1 : ℝ), x7.indicator (fun (x11 : ℝ) => x9 x11 * x1 (-(↑x8 : ℝ) * x11)) x10; have x8 : ℕ → ℝ → ℂ := fun (x8 : ℕ) (x9 : ℝ) => ∑ x10 ∈ x5 x8, x6 x8 x10 x9 * x6 x8 x10 x9; have x9 : ℕ → ℝ → ℂ := fun (x9 : ℕ) (x10 : ℝ) => ∑ x11 ∈ x5 x9, x6 x9 x11 x10; ∀ (x10 : ℝ), (0 : ℝ) < x10 → ∃ (x12 : ℕ), ∀ x13 ≥ x12, Even x13 → ‖x7 (x4 x13 (0 : ℕ) \ x4 x13 (x2 x13 (1 / 8 : ℝ))) x13 fun (x16 : ℝ) => x9 x13 x16 * x9 x13 x16 - x8 x13 x16‖ ≤ x10 * (↑x13 : ℝ)
  ) := by
  classical
  intro E K M W F P J D T ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (masked_sublinear ε hε)
  refine ⟨N,fun n hn _ => ?_⟩
  have hW₀ : arcs (cutoffB n) (radius n)=W n 0 := by
    ext t
    unfold arcs radius W K GoldbachType2FareyShellEnergy.center
    simp only [Set.mem_ofPred_eq,div_div,mul_comm (n:ℝ)]
    rfl
  have hW₁ : arcsAbove (cutoffB n) (denominatorCutoff n) (radius n)=W n (K n (1/8)) := by
    ext t
    unfold arcsAbove radius W K GoldbachType2FareyShellEnergy.center
    simp only [Set.mem_ofPred_eq,div_div,mul_comm (n:ℝ)]
    rfl
  have hF : retained n=F n := rfl
  have hP (p : ℕ) (t : ℝ) : centralRow n p t=P n p t := centralRow_frozen n p t
  have hSigned : signedCross n=(fun t => (T n t*T n t-D n t)*E (-(n:ℝ)*t)) := by
    funext t
    unfold signedCross T D
    rw [actual_cross_identity]
    simp_rw [hF,hP]
    rfl
  have hJ : masked n=J (W n 0 \ W n (K n (1/8))) n (fun t => T n t*T n t-D n t) := by
    unfold masked
    rw [hW₀,hW₁,hSigned]
  rw [←hJ]
  exact hN n hn

end Type2B33FrozenTarget

