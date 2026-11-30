import Mathlib
import Conjectures.Goldbach.Type2FixedTargetReciprocalError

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
  have reduce (a : ℕ) (t : ℝ) : g (t + P*(a / Q)) = g (t + ((Nat.mod (p*a) q : ℕ) : ℝ)/Q) := by
    have h : ((Nat.mod (p*a) q : ℕ) : ℝ) + Q * (((p*a)/q : ℕ) : ℝ) = P*a := by
      dsimp [P,Q]
      exact_mod_cast Nat.mod_add_div (p*a) q
    have h' : P*((a : ℝ)/Q) = ((Nat.mod (p*a) q : ℕ) : ℝ)/Q + (((p*a)/q : ℕ) : ℝ) := by
      field_simp
      linarith
    rw [h', ← add_assoc]
    simpa only [mul_one] using
      (hgper.nat_mul ((p*a)/q)) (t + ((Nat.mod (p*a) q : ℕ) : ℝ)/Q)
  change (∑ a ∈ range q, ∫ t in ((a : ℝ)/Q-r)..((a : ℝ)/Q+r), g (P*t)) ≤ _
  simp_rw [shift, scale, reduce]
  rw [← mul_sum]
  have hPermuted :
      (∑ a ∈ range q, ∫ t in (-P*r)..(P*r), g (t + (Nat.mod (p*a) q : ℝ)/Q)) =
        ∑ a ∈ range q, ∫ t in (-P*r)..(P*r), g (t + (a:ℝ)/Q) :=
    GoldbachTransitionSquare.permuted_grid_sum p q hq hc
      (fun a => ∫ t in (-P*r)..(P*r), g (t + (a:ℝ)/Q))
  rw [hPermuted]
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
  let σ : ℕ → ℕ := fun a => Nat.mod (p*a) q
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hcop (a : ℕ) : (σ a).Coprime q ↔ a.Coprime q := by
    have h0 (b : ℕ) : (Nat.mod b q).Coprime q ↔ b.Coprime q := by
      change Nat.gcd (Nat.mod b q) q = 1 ↔ Nat.gcd b q = 1
      have hgcd : Nat.gcd (Nat.mod b q) q = Nat.gcd b q :=
        (Nat.gcd_rec q b).symm.trans (Nat.gcd_comm q b)
      rw [hgcd]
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
  let shift := fun a : ℕ => Nat.mod (a+q) d
  have hd : 0 < d := Nat.mul_pos hp hq
  have hP : 0 < (p:ℝ) := by exact_mod_cast hp
  have hQ : 0 < (q:ℝ) := by exact_mod_cast hq
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  have shift_mod (a : ℕ) : Nat.mod (shift a) q = Nat.mod a q := by
    dsimp [shift]
    calc
      _ = Nat.mod (a+q) q := Nat.mod_mod_of_dvd _ (dvd_mul_left q p)
      _ = _ := Nat.add_mod_right a q
  have coprime_shift (a : ℕ) : (shift a).Coprime q ↔ a.Coprime q := by
    change Nat.gcd (shift a) q = 1 ↔ Nat.gcd a q = 1
    have gcd_mod (b : ℕ) : Nat.gcd b q = Nat.gcd (Nat.mod b q) q :=
      (Nat.gcd_comm b q).trans (Nat.gcd_rec q b)
    rw [gcd_mod (shift a),gcd_mod a,shift_mod]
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

open Finset MeasureTheory GoldbachTransitionSquare DyadicMixedB4Fourier
  GoldbachType2ActualDiagonal GoldbachType2DiagonalArcRemoval GoldbachType2SignedResonantArcs
open scoped Interval

namespace GoldbachType2EqualPrimeFrozen

noncomputable section

def frozenRow (n U L A p : ℕ) (t : ℝ) : ℂ :=
  ∑ a ∈ range (n/p+1), (((if L<a ∧ a≤A ∧ U<p then
      (∑ d ∈ a.divisors.filter (fun d => U<d), ((ArithmeticFunction.moebius d : ℤ) : ℝ))*Real.log p
      else 0) : ℝ):ℂ)*phase ((a:ℝ)*(p:ℝ)*t)

theorem frozenRow_eq_packet (n U L A p : ℕ) (t : ℝ) :
    frozenRow n U L A p t = packet n U L A p ((p:ℝ)*t) := by
  unfold frozenRow packet
  refine sum_congr rfl fun a _ => ?_
  have h : phase ((a:ℝ)*(p:ℝ)*t) = mode (a:ℤ) ((p:ℝ)*t) := by
    unfold phase mode frequency
    push_cast
    congr 1
    ring
  by_cases ha : L<a ∧ a≤A ∧ U<p <;> simp [ha,h,packetCoeff,lowMoebiusWeight]

theorem equal_explicit (n U L A L' A' K : ℕ) :
    equalPrimeValue n U L A L' A' (cutoffB n) K (radius n) =
      ∑ p ∈ (Icc 1 n).filter (fun p => p.Prime ∧ K<p),
        ∫ t in (0:ℝ)..1, (wide n (cutoffB n) (radiusNumerator n))ᶜ.indicator
          (fun t => frozenRow n U L A p t*frozenRow n U L' A' p t*phase (-(n:ℝ)*t)) t := by
  unfold equalPrimeValue primesAbove
  refine sum_congr rfl fun p _ => ?_
  unfold masked
  rw [arcs_eq_frozen]
  apply congrArg (fun F => ∫ t in (0:ℝ)..1, (wide n (cutoffB n) (radiusNumerator n))ᶜ.indicator F t)
  funext t
  have h : mode (-(n:ℤ)) t = phase (-(n:ℝ)*t) := by
    unfold mode frequency phase
    push_cast
    congr 1
    ring
  simp only [twist,packetPair,←frozenRow_eq_packet,h]

end
end GoldbachType2EqualPrimeFrozen

end

open Finset MeasureTheory Filter Topology GoldbachTransitionSquare
  GoldbachType2ActualDiagonal
open scoped Interval

private theorem negligible_power {f : ℕ → ℂ} {θ : ℝ} (hθ : θ<1)
    (hBound : ∃ C : ℝ, 0<C ∧ ∃ N : ℕ, ∀ n ≥ N, ‖f n‖ ≤ C*(n:ℝ)^θ) :
    ∀ e : ℝ, 0<e → ∃ N : ℕ, ∀ n : ℕ, N≤n → ‖f n‖≤e*(n:ℝ) := by
  intro e he
  obtain ⟨C,hC,N,hN⟩ := hBound
  have hSmall : 0 < 1-θ := sub_pos.2 hθ
  have hLim : Tendsto (fun n : ℕ => C*(n:ℝ)^(-(1-θ))) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (n:ℝ)^(-(1-θ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hSmall).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul h
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hLim.eventually_lt_const he)
  refine ⟨max 1 (max N M),?_⟩
  intro n hn
  have hn1 : 1≤n := (le_max_left _ _).trans hn
  have hnN : N≤n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnM : M≤n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  calc
    _ ≤ C*(n:ℝ)^θ := hN n hnN
    _ = C*(n:ℝ)^(-(1-θ)+1) := by rw [show -(1-θ)+1=θ by ring]
    _ = (C*(n:ℝ)^(-(1-θ)))*(n:ℝ) := by
      rw [Real.rpow_add hp,Real.rpow_one,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hM n hnM).le hp.le

open Finset MeasureTheory GoldbachTransitionSquare GoldbachType2ActualDiagonal
open scoped Interval

noncomputable def explicitB33Row (n p : ℕ) (t : ℝ) : ℂ :=
  ∑ a ∈ range (n/p+1),
    (if cutoffB n < a ∧ a ≤ centralEnd n ∧ cutoffU n < p then
      ((lowMoebiusWeight (cutoffU n) a*Real.log (p:ℝ):ℝ):ℂ) else 0) *
      phase ((a:ℝ)*(p:ℝ)*t)

private theorem row_eq (n p : ℕ) (t : ℝ) :
    explicitB33Row n p t =
      GoldbachType2EqualPrimeFrozen.frozenRow n (cutoffU n) (cutoffB n) (centralEnd n) p t := by
  unfold explicitB33Row GoldbachType2EqualPrimeFrozen.frozenRow
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : cutoffB n < a ∧ a ≤ centralEnd n ∧ cutoffU n < p
  · simp [h,lowMoebiusWeight]
  · simp [h]

noncomputable def explicitB33Diag (n : ℕ) : ℂ :=
  ∑ p ∈ (Icc 1 n).filter (fun p => p.Prime ∧ cutoffL n < p),
    ∫ t in (0:ℝ)..1, (wide n (cutoffB n) (radiusNumerator n))ᶜ.indicator
      (fun x => explicitB33Row n p x*explicitB33Row n p x*phase (-(n:ℝ)*x)) t

private theorem diag_eq (n : ℕ) : explicitB33Diag n = b33Diagonal n := by
  unfold explicitB33Diag b33Diagonal
  rw [GoldbachType2EqualPrimeFrozen.equal_explicit]
  simp only [row_eq]


set_option maxHeartbeats 1800000 in
theorem Conjectures.Cuts.Task1c1742eea7babea1c4733065 :
    (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x1) : ℂ) * Complex.I); have x2 : ℕ → ℝ → ℕ := fun (x2 : ℕ) (x3 : ℝ) => ⌊(↑x2 : ℝ) ^ x3⌋₊; have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => ∑ x5 ∈ x4.divisors with x2 x3 (1 / 16 : ℝ) < x5, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x5) : ℝ); have x4 : ℕ → Set ℝ := fun (x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x2 x4 (1 / 3 : ℝ) ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - (↑x7 : ℝ) / (↑x6 : ℝ)| ≤ (↑((256 : ℕ) * x2 x4 (1 / 3 : ℝ) * Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x6 : ℝ) * (↑x4 : ℝ))}; have x5 : ℕ → Finset ℕ := fun (x5 : ℕ) => {x6 ∈ Finset.Icc (1 : ℕ) x5 | Nat.Prime x6 ∧ x2 x5 (1 / 4 : ℝ) < x6}; have x6 : ℕ → ℕ → ℝ → ℂ := fun (x6 x7 : ℕ) (x8 : ℝ) => ∑ x9 ∈ Finset.range (x6 / x7 + (1 : ℕ)), (if x2 x6 (1 / 3 : ℝ) < x9 ∧ x9 ≤ x2 x6 (2 / 3 : ℝ) ∧ x2 x6 (1 / 16 : ℝ) < x7 then (↑(x3 x6 x9 * Real.log (↑x7 : ℝ)) : ℂ) else (0 : ℂ)) * x1 ((↑x9 : ℝ) * (↑x7 : ℝ) * x8); have x7 : Set ℝ → ℕ → (ℝ → ℂ) → ℂ := fun (x7 : Set ℝ) (x8 : ℕ) (x9 : ℝ → ℂ) => ∫ (x10 : ℝ) in (0 : ℝ)..(1 : ℝ), x7.indicator (fun (x11 : ℝ) => x9 x11 * x1 (-(↑x8 : ℝ) * x11)) x10; ∀ (x8 : ℝ), (0 : ℝ) < x8 → ∃ (x10 : ℕ), ∀ x11 ≥ x10, ‖∑ x13 ∈ x5 x11, x7 (x4 x11)ᶜ x11 fun (x14 : ℝ) => x6 x11 x13 x14 * x6 x11 x13 x14‖ ≤ x8 * (↑x11 : ℝ)) := by
  have hBig : ∃ C : ℝ, 0<C ∧ ∃ N : ℕ, ∀ n ≥ N,
      ‖b33Diagonal n‖ ≤ C*(n:ℝ)^(31/40:ℝ) := by
    obtain ⟨C,hC,N,hC'⟩ := b23_b33_equalPrime_saving
    exact ⟨C,hC,N,fun n hn => (hC' n hn).2⟩
  change ∀ e : ℝ, 0<e → ∃ N : ℕ, ∀ n : ℕ, N≤n → ‖explicitB33Diag n‖ ≤ e*(n:ℝ)
  simp only [diag_eq]
  exact negligible_power (θ := (31/40:ℝ)) (by norm_num) hBig
