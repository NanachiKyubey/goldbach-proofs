import Mathlib
import Conjectures.Goldbach.CosetLograngeAp

namespace T62

open Finset
open scoped ComplexConjugate

noncomputable section

def ee (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

theorem ee_add (s t : ℝ) : ee (s + t) = ee s * ee t := by
  unfold ee
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_ee (t : ℝ) : ‖ee t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem ee_int (n : ℤ) : ee (n : ℝ) = 1 := by
  unfold ee
  rw [show (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) = (n : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

theorem ee_nat (n : ℕ) : ee (n : ℝ) = 1 := by
  simpa using ee_int n

theorem ee_add_int (t : ℝ) (n : ℤ) : ee (t + n) = ee t := by
  rw [ee_add, ee_int, mul_one]

theorem ee_add_nat (t : ℝ) (n : ℕ) : ee (t + n) = ee t := by
  rw [ee_add, ee_nat, mul_one]

theorem ee_zero : ee 0 = 1 := by simp [ee]

theorem norm_ee_sub_one_le (t : ℝ) : ‖ee t - 1‖ ≤ 2 * Real.pi * |t| := by
  unfold ee
  rw [mul_comm _ Complex.I]
  calc _ ≤ ‖2 * Real.pi * t‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = _ := by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * Real.pi)]

theorem norm_ee_sub_ee (s t : ℝ) : ‖ee s - ee t‖ ≤ 2 * Real.pi * |s - t| := by
  have h : ee s = ee t * ee (s - t) := by rw [← ee_add]; congr 1; ring
  rw [h, show ee t * ee (s - t) - ee t = ee t * (ee (s - t) - 1) by ring, norm_mul, norm_ee, one_mul]
  exact norm_ee_sub_one_le _

theorem norm_ee_sub_one_ge {δ s : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ s) (h2 : s ≤ 1 - δ) :
    4 * δ ≤ ‖ee s - 1‖ := by
  unfold ee
  rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  have hs : 2 * Real.pi * s / 2 = Real.pi * s := by ring
  rw [hs]
  have hpi := Real.pi_pos
  rcases le_total s (1 / 2) with hs2 | hs2
  · have h := Real.mul_le_sin (x := Real.pi * s) (by nlinarith) (by nlinarith)
    have e : 2 / Real.pi * (Real.pi * s) = 2 * s := by field_simp
    rw [e] at h
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith
  · have hsin : Real.sin (Real.pi * s) = Real.sin (Real.pi * (1 - s)) := by
      rw [show Real.pi * (1 - s) = Real.pi - Real.pi * s by ring, Real.sin_pi_sub]
    have h := Real.mul_le_sin (x := Real.pi * (1 - s)) (by nlinarith) (by nlinarith)
    have e : 2 / Real.pi * (Real.pi * (1 - s)) = 2 * (1 - s) := by field_simp
    rw [e] at h
    rw [hsin, abs_of_nonneg (by nlinarith)]
    nlinarith

theorem psi_int {N : ℕ} [NeZero N] (n : ℤ) :
    ZMod.stdAddChar (n : ZMod N) = ee ((n : ℝ) / N) := by
  rw [ZMod.stdAddChar_coe]
  unfold ee
  congr 1
  push_cast
  ring

theorem psi_nat {N : ℕ} [NeZero N] (n : ℕ) :
    ZMod.stdAddChar (n : ZMod N) = ee ((n : ℝ) / N) := by
  simpa using psi_int (N := N) (n : ℤ)

theorem psi_mul_val {N : ℕ} [NeZero N] (n : ℕ) (k : ZMod N) :
    ZMod.stdAddChar ((n : ZMod N) * k) = ee ((n : ℝ) * k.val / N) := by
  have h : (n : ZMod N) * k = ((n * k.val : ℕ) : ZMod N) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [h, psi_nat]
  push_cast
  ring_nf

theorem norm_psi {N : ℕ} [NeZero N] (x : ZMod N) : ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem conj_psi {N : ℕ} [NeZero N] (x : ZMod N) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) :=
  (AddChar.map_neg_eq_conj _ x).symm

theorem norm_sq_eq_re (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

theorem psi_orth {N : ℕ} [NeZero N] (u v : ZMod N) :
    ∑ k : ZMod N, ZMod.stdAddChar (u * k) * conj (ZMod.stdAddChar (v * k)) =
      if u = v then (N : ℂ) else 0 := by
  have h : ∀ k : ZMod N, ZMod.stdAddChar (u * k) * conj (ZMod.stdAddChar (v * k)) =
      ZMod.stdAddChar (k * (u - v)) := by
    intro k
    rw [conj_psi, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [h]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N)]
  by_cases huv : u = v
  · simp [huv, ZMod.card]
  · simp [huv, sub_ne_zero.mpr huv]

theorem parseval {N : ℕ} [NeZero N] {ι : Type*} (s : Finset ι) (y : ι → ZMod N)
    (hy : Set.InjOn y s) (γ : ι → ℂ) :
    ∑ k : ZMod N, ‖∑ i ∈ s, γ i * ZMod.stdAddChar (y i * k)‖ ^ 2 =
      N * ∑ i ∈ s, ‖γ i‖ ^ 2 := by
  have expand : ∀ k : ZMod N,
      (∑ i ∈ s, γ i * ZMod.stdAddChar (y i * k)) * conj (∑ j ∈ s, γ j * ZMod.stdAddChar (y j * k)) =
      ∑ i ∈ s, ∑ j ∈ s, γ i * conj (γ j) *
        (ZMod.stdAddChar (y i * k) * conj (ZMod.stdAddChar (y j * k))) := by
    intro k
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul (starRingEnd ℂ)]
    ring
  have total : ∑ k : ZMod N,
      (∑ i ∈ s, γ i * ZMod.stdAddChar (y i * k)) * conj (∑ j ∈ s, γ j * ZMod.stdAddChar (y j * k)) =
      (N : ℂ) * ∑ i ∈ s, γ i * conj (γ i) := by
    simp_rw [expand]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_comm]
    have hj : ∀ j ∈ s, ∑ k : ZMod N, γ i * conj (γ j) *
        (ZMod.stdAddChar (y i * k) * conj (ZMod.stdAddChar (y j * k))) =
        γ i * conj (γ j) * (if y i = y j then (N : ℂ) else 0) := by
      intro j _
      rw [← Finset.mul_sum, psi_orth]
    rw [Finset.sum_congr rfl hj, Finset.sum_eq_single i]
    · simp only [ite_true]; ring
    · intro j hj' hji
      have hne : ¬ y i = y j := fun e => hji (hy hi hj' e).symm
      simp [hne]
    · intro h; exact absurd hi h
  have lhs : ∑ k : ZMod N, ‖∑ i ∈ s, γ i * ZMod.stdAddChar (y i * k)‖ ^ 2 =
      (∑ k : ZMod N, (∑ i ∈ s, γ i * ZMod.stdAddChar (y i * k)) *
        conj (∑ j ∈ s, γ j * ZMod.stdAddChar (y j * k))).re := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ => norm_sq_eq_re _
  rw [lhs, total, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_sq_eq_re (γ i)]
  simp

theorem cs_bound {ι : Type*} [Fintype ι] (A : Finset ι) (S φ : ι → ℂ)
    (hφ : ∀ i ∉ A, φ i = 0) :
    ‖∑ i, S i * conj (φ i)‖ ^ 2 ≤ (∑ i ∈ A, ‖S i‖ ^ 2) * ∑ i, ‖φ i‖ ^ 2 := by
  have h1 : ∑ i, S i * conj (φ i) = ∑ i ∈ A, S i * conj (φ i) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    rw [hφ i hi]
    simp
  have h2 : ‖∑ i ∈ A, S i * conj (φ i)‖ ≤ ∑ i ∈ A, ‖S i‖ * ‖φ i‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_mul, Complex.norm_conj]
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq A (fun i => ‖S i‖) (fun i => ‖φ i‖)
  have h4 : ∑ i ∈ A, ‖φ i‖ ^ 2 ≤ ∑ i, ‖φ i‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
  rw [h1]
  calc ‖∑ i ∈ A, S i * conj (φ i)‖ ^ 2 ≤ (∑ i ∈ A, ‖S i‖ * ‖φ i‖) ^ 2 := by
        gcongr
    _ ≤ (∑ i ∈ A, ‖S i‖ ^ 2) * ∑ i ∈ A, ‖φ i‖ ^ 2 := h3
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left h4
        exact Finset.sum_nonneg fun _ _ => by positivity


theorem coprime_mod_iff (x q : ℕ) : Nat.Coprime (HMod.hMod x q) q ↔ Nat.Coprime x q := by
  unfold Nat.Coprime
  rw [← Nat.gcd_rec q x, Nat.gcd_comm]

theorem ee_mod (n q : ℕ) (hq : 0 < q) :
    ee ((n : ℝ) / q) = ee (((HMod.hMod n q : ℕ) : ℝ) / q) := by
  have h := Nat.mod_add_div n q
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have e : (n : ℝ) / q = ((HMod.hMod n q : ℕ) : ℝ) / q + ((n / q : ℕ) : ℝ) := by
    rw [div_add' _ _ _ hq']
    congr 1
    exact_mod_cast (by rw [mul_comm]; exact h.symm)
  rw [e, ee_add_nat]

/-- The Ramanujan sum. -/
def ram (q a : ℕ) : ℂ := ∑ r ∈ (range q).filter (fun r => r.Coprime q), ee ((r : ℝ) * a / q)

theorem ram_unit (q a : ℕ) (hq : 0 < q) (ha : a.Coprime q) : ram q a = ram q 1 := by
  rcases Nat.lt_or_ge 1 q with h1 | h1
  · obtain ⟨b, -, hb⟩ := Nat.exists_mul_mod_eq_one_of_coprime ha h1
    have hb' : HMod.hMod (b * a) q = 1 := by rw [mul_comm]; exact hb
    unfold ram
    refine Finset.sum_nbij' (fun r => HMod.hMod (r * a) q) (fun r => HMod.hMod (r * b) q)
      ?_ ?_ ?_ ?_ ?_
    · intro r hr
      simp only [mem_filter, mem_range] at hr ⊢
      exact ⟨Nat.mod_lt _ hq, (coprime_mod_iff _ _).mpr (Nat.coprime_mul_iff_left.mpr ⟨hr.2, ha⟩)⟩
    · intro r hr
      simp only [mem_filter, mem_range] at hr ⊢
      have hbq : b.Coprime q := Nat.Coprime.coprime_dvd_left (dvd_mul_right b a)
        (by rw [← coprime_mod_iff, hb']; exact Nat.coprime_one_left q)
      exact ⟨Nat.mod_lt _ hq, (coprime_mod_iff _ _).mpr (Nat.coprime_mul_iff_left.mpr ⟨hr.2, hbq⟩)⟩
    · intro r hr
      simp only [mem_filter, mem_range] at hr
      rw [Nat.mod_mul_mod, mul_assoc, ← Nat.mul_mod_mod, hb, mul_one, Nat.mod_eq_of_lt hr.1]
    · intro r hr
      simp only [mem_filter, mem_range] at hr
      rw [Nat.mod_mul_mod, mul_assoc, ← Nat.mul_mod_mod, hb', mul_one, Nat.mod_eq_of_lt hr.1]
    · intro r _
      simp only [Nat.cast_one, mul_one]
      rw [← ee_mod _ _ hq]
      push_cast
      ring_nf
  · have : q = 1 := by omega
    subst this
    simp [ram]

theorem sum_range_ee (n : ℕ) (hn : 0 < n) :
    ∑ r ∈ range n, ee ((r : ℝ) / n) = if n = 1 then 1 else 0 := by
  by_cases hn1 : n = 1
  · subst hn1; simp [ee_zero]
  have : NeZero n := ⟨hn.ne'⟩
  have h1 : ∑ r ∈ range n, ee ((r : ℝ) / n) = ∑ x : ZMod n, ZMod.stdAddChar (x * 1) := by
    refine Finset.sum_nbij' (fun r => (r : ZMod n)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
    · intro r _; exact mem_univ _
    · intro x _; simp only [mem_range]; exact ZMod.val_lt x
    · intro r hr; simp only [mem_range] at hr; exact ZMod.val_natCast_of_lt hr
    · intro x _; exact ZMod.natCast_zmod_val x
    · intro r _; rw [mul_one, psi_nat]
  rw [h1, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n)]
  have h0 : (1 : ZMod n) ≠ 0 := by
    intro h
    have : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp (by exact_mod_cast h)
    exact hn1 (Nat.dvd_one.mp this)
  simp [h0, hn1]

theorem sum_divisors_ram (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, ram d 1 = ∑ r ∈ range n, ee ((r : ℝ) / n) := by
  have hmaps : ∀ r ∈ range n, n / Nat.gcd r n ∈ n.divisors := by
    intro r _
    simp only [Nat.mem_divisors]
    exact ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right r n), hn.ne'⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := range n) (t := n.divisors)
    (g := fun r => n / Nat.gcd r n) hmaps]
  · refine Finset.sum_congr rfl fun d hd => ?_
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    obtain ⟨m, hm⟩ := hdn
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; omega
      · exact h
    have hnm : n / m = d := by rw [hm]; exact Nat.mul_div_cancel _ hm0
    unfold ram
    refine Finset.sum_nbij' (fun s => s * m) (fun r => r / m) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      simp only [mem_filter, mem_range] at hs ⊢
      refine ⟨by rw [hm]; exact Nat.mul_lt_mul_of_pos_right hs.1 hm0, ?_⟩
      rw [hm, Nat.gcd_mul_right, hs.2, one_mul]
      exact Nat.mul_div_cancel _ hm0
    · intro r hr
      simp only [mem_filter, mem_range] at hr ⊢
      have hg0 : 0 < Nat.gcd r n := Nat.gcd_pos_of_pos_right _ hn
      have hgn : Nat.gcd r n * d = n := by
        rw [← hr.2]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_right r n)
      have hgm : Nat.gcd r n = m := by
        apply Nat.eq_of_mul_eq_mul_left hd0
        rw [mul_comm d, hgn, hm]
      rw [← hgm]
      refine ⟨?_, ?_⟩
      · rw [← hr.2]
        exact Nat.div_lt_div_of_lt_of_dvd (Nat.gcd_dvd_right r n) hr.1
      · rw [← hr.2]
        exact Nat.coprime_div_gcd_div_gcd hg0
    · intro s _
      exact Nat.mul_div_cancel _ hm0
    · intro r hr
      simp only [mem_filter, mem_range] at hr
      have hgn : Nat.gcd r n * d = n := by
        rw [← hr.2]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_right r n)
      have hgm : Nat.gcd r n = m := by
        apply Nat.eq_of_mul_eq_mul_left hd0
        rw [mul_comm d, hgn, hm]
      rw [← hgm]
      exact Nat.div_mul_cancel (Nat.gcd_dvd_left r n)
    · intro s _
      have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
      congr 1
      rw [hm]
      push_cast
      field_simp

theorem ram_one_eq (n : ℕ) (hn : 0 < n) : ram n 1 = ((ArithmeticFunction.moebius n : ℤ) : ℂ) := by
  have key := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq
    (f := fun d => ram d 1) (g := fun n => if n = 1 then (1 : ℂ) else 0)).mp
    (fun n hn => by rw [sum_divisors_ram n hn, sum_range_ee n hn]) n hn
  rw [← key, Nat.sum_divisorsAntidiagonal
    (fun a b => (ArithmeticFunction.moebius a) • (if b = 1 then (1 : ℂ) else 0))]
  rw [Finset.sum_eq_single n]
  · simp [Nat.div_self hn]
  · intro d hd hdn
    have hd' : d ∣ n := Nat.dvd_of_mem_divisors hd
    have : n / d ≠ 1 := by
      intro h
      apply hdn
      have := Nat.div_mul_cancel hd'
      rw [h, one_mul] at this
      exact this
    simp [this]
  · intro h
    exact absurd (Nat.mem_divisors_self n hn.ne') h

theorem norm_ram_le (q a : ℕ) (hq : 0 < q) (ha : a.Coprime q) : ‖ram q a‖ ≤ 1 := by
  rw [ram_unit q a hq ha, ram_one_eq q hq]
  have h := ArithmeticFunction.abs_moebius_le_one (n := q)
  rw [Complex.norm_intCast]
  exact_mod_cast h

theorem sum_le_sum_biUnion {α ι : Type*} [DecidableEq α] (I : Finset ι) (t : ι → Finset α)
    (s : Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) (hs : s ⊆ I.biUnion t) :
    ∑ x ∈ s, f x ≤ ∑ i ∈ I, ∑ x ∈ t i, f x := by
  classical
  induction I using Finset.induction_on generalizing s with
  | empty =>
    simp only [Finset.biUnion_empty, Finset.subset_empty] at hs
    subst hs
    simp
  | insert i I hi ih =>
    rw [Finset.biUnion_insert] at hs
    rw [Finset.sum_insert hi]
    have hu := Finset.sum_union_inter (s₁ := t i) (s₂ := I.biUnion t) (f := f)
    have hnn : 0 ≤ ∑ x ∈ t i ∩ I.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
    calc ∑ x ∈ s, f x ≤ ∑ x ∈ t i ∪ I.biUnion t, f x :=
          Finset.sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => hf x)
      _ ≤ ∑ x ∈ t i, f x + ∑ x ∈ I.biUnion t, f x := by linarith
      _ ≤ _ := by
          gcongr
          exact ih (I.biUnion t) subset_rfl

theorem prod_primes_le : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
    ∏ p ∈ S, p ≤ (S.card + 1) * ∏ p ∈ S, (p - 1) := by
  intro S
  induction S using Finset.induction_on_max with
  | empty => intro _; simp
  | insert a S hlt ih =>
    intro hS
    have ha : a.Prime := hS a (mem_insert_self a S)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
    have ha_notin : a ∉ S := fun h => lt_irrefl a (hlt a h)
    rw [prod_insert ha_notin, prod_insert ha_notin, card_insert_of_notMem ha_notin]
    have hcard : S.card + 2 ≤ a := by
      have hsub : S ⊆ Finset.Icc 2 (a - 1) := by
        intro p hp
        simp only [Finset.mem_Icc]
        have := hlt p hp
        exact ⟨(hS' p hp).two_le, by omega⟩
      have h1 := Finset.card_le_card hsub
      simp only [Nat.card_Icc] at h1
      have := ha.two_le
      omega
    have ih' := ih hS'
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by have := ha.two_le; omega⟩
    simp only [Nat.add_sub_cancel]
    set P := ∏ p ∈ S, p
    set P1 := ∏ p ∈ S, (p - 1)
    calc (b + 1) * P ≤ (b + 1) * ((S.card + 1) * P1) := Nat.mul_le_mul_left _ ih'
      _ = ((b + 1) * (S.card + 1)) * P1 := by ring
      _ ≤ ((S.card + 1 + 1) * b) * P1 := by
          apply Nat.mul_le_mul_right
          nlinarith
      _ = (S.card + 1 + 1) * (b * P1) := by ring

theorem totient_bound (n : ℕ) (hn : 0 < n) : n ≤ n.totient * (Nat.log 2 n + 1) := by
  have h1 := Nat.totient_mul_prod_primeFactors n
  have h2 := prod_primes_le n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have h3 : n.primeFactors.card ≤ Nat.log 2 n := by
    apply Nat.le_log_of_pow_le one_lt_two
    calc 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p :=
          Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have hpos : 0 < ∏ p ∈ n.primeFactors, (p - 1) :=
    Finset.prod_pos (fun p hp => by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega)
  have key : n * ∏ p ∈ n.primeFactors, (p - 1) ≤
      (n.totient * (Nat.log 2 n + 1)) * ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [← h1]
    calc n.totient * ∏ p ∈ n.primeFactors, p ≤
          n.totient * ((n.primeFactors.card + 1) * ∏ p ∈ n.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ h2
      _ ≤ n.totient * ((Nat.log 2 n + 1) * ∏ p ∈ n.primeFactors, (p - 1)) := by gcongr
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right key hpos

theorem sum_inv_le (Q : ℕ) : ∑ q ∈ Icc 1 Q, (1 : ℝ) / q ≤ 1 + Real.log Q := by
  have h := harmonic_le_one_add_log Q
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa [one_div] using h

theorem sum_totient_le (Q : ℕ) :
    ∑ q ∈ Icc 3 Q, (q : ℝ) / (q.totient : ℝ) ^ 2 ≤
      ((Nat.log 2 Q : ℝ) + 1) ^ 2 * (1 + Real.log Q) := by
  have hterm : ∀ q ∈ Icc 3 Q, (q : ℝ) / (q.totient : ℝ) ^ 2 ≤
      ((Nat.log 2 Q : ℝ) + 1) ^ 2 * (1 / q) := by
    intro q hq
    have hq3 := (mem_Icc.mp hq).1
    have hq1 : 0 < q := by omega
    have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq1
    have hb : (q : ℝ) ≤ q.totient * ((Nat.log 2 q : ℝ) + 1) := by exact_mod_cast totient_bound q hq1
    have hlog : (Nat.log 2 q : ℝ) ≤ Nat.log 2 Q := by
      exact_mod_cast Nat.log_mono_right (mem_Icc.mp hq).2
    have hb2 : (q : ℝ) ≤ q.totient * ((Nat.log 2 Q : ℝ) + 1) := by
      calc (q : ℝ) ≤ q.totient * ((Nat.log 2 q : ℝ) + 1) := hb
        _ ≤ _ := by gcongr
    rw [div_le_iff₀ (by positivity)]
    rw [show ((Nat.log 2 Q : ℝ) + 1) ^ 2 * (1 / (q : ℝ)) * (q.totient : ℝ) ^ 2 =
      (q.totient * ((Nat.log 2 Q : ℝ) + 1)) ^ 2 / q by field_simp]
    rw [le_div_iff₀ hqr]
    nlinarith
  calc ∑ q ∈ Icc 3 Q, (q : ℝ) / (q.totient : ℝ) ^ 2 ≤
        ∑ q ∈ Icc 3 Q, ((Nat.log 2 Q : ℝ) + 1) ^ 2 * (1 / q) := sum_le_sum hterm
    _ = ((Nat.log 2 Q : ℝ) + 1) ^ 2 * ∑ q ∈ Icc 3 Q, (1 : ℝ) / q := by rw [mul_sum]
    _ ≤ ((Nat.log 2 Q : ℝ) + 1) ^ 2 * ∑ q ∈ Icc 1 Q, (1 : ℝ) / q := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi; simp only [mem_Icc] at hi ⊢; omega
        · intro i _ _; positivity
    _ ≤ _ := by gcongr; exact sum_inv_le Q


theorem mod_eq_window {d x y A : ℕ} (hx : x ∈ Ico A (A + d)) (hy : y ∈ Ico A (A + d))
    (h : HMod.hMod x d = HMod.hMod y d) : x = y := by
  simp only [mem_Ico] at hx hy
  rcases le_total x y with hxy | hxy
  · have hdvd : d ∣ y - x := (Nat.modEq_iff_dvd' hxy).mp h
    have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  · have hdvd : d ∣ x - y := (Nat.modEq_iff_dvd' hxy).mp h.symm
    have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega

theorem card_window (d c A : ℕ) (hd : 0 < d) (hc : c < d) :
    #{x ∈ Ico A (A + d) | HMod.hMod x d = c} = 1 := by
  rw [Finset.card_eq_one]
  have hA := Nat.div_add_mod' A d
  have hr : HMod.hMod A d < d := Nat.mod_lt A hd
  have key : ∀ x0, x0 ∈ Ico A (A + d) → HMod.hMod x0 d = c →
      ∃ a, {x ∈ Ico A (A + d) | HMod.hMod x d = c} = {a} := by
    intro x0 hx0 hc0
    refine ⟨x0, ?_⟩
    ext x
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hx, hxc⟩
      exact mod_eq_window hx hx0 (hxc.trans hc0.symm)
    · rintro rfl
      exact ⟨hx0, hc0⟩
  by_cases hrc : HMod.hMod A d ≤ c
  · apply key (A / d * d + c)
    · simp only [mem_Ico]; omega
    · exact Nat.mul_add_mod_of_lt hc
  · apply key ((A / d + 1) * d + c)
    · simp only [mem_Ico]
      constructor
      · nlinarith
      · nlinarith
    · exact Nat.mul_add_mod_of_lt hc

theorem card_Ico_mod (d c : ℕ) (hd : 0 < d) (hc : c < d) : ∀ ℓ A : ℕ,
    ℓ / d ≤ #{x ∈ Ico A (A + ℓ) | HMod.hMod x d = c} ∧
      #{x ∈ Ico A (A + ℓ) | HMod.hMod x d = c} ≤ ℓ / d + 1 := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
    intro A
    by_cases hℓ : ℓ < d
    · rw [Nat.div_eq_of_lt hℓ]
      refine ⟨Nat.zero_le _, ?_⟩
      rw [zero_add, Finset.card_le_one]
      intro x hx y hy
      simp only [mem_filter, mem_Ico] at hx hy
      exact mod_eq_window (d := d) (A := A) (by simp only [mem_Ico]; omega)
        (by simp only [mem_Ico]; omega) (hx.2.trans hy.2.symm)
    · have hℓ' : d ≤ ℓ := Nat.le_of_not_lt hℓ
      have hsplit : Ico A (A + ℓ) = Ico A (A + d) ∪ Ico (A + d) (A + d + (ℓ - d)) := by
        rw [show A + ℓ = A + d + (ℓ - d) by omega]
        exact (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)),
        card_window d c A hd hc]
      obtain ⟨h1, h2⟩ := ih (ℓ - d) (by omega) (A + d)
      have : ℓ / d = (ℓ - d) / d + 1 := Nat.div_eq_sub_div hd hℓ'
      omega

theorem pow_two_period (q : ℕ) (hq : 0 < q) :
    ∃ δ, 0 < δ ∧ (2 : ZMod q) ^ (Nat.log 2 q + δ) = (2 : ZMod q) ^ (Nat.log 2 q) := by
  obtain ⟨v, r, hr, hqr⟩ := Nat.exists_eq_two_pow_mul_odd hq.ne'
  have hr0 : 0 < r := hr.pos
  have hv : v ≤ Nat.log 2 q := by
    apply Nat.le_log_of_pow_le one_lt_two
    exact Nat.le_of_dvd hq ⟨r, hqr⟩
  have h2r : 2 ^ r.totient ≡ 1 [MOD r] := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hr)
  have hone : 1 ≤ 2 ^ r.totient := Nat.one_le_two_pow
  have hdiv : r ∣ 2 ^ r.totient - 1 := (Nat.modEq_iff_dvd' hone).mp h2r.symm
  have hq' : q ∣ 2 ^ Nat.log 2 q * (2 ^ r.totient - 1) := by
    have := Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 hv) hdiv
    rw [← hqr] at this
    exact this
  refine ⟨r.totient, Nat.totient_pos.mpr hr0, ?_⟩
  have h0 := (ZMod.natCast_eq_zero_iff _ q).mpr hq'
  push_cast [Nat.cast_sub hone] at h0
  rw [pow_add]
  linear_combination h0

theorem mod_add_iff (x k d : ℕ) :
    HMod.hMod x d = HMod.hMod (x + k) d ↔ HMod.hMod k d = 0 := by
  constructor
  · intro h
    have h1 : Nat.ModEq d (x + 0) (x + k) := by rw [add_zero]; exact h
    have h2 := Nat.ModEq.add_left_cancel' x h1
    unfold Nat.ModEq at h2
    rw [Nat.zero_mod] at h2
    exact h2.symm
  · intro h
    have h1 : Nat.ModEq d 0 k := by unfold Nat.ModEq; rw [Nat.zero_mod]; exact h.symm
    have h2 := Nat.ModEq.add_left x h1
    rw [add_zero] at h2
    exact h2

theorem pow_two_char (q : ℕ) (hq : 0 < q) : ∃ d, 0 < d ∧ ∀ x y : ℕ,
    Nat.log 2 q ≤ x → Nat.log 2 q ≤ y →
    ((2 : ZMod q) ^ x = (2 : ZMod q) ^ y ↔ HMod.hMod x d = HMod.hMod y d) := by
  classical
  have hex := pow_two_period q hq
  set σ := Nat.log 2 q with hσdef
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_⟩
  set d := Nat.find hex with hddef
  have hd : 0 < d ∧ (2 : ZMod q) ^ (σ + d) = 2 ^ σ := Nat.find_spec hex
  have hmin : ∀ δ, 0 < δ → δ < d → (2 : ZMod q) ^ (σ + δ) ≠ 2 ^ σ :=
    fun δ h0 hlt heq => Nat.find_min hex hlt ⟨h0, heq⟩
  have hper : ∀ x, σ ≤ x → (2 : ZMod q) ^ (x + d) = 2 ^ x := by
    intro x hx
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hx
    rw [show σ + k + d = (σ + d) + k by ring, pow_add, hd.2, ← pow_add]
  have hperm : ∀ m x, σ ≤ x → (2 : ZMod q) ^ (x + d * m) = 2 ^ x := by
    intro m
    induction m with
    | zero => intro x _; simp
    | succ m ih =>
      intro x hx
      rw [show x + d * (m + 1) = (x + d * m) + d by ring, hper _ (by omega), ih x hx]
  have key : ∀ x k, σ ≤ x →
      ((2 : ZMod q) ^ x = 2 ^ (x + k) ↔ HMod.hMod x d = HMod.hMod (x + k) d) := by
    intro x k hx
    rw [mod_add_iff]
    have hk := Nat.div_add_mod k d
    have hj : HMod.hMod k d < d := Nat.mod_lt k hd.1
    have hxk : (2 : ZMod q) ^ (x + k) = 2 ^ (x + HMod.hMod k d) := by
      conv_lhs => rw [← hk]
      rw [show x + (d * (k / d) + HMod.hMod k d) = (x + HMod.hMod k d) + d * (k / d) by ring,
        hperm _ _ (by omega)]
    rw [hxk]
    constructor
    · intro h
      by_contra hne
      have hj0 : 0 < HMod.hMod k d := Nat.pos_of_ne_zero hne
      have hprop : ∀ z, x ≤ z → (2 : ZMod q) ^ (z + HMod.hMod k d) = 2 ^ z := by
        intro z hz
        obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hz
        rw [show x + w + HMod.hMod k d = (x + HMod.hMod k d) + w by ring, pow_add, ← h,
          ← pow_add]
      have h1 := hprop (σ + d * x) (by nlinarith [hd.1])
      rw [show σ + d * x + HMod.hMod k d = (σ + HMod.hMod k d) + d * x by ring,
        hperm _ _ (by omega), hperm _ _ le_rfl] at h1
      exact hmin _ hj0 hj h1
    · intro h
      rw [h, add_zero]
  intro x y hx hy
  rcases le_total x y with hxy | hxy
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hxy
    exact key x k hx
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hxy
    rw [eq_comm, key y k hy, eq_comm]

theorem div_le_div_add {a b s d : ℕ} (hd : 0 < d) (h : a ≤ b + s) : a / d ≤ b / d + s := by
  calc a / d ≤ (b + s * d) / d := Nat.div_le_div_right (by nlinarith)
    _ = b / d + s := Nat.add_mul_div_right b s hd

theorem count_diff_le (q h : ℕ) (hq : 0 < q) (hσ : Nat.log 2 q ≤ h / 2) (t : ZMod q) :
    (#{e ∈ Icc 1 (h / 2) | (2 : ZMod q) ^ e = t} : ℤ) -
        #{e ∈ Icc (h / 2 + 1) h | (2 : ZMod q) ^ e = t} ≤ 2 * Nat.log 2 q + 3 ∧
      (#{e ∈ Icc (h / 2 + 1) h | (2 : ZMod q) ^ e = t} : ℤ) -
        #{e ∈ Icc 1 (h / 2) | (2 : ZMod q) ^ e = t} ≤ 2 * Nat.log 2 q + 3 := by
  classical
  obtain ⟨d, hd, hchar⟩ := pow_two_char q hq
  set σ := Nat.log 2 q
  set L1 := h / 2
  set σ' := max σ 1
  have hlo : Icc 1 L1 = Ico 1 σ' ∪ Ico σ' (L1 + 1) := by
    rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
    ext x; simp only [mem_Icc, mem_Ico]; omega
  have hhi : Icc (L1 + 1) h = Ico (L1 + 1) (L1 + 1 + (h - L1)) := by
    ext x; simp only [mem_Icc, mem_Ico]; omega
  have hlo2 : Ico σ' (L1 + 1) = Ico σ' (σ' + (L1 + 1 - σ')) := by
    congr 1; omega
  have hdisj : Disjoint (Ico 1 σ') (Ico σ' (L1 + 1)) := Finset.Ico_disjoint_Ico_consecutive _ _ _
  rw [hlo, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
    hhi, hlo2]
  have hpre : #{e ∈ Ico 1 σ' | (2 : ZMod q) ^ e = t} ≤ σ := by
    calc _ ≤ #(Ico 1 σ') := Finset.card_filter_le _ _
      _ = σ' - 1 := by simp
      _ ≤ σ := by omega
  set A1 := σ'
  set l1 := L1 + 1 - σ'
  set A2 := L1 + 1
  set l2 := h - L1
  have hl : l1 ≤ l2 + σ' ∧ l2 ≤ l1 + σ' := by omega
  by_cases hex : ∃ x0, σ ≤ x0 ∧ (2 : ZMod q) ^ x0 = t
  · obtain ⟨x0, hx0, rfl⟩ := hex
    set c := HMod.hMod x0 d
    have hc : c < d := Nat.mod_lt x0 hd
    have hcong : ∀ A ℓ, σ ≤ A → #{e ∈ Ico A (A + ℓ) | (2 : ZMod q) ^ e = 2 ^ x0} =
        #{e ∈ Ico A (A + ℓ) | HMod.hMod e d = c} := by
      intro A ℓ hA
      congr 1
      apply Finset.filter_congr
      intro e he
      simp only [mem_Ico] at he
      exact hchar e x0 (by omega) hx0
    rw [hcong A1 l1 (by omega), hcong A2 l2 (by omega)]
    obtain ⟨a1, b1⟩ := card_Ico_mod d c hd hc l1 A1
    obtain ⟨a2, b2⟩ := card_Ico_mod d c hd hc l2 A2
    have u1 := div_le_div_add (d := d) hd hl.1
    have u2 := div_le_div_add (d := d) hd hl.2
    constructor <;> push_cast <;> omega
  · simp only [not_exists, not_and] at hex
    have hzero : ∀ A ℓ, σ ≤ A → #{e ∈ Ico A (A + ℓ) | (2 : ZMod q) ^ e = t} = 0 := by
      intro A ℓ hA
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he
      simp only [mem_Ico] at he
      exact hex e (by omega)
    rw [hzero A1 l1 (by omega), hzero A2 l2 (by omega)]
    constructor <;> push_cast <;> omega

theorem G_sum_bound (q h : ℕ) (hq : 0 < q) (hσ : Nat.log 2 q ≤ h / 2) :
    ∑ a ∈ range q, ‖∑ e ∈ Icc 1 (h / 2), ee (((2 ^ e : ℕ) : ℝ) * a / q) -
        ∑ e ∈ Icc (h / 2 + 1) h, ee (((2 ^ e : ℕ) : ℝ) * a / q)‖ ^ 2 ≤
      q * ((2 * (Nat.log 2 q : ℝ) + 3) * h) := by
  classical
  have : NeZero q := ⟨hq.ne'⟩
  set lo := Icc 1 (h / 2)
  set hi := Icc (h / 2 + 1) h
  set nlo : ZMod q → ℕ := fun t => #{e ∈ lo | (2 : ZMod q) ^ e = t}
  set nhi : ZMod q → ℕ := fun t => #{e ∈ hi | (2 : ZMod q) ^ e = t}
  have hfib : ∀ (s : Finset ℕ) (x : ZMod q), ∑ e ∈ s, ZMod.stdAddChar ((2 : ZMod q) ^ e * x) =
      ∑ t : ZMod q, (#{e ∈ s | (2 : ZMod q) ^ e = t} : ℂ) * ZMod.stdAddChar (t * x) := by
    intro s x
    rw [← Finset.sum_fiberwise s (fun e => (2 : ZMod q) ^ e)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_congr rfl (fun e he => by rw [(mem_filter.mp he).2]), Finset.sum_const,
      nsmul_eq_mul]
  have hrep : ∀ a ∈ range q, ∑ e ∈ lo, ee (((2 ^ e : ℕ) : ℝ) * a / q) -
      ∑ e ∈ hi, ee (((2 ^ e : ℕ) : ℝ) * a / q) =
      ∑ t : ZMod q, ((nlo t : ℂ) - nhi t) * ZMod.stdAddChar (t * (a : ZMod q)) := by
    intro a ha
    have hval : (a : ZMod q).val = a := ZMod.val_natCast_of_lt (mem_range.mp ha)
    have hterm : ∀ e : ℕ, ee (((2 ^ e : ℕ) : ℝ) * a / q) =
        ZMod.stdAddChar ((2 : ZMod q) ^ e * (a : ZMod q)) := by
      intro e
      rw [show (2 : ZMod q) ^ e = ((2 ^ e : ℕ) : ZMod q) by push_cast; rfl, psi_mul_val, hval]
    simp_rw [hterm]
    rw [hfib, hfib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [sub_mul]
  have hsum : ∑ a ∈ range q, ‖∑ e ∈ lo, ee (((2 ^ e : ℕ) : ℝ) * a / q) -
      ∑ e ∈ hi, ee (((2 ^ e : ℕ) : ℝ) * a / q)‖ ^ 2 =
      ∑ x : ZMod q, ‖∑ t : ZMod q, ((nlo t : ℂ) - nhi t) * ZMod.stdAddChar (t * x)‖ ^ 2 := by
    rw [Finset.sum_congr rfl (fun a ha => by rw [hrep a ha])]
    refine Finset.sum_nbij' (fun a => (a : ZMod q)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
    · intro a _; exact mem_univ _
    · intro x _; exact mem_range.mpr (ZMod.val_lt x)
    · intro a ha; exact ZMod.val_natCast_of_lt (mem_range.mp ha)
    · intro x _; exact ZMod.natCast_zmod_val x
    · intro a _; rfl
  have hpars := parseval (N := q) (Finset.univ : Finset (ZMod q)) (fun t => t)
    (fun a _ b _ hab => hab) (fun t => ((nlo t : ℂ) - nhi t))
  rw [hsum, hpars]
  have hnorm : ∀ t : ZMod q, ‖((nlo t : ℂ) - nhi t)‖ ^ 2 = ((nlo t : ℝ) - nhi t) ^ 2 := by
    intro t
    rw [show ((nlo t : ℂ) - nhi t) = (((nlo t : ℝ) - nhi t : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm]
  have hbound : ∀ t : ZMod q, ((nlo t : ℝ) - nhi t) ^ 2 ≤
      (2 * (Nat.log 2 q : ℝ) + 3) * ((nlo t : ℝ) + nhi t) := by
    intro t
    have h1 : (nlo t : ℤ) - (nhi t : ℤ) ≤ 2 * (Nat.log 2 q : ℤ) + 3 :=
      (count_diff_le q h hq hσ t).1
    have h2 : (nhi t : ℤ) - (nlo t : ℤ) ≤ 2 * (Nat.log 2 q : ℤ) + 3 :=
      (count_diff_le q h hq hσ t).2
    have h1' : (nlo t : ℝ) - nhi t ≤ 2 * (Nat.log 2 q : ℝ) + 3 := by
      have := (Int.cast_le (R := ℝ)).mpr h1
      simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] at this
      exact this
    have h2' : (nhi t : ℝ) - nlo t ≤ 2 * (Nat.log 2 q : ℝ) + 3 := by
      have := (Int.cast_le (R := ℝ)).mpr h2
      simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] at this
      exact this
    have hn1 : (0 : ℝ) ≤ nlo t := Nat.cast_nonneg _
    have hn2 : (0 : ℝ) ≤ nhi t := Nat.cast_nonneg _
    nlinarith
  have hcard : ∑ t : ZMod q, ((nlo t : ℝ) + nhi t) = h := by
    rw [Finset.sum_add_distrib]
    have e1 : ∑ t : ZMod q, (nlo t : ℝ) = lo.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun e => (2 : ZMod q) ^ e) (t := Finset.univ)
        (fun _ _ => Finset.mem_coe.mpr (mem_univ _))]
      push_cast; rfl
    have e2 : ∑ t : ZMod q, (nhi t : ℝ) = hi.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun e => (2 : ZMod q) ^ e) (t := Finset.univ)
        (fun _ _ => Finset.mem_coe.mpr (mem_univ _))]
      push_cast; rfl
    rw [e1, e2]
    simp only [lo, hi, Nat.card_Icc]
    have : h / 2 + 1 - 1 + (h + 1 - (h / 2 + 1)) = h := by omega
    exact_mod_cast this
  calc (q : ℝ) * ∑ t : ZMod q, ((nlo t : ℝ) - nhi t) ^ 2 ≤
        q * ∑ t : ZMod q, (2 * (Nat.log 2 q : ℝ) + 3) * ((nlo t : ℝ) + nhi t) := by
        gcongr with t
        exact hbound t
    _ = q * ((2 * (Nat.log 2 q : ℝ) + 3) * h) := by rw [← Finset.mul_sum, hcard]


section Fejer

variable {M : ℕ} [NeZero M]

def Dk (K : ℕ) (n : ZMod M) : ℂ := ∑ j ∈ range K, ZMod.stdAddChar ((j : ZMod M) * n)

theorem Dk_mul (K : ℕ) (n : ZMod M) :
    Dk K n * (ZMod.stdAddChar n - 1) = ZMod.stdAddChar n ^ K - 1 := by
  unfold Dk
  have h : ∀ j : ℕ, ZMod.stdAddChar ((j : ZMod M) * n) = ZMod.stdAddChar n ^ j := by
    intro j
    rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  simp_rw [h]
  exact geom_sum_mul _ _

theorem norm_Dk_le (K : ℕ) (n : ZMod M) {δ : ℝ} (hδ : 0 < δ)
    (h : δ ≤ ‖ZMod.stdAddChar n - 1‖) : ‖Dk K n‖ ≤ 2 / δ := by
  have h1 := congrArg norm (Dk_mul K n)
  rw [norm_mul] at h1
  have h2 : ‖ZMod.stdAddChar n ^ K - 1‖ ≤ 2 := by
    calc _ ≤ ‖ZMod.stdAddChar n ^ K‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_psi]; norm_num
  rw [le_div_iff₀ hδ]
  calc ‖Dk K n‖ * δ ≤ ‖Dk K n‖ * ‖ZMod.stdAddChar n - 1‖ := by gcongr
    _ = ‖ZMod.stdAddChar n ^ K - 1‖ := h1
    _ ≤ 2 := h2

omit [NeZero M] in
theorem cast_injOn (K : ℕ) (hK : K ≤ M) :
    Set.InjOn (fun j : ℕ => (j : ZMod M)) (range K : Set ℕ) := by
  intro a ha b hb hab
  have ha' : a < M := lt_of_lt_of_le (mem_range.mp ha) hK
  have hb' : b < M := lt_of_lt_of_le (mem_range.mp hb) hK
  have := congrArg ZMod.val hab
  simp only [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at this
  exact this

theorem sum_norm_Dk (K : ℕ) (hK : K ≤ M) : ∑ n : ZMod M, ‖Dk K n‖ ^ 2 = M * K := by
  have h := parseval (N := M) (range K) (fun j => (j : ZMod M)) (cast_injOn K hK) (fun _ => (1 : ℂ))
  simp only [one_mul, norm_one, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at h
  exact h

def Fw (K : ℕ) (c k : ZMod M) : ℝ :=
  ∑ j ∈ range K, ∑ j' ∈ range K, if c + (j : ZMod M) - j' = k then (1 : ℝ) else 0

omit [NeZero M] in
theorem Fw_nonneg (K : ℕ) (c k : ZMod M) : 0 ≤ Fw K c k := by
  unfold Fw
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num

omit [NeZero M] in
theorem Fw_le (K : ℕ) (hK : K ≤ M) (c k : ZMod M) : Fw K c k ≤ K := by
  unfold Fw
  have hinner : ∀ j ∈ range K,
      ∑ j' ∈ range K, (if c + (j : ZMod M) - (j' : ZMod M) = k then (1 : ℝ) else 0) ≤ 1 := by
    intro j _
    rw [Finset.sum_boole]
    have : (Finset.filter (fun j' : ℕ => c + (j : ZMod M) - (j' : ZMod M) = k) (range K)).card
        ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [mem_filter] at ha hb
      apply cast_injOn K hK ha.1 hb.1
      have := ha.2.trans hb.2.symm
      simp only
      linear_combination -this
    exact_mod_cast this
  calc _ ≤ ∑ j ∈ range K, (1 : ℝ) := sum_le_sum hinner
    _ = K := by simp

theorem sum_Fw_mul (K : ℕ) (c : ZMod M) (g : ZMod M → ℂ) :
    ∑ k : ZMod M, (Fw K c k : ℂ) * g k =
      ∑ j ∈ range K, ∑ j' ∈ range K, g (c + (j : ZMod M) - j') := by
  have h : ∀ k, (Fw K c k : ℂ) * g k = ∑ j ∈ range K, ∑ j' ∈ range K,
      if c + (j : ZMod M) - (j' : ZMod M) = k then g k else 0 := by
    intro k
    unfold Fw
    push_cast
    rw [Finset.sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine sum_congr rfl fun j' _ => ?_
    split_ifs <;> simp
  simp_rw [h]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j' _ => ?_
  rw [Finset.sum_ite_eq]
  simp

theorem sum_Fw_psi (K : ℕ) (c n : ZMod M) :
    ∑ k : ZMod M, (Fw K c k : ℂ) * ZMod.stdAddChar (n * k) =
      ZMod.stdAddChar (n * c) * ((‖Dk K n‖ ^ 2 : ℝ) : ℂ) := by
  rw [sum_Fw_mul]
  have hD : ((‖Dk K n‖ ^ 2 : ℝ) : ℂ) = Dk K n * conj (Dk K n) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hD]
  unfold Dk
  rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [conj_psi, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  ring

theorem fejer_identity (K : ℕ) (I P : Finset ℕ) (c : ZMod M) :
    ∑ k : ZMod M, (∑ p ∈ P, ZMod.stdAddChar ((p : ZMod M) * k)) *
      conj (((Fw K c k : ℝ) : ℂ) * ∑ m ∈ I, ZMod.stdAddChar (-(m : ZMod M) * c) *
        ZMod.stdAddChar ((m : ZMod M) * k)) =
      ∑ p ∈ P, ZMod.stdAddChar ((p : ZMod M) * c) *
        ((∑ m ∈ I, ‖Dk K ((p : ZMod M) - (m : ZMod M))‖ ^ 2 : ℝ) : ℂ) := by
  have hpt : ∀ k : ZMod M, (∑ p ∈ P, ZMod.stdAddChar ((p : ZMod M) * k)) *
      conj (((Fw K c k : ℝ) : ℂ) * ∑ m ∈ I, ZMod.stdAddChar (-(m : ZMod M) * c) *
        ZMod.stdAddChar ((m : ZMod M) * k)) =
      ∑ p ∈ P, ∑ m ∈ I, ZMod.stdAddChar ((m : ZMod M) * c) *
        ((Fw K c k : ℂ) * ZMod.stdAddChar (((p : ZMod M) - (m : ZMod M)) * k)) := by
    intro k
    rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, map_sum, Finset.sum_mul, ]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul (starRingEnd ℂ), conj_psi, conj_psi]
    have e1 : ZMod.stdAddChar ((p : ZMod M) * k) * ZMod.stdAddChar (-((m : ZMod M) * k)) =
        ZMod.stdAddChar (((p : ZMod M) - (m : ZMod M)) * k) := by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    have e2 : -(-(m : ZMod M) * c) = (m : ZMod M) * c := by ring
    rw [e2]
    calc ZMod.stdAddChar ((p : ZMod M) * k) * ((Fw K c k : ℂ) *
          (ZMod.stdAddChar ((m : ZMod M) * c) * ZMod.stdAddChar (-((m : ZMod M) * k)))) =
        ZMod.stdAddChar ((m : ZMod M) * c) * ((Fw K c k : ℂ) *
          (ZMod.stdAddChar ((p : ZMod M) * k) * ZMod.stdAddChar (-((m : ZMod M) * k)))) := by ring
      _ = _ := by rw [e1]
  simp_rw [hpt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.mul_sum, sum_Fw_psi, ← mul_assoc, ← AddChar.map_add_eq_mul,
    show (m : ZMod M) * c + ((p : ZMod M) - (m : ZMod M)) * c = (p : ZMod M) * c by ring,
    Complex.ofReal_pow]


theorem sum_norm_T (I : Finset ℕ) (hI : ∀ m ∈ I, m < M) (c : ZMod M) :
    ∑ k : ZMod M, ‖∑ m ∈ I, ZMod.stdAddChar (-(m : ZMod M) * c) *
      ZMod.stdAddChar ((m : ZMod M) * k)‖ ^ 2 = M * I.card := by
  have hinj : Set.InjOn (fun m : ℕ => (m : ZMod M)) (I : Set ℕ) := by
    intro a ha b hb hab
    have := congrArg ZMod.val hab
    simp only [ZMod.val_natCast_of_lt (hI a ha), ZMod.val_natCast_of_lt (hI b hb)] at this
    exact this
  rw [parseval (N := M) I (fun m => (m : ZMod M)) hinj
    (fun m => ZMod.stdAddChar (-(m : ZMod M) * c))]
  simp

theorem D_window (K H X Y p : ℕ) (hKM : K ≤ M) (hH : 0 < H) (hHX : H ≤ X) (hYM : Y + H ≤ M)
    (hp1 : X ≤ p) (hp2 : p < Y) :
    (M : ℝ) * K - M ^ 3 / (4 * H ^ 2) ≤
      ∑ m ∈ Ico (X - H) (Y + H), ‖Dk K ((p : ZMod M) - (m : ZMod M))‖ ^ 2 := by
  classical
  set I := Ico (X - H) (Y + H)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hinj : Set.InjOn (fun m : ℕ => (m : ZMod M)) (I : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a < M := by simp only [I, coe_Ico, Set.mem_Ico] at ha; omega
    have hb' : b < M := by simp only [I, coe_Ico, Set.mem_Ico] at hb; omega
    have := congrArg ZMod.val hab
    simp only [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at this
    exact this
  set f : ZMod M → ℝ := fun x => ‖Dk K ((p : ZMod M) - x)‖ ^ 2
  have h1 : ∑ m ∈ I, ‖Dk K ((p : ZMod M) - (m : ZMod M))‖ ^ 2 =
      ∑ x ∈ I.image (fun m : ℕ => (m : ZMod M)), f x := by
    rw [Finset.sum_image hinj]
  have h2 : ∑ x : ZMod M, f x = M * K := by
    rw [← sum_norm_Dk K hKM]
    exact (Equiv.subLeft (p : ZMod M)).sum_comp (fun n => ‖Dk K n‖ ^ 2)
  have hout : ∀ x ∈ (Finset.univ \ I.image (fun m : ℕ => (m : ZMod M))),
      f x ≤ (M : ℝ) ^ 2 / (4 * H ^ 2) := by
    intro x hx
    simp only [mem_sdiff, mem_univ, true_and, mem_image, not_exists, not_and] at hx
    have hxv : x.val ∉ I := fun h => hx x.val h (ZMod.natCast_zmod_val x)
    simp only [I, mem_Ico, not_and_or, not_le, not_lt] at hxv
    have hxM : x.val < M := ZMod.val_lt x
    have hpsi : ZMod.stdAddChar ((p : ZMod M) - x) = ee (((p : ℝ) - x.val) / M) := by
      have : (p : ZMod M) - x = (((p : ℤ) - (x.val : ℤ) : ℤ) : ZMod M) := by
        push_cast
        rw [ZMod.natCast_zmod_val]
      rw [this, psi_int]
      push_cast
      ring_nf
    have hlow : 4 * ((H : ℝ) / M) ≤ ‖ZMod.stdAddChar ((p : ZMod M) - x) - 1‖ := by
      rw [hpsi]
      rcases hxv with h | h
      · have hxr : (x.val : ℝ) + H < X := by
          have : x.val + H < X := by omega
          exact_mod_cast this
        apply norm_ee_sub_one_ge (by positivity)
        · rw [div_le_div_iff_of_pos_right hM0]
          have : (X : ℝ) ≤ p := by exact_mod_cast hp1
          linarith
        · rw [le_sub_iff_add_le, ← add_div, div_le_one hM0]
          have : (p : ℝ) + H ≤ M := by
            have : p + H ≤ M := by omega
            exact_mod_cast this
          have : (0 : ℝ) ≤ x.val := Nat.cast_nonneg _
          linarith
      · rw [show ((p : ℝ) - x.val) / M = (((p : ℝ) - x.val) / M + 1) + ((-1 : ℤ) : ℝ) by
          push_cast; ring, ee_add_int]
        have hxr : (Y : ℝ) + H ≤ x.val := by exact_mod_cast h
        have hxM' : (x.val : ℝ) < M := by exact_mod_cast hxM
        have hpY : (p : ℝ) < Y := by exact_mod_cast hp2
        have hpX : (H : ℝ) ≤ p := by
          have : H ≤ p := by omega
          exact_mod_cast this
        apply norm_ee_sub_one_ge (by positivity)
        · rw [div_add_one hM0.ne', div_le_div_iff_of_pos_right hM0]
          linarith
        · rw [div_add_one hM0.ne', le_sub_iff_add_le, ← add_div, div_le_one hM0]
          linarith
    have hd := norm_Dk_le K ((p : ZMod M) - x) (by positivity) hlow
    have hd' : ‖Dk K ((p : ZMod M) - x)‖ ≤ M / (2 * H) := by
      calc _ ≤ 2 / (4 * ((H : ℝ) / M)) := hd
        _ = M / (2 * H) := by field_simp; ring
    calc f x = ‖Dk K ((p : ZMod M) - x)‖ ^ 2 := rfl
      _ ≤ (M / (2 * H)) ^ 2 := by gcongr
      _ = (M : ℝ) ^ 2 / (4 * H ^ 2) := by ring
  have hcard : ((Finset.univ \ I.image (fun m : ℕ => (m : ZMod M))).card : ℝ) ≤ M := by
    have := Finset.card_le_univ (Finset.univ \ I.image (fun m : ℕ => (m : ZMod M)))
    rw [ZMod.card] at this
    exact_mod_cast this
  have h3 : ∑ x ∈ (Finset.univ \ I.image (fun m : ℕ => (m : ZMod M))), f x ≤
      M * ((M : ℝ) ^ 2 / (4 * H ^ 2)) := by
    calc _ ≤ ∑ x ∈ (Finset.univ \ I.image (fun m : ℕ => (m : ZMod M))),
          (M : ℝ) ^ 2 / (4 * H ^ 2) := sum_le_sum hout
      _ = _ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  have h4 := Finset.sum_sdiff (s₁ := I.image (fun m : ℕ => (m : ZMod M))) (s₂ := Finset.univ)
    (f := f) (subset_univ _)
  rw [h1]
  have : (M : ℝ) * K - M ^ 3 / (4 * H ^ 2) = M * K - M * ((M : ℝ) ^ 2 / (4 * H ^ 2)) := by ring
  rw [this]
  linarith

theorem pos_arc_lower (K H X Y : ℕ) (P : Finset ℕ) (c : ZMod M) (σc : ℂ)
    (A : Finset (ZMod M)) (hKM : K ≤ M) (hH : 0 < H) (hHX : H ≤ X) (hYM : Y + H ≤ M)
    (hP : ∀ p ∈ P, X ≤ p ∧ p < Y) (hσ : ‖σc‖ = 1)
    (hPc : ∀ p ∈ P, ZMod.stdAddChar ((p : ZMod M) * c) = σc)
    (hA : ∀ j < K, ∀ j' < K, c + (j : ZMod M) - (j' : ZMod M) ∈ A)
    (hR : 0 ≤ (M : ℝ) * K - M ^ 3 / (4 * H ^ 2)) :
    (P.card * ((M : ℝ) * K - M ^ 3 / (4 * H ^ 2))) ^ 2 ≤
      (∑ k ∈ A, ‖∑ p ∈ P, ZMod.stdAddChar ((p : ZMod M) * k)‖ ^ 2) *
        (K ^ 2 * (M * (Y + H - (X - H) : ℕ))) := by
  classical
  set I := Ico (X - H) (Y + H)
  set R := (M : ℝ) * K - M ^ 3 / (4 * H ^ 2)
  have hI : ∀ m ∈ I, m < M := by
    intro m hm; simp only [I, mem_Ico] at hm; omega
  set T : ZMod M → ℂ := fun k => ∑ m ∈ I, ZMod.stdAddChar (-(m : ZMod M) * c) *
    ZMod.stdAddChar ((m : ZMod M) * k)
  set φ : ZMod M → ℂ := fun k => ((Fw K c k : ℝ) : ℂ) * T k
  have hφ : ∀ k ∉ A, φ k = 0 := by
    intro k hk
    have : Fw K c k = 0 := by
      unfold Fw
      apply Finset.sum_eq_zero
      intro j hj
      apply Finset.sum_eq_zero
      intro j' hj'
      split_ifs with h
      · exact absurd (h ▸ hA j (mem_range.mp hj) j' (mem_range.mp hj')) hk
      · rfl
    simp [φ, this]
  have hcs := cs_bound A (fun k => ∑ p ∈ P, ZMod.stdAddChar ((p : ZMod M) * k)) φ hφ
  have hphi : ∑ k : ZMod M, ‖φ k‖ ^ 2 ≤ K ^ 2 * (M * I.card) := by
    calc ∑ k : ZMod M, ‖φ k‖ ^ 2 ≤ ∑ k : ZMod M, (K : ℝ) ^ 2 * ‖T k‖ ^ 2 := by
          apply sum_le_sum
          intro k _
          simp only [φ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Fw_nonneg K c k)]
          rw [mul_pow]
          gcongr
          · exact Fw_nonneg K c k
          · exact Fw_le K hKM c k
      _ = K ^ 2 * (M * I.card) := by
          rw [← Finset.mul_sum]
          congr 1
          exact sum_norm_T I hI c
  have hid := fejer_identity K I P c
  have hsum : ∑ k : ZMod M, (∑ p ∈ P, ZMod.stdAddChar ((p : ZMod M) * k)) * conj (φ k) =
      σc * ((∑ p ∈ P, ∑ m ∈ I, ‖Dk K ((p : ZMod M) - (m : ZMod M))‖ ^ 2 : ℝ) : ℂ) := by
    rw [hid]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hPc p hp]
  have hnorm : ‖∑ k : ZMod M, (∑ p ∈ P, ZMod.stdAddChar ((p : ZMod M) * k)) * conj (φ k)‖ =
      ∑ p ∈ P, ∑ m ∈ I, ‖Dk K ((p : ZMod M) - (m : ZMod M))‖ ^ 2 := by
    rw [hsum, norm_mul, hσ, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  have hlow : P.card * R ≤ ∑ p ∈ P, ∑ m ∈ I, ‖Dk K ((p : ZMod M) - (m : ZMod M))‖ ^ 2 := by
    calc (P.card : ℝ) * R = ∑ p ∈ P, R := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro p hp
        exact D_window K H X Y p hKM hH hHX hYM (hP p hp).1 (hP p hp).2
  have hcardI : (I.card : ℝ) = ((Y + H - (X - H) : ℕ) : ℝ) := by
    simp [I]
  calc (P.card * R) ^ 2 ≤ (∑ p ∈ P, ∑ m ∈ I, ‖Dk K ((p : ZMod M) - (m : ZMod M))‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hR) hlow 2
    _ = ‖∑ k : ZMod M, (∑ p ∈ P, ZMod.stdAddChar ((p : ZMod M) * k)) * conj (φ k)‖ ^ 2 := by
        rw [hnorm]
    _ ≤ (∑ k ∈ A, ‖∑ p ∈ P, ZMod.stdAddChar ((p : ZMod M) * k)‖ ^ 2) * ∑ k, ‖φ k‖ ^ 2 := hcs
    _ ≤ _ := by
        rw [← hcardI]
        gcongr
end Fejer


section Setup

variable {M : ℕ} [NeZero M]

def Sf (P : Finset ℕ) (k : ZMod M) : ℂ := ∑ p ∈ P, ZMod.stdAddChar ((p : ZMod M) * k)

def Gf (E : Finset ℕ) (k : ZMod M) : ℂ := ∑ e ∈ E, ZMod.stdAddChar (((2 ^ e : ℕ) : ZMod M) * k)

theorem w_eq (lo hi P : Finset ℕ) (k : ZMod M) :
    ((∑ e ∈ lo, ∑ p ∈ P, ZMod.stdAddChar (((p + 2 ^ e : ℕ) : ZMod M) * k)) *
      ∑ e ∈ hi, ∑ p ∈ P, ZMod.stdAddChar (((p + 2 ^ e : ℕ) : ZMod M) * (-k))).re =
    ‖Sf P k‖ ^ 2 * (Gf lo k * conj (Gf hi k)).re := by
  have h1 : ∀ E : Finset ℕ, ∑ e ∈ E, ∑ p ∈ P, ZMod.stdAddChar (((p + 2 ^ e : ℕ) : ZMod M) * k) =
      Gf E k * Sf P k := by
    intro E
    unfold Gf Sf
    rw [Finset.sum_mul]
    refine sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [← AddChar.map_add_eq_mul]
    congr 1
    push_cast
    ring
  have h2 : ∑ e ∈ hi, ∑ p ∈ P, ZMod.stdAddChar (((p + 2 ^ e : ℕ) : ZMod M) * (-k)) =
      conj (Gf hi k * Sf P k) := by
    rw [← h1 hi, map_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [map_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [conj_psi]
    congr 1
    ring
  rw [h1 lo, h2, map_mul (starRingEnd ℂ)]
  have h3 : Gf lo k * Sf P k * (conj (Gf hi k) * conj (Sf P k)) =
      (Gf lo k * conj (Gf hi k)) * (Sf P k * conj (Sf P k)) := by ring
  rw [h3, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_mul_ofReal]
  ring

def arc (X Q q a : ℕ) : Finset (ZMod M) :=
  Finset.univ.filter (fun k : ZMod M =>
    X * (q * k.val - a * M) ≤ Q * M ∧ X * (a * M - q * k.val) ≤ Q * M)

theorem arc_beta {X Q q a : ℕ} (hX : 0 < X) (hq : 0 < q) {k : ZMod M}
    (hk : k ∈ (arc X Q q a : Finset (ZMod M))) :
    |(k.val : ℝ) / M - a / q| ≤ Q / (q * X) := by
  simp only [arc, mem_filter, mem_univ, true_and] at hk
  obtain ⟨h1, h2⟩ := hk
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have key : |(q : ℝ) * k.val - a * M| * X ≤ Q * M := by
    rcases le_total (a * M) (q * k.val) with h | h
    · have hc : ((a * M : ℕ) : ℝ) ≤ ((q * k.val : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at hc
      have e : ((q * k.val - a * M : ℕ) : ℝ) = q * k.val - a * M := by
        rw [Nat.cast_sub h]; push_cast; ring
      have h1' : (X : ℝ) * ((q * k.val - a * M : ℕ) : ℝ) ≤ Q * M := by exact_mod_cast h1
      rw [e] at h1'
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hc : ((q * k.val : ℕ) : ℝ) ≤ ((a * M : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at hc
      have e : ((a * M - q * k.val : ℕ) : ℝ) = a * M - q * k.val := by
        rw [Nat.cast_sub h]; push_cast; ring
      have h2' : (X : ℝ) * ((a * M - q * k.val : ℕ) : ℝ) ≤ Q * M := by exact_mod_cast h2
      rw [e] at h2'
      rw [abs_of_nonpos (by linarith)]
      linarith
  have e2 : (k.val : ℝ) / M - a / q = ((q : ℝ) * k.val - a * M) / (q * M) := by
    field_simp
  rw [e2, abs_div, abs_of_pos (show (0 : ℝ) < q * M by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc |(q : ℝ) * k.val - a * M| * (q * X) = q * (|(q : ℝ) * k.val - a * M| * X) := by ring
    _ ≤ q * (Q * M) := by gcongr
    _ = Q * (q * M) := by ring

theorem arc_phase (q a : ℕ) (hq : 0 < q) (k : ZMod M) (n : ℕ) :
    ZMod.stdAddChar ((n : ZMod M) * k) =
      ee ((n : ℝ) * a / q) * ee ((n : ℝ) * ((k.val : ℝ) / M - a / q)) := by
  rw [psi_mul_val, ← ee_add]
  congr 1
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  field_simp
  ring

theorem card_arc (X Q q a : ℕ) (hq : 0 < q) (hMX : M ≤ 5 * X) :
    (arc X Q q a : Finset (ZMod M)).card ≤ 10 * Q + 1 := by
  have hM0 : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hX : 0 < X := by omega
  have hmaps : Set.MapsTo (fun k : ZMod M => q * k.val) (arc X Q q a : Finset (ZMod M))
      (Finset.Icc (a * M - 5 * Q) (a * M + 5 * Q)) := by
    intro k hk
    simp only [arc, coe_filter, mem_univ, true_and] at hk
    obtain ⟨h1, h2⟩ := hk
    have hQM : Q * M ≤ X * (5 * Q) := by nlinarith
    have g1 : q * k.val - a * M ≤ 5 * Q := Nat.le_of_mul_le_mul_left (h1.trans hQM) hX
    have g2 : a * M - q * k.val ≤ 5 * Q := Nat.le_of_mul_le_mul_left (h2.trans hQM) hX
    simp only [coe_Icc, Set.mem_Icc]
    omega
  have hinj : Set.InjOn (fun k : ZMod M => q * k.val) (arc X Q q a : Finset (ZMod M)) := by
    intro k _ k' _ h
    exact ZMod.val_injective M (Nat.eq_of_mul_eq_mul_left hq h)
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  simp only [Nat.card_Icc] at this
  omega

theorem norm_Gf_le (E : Finset ℕ) (k : ZMod M) : ‖Gf E k‖ ≤ E.card := by
  unfold Gf
  calc _ ≤ ∑ e ∈ E, ‖ZMod.stdAddChar (((2 ^ e : ℕ) : ZMod M) * k)‖ := norm_sum_le _ _
    _ = E.card := by simp only [norm_psi, sum_const, nsmul_eq_mul, mul_one]

theorem G_approx {X Q q a h : ℕ} (hX : 0 < X) (hq : 0 < q) (hh : 2 ^ h * 2 ^ h ≤ X)
    {k : ZMod M} (hk : k ∈ (arc X Q q a : Finset (ZMod M))) (E : Finset ℕ) (hE : ∀ e ∈ E, e ≤ h) :
    ‖Gf E k - ∑ e ∈ E, ee (((2 ^ e : ℕ) : ℝ) * a / q)‖ ≤ E.card * (2 * Real.pi * Q / 2 ^ h) := by
  have hβ := arc_beta hX hq hk
  set β := (k.val : ℝ) / M - a / q
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hhr : (2 : ℝ) ^ h * 2 ^ h ≤ X := by exact_mod_cast hh
  have hterm : ∀ e ∈ E, ‖ZMod.stdAddChar (((2 ^ e : ℕ) : ZMod M) * k) -
      ee (((2 ^ e : ℕ) : ℝ) * a / q)‖ ≤ 2 * Real.pi * Q / 2 ^ h := by
    intro e he
    rw [arc_phase q a hq k (2 ^ e)]
    rw [show ee (((2 ^ e : ℕ) : ℝ) * a / q) * ee (((2 ^ e : ℕ) : ℝ) * β) -
        ee (((2 ^ e : ℕ) : ℝ) * a / q) =
        ee (((2 ^ e : ℕ) : ℝ) * a / q) * (ee (((2 ^ e : ℕ) : ℝ) * β) - 1) by ring,
      norm_mul, norm_ee, one_mul]
    refine (norm_ee_sub_one_le _).trans ?_
    have h2e : ((2 ^ e : ℕ) : ℝ) ≤ 2 ^ h := by
      push_cast
      exact pow_le_pow_right₀ (by norm_num) (hE e he)
    have hpos : (0 : ℝ) < 2 ^ h := by positivity
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 ^ e : ℕ) : ℝ))]
    have hb2 : |β| ≤ Q / X := by
      refine hβ.trans ?_
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hXr (le_mul_of_one_le_left hXr.le hqr)
    calc 2 * Real.pi * (((2 ^ e : ℕ) : ℝ) * |β|) ≤ 2 * Real.pi * (2 ^ h * (Q / X)) := by
          gcongr
      _ ≤ 2 * Real.pi * Q / 2 ^ h := by
          rw [mul_div_assoc]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [mul_div_assoc', div_le_div_iff₀ hXr hpos]
          have : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
          nlinarith
  unfold Gf
  rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ e ∈ E, ‖ZMod.stdAddChar (((2 ^ e : ℕ) : ZMod M) * k) -
        ee (((2 ^ e : ℕ) : ℝ) * a / q)‖ := norm_sum_le _ _
    _ ≤ ∑ e ∈ E, 2 * Real.pi * Q / 2 ^ h := sum_le_sum hterm
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem re_mul_conj_ge (z1 z2 : ℂ) (A B ε : ℝ) (hA : 0 ≤ A)
    (h1 : ‖z1 - A‖ ≤ A * ε) (h2 : ‖z2 - B‖ ≤ B * ε) (h3 : ‖z2‖ ≤ B) :
    A * B * (1 - 2 * ε) ≤ (z1 * conj z2).re := by
  have e : z1 * conj z2 - (A * B : ℝ) = (z1 - A) * conj z2 + A * (conj z2 - B) := by
    push_cast; ring
  have hn : ‖z1 * conj z2 - (A * B : ℝ)‖ ≤ A * ε * B + A * (B * ε) := by
    rw [e]
    calc _ ≤ ‖(z1 - A) * conj z2‖ + ‖(A : ℂ) * (conj z2 - B)‖ := norm_add_le _ _
      _ = ‖z1 - A‖ * ‖z2‖ + A * ‖z2 - B‖ := by
          rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg hA]
          congr 2
          rw [show conj z2 - (B : ℂ) = conj (z2 - B) by simp, Complex.norm_conj]
      _ ≤ A * ε * B + A * (B * ε) := by
          gcongr
          · exact (norm_nonneg _).trans h1
  have hre := Complex.abs_re_le_norm (z1 * conj z2 - (A * B : ℝ))
  rw [Complex.sub_re, Complex.ofReal_re] at hre
  have := neg_abs_le ((z1 * conj z2).re - A * B)
  nlinarith

end Setup

section Siegel

def wt (k : ℕ) : ℝ := if k.Prime then Real.log k else 0

def th (n q r : ℕ) : ℝ :=
  ∑ k ∈ (range (n + 1)).filter (fun k => HMod.hMod k q = r), wt k

theorem th_succ (n q r : ℕ) :
    th (n + 1) q r = th n q r + (if HMod.hMod (n + 1) q = r then wt (n + 1) else 0) := by
  unfold th
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.sum_insert (by simp)]
    ring
  · ring

theorem abel_sum (D f : ℕ → ℂ) (a : ℕ) : ∀ b, a ≤ b →
    ∑ m ∈ Ico a b, (D (m + 1) - D m) * f m =
      D b * f b - D a * f a - ∑ m ∈ Ico a b, D (m + 1) * (f (m + 1) - f m) := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, Finset.sum_Ico_succ_top hab, ih]
    ring

theorem telescope (g : ℕ → ℝ) (a : ℕ) : ∀ b, a ≤ b →
    ∑ m ∈ Ico a b, (g m - g (m + 1)) = g a - g b := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih]
    ring

theorem ee_mul_mod (p a q : ℕ) (hq : 0 < q) :
    ee ((p : ℝ) * a / q) = ee (((HMod.hMod p q : ℕ) : ℝ) * a / q) := by
  have h := Nat.mod_add_div p q
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have e : (p : ℝ) * a / q = ((HMod.hMod p q : ℕ) : ℝ) * a / q + ((p / q * a : ℕ) : ℝ) := by
    have hp : (p : ℝ) = ((HMod.hMod p q : ℕ) : ℝ) + q * ((p / q : ℕ) : ℝ) := by
      exact_mod_cast h.symm
    rw [hp]
    push_cast
    field_simp
  rw [e, ee_add_nat]

theorem class_approx (X Y q r : ℕ) (β R : ℝ) (hX : 2 ≤ X) (hXY : X ≤ Y) (hq : 0 < q)
    (hR : ∀ n, X - 1 ≤ n → n ≤ Y - 1 → |th n q r - n / q.totient| ≤ R) :
    ‖∑ p ∈ (Ico X Y).filter (fun p => p.Prime ∧ HMod.hMod p q = r), ee (p * β) -
      (1 / (q.totient : ℂ)) * ∑ m ∈ Ico X Y, ((1 / Real.log m : ℝ) : ℂ) * ee (m * β)‖ ≤
      R * (3 + 2 * Real.pi * |β| * (Y - X)) / Real.log X := by
  set φ : ℝ := ((q.totient : ℕ) : ℝ) with hφdef
  have hφ : (0 : ℝ) < φ := by rw [hφdef]; exact_mod_cast Nat.totient_pos.mpr hq
  set A : ℕ → ℝ := fun n => th n q r - n / φ
  set D : ℕ → ℂ := fun m => ((A (m - 1) : ℝ) : ℂ)
  set f : ℕ → ℂ := fun m => ((1 / Real.log m : ℝ) : ℂ) * ee (m * β)
  have hXr : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR (X - 1) le_rfl (by omega))
  have hstep : ∀ m ∈ Ico X Y, (D (m + 1) - D m) * f m =
      (if m.Prime ∧ HMod.hMod m q = r then ee (m * β) else 0) - (1 / (φ : ℂ)) * f m := by
    intro m hm
    have hm1 : 1 ≤ m := by simp only [mem_Ico] at hm; omega
    have hm2 : (2 : ℝ) ≤ m := by
      have : 2 ≤ m := by simp only [mem_Ico] at hm; omega
      exact_mod_cast this
    have hth : th m q r = th (m - 1) q r + (if HMod.hMod m q = r then wt m else 0) := by
      have := th_succ (m - 1) q r
      rwa [Nat.sub_add_cancel hm1] at this
    have hA : A m - A (m - 1) = (if HMod.hMod m q = r then wt m else 0) - 1 / φ := by
      simp only [A]
      rw [hth, Nat.cast_sub hm1]
      field_simp
      ring
    have hD : D (m + 1) - D m = (((if HMod.hMod m q = r then wt m else 0) - 1 / φ : ℝ) : ℂ) := by
      simp only [D, Nat.add_sub_cancel]
      rw [← Complex.ofReal_sub, hA]
    rw [hD]
    have hlog : Real.log m ≠ 0 := (Real.log_pos (by linarith)).ne'
    simp only [f]
    by_cases hc : HMod.hMod m q = r
    · by_cases hp : m.Prime
      · have hw : wt m = Real.log m := ite_eq_left hp
        rw [ite_eq_left hc, hw, ite_eq_left ⟨hp, hc⟩]
        have hu : ((Real.log m : ℝ) : ℂ) * ((1 / Real.log m : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, mul_one_div_cancel hlog, Complex.ofReal_one]
        rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one]
        linear_combination (ee (m * β)) * hu
      · have hw : wt m = 0 := ite_eq_right hp
        rw [ite_eq_left hc, hw, ite_eq_right (fun h => hp h.1)]
        rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_zero]
        ring
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.2)]
      rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_zero]
      ring
  have hsum : ∑ p ∈ (Ico X Y).filter (fun p => p.Prime ∧ HMod.hMod p q = r), ee (p * β) -
      (1 / (q.totient : ℂ)) * ∑ m ∈ Ico X Y, ((1 / Real.log m : ℝ) : ℂ) * ee (m * β) =
      ∑ m ∈ Ico X Y, (D (m + 1) - D m) * f m := by
    rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
    simp only [f, hφdef, Complex.ofReal_natCast]
  rw [hsum, abel_sum D f X Y hXY]
  have hDb : ∀ m, X ≤ m → m ≤ Y → ‖D m‖ ≤ R := by
    intro m h1 h2
    simp only [D, Complex.norm_real, Real.norm_eq_abs, A]
    exact hR (m - 1) (by omega) (by omega)
  have hfb : ∀ m, X ≤ m → ‖f m‖ ≤ 1 / Real.log X := by
    intro m hm
    have hmr : (X : ℝ) ≤ m := by exact_mod_cast hm
    simp only [f, norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ m); positivity)]
    gcongr
  have hvar : ∀ m, X ≤ m → ‖f (m + 1) - f m‖ ≤
      2 * Real.pi * |β| / Real.log X + (1 / Real.log m - 1 / Real.log (m + 1 : ℕ)) := by
    intro m hm
    have hmr : (X : ℝ) ≤ m := by exact_mod_cast hm
    have hl1 : Real.log X ≤ Real.log m := Real.log_le_log (by linarith) hmr
    have hl2 : Real.log m ≤ Real.log (m + 1 : ℕ) :=
      Real.log_le_log (by linarith) (by push_cast; linarith)
    have hlm : 0 < Real.log m := lt_of_lt_of_le hlogX hl1
    have e : f (m + 1) - f m = ((1 / Real.log (m + 1 : ℕ) : ℝ) : ℂ) *
        (ee ((m + 1 : ℕ) * β) - ee (m * β)) +
        ((1 / Real.log (m + 1 : ℕ) - 1 / Real.log m : ℝ) : ℂ) * ee (m * β) := by
      simp only [f]
      rw [Complex.ofReal_sub]
      ring
    rw [e]
    calc _ ≤ ‖((1 / Real.log (m + 1 : ℕ) : ℝ) : ℂ) * (ee ((m + 1 : ℕ) * β) - ee (m * β))‖ +
          ‖((1 / Real.log (m + 1 : ℕ) - 1 / Real.log m : ℝ) : ℂ) * ee (m * β)‖ :=
          norm_add_le _ _
      _ ≤ 1 / Real.log X * (2 * Real.pi * |β|) +
          (1 / Real.log m - 1 / Real.log (m + 1 : ℕ)) := by
          rw [norm_mul, norm_mul, norm_ee, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
          gcongr
          · rw [abs_of_pos (one_div_pos.mpr (by linarith))]
            gcongr
            omega
          · have h3 := norm_ee_sub_ee (((m + 1 : ℕ) : ℝ) * β) (m * β)
            rw [show ((m + 1 : ℕ) : ℝ) * β - m * β = β by push_cast; ring] at h3
            exact h3
          · rw [abs_sub_comm, abs_of_nonneg]
            rw [sub_nonneg]
            gcongr
      _ = _ := by ring
  have htel := telescope (fun m => 1 / Real.log m) X Y hXY
  have hYX : ((Y - X : ℕ) : ℝ) = (Y : ℝ) - X := by rw [Nat.cast_sub hXY]
  have hXYr : (X : ℝ) ≤ Y := by exact_mod_cast hXY
  have hlY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hsumvar : ∑ m ∈ Ico X Y, ‖D (m + 1) * (f (m + 1) - f m)‖ ≤
      R * ((Y - X) * (2 * Real.pi * |β| / Real.log X) + 1 / Real.log X) := by
    calc _ ≤ ∑ m ∈ Ico X Y, R * (2 * Real.pi * |β| / Real.log X +
          (1 / Real.log m - 1 / Real.log (m + 1 : ℕ))) := by
          apply sum_le_sum
          intro m hm
          simp only [mem_Ico] at hm
          rw [norm_mul]
          exact mul_le_mul (hDb (m + 1) (by omega) (by omega)) (hvar m hm.1) (norm_nonneg _) hR0
      _ = R * ((Y - X : ℕ) * (2 * Real.pi * |β| / Real.log X) +
          ∑ m ∈ Ico X Y, (1 / Real.log m - 1 / Real.log (m + 1 : ℕ))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Ico]
      _ ≤ R * ((Y - X) * (2 * Real.pi * |β| / Real.log X) + 1 / Real.log X) := by
          rw [hYX]
          gcongr
          have : ∑ m ∈ Ico X Y, (1 / Real.log m - 1 / Real.log (m + 1 : ℕ)) =
              1 / Real.log X - 1 / Real.log Y := by
            rw [← htel]
          rw [this]
          have : 0 ≤ 1 / Real.log Y := by positivity
          linarith
  calc ‖D Y * f Y - D X * f X - ∑ m ∈ Ico X Y, D (m + 1) * (f (m + 1) - f m)‖ ≤
        ‖D Y * f Y‖ + ‖D X * f X‖ + ∑ m ∈ Ico X Y, ‖D (m + 1) * (f (m + 1) - f m)‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        · exact norm_sub_le _ _
        · exact norm_sum_le _ _
    _ ≤ R * (1 / Real.log X) + R * (1 / Real.log X) +
        R * ((Y - X) * (2 * Real.pi * |β| / Real.log X) + 1 / Real.log X) := by
        gcongr
        · rw [norm_mul]
          exact mul_le_mul (hDb Y hXY le_rfl) (hfb Y hXY) (norm_nonneg _) hR0
        · rw [norm_mul]
          exact mul_le_mul (hDb X le_rfl hXY) (hfb X le_rfl) (norm_nonneg _) hR0
    _ = R * (3 + 2 * Real.pi * |β| * (Y - X)) / Real.log X := by
        field_simp
        ring

end Siegel

section Negative

variable {M : ℕ} [NeZero M]

theorem S_approx (X Y q a : ℕ) (k : ZMod M) (hq : 0 < q) (hqX : q < X) (E1 : ℝ)
    (hE0 : 0 ≤ E1) (hE1 : ∀ r ∈ (range q).filter (fun r => r.Coprime q),
      ‖∑ p ∈ (Ico X Y).filter (fun p => p.Prime ∧ HMod.hMod p q = r),
          ee (p * ((k.val : ℝ) / M - a / q)) -
        (1 / (q.totient : ℂ)) * ∑ m ∈ Ico X Y, ((1 / Real.log m : ℝ) : ℂ) *
          ee (m * ((k.val : ℝ) / M - a / q))‖ ≤ E1) :
    ‖Sf ((Ico X Y).filter Nat.Prime) k - ram q a * ((1 / (q.totient : ℂ)) *
      ∑ m ∈ Ico X Y, ((1 / Real.log m : ℝ) : ℂ) * ee (m * ((k.val : ℝ) / M - a / q)))‖ ≤
      q * E1 := by
  classical
  set β : ℝ := (k.val : ℝ) / M - a / q
  set W : ℂ := (1 / (q.totient : ℂ)) * ∑ m ∈ Ico X Y, ((1 / Real.log m : ℝ) : ℂ) * ee (m * β)
  set cop := (range q).filter (fun r => r.Coprime q)
  set P := (Ico X Y).filter Nat.Prime
  have hmaps : ∀ p ∈ P, HMod.hMod p q ∈ cop := by
    intro p hp
    simp only [P, mem_filter, mem_Ico] at hp
    simp only [cop, mem_filter, mem_range]
    refine ⟨Nat.mod_lt p hq, (coprime_mod_iff p q).mpr ?_⟩
    rw [hp.2.coprime_iff_not_dvd]
    intro hd
    have := Nat.le_of_dvd hq hd
    omega
  have hS : Sf P k = ∑ r ∈ cop, ee ((r : ℝ) * a / q) *
      ∑ p ∈ (Ico X Y).filter (fun p => p.Prime ∧ HMod.hMod p q = r), ee (p * β) := by
    unfold Sf
    simp_rw [arc_phase q a hq k]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.filter_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [mem_filter] at hp
    rw [ee_mul_mod p a q hq, hp.2.2]
  have hR : ram q a * W = ∑ r ∈ cop, ee ((r : ℝ) * a / q) * W := by
    unfold ram
    rw [Finset.sum_mul]
  rw [hS, hR, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ r ∈ cop, ‖ee ((r : ℝ) * a / q) *
        ∑ p ∈ (Ico X Y).filter (fun p => p.Prime ∧ HMod.hMod p q = r), ee (p * β) -
        ee ((r : ℝ) * a / q) * W‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ cop, E1 := by
        apply sum_le_sum
        intro r hr
        rw [← mul_sub, norm_mul, norm_ee, one_mul]
        exact hE1 r hr
    _ = cop.card * E1 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ q * E1 := by
        have : (cop.card : ℝ) ≤ q := by
          have := Finset.card_filter_le (range q) (fun r => r.Coprime q)
          rw [card_range] at this
          exact_mod_cast this
        gcongr

theorem V_parseval (X Y q a : ℕ) (hq : 0 < q) (hYM : Y ≤ M) :
    ∑ k : ZMod M, ‖∑ m ∈ Ico X Y, ((1 / Real.log m : ℝ) : ℂ) *
      ee (m * ((k.val : ℝ) / M - a / q))‖ ^ 2 =
      M * ∑ m ∈ Ico X Y, (1 / Real.log m) ^ 2 := by
  have hinj : Set.InjOn (fun m : ℕ => (m : ZMod M)) (Ico X Y : Set ℕ) := by
    intro u hu v hv huv
    have hu' : u < M := by simp only [coe_Ico, Set.mem_Ico] at hu; omega
    have hv' : v < M := by simp only [coe_Ico, Set.mem_Ico] at hv; omega
    have := congrArg ZMod.val huv
    simp only [ZMod.val_natCast_of_lt hu', ZMod.val_natCast_of_lt hv'] at this
    exact this
  have hrw : ∀ k : ZMod M, ∑ m ∈ Ico X Y, ((1 / Real.log m : ℝ) : ℂ) *
      ee (m * ((k.val : ℝ) / M - a / q)) =
      ∑ m ∈ Ico X Y, (((1 / Real.log m : ℝ) : ℂ) * ee (-((m : ℝ) * a / q))) *
        ZMod.stdAddChar ((m : ZMod M) * k) := by
    intro k
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [arc_phase q a hq k m]
    have : ee (-((m : ℝ) * a / q)) * ee ((m : ℝ) * a / q) = 1 := by
      rw [← ee_add, neg_add_cancel, ee_zero]
    linear_combination (-(((1 / Real.log m : ℝ) : ℂ) * ee (m * ((k.val : ℝ) / M - a / q)))) * this
  simp_rw [hrw]
  rw [parseval (N := M) (Ico X Y) (fun m => (m : ZMod M)) hinj]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem arc_sum_bound (X Y Q q a h : ℕ) (lo hi : Finset ℕ) (hX : 0 < X) (hq : 0 < q)
    (hh : 2 ^ h * 2 ^ h ≤ X) (hlo : ∀ e ∈ lo, e ≤ h) (hhi : ∀ e ∈ hi, e ≤ h) (hYM : Y ≤ M)
    (hMX : M ≤ 5 * X) (E1 : ℝ) (_hE1 : 0 ≤ E1) (hram : ‖ram q a‖ ≤ 1)
    (happ : ∀ k ∈ (arc X Q q a : Finset (ZMod M)),
      ‖Sf ((Ico X Y).filter Nat.Prime) k - ram q a * ((1 / (q.totient : ℂ)) *
        ∑ m ∈ Ico X Y, ((1 / Real.log m : ℝ) : ℂ) * ee (m * ((k.val : ℝ) / M - a / q)))‖ ≤
        q * E1) :
    ∑ k ∈ (arc X Q q a : Finset (ZMod M)),
        ‖Sf ((Ico X Y).filter Nat.Prime) k‖ ^ 2 * ‖Gf lo k - Gf hi k‖ ^ 2 ≤
      (2 * ‖∑ e ∈ lo, ee (((2 ^ e : ℕ) : ℝ) * a / q) - ∑ e ∈ hi, ee (((2 ^ e : ℕ) : ℝ) * a / q)‖ ^ 2 +
        2 * (((lo.card + hi.card : ℕ) : ℝ) * (2 * Real.pi * Q / 2 ^ h)) ^ 2) *
        (2 * (M * ∑ m ∈ Ico X Y, (1 / Real.log m) ^ 2) / (q.totient : ℝ) ^ 2) +
      (10 * Q + 1) * (2 * (q * E1) ^ 2 * ((lo.card + hi.card : ℕ) : ℝ) ^ 2) := by
  set P := (Ico X Y).filter Nat.Prime
  set Gr := ∑ e ∈ lo, ee (((2 ^ e : ℕ) : ℝ) * a / q) - ∑ e ∈ hi, ee (((2 ^ e : ℕ) : ℝ) * a / q)
  set Lc : ℝ := ((lo.card + hi.card : ℕ) : ℝ)
  set ε : ℝ := 2 * Real.pi * Q / 2 ^ h
  set φ : ℝ := (q.totient : ℝ)
  have hφ : 0 < φ := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  set V : ZMod M → ℂ := fun k => ∑ m ∈ Ico X Y, ((1 / Real.log m : ℝ) : ℂ) *
    ee (m * ((k.val : ℝ) / M - a / q))
  have hε : 0 ≤ ε := by positivity
  have hpt : ∀ k ∈ (arc X Q q a : Finset (ZMod M)),
      ‖Sf P k‖ ^ 2 * ‖Gf lo k - Gf hi k‖ ^ 2 ≤
        (2 * ‖Gr‖ ^ 2 + 2 * (Lc * ε) ^ 2) * (2 * ‖V k‖ ^ 2 / φ ^ 2) +
        2 * (q * E1) ^ 2 * Lc ^ 2 := by
    intro k hk
    have hS : ‖Sf P k‖ ≤ ‖V k‖ / φ + q * E1 := by
      have h1 := happ k hk
      have h2 : ‖ram q a * ((1 / (q.totient : ℂ)) * V k)‖ ≤ ‖V k‖ / φ := by
        rw [norm_mul, norm_mul, norm_div, norm_one, Complex.norm_natCast]
        calc ‖ram q a‖ * (1 / (q.totient : ℝ) * ‖V k‖) ≤ 1 * (1 / (q.totient : ℝ) * ‖V k‖) := by
              gcongr
          _ = ‖V k‖ / φ := by ring
      calc ‖Sf P k‖ ≤ ‖ram q a * ((1 / (q.totient : ℂ)) * V k)‖ +
            ‖Sf P k - ram q a * ((1 / (q.totient : ℂ)) * V k)‖ := norm_le_insert' _ _
        _ ≤ _ := add_le_add h2 h1
    have hS2 : ‖Sf P k‖ ^ 2 ≤ 2 * ‖V k‖ ^ 2 / φ ^ 2 + 2 * (q * E1) ^ 2 := by
      have h0 : 0 ≤ ‖Sf P k‖ := norm_nonneg _
      calc ‖Sf P k‖ ^ 2 ≤ (‖V k‖ / φ + q * E1) ^ 2 := by gcongr
        _ ≤ 2 * (‖V k‖ / φ) ^ 2 + 2 * (q * E1) ^ 2 := by
            nlinarith [sq_nonneg (‖V k‖ / φ - q * E1)]
        _ = _ := by rw [div_pow]; ring
    have hG1 := G_approx (M := M) hX hq hh hk lo hlo
    have hG2 := G_approx (M := M) hX hq hh hk hi hhi
    have hGd : ‖Gf lo k - Gf hi k‖ ≤ ‖Gr‖ + Lc * ε := by
      have e : Gf lo k - Gf hi k = Gr + ((Gf lo k - ∑ e ∈ lo, ee (((2 ^ e : ℕ) : ℝ) * a / q)) -
          (Gf hi k - ∑ e ∈ hi, ee (((2 ^ e : ℕ) : ℝ) * a / q))) := by
        simp only [Gr]; ring
      rw [e]
      calc _ ≤ ‖Gr‖ + ‖(Gf lo k - ∑ e ∈ lo, ee (((2 ^ e : ℕ) : ℝ) * a / q)) -
            (Gf hi k - ∑ e ∈ hi, ee (((2 ^ e : ℕ) : ℝ) * a / q))‖ := norm_add_le _ _
        _ ≤ ‖Gr‖ + (lo.card * ε + hi.card * ε) := by
            gcongr
            exact (norm_sub_le _ _).trans (add_le_add hG1 hG2)
        _ = ‖Gr‖ + Lc * ε := by simp only [Lc]; push_cast; ring
    have hGd2 : ‖Gf lo k - Gf hi k‖ ^ 2 ≤ 2 * ‖Gr‖ ^ 2 + 2 * (Lc * ε) ^ 2 := by
      have h0 : 0 ≤ ‖Gf lo k - Gf hi k‖ := norm_nonneg _
      calc _ ≤ (‖Gr‖ + Lc * ε) ^ 2 := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg (‖Gr‖ - Lc * ε)]
    have hGL : ‖Gf lo k - Gf hi k‖ ^ 2 ≤ Lc ^ 2 := by
      have : ‖Gf lo k - Gf hi k‖ ≤ Lc := by
        calc _ ≤ ‖Gf lo k‖ + ‖Gf hi k‖ := norm_sub_le _ _
          _ ≤ lo.card + hi.card := add_le_add (norm_Gf_le lo k) (norm_Gf_le hi k)
          _ = Lc := by simp only [Lc]; push_cast; ring
      have h0 : 0 ≤ ‖Gf lo k - Gf hi k‖ := norm_nonneg _
      gcongr
    have hA : 0 ≤ 2 * ‖V k‖ ^ 2 / φ ^ 2 := by positivity
    have hB : 0 ≤ 2 * (q * E1) ^ 2 := by positivity
    calc ‖Sf P k‖ ^ 2 * ‖Gf lo k - Gf hi k‖ ^ 2 ≤
          (2 * ‖V k‖ ^ 2 / φ ^ 2 + 2 * (q * E1) ^ 2) * ‖Gf lo k - Gf hi k‖ ^ 2 := by
          gcongr
      _ = 2 * ‖V k‖ ^ 2 / φ ^ 2 * ‖Gf lo k - Gf hi k‖ ^ 2 +
          2 * (q * E1) ^ 2 * ‖Gf lo k - Gf hi k‖ ^ 2 := by ring
      _ ≤ 2 * ‖V k‖ ^ 2 / φ ^ 2 * (2 * ‖Gr‖ ^ 2 + 2 * (Lc * ε) ^ 2) +
          2 * (q * E1) ^ 2 * Lc ^ 2 := by gcongr
      _ = _ := by ring
  have hV := V_parseval (M := M) X Y q a hq hYM
  have hcard := card_arc (M := M) X Q q a hq hMX
  calc ∑ k ∈ (arc X Q q a : Finset (ZMod M)), ‖Sf P k‖ ^ 2 * ‖Gf lo k - Gf hi k‖ ^ 2 ≤
        ∑ k ∈ (arc X Q q a : Finset (ZMod M)), ((2 * ‖Gr‖ ^ 2 + 2 * (Lc * ε) ^ 2) *
          (2 * ‖V k‖ ^ 2 / φ ^ 2) + 2 * (q * E1) ^ 2 * Lc ^ 2) := sum_le_sum hpt
    _ = (2 * ‖Gr‖ ^ 2 + 2 * (Lc * ε) ^ 2) * (2 / φ ^ 2) *
          ∑ k ∈ (arc X Q q a : Finset (ZMod M)), ‖V k‖ ^ 2 +
        (arc X Q q a : Finset (ZMod M)).card * (2 * (q * E1) ^ 2 * Lc ^ 2) := by
        rw [Finset.sum_add_distrib, sum_const, nsmul_eq_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ ≤ (2 * ‖Gr‖ ^ 2 + 2 * (Lc * ε) ^ 2) * (2 / φ ^ 2) * ∑ k : ZMod M, ‖V k‖ ^ 2 +
        (10 * Q + 1) * (2 * (q * E1) ^ 2 * Lc ^ 2) := by
        gcongr
        · exact subset_univ _
        · exact_mod_cast hcard
    _ = _ := by
        rw [hV]
        ring

end Negative

section Assembly

variable {M : ℕ} [NeZero M]

theorem ee_half_odd (p : ℕ) (hp : Odd p) : ee ((p : ℝ) / 2) = -1 := by
  obtain ⟨u, rfl⟩ := hp
  rw [show (((2 * u + 1 : ℕ) : ℝ) / 2) = 1 / 2 + (u : ℕ) by push_cast; ring, ee_add_nat]
  unfold ee
  rw [show ((2 * Real.pi * (1 / 2) : ℝ) : ℂ) * Complex.I = (Real.pi : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.exp_pi_mul_I

theorem psi_half (X p : ℕ) (hM : M = 4 * (X + 1)) (hp : Odd p) :
    ZMod.stdAddChar ((p : ZMod M) * ((2 * (X + 1) : ℕ) : ZMod M)) = -1 := by
  rw [psi_mul_val]
  have hval : (((2 * (X + 1) : ℕ) : ZMod M)).val = 2 * (X + 1) :=
    ZMod.val_natCast_of_lt (by omega)
  have hMr : (M : ℝ) = 4 * ((X : ℝ) + 1) := by rw [hM]; push_cast; ring
  rw [hval, hMr]
  rw [show (p : ℝ) * ((2 * (X + 1) : ℕ) : ℝ) / (4 * ((X : ℝ) + 1)) = (p : ℝ) / 2 by
    push_cast; field_simp; ring]
  exact ee_half_odd p hp

theorem memA0 (X Q K j j' : ℕ) (hj : j < K) (hj' : j' < K) (hKM : K < M)
    (hXK : X * K ≤ Q * M) :
    (0 : ZMod M) + (j : ZMod M) - (j' : ZMod M) ∈
      (arc X Q 1 0 : Finset (ZMod M)) ∪ arc X Q 1 1 := by
  rcases lt_or_ge j j' with h | h
  · have hk : (0 : ZMod M) + (j : ZMod M) - (j' : ZMod M) = ((M - (j' - j) : ℕ) : ZMod M) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub h.le, ZMod.natCast_self]
      ring
    have hv : (((M - (j' - j) : ℕ) : ZMod M)).val = M - (j' - j) :=
      ZMod.val_natCast_of_lt (by omega)
    rw [hk]
    apply Finset.mem_union_right
    simp only [arc, mem_filter, mem_univ, true_and, hv]
    constructor
    · have : 1 * (M - (j' - j)) - 1 * M = 0 := by omega
      rw [this, mul_zero]
      exact Nat.zero_le _
    · calc X * (1 * M - 1 * (M - (j' - j))) ≤ X * K := Nat.mul_le_mul_left _ (by omega)
        _ ≤ Q * M := hXK
  · have hk : (0 : ZMod M) + (j : ZMod M) - (j' : ZMod M) = ((j - j' : ℕ) : ZMod M) := by
      rw [Nat.cast_sub h]
      ring
    have hv : (((j - j' : ℕ) : ZMod M)).val = j - j' := ZMod.val_natCast_of_lt (by omega)
    rw [hk]
    apply Finset.mem_union_left
    simp only [arc, mem_filter, mem_univ, true_and, hv]
    constructor
    · calc X * (1 * (j - j') - 0 * M) ≤ X * K := Nat.mul_le_mul_left _ (by omega)
        _ ≤ Q * M := hXK
    · have : 0 * M - 1 * (j - j') = 0 := by omega
      rw [this, mul_zero]
      exact Nat.zero_le _

theorem memA1 (X Q K j j' : ℕ) (hM : M = 4 * (X + 1)) (hj : j < K) (hj' : j' < K)
    (hK : K ≤ 2 * (X + 1)) (h2XK : X * (2 * K) ≤ Q * M) :
    ((2 * (X + 1) : ℕ) : ZMod M) + (j : ZMod M) - (j' : ZMod M) ∈
      (arc X Q 2 1 : Finset (ZMod M)) := by
  have hk : ((2 * (X + 1) : ℕ) : ZMod M) + (j : ZMod M) - (j' : ZMod M) =
      ((2 * (X + 1) + j - j' : ℕ) : ZMod M) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hv : (((2 * (X + 1) + j - j' : ℕ) : ZMod M)).val = 2 * (X + 1) + j - j' :=
    ZMod.val_natCast_of_lt (by omega)
  rw [hk]
  simp only [arc, mem_filter, mem_univ, true_and, hv]
  constructor
  · calc X * (2 * (2 * (X + 1) + j - j') - 1 * M) ≤ X * (2 * K) :=
        Nat.mul_le_mul_left _ (by omega)
      _ ≤ Q * M := h2XK
  · calc X * (1 * M - 2 * (2 * (X + 1) + j - j')) ≤ X * (2 * K) :=
        Nat.mul_le_mul_left _ (by omega)
      _ ≤ Q * M := h2XK

theorem arcs_disjoint (X Q : ℕ) (hX : 0 < X) (h3 : 3 * Q < X) :
    Disjoint ((arc X Q 1 0 : Finset (ZMod M)) ∪ arc X Q 1 1) (arc X Q 2 1) := by
  rw [Finset.disjoint_left]
  intro k hk1 hk2
  have hb2 := arc_beta hX (by norm_num : 0 < 2) hk2
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have h3r : 3 * (Q : ℝ) < X := by exact_mod_cast h3
  have e2 : (Q : ℝ) / (((2 : ℕ) : ℝ) * X) = Q / X / 2 := by push_cast; ring
  rw [e2] at hb2
  have hQX : (Q : ℝ) / X < 1 / 3 := by
    rw [div_lt_iff₀ hXr]; linarith
  have hQX0 : 0 ≤ (Q : ℝ) / X := by positivity
  have e3 : ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
  rw [e3] at hb2
  have a2 := abs_le.mp hb2
  rcases mem_union.mp hk1 with h | h
  · have hb1 := arc_beta hX one_pos h
    have e4 : ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 0 := by norm_num
    have e5 : (Q : ℝ) / (((1 : ℕ) : ℝ) * X) = Q / X := by norm_num
    rw [e4, e5, sub_zero] at hb1
    have a1 := abs_le.mp hb1
    linarith [a1.2, a2.1]
  · have hb1 := arc_beta hX one_pos h
    have e4 : ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 1 := by norm_num
    have e5 : (Q : ℝ) / (((1 : ℕ) : ℝ) * X) = Q / X := by norm_num
    rw [e4, e5] at hb1
    have a1 := abs_le.mp hb1
    linarith [a1.1, a2.2]

theorem pos_pointwise (X Q q a h : ℕ) (lo hi : Finset ℕ) (hX : 0 < X) (hq : 0 < q)
    (hh : 2 ^ h * 2 ^ h ≤ X) (hlo : ∀ e ∈ lo, 1 ≤ e ∧ e ≤ h) (hhi : ∀ e ∈ hi, 1 ≤ e ∧ e ≤ h)
    (hqa : ∀ e, 1 ≤ e → ee (((2 ^ e : ℕ) : ℝ) * a / q) = 1)
    (k : ZMod M) (hk : k ∈ (arc X Q q a : Finset (ZMod M))) :
    (lo.card : ℝ) * hi.card * (1 - 2 * (2 * Real.pi * Q / 2 ^ h)) ≤
      (Gf lo k * conj (Gf hi k)).re := by
  have h1 := G_approx (M := M) hX hq hh hk lo (fun e he => (hlo e he).2)
  have h2 := G_approx (M := M) hX hq hh hk hi (fun e he => (hhi e he).2)
  have s1 : ∑ e ∈ lo, ee (((2 ^ e : ℕ) : ℝ) * a / q) = (lo.card : ℂ) := by
    rw [Finset.sum_congr rfl (fun e he => hqa e (hlo e he).1)]
    simp
  have s2 : ∑ e ∈ hi, ee (((2 ^ e : ℕ) : ℝ) * a / q) = (hi.card : ℂ) := by
    rw [Finset.sum_congr rfl (fun e he => hqa e (hhi e he).1)]
    simp
  rw [s1] at h1
  rw [s2] at h2
  have := re_mul_conj_ge (Gf lo k) (Gf hi k) lo.card hi.card (2 * Real.pi * Q / 2 ^ h)
    (Nat.cast_nonneg _) (by simpa using h1) (by simpa using h2) (norm_Gf_le hi k)
  linarith

end Assembly

section Parts

variable {M : ℕ} [NeZero M]

theorem pos_part (X Q h K H Y : ℕ) (lo hi P : Finset ℕ) (hM : M = 4 * (X + 1))
    (hX : 0 < X) (hh : 2 ^ h * 2 ^ h ≤ X) (hlo : ∀ e ∈ lo, 1 ≤ e ∧ e ≤ h)
    (hhi : ∀ e ∈ hi, 1 ≤ e ∧ e ≤ h) (h3 : 3 * Q < X) (hK : K = Q) (hK0 : 0 < K)
    (hH : 0 < H) (hHX : H ≤ X) (hY : Y = X + X / 2)
    (hP : ∀ p ∈ P, X ≤ p ∧ p < Y ∧ Odd p)
    (hR : 0 ≤ (M : ℝ) * K - M ^ 3 / (4 * H ^ 2)) (hε : 2 * (2 * Real.pi * Q / 2 ^ h) ≤ 1) :
    (lo.card : ℝ) * hi.card * (1 - 2 * (2 * Real.pi * Q / 2 ^ h)) *
      (2 * ((P.card * ((M : ℝ) * K - M ^ 3 / (4 * H ^ 2))) ^ 2 /
        (K ^ 2 * (M * (Y + H - (X - H) : ℕ))))) ≤
    ∑ k ∈ ((arc X Q 1 0 : Finset (ZMod M)) ∪ arc X Q 1 1) ∪ arc X Q 2 1,
      ‖Sf P k‖ ^ 2 * (Gf lo k * conj (Gf hi k)).re := by
  set c := (lo.card : ℝ) * hi.card * (1 - 2 * (2 * Real.pi * Q / 2 ^ h)) with hcdef
  have hc : 0 ≤ c := by
    have : 0 ≤ 1 - 2 * (2 * Real.pi * Q / 2 ^ h) := by linarith
    positivity
  set D : ℝ := (K : ℝ) ^ 2 * (M * (Y + H - (X - H) : ℕ))
  have hD : 0 < D := by
    have : 0 < Y + H - (X - H) := by omega
    have hM0 : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
    positivity
  set B := (P.card * ((M : ℝ) * K - M ^ 3 / (4 * H ^ 2))) ^ 2 / D
  have hKM : K ≤ M := by omega
  have hYM : Y + H ≤ M := by omega
  have hP' : ∀ p ∈ P, X ≤ p ∧ p < Y := fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩
  have hXK : X * K ≤ Q * M := by
    rw [hK, mul_comm X Q]
    exact Nat.mul_le_mul_left Q (by omega)
  have h2XK : X * (2 * K) ≤ Q * M := by
    rw [hK, show X * (2 * Q) = Q * (2 * X) by ring]
    exact Nat.mul_le_mul_left Q (by omega)
  have hA0 : B ≤ ∑ k ∈ (arc X Q 1 0 : Finset (ZMod M)) ∪ arc X Q 1 1, ‖Sf P k‖ ^ 2 := by
    have := pos_arc_lower (M := M) K H X Y P 0 1 ((arc X Q 1 0 : Finset (ZMod M)) ∪ arc X Q 1 1)
      hKM hH hHX hYM hP' (by simp)
      (fun p _ => by rw [mul_zero, AddChar.map_zero_eq_one])
      (fun j hj j' hj' => memA0 X Q K j j' hj hj' (by omega) hXK)
      hR
    rw [div_le_iff₀ hD]
    exact this
  have hA1 : B ≤ ∑ k ∈ (arc X Q 2 1 : Finset (ZMod M)), ‖Sf P k‖ ^ 2 := by
    have := pos_arc_lower (M := M) K H X Y P ((2 * (X + 1) : ℕ) : ZMod M) (-1)
      (arc X Q 2 1 : Finset (ZMod M)) hKM hH hHX hYM hP' (by simp)
      (fun p hp => psi_half X p hM (hP p hp).2.2)
      (fun j hj j' hj' => memA1 X Q K j j' hM hj hj' (by omega) h2XK)
      hR
    rw [div_le_iff₀ hD]
    exact this
  have hpt : ∀ k ∈ ((arc X Q 1 0 : Finset (ZMod M)) ∪ arc X Q 1 1) ∪ arc X Q 2 1,
      ‖Sf P k‖ ^ 2 * c ≤ ‖Sf P k‖ ^ 2 * (Gf lo k * conj (Gf hi k)).re := by
    intro k hk
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases mem_union.mp hk with hk' | hk'
    · rcases mem_union.mp hk' with hk'' | hk''
      · exact pos_pointwise X Q 1 0 h lo hi hX one_pos hh hlo hhi
          (fun e _ => by simp [ee_zero]) k hk''
      · exact pos_pointwise X Q 1 1 h lo hi hX one_pos hh hlo hhi
          (fun e _ => by
            rw [show (((2 ^ e : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) = ((2 ^ e : ℕ) : ℝ) by
              push_cast; ring]
            exact ee_nat _) k hk''
    · exact pos_pointwise X Q 2 1 h lo hi hX two_pos hh hlo hhi
        (fun e he => by
          obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
          rw [show (((2 ^ (f + 1) : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) =
            ((2 ^ f : ℕ) : ℝ) by push_cast; ring]
          exact ee_nat _) k hk'
  have hdisj := arcs_disjoint (M := M) X Q hX h3
  calc c * (2 * B) = c * B + c * B := by ring
    _ ≤ c * ∑ k ∈ (arc X Q 1 0 : Finset (ZMod M)) ∪ arc X Q 1 1, ‖Sf P k‖ ^ 2 +
        c * ∑ k ∈ (arc X Q 2 1 : Finset (ZMod M)), ‖Sf P k‖ ^ 2 := by gcongr
    _ = ∑ k ∈ ((arc X Q 1 0 : Finset (ZMod M)) ∪ arc X Q 1 1) ∪ arc X Q 2 1,
        ‖Sf P k‖ ^ 2 * c := by
        rw [Finset.sum_union hdisj, Finset.mul_sum, Finset.mul_sum]
        simp only [mul_comm c]
    _ ≤ _ := sum_le_sum hpt

end Parts

section NegPart

variable {M : ℕ} [NeZero M]

theorem neg_part (C : ℝ) (hC : 0 < C) (X1 : ℕ)
    (hSW : ∀ n ≥ X1, ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.log n ^ 3 → ∀ r < q, r.Coprime q →
      |th n q r - n / q.totient| ≤ C * n / Real.log n ^ 20)
    (X Q h Y : ℕ) (hM : M = 4 * (X + 1)) (hY : Y = X + X / 2)
    (hX3 : 4 ≤ X) (hX1 : X1 + 1 ≤ X) (h3 : 3 * Q < X) (hh : 2 ^ h * 2 ^ h ≤ X)
    (hQlog : (Q : ℝ) ≤ Real.log ((X - 1 : ℕ) : ℝ) ^ 3)
    (hσ : Nat.log 2 Q ≤ h / 2)
    (S0 : Finset (ZMod M))
    (hS0 : S0 ⊆ (Icc 3 Q).biUnion (fun q => ((range q).filter (fun a => a.Coprime q)).biUnion
      (fun a => (arc X Q q a : Finset (ZMod M))))) :
    ∑ k ∈ S0, ‖Sf ((Ico X Y).filter Nat.Prime) k‖ ^ 2 *
        ‖Gf (Icc 1 (h / 2)) k - Gf (Icc (h / 2 + 1) h) k‖ ^ 2 ≤
      4 * (M * ∑ m ∈ Ico X Y, (1 / Real.log m) ^ 2) *
          ((2 * (Nat.log 2 Q : ℝ) + 3) * h + (h * (2 * Real.pi * Q / 2 ^ h)) ^ 2) *
          (((Nat.log 2 Q : ℝ) + 1) ^ 2 * (1 + Real.log Q)) +
        2 * (10 * Q + 1) *
          (C * Y / Real.log ((X - 1 : ℕ) : ℝ) ^ 20 * (3 + Real.pi * Q) / Real.log X) ^ 2 *
          h ^ 2 * Q ^ 4 := by
  classical
  set P := (Ico X Y).filter Nat.Prime
  set lo := Icc 1 (h / 2)
  set hi := Icc (h / 2 + 1) h
  set f : ZMod M → ℝ := fun k => ‖Sf P k‖ ^ 2 * ‖Gf lo k - Gf hi k‖ ^ 2 with hfdef
  set s := Nat.log 2 Q
  set ε : ℝ := 2 * Real.pi * Q / 2 ^ h
  set Sg := ∑ m ∈ Ico X Y, (1 / Real.log m) ^ 2
  set R0 : ℝ := C * Y / Real.log ((X - 1 : ℕ) : ℝ) ^ 20
  set E1 : ℝ := R0 * (3 + Real.pi * Q) / Real.log X
  have hf : ∀ k, 0 ≤ f k := fun k => by positivity
  have hX0 : 0 < X := by omega
  have hYX : X ≤ Y := by omega
  have hYM : Y ≤ M := by omega
  have hMX : M ≤ 5 * X := by omega
  have hX1r : (2 : ℝ) ≤ ((X - 1 : ℕ) : ℝ) := by
    have : 2 ≤ X - 1 := by omega
    exact_mod_cast this
  have hlogX1 : 0 < Real.log ((X - 1 : ℕ) : ℝ) := Real.log_pos (by linarith)
  have hXr : (4 : ℝ) ≤ X := by exact_mod_cast hX3
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hR0 : 0 ≤ R0 := by positivity
  have hE1 : 0 ≤ E1 := by positivity
  have hcard : ((lo.card + hi.card : ℕ) : ℝ) = h := by
    simp only [lo, hi, Nat.card_Icc]
    have : h / 2 + 1 - 1 + (h + 1 - (h / 2 + 1)) = h := by omega
    exact_mod_cast this
  have hRb : ∀ q, 0 < q → q ≤ Q → ∀ r < q, r.Coprime q → ∀ n, X - 1 ≤ n → n ≤ Y - 1 →
      |th n q r - n / q.totient| ≤ R0 := by
    intro q hq0 hqQ r hr hrc n hn1 hn2
    have hnr : ((X - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn1
    have hlogn : Real.log ((X - 1 : ℕ) : ℝ) ≤ Real.log n :=
      Real.log_le_log (by linarith) hnr
    have hqlog : (q : ℝ) ≤ Real.log n ^ 3 := by
      calc (q : ℝ) ≤ Q := by exact_mod_cast hqQ
        _ ≤ Real.log ((X - 1 : ℕ) : ℝ) ^ 3 := hQlog
        _ ≤ Real.log n ^ 3 := by gcongr
    have hsw := hSW n (by omega) q hq0 hqlog r hr hrc
    refine hsw.trans ?_
    have hnY : (n : ℝ) ≤ Y := by
      have : n ≤ Y := by omega
      exact_mod_cast this
    have hpow : Real.log ((X - 1 : ℕ) : ℝ) ^ 20 ≤ Real.log n ^ 20 := by gcongr
    exact div_le_div₀ (by positivity) (by gcongr) (by positivity) hpow
  have hqa : ∀ q ∈ Icc 3 Q, ∀ a ∈ (range q).filter (fun a => a.Coprime q),
      ∑ k ∈ (arc X Q q a : Finset (ZMod M)), f k ≤
        (2 * ‖∑ e ∈ lo, ee (((2 ^ e : ℕ) : ℝ) * a / q) -
            ∑ e ∈ hi, ee (((2 ^ e : ℕ) : ℝ) * a / q)‖ ^ 2 + 2 * (h * ε) ^ 2) *
          (2 * (M * Sg) / (q.totient : ℝ) ^ 2) +
        (10 * Q + 1) * (2 * (q * E1) ^ 2 * h ^ 2) := by
    intro q hq a ha
    simp only [mem_Icc] at hq
    simp only [mem_filter, mem_range] at ha
    have hq0 : 0 < q := by omega
    have hqX : q < X := by omega
    have happ : ∀ k ∈ (arc X Q q a : Finset (ZMod M)),
        ‖Sf P k - ram q a * ((1 / (q.totient : ℂ)) *
          ∑ m ∈ Ico X Y, ((1 / Real.log m : ℝ) : ℂ) * ee (m * ((k.val : ℝ) / M - a / q)))‖ ≤
          q * E1 := by
      intro k hk
      apply S_approx X Y q a k hq0 hqX E1 hE1
      intro r hr
      simp only [mem_filter, mem_range] at hr
      have hβ := arc_beta hX0 hq0 hk
      have hcls := class_approx X Y q r ((k.val : ℝ) / M - a / q) R0 (by omega) hYX hq0
        (hRb q hq0 hq.2 r hr.1 hr.2)
      refine hcls.trans ?_
      have hb : 2 * Real.pi * |(k.val : ℝ) / M - a / q| * (Y - X) ≤ Real.pi * Q := by
        have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq0
        have hXr0 : (0 : ℝ) < X := by exact_mod_cast hX0
        have hb1 : |(k.val : ℝ) / M - a / q| ≤ Q / X :=
          hβ.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hXr0
            (le_mul_of_one_le_left hXr0.le hqr))
        have hYX' : (Y : ℝ) - X ≤ X / 2 := by
          have : Y - X ≤ X / 2 := by omega
          have h2 : ((Y - X : ℕ) : ℝ) ≤ ((X / 2 : ℕ) : ℝ) := by exact_mod_cast this
          rw [Nat.cast_sub hYX] at h2
          exact h2.trans Nat.cast_div_le
        have hYX0 : (0 : ℝ) ≤ Y - X := by
          have : (X : ℝ) ≤ Y := by exact_mod_cast hYX
          linarith
        calc 2 * Real.pi * |(k.val : ℝ) / M - a / q| * (Y - X) ≤
              2 * Real.pi * (Q / X) * (X / 2) := by gcongr
          _ = Real.pi * Q := by field_simp
      have : R0 * (3 + 2 * Real.pi * |(k.val : ℝ) / M - a / q| * (Y - X)) ≤
          R0 * (3 + Real.pi * Q) := by gcongr
      exact div_le_div_of_nonneg_right this hlogX.le
    have hab := arc_sum_bound (M := M) X Y Q q a h lo hi hX0 hq0 hh
      (fun e he => (mem_Icc.mp he).2.trans (Nat.div_le_self h 2))
      (fun e he => (mem_Icc.mp he).2) hYM hMX E1 hE1 (norm_ram_le q a hq0 ha.2) happ
    rw [hcard] at hab
    exact hab
  have hqb : ∀ q ∈ Icc 3 Q, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
      ∑ k ∈ (arc X Q q a : Finset (ZMod M)), f k ≤
        4 * (M * Sg) * ((2 * (s : ℝ) + 3) * h + (h * ε) ^ 2) * ((q : ℝ) / (q.totient : ℝ) ^ 2) +
        2 * (10 * Q + 1) * E1 ^ 2 * h ^ 2 * (q : ℝ) ^ 3 := by
    intro q hq
    have hq' := mem_Icc.mp hq
    have hq0 : 0 < q := by omega
    have hφ : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq0)
    have hlq : Nat.log 2 q ≤ h / 2 := (Nat.log_mono_right hq'.2).trans hσ
    have hG := G_sum_bound q h hq0 hlq
    set cop := (range q).filter (fun a => a.Coprime q)
    have hcop : ((cop.card : ℕ) : ℝ) ≤ q := by
      have := Finset.card_filter_le (range q) (fun a => a.Coprime q)
      rw [card_range] at this
      exact_mod_cast this
    set Gr : ℕ → ℝ := fun a => ‖∑ e ∈ lo, ee (((2 ^ e : ℕ) : ℝ) * a / q) -
      ∑ e ∈ hi, ee (((2 ^ e : ℕ) : ℝ) * a / q)‖ ^ 2
    have hGr : ∑ a ∈ cop, Gr a ≤ q * ((2 * (Nat.log 2 q : ℝ) + 3) * h) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => by positivity)).trans hG
    have hlogq : (Nat.log 2 q : ℝ) ≤ s := by exact_mod_cast Nat.log_mono_right hq'.2
    set U : ℝ := 2 * (M * Sg) / (q.totient : ℝ) ^ 2
    have hU : 0 ≤ U := by positivity
    set T2 : ℝ := (10 * Q + 1) * (2 * (q * E1) ^ 2 * h ^ 2)
    have hT2 : 0 ≤ T2 := by positivity
    calc ∑ a ∈ cop, ∑ k ∈ (arc X Q q a : Finset (ZMod M)), f k ≤
          ∑ a ∈ cop, ((2 * Gr a + 2 * (h * ε) ^ 2) * U + T2) := sum_le_sum (hqa q hq)
      _ = U * (2 * ∑ a ∈ cop, Gr a) + (cop.card : ℝ) * (U * (2 * (h * ε) ^ 2) + T2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul,
            Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          ring
      _ ≤ U * (2 * (q * ((2 * (s : ℝ) + 3) * h))) + q * (U * (2 * (h * ε) ^ 2) + T2) := by
          gcongr
          calc ∑ a ∈ cop, Gr a ≤ q * ((2 * (Nat.log 2 q : ℝ) + 3) * h) := hGr
            _ ≤ q * ((2 * (s : ℝ) + 3) * h) := by gcongr
      _ = _ := by
          simp only [U, T2]
          field_simp
          ring
  have hsum3 : ∑ q ∈ Icc 3 Q, (q : ℝ) ^ 3 ≤ (Q : ℝ) ^ 4 := by
    calc ∑ q ∈ Icc 3 Q, (q : ℝ) ^ 3 ≤ ∑ q ∈ Icc 3 Q, (Q : ℝ) ^ 3 := by
          apply sum_le_sum
          intro q hq
          have : (q : ℝ) ≤ Q := by exact_mod_cast (mem_Icc.mp hq).2
          gcongr
      _ = (Icc 3 Q).card * (Q : ℝ) ^ 3 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ Q * (Q : ℝ) ^ 3 := by
          gcongr
          have : (Icc 3 Q).card ≤ Q := by simp only [Nat.card_Icc]; omega
          exact_mod_cast this
      _ = (Q : ℝ) ^ 4 := by ring
  have htot := sum_totient_le Q
  set A : ℝ := 4 * (M * Sg) * ((2 * (s : ℝ) + 3) * h + (h * ε) ^ 2)
  have hA : 0 ≤ A := by positivity
  set B : ℝ := 2 * (10 * Q + 1) * E1 ^ 2 * h ^ 2
  have hB : 0 ≤ B := by positivity
  calc ∑ k ∈ S0, f k ≤ ∑ q ∈ Icc 3 Q, ∑ k ∈ ((range q).filter (fun a => a.Coprime q)).biUnion
        (fun a => (arc X Q q a : Finset (ZMod M))), f k := sum_le_sum_biUnion _ _ _ f hf hS0
    _ ≤ ∑ q ∈ Icc 3 Q, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∑ k ∈ (arc X Q q a : Finset (ZMod M)), f k :=
        sum_le_sum fun q _ => sum_le_sum_biUnion _ _ _ f hf subset_rfl
    _ ≤ ∑ q ∈ Icc 3 Q, (A * ((q : ℝ) / (q.totient : ℝ) ^ 2) + B * (q : ℝ) ^ 3) := sum_le_sum hqb
    _ = A * ∑ q ∈ Icc 3 Q, (q : ℝ) / (q.totient : ℝ) ^ 2 + B * ∑ q ∈ Icc 3 Q, (q : ℝ) ^ 3 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ A * (((s : ℝ) + 1) ^ 2 * (1 + Real.log Q)) + B * (Q : ℝ) ^ 4 := by gcongr
    _ = _ := by simp only [A, B]

end NegPart

section MainFixed

variable {M : ℕ} [NeZero M]

def major (X Q : ℕ) : Finset (ZMod M) :=
  Finset.univ.filter (fun k : ZMod M => ∃ (q a : Fin (Q + 1)), 0 < (q : ℕ) ∧ (a : ℕ) ≤ (q : ℕ) ∧
    (a : ℕ).Coprime (q : ℕ) ∧ X * ((q : ℕ) * k.val - (a : ℕ) * M) ≤ Q * M ∧
    X * ((a : ℕ) * M - (q : ℕ) * k.val) ≤ Q * M)

theorem pos_sub_major (X Q : ℕ) (hQ : 2 ≤ Q) :
    ((arc X Q 1 0 : Finset (ZMod M)) ∪ arc X Q 1 1) ∪ arc X Q 2 1 ⊆ major X Q := by
  intro k hk
  simp only [major, mem_filter, mem_univ, true_and]
  rcases mem_union.mp hk with hk' | hk'
  · rcases mem_union.mp hk' with hk'' | hk''
    · simp only [arc, mem_filter, mem_univ, true_and] at hk''
      exact ⟨⟨1, by omega⟩, ⟨0, by omega⟩, by simp, by simp, by simp, hk''.1, hk''.2⟩
    · simp only [arc, mem_filter, mem_univ, true_and] at hk''
      exact ⟨⟨1, by omega⟩, ⟨1, by omega⟩, by simp, by simp, by simp, hk''.1, hk''.2⟩
  · simp only [arc, mem_filter, mem_univ, true_and] at hk'
    exact ⟨⟨2, by omega⟩, ⟨1, by omega⟩, by simp, by simp, by simp, hk'.1, hk'.2⟩

theorem rest_sub (X Q : ℕ) :
    (major X Q : Finset (ZMod M)).filter
        (fun k => k ∉ ((arc X Q 1 0 : Finset (ZMod M)) ∪ arc X Q 1 1) ∪ arc X Q 2 1) ⊆
      (Icc 3 Q).biUnion (fun q => ((range q).filter (fun a => a.Coprime q)).biUnion
        (fun a => (arc X Q q a : Finset (ZMod M)))) := by
  intro k hk
  simp only [mem_filter, major, mem_univ, true_and] at hk
  obtain ⟨⟨q, a, hq0, haq, hcop, h1, h2⟩, hnot⟩ := hk
  have hka : k ∈ (arc X Q q a : Finset (ZMod M)) := by
    simp only [arc, mem_filter, mem_univ, true_and]
    exact ⟨h1, h2⟩
  have hq3 : 3 ≤ (q : ℕ) := by
    by_contra hlt
    apply hnot
    have hq12 : (q : ℕ) = 1 ∨ (q : ℕ) = 2 := by omega
    rcases hq12 with h12 | h12
    · rw [h12] at hka haq
      have ha01 : (a : ℕ) = 0 ∨ (a : ℕ) = 1 := by omega
      rcases ha01 with ha | ha
      · rw [ha] at hka
        exact mem_union_left _ (mem_union_left _ hka)
      · rw [ha] at hka
        exact mem_union_left _ (mem_union_right _ hka)
    · rw [h12] at hka haq hcop
      have ha1 : (a : ℕ) = 1 := by
        rcases Nat.lt_or_ge (a : ℕ) 1 with ha | ha
        · have : (a : ℕ) = 0 := by omega
          rw [this] at hcop
          exact absurd hcop (by decide)
        · rcases Nat.lt_or_ge (a : ℕ) 2 with hb | hb
          · omega
          · have : (a : ℕ) = 2 := by omega
            rw [this] at hcop
            exact absurd hcop (by decide)
      rw [ha1] at hka
      exact mem_union_right _ hka
  have haq' : (a : ℕ) < (q : ℕ) := by
    rcases Nat.lt_or_ge (a : ℕ) (q : ℕ) with h | h
    · exact h
    · have heq : (a : ℕ) = (q : ℕ) := le_antisymm haq h
      rw [heq, Nat.coprime_self] at hcop
      omega
  simp only [mem_biUnion, mem_Icc, mem_filter, mem_range]
  exact ⟨q, ⟨hq3, by have := q.isLt; omega⟩, a, ⟨haq', hcop⟩, hka⟩

theorem re_mul_conj_ge_neg (A B : ℂ) : -(‖A - B‖ ^ 2) / 2 ≤ (A * conj B).re := by
  have h := Complex.normSq_sub A B
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
  nlinarith [sq_nonneg ‖A‖, sq_nonneg ‖B‖]

theorem sum_Ico_wt (X Y : ℕ) (hX : 1 ≤ X) (hXY : X ≤ Y) :
    ∑ k ∈ Ico X Y, wt k = th (Y - 1) 1 0 - th (X - 1) 1 0 := by
  have e : ∀ n, 1 ≤ n → th (n - 1) 1 0 = ∑ k ∈ range n, wt k := by
    intro n hn
    unfold th
    rw [Nat.sub_add_cancel hn]
    congr 1
    apply Finset.filter_true_of_mem
    intro k _
    exact Nat.mod_one k
  rw [e Y (by omega), e X hX, Finset.sum_Ico_eq_sub _ hXY]

end MainFixed

section Counting

theorem sg_bound (X L : ℕ) (h2L : 2 ^ L ≤ X) (hL : 1 ≤ L) :
    (∑ m ∈ Ico X (X + X / 2), (1 / Real.log m) ^ 2) * (L : ℝ) ^ 2 ≤ 1.05 * X := by
  have hX2 : 2 ≤ X := le_trans (by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL) h2L
  have hXr : (2 : ℝ) ≤ X := by exact_mod_cast hX2
  have hlogX : (L : ℝ) * Real.log 2 ≤ Real.log X := by
    have := Real.log_le_log (by positivity) (show ((2 ^ L : ℕ) : ℝ) ≤ X by exact_mod_cast h2L)
    rwa [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at this
  have hl2 := Real.log_two_gt_d9
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLl : 0 < (L : ℝ) * Real.log 2 := by
    have : 0 < Real.log 2 := by linarith
    positivity
  have hterm : ∀ m ∈ Ico X (X + X / 2),
      (1 / Real.log m) ^ 2 ≤ (1 / ((L : ℝ) * Real.log 2)) ^ 2 := by
    intro m hm
    have hm : (X : ℝ) ≤ m := by exact_mod_cast (mem_Ico.mp hm).1
    have h1 : (L : ℝ) * Real.log 2 ≤ Real.log m :=
      hlogX.trans (Real.log_le_log (by positivity) hm)
    have h2 : 0 ≤ 1 / Real.log m := by
      have : 0 < Real.log m := lt_of_lt_of_le hLl h1
      positivity
    have h3 : 1 / Real.log m ≤ 1 / ((L : ℝ) * Real.log 2) :=
      one_div_le_one_div_of_le hLl h1
    exact pow_le_pow_left₀ h2 h3 2
  have hcard : ((Ico X (X + X / 2)).card : ℝ) ≤ (X : ℝ) / 2 := by
    rw [Nat.card_Ico, show X + X / 2 - X = X / 2 by omega]
    exact Nat.cast_div_le.trans (by norm_num)
  calc (∑ m ∈ Ico X (X + X / 2), (1 / Real.log m) ^ 2) * (L : ℝ) ^ 2 ≤
        (∑ m ∈ Ico X (X + X / 2), (1 / ((L : ℝ) * Real.log 2)) ^ 2) * (L : ℝ) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact sum_le_sum hterm
    _ = ((Ico X (X + X / 2)).card : ℝ) * (1 / ((L : ℝ) * Real.log 2)) ^ 2 * (L : ℝ) ^ 2 := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (X : ℝ) / 2 * (1 / ((L : ℝ) * Real.log 2)) ^ 2 * (L : ℝ) ^ 2 := by gcongr
    _ = (X : ℝ) / (2 * Real.log 2 ^ 2) := by
        field_simp
    _ ≤ 1.05 * X := by
        rw [div_le_iff₀ (by positivity)]
        have : (0.96 : ℝ) ≤ 2 * Real.log 2 ^ 2 := by nlinarith
        nlinarith

theorem prime_count (C : ℝ) (hC : 0 < C) (X1 X L : ℕ)
    (hSW1 : ∀ n, X1 ≤ n → 3 ≤ n → |th n 1 0 - n| ≤ C * n / Real.log n ^ 20)
    (h2L : 2 ^ L ≤ X) (hXlt : X < 2 ^ (L + 1)) (hL : 196 ≤ L) (hX : 5000 ≤ X)
    (hX1 : X1 + 1 ≤ X)
    (hE : 3 * C ≤ 0.0049 * (((L : ℝ) - 1) * Real.log 2) ^ 20) :
    0.49 * (X : ℝ) ≤ (((Ico X (X + X / 2)).filter Nat.Prime).card : ℝ) * L * Real.log 2 := by
  set Y := X + X / 2 with hY
  set P := (Ico X Y).filter Nat.Prime with hP
  have hXY : X ≤ Y := by omega
  have hsum := sum_Ico_wt X Y (by omega) hXY
  have hwt : ∑ k ∈ Ico X Y, wt k ≤ P.card * Real.log Y := by
    have e : ∑ k ∈ Ico X Y, wt k = ∑ k ∈ P, Real.log k := by
      rw [hP, Finset.sum_filter]
      rfl
    rw [e]
    calc ∑ k ∈ P, Real.log k ≤ ∑ k ∈ P, Real.log Y := by
          apply sum_le_sum
          intro k hk
          simp only [hP, mem_filter, mem_Ico] at hk
          have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk.2.two_le
          exact Real.log_le_log (by linarith) (by exact_mod_cast hk.1.2.le)
      _ = P.card * Real.log Y := by rw [sum_const, nsmul_eq_mul]
  have hl2 := Real.log_two_gt_d9
  have hlg0 : 0 < Real.log 2 := by linarith
  have hLr : (196 : ℝ) ≤ L := by exact_mod_cast hL
  have hXr : (5000 : ℝ) ≤ X := by exact_mod_cast hX
  have hX1r : ((2 ^ (L - 1) : ℕ) : ℝ) ≤ ((X - 1 : ℕ) : ℝ) := by
    have : 2 ^ (L - 1) ≤ X - 1 := by
      have h1 : 2 ^ L = 2 * 2 ^ (L - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      have : 1 ≤ 2 ^ (L - 1) := Nat.one_le_two_pow
      omega
    exact_mod_cast this
  have hlogX1 : ((L : ℝ) - 1) * Real.log 2 ≤ Real.log ((X - 1 : ℕ) : ℝ) := by
    have := Real.log_le_log (by positivity) hX1r
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_sub (by omega : 1 ≤ L)] at this
    push_cast at this
    linarith
  have hΛ : 0 < ((L : ℝ) - 1) * Real.log 2 := by
    have : (0 : ℝ) < (L : ℝ) - 1 := by linarith
    positivity
  set Λ := (((L : ℝ) - 1) * Real.log 2) ^ 20 with hΛdef
  have hΛ0 : 0 < Λ := by positivity
  have hA := hSW1 (X - 1) (by omega) (by omega)
  have hB := hSW1 (Y - 1) (by omega) (by omega)
  have hX1pos : (0 : ℝ) < ((X - 1 : ℕ) : ℝ) := by
    have : 0 < X - 1 := by omega
    exact_mod_cast this
  have hlY1 : Real.log ((X - 1 : ℕ) : ℝ) ≤ Real.log ((Y - 1 : ℕ) : ℝ) :=
    Real.log_le_log hX1pos (by exact_mod_cast (show X - 1 ≤ Y - 1 by omega))
  have hpow1 : Λ ≤ Real.log ((X - 1 : ℕ) : ℝ) ^ 20 := pow_le_pow_left₀ hΛ.le hlogX1 20
  have hpow2 : Λ ≤ Real.log ((Y - 1 : ℕ) : ℝ) ^ 20 :=
    hpow1.trans (pow_le_pow_left₀ (hΛ.le.trans hlogX1) hlY1 20)
  have hX1Y : ((X - 1 : ℕ) : ℝ) ≤ 1.5 * X := by
    have : X - 1 ≤ X := Nat.sub_le X 1
    have : ((X - 1 : ℕ) : ℝ) ≤ X := by exact_mod_cast this
    linarith
  have hY1Y : ((Y - 1 : ℕ) : ℝ) ≤ 1.5 * X := by
    have : Y - 1 ≤ Y := Nat.sub_le Y 1
    have h1 : ((Y - 1 : ℕ) : ℝ) ≤ Y := by exact_mod_cast this
    have h2 : (Y : ℝ) ≤ 1.5 * X := by
      have : ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) / 2 := Nat.cast_div_le
      rw [hY, Nat.cast_add]
      linarith
    linarith
  have e1 : C * ((X - 1 : ℕ) : ℝ) / Real.log ((X - 1 : ℕ) : ℝ) ^ 20 ≤ C * (1.5 * X) / Λ :=
    div_le_div₀ (by positivity) (by gcongr) hΛ0 hpow1
  have e2 : C * ((Y - 1 : ℕ) : ℝ) / Real.log ((Y - 1 : ℕ) : ℝ) ^ 20 ≤ C * (1.5 * X) / Λ :=
    div_le_div₀ (by positivity) (by gcongr) hΛ0 hpow2
  have e3 : C * (1.5 * X) / Λ ≤ 0.00245 * X := by
    rw [div_le_iff₀ hΛ0]
    have : 0 ≤ (X : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hdiff : ((Y - 1 : ℕ) : ℝ) - ((X - 1 : ℕ) : ℝ) - 0.0049 * X ≤ ∑ k ∈ Ico X Y, wt k := by
    rw [hsum]
    have a1 := abs_le.mp hA
    have a2 := abs_le.mp hB
    linarith [a1.1, a1.2, a2.1, a2.2]
  have hYX : (0.5 : ℝ) * X - 0.5 ≤ ((Y - 1 : ℕ) : ℝ) - ((X - 1 : ℕ) : ℝ) := by
    have h1 : 2 * (Y - 1 - (X - 1)) + 1 ≥ X := by omega
    have h2 : ((Y - 1 : ℕ) : ℝ) - ((X - 1 : ℕ) : ℝ) = ((Y - 1 - (X - 1) : ℕ) : ℝ) := by
      rw [Nat.cast_sub (show X - 1 ≤ Y - 1 by omega)]
    rw [h2]
    have h3 : ((2 * (Y - 1 - (X - 1)) + 1 : ℕ) : ℝ) ≥ X := by exact_mod_cast h1
    push_cast at h3
    linarith
  have hlogY : Real.log Y ≤ ((L : ℝ) + 2) * Real.log 2 := by
    have h1 : Y ≤ 2 ^ (L + 2) := by
      rw [pow_succ]
      omega
    have h2 : (Y : ℝ) ≤ ((2 ^ (L + 2) : ℕ) : ℝ) := by exact_mod_cast h1
    have hY0 : (0 : ℝ) < Y := by
      have : 0 < Y := by omega
      exact_mod_cast this
    have := Real.log_le_log hY0 h2
    rw [Nat.cast_pow, Real.log_pow] at this
    push_cast at this
    linarith
  have hPY : 0.495 * (X : ℝ) ≤ P.card * (((L : ℝ) + 2) * Real.log 2) := by
    calc 0.495 * (X : ℝ) ≤ 0.5 * X - 0.5 - 0.0049 * X := by linarith
      _ ≤ ∑ k ∈ Ico X Y, wt k := by linarith
      _ ≤ P.card * Real.log Y := hwt
      _ ≤ P.card * (((L : ℝ) + 2) * Real.log 2) := by gcongr
  have ha : 0 ≤ (P.card : ℝ) * Real.log 2 := by positivity
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hLr)]

end Counting

section Numeric

open Filter

theorem numeric_pos (lo hi ε NP R Q Mr I Xr Lr lg : ℝ) (hLr : 0 < Lr) (hXr : 0 < Xr)
    (hMr : 0 < Mr) (hQ : 0 < Q) (hI : 0 < I) (hlo : 0.24 * Lr ≤ lo) (hhi : 0.24 * Lr ≤ hi)
    (hε : ε ≤ 0.01) (hNP : 0.49 * Xr ≤ NP * Lr * lg) (hNP0 : 0 ≤ NP) (hlg : lg ^ 2 ≤ 0.4805)
    (hR : 0.99 * Mr * Q ≤ R) (hIX : I ≤ 0.51 * Xr) :
    0.1 * Mr * Xr ≤ lo * hi * (1 - 2 * ε) * (2 * ((NP * R) ^ 2 / (Q ^ 2 * (Mr * I)))) := by
  have hlo0 : 0 ≤ lo := le_trans (by positivity) hlo
  have hhi0 : 0 ≤ hi := le_trans (by positivity) hhi
  have hA : 0.112896 * Lr ^ 2 ≤ lo * hi * (1 - 2 * ε) * 2 := by
    have h1 : (0.24 * Lr) * (0.24 * Lr) ≤ lo * hi := mul_le_mul hlo hhi (by positivity) hlo0
    have h2 : (0.98 : ℝ) ≤ 1 - 2 * ε := by linarith
    have h3 : (0.24 * Lr) * (0.24 * Lr) * 0.98 ≤ lo * hi * (1 - 2 * ε) :=
      mul_le_mul h1 h2 (by norm_num) (mul_nonneg hlo0 hhi0)
    nlinarith
  have hR0 : 0 ≤ R := le_trans (by positivity) hR
  have hB : 0.9801 * (NP ^ 2 * Mr ^ 2 * Q ^ 2) ≤ (NP * R) ^ 2 := by
    have h1 : NP * (0.99 * Mr * Q) ≤ NP * R := mul_le_mul_of_nonneg_left hR hNP0
    have h2 : (NP * (0.99 * Mr * Q)) ^ 2 ≤ (NP * R) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    nlinarith
  have hC : 0.2401 * Xr ^ 2 ≤ 0.4805 * (Lr ^ 2 * NP ^ 2) := by
    have h1 : (0.49 * Xr) ^ 2 ≤ (NP * Lr * lg) ^ 2 := pow_le_pow_left₀ (by positivity) hNP 2
    have h2 : (NP * Lr * lg) ^ 2 = (Lr ^ 2 * NP ^ 2) * lg ^ 2 := by ring
    have h3 : (Lr ^ 2 * NP ^ 2) * lg ^ 2 ≤ (Lr ^ 2 * NP ^ 2) * 0.4805 :=
      mul_le_mul_of_nonneg_left hlg (by positivity)
    nlinarith
  have hD : 0 < Q ^ 2 * (Mr * I) := by positivity
  rw [show lo * hi * (1 - 2 * ε) * (2 * ((NP * R) ^ 2 / (Q ^ 2 * (Mr * I)))) =
    (lo * hi * (1 - 2 * ε) * 2) * (NP * R) ^ 2 / (Q ^ 2 * (Mr * I)) by ring]
  rw [le_div_iff₀ hD]
  have hE : 0.112896 * Lr ^ 2 * (0.9801 * (NP ^ 2 * Mr ^ 2 * Q ^ 2)) ≤
      (lo * hi * (1 - 2 * ε) * 2) * (NP * R) ^ 2 :=
    mul_le_mul hA hB (by positivity) (le_trans (by positivity) hA)
  have hF : 0.1 * Mr * Xr * (Q ^ 2 * (Mr * I)) ≤ 0.1 * Mr * Xr * (Q ^ 2 * (Mr * (0.51 * Xr))) := by
    gcongr
  have hG : 0.051 * Xr ^ 2 * (Mr ^ 2 * Q ^ 2) ≤
      0.112896 * 0.9801 * (Lr ^ 2 * NP ^ 2) * (Mr ^ 2 * Q ^ 2) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith
  nlinarith

theorem numeric_neg1 (Mr Xr Lr Sg s h ε lQ : ℝ) (hXr : 0 < Xr)
    (hMr : 0 < Mr) (hLr : 8 ≤ Lr) (hSg0 : 0 ≤ Sg) (hSg : Sg * Lr ^ 2 ≤ 1.05 * Xr)
    (hs0 : 0 ≤ s) (hh0 : 0 ≤ h) (hh : h ≤ Lr / 2) (hε0 : 0 ≤ ε) (hε : ε * Lr ^ 4 ≤ 0.01)
    (hlQ0 : 0 ≤ lQ) (hlQ : lQ ≤ s + 1)
    (H8 : (2 * s + 3) * (s + 1) ^ 2 * (s + 2) ≤ Lr / 250) :
    4 * (Mr * Sg) * ((2 * s + 3) * h + (h * ε) ^ 2) * ((s + 1) ^ 2 * (1 + lQ)) ≤
      0.05 * Mr * Xr := by
  have hLr0 : 0 < Lr := by linarith
  have hT : (s + 1) ^ 2 * (1 + lQ) ≤ (s + 1) ^ 2 * (s + 2) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  have hL3 : 1 ≤ Lr ^ 3 := by
    have : (1 : ℝ) ≤ Lr := by linarith
    exact one_le_pow₀ this
  have hhe : (h * ε) ^ 2 ≤ 1 / 10000 := by
    have h1 : h * ε ≤ Lr * ε := by
      apply mul_le_mul_of_nonneg_right _ hε0; linarith
    have h2 : Lr * ε ≤ 1 / 100 := by
      have e : ε * Lr ^ 4 = (Lr * ε) * Lr ^ 3 := by ring
      have h4 : (Lr * ε) * 1 ≤ (Lr * ε) * Lr ^ 3 :=
        mul_le_mul_of_nonneg_left hL3 (by positivity)
      linarith
    have h3 : 0 ≤ h * ε := by positivity
    have h5 : h * ε ≤ 1 / 100 := h1.trans h2
    calc (h * ε) ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ h3 h5 2
      _ = 1 / 10000 := by norm_num
  have hpoly : (s + 1) ^ 2 * (s + 2) ≤ Lr / 250 := by
    have h1 : 0 ≤ (s + 1) ^ 2 * (s + 2) := by positivity
    have : (s + 1) ^ 2 * (s + 2) * 1 ≤ (s + 1) ^ 2 * (s + 2) * (2 * s + 3) :=
      mul_le_mul_of_nonneg_left (by linarith) h1
    linarith
  have hP1 : ((2 * s + 3) * h + (h * ε) ^ 2) * ((s + 1) ^ 2 * (1 + lQ)) ≤
      ((2 * s + 3) * (Lr / 2) + 1 / 10000) * ((s + 1) ^ 2 * (s + 2)) := by
    have hU : (2 * s + 3) * h ≤ (2 * s + 3) * (Lr / 2) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    apply mul_le_mul (by linarith) hT (by positivity) (by positivity)
  have hP2 : ((2 * s + 3) * (Lr / 2) + 1 / 10000) * ((s + 1) ^ 2 * (s + 2)) ≤
      Lr / 2 * (Lr / 250) + 1 / 10000 * (Lr / 250) := by
    have e : ((2 * s + 3) * (Lr / 2) + 1 / 10000) * ((s + 1) ^ 2 * (s + 2)) =
        Lr / 2 * ((2 * s + 3) * (s + 1) ^ 2 * (s + 2)) + 1 / 10000 * ((s + 1) ^ 2 * (s + 2)) := by
      ring
    rw [e]
    gcongr
  have hP3 : Sg * (Lr / 2 * (Lr / 250) + 1 / 10000 * (Lr / 250)) ≤ 0.0125 * Xr := by
    have e : Sg * (Lr / 2 * (Lr / 250) + 1 / 10000 * (Lr / 250)) =
        Sg * Lr ^ 2 / 500 + Sg * Lr / 2500000 := by ring
    rw [e]
    have h1 : Sg * Lr ≤ Sg * Lr ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hSg0
      nlinarith
    linarith
  calc 4 * (Mr * Sg) * ((2 * s + 3) * h + (h * ε) ^ 2) * ((s + 1) ^ 2 * (1 + lQ)) =
        4 * Mr * (Sg * (((2 * s + 3) * h + (h * ε) ^ 2) * ((s + 1) ^ 2 * (1 + lQ)))) := by ring
    _ ≤ 4 * Mr * (Sg * (Lr / 2 * (Lr / 250) + 1 / 10000 * (Lr / 250))) := by
        gcongr
        exact hP1.trans hP2
    _ ≤ 4 * Mr * (0.0125 * Xr) := by gcongr
    _ = 0.05 * Mr * Xr := by ring

theorem numeric_neg2 (C Mr Xr Lr h E1 Q Y lX lX1 : ℝ) (hC : 0 < C) (hXr : 0 < Xr)
    (hMr : 4 * Xr ≤ Mr) (hLr : 8 ≤ Lr) (hh0 : 0 ≤ h) (hh : h ≤ Lr / 2)
    (hQ : Q = Lr ^ 2) (hY0 : 0 ≤ Y) (hY : Y ≤ 1.5 * Xr) (hlX : Lr / 2 ≤ lX)
    (hlX1 : Lr / 2 ≤ lX1)
    (hE1 : E1 = C * Y / lX1 ^ 20 * (3 + Real.pi * Q) / lX)
    (H9 : 10000 * 2 ^ 42 * C ^ 2 ≤ Lr ^ 26) :
    2 * (10 * Q + 1) * E1 ^ 2 * h ^ 2 * Q ^ 4 ≤ 0.05 * Mr * Xr := by
  have hLr0 : 0 < Lr := by linarith
  have hlX0 : 0 < lX := by linarith
  have hlX10 : 0 < lX1 := by linarith
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hQ4 : 3 + Real.pi * Q ≤ 4 * Lr ^ 2 := by
    rw [hQ]
    have h1 : Real.pi * Lr ^ 2 ≤ 3.15 * Lr ^ 2 :=
      mul_le_mul_of_nonneg_right hpi.le (sq_nonneg _)
    have h2 : 64 ≤ Lr ^ 2 := by nlinarith
    linarith
  have hE1b : E1 ≤ C * (1.5 * Xr) * (4 * Lr ^ 2) / ((Lr / 2) ^ 20 * (Lr / 2)) := by
    rw [hE1, show C * Y / lX1 ^ 20 * (3 + Real.pi * Q) / lX =
      (C * Y * (3 + Real.pi * Q)) / (lX1 ^ 20 * lX) by ring]
    apply div_le_div₀ (by positivity) _ (by positivity)
    · apply mul_le_mul (pow_le_pow_left₀ (by positivity) hlX1 20) hlX (by positivity)
        (by positivity)
    · have h3 : 0 ≤ 3 + Real.pi * Q := by rw [hQ]; positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left hY hC.le) hQ4 h3 (by positivity)
  have hE10 : 0 ≤ E1 := by
    rw [hE1]
    have : 0 ≤ 3 + Real.pi * Q := by rw [hQ]; positivity
    positivity
  have hb1 : E1 ^ 2 ≤ (C * (1.5 * Xr) * (4 * Lr ^ 2) / ((Lr / 2) ^ 20 * (Lr / 2))) ^ 2 :=
    pow_le_pow_left₀ hE10 hE1b 2
  have hb2 : 2 * (10 * Q + 1) * h ^ 2 * Q ^ 4 ≤
      2 * (11 * Lr ^ 2) * (Lr / 2) ^ 2 * (Lr ^ 2) ^ 4 := by
    rw [hQ]
    have h1 : 10 * Lr ^ 2 + 1 ≤ 11 * Lr ^ 2 := by nlinarith
    have h2 : h ^ 2 ≤ (Lr / 2) ^ 2 := pow_le_pow_left₀ hh0 hh 2
    gcongr
  have hb3 : (C * (1.5 * Xr) * (4 * Lr ^ 2) / ((Lr / 2) ^ 20 * (Lr / 2))) ^ 2 *
      (2 * (11 * Lr ^ 2) * (Lr / 2) ^ 2 * (Lr ^ 2) ^ 4) =
      198 * 2 ^ 42 * C ^ 2 * Xr ^ 2 / Lr ^ 26 := by
    field_simp
    ring
  have hb4 : 198 * 2 ^ 42 * C ^ 2 * Xr ^ 2 / Lr ^ 26 ≤ 0.0198 * Xr ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc 198 * 2 ^ 42 * C ^ 2 * Xr ^ 2 = (10000 * 2 ^ 42 * C ^ 2) * (0.0198 * Xr ^ 2) := by ring
      _ ≤ Lr ^ 26 * (0.0198 * Xr ^ 2) := mul_le_mul_of_nonneg_right H9 (by positivity)
      _ = 0.0198 * Xr ^ 2 * Lr ^ 26 := by ring
  have hb5 : 0 ≤ 2 * (10 * Q + 1) * h ^ 2 * Q ^ 4 := by rw [hQ]; positivity
  calc 2 * (10 * Q + 1) * E1 ^ 2 * h ^ 2 * Q ^ 4 = E1 ^ 2 * (2 * (10 * Q + 1) * h ^ 2 * Q ^ 4) := by
        ring
    _ ≤ (C * (1.5 * Xr) * (4 * Lr ^ 2) / ((Lr / 2) ^ 20 * (Lr / 2))) ^ 2 *
        (2 * (11 * Lr ^ 2) * (Lr / 2) ^ 2 * (Lr ^ 2) ^ 4) :=
        mul_le_mul hb1 hb2 hb5 (by positivity)
    _ = 198 * 2 ^ 42 * C ^ 2 * Xr ^ 2 / Lr ^ 26 := hb3
    _ ≤ 0.0198 * Xr ^ 2 := hb4
    _ ≤ 0.05 * Mr * Xr := by nlinarith

theorem large_L (C : ℝ) : ∃ L0 : ℕ, ∀ L ≥ L0,
    (10400 : ℝ) ≤ L ∧
    2 * Real.pi * (L : ℝ) ^ 6 * 100 ≤ (2 : ℝ) ^ (L / 2) ∧
    (2 * (Nat.log 2 (L ^ 2) : ℝ) + 3) * ((Nat.log 2 (L ^ 2) : ℝ) + 1) ^ 2 *
      ((Nat.log 2 (L ^ 2) : ℝ) + 2) ≤ L / 250 ∧
    10000 * 2 ^ 42 * C ^ 2 ≤ (L : ℝ) ^ 26 ∧
    3 * C ≤ 0.0049 * (((L : ℝ) - 1) * Real.log 2) ^ 20 := by
  obtain ⟨T1, hT1⟩ := eventually_atTop.mp ((tendsto_pow_const_div_const_pow_of_one_lt 6
    (one_lt_two : (1 : ℝ) < 2)).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 459270 by norm_num)))
  obtain ⟨T2, hT2⟩ := eventually_atTop.mp ((tendsto_pow_const_div_const_pow_of_one_lt 4
    (one_lt_two : (1 : ℝ) < 2)).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 1640250 by norm_num)))
  set N1 := ⌈10000 * 2 ^ 42 * C ^ 2⌉₊
  set N2 := ⌈3 * C / (0.0049 * Real.log 2)⌉₊
  obtain ⟨B, hB⟩ : ∃ B, B = 2 ^ (T2 + 1) := ⟨_, rfl⟩
  refine ⟨10400 + 2 * T1 + B + N1 + N2, fun L hL => ?_⟩
  have hL1 : (10400 : ℝ) ≤ L := by exact_mod_cast (show 10400 ≤ L by omega)
  have hlg := Real.log_two_gt_d9
  have hlg' := Real.log_two_lt_d9
  refine ⟨hL1, ?_, ?_, ?_, ?_⟩
  · set t := L / 2 with ht_def
    have ht : T1 ≤ t := by omega
    have hLt : (L : ℝ) ≤ 3 * t := by
      have : L ≤ 3 * t := by omega
      exact_mod_cast this
    have h6 := hT1 t ht
    have h2t : (0 : ℝ) < 2 ^ t := by positivity
    rw [div_lt_iff₀ h2t] at h6
    have hpi := Real.pi_lt_d2
    calc 2 * Real.pi * (L : ℝ) ^ 6 * 100 ≤ 2 * 3.15 * (3 * (t : ℝ)) ^ 6 * 100 := by
          gcongr
      _ = 459270 * (t : ℝ) ^ 6 := by ring
      _ ≤ 2 ^ t := by linarith
  · set t := Nat.log 2 L with ht_def
    have hL0 : L ≠ 0 := by omega
    have ht : T2 + 1 ≤ t := Nat.le_log_of_pow_le one_lt_two (by rw [← hB]; omega)
    have h2t : 2 ^ t ≤ L := Nat.pow_log_le_self 2 hL0
    have hLt : L < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self one_lt_two L
    have hs : Nat.log 2 (L ^ 2) ≤ 2 * t + 1 := by
      have h1 : L ^ 2 < 2 ^ (2 * t + 2) := by
        rw [show 2 * t + 2 = (t + 1) * 2 by ring, pow_mul]
        exact Nat.pow_lt_pow_left hLt (by norm_num)
      have := Nat.log_lt_of_lt_pow (by positivity) h1
      omega
    set s := Nat.log 2 (L ^ 2)
    have hsr : (s : ℝ) ≤ 2 * t + 1 := by exact_mod_cast hs
    have htr : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
    have h4 := hT2 t (by omega)
    have h2t' : (0 : ℝ) < 2 ^ t := by positivity
    rw [div_lt_iff₀ h2t'] at h4
    have h2tL : ((2 : ℝ) ^ t) ≤ L := by exact_mod_cast h2t
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    calc (2 * (s : ℝ) + 3) * ((s : ℝ) + 1) ^ 2 * ((s : ℝ) + 2) ≤
          (2 * (s : ℝ) + 3) * (2 * (s : ℝ) + 3) ^ 2 * (2 * (s : ℝ) + 3) := by
          gcongr <;> linarith
      _ = (2 * (s : ℝ) + 3) ^ 4 := by ring
      _ ≤ (9 * (t : ℝ)) ^ 4 := by gcongr; linarith
      _ = 6561 * (t : ℝ) ^ 4 := by ring
      _ ≤ L / 250 := by rw [le_div_iff₀ (by norm_num)]; linarith
  · have h1 : (N1 : ℝ) ≤ L := by exact_mod_cast (show N1 ≤ L by omega)
    have h2 : 10000 * 2 ^ 42 * C ^ 2 ≤ (N1 : ℝ) := Nat.le_ceil _
    have h3 : (L : ℝ) ≤ (L : ℝ) ^ 26 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  · have h1 : (N2 : ℝ) ≤ (L : ℝ) - 1 := by
      have : N2 + 1 ≤ L := by omega
      have : ((N2 + 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast this
      push_cast at this
      linarith
    have h2 : 3 * C / (0.0049 * Real.log 2) ≤ (N2 : ℝ) := Nat.le_ceil _
    have hlg0 : 0 < Real.log 2 := by linarith
    have h3 : 1 ≤ ((L : ℝ) - 1) * Real.log 2 := by nlinarith
    have h4 : ((L : ℝ) - 1) * Real.log 2 ≤ (((L : ℝ) - 1) * Real.log 2) ^ 20 :=
      le_self_pow₀ h3 (by norm_num)
    have h5 : 3 * C ≤ 0.0049 * (((L : ℝ) - 1) * Real.log 2) := by
      have h6 : 3 * C / (0.0049 * Real.log 2) ≤ (L : ℝ) - 1 := h2.trans h1
      rw [div_le_iff₀ (by positivity)] at h6
      linarith
    linarith

end Numeric

section Final

variable {M : ℕ} [NeZero M]

theorem basic_facts (X L : ℕ) (hL : L = Nat.log 2 X) (hX0 : X ≠ 0) (hLn : 10400 ≤ L) :
    2 ^ L ≤ X ∧ X < 2 ^ (L + 1) ∧ L < X ∧
      (L : ℝ) * Real.log 2 ≤ Real.log X ∧
      ((L : ℝ) - 1) * Real.log 2 ≤ Real.log ((X - 1 : ℕ) : ℝ) ∧
      (L : ℝ) / 2 ≤ Real.log X ∧ (L : ℝ) / 2 ≤ Real.log ((X - 1 : ℕ) : ℝ) := by
  have h2L : 2 ^ L ≤ X := by rw [hL]; exact Nat.pow_log_le_self 2 hX0
  have hXlt : X < 2 ^ (L + 1) := by rw [hL]; exact Nat.lt_pow_succ_log_self one_lt_two X
  have hLX : L < X := lt_of_lt_of_le Nat.lt_two_pow_self h2L
  have hl2 := Real.log_two_gt_d9
  have hLr : (10400 : ℝ) ≤ L := by exact_mod_cast hLn
  have hlogX : (L : ℝ) * Real.log 2 ≤ Real.log X := by
    have := Real.log_le_log (by positivity) (show ((2 ^ L : ℕ) : ℝ) ≤ X by exact_mod_cast h2L)
    rwa [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at this
  have hlogX1 : ((L : ℝ) - 1) * Real.log 2 ≤ Real.log ((X - 1 : ℕ) : ℝ) := by
    have h1 : 2 ^ (L - 1) ≤ X - 1 := by
      have e : 2 ^ L = 2 * 2 ^ (L - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      have : 1 ≤ 2 ^ (L - 1) := Nat.one_le_two_pow
      omega
    have h2 : ((2 ^ (L - 1) : ℕ) : ℝ) ≤ ((X - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    have := Real.log_le_log (by positivity) h2
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_sub (by omega : 1 ≤ L)] at this
    push_cast at this
    linarith
  have a1 : (L : ℝ) * (1 / 2) ≤ (L : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have a2 : ((L : ℝ) - 1) * 0.69 ≤ ((L : ℝ) - 1) * Real.log 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  refine ⟨h2L, hXlt, hLX, hlogX, hlogX1, by linarith, by linarith⟩

theorem pos_total (X L : ℕ) (hM : M = 4 * (X + 1)) (h2L : 2 ^ L ≤ X) (hLX : L < X)
    (hLn : 10400 ≤ L)
    (hB : 2 * Real.pi * (L : ℝ) ^ 6 * 100 ≤ (2 : ℝ) ^ (L / 2))
    (hNP : 0.49 * (X : ℝ) ≤
      (((Ico X (X + X / 2)).filter Nat.Prime).card : ℝ) * L * Real.log 2) :
    0.1 * (M : ℝ) * X ≤ ∑ k ∈ ((arc X (L ^ 2) 1 0 : Finset (ZMod M)) ∪ arc X (L ^ 2) 1 1) ∪
        arc X (L ^ 2) 2 1,
      ‖Sf ((Ico X (X + X / 2)).filter Nat.Prime) k‖ ^ 2 *
        (Gf (Icc 1 (L / 2 / 2)) k * conj (Gf (Icc (L / 2 / 2 + 1) (L / 2)) k)).re := by
  have hLpos : 0 < L := by omega
  have hXr : (10400 : ℝ) ≤ X := by exact_mod_cast (show 10400 ≤ X by omega)
  have hX0r : (0 : ℝ) < X := by linarith
  have hl2' := Real.log_two_lt_d9
  have hl2 := Real.log_two_gt_d9
  have hlg0 : 0 < Real.log 2 := by linarith
  have hLr0 : (0 : ℝ) < L := by exact_mod_cast hLpos
  have hLr : (10400 : ℝ) ≤ L := by exact_mod_cast hLn
  have hQr : ((L ^ 2 : ℕ) : ℝ) = (L : ℝ) ^ 2 := by push_cast; ring
  have hMr : (M : ℝ) = 4 * X + 4 := by rw [hM]; push_cast; ring
  have hM0 : (0 : ℝ) < M := by rw [hMr]; linarith
  have h2h : (0 : ℝ) < 2 ^ (L / 2) := by positivity
  have hεL : 2 * Real.pi * ((L ^ 2 : ℕ) : ℝ) / 2 ^ (L / 2) * (L : ℝ) ^ 4 ≤ 0.01 := by
    rw [hQr, div_mul_eq_mul_div, div_le_iff₀ h2h]
    have : 2 * Real.pi * (L : ℝ) ^ 2 * (L : ℝ) ^ 4 = 2 * Real.pi * (L : ℝ) ^ 6 := by ring
    rw [this]
    linarith
  have hε0 : 0 ≤ 2 * Real.pi * ((L ^ 2 : ℕ) : ℝ) / 2 ^ (L / 2) := by positivity
  have hL4 : (1 : ℝ) ≤ (L : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  have hε1 : 2 * Real.pi * ((L ^ 2 : ℕ) : ℝ) / 2 ^ (L / 2) ≤ 0.01 := by
    calc 2 * Real.pi * ((L ^ 2 : ℕ) : ℝ) / 2 ^ (L / 2) =
          2 * Real.pi * ((L ^ 2 : ℕ) : ℝ) / 2 ^ (L / 2) * 1 := by ring
      _ ≤ 2 * Real.pi * ((L ^ 2 : ℕ) : ℝ) / 2 ^ (L / 2) * (L : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_left hL4 hε0
      _ ≤ 0.01 := hεL
  have hh2 : 2 ^ (L / 2) * 2 ^ (L / 2) ≤ X := by
    rw [← pow_add]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) h2L
  have hlo : ∀ e ∈ Icc 1 (L / 2 / 2), 1 ≤ e ∧ e ≤ L / 2 := by
    intro e he
    simp only [mem_Icc] at he
    omega
  have hhi : ∀ e ∈ Icc (L / 2 / 2 + 1) (L / 2), 1 ≤ e ∧ e ≤ L / 2 := by
    intro e he
    simp only [mem_Icc] at he
    omega
  have hL6 : (3 : ℝ) * (L : ℝ) ^ 2 < 2 ^ L := by
    have hp := Real.pi_gt_three
    have h2 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h3 : 0 < (L : ℝ) ^ 2 := by positivity
    have h4 : (3 : ℝ) * (L : ℝ) ^ 6 ≤ Real.pi * (L : ℝ) ^ 6 :=
      mul_le_mul_of_nonneg_right hp.le (by positivity)
    have h5 : (2 : ℝ) ^ (L / 2) ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) (Nat.div_le_self L 2)
    nlinarith
  have h3Q : 3 * L ^ 2 < X := by
    have : ((3 * L ^ 2 : ℕ) : ℝ) < X := by
      push_cast
      calc (3 : ℝ) * (L : ℝ) ^ 2 < 2 ^ L := hL6
        _ ≤ X := by exact_mod_cast h2L
    exact_mod_cast this
  have hK0 : 0 < L ^ 2 := by positivity
  obtain ⟨d, hd⟩ : ∃ d, d = X / L := ⟨_, rfl⟩
  have hdl : d ≤ X / 10400 := by rw [hd]; exact Nat.div_le_div_left hLn (by norm_num)
  have hdX : X < d * L + L := by rw [hd]; exact Nat.lt_div_mul_add hLpos
  have hH0 : 0 < 26 * (d + 1) := by omega
  have hHX : 26 * (d + 1) ≤ X := by omega
  have hPodd : ∀ p ∈ (Ico X (X + X / 2)).filter Nat.Prime,
      X ≤ p ∧ p < X + X / 2 ∧ Odd p := by
    intro p hp
    simp only [mem_filter, mem_Ico] at hp
    refine ⟨hp.1.1, hp.1.2, hp.2.odd_of_ne_two ?_⟩
    omega
  have hLH : (26 : ℝ) * X ≤ L * ((26 * (d + 1) : ℕ) : ℝ) := by
    have h2 : 26 * X ≤ L * (26 * (d + 1)) := by
      have e : L * (26 * (d + 1)) = 26 * (d * L + L) := by ring
      rw [e]
      generalize d * L = t at hdX
      omega
    exact_mod_cast h2
  set H := 26 * (d + 1) with hH_def
  have hMLH : (M : ℝ) ≤ 0.2 * L * H := by rw [hMr]; linarith
  have hH0r : (0 : ℝ) < H := by exact_mod_cast hH0
  have hR99 : 0.99 * (M : ℝ) * ((L ^ 2 : ℕ) : ℝ) ≤
      (M : ℝ) * ((L ^ 2 : ℕ) : ℝ) - (M : ℝ) ^ 3 / (4 * (H : ℝ) ^ 2) := by
    have hM2 : (M : ℝ) ^ 2 ≤ 0.04 * ((L ^ 2 : ℕ) : ℝ) * (H : ℝ) ^ 2 := by
      rw [hQr]
      have h1 := pow_le_pow_left₀ hM0.le hMLH 2
      have e : (0.2 * (L : ℝ) * H) ^ 2 = 0.04 * (L : ℝ) ^ 2 * (H : ℝ) ^ 2 := by ring
      linarith
    have : (M : ℝ) ^ 3 / (4 * (H : ℝ) ^ 2) ≤ 0.01 * M * ((L ^ 2 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      calc (M : ℝ) ^ 3 = M * (M : ℝ) ^ 2 := by ring
        _ ≤ M * (0.04 * ((L ^ 2 : ℕ) : ℝ) * (H : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hM2 hM0.le
        _ = 0.01 * M * ((L ^ 2 : ℕ) : ℝ) * (4 * (H : ℝ) ^ 2) := by ring
    linarith
  have hRnn : 0 ≤ (M : ℝ) * ((L ^ 2 : ℕ) : ℝ) - (M : ℝ) ^ 3 / (4 * (H : ℝ) ^ 2) := by
    have : 0 ≤ 0.99 * (M : ℝ) * ((L ^ 2 : ℕ) : ℝ) := by positivity
    linarith
  have hε2 : 2 * (2 * Real.pi * ((L ^ 2 : ℕ) : ℝ) / 2 ^ (L / 2)) ≤ 1 := by linarith
  have hpos := pos_part (M := M) X (L ^ 2) (L / 2) (L ^ 2) H (X + X / 2) (Icc 1 (L / 2 / 2))
    (Icc (L / 2 / 2 + 1) (L / 2)) ((Ico X (X + X / 2)).filter Nat.Prime) hM (by omega) hh2 hlo
    hhi h3Q rfl hK0 hH0 hHX rfl hPodd hRnn hε2
  have hIX : (((X + X / 2 + H - (X - H) : ℕ) : ℝ)) ≤ 0.51 * X := by
    have : 100 * (X + X / 2 + H - (X - H)) ≤ 51 * X := by omega
    have h' : ((100 * (X + X / 2 + H - (X - H)) : ℕ) : ℝ) ≤ ((51 * X : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h'
    linarith
  have hI0 : (0 : ℝ) < ((X + X / 2 + H - (X - H) : ℕ) : ℝ) := by
    have : 0 < X + X / 2 + H - (X - H) := by omega
    exact_mod_cast this
  have hlo_card : 0.24 * (L : ℝ) ≤ ((Icc 1 (L / 2 / 2)).card : ℝ) := by
    have e : (Icc 1 (L / 2 / 2)).card = L / 2 / 2 := by simp
    have h1 : L ≤ 4 * (L / 2 / 2) + 3 := by omega
    have h2 : (L : ℝ) ≤ 4 * ((L / 2 / 2 : ℕ) : ℝ) + 3 := by exact_mod_cast h1
    rw [e]
    linarith
  have hhi_card : 0.24 * (L : ℝ) ≤ ((Icc (L / 2 / 2 + 1) (L / 2)).card : ℝ) := by
    have e : (Icc (L / 2 / 2 + 1) (L / 2)).card = L / 2 - L / 2 / 2 := by simp
    have h1 : L ≤ 4 * (L / 2 - L / 2 / 2) + 3 := by omega
    have h2 : (L : ℝ) ≤ 4 * ((L / 2 - L / 2 / 2 : ℕ) : ℝ) + 3 := by exact_mod_cast h1
    rw [e]
    linarith
  have hlg2 : Real.log 2 ^ 2 ≤ 0.4805 := by
    have := pow_le_pow_left₀ hlg0.le hl2'.le 2
    norm_num at this
    linarith
  have hposnum := numeric_pos ((Icc 1 (L / 2 / 2)).card : ℝ)
    ((Icc (L / 2 / 2 + 1) (L / 2)).card : ℝ) (2 * Real.pi * ((L ^ 2 : ℕ) : ℝ) / 2 ^ (L / 2))
    ((((Ico X (X + X / 2)).filter Nat.Prime).card : ℝ))
    ((M : ℝ) * ((L ^ 2 : ℕ) : ℝ) - (M : ℝ) ^ 3 / (4 * (H : ℝ) ^ 2)) ((L ^ 2 : ℕ) : ℝ) (M : ℝ)
    (((X + X / 2 + H - (X - H) : ℕ) : ℝ)) (X : ℝ) (L : ℝ) (Real.log 2) hLr0 hX0r hM0
    (by exact_mod_cast hK0) hI0 hlo_card hhi_card hε1 hNP (Nat.cast_nonneg _) hlg2 hR99 hIX
  exact hposnum.trans hpos

end Final

section Final2

variable {M : ℕ} [NeZero M]

theorem three_Q (X L : ℕ) (h2L : 2 ^ L ≤ X) (hLn : 10400 ≤ L)
    (hB : 2 * Real.pi * (L : ℝ) ^ 6 * 100 ≤ (2 : ℝ) ^ (L / 2)) : 3 * L ^ 2 < X := by
  have hLr : (10400 : ℝ) ≤ L := by exact_mod_cast hLn
  have hL6 : (3 : ℝ) * (L : ℝ) ^ 2 < 2 ^ L := by
    have hp := Real.pi_gt_three
    have h2 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h3 : 0 < (L : ℝ) ^ 2 := by positivity
    have h4 : (3 : ℝ) * (L : ℝ) ^ 6 ≤ Real.pi * (L : ℝ) ^ 6 :=
      mul_le_mul_of_nonneg_right hp.le (by positivity)
    have h5 : (2 : ℝ) ^ (L / 2) ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) (Nat.div_le_self L 2)
    nlinarith
  have : ((3 * L ^ 2 : ℕ) : ℝ) < X := by
    push_cast
    calc (3 : ℝ) * (L : ℝ) ^ 2 < 2 ^ L := hL6
      _ ≤ X := by exact_mod_cast h2L
  exact_mod_cast this

theorem neg_total (C : ℝ) (hC : 0 < C) (X1 : ℕ)
    (hSW : ∀ n ≥ X1, ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.log n ^ 3 → ∀ r < q, r.Coprime q →
      |th n q r - n / q.totient| ≤ C * n / Real.log n ^ 20)
    (X L : ℕ) (hM : M = 4 * (X + 1)) (h2L : 2 ^ L ≤ X) (hLX : L < X) (hLn : 10400 ≤ L)
    (hlX : (L : ℝ) / 2 ≤ Real.log X) (hlX1 : (L : ℝ) / 2 ≤ Real.log ((X - 1 : ℕ) : ℝ))
    (hB : 2 * Real.pi * (L : ℝ) ^ 6 * 100 ≤ (2 : ℝ) ^ (L / 2))
    (hCc : (2 * (Nat.log 2 (L ^ 2) : ℝ) + 3) * ((Nat.log 2 (L ^ 2) : ℝ) + 1) ^ 2 *
      ((Nat.log 2 (L ^ 2) : ℝ) + 2) ≤ L / 250)
    (hD : 10000 * 2 ^ 42 * C ^ 2 ≤ (L : ℝ) ^ 26)
    (hX1 : X1 + 1 ≤ X) (S0 : Finset (ZMod M))
    (hS0 : S0 ⊆ (Icc 3 (L ^ 2)).biUnion (fun q => ((range q).filter (fun a => a.Coprime q)).biUnion
      (fun a => (arc X (L ^ 2) q a : Finset (ZMod M))))) :
    ∑ k ∈ S0, ‖Sf ((Ico X (X + X / 2)).filter Nat.Prime) k‖ ^ 2 *
        ‖Gf (Icc 1 (L / 2 / 2)) k - Gf (Icc (L / 2 / 2 + 1) (L / 2)) k‖ ^ 2 ≤
      0.1 * (M : ℝ) * X := by
  have hXr : (10400 : ℝ) ≤ X := by exact_mod_cast (show 10400 ≤ X by omega)
  have hX0r : (0 : ℝ) < X := by linarith
  have hl2 := Real.log_two_lt_d9
  have hLr : (10400 : ℝ) ≤ L := by exact_mod_cast hLn
  have hLr0 : (0 : ℝ) < L := by linarith
  have hQr : ((L ^ 2 : ℕ) : ℝ) = (L : ℝ) ^ 2 := by push_cast; ring
  have hMr : (M : ℝ) = 4 * X + 4 := by rw [hM]; push_cast; ring
  have hM0 : (0 : ℝ) < M := by rw [hMr]; linarith
  have h2h : (0 : ℝ) < 2 ^ (L / 2) := by positivity
  have hεL : 2 * Real.pi * ((L ^ 2 : ℕ) : ℝ) / 2 ^ (L / 2) * (L : ℝ) ^ 4 ≤ 0.01 := by
    rw [hQr, div_mul_eq_mul_div, div_le_iff₀ h2h]
    have : 2 * Real.pi * (L : ℝ) ^ 2 * (L : ℝ) ^ 4 = 2 * Real.pi * (L : ℝ) ^ 6 := by ring
    rw [this]
    linarith
  have hε0 : 0 ≤ 2 * Real.pi * ((L ^ 2 : ℕ) : ℝ) / 2 ^ (L / 2) := by positivity
  have h3Q := three_Q X L h2L hLn hB
  have hh2 : 2 ^ (L / 2) * 2 ^ (L / 2) ≤ X := by
    rw [← pow_add]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) h2L
  have hQlog : ((L ^ 2 : ℕ) : ℝ) ≤ Real.log ((X - 1 : ℕ) : ℝ) ^ 3 := by
    rw [hQr]
    have h1 : ((L : ℝ) / 2) ^ 3 ≤ Real.log ((X - 1 : ℕ) : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hlX1 3
    have h2 : (L : ℝ) ^ 2 * 8 ≤ (L : ℝ) ^ 2 * L :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : ((L : ℝ) / 2) ^ 3 = (L : ℝ) ^ 2 * L / 8 := by ring
    rw [e] at h1
    linarith
  have hs0 : (0 : ℝ) ≤ (Nat.log 2 (L ^ 2) : ℝ) := Nat.cast_nonneg _
  have hsL : (Nat.log 2 (L ^ 2) : ℝ) * 250 ≤ L := by
    set s : ℝ := (Nat.log 2 (L ^ 2) : ℝ) with hs_def
    have a1 : (1 : ℝ) ≤ (s + 1) ^ 2 := one_le_pow₀ (by linarith)
    have a2 : (2 : ℝ) ≤ s + 2 := by linarith
    have a3 : (1 : ℝ) * 2 ≤ (s + 1) ^ 2 * (s + 2) := mul_le_mul a1 a2 (by norm_num) (by positivity)
    have a4 : (2 * s + 3) * 2 ≤ (2 * s + 3) * ((s + 1) ^ 2 * (s + 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have a5 : (2 * s + 3) * ((s + 1) ^ 2 * (s + 2)) =
        (2 * s + 3) * (s + 1) ^ 2 * (s + 2) := by ring
    linarith
  have hσ : Nat.log 2 (L ^ 2) ≤ L / 2 / 2 := by
    have : Nat.log 2 (L ^ 2) * 250 ≤ L := by exact_mod_cast hsL
    omega
  have hneg := neg_part (M := M) C hC X1 hSW X (L ^ 2) (L / 2) (X + X / 2) hM rfl (by omega) hX1
    h3Q hh2 hQlog hσ S0 hS0
  have hSg := sg_bound X L h2L (by omega)
  have hK0 : 0 < L ^ 2 := by positivity
  have hlQ : Real.log ((L ^ 2 : ℕ) : ℝ) ≤ (Nat.log 2 (L ^ 2) : ℝ) + 1 := by
    have h1 : L ^ 2 < 2 ^ (Nat.log 2 (L ^ 2) + 1) := Nat.lt_pow_succ_log_self one_lt_two _
    have h2 : ((L ^ 2 : ℕ) : ℝ) ≤ ((2 ^ (Nat.log 2 (L ^ 2) + 1) : ℕ) : ℝ) := by
      exact_mod_cast h1.le
    have h3 := Real.log_le_log (by exact_mod_cast hK0) h2
    have h5 : Real.log (((2 ^ (Nat.log 2 (L ^ 2) + 1) : ℕ) : ℝ)) =
        ((Nat.log 2 (L ^ 2) : ℝ) + 1) * Real.log 2 := by
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      ring
    have h4 : ((Nat.log 2 (L ^ 2) : ℝ) + 1) * Real.log 2 ≤ ((Nat.log 2 (L ^ 2) : ℝ) + 1) * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hlQ0 : 0 ≤ Real.log ((L ^ 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hK0)
  have hhL : ((L / 2 : ℕ) : ℝ) ≤ L / 2 := Nat.cast_div_le.trans (by norm_num)
  have hneg1 := numeric_neg1 (M : ℝ) (X : ℝ) (L : ℝ)
    (∑ m ∈ Ico X (X + X / 2), (1 / Real.log m) ^ 2) (Nat.log 2 (L ^ 2) : ℝ) ((L / 2 : ℕ) : ℝ)
    (2 * Real.pi * ((L ^ 2 : ℕ) : ℝ) / 2 ^ (L / 2)) (Real.log ((L ^ 2 : ℕ) : ℝ)) hX0r hM0
    (by linarith) (sum_nonneg fun _ _ => by positivity) hSg hs0 (Nat.cast_nonneg _) hhL hε0 hεL
    hlQ0 hlQ hCc
  have hYr : (((X + X / 2 : ℕ) : ℝ)) ≤ 1.5 * X := by
    have : ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) / 2 := Nat.cast_div_le
    rw [Nat.cast_add]
    linarith
  have hneg2 := numeric_neg2 C (M : ℝ) (X : ℝ) (L : ℝ) ((L / 2 : ℕ) : ℝ)
    (C * ((X + X / 2 : ℕ) : ℝ) / Real.log ((X - 1 : ℕ) : ℝ) ^ 20 *
      (3 + Real.pi * ((L ^ 2 : ℕ) : ℝ)) / Real.log X) ((L ^ 2 : ℕ) : ℝ) ((X + X / 2 : ℕ) : ℝ)
    (Real.log X) (Real.log ((X - 1 : ℕ) : ℝ)) hC hX0r (by rw [hMr]; linarith) (by linarith)
    (Nat.cast_nonneg _) hhL hQr (Nat.cast_nonneg _) hYr hlX hlX1 rfl hD
  calc _ ≤ _ := hneg
    _ ≤ 0.05 * (M : ℝ) * X + 0.05 * (M : ℝ) * X := add_le_add hneg1 hneg2
    _ = 0.1 * (M : ℝ) * X := by ring

theorem main_ineq (C : ℝ) (hC : 0 < C) (X1 : ℕ)
    (hSW : ∀ n ≥ X1, ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.log n ^ 3 → ∀ r < q, r.Coprime q →
      |th n q r - n / q.totient| ≤ C * n / Real.log n ^ 20)
    (X L : ℕ) (hL : L = Nat.log 2 X) (hX0 : X ≠ 0)
    (hA : (10400 : ℝ) ≤ L)
    (hB : 2 * Real.pi * (L : ℝ) ^ 6 * 100 ≤ (2 : ℝ) ^ (L / 2))
    (hCc : (2 * (Nat.log 2 (L ^ 2) : ℝ) + 3) * ((Nat.log 2 (L ^ 2) : ℝ) + 1) ^ 2 *
      ((Nat.log 2 (L ^ 2) : ℝ) + 2) ≤ L / 250)
    (hD : 10000 * 2 ^ 42 * C ^ 2 ≤ (L : ℝ) ^ 26)
    (hE : 3 * C ≤ 0.0049 * (((L : ℝ) - 1) * Real.log 2) ^ 20)
    (hX1 : X1 + 1 ≤ X) (hM : M = 4 * (X + 1)) :
    (M : ℝ) * X / 20 ≤ ∑ k ∈ (major X (L ^ 2) : Finset (ZMod M)),
      ‖Sf ((Ico X (X + X / 2)).filter Nat.Prime) k‖ ^ 2 *
        (Gf (Icc 1 (L / 2 / 2)) k * conj (Gf (Icc (L / 2 / 2 + 1) (L / 2)) k)).re := by
  have hLn : 10400 ≤ L := by exact_mod_cast hA
  obtain ⟨h2L, hXlt, hLX, -, -, hlX, hlX1⟩ := basic_facts X L hL hX0 hLn
  have hSW1 : ∀ n, X1 ≤ n → 3 ≤ n → |th n 1 0 - n| ≤ C * n / Real.log n ^ 20 := by
    intro n hn1 hn3
    have hn : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hlog1 : 1 ≤ Real.log n := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      linarith
    have h1 : ((1 : ℕ) : ℝ) ≤ Real.log n ^ 3 := by
      rw [Nat.cast_one]
      exact one_le_pow₀ hlog1
    have := hSW n hn1 1 one_pos h1 0 one_pos (Nat.coprime_one_right 0)
    simpa using this
  have hNP := prime_count C hC X1 X L hSW1 h2L hXlt (by omega) (by omega) hX1 hE
  have hpos := pos_total (M := M) X L hM h2L hLX hLn hB hNP
  have hneg := neg_total (M := M) C hC X1 hSW X L hM h2L hLX hLn hlX hlX1 hB hCc hD hX1
    ((major X (L ^ 2) : Finset (ZMod M)).filter
      (fun k => k ∉ ((arc X (L ^ 2) 1 0 : Finset (ZMod M)) ∪ arc X (L ^ 2) 1 1) ∪
        arc X (L ^ 2) 2 1))
    (rest_sub X (L ^ 2))
  have hsplit := Finset.sum_filter_add_sum_filter_not (major X (L ^ 2) : Finset (ZMod M))
    (fun k => k ∈ ((arc X (L ^ 2) 1 0 : Finset (ZMod M)) ∪ arc X (L ^ 2) 1 1) ∪ arc X (L ^ 2) 2 1)
    (fun k => ‖Sf ((Ico X (X + X / 2)).filter Nat.Prime) k‖ ^ 2 *
        (Gf (Icc 1 (L / 2 / 2)) k * conj (Gf (Icc (L / 2 / 2 + 1) (L / 2)) k)).re)
  have h2Q : 2 ≤ L ^ 2 := by
    have : L ≤ L ^ 2 := Nat.le_self_pow (by norm_num) L
    omega
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (pos_sub_major X (L ^ 2) h2Q)]
    at hsplit
  have hrest : -(1 / 2) * ∑ k ∈ (major X (L ^ 2) : Finset (ZMod M)).filter
      (fun k => k ∉ ((arc X (L ^ 2) 1 0 : Finset (ZMod M)) ∪ arc X (L ^ 2) 1 1) ∪
        arc X (L ^ 2) 2 1),
        ‖Sf ((Ico X (X + X / 2)).filter Nat.Prime) k‖ ^ 2 *
        ‖Gf (Icc 1 (L / 2 / 2)) k - Gf (Icc (L / 2 / 2 + 1) (L / 2)) k‖ ^ 2 ≤
      ∑ k ∈ (major X (L ^ 2) : Finset (ZMod M)).filter
      (fun k => k ∉ ((arc X (L ^ 2) 1 0 : Finset (ZMod M)) ∪ arc X (L ^ 2) 1 1) ∪
        arc X (L ^ 2) 2 1),
        ‖Sf ((Ico X (X + X / 2)).filter Nat.Prime) k‖ ^ 2 *
        (Gf (Icc 1 (L / 2 / 2)) k * conj (Gf (Icc (L / 2 / 2 + 1) (L / 2)) k)).re := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro k _
    have h1 := re_mul_conj_ge_neg (Gf (Icc 1 (L / 2 / 2)) k) (Gf (Icc (L / 2 / 2 + 1) (L / 2)) k)
    have h2 : 0 ≤ ‖Sf ((Ico X (X + X / 2)).filter Nat.Prime) k‖ ^ 2 := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    linarith
  have hMX : (0 : ℝ) ≤ (M : ℝ) * X := by positivity
  linarith

end Final2
end

end T62

theorem Conjectures.Cuts.Task62a9ceb215df5c30856148f7 : (∃ (x1 : ℕ),   ∀ x2 ≥ x1,     let x4 : ℕ := (4 : ℕ) * (x2 + (1 : ℕ));     have x5 : Finset ℕ := Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x2 / (2 : ℕ) / (2 : ℕ));     have x6 : Finset ℕ := Finset.Icc (Nat.log (2 : ℕ) x2 / (2 : ℕ) / (2 : ℕ) + (1 : ℕ)) (Nat.log (2 : ℕ) x2 / (2 : ℕ));     have x7 : Finset ℕ := Finset.filter Nat.Prime (Finset.Ico x2 (x2 + x2 / (2 : ℕ)));     have x8 : ZMod x4 → ℕ → ℂ := fun (x8 : ZMod x4) (x9 : ℕ) => (ZMod.stdAddChar : ZMod x4 → ℂ) ((↑x9 : ZMod x4) * x8);     have x9 : ZMod x4 → ℝ := fun (x9 : ZMod x4) => ((∑ x10 ∈ x5, ∑ x11 ∈ x7, x8 x9 (x11 + (2 : ℕ) ^ x10)) * ∑ x10 ∈ x6, ∑ x11 ∈ x7, x8 (-x9) (x11 + (2 : ℕ) ^ x10)).re;     let x10 : ℕ := Nat.log (2 : ℕ) x2 ^ (2 : ℕ);     have x11 : Finset (ZMod x4) := {x11 : ZMod x4 | ∃ (x12 : Fin (x10 + (1 : ℕ))) (x13 : Fin (x10 + (1 : ℕ))), (0 : ℕ) < (↑x12 : ℕ) ∧ (↑x13 : ℕ) ≤ (↑x12 : ℕ) ∧ (↑x13 : ℕ).Coprime (↑x12 : ℕ) ∧ x2 * ((↑x12 : ℕ) * x11.val - (↑x13 : ℕ) * x4) ≤ x10 * x4 ∧ x2 * ((↑x13 : ℕ) * x4 - (↑x12 : ℕ) * x11.val) ≤ x10 * x4};     (↑x4 : ℝ) * (↑x2 : ℝ) / (20 : ℝ) ≤ ∑ x12 ∈ x11, x9 x12) := by
  obtain ⟨C, hC, X1, hX1⟩ := Conjectures.Goldbach.CosetLograngeAp 3 20
  obtain ⟨L0, hL0⟩ := T62.large_L C
  refine ⟨2 ^ L0 + X1 + 1, fun X hX => ?_⟩
  intro M lo hi P ψ F Q major
  have h2L0 : 1 ≤ 2 ^ L0 := Nat.one_le_two_pow
  have hX0 : X ≠ 0 := by omega
  have hLL0 : L0 ≤ Nat.log 2 X := Nat.le_log_of_pow_le one_lt_two (by omega)
  obtain ⟨hA, hB, hCc, hD, hE⟩ := hL0 (Nat.log 2 X) hLL0
  have : NeZero M := ⟨by omega⟩
  have key := T62.main_ineq (M := M) C hC X1 hX1 X (Nat.log 2 X) rfl hX0 hA hB hCc hD hE
    (by omega) rfl
  refine le_of_le_of_eq key ?_
  apply Finset.sum_congr rfl
  intro k _
  exact (T62.w_eq lo hi P k).symm
