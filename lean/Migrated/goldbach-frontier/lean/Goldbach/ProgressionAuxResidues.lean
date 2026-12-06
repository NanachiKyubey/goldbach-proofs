import Goldbach.ProgressionAuxFourier

namespace Goldbach.Progression

open Finset
open scoped Classical

/-- The physical integer in a row, with both the residue and the row index zero-based. -/
def point (s d b t : ℕ) : ℕ := s + 1 + (b + d * t)

lemma point_lt_in_window {s d b t T : ℕ} (hb : b < d) (ht : t < T) :
    s < point s d b t ∧ point s d b t ≤ s + d * T := by
  have hdt : d * (t + 1) ≤ d * T := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add, Nat.mul_one] at hdt
  unfold point
  omega

lemma point_inj {s d b b' t t' : ℕ} (hd : 0 < d) (hb : b < d) (hb' : b' < d)
    (h : point s d b t = point s d b' t') : b = b' ∧ t = t' := by
  change s + 1 + (b + d * t) = s + 1 + (b' + d * t') at h
  have hdigit : b + d * t = b' + d * t' := by omega
  have hb'' : b = b' := by
    simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb'] using
      congrArg (fun n : ℕ => n % d) hdigit
  exact ⟨hb'', Nat.eq_of_mul_eq_mul_left hd (by omega)⟩

lemma point_surj {s d u n : ℕ} (hd : 0 < d) (hn : n ∈ Ioc s (s + d * u)) :
    ∃ b ∈ range d, ∃ t ∈ range u, point s d b t = n := by
  obtain ⟨hn1, hn2⟩ := mem_Ioc.mp hn
  let k := n - (s + 1)
  have hk : k < d * u := by dsimp [k]; omega
  refine ⟨k % d, mem_range.mpr (Nat.mod_lt _ hd), k / d, mem_range.mpr ?_, ?_⟩
  · apply (Nat.div_lt_iff_lt_mul hd).mpr
    simpa [Nat.mul_comm] using hk
  · unfold point
    rw [Nat.mod_add_div]
    dsimp [k]
    omega

lemma point_residue_iff {s d q b b' t t' : ℕ} (hd : 0 < d) (hq : 0 < q)
    (hb : b < d) (hb' : b' < d) :
    (point s d b t : ZMod (d * q)) = (point s d b' t' : ZMod (d * q)) ↔
      b = b' ∧ t % q = t' % q := by
  have hred (v k : ℕ) : (point s d v k : ZMod (d * q)) = (point s d v (k % q) : ZMod (d * q)) := by
    have h : point s d v k = point s d v (k % q) + (d * q) * (k / q) := by
      conv_lhs => unfold point; rw [← Nat.mod_add_div k q]
      unfold point
      ring
    rw [h, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
  rw [hred b t, hred b' t']
  constructor
  · intro hh
    have e : b + d * (t % q) = b' + d * (t' % q) := by
      have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp hh
      have hm' := Nat.ModEq.add_left_cancel' (s + 1) hm
      have hlt : b + d * (t % q) < d * q := by
        have h := (point_lt_in_window (s := 0) (T := q) hb (Nat.mod_lt t hq)).2
        unfold point at h
        omega
      have hlt' : b' + d * (t' % q) < d * q := by
        have h := (point_lt_in_window (s := 0) (T := q) hb' (Nat.mod_lt t' hq)).2
        unfold point at h
        omega
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt'] using hm'
    exact point_inj hd hb hb' (congrArg (fun k : ℕ => s + 1 + k) e)
  · rintro ⟨rfl, h⟩
    rw [h]

lemma sum_residue_rows {A : Type*} [AddCommMonoid A] (s d q : ℕ) (hd : 0 < d) (hq : 0 < q)
    [NeZero (d * q)] (f : ZMod (d * q) → A) :
    ∑ b ∈ range d, ∑ r ∈ range q, f (point s d b r : ZMod (d * q)) =
      ∑ z : ZMod (d * q), f z := by
  rw [← sum_product (f := fun p : ℕ × ℕ => f (point s d p.1 p.2 : ZMod (d * q)))]
  refine sum_bij (fun p _ => (point s d p.1 p.2 : ZMod (d * q))) ?_ ?_ ?_ ?_
  · simp
  · rintro ⟨b, r⟩ hp ⟨b', r'⟩ hp' h
    obtain ⟨hb, hr⟩ := mem_product.mp hp
    obtain ⟨hb', hr'⟩ := mem_product.mp hp'
    obtain ⟨he, he'⟩ := (point_residue_iff hd hq (mem_range.mp hb) (mem_range.mp hb')).mp h
    refine Prod.ext he ?_
    simpa only [Nat.mod_eq_of_lt (mem_range.mp hr), Nat.mod_eq_of_lt (mem_range.mp hr')] using he'
  · intro z _
    let w : ZMod (d * q) := z - ((s : ZMod (d * q)) + 1)
    have hw : 0 < w.val + 1 ∧ w.val + 1 ≤ d * q := ⟨by omega, by have := ZMod.val_lt w; omega⟩
    obtain ⟨b, hb, r, hr, he⟩ := point_surj hd (show w.val + 1 ∈ Ioc 0 (0 + d * q) by
      simpa only [mem_Ioc, zero_add] using hw)
    refine ⟨(b, r), mem_product.mpr ⟨hb, hr⟩, ?_⟩
    have hnat : point s d b r = s + (w.val + 1) := by unfold point at *; omega
    rw [hnat, Nat.cast_add, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    dsimp [w]
    abel
  · intros
    rfl

noncomputable def residueMass (m : ℕ) (W : Finset ℕ) (z : ZMod m) : ℝ :=
  ∑ n ∈ W.filter (fun n : ℕ => (n : ZMod m) = z), ArithmeticFunction.vonMangoldt n

noncomputable def residueError (m : ℕ) (W : Finset ℕ) (h : ℕ) (z : ZMod m) : ℝ :=
  residueMass m W z - if IsUnit z then (h : ℝ) / m.totient else 0

/-- The rational main term in a row, obtained from the uniform distribution on the units
modulo the product of the step and the denominator. -/
noncomputable def rationalMain (d q a c : ℕ) : ℂ :=
  ((d : ℂ) / ((d * q).totient : ℂ)) *
    ∑ r ∈ range q, if (c + d * r).Coprime (d * q) then
      e ((r : ℝ) * ((a : ℝ) / q)) else 0

lemma row_class_sum {s d q b u r : ℕ} (hd : 0 < d) (hq : 0 < q)
    (hb : b < d) (hr : r < q) :
    ∑ t ∈ (range u).filter (fun t => t % q = r), vM (point s d b t) =
      (residueMass (d * q) (Ioc s (s + d * u)) (point s d b r : ZMod (d * q)) : ℂ) := by
  unfold residueMass
  rw [Complex.ofReal_sum]
  refine sum_bij (fun t _ => point s d b t) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht', htr⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_Ioc.mpr (point_lt_in_window hb (mem_range.mp ht')),
      (point_residue_iff hd hq hb hb).mpr ⟨rfl, htr.trans (Nat.mod_eq_of_lt hr).symm⟩⟩
  · intro t _ t' _ he
    exact (point_inj hd hb hb he).2
  · intro n hn
    obtain ⟨hn', hz⟩ := mem_filter.mp hn
    obtain ⟨b', hb', t, ht, rfl⟩ := point_surj hd hn'
    obtain ⟨rfl, h⟩ := (point_residue_iff hd hq (mem_range.mp hb') hb).mp hz
    exact ⟨t, mem_filter.mpr ⟨ht, h.trans (Nat.mod_eq_of_lt hr)⟩, rfl⟩
  · intros
    rfl

lemma rational_prefix_identity {s d q a b u : ℕ} (hd : 0 < d) (hq : 0 < q) (hb : b < d) :
    rowSum (fun t => vM (point s d b t)) u ((a : ℝ) / q) -
        (u : ℂ) * rationalMain d q a (s + 1 + b) =
      ∑ r ∈ range q,
        (residueError (d * q) (Ioc s (s + d * u)) (d * u) (point s d b r : ZMod (d * q)) : ℂ) *
          e ((r : ℝ) * ((a : ℝ) / q)) := by
  let : NeZero q := ⟨hq.ne'⟩
  have hphase (t r : ℕ) (h : t % q = r) :
      e ((t : ℝ) * ((a : ℝ) / q)) = e ((r : ℝ) * ((a : ℝ) / q)) := by
    rw [← stdAddChar_mul_natCast q a t, ← stdAddChar_mul_natCast q a r,
      ← h, ZMod.natCast_mod]
  have hgroup :
      rowSum (fun t => vM (point s d b t)) u ((a : ℝ) / q) =
        ∑ r ∈ range q,
          (residueMass (d * q) (Ioc s (s + d * u)) (point s d b r : ZMod (d * q)) : ℂ) *
            e ((r : ℝ) * ((a : ℝ) / q)) := by
    unfold rowSum
    rw [← sum_fiberwise_of_maps_to (g := fun t => t % q)
      (t := range q) (fun t _ => mem_range.mpr (Nat.mod_lt t hq))]
    refine sum_congr rfl fun r hr => ?_
    rw [← row_class_sum hd hq hb (mem_range.mp hr), sum_mul]
    exact sum_congr rfl fun t ht => by rw [hphase t r (mem_filter.mp ht).2]
  rw [hgroup, rationalMain, ← mul_assoc, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  unfold residueError
  have ht : (s + 1 + b) + d * r = point s d b r := by unfold point; omega
  rw [ht]
  by_cases hc : (point s d b r).Coprime (d * q)
  · have hu := (ZMod.isUnit_iff_coprime _ _).mpr hc
    simp only [if_pos hc, if_pos hu, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_natCast, Nat.cast_mul, Complex.ofReal_mul]
    ring
  · have hu := mt (ZMod.isUnit_iff_coprime (point s d b r) (d * q)).mp hc
    simp [hc, hu]

end Goldbach.Progression
