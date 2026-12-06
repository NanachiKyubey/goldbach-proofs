import Mathlib

/-! Ruzsa's modelling lemma for an arbitrary finite set of integers and a prescribed order. -/

namespace Goldbach.Bogolyubov

open Finset
open scoped Classical Pointwise

private lemma sum_mem_iterate {B : Finset ℤ} (s : Multiset ℤ) (h : ∀ a ∈ s, a ∈ B) :
    s.sum ∈ s.card • B := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, succ_nsmul, add_comm a]
    exact add_mem_add (ih fun x hx => h x (Multiset.mem_cons_of_mem hx)) (h a (by simp))

/-- The finite counting part of the model. Multiplication by a single residue avoids
all small integer multiples of the target modulus simultaneously. -/
private lemma avoiding_dilate (W : Finset ℤ) {N p : ℕ} [Fact p.Prime]
    (hN : 4 * W.card < N) (hp : 4 * W.card < p)
    (hbig : ∀ w ∈ W, w.natAbs < p) :
    ∃ u : ZMod p, ∀ w ∈ W, w ≠ 0 → ∀ k : ℤ, k.natAbs ≤ p / N →
      u * (w : ZMod p) ≠ ((N : ℤ) * k : ℤ) := by
  classical
  let q := p / N
  let I := Finset.Icc (-(q : ℤ)) (q : ℤ)
  let bad := (W ×ˢ I).image (fun z : ℤ × ℤ => ((N : ZMod p) * z.2) / z.1)
  have hI : I.card = 2 * q + 1 := by simp [I, Int.card_Icc]; omega
  have hbad : bad.card ≤ W.card * (2 * q + 1) :=
    card_image_le.trans (by rw [card_product, hI])
  have hmul : 4 * W.card * q ≤ p :=
    (Nat.mul_le_mul_right q hN.le).trans (by simpa [q, Nat.mul_comm] using Nat.div_mul_le_self p N)
  have hlt : bad.card < (univ : Finset (ZMod p)).card := by
    rw [card_univ, ZMod.card]
    nlinarith
  obtain ⟨u, _, hu⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨u, fun w hw hw₀ k hk eq => hu ?_⟩
  have hw' : (w : ZMod p) ≠ 0 := fun h => hw₀ <| Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_zmod_eq_zero_iff_dvd w p).mp h) (by simpa using hbig w hw)
  have hk' : |k| ≤ (q : ℤ) := by simpa [q, Int.natCast_natAbs] using (Int.ofNat_le.mpr hk)
  refine mem_image.mpr ⟨(w, k), mem_product.mpr ⟨hw, mem_Icc.mpr (abs_le.mp hk')⟩, ?_⟩
  apply (div_eq_iff hw').2
  push_cast at eq
  exact eq.symm

/-- Select the most populated of at most `s` equal-width intervals of integer residues.
Every sum of `s` representatives in this fibre lies in one interval of width less than `p`. -/
private lemma model_fibre (B : Finset ℤ) {s p : ℕ} (hs : 0 < s) (hp : 0 < p)
    (v : ℤ → ℕ) (hv : ∀ x, v x < p) :
    ∃ S ⊆ B, B.card ≤ s * S.card ∧ ∀ a b : Multiset ℤ,
      (∀ x ∈ a, x ∈ S) → (∀ x ∈ b, x ∈ S) → a.card = s → b.card = s →
        ((a.map (fun x => (v x : ℤ))).sum - (b.map (fun x => (v x : ℤ))).sum).natAbs < p := by
  classical
  let r := (p - 1) / s
  let bin (x : ℤ) := v x / (r + 1)
  have hr : r * s ≤ p - 1 := Nat.div_mul_le_self _ _
  have htop : p - 1 < (r + 1) * s := by simpa [r, Nat.mul_comm] using Nat.lt_mul_div_succ (p - 1) hs
  have hbin (x) : bin x ∈ range s := by
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos r)).2
    rw [Nat.mul_comm]
    exact (show v x ≤ p - 1 by have := hv x; omega).trans_lt htop
  obtain ⟨k, _, hk⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := B) (t := range s) (f := bin) (b := (B.card : ℚ) / s)
    (fun x _ => hbin x) (nonempty_range_iff.mpr hs.ne') (by
      simp only [card_range, nsmul_eq_mul]
      field_simp; rfl)
  let S := B.filter fun x => bin x = k
  refine ⟨S, filter_subset _ _, ?_, ?_⟩
  · have H := (div_le_iff₀ (by positivity : (0 : ℚ) < s)).mp hk
    exact_mod_cast (by simpa [S, mul_comm] using H :
      (B.card : ℚ) ≤ (s : ℚ) * (S.card : ℚ))
  intro a b ha hb hca hcb
  let lo : ℤ := ↑(k * (r + 1))
  have hvS (x) (hx : x ∈ S) : lo ≤ (v x : ℤ) ∧ (v x : ℤ) ≤ lo + r := by
    have e : v x / (r + 1) = k := (mem_filter.mp hx).2
    have h₁ := Nat.div_mul_le_self (v x) (r + 1)
    have h₂ := Nat.lt_mul_div_succ (v x) (Nat.succ_pos r)
    rw [Nat.mul_comm (r + 1), e] at h₂
    rw [e] at h₁
    dsimp [lo]
    rw [Nat.add_mul, one_mul] at h₂
    constructor
    · exact_mod_cast h₁
    · exact_mod_cast (show v x ≤ k * (r + 1) + r by omega)
  have bounds (m : Multiset ℤ) (hm : ∀ x ∈ m, x ∈ S) (hc : m.card = s) :
      (s : ℤ) * lo ≤ (m.map (fun x => (v x : ℤ))).sum ∧
      (m.map (fun x => (v x : ℤ))).sum ≤ (s : ℤ) * (lo + r) := by
    constructor
    · simpa [hc, nsmul_eq_mul] using
        (Multiset.card_nsmul_le_sum (s := m.map fun x => (v x : ℤ)) (a := lo) (by
          intro z hz
          obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
          exact (hvS x (hm x hx)).1))
    · simpa [hc, nsmul_eq_mul] using
        (Multiset.sum_le_card_nsmul (m.map fun x => (v x : ℤ)) (lo + r) (by
          intro z hz
          obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
          exact (hvS x (hm x hx)).2))
  have hb₁ := bounds a ha hca
  have hb₂ := bounds b hb hcb
  have hr' : (s : ℤ) * r < p := by exact_mod_cast (show s * r < p by rw [Nat.mul_comm]; omega)
  rw [mul_add] at hb₁ hb₂
  omega

/-- An order-`s` Freiman model of at least a `1/s` fraction of `B` in a prime cyclic
group of order at most `8 |sB - sB|`. -/
theorem ruzsa_model (B : Finset ℤ) (hB : B.Nonempty) {s : ℕ} (hs : 0 < s) :
    ∃ (N : ℕ) (_ : N.Prime) (S : Finset ℤ) (f : ℤ → ZMod N),
      S ⊆ B ∧ B.card ≤ s * S.card ∧ N ≤ 8 * (s • B - s • B).card ∧
      IsAddFreimanIso s (S : Set ℤ) (↑(S.image f) : Set (ZMod N)) f := by
  classical
  let W := s • B - s • B
  have hW : W.Nonempty := hB.nsmul.sub hB.nsmul
  obtain ⟨N, hprime, hN, hN'⟩ := Nat.exists_prime_lt_and_le_two_mul (4 * W.card) (by
    have := hW.card_pos
    positivity)
  obtain ⟨p, hp, hprime'⟩ := Nat.exists_infinite_primes (4 * W.card + W.sup Int.natAbs + 1)
  let : Fact p.Prime := ⟨hprime'⟩
  have hp' : 0 < p := hprime'.pos
  obtain ⟨u, hu⟩ := avoiding_dilate W hN (show 4 * W.card < p by omega) (fun w hw => by
    have := le_sup (f := Int.natAbs) hw
    omega)
  let v (x : ℤ) := (u * (x : ZMod p)).val
  let g (x : ℤ) : ℤ := v x
  let f (x : ℤ) := (g x : ZMod N)
  obtain ⟨S, hSB, hSc, hwidth⟩ := model_fibre B hs hp' v (fun x => ZMod.val_lt _)
  have sum_p (m : Multiset ℤ) : ((m.map g).sum : ZMod p) = u * (m.sum : ZMod p) := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Int.cast_add, mul_add, ih]
      simp [g, v]
  have sum_N (m : Multiset ℤ) : (m.map f).sum = ((m.map g).sum : ZMod N) := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih => simp only [Multiset.map_cons, Multiset.sum_cons, Int.cast_add, ih, f]
  have rel (a b : Multiset ℤ) (ha : ∀ x ∈ a, x ∈ S) (hb : ∀ x ∈ b, x ∈ S)
      (hca : a.card = s) (hcb : b.card = s) : (a.map f).sum = (b.map f).sum ↔ a.sum = b.sum := by
    let w := a.sum - b.sum
    let z := (a.map g).sum - (b.map g).sum
    have hzw : (z : ZMod p) = u * (w : ZMod p) := by simp [z, w, sum_p, mul_sub]
    have hz : z.natAbs < p := hwidth a b ha hb hca hcb
    rw [sum_N, sum_N]
    constructor
    · intro he
      by_contra hn
      have hzero : (z : ZMod N) = 0 := by simp [z, he]
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z N).mp hzero
      have hkn : k.natAbs ≤ p / N := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        have hh := congrArg Int.natAbs hk
        simp only [Int.natAbs_mul, Int.natAbs_natCast] at hh
        nlinarith
      have hw : w ∈ W := sub_mem_sub (hca ▸ sum_mem_iterate a (fun x hx => hSB (ha x hx)))
        (hcb ▸ sum_mem_iterate b (fun x hx => hSB (hb x hx)))
      exact hu w hw (sub_ne_zero.mpr hn) k hkn (hzw.symm.trans (congrArg (fun t : ℤ => (t : ZMod p)) hk))
    · intro he
      have hpz : (z : ZMod p) = 0 := by simp [hzw, w, he]
      have hz₀ := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
        ((ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp hpz) (by simpa using hz)
      exact congrArg (fun t : ℤ => (t : ZMod N)) (sub_eq_zero.mp hz₀)
  refine ⟨N, hprime, S, f, hSB, hSc, by dsimp [W] at hN'; omega, ?_⟩
  refine ⟨⟨fun x hx => mem_image_of_mem _ hx, ?_, ?_⟩, fun {_ _} ha hb hs₁ hs₂ => rel _ _ ha hb hs₁ hs₂⟩
  · intro x hx y hy hxy
    have he := (rel (Multiset.replicate s x) (Multiset.replicate s y)
      (fun _ hz => (Multiset.mem_replicate.mp hz).2 ▸ hx)
      (fun _ hz => (Multiset.mem_replicate.mp hz).2 ▸ hy)
      (by simp) (by simp)).mp (by simp [hxy])
    simpa [nsmul_eq_mul, hs.ne'] using he
  · intro y hy
    exact mem_image.mp hy

/-- Plünnecke–Ruzsa in real-valued small-difference notation. -/
theorem iterated_difference_card (B : Finset ℤ) (hB : B.Nonempty) {D : ℝ}
    (hD : ((B - B).card : ℝ) ≤ D * B.card) (s : ℕ) :
    ((s • B - s • B).card : ℝ) ≤ D ^ (s + s) * B.card := by
  have hb : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have h := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hB B s s
  have h' : ((s • B - s • B).card : ℝ) ≤ (((B - B).card : ℝ) / B.card) ^ (s + s) * B.card := by
    simpa using (NNRat.cast_le (K := ℝ)).mpr h
  exact h'.trans (by gcongr; exact (div_le_iff₀ hb).mpr hD)

end Goldbach.Bogolyubov
