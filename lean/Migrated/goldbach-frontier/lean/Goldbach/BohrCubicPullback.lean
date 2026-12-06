import Goldbach.BogolyubovAuxModel
import Goldbach.BogolyubovAuxPullback

/-! The order-nine prime cyclic model and the lift from its sixfold difference set. -/

namespace Goldbach.BohrCubic
open Finset
open scoped Classical Pointwise

/-- The order-nine prime cyclic model, including the density estimate from
Plünnecke–Ruzsa. -/
theorem order_nine_model (B : Finset ℤ) (hB : B.Nonempty) {D : ℝ}
    (hdiff : ((B-B).card : ℝ) ≤ D * B.card) :
    ∃ (N : ℕ) (_ : N.Prime) (S : Finset ℤ) (f : ℤ → ZMod N),
      S ⊆ B ∧ B.card ≤ 9 * S.card ∧ N ≤ 8 * ((9 : ℕ) • B - (9 : ℕ) • B).card ∧
      IsAddFreimanIso 9 (S : Set ℤ) (↑(S.image f) : Set (ZMod N)) f ∧
      (N : ℝ) ≤ 72 * D ^ (18 : ℕ) * (S.image f).card := by
  obtain ⟨N, hN, S, f, hSB, hBS, hNS, hf⟩ := Bogolyubov.ruzsa_model B hB (s := 9) (by decide)
  refine ⟨N, hN, S, f, hSB, hBS, hNS, hf, ?_⟩
  rw [card_image_iff.mpr hf.bijOn.injOn]
  have hg := Bogolyubov.iterated_difference_card B hB hdiff 9
  have h₁ : (N : ℝ) ≤ 8 * (((9 : ℕ) • B - (9 : ℕ) • B).card : ℝ) := by exact_mod_cast hNS
  have h₂ : (B.card : ℝ) ≤ 9 * S.card := by exact_mod_cast hBS
  calc
    _ ≤ 8 * (D ^ (18 : ℕ) * B.card) := h₁.trans (mul_le_mul_of_nonneg_left hg (by norm_num))
    _ ≤ 8 * (D ^ (18 : ℕ) * (9 * S.card)) := by gcongr
    _ = _ := by ring

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private structure Triple (A : Finset G) where
  a : A
  b : A
  c : A

private def Triple.terms {A : Finset G} (u : Triple A) : Multiset G := {u.a.val, u.b.val, u.c.val}

private def Triple.total {A : Finset G} {H : Type*} [AddCommGroup H] (u : Triple A) (f : G → H) : H :=
  f u.a + f u.b + f u.c

private def Rep (A : Finset G) := Triple A × Triple A

private def Rep.value {A : Finset G} {H : Type*} [AddCommGroup H] (r : Rep A) (f : G → H) : H :=
  r.1.total f - r.2.total f

private lemma triple_rep {A : Finset G} {x : G} (hx : x ∈ A+A+A) :
    ∃ u : Triple A, u.total id = x := by
  obtain ⟨y, hy, c, hc, rfl⟩ := mem_add.mp hx
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hy
  exact ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩, rfl⟩

private lemma exists_rep {A : Finset G} {x : G} (hx : x ∈ (A+A+A)-(A+A+A)) :
    ∃ r : Rep A, r.value id = x := by
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_sub.mp hx
  obtain ⟨u, rfl⟩ := triple_rep hy
  obtain ⟨v, rfl⟩ := triple_rep hz
  exact ⟨(u, v), rfl⟩

omit [DecidableEq G] in
private lemma Rep.add_rel {A : Finset G} {S : Finset ℤ} {f : G → ℤ}
    (hf : IsAddFreimanIso 9 (A : Set G) (S : Set ℤ) f) (r t v : Rep A)
    (he : r.value id + t.value id = v.value id) : r.value f + t.value f = v.value f := by
  let l := r.1.terms + t.1.terms + v.2.terms
  let m := r.2.terms + t.2.terms + v.1.terms
  have hl : ∀ ⦃x⦄, x ∈ l → x ∈ (A : Set G) := by simp [l, Triple.terms, or_imp, forall_and]
  have hm : ∀ ⦃x⦄, x ∈ m → x ∈ (A : Set G) := by simp [m, Triple.terms, or_imp, forall_and]
  have e := (hf.map_sum_eq_map_sum (s := l) (t := m) hl hm
    (by simp [l, Triple.terms]) (by simp [m, Triple.terms])).2 (by
      simp [l, m, Triple.terms, Rep.value, Triple.total] at he ⊢
      linear_combination (norm := abel) he)
  simp [l, m, Triple.terms, Rep.value, Triple.total] at e ⊢
  linear_combination (norm := abel) e

omit [DecidableEq G] in
private lemma Rep.ne_zero {A : Finset G} {S : Finset ℤ} {f : G → ℤ}
    (hf : IsAddFreimanIso 9 (A : Set G) (S : Set ℤ) f) (r : Rep A)
    (h : r.value id ≠ 0) : r.value f ≠ 0 := by
  intro he
  have hf₃ : IsAddFreimanIso 3 (A : Set G) (S : Set ℤ) f := hf.mono (hmn := by decide)
  have e := (hf₃.map_sum_eq_map_sum (s := r.1.terms) (t := r.2.terms)
    (by simp [Triple.terms, or_imp, forall_and]) (by simp [Triple.terms, or_imp, forall_and])
    (by simp [Triple.terms]) (by simp [Triple.terms])).1 (by
      simpa [Triple.terms, Triple.total, Rep.value, add_assoc] using sub_eq_zero.mp he)
  exact h (sub_eq_zero.mpr (by simpa [Triple.terms, Triple.total, add_assoc] using e))

/-- Order nine preserves `x+y=z` between represented differences of three-term sums.
It therefore preserves all successive multiples in a symmetric progression. -/
theorem pullback_nine {A : Finset G} {S : Finset ℤ} {f : G → ℤ}
    (hf : IsAddFreimanIso 9 (A : Set G) (S : Set ℤ) f) {d : G} {L : ℕ}
    (hd : L = 0 ∨ d ≠ 0) (h : ∀ j : ℤ, |j| ≤ (L : ℤ) → j • d ∈ (A+A+A)-(A+A+A)) :
    ∃ e : ℤ, (L = 0 ∨ e ≠ 0) ∧
      ∀ j : ℤ, |j| ≤ (L : ℤ) → j * e ∈ (S+S+S)-(S+S+S) := by
  classical
  let U := (A+A+A)-(A+A+A)
  have hu (x : U) := exists_rep x.property
  let rep (x : U) := (hu x).choose
  let g (x : U) := (rep x).value f
  have hg (x : U) : (rep x).value id = x.val := (hu x).choose_spec
  have hmem (x : U) : g x ∈ (S+S+S)-(S+S+S) := by
    have htr (u : Triple A) : u.total f ∈ S+S+S :=
      add_mem_add (add_mem_add (hf.bijOn.mapsTo u.a.property) (hf.bijOn.mapsTo u.b.property))
        (hf.bijOn.mapsTo u.c.property)
    exact sub_mem_sub (htr (rep x).1) (htr (rep x).2)
  have hadd (x y z : U) (he : x.val + y.val = z.val) : g x + g y = g z :=
    Rep.add_rel hf _ _ _ (by simpa only [hg] using he)
  have hzero : (0 : G) ∈ U := by simpa only [zero_zsmul] using h 0 (by simp)
  let z : U := ⟨0, hzero⟩
  have gz : g z = 0 := by have := hadd z z z (zero_add _); omega
  by_cases hL : L = 0
  · exact ⟨0, Or.inl hL, fun _ _ => by simpa [gz] using hmem z⟩
  have h1 : d ∈ U := by simpa using h 1 (by simp; omega)
  let u : U := ⟨d, h1⟩
  have hp (n : ℕ) (hn : n ≤ L) : ∃ x : U, x.val = n • d ∧ g x = (n : ℤ) * g u := by
    induction n with
    | zero => exact ⟨z, by simp [z], by simpa using gz⟩
    | succ n ih =>
      obtain ⟨x, hx, hxe⟩ := ih (by omega)
      have hy : (n + 1) • d ∈ U := by
        simpa only [natCast_zsmul] using h (↑(n + 1 : ℕ)) (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast hn)
      let y : U := ⟨(n + 1) • d, hy⟩
      refine ⟨y, rfl, ?_⟩
      have hh := hadd x u y (by simp [hx, u, y, succ_nsmul])
      rw [← hh, hxe]
      push_cast
      ring
  refine ⟨g u, Or.inr (Rep.ne_zero hf _ (by rw [hg]; exact hd.resolve_left hL)), ?_⟩
  intro j hj
  have hab : j.natAbs ≤ L := by exact_mod_cast (show (j.natAbs : ℤ) ≤ L by simpa using hj)
  obtain ⟨x, hx, hxe⟩ := hp j.natAbs hab
  by_cases hj₀ : 0 ≤ j
  · have hh : (j.natAbs : ℤ) = j := by omega
    simpa [hxe, hh] using hmem x
  let y : U := ⟨j • d, h j hj⟩
  have hh : (j.natAbs : ℤ) = -j := by omega
  have he := hadd x y z (by rw [hx, ← natCast_zsmul, hh]; simp [y, z])
  have he' : g y = j * g u := by rw [hxe, hh, gz, neg_mul] at he; omega
  simpa [he'] using hmem y

end Goldbach.BohrCubic
