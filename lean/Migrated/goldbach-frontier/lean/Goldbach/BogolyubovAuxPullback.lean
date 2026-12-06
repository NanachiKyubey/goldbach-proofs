import Mathlib

/-! Lifting a symmetric progression through a Freiman model of order six. -/

namespace Goldbach.Bogolyubov
open Finset
open scoped Classical Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private structure Rep (A : Finset G) where
  a : A
  b : A
  c : A
  d : A

private def Rep.value {A : Finset G} {H : Type*} [AddCommGroup H] (r : Rep A) (f : G → H) : H :=
  (f r.a + f r.b) - (f r.c + f r.d)

private lemma exists_rep {A : Finset G} {x : G} (hx : x ∈ (A + A) - (A + A)) :
    ∃ r : Rep A, r.value id = x := by
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_sub.mp hx
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hu
  obtain ⟨c, hc, d, hd, rfl⟩ := mem_add.mp hv
  exact ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩, rfl⟩

omit [DecidableEq G] in
private lemma Rep.add_rel {A : Finset G} {S : Finset ℤ} {f : G → ℤ}
    (hf : IsAddFreimanIso 6 (A : Set G) (S : Set ℤ) f) (r t v : Rep A)
    (he : r.value id + t.value id = v.value id) : r.value f + t.value f = v.value f := by
  let l : Multiset G := {r.a.val, r.b.val, t.a.val, t.b.val, v.c.val, v.d.val}
  let m : Multiset G := {r.c.val, r.d.val, t.c.val, t.d.val, v.a.val, v.b.val}
  have hl : ∀ ⦃x⦄, x ∈ l → x ∈ (A : Set G) := by
    simp [l, or_imp, forall_and]
  have hm : ∀ ⦃x⦄, x ∈ m → x ∈ (A : Set G) := by
    simp [m, or_imp, forall_and]
  have e := (hf.map_sum_eq_map_sum (s := l) (t := m) hl hm (by simp [l]) (by simp [m])).2 (by
    simp [l, m, Rep.value] at he ⊢
    linear_combination (norm := abel) he)
  simp [l, m, Rep.value] at e ⊢
  linear_combination (norm := abel) e

omit [DecidableEq G] in
private lemma Rep.ne_zero {A : Finset G} {S : Finset ℤ} {f : G → ℤ}
    (hf : IsAddFreimanIso 6 (A : Set G) (S : Set ℤ) f) (r : Rep A)
    (h : r.value id ≠ 0) : r.value f ≠ 0 := by
  intro he
  have h₂ : IsAddFreimanIso 2 (A : Set G) (S : Set ℤ) f := hf.mono (hmn := by decide)
  have e := (h₂.map_sum_eq_map_sum (s := {r.a.val, r.b.val}) (t := {r.c.val, r.d.val})
    (by simp [or_imp, forall_and]) (by simp [or_imp, forall_and]) (by simp) (by simp)).1
    (by simpa [Rep.value] using sub_eq_zero.mp he)
  exact h (sub_eq_zero.mpr (by simpa using e))

/-- For a triple of represented elements `x+y=z`, preserving this relation uses
six summands on each side. Thus order six suffices even when the interval includes zero. -/
theorem pullback_progression {A : Finset G} {S : Finset ℤ} {f : G → ℤ}
    (hf : IsAddFreimanIso 6 (A : Set G) (S : Set ℤ) f) {d : G} {L : ℕ}
    (hd : L = 0 ∨ d ≠ 0) (h : ∀ j : ℤ, |j| ≤ (L : ℤ) → j • d ∈ (A + A) - (A + A)) :
    ∃ e : ℤ, (L = 0 ∨ e ≠ 0) ∧
      ∀ j : ℤ, |j| ≤ (L : ℤ) → j * e ∈ (S + S) - (S + S) := by
  classical
  let U := (A + A) - (A + A)
  have hu (x : U) := exists_rep x.property
  let rep (x : U) := (hu x).choose
  let g (x : U) := (rep x).value f
  have hg (x : U) : (rep x).value id = x.val := (hu x).choose_spec
  have hmem (x : U) : g x ∈ (S + S) - (S + S) := by
    apply sub_mem_sub <;> apply add_mem_add <;> apply hf.bijOn.mapsTo <;> exact Subtype.property _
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

end Goldbach.Bogolyubov
