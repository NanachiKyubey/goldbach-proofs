import Mathlib

/-!
Cut lemma for the no-three-in-line problem, route: prove-a-uniform-net-gain.

Statement: `n > 0` even, `S` a finite set of lattice points in the left half of the
square `[0,n) x [0,n)` (`p.1 < n / 2`, `p.2 < n`) which is an arc (no three distinct
points collinear) and such that no secant of `S` contains a reflected point
`R n c = (n - 1 - c.1, n - 1 - c.2)`, `c in S`.  Then `S ∪ R n '' S` stays inside the
square, is an arc, and has `2 * S.card` points.

Method (purely finite, no estimate).  The bound on the coordinates is inherited from
`S` and from `R n` (truncated subtraction gives `n - 1 - a < n` for `n > 0`).  The
reflection is affine over `ℤ`, so the `ℤ`-valued cross product `cr` is invariant under
simultaneous reflection of all three points and flips the pattern of reflected points
(`cr_flipA`, `cr_flipB`, `cr_refl`, `cr_refl₂`, all `ring` after casting), and `cr` is
cyclic and antisymmetric in its last two arguments (`cr_cyc`, `cr_swap`).  Hence each
of the eight membership patterns of a triple of `S ∪ R n '' S` reduces, after a
permutation, to one of the two hypotheses: three reflected points become three points
of `S`, and two reflected points with one point of `S` become a secant of `S` with a
reflected point of `S`.  The halves are disjoint because `p.1 < n / 2` and `n` even give
`(R n q).1 >= n / 2`, and `R n` is injective on `S`, so the union has `2 * S.card`
points.  Only Mathlib is used.
-/

namespace Conjectures.Cuts.Task3f7740b50f49b8aa73c1bee4_aux


def R (n : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (n - 1 - p.1, n - 1 - p.2)

def cr (p q r : ℕ × ℕ) : ℤ :=
  ((q.1 : ℤ) - (p.1 : ℤ)) * ((r.2 : ℤ) - (p.2 : ℤ)) -
  ((q.2 : ℤ) - (p.2 : ℤ)) * ((r.1 : ℤ) - (p.1 : ℤ))

def nc (p q r : ℕ × ℕ) : Prop :=
  ((q.1 : ℤ) - (p.1 : ℤ)) * ((r.2 : ℤ) - (p.2 : ℤ)) ≠
  ((q.2 : ℤ) - (p.2 : ℤ)) * ((r.1 : ℤ) - (p.1 : ℤ))

lemma nc_iff (p q r : ℕ × ℕ) : nc p q r ↔ cr p q r ≠ 0 := by
  unfold nc cr
  constructor
  · intro h heq
    exact h (by linarith)
  · intro h heq
    exact h (by linarith)

lemma cr_cyc (p q r : ℕ × ℕ) : cr p q r = cr q r p := by unfold cr; ring

lemma cr_swap (p q r : ℕ × ℕ) : cr p q r = -cr p r q := by unfold cr; ring

lemma R_cast (n : ℕ) (p : ℕ × ℕ) (h1 : p.1 < n) (h2 : p.2 < n) :
    ((R n p).1 : ℤ) = (n : ℤ) - 1 - (p.1 : ℤ) ∧
      ((R n p).2 : ℤ) = (n : ℤ) - 1 - (p.2 : ℤ) := by
  have e1 : p.1 ≤ n - 1 := by omega
  have e2 : p.2 ≤ n - 1 := by omega
  have hn : (1 : ℕ) ≤ n := by omega
  constructor
  · simp only [R]
    push_cast [Nat.cast_sub e1, Nat.cast_sub hn]
    ring
  · simp only [R]
    push_cast [Nat.cast_sub e2, Nat.cast_sub hn]
    ring

lemma cr_refl (n : ℕ) (p q r : ℕ × ℕ)
    (hp : p.1 < n ∧ p.2 < n) (hq : q.1 < n ∧ q.2 < n) (hr : r.1 < n ∧ r.2 < n) :
    cr (R n p) (R n q) (R n r) = cr p q r := by
  have e1 := R_cast n p hp.1 hp.2
  have e2 := R_cast n q hq.1 hq.2
  have e3 := R_cast n r hr.1 hr.2
  unfold cr
  rw [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
  ring

lemma cr_refl₂ (n : ℕ) (p q r : ℕ × ℕ)
    (hp : p.1 < n ∧ p.2 < n) (hq : q.1 < n ∧ q.2 < n) (hr : r.1 < n ∧ r.2 < n) :
    cr p (R n q) (R n r) = cr (R n p) q r := by
  have e1 := R_cast n p hp.1 hp.2
  have e2 := R_cast n q hq.1 hq.2
  have e3 := R_cast n r hr.1 hr.2
  unfold cr
  rw [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
  ring

lemma nc_cyc {p q r : ℕ × ℕ} (h : nc p q r) : nc q r p := by
  rw [nc_iff] at h ⊢
  rw [← cr_cyc]
  exact h

lemma nc_swap {p q r : ℕ × ℕ} (h : nc p q r) : nc p r q := by
  rw [nc_iff] at h ⊢
  have := cr_swap p q r
  intro h0
  apply h
  linarith

lemma nc_refl {n : ℕ} {p q r : ℕ × ℕ}
    (hp : p.1 < n ∧ p.2 < n) (hq : q.1 < n ∧ q.2 < n) (hr : r.1 < n ∧ r.2 < n)
    (h : nc p q r) : nc (R n p) (R n q) (R n r) := by
  rw [nc_iff] at h ⊢
  rw [cr_refl n p q r hp hq hr]
  exact h

lemma nc_refl₂ {n : ℕ} {p q r : ℕ × ℕ}
    (hp : p.1 < n ∧ p.2 < n) (hq : q.1 < n ∧ q.2 < n) (hr : r.1 < n ∧ r.2 < n)
    (h : nc (R n p) q r) : nc p (R n q) (R n r) := by
  rw [nc_iff] at h ⊢
  rw [cr_refl₂ n p q r hp hq hr]
  exact h

lemma cr_flipA (n : ℕ) (p q r : ℕ × ℕ)
    (hp : p.1 < n ∧ p.2 < n) (hq : q.1 < n ∧ q.2 < n) (hr : r.1 < n ∧ r.2 < n) :
    cr (R n p) (R n q) r = cr p q (R n r) := by
  have e1 := R_cast n p hp.1 hp.2
  have e2 := R_cast n q hq.1 hq.2
  have e3 := R_cast n r hr.1 hr.2
  unfold cr
  rw [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
  ring

lemma cr_flipB (n : ℕ) (p q r : ℕ × ℕ)
    (hp : p.1 < n ∧ p.2 < n) (hq : q.1 < n ∧ q.2 < n) (hr : r.1 < n ∧ r.2 < n) :
    cr (R n p) q (R n r) = cr p (R n q) r := by
  have e1 := R_cast n p hp.1 hp.2
  have e2 := R_cast n q hq.1 hq.2
  have e3 := R_cast n r hr.1 hr.2
  unfold cr
  rw [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
  ring

lemma nc_flipA {n : ℕ} {p q r : ℕ × ℕ}
    (hp : p.1 < n ∧ p.2 < n) (hq : q.1 < n ∧ q.2 < n) (hr : r.1 < n ∧ r.2 < n)
    (h : nc p q (R n r)) : nc (R n p) (R n q) r := by
  rw [nc_iff] at h ⊢
  rw [cr_flipA n p q r hp hq hr]
  exact h

lemma nc_flipB {n : ℕ} {p q r : ℕ × ℕ}
    (hp : p.1 < n ∧ p.2 < n) (hq : q.1 < n ∧ q.2 < n) (hr : r.1 < n ∧ r.2 < n)
    (h : nc p (R n q) r) : nc (R n p) q (R n r) := by
  rw [nc_iff] at h ⊢
  rw [cr_flipB n p q r hp hq hr]
  exact h

lemma R_lt {n : ℕ} (hn : 0 < n) (a : ℕ × ℕ) : (R n a).1 < n ∧ (R n a).2 < n := by
  unfold R
  omega

theorem main (n : ℕ) (S : Finset (ℕ × ℕ)) (hn : 0 < n) (heven : Even n)
    (hb : ∀ p ∈ S, p.1 < n / 2 ∧ p.2 < n)
    (harc : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → nc p q r)
    (hsec : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ c ∈ S, nc a b (R n c)) :
    (∀ p ∈ S ∪ S.image (R n), p.1 < n ∧ p.2 < n) ∧
      (∀ p ∈ S ∪ S.image (R n), ∀ q ∈ S ∪ S.image (R n), ∀ r ∈ S ∪ S.image (R n),
        p ≠ q → p ≠ r → q ≠ r → nc p q r) ∧
      (S ∪ S.image (R n)).card = 2 * S.card := by
  have hbb : ∀ p ∈ S, p.1 < n ∧ p.2 < n := by
    intro p hp
    have h := hb p hp
    exact ⟨by omega, h.2⟩
  have hRinj : ∀ a ∈ S, ∀ b ∈ S, R n a = R n b → a = b := by
    intro a ha b hb' h
    have ea := hbb a ha
    have eb := hbb b hb'
    unfold R at h
    have h1 : a.1 = b.1 := by
      have := congrArg Prod.fst h
      omega
    have h2 : a.2 = b.2 := by
      have := congrArg Prod.snd h
      omega
    exact Prod.ext h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hpS | hpI
    · exact hbb p hpS
    · rcases Finset.mem_image.mp hpI with ⟨a, haS, ha⟩
      subst ha
      exact R_lt hn a
  · have hmem : ∀ x, x ∈ S ∪ S.image (R n) → x ∈ S ∨ ∃ a ∈ S, R n a = x := by
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact Or.inl h
      · rcases Finset.mem_image.mp h with ⟨a, haS, ha⟩
        exact Or.inr ⟨a, haS, ha⟩
    intro p hp q hq r hr hpq hpr hqr
    rcases hmem p hp with hpS | ⟨a, haS, ha⟩
    · rcases hmem q hq with hqS | ⟨b, hbS, hb⟩
      · rcases hmem r hr with hrS | ⟨c, hcS, hc⟩
        · exact harc p hpS q hqS r hrS hpq hpr hqr
        · subst hc
          exact hsec p hpS q hqS hpq c hcS
      · rcases hmem r hr with hrS | ⟨c, hcS, hc⟩
        · subst hb
          exact nc_swap (hsec p hpS r hrS hpr b hbS)
        · subst hb; subst hc
          exact nc_refl₂ (hbb p hpS) (hbb b hbS) (hbb c hcS)
            (nc_cyc (nc_cyc (hsec b hbS c hcS (fun h => hqr (by rw [h])) p hpS)))
    · rcases hmem q hq with hqS | ⟨b, hbS, hb⟩
      · rcases hmem r hr with hrS | ⟨c, hcS, hc⟩
        · subst ha
          exact nc_cyc (nc_cyc (hsec q hqS r hrS hqr a haS))
        · subst ha; subst hc
          exact nc_flipB (hbb a haS) (hbb q hqS) (hbb c hcS)
            (nc_swap (hsec a haS c hcS (fun h => hpr (by rw [h])) q hqS))
      · rcases hmem r hr with hrS | ⟨c, hcS, hc⟩
        · subst ha; subst hb
          exact nc_flipA (hbb a haS) (hbb b hbS) (hbb r hrS)
            (hsec a haS b hbS (fun h => hpq (by rw [h])) r hrS)
        · subst ha; subst hb; subst hc
          exact nc_refl (hbb a haS) (hbb b hbS) (hbb c hcS)
            (harc a haS b hbS c hcS
              (fun h => hpq (by rw [h])) (fun h => hpr (by rw [h]))
              (fun h => hqr (by rw [h])))
  · obtain ⟨k, hk⟩ := heven
    have hk2 : n / 2 = k := by omega
    have hdisj : Disjoint S (S.image (R n)) := by
      rw [Finset.disjoint_left]
      intro a haS haI
      rcases Finset.mem_image.mp haI with ⟨b, hbS, hab⟩
      have ha1 := (hb a haS).1
      have hb1 := (hb b hbS).1
      have he : a.1 = n - 1 - b.1 := by
        have h2 := congrArg Prod.fst hab
        simpa [R] using h2.symm
      omega
    have hcard : (S.image (R n)).card = S.card :=
      Finset.card_image_of_injOn (fun a haS b hbS h => hRinj a haS b hbS h)
    rw [Finset.card_union_of_disjoint hdisj, hcard]
    omega


end Conjectures.Cuts.Task3f7740b50f49b8aa73c1bee4_aux

theorem Conjectures.Cuts.Task3f7740b50f49b8aa73c1bee4 :
  have x1 : ℕ → ℕ × ℕ → ℕ × ℕ := fun (x1 : ℕ) (x2 : ℕ × ℕ) => (x1 - (1 : ℕ) - x2.1, x1 - (1 : ℕ) - x2.2); have x2 : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → Prop := fun (x2 x3 x4 : ℕ × ℕ) => ((↑x3.1 : ℤ) - (↑x2.1 : ℤ)) * ((↑x4.2 : ℤ) - (↑x2.2 : ℤ)) ≠ ((↑x3.2 : ℤ) - (↑x2.2 : ℤ)) * ((↑x4.1 : ℤ) - (↑x2.1 : ℤ)); have x3 : Finset (ℕ × ℕ) → Prop := fun (x3 : Finset (ℕ × ℕ)) => ∀ x4 ∈ x3, ∀ x6 ∈ x3, ∀ x8 ∈ x3, x4 ≠ x6 → x4 ≠ x8 → x6 ≠ x8 → x2 x4 x6 x8; ∀ (x4 : ℕ) (x5 : Finset (ℕ × ℕ)),   (0 : ℕ) < x4 →     Even x4 →       (∀ x8 ∈ x5, x8.1 < x4 / (2 : ℕ) ∧ x8.2 < x4) →         x3 x5 →           (∀ x10 ∈ x5, ∀ x12 ∈ x5, x10 ≠ x12 → ∀ x15 ∈ x5, x2 x10 x12 (x1 x4 x15)) →             have x11 : Finset (ℕ × ℕ) := x5 ∪ Finset.image (x1 x4) x5;             (∀ x12 ∈ x11, x12.1 < x4 ∧ x12.2 < x4) ∧ x3 x11 ∧ x11.card = (2 : ℕ) * x5.card :=
  Conjectures.Cuts.Task3f7740b50f49b8aa73c1bee4_aux.main
