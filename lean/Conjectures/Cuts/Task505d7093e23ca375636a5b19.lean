import Mathlib

private def gapWitness (h a b : ℕ) (swap : Bool) : Σ _ : ℕ, ℕ × ℕ :=
  ⟨h, if swap then (b, a) else (a, b)⟩

-- An ordered pair represents a shared endpoint. A sorted triple gives the
-- first three vertices of a four-point configuration and has four orientations.
private def recoverWitness :
    (ℕ × ℕ) ⊕ ((Bool × Bool) × (ℕ × ℕ × ℕ)) → Σ _ : ℕ, ℕ × ℕ
  | .inl (p, q) => ⟨max p q - min p q, (p, q)⟩
  | .inr ((swap, longGap), (a, b, c)) =>
      if longGap then gapWitness (c - a) a b swap else gapWitness (b - a) a c swap

private lemma castOffDiag (B : Finset ℕ) :
    (B.offDiag.card : ℝ) = (B.card : ℝ) * ((B.card : ℝ) - 1) := by
  rw [Finset.offDiag_card]
  rcases Nat.eq_zero_or_pos B.card with hb | hb
  · simp [hb]
  · rw [Nat.cast_sub (Nat.le_mul_of_pos_right _ hb), Nat.cast_mul]
    ring

theorem Conjectures.Cuts.Task505d7093e23ca375636a5b19 :
    (∀ (x1 : ℕ) (x2 : Finset ℕ),   have x3 : Finset (ℕ × ℕ × ℕ) := {x3 ∈ x2 ×ˢ x2 ×ˢ x2 | x3.1 < x3.2.1 ∧ x3.2.1 < x3.2.2 ∧ x3.2.2 + (x3.2.1 - x3.1) ∈ x2};   have x4 : ℕ → ℝ := fun (x4 : ℕ) => ↑{x5 ∈ x2 | x5 + x4 ∈ x2}.card;   ∑ x5 ∈ Finset.Icc (1 : ℕ) x1, x4 x5 * (x4 x5 - (1 : ℝ)) ≤ ↑x2.card ^ (2 : ℕ) + (4 : ℝ) * ↑x3.card) := by
  intro m A Q r
  let H := Finset.Icc 1 m
  let B := fun h : ℕ => {p ∈ A | p + h ∈ A}
  let S := H.sigma (fun h => (B h).offDiag)
  let flags := (Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool)
  let codes := (A ×ˢ A).disjSum (flags ×ˢ Q)
  have ordered (h p q : ℕ) (swap : Bool) (hh : 0 < h) (hpq : p < q)
      (hp : p ∈ A) (hp' : p + h ∈ A) (hq : q ∈ A) (hq' : q + h ∈ A) :
      gapWitness h p q swap ∈ codes.image recoverWitness := by
    rcases lt_trichotomy (p + h) q with hlt | heq | hgt
    · have hquad : (p, p + h, q) ∈ Q := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, Finset.mem_product.mpr ⟨hp', hq⟩⟩,
          (show p < p + h by omega), hlt, by simpa using hq'⟩
      apply Finset.mem_image.mpr
      refine ⟨Sum.inr ((swap, false), (p, p + h, q)), ?_, ?_⟩
      · simpa [codes, flags] using hquad
      · simp [recoverWitness]
    · subst q
      apply Finset.mem_image.mpr
      cases swap
      · refine ⟨Sum.inl (p, p + h), ?_, ?_⟩
        · simp [codes, hp, hp']
        · simp [recoverWitness, gapWitness]
      · refine ⟨Sum.inl (p + h, p), ?_, ?_⟩
        · simp [codes, hp, hp']
        · simp [recoverWitness, gapWitness]
    · have hlast : p + h + (q - p) = q + h := by omega
      have hquad : (p, q, p + h) ∈ Q := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, Finset.mem_product.mpr ⟨hq, hp'⟩⟩,
          hpq, hgt, hlast ▸ hq'⟩
      apply Finset.mem_image.mpr
      refine ⟨Sum.inr ((swap, true), (p, q, p + h)), ?_, ?_⟩
      · simpa [codes, flags] using hquad
      · simp [recoverWitness]
  have cover : S ⊆ codes.image recoverWitness := by
    rintro ⟨h, p, q⟩ ht
    obtain ⟨hh, hpair⟩ := Finset.mem_sigma.mp ht
    have hpos := (Finset.mem_Icc.mp hh).1
    obtain ⟨hpB, hqB, hne⟩ := Finset.mem_offDiag.mp hpair
    obtain ⟨hp, hp'⟩ := Finset.mem_filter.mp hpB
    obtain ⟨hq, hq'⟩ := Finset.mem_filter.mp hqB
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ordered h p q false hpos hlt hp hp' hq hq'
    · exact ordered h q p true hpos hgt hq hq' hp hp'
  have hbound : S.card ≤ A.card ^ 2 + 4 * Q.card := calc
    S.card ≤ (codes.image recoverWitness).card := Finset.card_le_card cover
    _ ≤ codes.card := Finset.card_image_le
    _ = A.card ^ 2 + 4 * Q.card := by
      simp [codes, flags, Finset.card_product, pow_two]
  have hreal : (S.card : ℝ) ≤ (A.card : ℝ) ^ 2 + 4 * (Q.card : ℝ) := by
    exact_mod_cast hbound
  simpa only [S, H, B, Finset.card_sigma, Nat.cast_sum, castOffDiag, r] using hreal
