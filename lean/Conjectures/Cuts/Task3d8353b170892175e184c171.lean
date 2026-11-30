import Mathlib

namespace Conjectures.Cuts.Task3d8353b170892175e184c171_aux

/-- A prime `l ≥ 5` does not divide `6`. -/
lemma prime_ge_five_not_dvd_six {l : ℕ} (hl : Nat.Prime l) (h5 : 5 ≤ l) : ¬ l ∣ 6 := by
  intro h
  have h' : l ∣ 2 * 3 := by omega
  rcases hl.dvd_mul.1 h' with h2 | h3
  · have := Nat.le_of_dvd (by norm_num) h2
    omega
  · have := Nat.le_of_dvd (by norm_num) h3
    omega

/-- Two residues below `l` killing the same linear form `6x + c` agree. -/
lemma eq_of_dvd_linear {l c a b : ℕ} (hl : Nat.Prime l) (h5 : 5 ≤ l)
    (_ha : a < l) (hb : b < l) (hab : a ≤ b)
    (hda : l ∣ 6 * a + c) (hdb : l ∣ 6 * b + c) : a = b := by
  have hdvd : l ∣ (6 * b + c) - (6 * a + c) := Nat.dvd_sub hdb hda
  have heq : (6 * b + c) - (6 * a + c) = 6 * (b - a) := by omega
  rw [heq] at hdvd
  rcases hl.dvd_mul.1 hdvd with h6 | hsub
  · exact absurd h6 (prime_ge_five_not_dvd_six hl h5)
  · have hlt : b - a < l := by omega
    have hz : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hsub hlt
    omega

/-- Two residues below `l` killing the same reflected linear form agree. -/
lemma eq_of_dvd_reflected {l k c a b : ℕ} (hl : Nat.Prime l) (h5 : 5 ≤ l)
    (_ha : a < l) (hb : b < l) (hab : a ≤ b)
    (hda : l ∣ 6 * (k + l - a) + c) (hdb : l ∣ 6 * (k + l - b) + c) : a = b := by
  have hdvd : l ∣ (6 * (k + l - a) + c) - (6 * (k + l - b) + c) := Nat.dvd_sub hda hdb
  have heq : (6 * (k + l - a) + c) - (6 * (k + l - b) + c) = 6 * (b - a) := by omega
  rw [heq] at hdvd
  rcases hl.dvd_mul.1 hdvd with h6 | hsub
  · exact absurd h6 (prime_ge_five_not_dvd_six hl h5)
  · have hlt : b - a < l := by omega
    have hz : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hsub hlt
    omega

/-- At most one residue below `l` kills `6x + c`. -/
lemma card_filter_linear_le_one {l c : ℕ} (hl : Nat.Prime l) (h5 : 5 ≤ l) :
    ((Finset.range l).filter (fun x => l ∣ 6 * x + c)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_filter, Finset.mem_range] at ha hb
  rcases le_total a b with hab | hba
  · exact eq_of_dvd_linear hl h5 ha.1 hb.1 hab ha.2 hb.2
  · exact (eq_of_dvd_linear hl h5 hb.1 ha.1 hba hb.2 ha.2).symm

/-- At most one residue below `l` kills `6 * (k + l - x) + c`. -/
lemma card_filter_reflected_le_one {l k c : ℕ} (hl : Nat.Prime l) (h5 : 5 ≤ l) :
    ((Finset.range l).filter (fun x => l ∣ 6 * (k + l - x) + c)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_filter, Finset.mem_range] at ha hb
  rcases le_total a b with hab | hba
  · exact eq_of_dvd_reflected hl h5 ha.1 hb.1 hab ha.2 hb.2
  · exact (eq_of_dvd_reflected hl h5 hb.1 ha.1 hba hb.2 ha.2).symm

end Conjectures.Cuts.Task3d8353b170892175e184c171_aux

theorem Conjectures.Cuts.Task3d8353b170892175e184c171 :
    ∀ (x1 x2 : ℕ), Nat.Prime x1 → ∃ x4 ∈ Finset.range x1, ¬x1 ∣ ((6 : ℕ) * x4 + (5 : ℕ)) * ((6 : ℕ) * x4 + (7 : ℕ)) * ((6 : ℕ) * (x2 + x1 - x4) + (5 : ℕ)) * ((6 : ℕ) * (x2 + x1 - x4) + (7 : ℕ)) := by
  intro l x2 hl
  by_cases h5 : 5 ≤ l
  · set A := (Finset.range l).filter (fun x => l ∣ 6 * x + 5)
    set B := (Finset.range l).filter (fun x => l ∣ 6 * x + 7)
    set C := (Finset.range l).filter (fun x => l ∣ 6 * (x2 + l - x) + 5)
    set D := (Finset.range l).filter (fun x => l ∣ 6 * (x2 + l - x) + 7)
    have hA : A.card ≤ 1 :=
      Conjectures.Cuts.Task3d8353b170892175e184c171_aux.card_filter_linear_le_one hl h5
    have hB : B.card ≤ 1 :=
      Conjectures.Cuts.Task3d8353b170892175e184c171_aux.card_filter_linear_le_one hl h5
    have hC : C.card ≤ 1 :=
      Conjectures.Cuts.Task3d8353b170892175e184c171_aux.card_filter_reflected_le_one hl h5
    have hD : D.card ≤ 1 :=
      Conjectures.Cuts.Task3d8353b170892175e184c171_aux.card_filter_reflected_le_one hl h5
    have hS : (A ∪ B ∪ C ∪ D).card ≤ 4 := by
      have h1 := Finset.card_union_le (A ∪ B ∪ C) D
      have h2 := Finset.card_union_le (A ∪ B) C
      have h3 := Finset.card_union_le A B
      omega
    have hlt : (A ∪ B ∪ C ∪ D).card < (Finset.range l).card := by
      rw [Finset.card_range]
      omega
    have hex : ∃ x ∈ Finset.range l, x ∉ A ∪ B ∪ C ∪ D := by
      by_contra h
      have hsub : Finset.range l ⊆ A ∪ B ∪ C ∪ D := by
        intro x hx
        by_contra hxS
        exact h ⟨x, hx, hxS⟩
      have hcard := Finset.card_le_card hsub
      omega
    rcases hex with ⟨x4, hx4, hx4S⟩
    refine ⟨x4, hx4, ?_⟩
    intro hd
    rcases hl.dvd_mul.1 hd with h1 | h4
    · rcases hl.dvd_mul.1 h1 with h2 | h3
      · rcases hl.dvd_mul.1 h2 with ha | hb
        · exact hx4S (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hx4, ha⟩))))
        · exact hx4S (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hx4, hb⟩))))
      · exact hx4S (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hx4, h3⟩)))
    · exact hx4S (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx4, h4⟩))
  · have hl2 : 2 ≤ l := hl.two_le
    have hsmall : l = 2 ∨ l = 3 ∨ l = 4 := by omega
    rcases hsmall with hcase | hcase | hcase
    · subst hcase
      refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      intro hd
      have h2 : Nat.Prime 2 := by norm_num
      rcases h2.dvd_mul.1 hd with h1 | h4
      · rcases h2.dvd_mul.1 h1 with h2' | h3
        · rcases h2.dvd_mul.1 h2' with ha | hb
          · have : ¬ (2 : ℕ) ∣ 6 * 0 + 5 := by omega
            exact this ha
          · have : ¬ (2 : ℕ) ∣ 6 * 0 + 7 := by omega
            exact this hb
        · have : ¬ (2 : ℕ) ∣ 6 * (x2 + 2 - 0) + 5 := by omega
          exact this h3
      · have : ¬ (2 : ℕ) ∣ 6 * (x2 + 2 - 0) + 7 := by omega
        exact this h4
    · subst hcase
      refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      intro hd
      have h3p : Nat.Prime 3 := by norm_num
      rcases h3p.dvd_mul.1 hd with h1 | h4
      · rcases h3p.dvd_mul.1 h1 with h2' | h3
        · rcases h3p.dvd_mul.1 h2' with ha | hb
          · have : ¬ (3 : ℕ) ∣ 6 * 0 + 5 := by omega
            exact this ha
          · have : ¬ (3 : ℕ) ∣ 6 * 0 + 7 := by omega
            exact this hb
        · have : ¬ (3 : ℕ) ∣ 6 * (x2 + 3 - 0) + 5 := by omega
          exact this h3
      · have : ¬ (3 : ℕ) ∣ 6 * (x2 + 3 - 0) + 7 := by omega
        exact this h4
    · subst hcase
      exact absurd hl (by norm_num)
