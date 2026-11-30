import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push

namespace Conjectures.Cuts.Task60b4802d623182d7be4c85ec_aux

private def ltP (a b : ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2

private def col (a b c : ℕ × ℕ) : Prop :=
  ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) =
    ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ))

private theorem ltP_trichotomy (a b : ℕ × ℕ) (h : a ≠ b) : ltP a b ∨ ltP b a := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  simp only [ltP, ne_eq, Prod.mk.injEq] at *
  omega

private theorem col_swap12 (a b c : ℕ × ℕ) (h : col a b c) : col b a c := by
  unfold col at *
  linear_combination -h

private theorem col_swap23 (a b c : ℕ × ℕ) (h : col a b c) : col a c b := by
  unfold col at *
  linear_combination -h

private theorem exists_ordered_col (a b c : ℕ × ℕ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hc : col a b c) :
    ∃ u v w, (u = a ∨ u = b ∨ u = c) ∧ (v = a ∨ v = b ∨ v = c) ∧
      (w = a ∨ w = b ∨ w = c) ∧ ltP u v ∧ ltP v w ∧ col u v w := by
  rcases ltP_trichotomy a b hab with hab' | hba' <;>
    rcases ltP_trichotomy a c hac with hac' | hca' <;>
    rcases ltP_trichotomy b c hbc with hbc' | hcb'
  · exact ⟨a, b, c, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hab', hbc', hc⟩
  · exact ⟨a, c, b, Or.inl rfl, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), hac', hcb',
      col_swap23 a b c hc⟩
  · simp only [ltP] at hab' hca' hbc'
    omega
  · exact ⟨c, a, b, Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl), hca', hab',
      col_swap12 a c b (col_swap23 a b c hc)⟩
  · exact ⟨b, a, c, Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr rfl), hba', hac',
      col_swap12 a b c hc⟩
  · simp only [ltP] at hba' hac' hcb'
    omega
  · exact ⟨b, c, a, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl, hbc', hca',
      col_swap23 b a c (col_swap12 a b c hc)⟩
  · exact ⟨c, b, a, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), Or.inl rfl, hcb', hba',
      col_swap12 b c a (col_swap23 b a c (col_swap12 a b c hc))⟩

private noncomputable def triples (A : Finset (ℕ × ℕ)) :
    Finset (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) :=
  by
    classical
    exact {z ∈ (A ×ˢ A) ×ˢ A |
      (z.1.1.1 < z.1.2.1 ∨ z.1.1.1 = z.1.2.1 ∧ z.1.1.2 < z.1.2.2) ∧
      (z.1.2.1 < z.2.1 ∨ z.1.2.1 = z.2.1 ∧ z.1.2.2 < z.2.2) ∧
      ((↑z.1.2.1 : ℤ) - (↑z.1.1.1 : ℤ)) * ((↑z.2.2 : ℤ) - (↑z.1.1.2 : ℤ)) =
        ((↑z.1.2.2 : ℤ) - (↑z.1.1.2 : ℤ)) * ((↑z.2.1 : ℤ) - (↑z.1.1.1 : ℤ))}

private theorem delete_collinear (U : Finset (ℕ × ℕ)) :
    ∃ S ⊆ U,
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → ¬ col a b c) ∧
      U.card ≤ S.card + (triples U).card := by
  classical
  suffices hmain : ∀ n (A : Finset (ℕ × ℕ)), A.card = n →
      ∃ S ⊆ A,
        (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → ¬ col a b c) ∧
        A.card ≤ S.card + (triples A).card from hmain U.card U rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hn
    by_cases hntl : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → a ≠ c → b ≠ c → ¬ col a b c
    · exact ⟨A, Finset.Subset.refl A, hntl, by omega⟩
    · push Not at hntl
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hcol⟩ := hntl
      obtain ⟨u, v, w, hu, hv, hw, huv, hvw, huvw⟩ := exists_ordered_col a b c hab hac hbc hcol
      have memA (p : ℕ × ℕ) (hp : p = a ∨ p = b ∨ p = c) : p ∈ A := by
        rcases hp with rfl | rfl | rfl <;> assumption
      let A' := A.erase w
      have herase : A'.card + 1 = A.card := Finset.card_erase_add_one (memA w hw)
      have hsub : triples A' ⊆ triples A := by
        intro z hz
        simp only [triples, Finset.mem_filter, Finset.mem_product] at hz ⊢
        exact ⟨⟨⟨Finset.mem_of_mem_erase hz.1.1.1, Finset.mem_of_mem_erase hz.1.1.2⟩,
          Finset.mem_of_mem_erase hz.1.2⟩, hz.2⟩
      have hmem : ((u, v), w) ∈ triples A := by
        simp only [triples, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨⟨memA u hu, memA v hv⟩, memA w hw⟩, huv, hvw, huvw⟩
      have hnotmem : ((u, v), w) ∉ triples A' := by
        intro h
        simp only [triples, Finset.mem_filter, Finset.mem_product] at h
        exact (Finset.notMem_erase w A) h.1.2
      have hlt : (triples A').card < (triples A).card :=
        Finset.card_lt_card ⟨hsub, fun hrev => hnotmem (hrev hmem)⟩
      obtain ⟨S, hS, hfree, hcard⟩ := ih A'.card (by omega) A' rfl
      exact ⟨S, Finset.Subset.trans hS (Finset.erase_subset w A), hfree, by omega⟩

private theorem sum_powerset_subset_weight {α : Type*} [DecidableEq α]
    (T : Finset α) (p : ℝ) :
    ∀ A : Finset α, A ⊆ T →
      ∑ U ∈ T.powerset.filter (fun U => A ⊆ U),
        p ^ U.card * (1 - p) ^ (T.card - U.card) = p ^ A.card := by
  induction T using Finset.induction_on with
  | empty =>
    intro A hA
    have hAe : A = ∅ := Finset.subset_empty.mp hA
    subst hAe
    simp
  | @insert a s ha ih =>
    intro A hA
    have hdisj : Disjoint (s.powerset.filter (fun U => A ⊆ U))
        ((s.powerset.image (insert a)).filter (fun U => A ⊆ U)) := by
      refine Finset.disjoint_left.mpr ?_
      intro U hU1 hU2
      rw [Finset.mem_filter, Finset.mem_powerset] at hU1
      rw [Finset.mem_filter, Finset.mem_image] at hU2
      rcases hU2.1 with ⟨V, _, rfl⟩
      exact ha (hU1.1 (Finset.mem_insert_self a V))
    have hsplit : (insert a s).powerset.filter (fun U => A ⊆ U) =
        s.powerset.filter (fun U => A ⊆ U) ∪
          (s.powerset.image (insert a)).filter (fun U => A ⊆ U) := by
      rw [Finset.powerset_insert, Finset.filter_union]
    rw [hsplit, Finset.sum_union hdisj]
    have hcard_ins : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
    by_cases haA : a ∈ A
    · have hleft_empty : s.powerset.filter (fun U => A ⊆ U) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro U hU hAU
        exact ha ((Finset.mem_powerset.mp hU) (hAU haA))
      rw [hleft_empty, Finset.sum_empty, zero_add]
      let A' := A.erase a
      have hA's : A' ⊆ s := by
        intro x hx
        have hxa : x ≠ a := Finset.ne_of_mem_erase hx
        have hxA : x ∈ A := Finset.mem_of_mem_erase hx
        exact (Finset.mem_insert.mp (hA hxA)).resolve_left hxa
      have hright_eq : (s.powerset.image (insert a)).filter (fun U => A ⊆ U) =
          (s.powerset.filter (fun U => A' ⊆ U)).image (insert a) := by
        ext V
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
        constructor
        · rintro ⟨⟨U, hUs, rfl⟩, hAU⟩
          refine ⟨U, ⟨hUs, ?_⟩, rfl⟩
          intro x hx
          have hxa : x ≠ a := Finset.ne_of_mem_erase hx
          exact (Finset.mem_insert.mp (hAU (Finset.mem_of_mem_erase hx))).resolve_left hxa
        · rintro ⟨U, ⟨hUs, hA'U⟩, rfl⟩
          refine ⟨⟨U, hUs, rfl⟩, ?_⟩
          intro x hx
          by_cases hxa : x = a
          · subst hxa; exact Finset.mem_insert_self x U
          · exact Finset.mem_insert_of_mem (hA'U (Finset.mem_erase.mpr ⟨hxa, hx⟩))
      rw [hright_eq, Finset.sum_image]
      · have hterm : ∀ U ∈ s.powerset.filter (fun U => A' ⊆ U),
            p ^ (insert a U).card * (1 - p) ^ ((insert a s).card - (insert a U).card) =
              p * (p ^ U.card * (1 - p) ^ (s.card - U.card)) := by
          intro U hU
          have hUs : U ⊆ s := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
          have haU : a ∉ U := fun h => ha (hUs h)
          rw [Finset.card_insert_of_notMem haU, hcard_ins, Nat.add_sub_add_right, pow_succ]
          ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih A' hA's]
        have hcardA : A'.card + 1 = A.card := Finset.card_erase_add_one haA
        rw [← hcardA, pow_succ]
        ring
      · intro U1 hU1 U2 hU2 heq
        have h1 : a ∉ U1 := fun h => ha (Finset.mem_powerset.mp (Finset.mem_filter.mp hU1).1 h)
        have h2 : a ∉ U2 := fun h => ha (Finset.mem_powerset.mp (Finset.mem_filter.mp hU2).1 h)
        have := congrArg (fun S => S.erase a) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · have hAs : A ⊆ s := by
        intro x hx
        have hxa : x ≠ a := fun h => haA (h ▸ hx)
        exact (Finset.mem_insert.mp (hA hx)).resolve_left hxa
      have hleft_term : ∀ U ∈ s.powerset.filter (fun U => A ⊆ U),
          p ^ U.card * (1 - p) ^ ((insert a s).card - U.card) =
            (1 - p) * (p ^ U.card * (1 - p) ^ (s.card - U.card)) := by
        intro U hU
        have hUs : U ⊆ s := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
        have hle : U.card ≤ s.card := Finset.card_le_card hUs
        rw [hcard_ins, Nat.sub_add_comm hle, pow_succ]
        ring
      have hright_eq : (s.powerset.image (insert a)).filter (fun U => A ⊆ U) =
          (s.powerset.filter (fun U => A ⊆ U)).image (insert a) := by
        ext V
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
        constructor
        · rintro ⟨⟨U, hUs, rfl⟩, hAU⟩
          refine ⟨U, ⟨hUs, ?_⟩, rfl⟩
          intro x hx
          have hxa : x ≠ a := fun h => haA (h ▸ hx)
          exact (Finset.mem_insert.mp (hAU hx)).resolve_left hxa
        · rintro ⟨U, ⟨hUs, hAU⟩, rfl⟩
          exact ⟨⟨U, hUs, rfl⟩, Finset.Subset.trans hAU (Finset.subset_insert a U)⟩
      rw [Finset.sum_congr rfl hleft_term, ← Finset.mul_sum, ih A hAs]
      rw [hright_eq, Finset.sum_image]
      · have hright_term : ∀ U ∈ s.powerset.filter (fun U => A ⊆ U),
            p ^ (insert a U).card * (1 - p) ^ ((insert a s).card - (insert a U).card) =
              p * (p ^ U.card * (1 - p) ^ (s.card - U.card)) := by
          intro U hU
          have hUs : U ⊆ s := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
          have haU : a ∉ U := fun h => ha (hUs h)
          rw [Finset.card_insert_of_notMem haU, hcard_ins, Nat.add_sub_add_right, pow_succ]
          ring
        rw [Finset.sum_congr rfl hright_term, ← Finset.mul_sum, ih A hAs]
        ring
      · intro U1 hU1 U2 hU2 heq
        have h1 : a ∉ U1 := fun h => ha (Finset.mem_powerset.mp (Finset.mem_filter.mp hU1).1 h)
        have h2 : a ∉ U2 := fun h => ha (Finset.mem_powerset.mp (Finset.mem_filter.mp hU2).1 h)
        have := congrArg (fun S => S.erase a) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this

end Conjectures.Cuts.Task60b4802d623182d7be4c85ec_aux

open Conjectures.Cuts.Task60b4802d623182d7be4c85ec_aux in
theorem Conjectures.Cuts.Task60b4802d623182d7be4c85ec :
    ∀ (x1 : ℕ) (x2 : Finset (ℕ × ℕ)) (x3 : ℝ),
      (∀ x4 ∈ x2, x4.1 < x1 ∧ x4.2 < x1) →
      (0 : ℝ) ≤ x3 →
      x3 ≤ (1 : ℝ) →
      ∃ x7 ⊆ x2,
        (∀ x8 ∈ x7, ∀ x10 ∈ x7, ∀ x12 ∈ x7, x8 ≠ x10 → x8 ≠ x12 → x10 ≠ x12 →
          ((↑x10.1 : ℤ) - (↑x8.1 : ℤ)) * ((↑x12.2 : ℤ) - (↑x8.2 : ℤ)) ≠
            ((↑x10.2 : ℤ) - (↑x8.2 : ℤ)) * ((↑x12.1 : ℤ) - (↑x8.1 : ℤ))) ∧
        x3 * (↑x2.card : ℝ) -
            x3 ^ (3 : ℕ) *
              (↑{x8 ∈ (x2 ×ˢ x2) ×ˢ x2 |
                (x8.1.1.1 < x8.1.2.1 ∨ x8.1.1.1 = x8.1.2.1 ∧ x8.1.1.2 < x8.1.2.2) ∧
                (x8.1.2.1 < x8.2.1 ∨ x8.1.2.1 = x8.2.1 ∧ x8.1.2.2 < x8.2.2) ∧
                ((↑x8.1.2.1 : ℤ) - (↑x8.1.1.1 : ℤ)) * ((↑x8.2.2 : ℤ) - (↑x8.1.1.2 : ℤ)) =
                  ((↑x8.1.2.2 : ℤ) - (↑x8.1.1.2 : ℤ)) * ((↑x8.2.1 : ℤ) - (↑x8.1.1.1 : ℤ))}.card : ℝ) ≤
          (↑x7.card : ℝ) := by
  classical
  intro _ T p _ hp0 hp1
  let w : Finset (ℕ × ℕ) → ℝ := fun U => p ^ U.card * (1 - p) ^ (T.card - U.card)
  have hw_nonneg : ∀ U, 0 ≤ w U := by
    intro U
    exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
  have hsum_one : ∑ U ∈ T.powerset, w U = 1 := by
    have h0 := sum_powerset_subset_weight T p ∅ (Finset.empty_subset T)
    simpa [w] using h0
  have hsum_card : ∑ U ∈ T.powerset, w U * (U.card : ℝ) = p * (T.card : ℝ) := by
    have hrewrite : ∀ U ∈ T.powerset,
        w U * (U.card : ℝ) = ∑ a ∈ T, if ({a} : Finset (ℕ × ℕ)) ⊆ U then w U else 0 := by
      intro U hU
      have hUT : U ⊆ T := Finset.mem_powerset.mp hU
      have hfilt : T.filter (fun a => ({a} : Finset (ℕ × ℕ)) ⊆ U) = U := by
        ext a
        simp only [Finset.mem_filter, Finset.singleton_subset_iff]
        exact ⟨fun h => h.2, fun h => ⟨hUT h, h⟩⟩
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
    have hinner : ∀ a ∈ T,
        (∑ U ∈ T.powerset, if ({a} : Finset (ℕ × ℕ)) ⊆ U then w U else 0) = p := by
      intro a ha
      rw [← Finset.sum_filter]
      have h1 := sum_powerset_subset_weight T p {a} (Finset.singleton_subset_iff.mpr ha)
      simpa [w] using h1
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsum_triples :
      ∑ U ∈ T.powerset, w U * ((triples U).card : ℝ) = p ^ (3 : ℕ) * ((triples T).card : ℝ) := by
    have hrewrite : ∀ U ∈ T.powerset,
        w U * ((triples U).card : ℝ) =
          ∑ z ∈ triples T,
            if ({z.1.1, z.1.2, z.2} : Finset (ℕ × ℕ)) ⊆ U then w U else 0 := by
      intro U hU
      have hUT : U ⊆ T := Finset.mem_powerset.mp hU
      have hfilt : (triples T).filter
          (fun z => ({z.1.1, z.1.2, z.2} : Finset (ℕ × ℕ)) ⊆ U) = triples U := by
        ext z
        simp only [triples, Finset.mem_filter, Finset.mem_product,
          Finset.insert_subset_iff, Finset.singleton_subset_iff]
        constructor
        · rintro ⟨⟨_, hp⟩, h1, h2, h3⟩
          exact ⟨⟨⟨h1, h2⟩, h3⟩, hp⟩
        · rintro ⟨⟨⟨h1, h2⟩, h3⟩, hp⟩
          exact ⟨⟨⟨⟨hUT h1, hUT h2⟩, hUT h3⟩, hp⟩, h1, h2, h3⟩
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
    have hinner : ∀ z ∈ triples T,
        (∑ U ∈ T.powerset,
          if ({z.1.1, z.1.2, z.2} : Finset (ℕ × ℕ)) ⊆ U then w U else 0) = p ^ (3 : ℕ) := by
      intro z hz
      rw [← Finset.sum_filter]
      simp only [triples, Finset.mem_filter, Finset.mem_product] at hz
      have hsub : ({z.1.1, z.1.2, z.2} : Finset (ℕ × ℕ)) ⊆ T := by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨hz.1.1.1, hz.1.1.2, hz.1.2⟩
      have hne12 : z.1.1 ≠ z.1.2 := by
        intro heq
        rcases hz.2.1 with h1 | ⟨_, h2⟩ <;> rw [heq] at * <;> omega
      have hne23 : z.1.2 ≠ z.2 := by
        intro heq
        rcases hz.2.2.1 with h1 | ⟨_, h2⟩ <;> rw [heq] at * <;> omega
      have hne13 : z.1.1 ≠ z.2 := by
        intro heq
        rcases hz.2.1 with h1 | ⟨h1, h2⟩ <;>
          rcases hz.2.2.1 with h3 | ⟨h3, h4⟩ <;>
          rw [heq] at * <;> omega
      have hcard3 : ({z.1.1, z.1.2, z.2} : Finset (ℕ × ℕ)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simpa using hne23
        · simp [hne12, hne13]
      have h3 := sum_powerset_subset_weight T p {z.1.1, z.1.2, z.2} hsub
      rw [hcard3] at h3
      exact h3
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]
  let target : ℝ := p * (T.card : ℝ) - p ^ (3 : ℕ) * ((triples T).card : ℝ)
  have hexistsU : ∃ U ∈ T.powerset, target ≤ (U.card : ℝ) - ((triples U).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum_zero :
        ∑ U ∈ T.powerset, w U * (target - ((U.card : ℝ) - ((triples U).card : ℝ))) = 0 := by
      have hexp : ∀ U ∈ T.powerset,
          w U * (target - ((U.card : ℝ) - ((triples U).card : ℝ))) =
            target * w U - w U * (U.card : ℝ) + w U * ((triples U).card : ℝ) := by
        intro U _
        ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hsum_one, hsum_card, hsum_triples]
      dsimp only [target]
      ring
    have hterm_nonneg : ∀ U ∈ T.powerset,
        0 ≤ w U * (target - ((U.card : ℝ) - ((triples U).card : ℝ))) := by
      intro U hU
      exact mul_nonneg (hw_nonneg U) (by linarith [hall U hU])
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero
    have hw_zero : ∀ U ∈ T.powerset, w U = 0 := by
      intro U hU
      have hmul := hterm_zero U hU
      have hpos : target - ((U.card : ℝ) - ((triples U).card : ℝ)) ≠ 0 := by
        linarith [hall U hU]
      exact (mul_eq_zero.mp hmul).resolve_right hpos
    have h01 : (0 : ℝ) = 1 := by
      rw [← hsum_one, Finset.sum_eq_zero hw_zero]
    linarith
  obtain ⟨U, hU, hUbound⟩ := hexistsU
  have hUT : U ⊆ T := Finset.mem_powerset.mp hU
  obtain ⟨S, hSU, hSfree, hScard⟩ := delete_collinear U
  refine ⟨S, Finset.Subset.trans hSU hUT, hSfree, ?_⟩
  have hScardR : (U.card : ℝ) ≤ (S.card : ℝ) + ((triples U).card : ℝ) := by
    exact_mod_cast hScard
  have htriples_eq :
      {x8 ∈ (T ×ˢ T) ×ˢ T |
        (x8.1.1.1 < x8.1.2.1 ∨ x8.1.1.1 = x8.1.2.1 ∧ x8.1.1.2 < x8.1.2.2) ∧
        (x8.1.2.1 < x8.2.1 ∨ x8.1.2.1 = x8.2.1 ∧ x8.1.2.2 < x8.2.2) ∧
        ((↑x8.1.2.1 : ℤ) - (↑x8.1.1.1 : ℤ)) * ((↑x8.2.2 : ℤ) - (↑x8.1.1.2 : ℤ)) =
          ((↑x8.1.2.2 : ℤ) - (↑x8.1.1.2 : ℤ)) * ((↑x8.2.1 : ℤ) - (↑x8.1.1.1 : ℤ))}.card =
        (triples T).card := by
    congr 1
  rw [htriples_eq]
  dsimp only [target] at hUbound
  linarith
