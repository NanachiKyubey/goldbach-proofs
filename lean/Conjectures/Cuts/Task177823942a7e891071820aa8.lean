import Mathlib

namespace Conjectures.Cuts.Task177823942a7e891071820aa8_aux

open Polynomial

/-! ### eventual injectivity of an integer polynomial on the naturals -/

noncomputable def toR (P : Polynomial ℤ) : Polynomial ℝ := P.map (Int.castRingHom ℝ)

lemma eval_toR (P : Polynomial ℤ) (n : ℤ) : (toR P).eval (n : ℝ) = ((P.eval n : ℤ) : ℝ) := by
  simp [toR, Polynomial.eval_map, Int.castRingHom]

lemma eval_toR_nat (P : Polynomial ℤ) (n : ℕ) :
    (toR P).eval (n : ℝ) = ((P.eval (n : ℤ) : ℤ) : ℝ) := by
  have h := eval_toR P (n : ℤ)
  rwa [Int.cast_natCast] at h

lemma natDegree_toR (P : Polynomial ℤ) : (toR P).natDegree = P.natDegree :=
  Polynomial.natDegree_map_eq_of_injective Int.cast_injective P

lemma eventually_pos_eval (R : Polynomial ℝ) (hd : 0 < R.natDegree) (hlc : 0 < R.leadingCoeff) :
    ∃ M : ℝ, ∀ x : ℝ, M ≤ x → 0 < R.eval x := by
  have hR0 : R ≠ 0 := by
    rintro rfl
    simp at hd
  have hdeg : 0 < R.degree := by
    rw [degree_eq_natDegree hR0]
    exact_mod_cast hd
  have h := (R.tendsto_atTop_of_leadingCoeff_nonneg hdeg hlc.le).eventually_gt_atTop 0
  rw [Filter.eventually_atTop] at h
  exact h

lemma strictMonoOn_eval (R : Polynomial ℝ) (hd : 2 ≤ R.natDegree) (hlc : 0 < R.leadingCoeff) :
    ∃ M : ℝ, StrictMonoOn (fun x => R.eval x) (Set.Ici M) := by
  have hd' : 0 < R.natDegree := by omega
  have hDlc : 0 < (R.derivative).leadingCoeff := by
    rw [leadingCoeff_derivative]
    exact mul_pos hlc (Nat.cast_pos.mpr hd')
  have hDdeg : 0 < (R.derivative).natDegree := by
    rw [natDegree_derivative]
    omega
  obtain ⟨M, hM⟩ := eventually_pos_eval R.derivative hDdeg hDlc
  refine ⟨M, strictMonoOn_of_deriv_pos (convex_Ici M) R.continuous.continuousOn ?_⟩
  intro x hx
  rw [interior_Ici] at hx
  have hderiv : deriv (fun x : ℝ => R.eval x) x = R.derivative.eval x := (R.hasDerivAt x).deriv
  rw [hderiv]
  exact hM x (le_of_lt hx)

lemma exists_inj (P : Polynomial ℤ) (hd : 2 ≤ P.natDegree) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ u v : ℕ, M ≤ u → M ≤ v → P.eval (u : ℤ) = P.eval (v : ℤ) → u = v := by
  have hRdeg : 2 ≤ (toR P).natDegree := by rw [natDegree_toR]; exact hd
  have key : ∀ (s : ℝ) (S : Polynomial ℝ), (s = 1 ∨ s = -1) →
      (∀ n : ℕ, S.eval (n : ℝ) = s * ((P.eval (n : ℤ) : ℤ) : ℝ)) →
      2 ≤ S.natDegree → 0 < S.leadingCoeff →
      ∃ M : ℕ, 1 ≤ M ∧ ∀ u v : ℕ, M ≤ u → M ≤ v → P.eval (u : ℤ) = P.eval (v : ℤ) → u = v := by
    intro s S hs hS hdeg hlc
    obtain ⟨M₀, hM₀⟩ := strictMonoOn_eval S hdeg hlc
    refine ⟨max 1 ⌈M₀⌉₊, le_max_left _ _, ?_⟩
    intro u v hu hv heq
    have hu' : M₀ ≤ (u : ℝ) := by
      have h1 : (⌈M₀⌉₊ : ℝ) ≤ (u : ℝ) := by
        exact_mod_cast le_trans (le_max_right 1 ⌈M₀⌉₊) hu
      linarith [Nat.le_ceil M₀]
    have hv' : M₀ ≤ (v : ℝ) := by
      have h1 : (⌈M₀⌉₊ : ℝ) ≤ (v : ℝ) := by
        exact_mod_cast le_trans (le_max_right 1 ⌈M₀⌉₊) hv
      linarith [Nat.le_ceil M₀]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : S.eval (u : ℝ) < S.eval (v : ℝ) := hM₀ hu' hv' (by exact_mod_cast hlt)
      rw [hS, hS] at h1
      have h2 : s * ((P.eval (u : ℤ) : ℤ) : ℝ) < s * ((P.eval (v : ℤ) : ℤ) : ℝ) := h1
      rcases hs with rfl | rfl
      · rw [heq] at h2
        exact lt_irrefl _ h2
      · have h3 : ((P.eval (v : ℤ) : ℤ) : ℝ) < ((P.eval (u : ℤ) : ℤ) : ℝ) := by linarith
        rw [heq] at h3
        exact lt_irrefl _ h3
    · have h1 : S.eval (v : ℝ) < S.eval (u : ℝ) := hM₀ hv' hu' (by exact_mod_cast hgt)
      rw [hS, hS] at h1
      have h2 : s * ((P.eval (v : ℤ) : ℤ) : ℝ) < s * ((P.eval (u : ℤ) : ℤ) : ℝ) := h1
      rcases hs with rfl | rfl
      · rw [heq] at h2
        exact lt_irrefl _ h2
      · have h3 : ((P.eval (u : ℤ) : ℤ) : ℝ) < ((P.eval (v : ℤ) : ℤ) : ℝ) := by linarith
        rw [heq] at h3
        exact lt_irrefl _ h3
  by_cases h : 0 < (toR P).leadingCoeff
  · exact key 1 (toR P) (Or.inl rfl) (fun n => by rw [eval_toR_nat]; ring) hRdeg h
  · refine key (-1) (-(toR P)) (Or.inr rfl) (fun n => by rw [eval_neg, eval_toR_nat]; ring)
      (by rw [natDegree_neg]; exact hRdeg) ?_
    have hne : (toR P).leadingCoeff ≠ 0 := by
      apply leadingCoeff_ne_zero.mpr
      intro h0
      rw [h0] at hRdeg
      simp at hRdeg
    rw [leadingCoeff_neg]
    have : (toR P).leadingCoeff < 0 := lt_of_le_of_ne (le_of_not_gt h) hne
    linarith

/-! ### polynomial fibres over the naturals -/

lemma card_filter_eval_le (P : Polynomial ℤ) (hd : 1 ≤ P.natDegree) (A : Finset ℕ) (c : ℤ) :
    (A.filter (fun n : ℕ => P.eval (n : ℤ) = c)).card ≤ P.natDegree := by
  set Q := P - C c with hQdef
  have hQ : Q.natDegree = P.natDegree := by
    rw [hQdef, natDegree_sub_eq_left_of_natDegree_lt]
    rw [natDegree_C]
    omega
  have hQ0 : Q ≠ 0 := by
    intro h0
    rw [h0] at hQ
    simp at hQ
    omega
  calc (A.filter (fun n : ℕ => P.eval (n : ℤ) = c)).card
      ≤ Q.roots.toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun n : ℕ => (n : ℤ)) ?_ ?_
        · intro n hn
          have hn' : P.eval (n : ℤ) = c := (Finset.mem_filter.mp hn).2
          have hmem : ((n : ℤ)) ∈ Q.roots.toFinset := by
            rw [Multiset.mem_toFinset, mem_roots hQ0, IsRoot.def]
            simp [hQdef, hn']
          exact hmem
        · intro a _ b _ hab
          exact Int.ofNat.inj hab
    _ ≤ Multiset.card Q.roots := Multiset.toFinset_card_le Q.roots
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ = P.natDegree := hQ

lemma card_le_mul_of_fiber {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) (n : ℕ)
    (h : ∀ b, (s.filter (fun a => f a = b)).card ≤ n) :
    s.card ≤ (s.image f).card * n := by
  have h1 : s.card = ∑ b ∈ s.image f, (s.filter (fun a => f a = b)).card :=
    Finset.card_eq_sum_card_image f s
  rw [h1]
  calc ∑ b ∈ s.image f, (s.filter (fun a => f a = b)).card
      ≤ ∑ _b ∈ s.image f, n := Finset.sum_le_sum (fun b _ => h b)
    _ = (s.image f).card * n := by simp [Finset.sum_const]

/-! ### the collision pairs -/

def coll (P : Polynomial ℤ) (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ P.eval (p.1 : ℤ) = P.eval (p.2 : ℤ))

lemma card_coll_le (P : Polynomial ℤ) (hd : 1 ≤ P.natDegree) (M : ℕ)
    (hM : ∀ u v : ℕ, M ≤ u → M ≤ v → P.eval (u : ℤ) = P.eval (v : ℤ) → u = v)
    (A : Finset ℕ) : (coll P A).card ≤ 2 * M * P.natDegree := by
  classical
  have hsub : coll P A ⊆
      (coll P A).filter (fun p => p.1 < M) ∪ (coll P A).filter (fun p => p.2 < M) := by
    intro p hp
    by_cases h1 : p.1 < M
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1⟩)
    · by_cases h2 : p.2 < M
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h2⟩)
      · exfalso
        have hp' := (Finset.mem_filter.mp hp).2
        have := hM p.1 p.2 (Nat.le_of_not_lt h1) (Nat.le_of_not_lt h2) hp'.2
        exact hp'.1 this
  have hcard : (coll P A).card ≤
      ((coll P A).filter (fun p => p.1 < M)).card +
        ((coll P A).filter (fun p => p.2 < M)).card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have h1 : ((coll P A).filter (fun p => p.1 < M)).card ≤ M * P.natDegree := by
    have hfiber : ∀ b : ℕ,
        (((coll P A).filter (fun p => p.1 < M)).filter (fun p => p.1 = b)).card ≤ P.natDegree := by
      intro b
      refine le_trans (Finset.card_le_card_of_injOn
        (t := A.filter (fun n : ℕ => P.eval (n : ℤ) = P.eval (b : ℤ)))
        (fun p : ℕ × ℕ => p.2) ?_ ?_) ?_
      · intro p hp
        have hp1 : p.1 = b := (Finset.mem_filter.mp hp).2
        have hp2 := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
        have hp3 := Finset.mem_filter.mp hp2.1
        have hA : p.1 ∈ A ∧ p.2 ∈ A := Finset.mem_product.mp hp3.1
        refine Finset.mem_filter.mpr ⟨hA.2, ?_⟩
        change P.eval (p.2 : ℤ) = P.eval (b : ℤ)
        rw [← hp1]
        exact hp3.2.2.symm
      · intro p hp q hq hpq
        have hp1 : p.1 = b := (Finset.mem_filter.mp hp).2
        have hq1 : q.1 = b := (Finset.mem_filter.mp hq).2
        exact Prod.ext (hp1.trans hq1.symm) hpq
      · exact card_filter_eval_le P hd A _
    refine le_trans (card_le_mul_of_fiber _ Prod.fst P.natDegree hfiber) ?_
    have himg : ((coll P A).filter (fun p => p.1 < M)).image Prod.fst ⊆ Finset.range M := by
      intro b hb
      rw [Finset.mem_image] at hb
      obtain ⟨p, hp, rfl⟩ := hb
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    exact Nat.mul_le_mul_right P.natDegree
      (le_trans (Finset.card_le_card himg) (Finset.card_range M).le)
  have h2 : ((coll P A).filter (fun p => p.2 < M)).card ≤ M * P.natDegree := by
    have hfiber : ∀ b : ℕ,
        (((coll P A).filter (fun p => p.2 < M)).filter (fun p => p.2 = b)).card ≤ P.natDegree := by
      intro b
      refine le_trans (Finset.card_le_card_of_injOn
        (t := A.filter (fun n : ℕ => P.eval (n : ℤ) = P.eval (b : ℤ)))
        (fun p : ℕ × ℕ => p.1) ?_ ?_) ?_
      · intro p hp
        have hp1 : p.2 = b := (Finset.mem_filter.mp hp).2
        have hp2 := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
        have hp3 := Finset.mem_filter.mp hp2.1
        have hA : p.1 ∈ A ∧ p.2 ∈ A := Finset.mem_product.mp hp3.1
        refine Finset.mem_filter.mpr ⟨hA.1, ?_⟩
        change P.eval (p.1 : ℤ) = P.eval (b : ℤ)
        rw [← hp1]
        exact hp3.2.2
      · intro p hp q hq hpq
        have hp1 : p.2 = b := (Finset.mem_filter.mp hp).2
        have hq1 : q.2 = b := (Finset.mem_filter.mp hq).2
        exact Prod.ext hpq (hp1.trans hq1.symm)
      · exact card_filter_eval_le P hd A _
    refine le_trans (card_le_mul_of_fiber _ Prod.snd P.natDegree hfiber) ?_
    have himg : ((coll P A).filter (fun p => p.2 < M)).image Prod.snd ⊆ Finset.range M := by
      intro b hb
      rw [Finset.mem_image] at hb
      obtain ⟨p, hp, rfl⟩ := hb
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    exact Nat.mul_le_mul_right P.natDegree
      (le_trans (Finset.card_le_card himg) (Finset.card_range M).le)
  calc (coll P A).card
      ≤ ((coll P A).filter (fun p => p.1 < M)).card +
          ((coll P A).filter (fun p => p.2 < M)).card := hcard
    _ ≤ M * P.natDegree + M * P.natDegree := Nat.add_le_add h1 h2
    _ = 2 * M * P.natDegree := by ring

/-! ### small facts about `Fin 3` -/

lemma sum_three (f : Fin 3 → ℤ) (i : Fin 3) : (∑ j : Fin 3, f j) = f i + f (i + 1) + f (i + 2) := by
  fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

lemma cover_three (i k : Fin 3) : k = i ∨ k = i + 1 ∨ k = i + 2 := by
  revert i k
  decide

/-! ### the main counting bound -/

def pairSet (P : Polynomial ℤ) (A : Finset ℕ) : Finset ((Fin 3 → ℕ) × (Fin 3 → ℕ)) :=
  ((Fintype.piFinset fun _ : Fin 3 => A).product (Fintype.piFinset fun _ : Fin 3 => A)).filter
    (fun z => (∑ j : Fin 3, P.eval (z.1 j : ℤ)) = (∑ j : Fin 3, P.eval (z.2 j : ℤ)) ∧
      (∀ q : Fin 3 × Fin 3, z.1 q.1 ≠ z.2 q.2) ∧
      Function.Injective z.1 ∧ Function.Injective z.2 ∧
      ∃ i : Fin 3, P.eval (z.1 i : ℤ) = P.eval (z.2 i : ℤ))

lemma main_bound (P : Polynomial ℤ) (hd : 1 ≤ P.natDegree) (M : ℕ)
    (hM : ∀ u v : ℕ, M ≤ u → M ≤ v → P.eval (u : ℤ) = P.eval (v : ℤ) → u = v)
    (A : Finset ℕ) : (pairSet P A).card ≤ 6 * M * P.natDegree ^ 2 * A.card ^ 3 := by
  classical
  set T0 : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ : Fin 3 => A
  set C := coll P A
  set S := pairSet P A
  let idx : ((Fin 3 → ℕ) × (Fin 3 → ℕ)) → Fin 3 := fun z =>
    if h : ∃ i : Fin 3, P.eval (z.1 i : ℤ) = P.eval (z.2 i : ℤ) then Classical.choose h else 0
  have hidx : ∀ z ∈ S, P.eval (z.1 (idx z) : ℤ) = P.eval (z.2 (idx z) : ℤ) := by
    intro z hz
    have hex : ∃ i : Fin 3, P.eval (z.1 i : ℤ) = P.eval (z.2 i : ℤ) :=
      (Finset.mem_filter.mp hz).2.2.2.2.2
    have hidxz : idx z = Classical.choose hex := by simp [idx, hex]
    rw [hidxz]
    exact Classical.choose_spec hex
  set U := (Finset.univ : Finset (Fin 3)) ×ˢ (C ×ˢ (A ×ˢ (A ×ˢ A)))
  let g : ((Fin 3 → ℕ) × (Fin 3 → ℕ)) → (Fin 3 × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ)))) :=
    fun z => (idx z, ((z.1 (idx z), z.2 (idx z)),
      (z.1 (idx z + 1), (z.1 (idx z + 2), z.2 (idx z + 1)))))
  have hgU : ∀ z ∈ S, g z ∈ U := by
    intro z hz
    have hz' := Finset.mem_filter.mp hz
    have hTT : z.1 ∈ T0 ∧ z.2 ∈ T0 := Finset.mem_product.mp hz'.1
    have h1 : ∀ j : Fin 3, z.1 j ∈ A := Fintype.mem_piFinset.mp hTT.1
    have h2 : ∀ j : Fin 3, z.2 j ∈ A := Fintype.mem_piFinset.mp hTT.2
    have hdisj : ∀ q : Fin 3 × Fin 3, z.1 q.1 ≠ z.2 q.2 := hz'.2.2.1
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨h1 _, Finset.mem_product.mpr ⟨h1 _, h2 _⟩⟩⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1 _, h2 _⟩, ⟨?_, hidx z hz⟩⟩
    exact hdisj (idx z, idx z)
  have hfib : ∀ t ∈ U, (S.filter (fun z => g z = t)).card ≤ P.natDegree := by
    intro t ht
    set c := P.eval (t.2.2.1 : ℤ) + P.eval (t.2.2.2.1 : ℤ) - P.eval (t.2.2.2.2 : ℤ)
    refine le_trans (Finset.card_le_card_of_injOn
      (t := A.filter (fun n : ℕ => P.eval (n : ℤ) = c))
      (fun z : (Fin 3 → ℕ) × (Fin 3 → ℕ) => z.2 (t.1 + 2)) ?_ ?_) (card_filter_eval_le P hd A c)
    · intro z hz
      have hgz : g z = t := (Finset.mem_filter.mp hz).2
      have hzS := (Finset.mem_filter.mp hz).1
      have hTT : z.1 ∈ T0 ∧ z.2 ∈ T0 := Finset.mem_product.mp (Finset.mem_filter.mp hzS).1
      have h2 : ∀ j : Fin 3, z.2 j ∈ A := Fintype.mem_piFinset.mp hTT.2
      have hi : idx z = t.1 := congrArg Prod.fst hgz
      have ha1 : z.1 (idx z + 1) = t.2.2.1 := congrArg (fun t => t.2.2.1) hgz
      have ha2 : z.1 (idx z + 2) = t.2.2.2.1 := congrArg (fun t => t.2.2.2.1) hgz
      have hb1 : z.2 (idx z + 1) = t.2.2.2.2 := congrArg (fun t => t.2.2.2.2) hgz
      have hsum := (Finset.mem_filter.mp hzS).2.1
      have hs1 := sum_three (fun j : Fin 3 => P.eval (z.1 j : ℤ)) (idx z)
      have hs2 := sum_three (fun j : Fin 3 => P.eval (z.2 j : ℤ)) (idx z)
      rw [hs1, hs2] at hsum
      have hpid : P.eval (z.1 (idx z) : ℤ) = P.eval (z.2 (idx z) : ℤ) := hidx z hzS
      have hkey : P.eval (z.2 (idx z + 2) : ℤ) =
          P.eval (z.1 (idx z + 1) : ℤ) + P.eval (z.1 (idx z + 2) : ℤ) -
            P.eval (z.2 (idx z + 1) : ℤ) := by linarith
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [← hi]
        exact h2 _
      · rw [← hi, hkey, ha1, ha2, hb1]
    · intro z hz z' hz' hzz
      have hgz : g z = t := (Finset.mem_filter.mp hz).2
      have hgz' : g z' = t := (Finset.mem_filter.mp hz').2
      have hi : idx z = t.1 := congrArg Prod.fst hgz
      have hi' : idx z' = t.1 := congrArg Prod.fst hgz'
      have hiz : idx z = idx z' := hi.trans hi'.symm
      have e0 : ((z.1 (idx z), z.2 (idx z)) : ℕ × ℕ) = t.2.1 := congrArg (fun t => t.2.1) hgz
      have e0' : ((z'.1 (idx z'), z'.2 (idx z')) : ℕ × ℕ) = t.2.1 := congrArg (fun t => t.2.1) hgz'
      have h1 : z.1 = z'.1 := by
        funext k
        rcases cover_three (idx z) k with hk | hk | hk
        · rw [hk]
          have a := congrArg Prod.fst e0
          have b := congrArg Prod.fst e0'
          rw [hiz.symm] at b
          exact a.trans b.symm
        · rw [hk]
          have a : z.1 (idx z + 1) = t.2.2.1 := congrArg (fun t => t.2.2.1) hgz
          have b : z'.1 (idx z' + 1) = t.2.2.1 := congrArg (fun t => t.2.2.1) hgz'
          rw [hiz.symm] at b
          exact a.trans b.symm
        · rw [hk]
          have a : z.1 (idx z + 2) = t.2.2.2.1 := congrArg (fun t => t.2.2.2.1) hgz
          have b : z'.1 (idx z' + 2) = t.2.2.2.1 := congrArg (fun t => t.2.2.2.1) hgz'
          rw [hiz.symm] at b
          exact a.trans b.symm
      have h2 : z.2 = z'.2 := by
        funext k
        rcases cover_three (idx z) k with hk | hk | hk
        · rw [hk]
          have a := congrArg Prod.snd e0
          have b := congrArg Prod.snd e0'
          rw [hiz.symm] at b
          exact a.trans b.symm
        · rw [hk]
          have a : z.2 (idx z + 1) = t.2.2.2.2 := congrArg (fun t => t.2.2.2.2) hgz
          have b : z'.2 (idx z' + 1) = t.2.2.2.2 := congrArg (fun t => t.2.2.2.2) hgz'
          rw [hiz.symm] at b
          exact a.trans b.symm
        · rw [hk]
          have hzz' : z.2 (idx z + 2) = z'.2 (idx z + 2) := by
            rw [hi]
            exact hzz
          exact hzz'
      exact Prod.ext h1 h2
  have hcard : S.card ≤ U.card * P.natDegree := by
    have hmaps : (S : Set _).MapsTo g U := fun z hz => hgU z hz
    have h1 : S.card = ∑ t ∈ U, (S.filter (fun z => g z = t)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    rw [h1]
    calc ∑ t ∈ U, (S.filter (fun z => g z = t)).card
        ≤ ∑ _t ∈ U, P.natDegree := Finset.sum_le_sum (fun t ht => hfib t ht)
      _ = U.card * P.natDegree := by simp [Finset.sum_const]
  have hU : U.card = 3 * C.card * A.card ^ 3 := by
    simp only [U, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    ring
  calc S.card ≤ U.card * P.natDegree := hcard
    _ = 3 * C.card * A.card ^ 3 * P.natDegree := by rw [hU]
    _ ≤ 3 * (2 * M * P.natDegree) * A.card ^ 3 * P.natDegree := by
        have h : C.card ≤ 2 * M * P.natDegree := card_coll_le P hd M hM A
        calc 3 * C.card * A.card ^ 3 * P.natDegree
            = 3 * (C.card * A.card ^ 3 * P.natDegree) := by ring
          _ ≤ 3 * ((2 * M * P.natDegree) * A.card ^ 3 * P.natDegree) :=
              Nat.mul_le_mul_left 3
                (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right (A.card ^ 3) h))
          _ = 3 * (2 * M * P.natDegree) * A.card ^ 3 * P.natDegree := by ring
    _ = 6 * M * P.natDegree ^ 2 * A.card ^ 3 := by ring

end Conjectures.Cuts.Task177823942a7e891071820aa8_aux

theorem Conjectures.Cuts.Task177823942a7e891071820aa8 :
∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (3 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (3 : ℕ)) => x8;                   have x11 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x11 : Fin (3 : ℕ) → ℕ) => ∑ x12 : Fin (3 : ℕ), Polynomial.eval (↑(x11 x12)) x1;                   ↑{x12 ∈ x10.product x10 | x11 x12.1 = x11 x12.2 ∧ (∀ (x13 : Fin (3 : ℕ) × Fin (3 : ℕ)), x12.1 x13.1 ≠ x12.2 x13.2) ∧ Function.Injective x12.1 ∧ Function.Injective x12.2 ∧ ∃ (x13 : Fin (3 : ℕ)), Polynomial.eval (↑(x12.1 x13)) x1 = Polynomial.eval (↑(x12.2 x13)) x1}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (3 : ℕ) := by
  intro P hdeg ε hε
  obtain ⟨M, hM1, hM⟩ :=
    Conjectures.Cuts.Task177823942a7e891071820aa8_aux.exists_inj P (by omega)
  refine ⟨6 * (M : ℝ) * (P.natDegree : ℝ) ^ 2, by positivity, ?_⟩
  intro N hN A hA
  have hmain : (Conjectures.Cuts.Task177823942a7e891071820aa8_aux.pairSet P A).card ≤
      6 * M * P.natDegree ^ 2 * A.card ^ 3 :=
    Conjectures.Cuts.Task177823942a7e891071820aa8_aux.main_bound P (by omega) M hM A
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNε : (1 : ℝ) ≤ (N : ℝ) ^ ε := Real.one_le_rpow hN1 hε.le
  have hpos : 0 ≤ 6 * (M : ℝ) * (P.natDegree : ℝ) ^ 2 * (A.card : ℝ) ^ 3 := by positivity
  have hgoal : ((Conjectures.Cuts.Task177823942a7e891071820aa8_aux.pairSet P A).card : ℝ) ≤
      6 * (M : ℝ) * (P.natDegree : ℝ) ^ 2 * (N : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
    calc ((Conjectures.Cuts.Task177823942a7e891071820aa8_aux.pairSet P A).card : ℝ)
        ≤ ((6 * M * P.natDegree ^ 2 * A.card ^ 3 : ℕ) : ℝ) := by exact_mod_cast hmain
      _ = 6 * (M : ℝ) * (P.natDegree : ℝ) ^ 2 * (A.card : ℝ) ^ 3 := by push_cast; ring
      _ = (6 * (M : ℝ) * (P.natDegree : ℝ) ^ 2 * (A.card : ℝ) ^ 3) * 1 := by ring
      _ ≤ (6 * (M : ℝ) * (P.natDegree : ℝ) ^ 2 * (A.card : ℝ) ^ 3) * (N : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_left hNε hpos
      _ = 6 * (M : ℝ) * (P.natDegree : ℝ) ^ 2 * (N : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by ring
  exact hgoal
