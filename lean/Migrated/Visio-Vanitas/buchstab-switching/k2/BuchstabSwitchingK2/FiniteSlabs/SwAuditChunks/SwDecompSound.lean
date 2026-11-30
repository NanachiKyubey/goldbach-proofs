import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwDecompFamHybrid
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwBinValidSound
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwKernelMomentsOk

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Switched Analytic Decomposition Soundness (`SwDecompSound.lean`)

Top-level Layer 5 gluing the full switched analytic decomposition bridge into
`SwitchedAnalyticBridge.switchedTripleSum_le_of_certs`:
1. Tail/head sieve construction (`swDecompBinList`, `swDecompAllPrimes`, `sw_sieve_TH_and_allPrimes`)
   proving `SwSieveTH` and exact `rosserSubsetWeight` equivalence between `T ++ H`
   and `swDecompAllPrimes` via `rosserSubsetWeight_momTailR_congr`.
2. `checkCellBasic`, `checkGroupFull`, `checkCellFull`, and `checkCellTiling` extraction
   and soundness (`decomp_checkCellTiling_sound`), plus `GroupSmoothedMassHyp.mono_of_le`.
3. `build_switchGroupAnalyticHyp`: constructs `SwitchGroupAnalyticHyp` with
   `swNorm := swMellinNorm c N Z / P_R E_h N` for every family mix (`.single`, `.double`,
   `.hybrid` sharp), both `.quad` and `.linear`, `oneMed`/`zeroMed`, `trans > 0`/`trans = 0`.
4. `cell_switched_bound_of_decomp`: discharges `SwitchedAnalyticBridge.switchedTripleSum_le_of_certs`
   for any cell verified by `CellCheckValid` + `checkCellDecompExtra` + witness bundle.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open scoped BigOperators Classical

noncomputable section

/-! ## Section 1: Tail/Head Sieve Construction & `allPrimes` Equivalence -/

/-- Exact case enumeration of all valid grid step denominators `maxSwBinOf si ≠ 0`. -/
theorem maxSwBinOf_cases {si : ℕ} (h : maxSwBinOf si ≠ 0) :
    (si = 16 ∧ maxSwBinOf si = 282) ∨
    (si = 8 ∧ maxSwBinOf si = 600) ∨
    (si = 4 ∧ maxSwBinOf si = 455) ∨
    (si = 2 ∧ maxSwBinOf si = 587) ∨
    (si = 1 ∧ maxSwBinOf si = 1199) := by
  unfold maxSwBinOf at h ⊢
  split at h
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  · exact absurd rfl h

/-- Uniform `SwBinFullValid` for every bin `1 ≤ j ≤ maxSwBinOf si`. -/
theorem swBinOf_valid_of_maxSwBinOf (hGRH : CitedPremises.UpstreamGRHPremise)
    {si j : ℕ} (hmax : maxSwBinOf si ≠ 0) (hj1 : 1 ≤ j) (hjle : j ≤ maxSwBinOf si) :
    SwBinFullValid si j (swBinOf si j) := by
  refine swBinOf_valid hGRH hj1 ?_
  rcases maxSwBinOf_cases hmax with ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm⟩
  · exact Or.inl ⟨rfl, hm ▸ hjle⟩
  · exact Or.inr (Or.inl ⟨rfl, hm ▸ hjle⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, hm ▸ hjle⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hm ▸ hjle⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hm ▸ hjle⟩)))

/-- Arithmetic bounds `0 < si` and `16 * zBin ≤ si * 2 ^ 16` for any valid `zBin ≤ maxSwBinOf si`. -/
theorem swBin_zBin_bound {si zBin : ℕ} (hmax : maxSwBinOf si ≠ 0) (hz : zBin ≤ maxSwBinOf si) :
    0 < si ∧ 16 * zBin ≤ si * 2 ^ 16 := by
  rcases maxSwBinOf_cases hmax with ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm⟩ <;>
    rw [hm] at hz <;> lia

/-- Exact per-bin prime list matching `runSwGapDp28_sound`. -/
def swDecompBinList (si j : ℕ) : List (ℕ × ℕ) :=
  ((swBinOf si j).small ++ ((swBinPrimes si j \ (swBinOf si j).small.toFinset).sort (· ≤ ·))).map (fun p => (p, j))

/-- Exact descending-cost prime list matching `runSwGapDp28_sound`. -/
def swDecompAllPrimes (si cutoff : ℕ) : List (ℕ × ℕ) :=
  ((List.range cutoff).reverse.map fun idx => swDecompBinList si (idx + 1)).flatten

private def swBinPrimesList (si j : ℕ) : List ℕ :=
  (swBinOf si j).small ++ ((swBinPrimes si j \ (swBinOf si j).small.toFinset).sort (· ≤ ·))

private lemma swDecompAllPrimes_eq_momTailR (si : ℕ) :
    ∀ n : ℕ, swDecompAllPrimes si n = momTailR (swBinPrimesList si) 0 n
  | 0 => by simp [swDecompAllPrimes, momTailR]
  | n + 1 => by
    unfold swDecompAllPrimes
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.flatten_cons]
    have ih := swDecompAllPrimes_eq_momTailR si n
    unfold swDecompAllPrimes at ih
    rw [ih]
    simp [momTailR, swDecompBinList, swBinPrimesList]

private lemma momTailR_split (P : ℕ → List ℕ) (h : ℕ) :
    ∀ n : ℕ, momTailR P 0 (h + n) = momTailR P h n ++ momTailR P 0 h
  | 0 => by simp [momTailR]
  | n + 1 => by
    rw [Nat.add_succ]
    simp only [momTailR, List.append_assoc]
    rw [← momTailR_split P h n]
    simp [Nat.add_assoc]

private lemma momTailR_congr {P₁ P₂ : ℕ → List ℕ} {h : ℕ} :
    ∀ n : ℕ, (∀ j, h < j → j ≤ h + n → P₁ j = P₂ j) → momTailR P₁ h n = momTailR P₂ h n
  | 0, _ => rfl
  | n + 1, hEq => by
    simp only [momTailR]
    rw [hEq (h + n + 1) (by lia) (by lia)]
    rw [momTailR_congr n (fun j hj1 hj2 => hEq j hj1 (by lia))]

private lemma sortedCosts_sublist {l₁ l₂ : List (ℕ × ℕ)} (hsub : l₁.Sublist l₂)
    (hs : SortedCosts l₂) : SortedCosts l₁ := by
  induction hsub with
  | slnil => exact .nil
  | cons a _ ih =>
    cases hs with
    | cons _ hrest => exact ih hrest
  | cons_cons a hsub' ih =>
    cases hs with
    | cons hle hrest =>
      exact .cons (fun q hq => hle q (hsub'.subset hq)) (ih hrest)

private lemma sortedCosts_filter_split {L : List (ℕ × ℕ)} {k : ℕ}
    (hs : SortedCosts L) (hle : ∀ x ∈ L, x.2 ≤ k) :
    L = L.filter (fun x => x.2 == k) ++ L.filter (fun x => !(x.2 == k)) := by
  induction hs with
  | nil => simp
  | @cons p cost rest hrest_le hrest_s ih =>
    have hcost_le : cost ≤ k := hle (p, cost) (by simp)
    by_cases heq : cost = k
    · subst heq
      have hsub := ih (fun x hx => hle x (List.mem_cons_of_mem _ hx))
      simp only [List.filter_cons, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.cons_append]
      exact congrArg ((p, cost) :: ·) hsub
    · have hne_r : ∀ x ∈ rest, (x.2 == k) = false := fun x hx => by
        have hxle := hrest_le x hx
        simp only [beq_eq_false_iff_ne]
        lia
      have hf1 : rest.filter (fun x => x.2 == k) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx; simp [hne_r x hx]
      have hf2 : rest.filter (fun x => !(x.2 == k)) = rest := by
        rw [List.filter_eq_self]
        intro x hx; simp [hne_r x hx]
      have hne_c : (cost == k) = false := beq_eq_false_iff_ne.mpr heq
      simp only [List.filter_cons, hne_c, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        hf1, hf2, List.nil_append]

private lemma sortedCosts_eq_momTailR :
    ∀ (h : ℕ) (L : List (ℕ × ℕ)),
      SortedCosts L → (∀ x ∈ L, 1 ≤ x.2 ∧ x.2 ≤ h) →
      L = momTailR (fun j => (L.filter (fun x => x.2 == j)).map Prod.fst) 0 h
  | 0, L, _, hbd => by
    cases L with
    | nil => rfl
    | cons x _ =>
      have := hbd x (by simp)
      lia
  | h + 1, L, hs, hbd => by
    have hsplit := sortedCosts_filter_split hs (fun x hx => (hbd x hx).2)
    set Ltop := L.filter (fun x => x.2 == h + 1)
    set Lrest := L.filter (fun x => !(x.2 == h + 1))
    have htop_eq : Ltop = (Ltop.map Prod.fst).map (fun ℓ => (ℓ, h + 1)) := by
      rw [List.map_map]
      have hid : ∀ x ∈ Ltop, x = ((fun ℓ => (ℓ, h + 1)) ∘ Prod.fst) x := fun x hx => by
        have hfx := (List.mem_filter.mp hx).2
        simp only [beq_iff_eq] at hfx
        cases x; simp only [Function.comp_apply] at hfx ⊢; rw [hfx]
      exact (List.map_id Ltop).symm.trans (List.map_congr_left hid)
    have hrest_s : SortedCosts Lrest := sortedCosts_sublist List.filter_sublist hs
    have hrest_bd : ∀ x ∈ Lrest, 1 ≤ x.2 ∧ x.2 ≤ h := fun x hx => by
      obtain ⟨hxL, hne⟩ := List.mem_filter.mp hx
      have h12 := hbd x hxL
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at hne
      lia
    have hrest_eq := sortedCosts_eq_momTailR h Lrest hrest_s hrest_bd
    have hcongr : momTailR (fun j => (Lrest.filter (fun x => x.2 == j)).map Prod.fst) 0 h =
        momTailR (fun j => (L.filter (fun x => x.2 == j)).map Prod.fst) 0 h := by
      refine momTailR_congr h fun j hj1 hj2 => ?_
      refine congrArg (List.map Prod.fst) ?_
      dsimp only [Lrest]
      rw [List.filter_filter]
      refine List.filter_congr fun x _ => ?_
      by_cases hxj : x.2 = j
      · have hjne : j ≠ h + 1 := by lia
        simp [hxj, hjne]
      · simp [hxj]
    conv_lhs => rw [hsplit, htop_eq, hrest_eq, hcongr]
    simp only [momTailR, Ltop, Nat.zero_add]

private lemma mem_momTailR_iff {P : ℕ → List ℕ} {h : ℕ} :
    ∀ {n : ℕ} {x : ℕ × ℕ},
      x ∈ momTailR P h n ↔ h < x.2 ∧ x.2 ≤ h + n ∧ x.1 ∈ P x.2
  | 0, x => by
    simp only [momTailR, List.not_mem_nil, false_iff, not_and]
    intro h1 h2 _; lia
  | n + 1, x => by
    simp only [momTailR, List.mem_append, List.mem_map]
    rw [mem_momTailR_iff (n := n)]
    constructor
    · rintro (⟨ℓ, hℓ, rfl⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨by lia, by lia, hℓ⟩
      · exact ⟨h1, by lia, h3⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases heq : x.2 = h + n + 1
      · left; exact ⟨x.1, heq ▸ h3, by cases x; simp only at heq ⊢; rw [heq]⟩
      · right; exact ⟨h1, by lia, h3⟩

private lemma sortedCosts_momTailR {P : ℕ → List ℕ} {h : ℕ} :
    ∀ n : ℕ, SortedCosts (momTailR P h n)
  | 0 => .nil
  | n + 1 => by
    simp only [momTailR]
    have hrec : ∀ (L : List ℕ), SortedCosts (L.map (fun ℓ => (ℓ, h + n + 1)) ++ momTailR P h n) := by
      intro L
      induction L with
      | nil => exact sortedCosts_momTailR n
      | cons a rest ih =>
        simp only [List.map_cons, List.cons_append]
        refine .cons (fun q hq => ?_) ih
        rcases List.mem_append.mp hq with h1 | h2
        · obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp h1; exact le_rfl
        · exact le_trans (mem_momTailR_iff.mp h2).2.1 (by lia)
    exact hrec (P (h + n + 1))

private lemma nodup_momTailR_fst {P : ℕ → List ℕ} {h : ℕ} :
    ∀ n : ℕ,
      (∀ j, h < j → j ≤ h + n → (P j).Nodup) →
      (∀ j₁ j₂, h < j₁ → j₁ ≤ h + n → h < j₂ → j₂ ≤ h + n → j₁ ≠ j₂ →
        ∀ p, p ∈ P j₁ → p ∉ P j₂) →
      ((momTailR P h n).map Prod.fst).Nodup
  | 0, _, _ => by simp [momTailR]
  | n + 1, hnd, hdisj => by
    simp only [momTailR, List.map_append, List.map_map]
    have hmap_id : (List.map (Prod.fst ∘ fun ℓ => (ℓ, h + n + 1)) (P (h + n + 1))) = P (h + n + 1) :=
      List.map_id'' (fun _ => rfl) _
    rw [hmap_id, List.nodup_append]
    refine ⟨hnd (h + n + 1) (by lia) (by lia),
      nodup_momTailR_fst n (fun j h1 h2 => hnd j h1 (by lia))
        (fun j₁ j₂ h1 h2 h3 h4 hne => hdisj j₁ j₂ h1 (by lia) h3 (by lia) hne), ?_⟩
    intro p hp1 q hq2 hpq
    subst hpq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq2
    have hxm := mem_momTailR_iff.mp hx
    exact hdisj (h + n + 1) x.2 (by lia) (by lia) hxm.1 (by lia) (by lia) x.1 hp1 hxm.2.2

private lemma lookup_eq_some_of_mem_nodup {L : List (ℕ × ℕ)} {p cost : ℕ}
    (hnd : (L.map Prod.fst).Nodup) (hmem : (p, cost) ∈ L) :
    L.lookup p = some cost := by
  induction L with
  | nil => simp at hmem
  | cons hd rest ih =>
    rcases hd with ⟨a, ca⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.lookup_cons]
    rcases List.mem_cons.mp hmem with heq | hrest
    · injection heq with h1 h2
      subst h1; subst h2
      simp
    · have hne : p ≠ a := fun h => by
        subst h; exact hnd.1 (List.mem_map.mpr ⟨(p, cost), hrest, rfl⟩)
      have hbeq : (p == a) = false := beq_eq_false_iff_ne.mpr hne
      simp only [hbeq]
      exact ih hnd.2 hrest

private lemma swBinPrimes_mem_props {si j p : ℕ} (_hsi : 0 < si) (hp : p ∈ swBinPrimes si j) :
    p.Prime ∧ 3 ≤ p ∧ (p : ℝ) ≤ Real.exp ((j : ℝ) / (si : ℝ)) ∧
    Real.log (p : ℝ) ≤ (j : ℝ) / (si : ℝ) := by
  unfold swBinPrimes at hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp
  have hle_fl : p ≤ ⌊Real.exp ((j : ℝ) / (si : ℝ))⌋₊ := by lia
  have hle_exp : (p : ℝ) ≤ Real.exp ((j : ℝ) / (si : ℝ)) :=
    (Nat.cast_le.mpr hle_fl).trans (Nat.floor_le (Real.exp_pos _).le)
  have hlog : Real.log (p : ℝ) ≤ (j : ℝ) / (si : ℝ) :=
    (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hp.2.1.pos)).mpr hle_exp
  exact ⟨hp.2.1, hp.2.2.1, hle_exp, hlog⟩

private lemma swBinPrimes_disjoint_of_ne {si j₁ j₂ : ℕ} (hsi : 0 < si) (hne : j₁ ≠ j₂) :
    Disjoint (swBinPrimes si j₁) (swBinPrimes si j₂) := by
  have hlt : ∀ a b : ℕ, a < b → Disjoint (swBinPrimes si a) (swBinPrimes si b) := fun a b hab =>
    Finset.disjoint_left.mpr fun p h1 h2 => by
      have hp1 := (swBinPrimes_mem_props hsi h1).2.2.1
      unfold swBinPrimes at h2
      simp only [Finset.mem_filter, Finset.mem_range] at h2
      have hbm : a ≤ b - 1 := by lia
      have hgt : Real.exp ((a : ℝ) / (si : ℝ)) < (p : ℝ) := by
        have hlo := h2.2.2.2
        by_cases hb1 : b = 1
        · subst hb1
          have ha0 : a = 0 := by lia
          subst ha0
          simp only [Nat.cast_zero, zero_div, Real.exp_zero]
          have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2.2.2.1
          linarith
        · have hb_nle : ¬ b ≤ 1 := by lia
          have hlo' : Real.exp (((b - 1 : ℕ) : ℝ) / (si : ℝ)) < (p : ℝ) := by
            simpa [hb_nle] using hlo
          exact lt_of_le_of_lt (Real.exp_le_exp.mpr
            (div_le_div_of_nonneg_right (by exact_mod_cast hbm) (Nat.cast_nonneg _))) hlo'
      linarith
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact hlt j₁ j₂ h
  · exact (hlt j₂ j₁ h).symm

private lemma swBinPrimesList_props {si j : ℕ} (hv : SwBin18Valid si j (swBinOf si j)) :
    (swBinPrimesList si j).Nodup ∧ (swBinPrimesList si j).toFinset = swBinPrimes si j := by
  unfold swBinPrimesList
  have hnd : ((swBinOf si j).small ++ ((swBinPrimes si j \ (swBinOf si j).small.toFinset).sort (· ≤ ·))).Nodup := by
    rw [List.nodup_append]
    refine ⟨hv.small_nodup, Finset.sort_nodup .., ?_⟩
    intro a ha1 b hb2 hab
    subst hab
    rw [Finset.mem_sort, Finset.mem_sdiff, List.mem_toFinset] at hb2
    exact hb2.2 ha1
  have hfin : ((swBinOf si j).small ++ ((swBinPrimes si j \ (swBinOf si j).small.toFinset).sort (· ≤ ·))).toFinset =
      swBinPrimes si j := by
    ext p
    simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset, Finset.mem_sort, Finset.mem_sdiff]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact hv.small_sub p h
      · exact h
    · intro hp
      by_cases hs : p ∈ (swBinOf si j).small
      · exact Or.inl hs
      · exact Or.inr ⟨hp, hs⟩
  exact ⟨hnd, hfin⟩

/-- Master sieve equivalence bundle relating `T = swCanonicalTail`, `H = (headBlockFor).reverse`,
    and `swDecompAllPrimes c.stepInv ((g.cap - 1) / 3)`. -/
theorem sw_sieve_TH_and_allPrimes (hGRH : CitedPremises.UpstreamGRHPremise)
    {c : FiniteCellCert} {g : SwitchGroupCert} {N : ℕ}
    (heven : Even N)
    (hmaxB : maxSwBinOf c.stepInv ≠ 0)
    (hcut_le : (g.cap - 1) / 3 ≤ maxSwBinOf c.stepInv)
    (hh_le : headBinsFor c.stepInv c.swFoldPrime ≤ c.zBin)
    (hz_le_cut : c.zBin ≤ (g.cap - 1) / 3)
    (hcap3 : 3 * ((g.cap - 1) / 3) < g.cap) :
    let cutoff := (g.cap - 1) / 3
    let T := swCanonicalTail c.stepInv c.swFoldPrime cutoff
    let H := (headBlockFor c.stepInv c.swFoldPrime).reverse
    let allPrimes := swDecompAllPrimes c.stepInv cutoff
    SwSieveTH c g T H ∧
    (∀ D : Finset ℕ, rosserSubsetWeight false g.cap (T ++ H) D = rosserSubsetWeight false g.cap allPrimes D) ∧
    ((T ++ H).map Prod.fst).toFinset = (allPrimes.map Prod.fst).toFinset ∧
    SortedCosts allPrimes ∧
    SortedCosts (T ++ H) ∧
    (∀ l ∈ allPrimes, l.1.Prime ∧ 3 ≤ l.1) ∧
    (allPrimes.map Prod.fst).Nodup ∧
    (∀ r : ℕ, r.Prime → ¬ r ∣ N →
      ((r : ℝ) ≤ Real.exp ((cutoff : ℝ) / (c.stepInv : ℝ)) ↔ r ∈ allPrimes.map Prod.fst)) ∧
    maxPrimeCost allPrimes ≤ g.cap ∧
    (∀ l ∈ H, l.1.Prime ∧ 3 ≤ l.1 ∧ (l.1 : ℝ) ≤ Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))) := by
  intro cutoff T H allPrimes
  have hsi : 0 < c.stepInv := (swBin_zBin_bound hmaxB (hz_le_cut.trans hcut_le)).1
  set h := headBinsFor c.stepInv c.swFoldPrime
  have hh_le_cut : h ≤ cutoff := hh_le.trans hz_le_cut
  have hbins_full : ∀ j ∈ Finset.Icc 1 cutoff, SwBinFullValid c.stepInv j (swBinOf c.stepInv j) :=
    fun j hj => swBinOf_valid_of_maxSwBinOf hGRH hmaxB (Finset.mem_Icc.mp hj).1
      ((Finset.mem_Icc.mp hj).2.trans hcut_le)
  have hhead_sp := headBlockFor_spec (si := c.stepInv) (fp := c.swFoldPrime) fun j hj =>
    hbins_full j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hh_le_cut⟩)
  dsimp only at hhead_sp
  obtain ⟨hH_rev_nd, hH_sorted, hH_mem, hH_fin⟩ := hhead_sp
  -- Express `H` and `T ++ H` as `momTailR P_TH 0 cutoff`!
  let P_H : ℕ → List ℕ := fun j => (H.filter (fun x => x.2 == j)).map Prod.fst
  let P_sort : ℕ → List ℕ := fun j => (swBinPrimes c.stepInv j).sort (· ≤ ·)
  let P_TH : ℕ → List ℕ := fun j => if h < j then P_sort j else P_H j
  have hH_mem' : ∀ x ∈ H, x.1.Prime ∧ 3 ≤ x.1 ∧ 1 ≤ x.2 ∧ x.2 ≤ h ∧ x.1 ∈ swBinPrimes c.stepInv x.2 :=
    fun x hx => hH_mem x (List.mem_reverse.mp hx)
  have hH_eq_mom : H = momTailR P_H 0 h :=
    sortedCosts_eq_momTailR h H hH_sorted fun x hx => ⟨(hH_mem' x hx).2.2.1, (hH_mem' x hx).2.2.2.1⟩
  have hTH_eq_mom : T ++ H = momTailR P_TH 0 cutoff := by
    have hadd : h + (cutoff - h) = cutoff := by lia
    rw [← hadd, momTailR_split P_TH h (cutoff - h)]
    have hT_eq : T = momTailR P_TH h (cutoff - h) := by
      change momTailR P_sort h (cutoff - h) = momTailR P_TH h (cutoff - h)
      refine momTailR_congr (cutoff - h) fun j hj1 _ => ?_
      dsimp only [P_TH]
      simp only [hj1, ↓reduceIte]
    have hH_eq : H = momTailR P_TH 0 h := by
      rw [hH_eq_mom]
      refine momTailR_congr h fun j _ hj2 => ?_
      have hnot : ¬ h < j := by lia
      dsimp only [P_TH]; simp [hnot]
    rw [hT_eq, hH_eq]
  have hall_eq_mom : allPrimes = momTailR (swBinPrimesList c.stepInv) 0 cutoff :=
    swDecompAllPrimes_eq_momTailR c.stepInv cutoff
  -- Verify `P_TH j` and `swBinPrimesList c.stepInv j` are both `Nodup` with `.toFinset = swBinPrimes c.stepInv j`!
  have hH_nd : (H.map Prod.fst).Nodup := by
    have : H.map Prod.fst = ((headBlockFor c.stepInv c.swFoldPrime).map Prod.fst).reverse := by
      dsimp [H]; rw [List.map_reverse]
    rw [this, List.nodup_reverse]; exact hH_rev_nd
  have hP_TH_props : ∀ j, 0 < j → j ≤ cutoff →
      (P_TH j).Nodup ∧ (swBinPrimesList c.stepInv j).Nodup ∧
      (P_TH j).toFinset = swBinPrimes c.stepInv j ∧
      (swBinPrimesList c.stepInv j).toFinset = swBinPrimes c.stepInv j := by
    intro j hj1 hj2
    have hbp := swBinPrimesList_props (hbins_full j (Finset.mem_Icc.mpr ⟨hj1, hj2⟩)).binValid
    refine ⟨?_, hbp.1, ?_, hbp.2⟩
    · dsimp only [P_TH]
      split_ifs with hgt
      · exact Finset.sort_nodup ..
      · exact (List.filter_sublist.map Prod.fst).nodup hH_nd
    · dsimp only [P_TH]
      split_ifs with hgt
      · ext p; simp [P_sort]
      · ext p
        simp only [P_H, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
        constructor
        · rintro ⟨x, ⟨hxH, hxj⟩, rfl⟩
          exact hxj ▸ (hH_mem' x hxH).2.2.2.2
        · intro hp
          have hp_bi : p ∈ (Finset.Icc 1 h).biUnion (swBinPrimes c.stepInv) :=
            Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, by lia⟩, hp⟩
          rw [← hH_fin, List.mem_toFinset, List.mem_map] at hp_bi
          obtain ⟨x, hx, rfl⟩ := hp_bi
          have hxH : x ∈ H := List.mem_reverse.mpr hx
          have hxj : x.2 = j := by
            by_contra hne
            exact Finset.disjoint_left.mp (swBinPrimes_disjoint_of_ne hsi hne)
              (hH_mem' x hxH).2.2.2.2 hp
          exact ⟨x, ⟨hxH, hxj⟩, rfl⟩
  -- Rosser weight equality via ONE call to `rosserSubsetWeight_momTailR_congr`!
  have hTH_all : ∀ D : Finset ℕ,
      rosserSubsetWeight false g.cap (T ++ H) D = rosserSubsetWeight false g.cap allPrimes D := fun D => by
    rw [hTH_eq_mom, hall_eq_mom]
    have h := rosserSubsetWeight_momTailR_congr P_TH (swBinPrimesList c.stepInv) 0 cutoff false g.cap [] D
      fun j hj1 hj2 => by
        have hp := hP_TH_props j hj1 (by lia)
        exact ⟨hp.1, hp.2.1, hp.2.2.1.trans hp.2.2.2.symm⟩
    simpa only [List.append_nil] using h
  -- Nodup & Finset equality for `T ++ H` and `allPrimes`
  have hdisj_P : ∀ (P : ℕ → List ℕ), (∀ j, 0 < j → j ≤ cutoff → (P j).toFinset = swBinPrimes c.stepInv j) →
      ∀ j₁ j₂, 0 < j₁ → j₁ ≤ 0 + cutoff → 0 < j₂ → j₂ ≤ 0 + cutoff → j₁ ≠ j₂ →
      ∀ p, p ∈ P j₁ → p ∉ P j₂ := fun P hP j₁ j₂ h1 h2 h3 h4 hne p hp1 hp2 => by
    rw [← List.mem_toFinset, hP j₁ h1 (by lia)] at hp1
    rw [← List.mem_toFinset, hP j₂ h3 (by lia)] at hp2
    exact Finset.disjoint_left.mp (swBinPrimes_disjoint_of_ne hsi hne) hp1 hp2
  have hnd_TH : ((T ++ H).map Prod.fst).Nodup := by
    rw [hTH_eq_mom]
    exact nodup_momTailR_fst cutoff (fun j h1 h2 => (hP_TH_props j h1 (by lia)).1)
      (hdisj_P P_TH fun j h1 h2 => (hP_TH_props j h1 h2).2.2.1)
  have hnd_all : (allPrimes.map Prod.fst).Nodup := by
    rw [hall_eq_mom]
    exact nodup_momTailR_fst cutoff (fun j h1 h2 => (hP_TH_props j h1 (by lia)).2.1)
      (hdisj_P (swBinPrimesList c.stepInv) fun j h1 h2 => (hP_TH_props j h1 h2).2.2.2)
  have hall_fin : (allPrimes.map Prod.fst).toFinset = (Finset.Icc 1 cutoff).biUnion (swBinPrimes c.stepInv) := by
    ext p
    rw [hall_eq_mom]
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxm := mem_momTailR_iff.mp hx
      refine ⟨x.2, ⟨by lia, by lia⟩, ?_⟩
      rw [← (hP_TH_props x.2 (by lia) (by lia)).2.2.2, List.mem_toFinset]
      exact hxm.2.2
    · rintro ⟨j, ⟨hj1, hj2⟩, hp⟩
      rw [← (hP_TH_props j hj1 hj2).2.2.2, List.mem_toFinset] at hp
      exact ⟨(p, j), mem_momTailR_iff.mpr ⟨by lia, by lia, hp⟩, rfl⟩
  have hTH_fin_bi : ((T ++ H).map Prod.fst).toFinset = (Finset.Icc 1 cutoff).biUnion (swBinPrimes c.stepInv) := by
    ext p
    rw [hTH_eq_mom]
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxm := mem_momTailR_iff.mp hx
      refine ⟨x.2, ⟨by lia, by lia⟩, ?_⟩
      rw [← (hP_TH_props x.2 (by lia) (by lia)).2.2.1, List.mem_toFinset]
      exact hxm.2.2
    · rintro ⟨j, ⟨hj1, hj2⟩, hp⟩
      rw [← (hP_TH_props j hj1 hj2).2.2.1, List.mem_toFinset] at hp
      exact ⟨(p, j), mem_momTailR_iff.mpr ⟨by lia, by lia, hp⟩, rfl⟩
  have hTH_fin : ((T ++ H).map Prod.fst).toFinset = (allPrimes.map Prod.fst).toFinset :=
    hTH_fin_bi.trans hall_fin.symm
  -- Element properties for `T`, `H`, `allPrimes`
  have hT_mem : ∀ x ∈ T, x.1.Prime ∧ 3 ≤ x.1 ∧ h < x.2 ∧ x.2 ≤ cutoff ∧ x.1 ∈ swBinPrimes c.stepInv x.2 := by
    intro x hx
    have hxm := mem_momTailR_iff.mp hx
    have hxbin : x.1 ∈ swBinPrimes c.stepInv x.2 := (Finset.mem_sort _).mp hxm.2.2
    have hpr := swBinPrimes_mem_props hsi hxbin
    exact ⟨hpr.1, hpr.2.1, hxm.1, by lia, hxbin⟩
  have hEt_pr : ∀ l ∈ T, l.1.Prime ∧ 3 ≤ l.1 ∧
      (l.1 : ℝ) ≤ Real.exp ((cutoff : ℝ) / (c.stepInv : ℝ)) := fun l hl => by
    have hm := hT_mem l hl
    have hle := (swBinPrimes_mem_props hsi hm.2.2.2.2).2.2.1
    exact ⟨hm.1, hm.2.1, hle.trans (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hm.2.2.2.1) (Nat.cast_nonneg _)))⟩
  have hEh_z : ∀ l ∈ H, l.1.Prime ∧ 3 ≤ l.1 ∧
      (l.1 : ℝ) ≤ Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)) := fun l hl => by
    have hm := hH_mem' l hl
    have hle := (swBinPrimes_mem_props hsi hm.2.2.2.2).2.2.1
    exact ⟨hm.1, hm.2.1, hle.trans (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast (hm.2.2.2.1.trans hh_le)) (Nat.cast_nonneg _)))⟩
  have hEh_pr : ∀ l ∈ H, l.1.Prime ∧ 3 ≤ l.1 ∧
      (l.1 : ℝ) ≤ Real.exp ((cutoff : ℝ) / (c.stepInv : ℝ)) := fun l hl => by
    have hz := hEh_z l hl
    exact ⟨hz.1, hz.2.1, hz.2.2.trans (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hz_le_cut) (Nat.cast_nonneg _)))⟩
  have hdisj_TH : ∀ a ∈ T, ∀ b ∈ H, a.1 ≠ b.1 := fun a ha b hb heq => by
    have h1 := hT_mem a ha
    have h2 := hH_mem' b hb
    have hne : a.2 ≠ b.2 := by lia
    exact Finset.disjoint_left.mp (swBinPrimes_disjoint_of_ne hsi hne)
      h1.2.2.2.2 (heq ▸ h2.2.2.2.2)
  have hT_nd : (T.map Prod.fst).Nodup :=
    (List.nodup_append.mp (by simpa [List.map_append] using hnd_TH)).1
  have hTH_log : ∀ x ∈ T ++ H, Real.log (x.1 : ℝ) ≤ (x.2 : ℝ) / (c.stepInv : ℝ) := fun x hx => by
    rcases List.mem_append.mp hx with hT | hH
    · exact (swBinPrimes_mem_props hsi (hT_mem x hT).2.2.2.2).2.2.2
    · exact (swBinPrimes_mem_props hsi (hH_mem' x hH).2.2.2.2).2.2.2
  have hSwTH : SwSieveTH c g T H :=
    { T_eq := rfl
      H_eq := rfl
      Et_pr := hEt_pr
      Eh_pr := hEh_pr
      disj_TH := hdisj_TH
      nd_TH := hnd_TH
      T_log := fun ℓ hℓ => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hℓ)
        have hlk := lookup_eq_some_of_mem_nodup hT_nd hx
        rw [hlk]
        exact (swBinPrimes_mem_props hsi (hT_mem x hx).2.2.2.2).2.2.2
      H_log := fun ℓ hℓ => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hℓ)
        have hxr : x ∈ H.reverse := by dsimp [H]; simpa using List.mem_reverse.mp hx
        have hnd_r : (H.reverse.map Prod.fst).Nodup := by dsimp [H]; simpa using hH_rev_nd
        have hlk := lookup_eq_some_of_mem_nodup hnd_r hxr
        unfold headCostOf; rw [hlk]
        exact (swBinPrimes_mem_props hsi (hH_mem' x hx).2.2.2.2).2.2.2
      TH_log_elem := hTH_log }
  -- `allPrimes` properties
  have hpr_all : ∀ l ∈ allPrimes, l.1.Prime ∧ 3 ≤ l.1 := fun l hl => by
    rw [hall_eq_mom] at hl
    have hxm := mem_momTailR_iff.mp hl
    have hbin : l.1 ∈ swBinPrimes c.stepInv l.2 := by
      rw [← (hP_TH_props l.2 (by lia) (by lia)).2.2.2, List.mem_toFinset]
      exact hxm.2.2
    have hpr := swBinPrimes_mem_props hsi hbin
    exact ⟨hpr.1, hpr.2.1⟩
  have hcover_all : ∀ r : ℕ, r.Prime → ¬ r ∣ N →
      ((r : ℝ) ≤ Real.exp ((cutoff : ℝ) / (c.stepInv : ℝ)) ↔ r ∈ allPrimes.map Prod.fst) := by
    intro r hr hnd
    have hr3 : 3 ≤ r := by
      have h2 := hr.two_le
      have hne2 : r ≠ 2 := fun h => hnd (h ▸ even_iff_two_dvd.mp heven)
      lia
    rw [← List.mem_toFinset, hall_fin, ← oddPrimes_Ioc_eq_biUnion_swBinPrimes hsi (Nat.zero_le cutoff)]
    simp only [Finset.mem_filter, Finset.mem_range, ↓reduceIte]
    constructor
    · intro hle
      have hfl : r ≤ ⌊Real.exp ((cutoff : ℝ) / (c.stepInv : ℝ))⌋₊ :=
        Nat.le_floor hle
      exact ⟨by lia, hr, hr3, by exact_mod_cast (by lia : 2 < r)⟩
    · rintro ⟨hlt, _, _, _⟩
      have hfl : r ≤ ⌊Real.exp ((cutoff : ℝ) / (c.stepInv : ℝ))⌋₊ := by lia
      exact (Nat.cast_le.mpr hfl).trans (Nat.floor_le (Real.exp_pos _).le)
  have hcap_all : maxPrimeCost allPrimes ≤ g.cap := by
    cases hca : allPrimes with
    | nil => simp [maxPrimeCost]
    | cons hd rest =>
      have hmem : hd ∈ allPrimes := hca ▸ List.mem_cons_self
      rw [hall_eq_mom] at hmem
      have hle : hd.2 ≤ cutoff := by have := (mem_momTailR_iff.mp hmem).2.1; lia
      simp only [maxPrimeCost]; lia
  exact ⟨hSwTH, hTH_all, hTH_fin, hall_eq_mom ▸ sortedCosts_momTailR cutoff,
    hTH_eq_mom ▸ sortedCosts_momTailR cutoff, hpr_all, hnd_all, hcover_all, hcap_all, hEh_z⟩

/-! ## Section 2: `checkCellBasic`, `checkGroupFull`, `checkCellFull`, & `GroupSmoothedMassHyp.mono_of_le` -/

private lemma harmonicSum_le_three {J : ℕ} (hJ : J ≤ 4) : harmonicSum J ≤ 3 := by
  unfold harmonicSum
  interval_cases J <;> norm_num [Finset.sum_Icc_succ_top]

private lemma int_div_le_ceilDiv_real (n : ℤ) {d : ℤ} (hd : 0 < d) :
    (n : ℝ) / (d : ℝ) ≤ (ceilDiv n d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_le_iff₀ hdR]
  have hint : n ≤ ceilDiv n d * d := by
    obtain ⟨dd, rfl⟩ : ∃ dd : ℕ, d = Int.ofNat (dd + 1) := ⟨(d - 1).toNat, by lia⟩
    cases n with
    | ofNat nn =>
      unfold ceilDiv
      dsimp only
      have hdiv := Nat.div_add_mod (nn + dd) (dd + 1)
      have hmod := Nat.mod_lt (nn + dd) (Nat.succ_pos dd)
      have hnat : nn ≤ (nn + dd) / (dd + 1) * (dd + 1) := by rw [Nat.mul_comm] at hdiv; lia
      change (nn : ℤ) ≤ (((nn + dd) / (dd + 1) : ℕ) : ℤ) * ((dd + 1 : ℕ) : ℤ)
      exact_mod_cast hnat
    | negSucc m =>
      unfold ceilDiv
      dsimp only
      have hle := Int.ediv_mul_le (-(Int.negSucc m)) (by positivity : (Int.ofNat (dd + 1)) ≠ 0)
      have hneg : -(-(Int.negSucc m) / Int.ofNat (dd + 1)) * Int.ofNat (dd + 1) =
          -(-(Int.negSucc m) / Int.ofNat (dd + 1) * Int.ofNat (dd + 1)) := by ring
      rw [hneg]; lia
  exact_mod_cast hint

private lemma checkCellBasic_extract {c : FiniteCellCert} {N : ℕ}
    (hBasic : checkCellBasic c = true)
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ)) :
    maxSwBinOf c.stepInv ≠ 0 ∧ 0 < c.stepInv ∧ 0 < c.aDen ∧ 0 < c.bDen ∧
    2 ≤ (c.aNum : ℝ) / (c.aDen : ℝ) ∧ 2 ≤ N ∧ 0 < N ∧
    c.zBin ≤ c.yBin ∧ c.zBin ≤ maxSwBinOf c.stepInv ∧
    2 ≤ Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)) ∧
    16 * c.bNum ≤ c.bDen * 2 ^ 64 ∧ 16 * c.zBin ≤ c.stepInv * 2 ^ 64 ∧
    16 * c.zBin ≤ c.stepInv * 2 ^ 16 ∧
    c.primeLogSteps ≤ 4 ∧
    harmonicSum c.primeLogSteps < Real.log (N : ℝ) ∧
    (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) ∧
    c.volumeLo * SW18 ≤ computeVolLo28 (swBinOf c.stepInv) c.zBin ∧
    checkSwNormCert28 c (computeVolLo28 (swBinOf c.stepInv) c.zBin) = true := by
  unfold checkCellBasic at hBasic
  dsimp only at hBasic
  have hnz : (maxSwBinOf c.stepInv == 0 || c.aDen == 0 || c.bDen == 0) = false := by
    cases h : (maxSwBinOf c.stepInv == 0 || c.aDen == 0 || c.bDen == 0)
    · rfl
    · simp [h] at hBasic
  simp only [hnz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bleInt_eq, bltInt_eq,
    decide_eq_true_eq] at hBasic
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnz
  have hmax : maxSwBinOf c.stepInv ≠ 0 := hnz.1.1
  have haDen : 0 < c.aDen := Nat.pos_of_ne_zero hnz.1.2
  have hbDen : 0 < c.bDen := Nat.pos_of_ne_zero hnz.2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha42, _⟩, hb64⟩, hz64⟩, h4z⟩, hzy⟩, _⟩, hzmax⟩, hJ4⟩, _⟩, _⟩, hvolLo⟩, hswNorm⟩ := hBasic
  obtain ⟨hsi, hz16⟩ := swBin_zBin_bound hmax hzmax
  have ha_ge : (42 : ℝ) ≤ (c.aNum : ℝ) / (c.aDen : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr haDen)]
    have h42' : (4283 : ℝ) * (c.aDen : ℝ) ≤ 100 * (c.aNum : ℝ) := by exact_mod_cast ha42
    have hda : (0 : ℝ) < (c.aDen : ℝ) := Nat.cast_pos.mpr haDen
    linarith
  have hlogN_ge : (42 : ℝ) ≤ Real.log (N : ℝ) := ha_ge.trans hlo
  have hN2 : 2 ≤ N := by
    by_contra hlt
    have hle1 : N ≤ 1 := by lia
    have hlog0 : Real.log (N : ℝ) = 0 := by
      interval_cases N <;> simp
    linarith
  have hz_exp : (2 : ℝ) ≤ Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)) := by
    have h4 : (4 : ℝ) ≤ (c.zBin : ℝ) / (c.stepInv : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hsi)]
      exact_mod_cast h4z
    calc (2 : ℝ) ≤ (4 : ℝ) + 1 := by norm_num
      _ ≤ Real.exp 4 := Real.add_one_le_exp 4
      _ ≤ Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)) := Real.exp_le_exp.mpr h4
  have hH_lt : harmonicSum c.primeLogSteps < Real.log (N : ℝ) :=
    lt_of_le_of_lt (harmonicSum_le_three hJ4) (by linarith)
  have hK : (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)
    have hJ4R : (c.primeLogSteps : ℝ) ≤ 4 := by exact_mod_cast hJ4
    nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  exact ⟨hmax, hsi, haDen, hbDen, by linarith, hN2, by lia, hzy, hzmax, hz_exp,
    hb64, hz64, hz16, hJ4, hH_lt, hK, hvolLo, hswNorm⟩

private lemma checkGroupFull_extract {k fsiQ mpId : ℕ} {c : FiniteCellCert}
    {profs : List (RatQ × ProfOut)} {g : SwitchGroupCert}
    (hGrp : checkGroupFull k fsiQ c profs g mpId = true) :
    1 ≤ g.cap ∧ c.zBin ≤ (g.cap - 1) / 3 ∧ (g.cap - 1) / 3 < c.yBin ∧
    3 * ((g.cap - 1) / 3) < g.cap ∧ 16 * ((g.cap - 1) / 3) ≤ c.stepInv * 2 ^ 64 ∧
    (g.cap - 1) / 3 ≤ maxSwBinOf c.stepInv ∧
    g.families.length % 2 = 0 ∧
    checkEndFeeCert c g = true ∧
    checkVolumeRatioCert28 c (swBinOf c.stepInv) g (missPrimesById mpId) = true ∧
    checkMissConsec c.zBin c.stepInv (missPrimesById mpId) = true ∧
    (pairsOfFW g.families).all (fun pr => checkFamPair k c g pr.1 pr.2) = true ∧
    (groupQSpan k ⟨c.yBin, c.stepInv⟩ g).2.2.2.2 = true := by
  unfold checkGroupFull at hGrp
  dsimp only at hGrp
  set okG := (decide (1 ≤ g.cap) && decide (c.zBin ≤ (g.cap - 1) / 3) &&
    decide ((g.cap - 1) / 3 < c.yBin) && decide (3 * ((g.cap - 1) / 3) < g.cap) &&
    decide (16 * ((g.cap - 1) / 3) ≤ c.stepInv * 2 ^ 64) && decide ((g.cap - 1) / 3 ≤ maxSwBinOf c.stepInv) &&
    bleInt 0 g.sieveGapHi && bleInt 0 g.smoothedMassHi &&
    bleInt 0 g.volumeRatioHi && bleInt 0 g.endHi &&
    (g.families.length % 2 == 0))
  have hokG : okG = true := by
    cases h : okG
    · simp [h] at hGrp
    · rfl
  simp only [hokG, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hGrp
  set mp := missPrimesById mpId
  have h3c : (!checkEndFeeCert c g || !checkVolumeRatioCert28 c (swBinOf c.stepInv) g mp ||
      !checkMissConsec c.zBin c.stepInv mp) = false := by
    cases h : (!checkEndFeeCert c g || !checkVolumeRatioCert28 c (swBinOf c.stepInv) g mp ||
        !checkMissConsec c.zBin c.stepInv mp)
    · rfl
    · simp [h] at hGrp
  simp only [h3c, Bool.false_eq_true, ↓reduceIte] at hGrp
  have hpairs : (pairsOfFW g.families).all (fun pr => checkFamPair k c g pr.1 pr.2) = true := by
    cases h : (pairsOfFW g.families).all (fun pr => checkFamPair k c g pr.1 pr.2)
    · simp [h] at hGrp
    · rfl
  simp only [hpairs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hGrp
  have hspanOk : (groupQSpan k ⟨c.yBin, c.stepInv⟩ g).2.2.2.2 = true := by
    cases h : (groupQSpan k ⟨c.yBin, c.stepInv⟩ g).2.2.2.2
    · simp [h] at hGrp
    · rfl
  simp only [okG, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hokG
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at h3c
  exact ⟨hokG.1.1.1.1.1.1.1.1.1.1, hokG.1.1.1.1.1.1.1.1.1.2, hokG.1.1.1.1.1.1.1.1.2,
    hokG.1.1.1.1.1.1.1.2, hokG.1.1.1.1.1.1.2, hokG.1.1.1.1.1.2, hokG.2,
    h3c.1.1, h3c.1.2, h3c.2, hpairs, hspanOk⟩

private lemma checkFamPair_qLo_ge_zBin {k : ℕ} {c : FiniteCellCert} {g : SwitchGroupCert}
    (hsi : 0 < c.stepInv) (hzy : c.zBin ≤ c.yBin)
    (hlen : g.families.length % 2 = 0)
    (hpairs : (pairsOfFW g.families).all (fun pr => checkFamPair k c g pr.1 pr.2) = true)
    (hextra : checkGroupDecompExtra k c g = true)
    {f : FamilyWitness} (hf : f ∈ g.families)
    {sp : QrCertSpec} {mp : ℕ} (hqr : (qrTreeOfChunk k).get (fwQrIdx f) = some (sp, mp)) :
    (c.zBin : ℝ) / (c.stepInv : ℝ) ≤ sp.qLo.val := by
  obtain ⟨⟨f0, f1⟩, hpr_mem, hf_eq⟩ := mem_pairsOfFW_of_even hlen hf
  have hpair : checkFamPair k c g f0 f1 = true := List.all_eq_true.mp hpairs (f0, f1) hpr_mem
  have hf0_mem : f0 ∈ g.families := (mem_of_mem_pairsOfFW hpr_mem).1
  have hf1_mem : f1 ∈ g.families := (mem_of_mem_pairsOfFW hpr_mem).2
  have hex0 := List.all_eq_true.mp hextra f0 hf0_mem
  have hex1 := List.all_eq_true.mp hextra f1 hf1_mem
  unfold checkFamPair at hpair
  dsimp only at hpair
  cases hq0 : (qrTreeOfChunk k).get (fwQrIdx f0) with
  | none => simp [hq0] at hpair
  | some p0 =>
    rcases p0 with ⟨sp0, mp0⟩
    cases hq1 : (qrTreeOfChunk k).get (fwQrIdx f1) with
    | none => simp [hq0, hq1] at hpair
    | some p1 =>
      rcases p1 with ⟨sp1, mp1⟩
      simp only [hq0, hq1] at hpair
      have hspEq : spEq sp0 sp1 = true := by
        cases hs : spEq sp0 sp1
        · simp [hs] at hpair
        · rfl
      simp only [hspEq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpair
      have hfd_ok : ((fwFacDen f0 != (if ratEq sp0.qLo ⟨(c.yBin : ℤ), c.stepInv⟩ = true then 6 else 4)) ||
          (fwFacDen f1 != 2)) = false := by
        cases h : ((fwFacDen f0 != (if ratEq sp0.qLo ⟨(c.yBin : ℤ), c.stepInv⟩ = true then 6 else 4)) ||
            (fwFacDen f1 != 2))
        · rfl
        · simp [h] at hpair
      simp only [hfd_ok, Bool.false_eq_true, ↓reduceIte] at hpair
      cases hw0 : envLookupBMax k (fwSWinIdx f0) with
      | none => simp [hw0] at hpair
      | some t0 =>
        cases hw1 : envLookupBMax k (fwSWinIdx f1) with
        | none => simp [hw0, hw1] at hpair
        | some t1 =>
          simp only [hw0, hw1, Bool.and_eq_true] at hpair
          have hqLo_wf_of : ∀ {fx : FamilyWitness} {spx : QrCertSpec} {mpx : ℕ},
              (qrTreeOfChunk k).get (fwQrIdx fx) = some (spx, mpx) →
              checkFamDecompExtra k ⟨c.yBin, c.stepInv⟩ ⟨(((g.cap - 1) / 3 : ℕ) : ℤ), c.stepInv⟩ g fx = true →
              spx.qLo.WF := fun {fx spx mpx} hqx hexx => by
            unfold checkFamDecompExtra at hexx
            simp only [hqx] at hexx
            cases fx with
            | single _ _ _ =>
              simp only [Bool.and_eq_true] at hexx
              exact (RatQ.isPos_iff.mp hexx.1.1.1.1.1.1.1.1.1.1).2
            | double _ _ _ _ _ =>
              simp only [Bool.and_eq_true] at hexx
              exact (RatQ.isPos_iff.mp hexx.1.1.1.1.1.1.1.1.1.1).2
            | hybrid _ _ _ _ _ _ =>
              simp only [Bool.and_eq_true] at hexx
              exact (RatQ.isPos_iff.mp hexx.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1).2
          have hsp0_wf := hqLo_wf_of hq0 hex0
          have hsp1_wf := hqLo_wf_of hq1 hex1
          have hzQ_wf : (⟨(c.zBin : ℤ), c.stepInv⟩ : RatQ).WF := hsi
          have hyQ_wf : (⟨(c.yBin : ℤ), c.stepInv⟩ : RatQ).WF := hsi
          have hokT := hpair.1.1.1.1.1.2
          have hge0 : (c.zBin : ℝ) / (c.stepInv : ℝ) ≤ sp0.qLo.val := by
            have hT2 := hokT.2
            split_ifs at hT2 with hiz
            · have heq := ratEq_val hsp0_wf hyQ_wf hiz
              have hyval : (⟨(c.yBin : ℤ), c.stepInv⟩ : RatQ).val = (c.yBin : ℝ) / (c.stepInv : ℝ) := by
                unfold RatQ.val; push_cast; rfl
              rw [heq, hyval]
              exact div_le_div_of_nonneg_right (by exact_mod_cast hzy) (Nat.cast_nonneg _)
            · simp only [Bool.and_eq_true] at hT2
              have hle := (RatQ.le_iff hzQ_wf hsp0_wf).mp hT2.1.1
              have hzval : (⟨(c.zBin : ℤ), c.stepInv⟩ : RatQ).val = (c.zBin : ℝ) / (c.stepInv : ℝ) := by
                unfold RatQ.val; push_cast; rfl
              linarith
          rcases hf_eq with rfl | rfl
          · rw [hq0] at hqr; injection hqr with h; injection h with hsp _; exact hsp ▸ hge0
          · rw [hq1] at hqr; injection hqr with h; injection h with hsp _
            unfold spEq at hspEq; simp only [Bool.and_eq_true] at hspEq
            have hq_eq := ratEq_val hsp0_wf hsp1_wf hspEq.1.1.1.1.1
            rw [← hsp, ← hq_eq]; exact hge0

/-- Monotonicity of `GroupSmoothedMassHyp`: a valid bound at upper endpoints `(vr', sg')`
    (such as `(g.volumeRatioHi / SCALE, g.sieveGapHi / SCALE)`) implies it at any smaller
    `(vr, sg)` with `0 ≤ vr ≤ vr'` and `0 ≤ 1 + sg ≤ 1 + sg'`. -/
theorem GroupSmoothedMassHyp.mono_of_le {k N : ℕ} {c : FiniteCellCert} {g : SwitchGroupCert}
    {vr sg vr' sg' : ℝ}
    (heven : Even N) (hN2 : 2 ≤ N) (hsi : 0 < c.stepInv) (hcut_lt_y : (g.cap - 1) / 3 < c.yBin)
    (hH : harmonicSum c.primeLogSteps ≤ Real.log (N : ℝ))
    (hK : (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ))
    (hlen : g.families.length % 2 = 0)
    (hpairs : (pairsOfFW g.families).all (fun pr => checkFamPair k c g pr.1 pr.2) = true)
    (hextra : checkGroupDecompExtra k c g = true)
    (h : GroupSmoothedMassHyp k c g N vr' sg')
    (hvr0 : 0 ≤ vr) (hvr : vr ≤ vr') (hsg0 : 0 ≤ 1 + sg) (hsg : sg ≤ sg') :
    GroupSmoothedMassHyp k c g N vr sg :=
  { core_le := h.core_le
    dbl_extra_le := fun f hf fd qi rIdx sIdx exHi hfeq sp mp hqr => by
      have hbd := h.dbl_extra_le f hf fd qi rIdx sIdx exHi hfeq sp mp hqr
      obtain ⟨sp', mp', wS, ciS, mdS, hqr', _, _, hvar, hexF, _, _, hrLo_p, hrHi_p, htr_nn, hmr_nn, _, _, _⟩ :=
        checkFamPair_extract hsi hcut_lt_y hlen hpairs hextra hf
      have hqr_f : (qrTreeOfChunk k).get (fwQrIdx f) = some (sp, mp) := by rw [hfeq]; exact hqr
      rw [hqr_f] at hqr'
      injection hqr' with hsp_eq; injection hsp_eq with hsp' _; subst hsp'
      have hex_nn := famExtraPrincMass_nonneg (zs := Real.exp ((((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ)))
        heven hN2 hsi hH hK hvar hexF ⟨(RatQ.isPos_iff.mp hrLo_p).2, (RatQ.isPos_iff.mp hrHi_p).2, htr_nn, hmr_nn⟩
      have hmul : vr * (1 + sg) ≤ vr' * (1 + sg') :=
        mul_le_mul hvr (by linarith) hsg0 (hvr0.trans hvr)
      exact (mul_le_mul_of_nonneg_left hmul hex_nn).trans hbd }

/-! ## Section 3: `build_switchGroupAnalyticHyp` -/

/-- Constructs `SwitchGroupAnalyticHyp` for any verified switch group `g` of cell `c` with
    `swNorm := swMellinNorm c N Z / P_R E_h N`, covering all family types (`.single`, `.double`,
    `.hybrid` sharp), both `.quad` and `.linear`, `oneMed`/`zeroMed`, `trans > 0`/`trans = 0`. -/
def build_switchGroupAnalyticHyp
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {k fsiQ mpId N : ℕ} {c : FiniteCellCert} {profs : List (RatQ × ProfOut)} {g : SwitchGroupCert}
    (heven : Even N)
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hBasic : checkCellBasic c = true)
    (hGrp : checkGroupFull k fsiQ c profs g mpId = true)
    (hGap : ∃ gap28 : ℤ, runSwGapDp28 (swBinOf c.stepInv) ((g.cap - 1) / 3) g.cap = some gap28 ∧
      ceilDiv gap28 SW18 ≤ g.sieveGapHi)
    (hExtra_h : (headBinsFor c.stepInv c.swFoldPrime).ble c.zBin = true)
    (hExtra_g : checkGroupDecompExtra k c g = true)
    (hEnv : EnvWindowValid k N) (hQr : QrEntryValid k) (hMom : GroupMomValid c g)
    (hSmMass : GroupSmoothedMassHyp k c g N
      (sieveVolume N (Real.exp ((((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ))) /
        sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))))
      ((rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) (swDecompAllPrimes c.stepInv ((g.cap - 1) / 3))).1 g.cap)) :
    let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
    let Y := Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))
    let spg := groupQSpan k ⟨c.yBin, c.stepInv⟩ g
    let Qlo := if spg.1 then Real.exp spg.2.1.val else 0
    let Qhi := if spg.1 then Real.exp spg.2.2.1.val else 0
    SwitchGroupAnalyticHyp sharedGridsExt (envTabOfChunk k) (chunkQrTabOf k) c g N
      (sieveVolume N Z) (groupTripleSum c.mode N Z Y Qlo Qhi spg.2.2.2.1) := by
  intro Z Y spg Qlo Qhi
  obtain ⟨hmaxB, hsi, _, hbDen, ha2, hN2, hN_pos, hzy, hzmax, hz_exp,
    hb64, hz64, hz16, hJ4, hH_lt, hK, hvolLo, hswNorm_ok⟩ := checkCellBasic_extract hBasic hlo
  obtain ⟨_, hz_le_cut, hcut_lt_y, hcap3, hcut64, hcut_le, hlen,
    hEndFee, hVolRat, hMiss, hpairs, hspanOk⟩ := checkGroupFull_extract hGrp
  have hh_le : headBinsFor c.stepInv c.swFoldPrime ≤ c.zBin := Nat.ble_eq.mp hExtra_h
  set cutoff := (g.cap - 1) / 3
  set zs : ℝ := Real.exp ((cutoff : ℝ) / (c.stepInv : ℝ))
  set T := swCanonicalTail c.stepInv c.swFoldPrime cutoff
  set H := (headBlockFor c.stepInv c.swFoldPrime).reverse
  set allPrimes := swDecompAllPrimes c.stepInv cutoff
  set gAll : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1)
  set E_h := (H.map Prod.fst).toFinset
  set T_N := T.filter (fun l => decide (¬ l.1 ∣ N))
  set H_N := H.filter (fun l => decide (¬ l.1 ∣ N))
  set primesN := T_N ++ H_N
  obtain ⟨hTH, hTH_all, hTH_fin, hsorted_all, hsorted_TH, hpr_all, hnd_all, hcover_all, hcap_all, hEh_z⟩ :=
    sw_sieve_TH_and_allPrimes hGRH heven hmaxB hcut_le hh_le hz_le_cut hcap3
  have hEh_in_Z : ∀ p ∈ E_h, p.Prime ∧ 3 ≤ p ∧ (p : ℝ) ≤ Z := fun p hp => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact hEh_z x hx
  have hEh3 : ∀ p ∈ E_h, 3 ≤ p := fun p hp => (hEh_in_Z p hp).2.1
  have hVNz_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
  have hVzs_pos : 0 < sieveVolume N zs := sieveVolume_pos_of_even heven zs
  have hPR_pos : 0 < P_R E_h N := P_R_pos hEh3 N
  have hX_pos : 0 < weightNormalizer c.mode (N : ℝ) := weightNormalizer_pos c.mode (Nat.cast_pos.mpr hN_pos)
  set volRatio : ℝ := sieveVolume N zs / sieveVolume N Z
  set sieveGap : ℝ := (rosserExpectedGap gAll allPrimes).1 g.cap
  set swNorm : ℝ := swMellinNorm c N Z / P_R E_h N
  -- Nonnegativity & enclosure of `volRatio`, `sieveGap`, `swNorm`, `smoothedMass`
  have hvr0 : 0 ≤ volRatio := div_nonneg hVzs_pos.le hVNz_pos.le
  have hgap_nn : 0 ≤ sieveGap :=
    (rosserExpectedGap_nonneg allPrimes fun q hq => by
      have h3 : (3 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast (hpr_all q hq).2
      refine ⟨by dsimp [gAll]; exact div_nonneg zero_le_one (by linarith), ?_⟩
      dsimp [gAll]; rw [div_lt_one (by linarith)]; linarith).1 g.cap
  have hgap0 : 0 ≤ 1 + sieveGap := by linarith
  have hswNorm0 : 0 ≤ swNorm := by
    have hmul := swMellinNorm_div_PR_mul_normalizer c heven hN_pos hEh3 (Z := Z)
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by lia : 1 ≤ N))
    have hpref_nn : 0 ≤ swMellinPref c N := swMellinPref_nonneg hN2 (fun _ => ⟨hJ4, hH_lt.le⟩) hK
    have hrhs : 0 ≤ Real.log (N : ℝ) * Real.sqrt (N : ℝ) * swMellinPref c N / P_R E_h N :=
      div_nonneg (mul_nonneg (mul_nonneg hlog_nn (Real.sqrt_nonneg _)) hpref_nn) hPR_pos.le
    exact nonneg_of_mul_nonneg_left (hmul ▸ hrhs) (mul_pos hX_pos hVNz_pos)
  have hbins_valid : ∀ j ∈ Finset.Icc 1 (maxSwBinOf c.stepInv), SwBin18Valid c.stepInv j (swBinOf c.stepInv j) :=
    fun j hj => (swBinOf_valid_of_maxSwBinOf hGRH hmaxB (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2).binValid
  have hv28_le : ((computeVolLo28 (swBinOf c.stepInv) c.zBin : ℤ) : ℝ) / (SW28 : ℝ) ≤ P_R E_h N * sieveVolume N Z :=
    computeVolLo28_sound_mul_PR hsi heven
      (fun j hj => hbins_valid j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hzmax⟩))
      hEh_in_Z
  have hvolLo_le_VNz : (c.volumeLo : ℝ) / (SCALE : ℝ) ≤ sieveVolume N Z := by
    have hsw : (SW28 : ℝ) = (SW18 : ℝ) * (SCALE : ℝ) := by norm_num [SW28, SW18, SCALE]
    have h1 : (c.volumeLo : ℝ) / (SCALE : ℝ) ≤ ((computeVolLo28 (swBinOf c.stepInv) c.zBin : ℤ) : ℝ) / (SW28 : ℝ) := by
      rw [hsw, div_le_div_iff₀ (by norm_num [SCALE] : (0 : ℝ) < (SCALE : ℝ)) (by norm_num [SW18, SCALE] : (0 : ℝ) < (SW18 : ℝ) * (SCALE : ℝ))]
      have hcast : (c.volumeLo : ℝ) * (SW18 : ℝ) ≤ ((computeVolLo28 (swBinOf c.stepInv) c.zBin : ℤ) : ℝ) := by
        exact_mod_cast hvolLo
      nlinarith [show (0 : ℝ) < (SCALE : ℝ) by norm_num [SCALE]]
    have h2 : P_R E_h N * sieveVolume N Z ≤ sieveVolume N Z := by
      calc P_R E_h N * sieveVolume N Z ≤ 1 * sieveVolume N Z :=
            mul_le_mul_of_nonneg_right (P_R_le_one hEh3 N) hVNz_pos.le
        _ = sieveVolume N Z := one_mul _
    exact h1.trans (hv28_le.trans h2)
  have hnorm_encl : SciHi.MemUpper swNorm c.swNormSci :=
    checkSwNormCert28_sound_div_PR hswNorm_ok heven hN_pos ha2 hlo hhi
      (fun _ => ⟨hJ4, hH_lt.le⟩) hEh3 hv28_le
  have hvr_encl : volRatio ≤ (g.volumeRatioHi : ℝ) / (SCALE : ℝ) :=
    checkVolumeRatioCert28_sound hVolRat heven hN_pos hz_exp hhi hb64 hcut64 hz64
      (fun j hj => hbins_valid j (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; lia,
        (Finset.mem_Icc.mp hj).2.trans hcut_le⟩))
      (checkMissConsec_sound hsi hz16 hMiss)
  have hgap_encl : sieveGap ≤ (g.sieveGapHi : ℝ) / (SCALE : ℝ) := by
    obtain ⟨gap28, hrun, hceil⟩ := hGap
    have hrun_le := runSwGapDp28_sound hsi hcap3
      (fun j hj => hbins_valid j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        (Finset.mem_Icc.mp hj).2.trans hcut_le⟩)) hrun
    have hsw : (SW28 : ℝ) = (SW18 : ℝ) * (SCALE : ℝ) := by norm_num [SW28, SW18, SCALE]
    have hsc_pos : (0 : ℝ) < (SCALE : ℝ) := by norm_num [SCALE]
    have hc1 : (gap28 : ℝ) / (SW28 : ℝ) ≤ (ceilDiv gap28 SW18 : ℝ) / (SCALE : ℝ) := by
      rw [hsw, ← div_div]
      exact div_le_div_of_nonneg_right (int_div_le_ceilDiv_real gap28 (by norm_num [SW18])) hsc_pos.le
    have hc2 : (ceilDiv gap28 SW18 : ℝ) / (SCALE : ℝ) ≤ (g.sieveGapHi : ℝ) / (SCALE : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hceil) hsc_pos.le
    exact hrun_le.trans (hc1.trans hc2)
  -- Per-family decomposition bound
  let smFn : FamilyWitness → ℝ := fun f =>
    match (qrTreeOfChunk k).get (fwQrIdx f) with
    | some (sp, _) => famCorePrincMass k c N zs sp f
    | none => 0
  let remFn : FamilyWitness → ℝ := fun f =>
    match (qrTreeOfChunk k).get (fwQrIdx f) with
    | some (sp, _) => famRemReal k c T H g.cap N sp f
    | none => 0
  let extraFn : FamilyWitness → ℝ := fun f =>
    match (qrTreeOfChunk k).get (fwQrIdx f) with
    | some (sp, _) => famExtraPrincMass k c N zs sp f * (volRatio * (1 + sieveGap))
    | none => 0
  have hsm0 : 0 ≤ (g.families.map smFn).sum :=
    List.sum_nonneg fun x hx => by
      obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx
      dsimp only [smFn]
      cases (qrTreeOfChunk k).get (fwQrIdx f) with
      | none => exact le_rfl
      | some p => exact famCorePrincMass_nonneg heven hN2 hH_lt.le hK
  -- Master `hdecomp`: `groupTripleSum = groupEndpointSum + groupSievedSum ≤ ...`
  have hdecomp : groupTripleSum c.mode N Z Y Qlo Qhi spg.2.2.2.1 ≤
      ((g.families.map smFn).sum * (volRatio * (1 + sieveGap)) +
       (g.families.map extraFn).sum +
       swNorm * (g.families.map remFn).sum +
       (g.endHi : ℝ) / (SCALE : ℝ)) * (weightNormalizer c.mode (N : ℝ) * sieveVolume N Z) := by
    rw [groupTripleSum_eq_endpoint_add_sieved c.mode N Z Y Qlo Qhi zs spg.2.2.2.1]
    have hend_bd := checkEndFeeCert_sound (Z := Z) (Y := Y) (Qlo := Qlo) (Qhi := Qhi)
      spg.2.2.2.1 hEndFee heven hN_pos hlo hhi hvolLo_le_VNz
    have hprimesN_eq : primesN = (T ++ H).filter (fun l => decide (¬ l.1 ∣ N)) := by
      simp [primesN, T_N, H_N, List.filter_append]
    have hsorted_N : SortedCosts primesN := hprimesN_eq ▸ sortedCosts_sublist List.filter_sublist hsorted_TH
    have hnd_N : (primesN.map Prod.fst).Nodup := hprimesN_eq ▸ (List.filter_sublist.map Prod.fst).nodup hTH.nd_TH
    have hpr_N : ∀ q ∈ primesN, q.1.Prime := fun q hq => by
      rcases List.mem_append.mp hq with h1 | h2
      · exact (hTH.Et_pr q (List.mem_filter.mp h1).1).1
      · exact (hTH.Eh_pr q (List.mem_filter.mp h2).1).1
    have hle_zs_N : ∀ q ∈ primesN, (q.1 : ℝ) ≤ zs := fun q hq => by
      rcases List.mem_append.mp hq with h1 | h2
      · exact (hTH.Et_pr q (List.mem_filter.mp h1).1).2.2
      · exact (hTH.Eh_pr q (List.mem_filter.mp h2).1).2.2
    have hsieved_le := groupSievedSum_le_sum_famTotal (N := N) hN2 hsi hbDen hhi hH_lt.le hK
      hsorted_N hpr_N hnd_N hle_zs_N hlen hpairs hExtra_g hspanOk
    -- Bound each family term `famTotalSievedSum ≤ (smFn f * (volRatio*(1+gap)) + extraFn f + swNorm * remFn f) * (X * V_N(Z))`
    have hfam_le : ∀ f ∈ g.families,
        (match (qrTreeOfChunk k).get (fwQrIdx f) with
          | some (sp, _) => famTotalSievedSum k c primesN g.cap N sp f
          | none => 0) ≤
        (smFn f * (volRatio * (1 + sieveGap)) + extraFn f + swNorm * remFn f) *
          (weightNormalizer c.mode (N : ℝ) * sieveVolume N Z) := by
      intro f hf
      obtain ⟨sp, mp, wS, ciS, mdS, hqr, hwS, _, hvar, hexF,
        hqLo_p, hqHi_p, hrLo_p, hrHi_p, htr_nn, hmr_nn, _, _, hcut_lt_rLo⟩ :=
        checkFamPair_extract hsi hcut_lt_y hlen hpairs hExtra_g hf
      have hz_le_qLo := checkFamPair_qLo_ge_zBin hsi hzy hlen hpairs hExtra_g hf hqr
      have hEh_qLo : ∀ l ∈ H, l.1.Prime ∧ (l.1 : ℝ) ≤ Real.exp sp.qLo.val := fun l hl =>
        ⟨(hEh_z l hl).1, (hEh_z l hl).2.2.trans (Real.exp_le_exp.mpr hz_le_qLo)⟩
      have hEt_zs : ∀ l ∈ T, l.1.Prime ∧ (l.1 : ℝ) ≤ zs := fun l hl =>
        ⟨(hTH.Et_pr l hl).1, (hTH.Et_pr l hl).2.2⟩
      have hsplit := famTotalSievedSum_le_princ_add_nonprinc (N := N) heven hN2 hsi hH_lt.le hK
        hqr hwS hvar ⟨hqLo_p, hqHi_p, hrLo_p, hrHi_p, htr_nn, hmr_nn⟩ hexF
        hTH_all hTH_fin hsorted_all hpr_all hnd_all hcover_all hcap_all
        hEt_zs hEh_qLo hTH.disj_TH hcut_lt_rLo
      have hnp := nonprinc_term_le_swNorm_mul_famRemReal (k := k) (c := c) (g := g) (sp := sp) (f := f)
        heven hN2 (fun _ => hH_lt) hK hTH
      dsimp only [smFn, extraFn, remFn]
      rw [hqr]
      dsimp only
      calc famTotalSievedSum k c primesN g.cap N sp f
          ≤ (famCorePrincMass k c N zs sp f + famExtraPrincMass k c N zs sp f) *
              (volRatio * (1 + sieveGap)) * (weightNormalizer c.mode (N : ℝ) * sieveVolume N Z) +
            (Real.log (N : ℝ) / (fwFacDen f : ℝ)) * ‖famNonPrincSum k c T_N H_N g.cap N sp f‖ := hsplit
        _ ≤ (famCorePrincMass k c N zs sp f + famExtraPrincMass k c N zs sp f) *
              (volRatio * (1 + sieveGap)) * (weightNormalizer c.mode (N : ℝ) * sieveVolume N Z) +
            swNorm * (weightNormalizer c.mode (N : ℝ) * sieveVolume N Z) * famRemReal k c T H g.cap N sp f :=
            add_le_add le_rfl hnp
        _ = (famCorePrincMass k c N zs sp f * (volRatio * (1 + sieveGap)) +
              famExtraPrincMass k c N zs sp f * (volRatio * (1 + sieveGap)) +
              swNorm * famRemReal k c T H g.cap N sp f) *
            (weightNormalizer c.mode (N : ℝ) * sieveVolume N Z) := by ring
    -- Sum `hfam_le` over `g.families`
    have hsum_le : ∀ (L : List FamilyWitness), (∀ f ∈ L,
          (match (qrTreeOfChunk k).get (fwQrIdx f) with
            | some (sp, _) => famTotalSievedSum k c primesN g.cap N sp f
            | none => 0) ≤
          (smFn f * (volRatio * (1 + sieveGap)) + extraFn f + swNorm * remFn f) *
            (weightNormalizer c.mode (N : ℝ) * sieveVolume N Z)) →
        (L.map fun f => match (qrTreeOfChunk k).get (fwQrIdx f) with
          | some (sp, _) => famTotalSievedSum k c primesN g.cap N sp f
          | none => 0).sum ≤
        ((L.map smFn).sum * (volRatio * (1 + sieveGap)) +
         (L.map extraFn).sum + swNorm * (L.map remFn).sum) *
          (weightNormalizer c.mode (N : ℝ) * sieveVolume N Z) := by
      intro L hL
      induction L with
      | nil => simp
      | cons a rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have ha := hL a List.mem_cons_self
        have hrest := ih fun f hf => hL f (List.mem_cons_of_mem _ hf)
        linarith
    have hs_tot := hsieved_le.trans (hsum_le g.families hfam_le)
    linarith
  exact
    { smoothedMass := (g.families.map smFn).sum
      volRatio := volRatio
      sieveGap := sieveGap
      swNorm := swNorm
      remOf := remFn
      extraOf := extraFn
      endFee := (g.endHi : ℝ) / (SCALE : ℝ)
      hVNz_pos := hVNz_pos
      hsm0 := hsm0
      hvr0 := hvr0
      hgap0 := hgap0
      hswNorm0 := hswNorm0
      hdecomp := hdecomp
      hsm_encl := hSmMass.core_le
      hvr_encl := hvr_encl
      hgap_encl := hgap_encl
      hnorm_encl := hnorm_encl
      hend_encl := le_rfl
      hfam_encl := fun f hf =>
        build_familyAnalyticHyp heven hN2 hsi hbDen hhi hH_lt.le hK hcut_lt_y hlen hvr0 hgap0
          kernelMoments_ok hTH hEnv hQr hMom hpairs hExtra_g hSmMass hf }

/-! ## Section 4: `decomp_checkCellTiling_sound` & `cell_switched_bound_of_decomp` -/

private lemma checkCellTiling_go_sound {k : ℕ} {yQ bQ maxQ : RatQ}
    (hy : yQ.WF) (hmax : maxQ.WF) :
    ∀ (gs : List SwitchGroupCert) (prevQ : RatQ) (hasZero ok : Bool),
      prevQ.WF →
      (∀ g ∈ gs, ∀ pr ∈ pairsOfFW g.families,
        ∃ sp mp, (qrTreeOfChunk k).get (fwQrIdx pr.1) = some (sp, mp) ∧ sp.qLo.WF ∧ sp.qHi.WF) →
      checkCellTiling.go k yQ bQ maxQ gs prevQ hasZero ok = true →
      (∀ u : ℝ, prevQ.val < u → u ≤ maxQ.val →
        ∃ g ∈ gs, let spg := groupQSpan k yQ g; spg.1 = true ∧ spg.2.1.val < u ∧ u ≤ spg.2.2.1.val) ∧
      (RatQ.lt ((RatQ.ofNat 3).mul yQ) bQ = true →
        hasZero = true ∨ ∃ g ∈ gs, (groupQSpan k yQ g).2.2.2.1 = true)
  | [], prevQ, hasZero, ok, hprev, _, hgo => by
    simp only [checkCellTiling.go, Bool.and_eq_true] at hgo
    obtain ⟨⟨_, hle⟩, hZ⟩ := hgo
    have hle_val := (RatQ.le_iff hmax hprev).mp hle
    refine ⟨fun u hu1 hu2 => by linarith, fun hlt => ?_⟩
    simp only [hlt, Bool.not_true, Bool.or_false] at hZ
    exact Or.inl hZ
  | g :: rest, prevQ, hasZero, ok, hprev, hwf, hgo => by
    unfold checkCellTiling.go at hgo
    dsimp only at hgo
    set spg := groupQSpan k yQ g
    have hwf_g := hwf g List.mem_cons_self
    have hwf_rest : ∀ g' ∈ rest, ∀ pr ∈ pairsOfFW g'.families,
        ∃ sp mp, (qrTreeOfChunk k).get (fwQrIdx pr.1) = some (sp, mp) ∧ sp.qLo.WF ∧ sp.qHi.WF :=
      fun g' hg' => hwf g' (List.mem_cons_of_mem _ hg')
    have hgo_ok : ∀ (gs' : List SwitchGroupCert) (p' : RatQ) (hz' : Bool),
        checkCellTiling.go k yQ bQ maxQ gs' p' hz' false = false := by
      intro gs'
      induction gs' with
      | nil => intro _ _; simp [checkCellTiling.go]
      | cons g' r' ih' =>
        intro p' hz'
        unfold checkCellTiling.go; dsimp only
        split_ifs <;> simp [ih']
    by_cases h1 : spg.1 = true
    · simp only [spg, h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hgo
      have hok' : (ok && spg.2.2.2.2 && RatQ.le spg.2.1 prevQ) = true := by
        cases hc : (ok && spg.2.2.2.2 && RatQ.le spg.2.1 prevQ)
        · rw [hc] at hgo; exact absurd hgo (by rw [hgo_ok]; exact Bool.false_ne_true)
        · rfl
      simp only [Bool.and_eq_true] at hok'
      have hsp_wf : spg.2.1.WF ∧ spg.2.2.1.WF :=
        (groupQSpan_go_sound k yQ hy (pairsOfFW g.families) false ⟨0, 1⟩ ⟨0, 1⟩ false true
          (fun h => absurd h Bool.false_ne_true) hwf_g hok'.1.2).1 h1
      set prevQ' := if RatQ.le prevQ spg.2.2.1 then spg.2.2.1 else prevQ
      have hprev'_wf : prevQ'.WF := by
        dsimp only [prevQ']; split_ifs <;> [exact hsp_wf.2; exact hprev]
      obtain ⟨ihOne, ihZero⟩ := checkCellTiling_go_sound hy hmax rest prevQ' (hasZero || spg.2.2.2.1)
        (ok && spg.2.2.2.2 && RatQ.le spg.2.1 prevQ) hprev'_wf hwf_rest hgo
      refine ⟨fun u hu1 hu2 => ?_, fun hlt => ?_⟩
      · have hqlo_le : spg.2.1.val ≤ prevQ.val := (RatQ.le_iff hsp_wf.1 hprev).mp hok'.2
        by_cases hle_hi : u ≤ spg.2.2.1.val
        · exact ⟨g, List.mem_cons_self, h1, lt_of_le_of_lt hqlo_le hu1, hle_hi⟩
        · have hprev'_le : prevQ'.val < u := by
            dsimp only [prevQ']
            split_ifs
            · exact lt_of_not_ge hle_hi
            · exact hu1
          obtain ⟨g', hg', hcov⟩ := ihOne u hprev'_le hu2
          exact ⟨g', List.mem_cons_of_mem _ hg', hcov⟩
      · rcases ihZero hlt with hhz | ⟨g', hg', hgZ⟩
        · rcases Bool.or_eq_true_iff.mp hhz with h0 | hZ
          · exact Or.inl h0
          · exact Or.inr ⟨g, List.mem_cons_self, hZ⟩
        · exact Or.inr ⟨g', List.mem_cons_of_mem _ hg', hgZ⟩
    · have h1f : spg.1 = false := Bool.eq_false_iff.mpr h1
      simp only [spg, h1f, Bool.not_false, ↓reduceIte] at hgo
      obtain ⟨ihOne, ihZero⟩ := checkCellTiling_go_sound hy hmax rest prevQ (hasZero || spg.2.2.2.1)
        (ok && spg.2.2.2.2) hprev hwf_rest hgo
      refine ⟨fun u hu1 hu2 => ?_, fun hlt => ?_⟩
      · obtain ⟨g', hg', hcov⟩ := ihOne u hu1 hu2
        exact ⟨g', List.mem_cons_of_mem _ hg', hcov⟩
      · rcases ihZero hlt with hhz | ⟨g', hg', hgZ⟩
        · rcases Bool.or_eq_true_iff.mp hhz with h0 | hZ
          · exact Or.inl h0
          · exact Or.inr ⟨g, List.mem_cons_self, hZ⟩
        · exact Or.inr ⟨g', List.mem_cons_of_mem _ hg', hgZ⟩

/-- Soundness of `checkCellTiling`: discharges both `hCoverOne` and `hCoverZero` for
    `SwitchedAnalyticBridge.switchedTripleSum_le_of_certs`. -/
theorem decomp_checkCellTiling_sound {k N : ℕ} {c : FiniteCellCert}
    (hsi : 0 < c.stepInv) (hbDen : 0 < c.bDen)
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hTiling : checkCellTiling k c = true)
    (hExtra : checkCellDecompExtra k c = true) :
    let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
    let Y := Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))
    let qLo : SwitchGroupCert → ℝ := fun g =>
      let spg := groupQSpan k ⟨c.yBin, c.stepInv⟩ g
      if spg.1 then Real.exp spg.2.1.val else 0
    let qHi : SwitchGroupCert → ℝ := fun g =>
      let spg := groupQSpan k ⟨c.yBin, c.stepInv⟩ g
      if spg.1 then Real.exp spg.2.2.1.val else 0
    let incZero : SwitchGroupCert → Bool := fun g => (groupQSpan k ⟨c.yBin, c.stepInv⟩ g).2.2.2.1
    (∀ t ∈ oneMedTriples N Z Y, ∃ g ∈ c.switchGroups, qLo g < (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ qHi g) ∧
    ((zeroMedTriples N Y).Nonempty → ∃ g ∈ c.switchGroups, incZero g = true) := by
  intro Z Y qLo qHi incZero
  set zQ : RatQ := ⟨c.zBin, c.stepInv⟩
  set yQ : RatQ := ⟨c.yBin, c.stepInv⟩
  set bQ : RatQ := ⟨c.bNum, c.bDen⟩
  set maxQ : RatQ := RatQ.min yQ (bQ.sub ((RatQ.ofNat 2).mul yQ))
  have hz_wf : zQ.WF := hsi
  have hy_wf : yQ.WF := hsi
  have hb_wf : bQ.WF := hbDen
  have hmax_wf : maxQ.WF := by
    dsimp only [maxQ, RatQ.min]; split_ifs <;> [exact hy_wf; exact RatQ.sub_wf ..]
  have hmax_val : maxQ.val = min yQ.val (bQ.val - 2 * yQ.val) := by
    have h2wf : (RatQ.ofNat 2).WF := by unfold RatQ.ofNat RatQ.WF; exact Nat.zero_lt_one
    have hsub : (bQ.sub ((RatQ.ofNat 2).mul yQ)).val = bQ.val - 2 * yQ.val := by
      rw [RatQ.sub_val hb_wf (RatQ.mul_wf ..), RatQ.mul_val h2wf hy_wf]
      have h2 : (RatQ.ofNat 2).val = 2 := by unfold RatQ.ofNat RatQ.val; norm_num
      rw [h2]
    dsimp only [maxQ, RatQ.min]
    split_ifs with hle
    · have h := (RatQ.le_iff hy_wf (RatQ.sub_wf ..)).mp hle
      rw [hsub] at h; exact (min_eq_left h).symm
    · have h := mt (RatQ.le_iff hy_wf (RatQ.sub_wf ..)).mpr hle
      rw [hsub] at h ⊢; exact (min_eq_right (le_of_not_ge h)).symm
  -- Extract QR well-formedness from `checkCellDecompExtra`
  unfold checkCellDecompExtra at hExtra
  simp only [Bool.and_eq_true] at hExtra
  have hwf_gs : ∀ g ∈ c.switchGroups, ∀ pr ∈ pairsOfFW g.families,
      ∃ sp mp, (qrTreeOfChunk k).get (fwQrIdx pr.1) = some (sp, mp) ∧ sp.qLo.WF ∧ sp.qHi.WF := by
    intro g hg pr hpr
    rcases pr with ⟨f0, f1⟩
    dsimp only
    have hex_g := List.all_eq_true.mp hExtra.2 g hg
    have hex_f := List.all_eq_true.mp hex_g f0 (mem_of_mem_pairsOfFW hpr).1
    unfold checkFamDecompExtra at hex_f
    cases hq : (qrTreeOfChunk k).get (fwQrIdx f0) with
    | none => simp [hq] at hex_f
    | some p =>
      rcases p with ⟨sp, mp⟩
      simp only [hq] at hex_f
      refine ⟨sp, mp, rfl, ?_⟩
      cases f0 with
      | single _ _ _ =>
        simp only [Bool.and_eq_true] at hex_f
        exact ⟨(RatQ.isPos_iff.mp hex_f.1.1.1.1.1.1.1.1.1.1).2,
               (RatQ.isPos_iff.mp hex_f.1.1.1.1.1.1.1.1.1.2).2⟩
      | double _ _ _ _ _ =>
        simp only [Bool.and_eq_true] at hex_f
        exact ⟨(RatQ.isPos_iff.mp hex_f.1.1.1.1.1.1.1.1.1.1).2,
               (RatQ.isPos_iff.mp hex_f.1.1.1.1.1.1.1.1.1.2).2⟩
      | hybrid _ _ _ _ _ _ =>
        simp only [Bool.and_eq_true] at hex_f
        exact ⟨(RatQ.isPos_iff.mp hex_f.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1).2,
               (RatQ.isPos_iff.mp hex_f.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2).2⟩
  obtain ⟨hCovOne, hCovZero⟩ := checkCellTiling_go_sound hy_wf hmax_wf c.switchGroups zQ false true
    hz_wf hwf_gs hTiling
  have hz_val : zQ.val = (c.zBin : ℝ) / (c.stepInv : ℝ) := by unfold zQ RatQ.val; push_cast; rfl
  have hy_val : yQ.val = (c.yBin : ℝ) / (c.stepInv : ℝ) := by unfold yQ RatQ.val; push_cast; rfl
  have hb_val : bQ.val = (c.bNum : ℝ) / (c.bDen : ℝ) := by unfold bQ RatQ.val; push_cast; rfl
  refine ⟨?_, ?_⟩
  · intro t ht
    obtain ⟨hq, hr, hs, _, _, _, hZq, hqY, hYr, hrs, hprod, _, _⟩ := mem_oneMedTriples_iff.mp ht
    have hq_pos : (0 : ℝ) < (t.1 : ℝ) := Nat.cast_pos.mpr hq.pos
    have hr_pos : (0 : ℝ) < (t.2.1 : ℝ) := Nat.cast_pos.mpr hr.pos
    have hs_pos : (0 : ℝ) < (t.2.2 : ℝ) := Nat.cast_pos.mpr hs.pos
    have hq_gt : zQ.val < Real.log (t.1 : ℝ) := by
      rw [hz_val]; exact (Real.lt_log_iff_exp_lt hq_pos).mpr hZq
    have hq_le_y : Real.log (t.1 : ℝ) ≤ yQ.val := by
      rw [hy_val]; exact (Real.log_le_iff_le_exp hq_pos).mpr hqY
    have hr_gt_y : yQ.val < Real.log (t.2.1 : ℝ) := by
      rw [hy_val]; exact (Real.lt_log_iff_exp_lt hr_pos).mpr hYr
    have hs_gt_y : yQ.val < Real.log (t.2.2 : ℝ) := by
      have hYs : Y < (t.2.2 : ℝ) := lt_trans hYr (by exact_mod_cast hrs)
      rw [hy_val]; exact (Real.lt_log_iff_exp_lt hs_pos).mpr hYs
    have hprod_log : Real.log (t.1 : ℝ) + Real.log (t.2.1 : ℝ) + Real.log (t.2.2 : ℝ) < bQ.val := by
      have hmul : Real.log (((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ)) =
          Real.log (t.1 : ℝ) + Real.log (t.2.1 : ℝ) + Real.log (t.2.2 : ℝ) := by
        push_cast
        rw [Real.log_mul (mul_pos hq_pos hr_pos).ne' hs_pos.ne', Real.log_mul hq_pos.ne' hr_pos.ne']
      rw [← hmul, hb_val]
      have hlt : Real.log (((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ)) < Real.log (N : ℝ) :=
        Real.log_lt_log (by exact_mod_cast mul_pos (mul_pos hq.pos hr.pos) hs.pos) (by exact_mod_cast hprod)
      linarith
    have hq_le_max : Real.log (t.1 : ℝ) ≤ maxQ.val := by
      rw [hmax_val]; exact le_min hq_le_y (by linarith)
    obtain ⟨g, hg, h1, hlo_g, hhi_g⟩ := hCovOne (Real.log (t.1 : ℝ)) hq_gt hq_le_max
    refine ⟨g, hg, ?_, ?_⟩
    · dsimp only [qLo]; simp only [show (groupQSpan k ⟨c.yBin, c.stepInv⟩ g).1 = true from h1, ↓reduceIte]
      exact (Real.lt_log_iff_exp_lt hq_pos).mp hlo_g
    · dsimp only [qHi]; simp only [show (groupQSpan k ⟨c.yBin, c.stepInv⟩ g).1 = true from h1, ↓reduceIte]
      exact (Real.log_le_iff_le_exp hq_pos).mp hhi_g
  · rintro ⟨t, ht⟩
    obtain ⟨hq, hr, hs, _, _, _, hYq, hqr, hrs, hprod, _, _⟩ := mem_zeroMedTriples_iff.mp ht
    have hq_pos : (0 : ℝ) < (t.1 : ℝ) := Nat.cast_pos.mpr hq.pos
    have hr_pos : (0 : ℝ) < (t.2.1 : ℝ) := Nat.cast_pos.mpr hr.pos
    have hs_pos : (0 : ℝ) < (t.2.2 : ℝ) := Nat.cast_pos.mpr hs.pos
    have hq_gt : yQ.val < Real.log (t.1 : ℝ) := by
      rw [hy_val]; exact (Real.lt_log_iff_exp_lt hq_pos).mpr hYq
    have hr_gt : yQ.val < Real.log (t.2.1 : ℝ) := by
      rw [hy_val]; exact (Real.lt_log_iff_exp_lt hr_pos).mpr (lt_trans hYq (by exact_mod_cast hqr))
    have hs_gt : yQ.val < Real.log (t.2.2 : ℝ) := by
      rw [hy_val]; exact (Real.lt_log_iff_exp_lt hs_pos).mpr
        (lt_trans hYq (by exact_mod_cast (lt_trans hqr hrs)))
    have h3y_lt_b : ((RatQ.ofNat 3).mul yQ).val < bQ.val := by
      have h3wf : (RatQ.ofNat 3).WF := by unfold RatQ.ofNat RatQ.WF; exact Nat.zero_lt_one
      rw [RatQ.mul_val h3wf hy_wf]
      have h3 : (RatQ.ofNat 3).val = 3 := by unfold RatQ.ofNat RatQ.val; norm_num
      rw [h3, hb_val]
      have hmul : Real.log (((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ)) =
          Real.log (t.1 : ℝ) + Real.log (t.2.1 : ℝ) + Real.log (t.2.2 : ℝ) := by
        push_cast
        rw [Real.log_mul (mul_pos hq_pos hr_pos).ne' hs_pos.ne', Real.log_mul hq_pos.ne' hr_pos.ne']
      have hlt : Real.log (((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ)) < Real.log (N : ℝ) :=
        Real.log_lt_log (by exact_mod_cast mul_pos (mul_pos hq.pos hr.pos) hs.pos) (by exact_mod_cast hprod)
      linarith
    have hlt_b : RatQ.lt ((RatQ.ofNat 3).mul yQ) bQ = true :=
      (RatQ.lt_iff (RatQ.mul_wf ..) hb_wf).mpr h3y_lt_b
    rcases hCovZero hlt_b with hfalse | hex
    · exact absurd hfalse Bool.false_ne_true
    · exact hex

private lemma checkCellFull_goGroups_mem {k fsiQ : ℕ} {c : FiniteCellCert} {profs : List (RatQ × ProfOut)} :
    ∀ (gs : List SwitchGroupCert) (ms : List ℕ),
      checkCellFull.goGroups k fsiQ c profs gs ms = true →
      ∀ g ∈ gs, ∃ mpId : ℕ, checkGroupFull k fsiQ c profs g mpId = true
  | [], _, _, _, hg => nomatch hg
  | g :: rest, [], h, g', hg' => by
    simp only [checkCellFull.goGroups, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hg' with rfl | hrest
    · exact ⟨0, h.1⟩
    · exact checkCellFull_goGroups_mem rest [] h.2 g' hrest
  | g :: rest, m :: ms, h, g', hg' => by
    simp only [checkCellFull.goGroups, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hg' with rfl | hrest
    · exact ⟨m, h.1⟩
    · exact checkCellFull_goGroups_mem rest ms h.2 g' hrest

/-- **Main cell theorem (`cell_switched_bound_of_decomp`)**: glues `build_switchGroupAnalyticHyp`
    and `decomp_checkCellTiling_sound` into `SwitchedAnalyticBridge.switchedTripleSum_le_of_certs`
    for any cell `c` verified by `CellCheckValid` + `checkCellDecompExtra` + witness bundle. -/
theorem cell_switched_bound_of_decomp
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {inv128 : ℕ → ℤ} {k N : ℕ} {c : FiniteCellCert}
    {totMainHi totRemHi totEndHi : ℤ}
    (heven : Even N)
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hFold : foldSwitchGroups sharedGridsExt (envTabOfChunk k) (chunkQrTabOf k) c c.switchGroups 0 0 0 =
      some (totMainHi, totRemHi, totEndHi))
    (hCell : CellCheckValid inv128 k c)
    (hExtra : checkCellDecompExtra k c = true)
    (hEnv : EnvWindowValid k N) (hQr : QrEntryValid k)
    (hMom : ∀ g ∈ c.switchGroups, GroupMomValid c g)
    (hGap : ∀ g ∈ c.switchGroups, ∃ gap28 : ℤ,
      runSwGapDp28 (swBinOf c.stepInv) ((g.cap - 1) / 3) g.cap = some gap28 ∧
      ceilDiv gap28 SW18 ≤ g.sieveGapHi)
    (hSmMass : ∀ g ∈ c.switchGroups, GroupSmoothedMassHyp k c g N
      (sieveVolume N (Real.exp ((((g.cap - 1) / 3 : ℕ) : ℝ) / (c.stepInv : ℝ))) /
        sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))))
      ((rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) (swDecompAllPrimes c.stepInv ((g.cap - 1) / 3))).1 g.cap)) :
    let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
    let Y := Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))
    switchedTripleSum c.mode N Z Y ≤
      (((totMainHi + totRemHi + totEndHi : ℤ) : ℝ) / (SCALE : ℝ)) *
        (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) := by
  have hFull_ex : ∀ (rt : RTable) (fsiQ : ℕ) (gMpIds : List ℕ),
      checkCellFull inv128 rt k fsiQ c gMpIds = true →
      checkCellBasic c = true ∧ checkCellTiling k c = true ∧
      ∀ g ∈ c.switchGroups, ∃ mpId : ℕ,
        checkGroupFull k fsiQ c (evalCellProfs inv128 rt c fsiQ) g mpId = true := by
    intro rt fsiQ gMpIds hFull
    unfold checkCellFull at hFull
    dsimp only at hFull
    have hcond_f : (!checkCellBasic c || !checkCellTiling k c ||
        (fsiQ % c.stepInv != 0) || (rt.fsiR % c.stepInv != 0)) = false := by
      cases h : (!checkCellBasic c || !checkCellTiling k c ||
          (fsiQ % c.stepInv != 0) || (rt.fsiR % c.stepInv != 0))
      · rfl
      · simp [h] at hFull
    simp only [hcond_f, Bool.false_eq_true, ↓reduceIte] at hFull
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hcond_f
    exact ⟨hcond_f.1.1.1, hcond_f.1.1.2, checkCellFull_goGroups_mem c.switchGroups gMpIds hFull⟩
  obtain ⟨fsiQ, fsiR, kStart, kEnd, gMpIds, _, _, _, _, _, _, _, hFull⟩ := hCell
  obtain ⟨hBasic, hTiling, hGrps⟩ := hFull_ex (buildRTable inv128 fsiR kStart kEnd (c.mode == .linear)) fsiQ gMpIds hFull
  have hBasicEx := checkCellBasic_extract hBasic hlo
  have hsi : 0 < c.stepInv := hBasicEx.2.1
  have hbDen : 0 < c.bDen := hBasicEx.2.2.2.1
  have hN_pos : 0 < N := hBasicEx.2.2.2.2.2.2.1
  have hzy : c.zBin ≤ c.yBin := hBasicEx.2.2.2.2.2.2.2.1
  have hEx := hExtra
  unfold checkCellDecompExtra at hEx
  simp only [Bool.and_eq_true] at hEx
  have hExtra_h : (headBinsFor c.stepInv c.swFoldPrime).ble c.zBin = true := hEx.1.1
  obtain ⟨hCoverOne, hCoverZero⟩ := decomp_checkCellTiling_sound hsi hbDen hhi hTiling hExtra
  let qLo : SwitchGroupCert → ℝ := fun g =>
    let spg := groupQSpan k ⟨c.yBin, c.stepInv⟩ g
    if spg.1 then Real.exp spg.2.1.val else 0
  let qHi : SwitchGroupCert → ℝ := fun g =>
    let spg := groupQSpan k ⟨c.yBin, c.stepInv⟩ g
    if spg.1 then Real.exp spg.2.2.1.val else 0
  let incZero : SwitchGroupCert → Bool := fun g => (groupQSpan k ⟨c.yBin, c.stepInv⟩ g).2.2.2.1
  refine switchedTripleSum_le_of_certs hGRH hFold heven hN_pos hsi hzy hlo hhi
    qLo qHi incZero hCoverOne hCoverZero fun g hg => ?_
  have hExtra_g : checkGroupDecompExtra k c g = true := List.all_eq_true.mp hEx.2 g hg
  exact build_switchGroupAnalyticHyp hGRH heven hlo hhi hBasic (Classical.choose_spec (hGrps g hg))
    (hGap g hg) hExtra_h hExtra_g hEnv hQr (hMom g hg) (hSmMass g hg)

end
end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
