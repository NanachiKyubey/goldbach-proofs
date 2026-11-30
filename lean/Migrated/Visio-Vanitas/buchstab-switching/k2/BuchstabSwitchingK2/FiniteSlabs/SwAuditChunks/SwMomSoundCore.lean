import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadInterface

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Pure-math soundness core of the Rosser conductor-moment DP (`SwMomSoundCore.lean`)

* `momOmega`, `momBinStepR`: per-prime tail weight and the real same-cost bin step.
* `momMassR`, `momDegR`: the exact tail/head conductor-moment quantities.
* `momTailVal`, `momTailDeg`: prime-by-prime recursions equal to `momMassR` / `momDegR`
  (`momMassR_eq_tailVal`, `momDegR_eq_tailDeg`).
* `momBinStep_sound`: one same-cost bin step is sound; `momFoldR_sound` folds it.
* `momDp_sound`: soundness of the folded DP against head seeds of `SwHeadSeedValid` shape.
* `momMassR_drop_big`, `momDegR_drop_big`: side-`false` primes of cost `≥ k / 3` are inert.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs

/-! ## Definitions -/

/-- Per-prime tail weight, so that `(∏ ℓ ∈ S, (ℓ : ℝ)) ^ (-σ) = ∏ ℓ ∈ S, momOmega σ ℓ`. -/
noncomputable def momOmega (σ : ℝ) (ℓ : ℕ) : ℝ := (ℓ : ℝ) ^ (-σ)

/-- Real same-cost bin step of the moment DP (rows indexed by capacity). -/
noncomputable def momBinStepR (cost rMax : ℕ) (c : ℕ → ℝ) (B0 B1 D0 D1 : ℕ → ℝ) :
    (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) :=
  let pick (r : ℕ) (X Y : ℕ → ℝ) : ℕ → ℝ := if r % 2 = 1 then Y else X
  (fun k => B0 k + ∑ r ∈ Finset.Icc 1 rMax,
      if swMinCap 0 r cost ≤ k then c r * pick r B0 B1 (k - r * cost) else 0,
   fun k => B1 k + ∑ r ∈ Finset.Icc 1 rMax,
      if swMinCap 1 r cost ≤ k then c r * pick r B1 B0 (k - r * cost) else 0,
   fun k => D0 k + ∑ r ∈ Finset.Icc 1 rMax,
      if swMinCap 0 r cost ≤ k then
        c r * (pick r D0 D1 (k - r * cost) + ((r * cost : ℕ) : ℝ) * pick r B0 B1 (k - r * cost)) else 0,
   fun k => D1 k + ∑ r ∈ Finset.Icc 1 rMax,
      if swMinCap 1 r cost ≤ k then
        c r * (pick r D1 D0 (k - r * cost) + ((r * cost : ℕ) : ℝ) * pick r B1 B0 (k - r * cost)) else 0)

/-- Tail/head conductor mass: tail list `T` of `(prime, cost)`, head list `H`, side `s`, capacity `k`. -/
noncomputable def momMassR (prim : Bool) (σ : ℝ) (T H : List (ℕ × ℕ)) (s : Bool) (k : ℕ) : ℝ :=
  ∑ D_t ∈ (T.map Prod.fst).toFinset.powerset, ∑ U_h ∈ (H.map Prod.fst).toFinset.powerset,
    (effInterpWeight prim σ U_h * (∏ ℓ ∈ D_t, (ℓ : ℝ)) ^ (-σ)) *
      |upperConductorCoeff (fun D_h => rosserSubsetWeight s k (T ++ H) (D_t ∪ D_h) /
          (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) (H.map Prod.fst).toFinset U_h|

/-- Degree-weighted tail/head conductor mass (head degrees read from `H.reverse`, i.e. from
    `headBlockFor si fp` when `H = (headBlockFor si fp).reverse`). -/
noncomputable def momDegR (prim : Bool) (σ : ℝ) (T H : List (ℕ × ℕ)) (s : Bool) (k : ℕ) : ℝ :=
  ∑ D_t ∈ (T.map Prod.fst).toFinset.powerset, ∑ U_h ∈ (H.map Prod.fst).toFinset.powerset,
    (effInterpWeight prim σ U_h * (∏ ℓ ∈ D_t, (ℓ : ℝ)) ^ (-σ)) *
      |upperConductorCoeff (fun D_h => rosserSubsetWeight s k (T ++ H) (D_t ∪ D_h) /
          (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) (H.map Prod.fst).toFinset U_h| *
      ((∑ ℓ ∈ D_t, (((T.lookup ℓ).getD 0 : ℕ) : ℝ)) + headDegOf H.reverse U_h)

/-- Head-only mass (the `SwHeadSeedValid` mass shape for `H = (headBlockFor si fp).reverse`). -/
noncomputable def momHeadMass (prim : Bool) (σ : ℝ) (H : List (ℕ × ℕ)) (s : Bool) (k : ℕ) : ℝ :=
  fullConductorSum (upperConductorCoeff (fun D_h => rosserSubsetWeight s k H D_h /
      (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) (H.map Prod.fst).toFinset)
    (effInterpWeight prim σ) (H.map Prod.fst).toFinset

/-- Head-only degree-weighted mass. -/
noncomputable def momHeadDeg (prim : Bool) (σ : ℝ) (H : List (ℕ × ℕ)) (s : Bool) (k : ℕ) : ℝ :=
  fullConductorSum (upperConductorCoeff (fun D_h => rosserSubsetWeight s k H D_h /
      (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) (H.map Prod.fst).toFinset)
    (fun U => effInterpWeight prim σ U * headDegOf H.reverse U) (H.map Prod.fst).toFinset

/-- Rows `(B0, B1, D0, D1)` of the moment DP. -/
abbrev MomRows : Type := (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)

/-- Mass row of side `s` (`false ↦ B0`, `true ↦ B1`). -/
def momRowB (R : MomRows) (s : Bool) : ℕ → ℝ := if s then R.2.1 else R.1

/-- Degree row of side `s` (`false ↦ D0`, `true ↦ D1`). -/
def momRowD (R : MomRows) (s : Bool) : ℕ → ℝ := if s then R.2.2.2 else R.2.2.1

/-- `momBinStepR` on packed rows. -/
noncomputable def momStepRows (j N : ℕ) (c : ℕ → ℝ) (R : MomRows) : MomRows :=
  momBinStepR j N c R.1 R.2.1 R.2.2.1 R.2.2.2

/-- Fold of the bin steps `j = h+1, …, h+n` with `rMax = cap / j` and coefficients `c j`. -/
noncomputable def momFoldR (cap h : ℕ) (c : ℕ → ℕ → ℝ) (R : MomRows) : ℕ → MomRows
  | 0 => R
  | n + 1 => momStepRows (h + n + 1) (cap / (h + n + 1)) (c (h + n + 1)) (momFoldR cap h c R n)

/-- Tail list `T_{h+n} = (P (h+n)).map (·, h+n) ++ … ++ (P (h+1)).map (·, h+1)`. -/
def momTailR (P : ℕ → List ℕ) (h : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n + 1 => (P (h + n + 1)).map (fun ℓ => (ℓ, h + n + 1)) ++ momTailR P h n

/-- Side after `r` sign flips. -/
def momFlip (s : Bool) (r : ℕ) : Bool := if r % 2 = 1 then !s else s

/-- Rosser admissibility of one prime of cost `c` at side `s`, capacity `k`. -/
abbrev momAdm (s : Bool) (k c : ℕ) : Prop := c ≤ k ∧ (s = true ∨ 3 * c < k)

/-- Admissibility of `r` same-cost primes (`r = 0` always admissible). -/
abbrev momBinOK (s : Bool) (k j r : ℕ) : Prop := r = 0 ∨ swMinCap s.toNat r j ≤ k

/-- Prime-by-prime tail recursion with terminal values `G`. -/
noncomputable def momTailVal (ω : ℕ → ℝ) (G : Bool → ℕ → ℝ) : List (ℕ × ℕ) → Bool → ℕ → ℝ
  | [], s, k => G s k
  | (p, c) :: rest, s, k =>
    momTailVal ω G rest s k +
      if momAdm s k c then ω p * momTailVal ω G rest (!s) (k - c) else 0

/-- Prime-by-prime degree recursion with terminal values `G` (mass) and `Dg` (degree). -/
noncomputable def momTailDeg (ω : ℕ → ℝ) (G Dg : Bool → ℕ → ℝ) :
    List (ℕ × ℕ) → Bool → ℕ → ℝ
  | [], s, k => Dg s k
  | (p, c) :: rest, s, k =>
    momTailDeg ω G Dg rest s k +
      if momAdm s k c then
        ω p * (momTailDeg ω G Dg rest (!s) (k - c) + (c : ℝ) * momTailVal ω G rest (!s) (k - c))
      else 0

/-- Value of a terminal function at the outcome of `rosserTailEval`. -/
def momEvalVal (G : Bool → ℕ → ℝ) : Option (Bool × ℕ × ℝ) → ℝ
  | none => 0
  | some t => G t.1 t.2.1

/-! ## Small algebraic helpers -/

theorem momTailVal_cons (ω : ℕ → ℝ) (G : Bool → ℕ → ℝ) (p c : ℕ) (rest : List (ℕ × ℕ))
    (s : Bool) (k : ℕ) :
    momTailVal ω G ((p, c) :: rest) s k = momTailVal ω G rest s k +
      if momAdm s k c then ω p * momTailVal ω G rest (!s) (k - c) else 0 := by
  simp only [momTailVal]

theorem momTailDeg_cons (ω : ℕ → ℝ) (G Dg : Bool → ℕ → ℝ) (p c : ℕ) (rest : List (ℕ × ℕ))
    (s : Bool) (k : ℕ) :
    momTailDeg ω G Dg ((p, c) :: rest) s k = momTailDeg ω G Dg rest s k +
      if momAdm s k c then
        ω p * (momTailDeg ω G Dg rest (!s) (k - c) + (c : ℝ) * momTailVal ω G rest (!s) (k - c))
      else 0 := by
  simp only [momTailDeg]

theorem momIteMulSum {ι : Type*} (q : Prop) [Decidable q] (a : ℝ) (S : Finset ι) (f : ι → ℝ) :
    (if q then a * ∑ x ∈ S, f x else 0) = ∑ x ∈ S, (if q then a * f x else 0) := by
  split_ifs <;> simp [Finset.mul_sum]

theorem momEvalVal_map_neg (G : Bool → ℕ → ℝ) (o : Option (Bool × ℕ × ℝ)) :
    momEvalVal G (o.map fun t => (t.1, t.2.1, -t.2.2)) = momEvalVal G o := by
  cases o <;> rfl

theorem momEvalVal_sum {ι : Type*} (S : Finset ι) (g : ι → Bool → ℕ → ℝ)
    (o : Option (Bool × ℕ × ℝ)) :
    ∑ x ∈ S, momEvalVal (g x) o = momEvalVal (fun a b => ∑ x ∈ S, g x a b) o := by
  cases o <;> simp [momEvalVal]

theorem momEvalVal_deg_shift (Dg G : Bool → ℕ → ℝ) (x y : ℝ) (o : Option (Bool × ℕ × ℝ)) :
    momEvalVal (fun a b => Dg a b + (x + y) * G a b) o =
      momEvalVal (fun a b => Dg a b + y * G a b) o + x * momEvalVal G o := by
  cases o with
  | none => simp [momEvalVal]
  | some t => simp only [momEvalVal]; ring

theorem momFlip_zero (s : Bool) : momFlip s 0 = s := by simp [momFlip]

theorem momFlip_succ (s : Bool) (r : ℕ) : momFlip (!s) r = momFlip s (r + 1) := by
  unfold momFlip
  by_cases h : r % 2 = 1
  · have h2 : ¬ (r + 1) % 2 = 1 := by lia
    simp [h, h2]
  · have h2 : (r + 1) % 2 = 1 := by lia
    simp [h, h2]

theorem momLookup_cons_ne {p c ℓ : ℕ} (rest : List (ℕ × ℕ)) (h : ℓ ≠ p) :
    ((p, c) :: rest).lookup ℓ = rest.lookup ℓ := by
  simp [List.lookup, beq_false_of_ne h]

theorem momLookup_cons_self (p c : ℕ) (rest : List (ℕ × ℕ)) :
    ((p, c) :: rest).lookup p = some c := by
  simp [List.lookup]

/-! ## `rosserTailEval` one-prime unfolding -/

theorem momTailEval_cons_not_mem (s : Bool) (k : ℕ) {p c : ℕ} (rest : List (ℕ × ℕ))
    {D : Finset ℕ} (hp : p ∉ D) :
    rosserTailEval s k ((p, c) :: rest) D = rosserTailEval s k rest D := by
  cases s <;> simp [rosserTailEval, hp]

theorem momTailEval_cons_mem (s : Bool) (k : ℕ) {p c : ℕ} (rest : List (ℕ × ℕ))
    {D : Finset ℕ} (hp : p ∈ D) :
    rosserTailEval s k ((p, c) :: rest) D =
      if momAdm s k c then
        (rosserTailEval (!s) (k - c) rest (D.erase p)).map (fun t => (t.1, t.2.1, -t.2.2))
      else none := by
  cases s
  · simp only [rosserTailEval, hp, ↓reduceIte, momAdm, Bool.not_false, Bool.false_eq_true,
      false_or]
    split_ifs
    · rcases rosserTailEval true (k - c) rest (D.erase p) with _ | ⟨a, b, sg⟩ <;> rfl
    · rfl
  · simp only [rosserTailEval, hp, ↓reduceIte, momAdm, Bool.not_true, true_or, and_true]
    split_ifs
    · rcases rosserTailEval false (k - c) rest (D.erase p) with _ | ⟨a, b, sg⟩ <;> rfl
    · rfl

/-! ## Prime-by-prime recursions equal the subset sums -/

theorem momTailVal_eq_sum (ω : ℕ → ℝ) (G : Bool → ℕ → ℝ) (T : List (ℕ × ℕ))
    (hT : (T.map Prod.fst).Nodup) (s : Bool) (k : ℕ) :
    ∑ D ∈ (T.map Prod.fst).toFinset.powerset,
        (∏ ℓ ∈ D, ω ℓ) * momEvalVal G (rosserTailEval s k T D) = momTailVal ω G T s k := by
  induction T generalizing s k with
  | nil => simp [rosserTailEval, momEvalVal, momTailVal]
  | cons hd rest ih =>
    obtain ⟨p, c⟩ := hd
    simp only [List.map_cons, List.nodup_cons] at hT
    obtain ⟨hp, hrest⟩ := hT
    have hpE : p ∉ (rest.map Prod.fst).toFinset := by simpa using hp
    have hpD : ∀ D ∈ (rest.map Prod.fst).toFinset.powerset, p ∉ D :=
      fun D hD hpD => hpE (Finset.mem_powerset.mp hD hpD)
    simp only [List.map_cons, List.toFinset_cons]
    rw [Finset.sum_powerset_insert hpE, momTailVal_cons]
    congr 1
    · rw [← ih hrest s k]
      refine Finset.sum_congr rfl fun D hD => ?_
      rw [momTailEval_cons_not_mem s k rest (hpD D hD)]
    · rw [← ih hrest (!s) (k - c), momIteMulSum]
      refine Finset.sum_congr rfl fun D hD => ?_
      rw [Finset.prod_insert (hpD D hD), momTailEval_cons_mem s k rest (Finset.mem_insert_self p D),
        Finset.erase_insert (hpD D hD)]
      split_ifs
      · rw [momEvalVal_map_neg]; ring
      · simp [momEvalVal]

theorem momTailDeg_eq_sum (ω : ℕ → ℝ) (G Dg : Bool → ℕ → ℝ) (T : List (ℕ × ℕ))
    (hT : (T.map Prod.fst).Nodup) (s : Bool) (k : ℕ) :
    ∑ D ∈ (T.map Prod.fst).toFinset.powerset, (∏ ℓ ∈ D, ω ℓ) *
        momEvalVal (fun s' k' => Dg s' k' + (∑ ℓ ∈ D, (((T.lookup ℓ).getD 0 : ℕ) : ℝ)) * G s' k')
          (rosserTailEval s k T D) = momTailDeg ω G Dg T s k := by
  induction T generalizing s k with
  | nil => simp [rosserTailEval, momEvalVal, momTailDeg]
  | cons hd rest ih =>
    obtain ⟨p, c⟩ := hd
    have hT' := hT
    simp only [List.map_cons, List.nodup_cons] at hT'
    obtain ⟨hp, hrest⟩ := hT'
    have hpE : p ∉ (rest.map Prod.fst).toFinset := by simpa using hp
    have hpD : ∀ D ∈ (rest.map Prod.fst).toFinset.powerset, p ∉ D :=
      fun D hD hpD => hpE (Finset.mem_powerset.mp hD hpD)
    have hlk : ∀ D ∈ (rest.map Prod.fst).toFinset.powerset,
        ∑ ℓ ∈ D, (((((p, c) :: rest).lookup ℓ).getD 0 : ℕ) : ℝ) =
          ∑ ℓ ∈ D, (((rest.lookup ℓ).getD 0 : ℕ) : ℝ) := by
      intro D hD
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      rw [momLookup_cons_ne rest (fun h => hpD D hD (by rw [← h]; exact hℓ))]
    simp only [List.map_cons, List.toFinset_cons]
    rw [Finset.sum_powerset_insert hpE, momTailDeg_cons]
    congr 1
    · rw [← ih hrest s k]
      refine Finset.sum_congr rfl fun D hD => ?_
      rw [momTailEval_cons_not_mem s k rest (hpD D hD), hlk D hD]
    · rw [← ih hrest (!s) (k - c), ← momTailVal_eq_sum ω G rest hrest (!s) (k - c),
        Finset.mul_sum, ← Finset.sum_add_distrib, momIteMulSum]
      refine Finset.sum_congr rfl fun D hD => ?_
      have hpD' := hpD D hD
      rw [Finset.prod_insert hpD', momTailEval_cons_mem s k rest (Finset.mem_insert_self p D),
        Finset.erase_insert hpD', Finset.sum_insert hpD', momLookup_cons_self, Option.getD_some,
        hlk D hD]
      split_ifs
      · rw [momEvalVal_map_neg, momEvalVal_deg_shift]; ring
      · simp [momEvalVal]

/-! ## `swMinCap` arithmetic -/

theorem momSwMinCap_zero_eq (r j : ℕ) : swMinCap 0 r j = (2 * ((r - 1) / 2) + 3) * j + 1 := by
  simp [swMinCap]

theorem momSwMinCap_one_eq (r j : ℕ) (hr : 2 ≤ r) :
    swMinCap 1 r j = (2 * ((r - 2) / 2) + 4) * j + 1 := by
  have h1 : r ≠ 1 := by lia
  simp [swMinCap, h1]

theorem momSwMinCap_ge (s : Bool) (r j : ℕ) (hr : 1 ≤ r) : r * j ≤ swMinCap s.toNat r j := by
  cases s
  · show r * j ≤ swMinCap 0 r j
    rw [momSwMinCap_zero_eq]
    have h1 : r * j ≤ (2 * ((r - 1) / 2) + 3) * j := Nat.mul_le_mul_right j (by lia)
    lia
  · show r * j ≤ swMinCap 1 r j
    rcases Nat.lt_or_ge r 2 with h | h
    · have : r = 1 := by lia
      subst this
      simp [swMinCap]
    · rw [momSwMinCap_one_eq r j h]
      have h1 : r * j ≤ (2 * ((r - 2) / 2) + 4) * j := Nat.mul_le_mul_right j (by lia)
      lia

/-- Peeling the first of `r + 1` same-cost primes. -/
theorem momBinOK_succ (s : Bool) (k j r : ℕ) :
    (momAdm s k j ∧ momBinOK (!s) (k - j) j r) ↔ momBinOK s k j (r + 1) := by
  rcases Nat.lt_or_ge r 2 with hr | hr
  · interval_cases r <;> cases s <;> simp [momAdm, momBinOK, swMinCap] <;> lia
  · obtain ⟨t, rfl⟩ : ∃ t, r = t + 2 := ⟨r - 2, by lia⟩
    cases s
    · show (j ≤ k ∧ (false = true ∨ 3 * j < k)) ∧ (t + 2 = 0 ∨ swMinCap 1 (t + 2) j ≤ k - j) ↔
        (t + 2 + 1 = 0 ∨ swMinCap 0 (t + 2 + 1) j ≤ k)
      rw [momSwMinCap_one_eq (t + 2) j (by lia), momSwMinCap_zero_eq]
      have e1 : (t + 2 - 2) / 2 = t / 2 := by lia
      have e2 : (t + 2 + 1 - 1) / 2 = t / 2 + 1 := by lia
      rw [e1, e2]
      have e3 : (2 * (t / 2 + 1) + 3) * j = (2 * (t / 2) + 4) * j + j := by ring
      have h4 : 4 * j ≤ (2 * (t / 2) + 4) * j := Nat.mul_le_mul_right j (by lia)
      rw [e3]
      generalize (2 * (t / 2) + 4) * j = M at h4 ⊢
      simp only [Bool.false_eq_true, false_or]
      lia
    · show (j ≤ k ∧ (true = true ∨ 3 * j < k)) ∧ (t + 2 = 0 ∨ swMinCap 0 (t + 2) j ≤ k - j) ↔
        (t + 2 + 1 = 0 ∨ swMinCap 1 (t + 2 + 1) j ≤ k)
      rw [momSwMinCap_zero_eq, momSwMinCap_one_eq (t + 2 + 1) j (by lia)]
      have e1 : (t + 2 - 1) / 2 = (t + 1) / 2 := by lia
      have e2 : (t + 2 + 1 - 2) / 2 = (t + 1) / 2 := by lia
      rw [e1, e2]
      have e3 : (2 * ((t + 1) / 2) + 4) * j = (2 * ((t + 1) / 2) + 3) * j + j := by ring
      rw [e3]
      generalize (2 * ((t + 1) / 2) + 3) * j = M
      simp only [true_or, and_true]
      lia

/-! ## Closed form of one same-cost bin -/

theorem momTailVal_bin (ω : ℕ → ℝ) (G : Bool → ℕ → ℝ) (j : ℕ) (L : List ℕ) (hL : L.Nodup)
    (T' : List (ℕ × ℕ)) (s : Bool) (k : ℕ) :
    momTailVal ω G (L.map (fun ℓ => (ℓ, j)) ++ T') s k =
      ∑ S ∈ L.toFinset.powerset, if momBinOK s k j S.card then
        (∏ ℓ ∈ S, ω ℓ) * momTailVal ω G T' (momFlip s S.card) (k - S.card * j) else 0 := by
  induction L generalizing s k with
  | nil => simp [momFlip]
  | cons p L ih =>
    rw [List.nodup_cons] at hL
    obtain ⟨hp, hL⟩ := hL
    have hpE : p ∉ L.toFinset := by simpa using hp
    have hpS : ∀ S ∈ L.toFinset.powerset, p ∉ S :=
      fun S hS h => hpE (Finset.mem_powerset.mp hS h)
    simp only [List.map_cons, List.cons_append]
    rw [momTailVal_cons, ih hL s k, ih hL (!s) (k - j), momIteMulSum, List.toFinset_cons,
      Finset.sum_powerset_insert hpE]
    congr 1
    refine Finset.sum_congr rfl fun S hS => ?_
    have hpS' := hpS S hS
    rw [Finset.card_insert_of_notMem hpS', Finset.prod_insert hpS', momFlip_succ,
      show k - j - S.card * j = k - (S.card + 1) * j by
        rw [Nat.sub_sub, Nat.add_mul, one_mul, Nat.add_comm]]
    have hM := momBinOK_succ s k j S.card
    by_cases h1 : momAdm s k j
    · by_cases h2 : momBinOK (!s) (k - j) j S.card
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hM.mp ⟨h1, h2⟩)]; ring
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 (hM.mpr h).2), mul_zero]
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hM.mpr h).1)]

theorem momTailDeg_bin (ω : ℕ → ℝ) (G Dg : Bool → ℕ → ℝ) (j : ℕ) (L : List ℕ) (hL : L.Nodup)
    (T' : List (ℕ × ℕ)) (s : Bool) (k : ℕ) :
    momTailDeg ω G Dg (L.map (fun ℓ => (ℓ, j)) ++ T') s k =
      ∑ S ∈ L.toFinset.powerset, if momBinOK s k j S.card then
        (∏ ℓ ∈ S, ω ℓ) * (momTailDeg ω G Dg T' (momFlip s S.card) (k - S.card * j) +
          ((S.card * j : ℕ) : ℝ) * momTailVal ω G T' (momFlip s S.card) (k - S.card * j))
        else 0 := by
  induction L generalizing s k with
  | nil => simp [momFlip]
  | cons p L ih =>
    have hL' := hL
    rw [List.nodup_cons] at hL'
    obtain ⟨hp, hL'⟩ := hL'
    have hpE : p ∉ L.toFinset := by simpa using hp
    have hpS : ∀ S ∈ L.toFinset.powerset, p ∉ S :=
      fun S hS h => hpE (Finset.mem_powerset.mp hS h)
    simp only [List.map_cons, List.cons_append]
    rw [momTailDeg_cons, ih hL' s k, ih hL' (!s) (k - j), momTailVal_bin ω G j L hL' T' (!s) (k - j),
      Finset.mul_sum, ← Finset.sum_add_distrib, momIteMulSum, List.toFinset_cons,
      Finset.sum_powerset_insert hpE]
    congr 1
    refine Finset.sum_congr rfl fun S hS => ?_
    have hpS' := hpS S hS
    rw [Finset.card_insert_of_notMem hpS', Finset.prod_insert hpS', momFlip_succ,
      show k - j - S.card * j = k - (S.card + 1) * j by
        rw [Nat.sub_sub, Nat.add_mul, one_mul, Nat.add_comm]]
    have hM := momBinOK_succ s k j S.card
    by_cases h1 : momAdm s k j
    · by_cases h2 : momBinOK (!s) (k - j) j S.card
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h2, ite_eq_left (hM.mp ⟨h1, h2⟩)]; push_cast; ring
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h2, ite_eq_right (fun h => h2 (hM.mpr h).2)]; ring
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hM.mpr h).1)]

/-! ## Comparing one bin with the DP step -/

theorem momSum_Icc_one_eq_range (f : ℕ → ℝ) (N : ℕ) :
    ∑ r ∈ Finset.Icc 1 N, f r = ∑ i ∈ Finset.range N, f (i + 1) := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by lia), ih, Finset.sum_range_succ]

theorem momSum_shift_le (N M : ℕ) (g h : ℕ → ℝ) (hgh : ∀ r, 1 ≤ r → r ≤ N → g r ≤ h r)
    (hg : ∀ r, N < r → g r ≤ 0) (hh : ∀ r, 1 ≤ r → r ≤ N → 0 ≤ h r) :
    ∑ i ∈ Finset.range M, g (i + 1) ≤ ∑ r ∈ Finset.Icc 1 N, h r := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun i => i < N),
    momSum_Icc_one_eq_range]
  have h1 : ∑ i ∈ (Finset.range M).filter (fun i => i < N), g (i + 1) ≤
      ∑ i ∈ Finset.range N, h (i + 1) := by
    calc ∑ i ∈ (Finset.range M).filter (fun i => i < N), g (i + 1)
        ≤ ∑ i ∈ (Finset.range M).filter (fun i => i < N), h (i + 1) :=
          Finset.sum_le_sum fun i hi => hgh (i + 1) (by lia)
            (by have := (Finset.mem_filter.mp hi).2; lia)
      _ ≤ ∑ i ∈ Finset.range N, h (i + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
            (fun i hi _ => hh (i + 1) (by lia) (by have := Finset.mem_range.mp hi; lia))
  have h2 : ∑ i ∈ (Finset.range M).filter (fun i => ¬ i < N), g (i + 1) ≤ 0 :=
    Finset.sum_nonpos fun i hi => hg (i + 1) (by have := (Finset.mem_filter.mp hi).2; lia)
  linarith

/-- Generic bound of a closed-form bin sum by the shape of `momBinStepR`. -/
theorem momBin_sum_le (F : Finset ℕ) (ω : ℕ → ℝ) (hω : ∀ ℓ ∈ F, 0 ≤ ω ℓ) (N : ℕ)
    (cond : ℕ → Prop) [DecidablePred cond] (Z W c : ℕ → ℝ)
    (hcond0 : cond 0) (hvan : ∀ r, 1 ≤ r → cond r → r ≤ N) (hZ0 : Z 0 ≤ W 0)
    (hZnn : ∀ r, 1 ≤ r → r ≤ N → cond r → 0 ≤ Z r)
    (hZW : ∀ r, 1 ≤ r → r ≤ N → cond r → Z r ≤ W r)
    (hc : ∀ r, 1 ≤ r → r ≤ N → ∑ S ∈ F.powersetCard r, ∏ ℓ ∈ S, ω ℓ ≤ c r) :
    ∑ S ∈ F.powerset, (if cond S.card then (∏ ℓ ∈ S, ω ℓ) * Z S.card else 0) ≤
      W 0 + ∑ r ∈ Finset.Icc 1 N, if cond r then c r * W r else 0 := by
  have he_nn : ∀ r, 0 ≤ ∑ S ∈ F.powersetCard r, ∏ ℓ ∈ S, ω ℓ := fun r =>
    Finset.sum_nonneg fun S hS =>
      Finset.prod_nonneg fun ℓ hℓ => hω ℓ ((Finset.mem_powersetCard.mp hS).1 hℓ)
  have hfib : ∀ r ∈ Finset.range (F.card + 1),
      ∑ S ∈ F.powersetCard r, (if cond S.card then (∏ ℓ ∈ S, ω ℓ) * Z S.card else 0) =
        if cond r then (∑ S ∈ F.powersetCard r, ∏ ℓ ∈ S, ω ℓ) * Z r else 0 := by
    intro r _
    have hcard : ∀ S ∈ F.powersetCard r,
        (if cond S.card then (∏ ℓ ∈ S, ω ℓ) * Z S.card else 0) =
          if cond r then (∏ ℓ ∈ S, ω ℓ) * Z r else 0 := fun S hS => by
      rw [(Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl hcard]
    split_ifs <;> simp [Finset.sum_mul]
  have hmaps : ∀ S ∈ F.powerset, S.card ∈ Finset.range (F.card + 1) := fun S hS =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hS)))
  have hfib' : ∀ r ∈ Finset.range (F.card + 1),
      ∑ S ∈ F.powerset with S.card = r,
          (if cond S.card then (∏ ℓ ∈ S, ω ℓ) * Z S.card else 0) =
        if cond r then (∑ S ∈ F.powersetCard r, ∏ ℓ ∈ S, ω ℓ) * Z r else 0 := by
    intro r hr
    rw [← Finset.powersetCard_eq_filter]
    exact hfib r hr
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_congr rfl hfib', Finset.sum_range_succ']
  have hg0 : (if cond 0 then (∑ S ∈ F.powersetCard 0, ∏ ℓ ∈ S, ω ℓ) * Z 0 else 0) ≤ W 0 := by
    rw [ite_eq_left hcond0, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty,
      one_mul]
    exact hZ0
  have hrest := momSum_shift_le N F.card
    (fun r => if cond r then (∑ S ∈ F.powersetCard r, ∏ ℓ ∈ S, ω ℓ) * Z r else 0)
    (fun r => if cond r then c r * W r else 0)
    (fun r hr1 hrN => by
      split_ifs with hcr
      · exact mul_le_mul (hc r hr1 hrN) (hZW r hr1 hrN hcr) (hZnn r hr1 hrN hcr)
          ((he_nn r).trans (hc r hr1 hrN))
      · exact le_refl 0)
    (fun r hr => by
      rw [ite_eq_right (fun hcr => absurd (hvan r (by lia) hcr) (by lia))])
    (fun r hr1 hrN => by
      split_ifs with hcr
      · exact mul_nonneg ((he_nn r).trans (hc r hr1 hrN))
          ((hZnn r hr1 hrN hcr).trans (hZW r hr1 hrN hcr))
      · exact le_refl 0)
  linarith

theorem momRowB_step (j N : ℕ) (c : ℕ → ℝ) (R : MomRows) (s : Bool) (k : ℕ) :
    momRowB (momStepRows j N c R) s k = momRowB R s k + ∑ r ∈ Finset.Icc 1 N,
      if swMinCap s.toNat r j ≤ k then c r * momRowB R (momFlip s r) (k - r * j) else 0 := by
  cases s
  · simp only [momRowB, momStepRows, momBinStepR, Bool.toNat_false, Bool.false_eq_true,
      ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r % 2 = 1 <;> simp [momFlip, hr]
  · simp only [momRowB, momStepRows, momBinStepR, Bool.toNat_true, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r % 2 = 1 <;> simp [momFlip, hr]

theorem momRowD_step (j N : ℕ) (c : ℕ → ℝ) (R : MomRows) (s : Bool) (k : ℕ) :
    momRowD (momStepRows j N c R) s k = momRowD R s k + ∑ r ∈ Finset.Icc 1 N,
      if swMinCap s.toNat r j ≤ k then
        c r * (momRowD R (momFlip s r) (k - r * j) +
          ((r * j : ℕ) : ℝ) * momRowB R (momFlip s r) (k - r * j)) else 0 := by
  cases s
  · simp only [momRowD, momRowB, momStepRows, momBinStepR, Bool.toNat_false, Bool.false_eq_true,
      ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r % 2 = 1 <;> simp [momFlip, hr]
  · simp only [momRowD, momRowB, momStepRows, momBinStepR, Bool.toNat_true, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r % 2 = 1 <;> simp [momFlip, hr]

/-- **One-bin step soundness**: if the rows `R` dominate the tail recursions on `T'`, then
    `momStepRows j (cap / j) c R` dominates them on `(L.map (·, j)) ++ T'`. -/
theorem momBinStep_sound (ω : ℕ → ℝ) (G Dg : Bool → ℕ → ℝ) (j cap : ℕ) (hj : 1 ≤ j)
    (L : List ℕ) (hL : L.Nodup) (hω : ∀ ℓ ∈ L, 0 ≤ ω ℓ) (c : ℕ → ℝ)
    (hc : ∀ r, 1 ≤ r → r ≤ cap / j → ∑ S ∈ L.toFinset.powersetCard r, ∏ ℓ ∈ S, ω ℓ ≤ c r)
    (T' : List (ℕ × ℕ)) (R : MomRows)
    (hB : ∀ s, ∀ k ≤ cap, 0 ≤ momTailVal ω G T' s k ∧ momTailVal ω G T' s k ≤ momRowB R s k)
    (hD : ∀ s, ∀ k ≤ cap,
      0 ≤ momTailDeg ω G Dg T' s k ∧ momTailDeg ω G Dg T' s k ≤ momRowD R s k)
    (s : Bool) (k : ℕ) (hk : k ≤ cap) :
    (0 ≤ momTailVal ω G (L.map (fun ℓ => (ℓ, j)) ++ T') s k ∧
      momTailVal ω G (L.map (fun ℓ => (ℓ, j)) ++ T') s k ≤
        momRowB (momStepRows j (cap / j) c R) s k) ∧
    (0 ≤ momTailDeg ω G Dg (L.map (fun ℓ => (ℓ, j)) ++ T') s k ∧
      momTailDeg ω G Dg (L.map (fun ℓ => (ℓ, j)) ++ T') s k ≤
        momRowD (momStepRows j (cap / j) c R) s k) := by
  have hωF : ∀ ℓ ∈ L.toFinset, 0 ≤ ω ℓ := fun ℓ hℓ => hω ℓ (List.mem_toFinset.mp hℓ)
  have hkr : ∀ r, k - r * j ≤ cap := fun r => le_trans (Nat.sub_le _ _) hk
  have hvan : ∀ r, 1 ≤ r → momBinOK s k j r → r ≤ cap / j := by
    intro r hr hok
    rcases hok with h0 | hle
    · lia
    · rw [Nat.le_div_iff_mul_le hj]
      exact le_trans (momSwMinCap_ge s r j hr) (le_trans hle hk)
  have hok_iff : ∀ r ∈ Finset.Icc 1 (cap / j), momBinOK s k j r ↔ swMinCap s.toNat r j ≤ k := by
    intro r hr
    have : r ≠ 0 := by have := (Finset.mem_Icc.mp hr).1; lia
    simp [momBinOK, this]
  have hprodnn : ∀ S ∈ L.toFinset.powerset, 0 ≤ ∏ ℓ ∈ S, ω ℓ := fun S hS =>
    Finset.prod_nonneg fun ℓ hℓ => hωF ℓ (Finset.mem_powerset.mp hS hℓ)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [momTailVal_bin ω G j L hL T' s k]
    refine Finset.sum_nonneg fun S hS => ?_
    split_ifs
    · exact mul_nonneg (hprodnn S hS) (hB _ _ (hkr _)).1
    · exact le_refl 0
  · rw [momTailVal_bin ω G j L hL T' s k, momRowB_step]
    have key := momBin_sum_le L.toFinset ω hωF (cap / j) (momBinOK s k j)
      (fun r => momTailVal ω G T' (momFlip s r) (k - r * j))
      (fun r => momRowB R (momFlip s r) (k - r * j)) c
      (Or.inl rfl) hvan (by simpa [momFlip_zero] using (hB s k hk).2)
      (fun r _ _ _ => (hB _ _ (hkr r)).1) (fun r _ _ _ => (hB _ _ (hkr r)).2) hc
    beta_reduce at key
    rw [momFlip_zero, zero_mul, Nat.sub_zero] at key
    refine key.trans (le_of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl fun r hr => if_congr (hok_iff r hr) rfl rfl
  · rw [momTailDeg_bin ω G Dg j L hL T' s k]
    refine Finset.sum_nonneg fun S hS => ?_
    split_ifs
    · exact mul_nonneg (hprodnn S hS)
        (add_nonneg (hD _ _ (hkr _)).1 (mul_nonneg (Nat.cast_nonneg _) (hB _ _ (hkr _)).1))
    · exact le_refl 0
  · rw [momTailDeg_bin ω G Dg j L hL T' s k, momRowD_step]
    have key := momBin_sum_le L.toFinset ω hωF (cap / j) (momBinOK s k j)
      (fun r => momTailDeg ω G Dg T' (momFlip s r) (k - r * j) +
        ((r * j : ℕ) : ℝ) * momTailVal ω G T' (momFlip s r) (k - r * j))
      (fun r => momRowD R (momFlip s r) (k - r * j) +
        ((r * j : ℕ) : ℝ) * momRowB R (momFlip s r) (k - r * j)) c
      (Or.inl rfl) hvan (by simpa [momFlip_zero] using (hD s k hk).2)
      (fun r _ _ _ => add_nonneg (hD _ _ (hkr r)).1
        (mul_nonneg (Nat.cast_nonneg _) (hB _ _ (hkr r)).1))
      (fun r _ _ _ => add_le_add (hD _ _ (hkr r)).2
        (mul_le_mul_of_nonneg_left (hB _ _ (hkr r)).2 (Nat.cast_nonneg _))) hc
    beta_reduce at key
    rw [momFlip_zero, zero_mul, Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero] at key
    refine key.trans (le_of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl fun r hr => if_congr (hok_iff r hr) rfl rfl

/-- **Fold soundness** of the bins `j = h+1, …, h+n` at the level of the tail recursions. -/
theorem momFoldR_sound (ω : ℕ → ℝ) (G Dg : Bool → ℕ → ℝ) (cap h : ℕ) (P : ℕ → List ℕ)
    (c : ℕ → ℕ → ℝ) (R : MomRows) (n : ℕ)
    (hP_nodup : ∀ j, h < j → j ≤ h + n → (P j).Nodup)
    (hω : ∀ j, h < j → j ≤ h + n → ∀ ℓ ∈ P j, 0 ≤ ω ℓ)
    (hc : ∀ j, h < j → j ≤ h + n → ∀ r, 1 ≤ r → r ≤ cap / j →
      ∑ S ∈ (P j).toFinset.powersetCard r, ∏ ℓ ∈ S, ω ℓ ≤ c j r)
    (hG : ∀ s, ∀ k ≤ cap, 0 ≤ G s k ∧ G s k ≤ momRowB R s k)
    (hDg : ∀ s, ∀ k ≤ cap, 0 ≤ Dg s k ∧ Dg s k ≤ momRowD R s k) :
    ∀ s, ∀ k ≤ cap,
      (0 ≤ momTailVal ω G (momTailR P h n) s k ∧
        momTailVal ω G (momTailR P h n) s k ≤ momRowB (momFoldR cap h c R n) s k) ∧
      (0 ≤ momTailDeg ω G Dg (momTailR P h n) s k ∧
        momTailDeg ω G Dg (momTailR P h n) s k ≤ momRowD (momFoldR cap h c R n) s k) := by
  induction n with
  | zero => intro s k hk; exact ⟨hG s k hk, hDg s k hk⟩
  | succ n ih =>
    have ih' := ih (fun j h1 h2 => hP_nodup j h1 (by lia)) (fun j h1 h2 => hω j h1 (by lia))
      (fun j h1 h2 => hc j h1 (by lia))
    intro s k hk
    have hj : h < h + n + 1 := by lia
    have hj2 : h + n + 1 ≤ h + (n + 1) := by lia
    exact momBinStep_sound ω G Dg (h + n + 1) cap (by lia) (P (h + n + 1))
      (hP_nodup _ hj hj2) (hω _ hj hj2) (c (h + n + 1)) (hc _ hj hj2) (momTailR P h n)
      (momFoldR cap h c R n) (fun s k hk => (ih' s k hk).1) (fun s k hk => (ih' s k hk).2) s k hk

/-! ## Factorization of the tail/head moment quantities -/

theorem momOmega_nonneg (σ : ℝ) (ℓ : ℕ) : 0 ≤ momOmega σ ℓ :=
  Real.rpow_nonneg (Nat.cast_nonneg ℓ) _

theorem momMass_summand (prim : Bool) (σ : ℝ) (T H : List (ℕ × ℕ))
    (hdisj : ∀ a ∈ T, ∀ b ∈ H, a.1 ≠ b.1) (s : Bool) (k : ℕ) {D_t : Finset ℕ} (U_h : Finset ℕ)
    (hDt : D_t ⊆ (T.map Prod.fst).toFinset) :
    (effInterpWeight prim σ U_h * (∏ ℓ ∈ D_t, (ℓ : ℝ)) ^ (-σ)) *
      |upperConductorCoeff (fun D_h => rosserSubsetWeight s k (T ++ H) (D_t ∪ D_h) /
          (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) (H.map Prod.fst).toFinset U_h| =
    (∏ ℓ ∈ D_t, momOmega σ ℓ) * momEvalVal (fun s' k' => effInterpWeight prim σ U_h *
      |upperConductorCoeff (fun D_h => rosserSubsetWeight s' k' H D_h /
          (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) (H.map Prod.fst).toFinset U_h|)
      (rosserTailEval s k T D_t) := by
  have hω : (∏ ℓ ∈ D_t, (ℓ : ℝ)) ^ (-σ) = ∏ ℓ ∈ D_t, momOmega σ ℓ :=
    (Real.finsetProd_rpow D_t (fun ℓ => (ℓ : ℝ)) (fun ℓ _ => Nat.cast_nonneg ℓ) (-σ)).symm
  rcases hte : rosserTailEval s k T D_t with _ | ⟨s', k', sg⟩
  · have hzero : upperConductorCoeff (fun D_h => rosserSubsetWeight s k (T ++ H) (D_t ∪ D_h) /
          (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) (H.map Prod.fst).toFinset U_h = 0 := by
      simp only [upperConductorCoeff]
      refine Finset.sum_eq_zero fun c hc => ?_
      rw [rosserSubsetWeight_append_split s k T H hdisj hDt (Finset.mem_powerset.mp hc), hte]
      simp
    rw [hzero]
    simp [momEvalVal]
  · have hsg : |sg| = 1 := (rosserTailEval_spec hte).2
    have hcoef : upperConductorCoeff (fun D_h => rosserSubsetWeight s k (T ++ H) (D_t ∪ D_h) /
          (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) (H.map Prod.fst).toFinset U_h =
        sg * upperConductorCoeff (fun D_h => rosserSubsetWeight s' k' H D_h /
            (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) (H.map Prod.fst).toFinset U_h := by
      simp only [upperConductorCoeff]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [rosserSubsetWeight_append_split s k T H hdisj hDt (Finset.mem_powerset.mp hc), hte]
      split_ifs <;> simp [mul_div_assoc]
    rw [hcoef, abs_mul, hsg, one_mul, hω]
    simp only [momEvalVal]
    ring

theorem momMassR_eq_tailVal (prim : Bool) (σ : ℝ) (T H : List (ℕ × ℕ))
    (hTn : (T.map Prod.fst).Nodup)
    (hdisj : ∀ a ∈ T, ∀ b ∈ H, a.1 ≠ b.1) (s : Bool) (k : ℕ) :
    momMassR prim σ T H s k = momTailVal (momOmega σ) (momHeadMass prim σ H) T s k := by
  rw [← momTailVal_eq_sum _ _ T hTn s k]
  unfold momMassR
  refine Finset.sum_congr rfl fun D_t hDt => ?_
  rw [Finset.sum_congr rfl fun U_h _ => momMass_summand prim σ T H hdisj s k U_h
    (Finset.mem_powerset.mp hDt), ← Finset.mul_sum, momEvalVal_sum]
  rfl

theorem momDegR_eq_tailDeg (prim : Bool) (σ : ℝ) (T H : List (ℕ × ℕ))
    (hTn : (T.map Prod.fst).Nodup)
    (hdisj : ∀ a ∈ T, ∀ b ∈ H, a.1 ≠ b.1) (s : Bool) (k : ℕ) :
    momDegR prim σ T H s k =
      momTailDeg (momOmega σ) (momHeadMass prim σ H) (momHeadDeg prim σ H) T s k := by
  rw [← momTailDeg_eq_sum _ _ _ T hTn s k]
  unfold momDegR
  refine Finset.sum_congr rfl fun D_t hDt => ?_
  rw [Finset.sum_congr rfl fun U_h _ => by
    rw [momMass_summand prim σ T H hdisj s k U_h (Finset.mem_powerset.mp hDt)]]
  rcases rosserTailEval s k T D_t with _ | ⟨a, b, sg⟩
  · simp [momEvalVal]
  · simp only [momEvalVal, momHeadMass, momHeadDeg, fullConductorSum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun U _ => ?_
    ring

/-! ## Main theorem -/

theorem momTailR_mem_keys (P : ℕ → List ℕ) (h n : ℕ) {ℓ : ℕ}
    (hℓ : ℓ ∈ (momTailR P h n).map Prod.fst) : ∃ j, h < j ∧ j ≤ h + n ∧ ℓ ∈ P j := by
  induction n with
  | zero => simp [momTailR] at hℓ
  | succ n ih =>
    simp only [momTailR, List.map_append, List.map_map, List.mem_append] at hℓ
    rcases hℓ with hℓ | hℓ
    · refine ⟨h + n + 1, by lia, by lia, ?_⟩
      simpa [Function.comp_def] using hℓ
    · obtain ⟨j, h1, h2, h3⟩ := ih hℓ
      exact ⟨j, h1, by lia, h3⟩

theorem momTailR_nodup (P : ℕ → List ℕ) (h n : ℕ)
    (hP_nodup : ∀ j, h < j → j ≤ h + n → (P j).Nodup)
    (hP_disj : ∀ i j, h < i → i ≤ h + n → h < j → j ≤ h + n → i ≠ j → ∀ ℓ ∈ P i, ℓ ∉ P j) :
    ((momTailR P h n).map Prod.fst).Nodup := by
  induction n with
  | zero => simp [momTailR]
  | succ n ih =>
    have ih' := ih (fun j h1 h2 => hP_nodup j h1 (by lia))
      (fun i j h1 h2 h3 h4 => hP_disj i j h1 (by lia) h3 (by lia))
    have hkeys : (momTailR P h (n + 1)).map Prod.fst =
        P (h + n + 1) ++ (momTailR P h n).map Prod.fst := by
      simp [momTailR, List.map_append, List.map_map, Function.comp_def]
    rw [hkeys, List.nodup_append]
    refine ⟨hP_nodup _ (by lia) (by lia), ih', ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨j, h1, h2, h3⟩ := momTailR_mem_keys P h n hb
    exact hP_disj (h + n + 1) j (by lia) (by lia) h1 (by lia) (by lia) a ha h3

theorem momHeadBlock_keys (si fp : ℕ) :
    ∀ ℓ ∈ ((headBlockFor si fp).map Prod.fst).toFinset, 3 ≤ ℓ := by
  intro ℓ hℓ
  rw [List.mem_toFinset, List.mem_map] at hℓ
  obtain ⟨x, hx, rfl⟩ := hℓ
  have key : ∀ y ∈ headBlockFor si fp, 3 ≤ y.1 := by
    unfold headBlockFor
    split_ifs <;> decide
  exact key x hx

/-- Generic-head form of the moment-DP soundness theorem. -/
theorem momDp_sound_gen (prim : Bool) (σ : ℝ) (H : List (ℕ × ℕ)) (cap h : ℕ) (P : ℕ → List ℕ)
    (c : ℕ → ℕ → ℝ) (R : MomRows) (n : ℕ)
    (hH3 : ∀ ℓ ∈ (H.map Prod.fst).toFinset, 3 ≤ ℓ)
    (hP_nodup : ∀ j, h < j → j ≤ h + n → (P j).Nodup)
    (hP_disj : ∀ i j, h < i → i ≤ h + n → h < j → j ≤ h + n → i ≠ j → ∀ ℓ ∈ P i, ℓ ∉ P j)
    (hP_head : ∀ j, h < j → j ≤ h + n → ∀ ℓ ∈ P j, ℓ ∉ H.map Prod.fst)
    (hc : ∀ j, h < j → j ≤ h + n → ∀ r, 1 ≤ r → r ≤ cap / j →
      ∑ S ∈ (P j).toFinset.powersetCard r, ∏ ℓ ∈ S, momOmega σ ℓ ≤ c j r)
    (hB : ∀ s, ∀ k ≤ cap, momHeadMass prim σ H s k ≤ momRowB R s k)
    (hD : ∀ s, ∀ k ≤ cap, momHeadDeg prim σ H s k ≤ momRowD R s k) :
    ∀ s, ∀ k ≤ cap,
      momMassR prim σ (momTailR P h n) H s k ≤ momRowB (momFoldR cap h c R n) s k ∧
      momDegR prim σ (momTailR P h n) H s k ≤ momRowD (momFoldR cap h c R n) s k := by
  intro s k hk
  have hTn := momTailR_nodup P h n hP_nodup hP_disj
  have hdisj : ∀ a ∈ momTailR P h n, ∀ b ∈ H, a.1 ≠ b.1 := by
    intro a ha b hb hab
    obtain ⟨j, h1, h2, h3⟩ := momTailR_mem_keys P h n (List.mem_map_of_mem (f := Prod.fst) ha)
    exact hP_head j h1 h2 a.1 h3 (hab ▸ List.mem_map_of_mem (f := Prod.fst) hb)
  have hω : ∀ j, h < j → j ≤ h + n → ∀ ℓ ∈ P j, 0 ≤ momOmega σ ℓ :=
    fun _ _ _ ℓ _ => momOmega_nonneg σ ℓ
  have hU3 : ∀ U ∈ (H.map Prod.fst).toFinset.powerset, ∀ ℓ ∈ U, 3 ≤ ℓ :=
    fun U hU ℓ hℓ => hH3 ℓ (Finset.mem_powerset.mp hU hℓ)
  have hG : ∀ s, ∀ k ≤ cap, 0 ≤ momHeadMass prim σ H s k ∧ momHeadMass prim σ H s k ≤
      momRowB R s k := fun s k hk =>
    ⟨Finset.sum_nonneg fun U hU =>
      mul_nonneg (effInterpWeight_nonneg prim (hU3 U hU)) (abs_nonneg _), hB s k hk⟩
  have hDg : ∀ s, ∀ k ≤ cap, 0 ≤ momHeadDeg prim σ H s k ∧ momHeadDeg prim σ H s k ≤
      momRowD R s k := fun s k hk =>
    ⟨Finset.sum_nonneg fun U hU =>
      mul_nonneg (mul_nonneg (effInterpWeight_nonneg prim (hU3 U hU))
        (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)) (abs_nonneg _), hD s k hk⟩
  have key := momFoldR_sound (momOmega σ) (momHeadMass prim σ H) (momHeadDeg prim σ H)
    cap h P c R n hP_nodup hω hc hG hDg s k hk
  rw [momMassR_eq_tailVal prim σ _ H hTn hdisj, momDegR_eq_tailDeg prim σ _ H hTn hdisj]
  exact ⟨key.1.2, key.2.2⟩

/-- **Moment-DP soundness** (`momDp_sound`): for the folded head `H = (headBlockFor si fp).reverse`,
    tail bins `j = h+1, …, h+n` with prime lists `P j` (cost `j`), coefficients
    `c j r ≥ e_r(momOmega on P j)` for `1 ≤ r ≤ cap / j`, and initial rows dominating the head
    seeds (`SwHeadSeedValid` shapes) for all `k ≤ cap`, the folded rows dominate the exact
    tail/head mass and degree moments for all `k ≤ cap` and both sides. -/
theorem momDp_sound (si fp : ℕ) (prim : Bool) (σ : ℝ) (cap h : ℕ) (P : ℕ → List ℕ)
    (c : ℕ → ℕ → ℝ) (R : MomRows) (n : ℕ)
    (hP_nodup : ∀ j, h < j → j ≤ h + n → (P j).Nodup)
    (hP_disj : ∀ i j, h < i → i ≤ h + n → h < j → j ≤ h + n → i ≠ j → ∀ ℓ ∈ P i, ℓ ∉ P j)
    (hP_head : ∀ j, h < j → j ≤ h + n → ∀ ℓ ∈ P j, ℓ ∉ (headBlockFor si fp).map Prod.fst)
    (hc : ∀ j, h < j → j ≤ h + n → ∀ r, 1 ≤ r → r ≤ cap / j →
      ∑ S ∈ (P j).toFinset.powersetCard r, ∏ ℓ ∈ S, momOmega σ ℓ ≤ c j r)
    (hB : ∀ s, ∀ k ≤ cap,
      fullConductorSum (upperConductorCoeff (headRosserCoeff si fp s k)
          ((headBlockFor si fp).map Prod.fst).toFinset)
        (effInterpWeight prim σ) ((headBlockFor si fp).map Prod.fst).toFinset ≤ momRowB R s k)
    (hD : ∀ s, ∀ k ≤ cap,
      fullConductorSum (upperConductorCoeff (headRosserCoeff si fp s k)
          ((headBlockFor si fp).map Prod.fst).toFinset)
        (fun U => effInterpWeight prim σ U * headDegOf (headBlockFor si fp) U)
        ((headBlockFor si fp).map Prod.fst).toFinset ≤ momRowD R s k) :
    ∀ s, ∀ k ≤ cap,
      momMassR prim σ (momTailR P h n) (headBlockFor si fp).reverse s k ≤
        momRowB (momFoldR cap h c R n) s k ∧
      momDegR prim σ (momTailR P h n) (headBlockFor si fp).reverse s k ≤
        momRowD (momFoldR cap h c R n) s k := by
  have hEh : (((headBlockFor si fp).reverse).map Prod.fst).toFinset =
      ((headBlockFor si fp).map Prod.fst).toFinset := by
    simp [List.map_reverse]
  refine momDp_sound_gen prim σ (headBlockFor si fp).reverse cap h P c R n ?_ hP_nodup
    hP_disj ?_ hc ?_ ?_
  · rw [hEh]; exact momHeadBlock_keys si fp
  · intro j h1 h2 ℓ hℓ hmem
    rw [List.map_reverse, List.mem_reverse] at hmem
    exact hP_head j h1 h2 ℓ hℓ hmem
  · intro s k hk
    unfold momHeadMass
    rw [hEh]
    exact hB s k hk
  · intro s k hk
    unfold momHeadDeg
    rw [hEh, List.reverse_reverse]
    exact hD s k hk

/-! ## Inert large-cost primes on side `false` -/

theorem momRosser_append_big (k : ℕ) (T₁ L : List (ℕ × ℕ)) (hbig : ∀ x ∈ T₁, k ≤ 3 * x.2)
    (D : Finset ℕ) :
    rosserSubsetWeight false k (T₁ ++ L) D =
      if ∀ x ∈ T₁, x.1 ∉ D then rosserSubsetWeight false k L D else 0 := by
  induction T₁ with
  | nil => simp
  | cons x rest ih =>
    obtain ⟨p, c⟩ := x
    have hc : k ≤ 3 * c := hbig (p, c) (by simp)
    have ih' := ih (fun y hy => hbig y (List.mem_cons_of_mem _ hy))
    rw [List.cons_append]
    by_cases hp : p ∈ D
    · have hnot : ¬ (c ≤ k ∧ 3 * c < k) := by lia
      have hncond : ¬ ∀ x ∈ (p, c) :: rest, x.1 ∉ D := fun hall => hall (p, c) (by simp) hp
      simp only [rosserSubsetWeight, hp, ↓reduceIte, hnot]
      rw [ite_eq_right hncond]
    · simp only [rosserSubsetWeight, hp, ↓reduceIte, ih']
      have hiff : (∀ x ∈ (p, c) :: rest, x.1 ∉ D) ↔ ∀ x ∈ rest, x.1 ∉ D := by simp [hp]
      exact if_congr hiff.symm rfl rfl

theorem momLookup_append_of_not_mem (T₁ T : List (ℕ × ℕ)) {ℓ : ℕ} (h : ∀ x ∈ T₁, x.1 ≠ ℓ) :
    (T₁ ++ T).lookup ℓ = T.lookup ℓ := by
  induction T₁ with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨p, c⟩ := x
    rw [List.cons_append, momLookup_cons_ne _ (fun he => h (p, c) (by simp) he.symm)]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem momDropBig_upper_eq (k : ℕ) (T₁ T H : List (ℕ × ℕ)) (hbig : ∀ x ∈ T₁, k ≤ 3 * x.2)
    (hT : ∀ x ∈ T₁, ∀ y ∈ T, x.1 ≠ y.1) (hH : ∀ x ∈ T₁, ∀ y ∈ H, x.1 ≠ y.1)
    {D U : Finset ℕ} (hD : D ⊆ (T.map Prod.fst).toFinset) :
    upperConductorCoeff (fun D_h => rosserSubsetWeight false k ((T₁ ++ T) ++ H) (D ∪ D_h) /
        (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) (H.map Prod.fst).toFinset U =
      upperConductorCoeff (fun D_h => rosserSubsetWeight false k (T ++ H) (D ∪ D_h) /
        (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) (H.map Prod.fst).toFinset U := by
  simp only [upperConductorCoeff]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hcond : ∀ x ∈ T₁, x.1 ∉ D ∪ c := by
    intro x hx hxm
    rcases Finset.mem_union.mp hxm with h1 | h1
    · have h2 := hD h1
      simp only [List.mem_toFinset, List.mem_map] at h2
      obtain ⟨y, hy, hye⟩ := h2
      exact hT x hx y hy hye.symm
    · have h2 := Finset.mem_powerset.mp hc h1
      simp only [List.mem_toFinset, List.mem_map] at h2
      obtain ⟨y, hy, hye⟩ := h2
      exact hH x hx y hy hye.symm
  rw [List.append_assoc, momRosser_append_big k T₁ (T ++ H) hbig, ite_eq_left hcond]

theorem momDropBig_upper_zero (k : ℕ) (T₁ T H : List (ℕ × ℕ)) (hbig : ∀ x ∈ T₁, k ≤ 3 * x.2)
    {D U : Finset ℕ} {x : ℕ × ℕ} (hx : x ∈ T₁) (hxD : x.1 ∈ D) :
    upperConductorCoeff (fun D_h => rosserSubsetWeight false k ((T₁ ++ T) ++ H) (D ∪ D_h) /
        (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) (H.map Prod.fst).toFinset U = 0 := by
  simp only [upperConductorCoeff]
  refine Finset.sum_eq_zero fun c _ => ?_
  have hncond : ¬ ∀ y ∈ T₁, y.1 ∉ D ∪ c := fun hall => hall x hx (Finset.mem_union_left _ hxD)
  rw [List.append_assoc, momRosser_append_big k T₁ (T ++ H) hbig, ite_eq_right hncond]
  simp

theorem momDropBig_witness (T₁ T : List (ℕ × ℕ)) {D : Finset ℕ}
    (hD : D ∈ (((T₁ ++ T).map Prod.fst).toFinset).powerset)
    (hD' : D ∉ ((T.map Prod.fst).toFinset).powerset) : ∃ x ∈ T₁, x.1 ∈ D := by
  rw [Finset.mem_powerset] at hD hD'
  rw [Finset.not_subset] at hD'
  obtain ⟨y, hyD, hyT⟩ := hD'
  have hy := hD hyD
  simp only [List.map_append, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
    List.mem_map] at hy hyT
  rcases hy with ⟨x, hx, rfl⟩ | h
  · exact ⟨x, hx, hyD⟩
  · exact absurd h hyT

theorem momDropBig_powerset_sub (T₁ T : List (ℕ × ℕ)) :
    ((T.map Prod.fst).toFinset).powerset ⊆ (((T₁ ++ T).map Prod.fst).toFinset).powerset := by
  intro D hD
  rw [Finset.mem_powerset] at hD ⊢
  refine hD.trans fun x hx => ?_
  simp only [List.map_append, List.toFinset_append, Finset.mem_union]
  exact Or.inr hx

/-- Side-`false` primes with `k ≤ 3 * cost` contribute nothing to the mass. -/
theorem momMassR_drop_big (prim : Bool) (σ : ℝ) (T₁ T H : List (ℕ × ℕ)) (k : ℕ)
    (hbig : ∀ x ∈ T₁, k ≤ 3 * x.2)
    (hT : ∀ x ∈ T₁, ∀ y ∈ T, x.1 ≠ y.1) (hH : ∀ x ∈ T₁, ∀ y ∈ H, x.1 ≠ y.1) :
    momMassR prim σ (T₁ ++ T) H false k = momMassR prim σ T H false k := by
  unfold momMassR
  rw [← Finset.sum_subset (momDropBig_powerset_sub T₁ T)]
  · refine Finset.sum_congr rfl fun D hD => Finset.sum_congr rfl fun U _ => ?_
    rw [momDropBig_upper_eq k T₁ T H hbig hT hH (Finset.mem_powerset.mp hD)]
  · intro D hD hD'
    obtain ⟨x, hx, hxD⟩ := momDropBig_witness T₁ T hD hD'
    refine Finset.sum_eq_zero fun U _ => ?_
    rw [momDropBig_upper_zero k T₁ T H hbig hx hxD, abs_zero, mul_zero]

/-- Side-`false` primes with `k ≤ 3 * cost` contribute nothing to the degree moment. -/
theorem momDegR_drop_big (prim : Bool) (σ : ℝ) (T₁ T H : List (ℕ × ℕ)) (k : ℕ)
    (hbig : ∀ x ∈ T₁, k ≤ 3 * x.2)
    (hT : ∀ x ∈ T₁, ∀ y ∈ T, x.1 ≠ y.1) (hH : ∀ x ∈ T₁, ∀ y ∈ H, x.1 ≠ y.1) :
    momDegR prim σ (T₁ ++ T) H false k = momDegR prim σ T H false k := by
  unfold momDegR
  rw [← Finset.sum_subset (momDropBig_powerset_sub T₁ T)]
  · refine Finset.sum_congr rfl fun D hD => Finset.sum_congr rfl fun U _ => ?_
    have hD' := Finset.mem_powerset.mp hD
    have hlk : ∑ ℓ ∈ D, ((((T₁ ++ T).lookup ℓ).getD 0 : ℕ) : ℝ) =
        ∑ ℓ ∈ D, (((T.lookup ℓ).getD 0 : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have h2 := hD' hℓ
      simp only [List.mem_toFinset, List.mem_map] at h2
      obtain ⟨y, hy, hye⟩ := h2
      rw [momLookup_append_of_not_mem T₁ T (fun x hx hxe => hT x hx y hy (hxe.trans hye.symm))]
    rw [momDropBig_upper_eq k T₁ T H hbig hT hH hD', hlk]
  · intro D hD hD'
    obtain ⟨x, hx, hxD⟩ := momDropBig_witness T₁ T hD hD'
    refine Finset.sum_eq_zero fun U _ => ?_
    rw [momDropBig_upper_zero k T₁ T H hbig hx hxD, abs_zero, mul_zero, zero_mul]

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
