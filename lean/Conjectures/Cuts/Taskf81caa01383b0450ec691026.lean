import Mathlib

section

theorem gb_column_basis {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (pick : Fin M.rank ↪ Fin n) (coeff : Fin n → Fin M.rank → ℝ),
      LinearIndependent ℝ (fun k => M.col (pick k)) ∧
      (∀ i j, M i j = ∑ k, coeff j k * M i (pick k)) ∧
      (∀ i i', (∀ k, M i (pick k) = M i' (pick k)) → M i = M i') := by
  classical
  have hbase : ∃ f : Fin M.rank → (Fin m → ℝ),
      (∀ k, f k ∈ Set.range M.col) ∧
      Submodule.span ℝ (Set.range f) = Submodule.span ℝ (Set.range M.col) ∧
      LinearIndependent ℝ f := by
    rw [M.rank_eq_finrank_span_cols]
    exact Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range M.col)
  obtain ⟨f, hf, hspan, hind⟩ := hbase
  choose col hcol using hf
  have hinj : Function.Injective col := by
    intro k l h
    exact hind.injective ((hcol k).symm.trans ((congrArg M.col h).trans (hcol l)))
  let pick : Fin M.rank ↪ Fin n := ⟨col, hinj⟩
  have hf_eq : (fun k => M.col (pick k)) = f := funext hcol
  have hexp (j : Fin n) : ∃ c : Fin M.rank → ℝ, ∑ k, c k • f k = M.col j := by
    apply (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    rw [hspan]
    exact Submodule.subset_span (Set.mem_range_self j)
  choose coeff hcoeff using hexp
  have hentries (i : Fin m) (j : Fin n) :
      M i j = ∑ k, coeff j k * M i (pick k) := by
    have heval := congrFun (hcoeff j).symm i
    rw [← hf_eq] at heval
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply] using heval
  refine ⟨pick, coeff, hf_eq.symm ▸ hind, hentries, ?_⟩
  intro i i' hi
  funext j
  rw [hentries i j, hentries i' j]
  simp_rw [hi]

theorem gb_boolean_column_basis {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (hbool : ∀ i j, M i j = 0 ∨ M i j = 1) :
    ∃ (pick : Fin M.rank ↪ Fin n) (coeff : Fin n → Fin M.rank → ℝ)
        (code : Fin m → Fin M.rank → Bool),
      (∀ i k, (if code i k then (1 : ℝ) else 0) = M i (pick k)) ∧
      (∀ i j, (∑ k, if code i k then coeff j k else 0) = M i j) ∧
      (∀ i i', code i = code i' ↔ M i = M i') := by
  classical
  obtain ⟨pick, coeff, _, hentries, hinj⟩ := gb_column_basis M
  let code (i : Fin m) (k : Fin M.rank) := decide (M i (pick k) = 1)
  have hbit (i : Fin m) (k : Fin M.rank) :
      (if code i k then (1 : ℝ) else 0) = M i (pick k) := by
    rcases hbool i (pick k) with h | h <;> simp [code, h]
  refine ⟨pick, coeff, code, hbit, ?_, ?_⟩
  · intro i j
    rw [hentries i j]
    apply Finset.sum_congr rfl
    intro k _
    rw [← hbit i k]
    cases code i k <;> simp
  · intro i i'
    constructor
    · intro h
      apply hinj
      intro k
      rw [← hbit i k, ← hbit i' k, h]
    · intro h
      funext k
      simp only [code, congrFun h (pick k)]

end

section

open scoped Classical

theorem gb_card_image_of_same_fibers {ι α β : Type*} [Fintype ι] [DecidableEq α] [DecidableEq β]
    (f : ι → α) (g : ι → β) (h : ∀ i j, f i = f j ↔ g i = g j) :
    (Finset.univ.image f).card = (Finset.univ.image g).card := by
  classical
  have hex (x) (hx : x ∈ Finset.univ.image f) : ∃ i, f i = x := by
    simpa only [Finset.mem_image, Finset.mem_univ, true_and] using hx
  let rep (x) (hx : x ∈ Finset.univ.image f) : ι := (hex x hx).choose
  have heq (x) (hx : x ∈ Finset.univ.image f) : f (rep x hx) = x := (hex x hx).choose_spec
  apply Finset.card_bij (fun x hx => g (rep x hx))
  · intro x hx
    exact Finset.mem_image_of_mem g (Finset.mem_univ _)
  · intro x hx y hy hg
    exact (heq x hx).symm.trans (((h _ _).mpr hg).trans (heq y hy))
  · intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    have hx := Finset.mem_image_of_mem f (Finset.mem_univ i)
    exact ⟨f i, hx, (h _ _).mp (heq (f i) hx)⟩

theorem gb_row_pattern_stats {m n : ℕ} {κ : Type*} [Fintype κ]
    (M : Matrix (Fin m) (Fin n) ℝ) (hbool : ∀ i j, M i j = 0 ∨ M i j = 1)
    (code : Fin m → κ → Bool) (coeff : Fin n → κ → ℝ)
    (hentries : ∀ i j, (∑ k, if code i k then coeff j k else 0) = M i j)
    (hfibers : ∀ i i', code i = code i' ↔ M i = M i') :
    (Finset.univ.image code).card = (Finset.univ.image M.row).card ∧
    ∀ j, Finset.univ.image code ⊆
      Finset.univ.filter (fun b : κ → Bool =>
        (∑ k, if b k then coeff j k else 0) = 0 ∨
        (∑ k, if b k then coeff j k else 0) = 1) := by
  classical
  refine ⟨gb_card_image_of_same_fibers code M.row hfibers, ?_⟩
  intro j b hb
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hentries i j).symm ▸ hbool i j⟩

end

section

namespace GoldbachProgress.Concentration

noncomputable section

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weighted sum of the selected coordinates of a vertex of the Boolean cube. -/
def cubeSum (a : ι → ℝ) (b : ι → Bool) : ℝ :=
  ∑ i, if b i then a i else 0

/-- Every fiber of a weighted cube sum with nonzero coefficients is bounded by
the middle binomial coefficient. Reflecting the negative coordinates realizes
the fiber as an antichain in the subset lattice. -/
theorem single_level (a : ι → ℝ) (ha : ∀ i, a i ≠ 0) (t : ℝ) :
    (univ.filter (fun b => cubeSum a b = t)).card ≤
      (Fintype.card ι).choose (Fintype.card ι / 2) := by
  classical
  let encoded (b : ι → Bool) : Finset ι :=
    univ.filter fun i => if a i < 0 then b i = false else b i = true
  let base : ℝ := ∑ i, min (a i) 0
  have shift (b : ι → Bool) : (∑ i ∈ encoded b, |a i|) + base = cubeSum a b := by
    unfold encoded base cubeSum
    rw [sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : a i < 0 <;> cases hb : b i <;>
      simp [abs_of_neg, abs_of_nonneg, le_of_lt, le_of_not_gt, *]
  let family := univ.filter (fun S : Finset ι => ∑ i ∈ S, |a i| = t-base)
  have anti : IsAntichain (· ⊆ ·) (↑family : Set (Finset ι)) := by
    intro S hS T hT hne hsub
    have hn : ¬ T ⊆ S := fun h => hne (Subset.antisymm hsub h)
    obtain ⟨i, hTi, hSi⟩ := Finset.not_subset.mp hn
    have strict := Finset.sum_lt_sum_of_subset (f := fun j => |a j|) hsub hTi hSi
      (abs_pos.mpr (ha i)) (fun j _ _ => abs_nonneg (a j))
    exact strict.ne ((mem_filter.mp hS).2.trans (mem_filter.mp hT).2.symm)
  have inj : Function.Injective encoded := by
    intro b c h
    funext i
    have mem := Finset.ext_iff.mp h i
    by_cases hneg : a i < 0 <;> cases hb : b i <;> cases hc : c i <;>
      first | rfl | simp [encoded, hneg, hb, hc] at mem
  apply le_trans (Finset.card_le_card_of_injOn (s := univ.filter (fun b => cubeSum a b = t))
    (t := family) encoded ?_ inj.injOn) anti.sperner
  intro b hb
  have he := (mem_filter.mp hb).2
  exact mem_filter.mpr ⟨mem_univ _, by linarith [shift b]⟩

/-- Adding one coordinate turns the union of two adjacent level sets into a
single antichain. The constant works at odd and at even dimension. -/
theorem two_levels (a : ι → ℝ) (ha : ∀ i, a i ≠ 0) (t : ℝ) :
    (univ.filter (fun b => cubeSum a b = t ∨ cubeSum a b = t+1)).card ≤
      (Fintype.card ι + 1).choose ((Fintype.card ι + 1) / 2) := by
  classical
  let A : Option ι → ℝ := fun i => i.elim 1 a
  let lift (b : ι → Bool) : Option ι → Bool := fun i => i.elim (decide (cubeSum a b = t)) b
  have hn : ∀ i, A i ≠ 0 := by
    intro i
    cases i <;> simp [A, ha]
  have inj : Function.Injective lift := by
    intro b c hc
    funext i
    exact congrFun hc (some i)
  have hbound := single_level A hn (t+1)
  simp only [Fintype.card_option] at hbound
  refine le_trans (Finset.card_le_card_of_injOn (t := univ.filter (fun b => cubeSum A b = t+1))
    lift ?_ inj.injOn) hbound
  intro b hb
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  rw [cubeSum, Fintype.sum_option]
  change (if decide (cubeSum a b = t) then (1 : ℝ) else 0) + cubeSum a b = t+1
  obtain hl | hu := (mem_filter.mp hb).2
  · simp [hl, add_comm]
  · simp [hu]


/-- Variables outside the chosen nonzero support may have arbitrary coefficients.
Fixing them translates the pair of target values without changing their spacing. -/
theorem two_levels_on (a : ι → ℝ) (S : Finset ι) (hS : ∀ i ∈ S, a i ≠ 0) :
    (univ.filter (fun b => cubeSum a b = 0 ∨ cubeSum a b = 1)).card ≤
      2 ^ (Fintype.card ι - S.card) * (S.card+1).choose ((S.card+1)/2) := by
  classical
  let split := Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => Bool)
  let inside (u : {i // i ∈ S} → Bool) := cubeSum (fun i : {i // i ∈ S} => a i) u
  let outside (v : {i // i ∉ S} → Bool) := cubeSum (fun i : {i // i ∉ S} => a i) v
  let f (p : ({i // i ∈ S} → Bool) × ({i // i ∉ S} → Bool)) : ℕ :=
    if inside p.1 = -outside p.2 ∨ inside p.1 = -outside p.2 + 1 then 1 else 0
  have decompose (b : ι → Bool) :
      inside (split b).1 + outside (split b).2 = cubeSum a b := by
    unfold inside outside cubeSum
    convert Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ S) (fun i => if b i then a i else 0) using 2
    all_goals
      apply sum_congr _ (fun _ _ => rfl)
      ext i
      simp
  rw [card_filter]
  calc
    _ = ∑ b, f (split b) := by
      apply sum_congr rfl
      intro b _
      have eq := decompose b
      have iff : (cubeSum a b = 0 ∨ cubeSum a b = 1) ↔
          inside (split b).1 = -outside (split b).2 ∨
          inside (split b).1 = -outside (split b).2 + 1 := by
        constructor <;> rintro (h | h) <;> first | left; linarith | right; linarith
      simp only [f, iff]
    _ = ∑ p, f p := split.sum_comp f
    _ = ∑ v, ∑ u, f (u,v) := Fintype.sum_prod_type_right _
    _ ≤ ∑ _v : {i // i ∉ S} → Bool, (S.card+1).choose ((S.card+1)/2) := by
      refine sum_le_sum fun v _ => ?_
      have hb := two_levels (fun i : {i // i ∈ S} => a i) (fun i => hS i i.property) (-outside v)
      simpa only [f, inside, ← card_filter, Fintype.card_coe] using hb
    _ = _ := by simp [Fintype.card_subtype_compl]

end
end GoldbachProgress.Concentration

end

section

namespace GoldbachProgress.Binomial

/-- The even-dimensional estimate uses the exact two-step recurrence. -/
theorem central_sq (n : ℕ) :
    (2 * n + 1) * (Nat.centralBinom n) ^ 2 ≤ 16 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have pos : 0 < (n + 1) ^ 2 := by positivity
    refine Nat.le_of_mul_le_mul_left ?_ pos
    calc
      (n + 1)^2 * ((2 * (n + 1) + 1) * (Nat.centralBinom (n+1))^2) =
          (2*n+3) * ((n+1) * Nat.centralBinom (n+1))^2 := by ring
      _ = (2*n+3) * (2*(2*n+1)*Nat.centralBinom n)^2 := by
        rw [Nat.succ_mul_centralBinom_succ]
      _ ≤ ((n+1)^2 * 16) * ((2*n+1) * (Nat.centralBinom n)^2) := by
        have step : (2*n+3)*(2*n+1) ≤ 4*(n+1)^2 := by nlinarith
        calc
          _ = ((2*n+3)*(2*n+1)) * (4*(2*n+1)*(Nat.centralBinom n)^2) := by ring
          _ ≤ (4*(n+1)^2) * (4*(2*n+1)*(Nat.centralBinom n)^2) :=
            Nat.mul_le_mul_right _ step
          _ = _ := by ring
      _ ≤ ((n+1)^2 * 16) * 16^n := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ 16 n]; ring

/-- The square of the middle binomial probability is at most the reciprocal
of the dimension. The statement also covers the zero-dimensional cube. -/
theorem middle_sq (d : ℕ) : d * (d.choose (d/2)) ^ 2 ≤ 4^d := by
  let n := d / 2
  change d * (d.choose n)^2 ≤ _
  have cases : d = 2*n ∨ d = 2*n+1 := by dsimp [n]; omega
  have heven : (4:ℕ)^(2*n) = 16^n := by rw [pow_mul]; norm_num
  rcases cases with hd | hd
  · rw [hd, heven]
    change 2*n*(Nat.centralBinom n)^2 ≤ _
    exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (central_sq n)
  · have half : (2*n+1).choose n ≤ 2*Nat.centralBinom n := by
      by_cases hn : n = 0
      · simp [hn]
      · rw [Nat.choose_succ_left _ _ (Nat.pos_of_ne_zero hn)]
        have h := Nat.choose_le_centralBinom (n-1) n
        change (2*n).choose (n-1) + Nat.centralBinom n ≤ _
        omega
    rw [hd, pow_succ 4 (2*n), heven]
    calc
      _ ≤ (2*n+1)*(2*Nat.centralBinom n)^2 := by gcongr
      _ = ((2*n+1)*(Nat.centralBinom n)^2)*4 := by ring
      _ ≤ _ := Nat.mul_le_mul_right 4 (central_sq n)

/-- Squared two-level concentration bound with dimension parameter `k`. -/
theorem two_level_sq (k : ℕ) :
    (k+1) * ((k+1).choose ((k+1)/2))^2 ≤ 4 * (2^k)^2 := by
  refine (middle_sq (k+1)).trans_eq ?_
  rw [pow_succ, ← pow_mul, Nat.mul_comm k 2, pow_mul]
  ring

/-- If fixing the coordinates outside a support of size `s` gives the two-level
count, the squared ambient density controls the size of the support. -/
theorem square_support_bound {r s N : ℕ} (hs : s ≤ r)
    (h : N ≤ 2^(r-s) * (s+1).choose ((s+1)/2)) :
    (s+1) * N^2 ≤ 4 * (2^r)^2 := by
  have exp : (2:ℕ)^(r-s) * 2^s = 2^r := by
    rw [← pow_add, Nat.sub_add_cancel hs]
  calc
    _ ≤ (s+1) * (2^(r-s) * (s+1).choose ((s+1)/2))^2 := by gcongr
    _ = (2^(r-s))^2 * ((s+1) * ((s+1).choose ((s+1)/2))^2) := by ring
    _ ≤ (2^(r-s))^2 * (4*(2^s)^2) := Nat.mul_le_mul_left _ (two_level_sq s)
    _ = 4 * (2^(r-s) * 2^s)^2 := by ring
    _ = _ := by rw [exp]

end GoldbachProgress.Binomial

end

section

namespace GoldbachProgress.Concentration

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The square of the density of any family of Boolean inputs on which a real
linear form is Boolean-valued controls the number of nonzero coefficients. -/
theorem support_density_sq (a : ι → ℝ) (A : Finset (ι → Bool))
    (hA : ∀ b ∈ A, cubeSum a b = 0 ∨ cubeSum a b = 1) :
    ((univ.filter (fun i => a i ≠ 0)).card + 1) * A.card^2 ≤
      4 * (2^(Fintype.card ι))^2 := by
  classical
  let S := univ.filter (fun i => a i ≠ 0)
  have hS : ∀ i ∈ S, a i ≠ 0 := fun _ hi => (mem_filter.mp hi).2
  have hb : A.card ≤ (univ.filter (fun b => cubeSum a b = 0 ∨ cubeSum a b = 1)).card :=
    card_le_card (fun b hb => mem_filter.mpr ⟨mem_univ b, hA b hb⟩)
  exact Binomial.square_support_bound S.card_le_univ (hb.trans (two_levels_on a S hS))

end GoldbachProgress.Concentration

end

section

open scoped Classical
namespace GoldbachProgress.SparseSpan

theorem card_binary_in_subspace {m : ℕ} (T : Finset (Fin m → ℝ))
    (W : Submodule ℝ (Fin m → ℝ)) (hTW : ∀ t ∈ T, t ∈ W)
    (hbin : ∀ t ∈ T, ∀ i, t i = 0 ∨ t i = 1) :
    T.card ≤ 2 ^ Module.finrank ℝ W := by
  classical
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let N : Matrix (Fin T.card) (Fin m) ℝ := fun i => (e i).val
  have hN : N.rank ≤ Module.finrank ℝ W := by
    rw [N.rank_eq_finrank_span_row]
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hTW _ (e i).property
  have hb i j : N i j = 0 ∨ N i j = 1 := hbin _ (e i).property j
  obtain ⟨_, _, code, _, _, hcode⟩ := gb_boolean_column_basis N hb
  have hi : Function.Injective code := by
    intro i j h
    exact e.injective (Subtype.ext ((hcode i j).mp h))
  have hc := Fintype.card_le_of_injective _ hi
  simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] at hc
  exact hc.trans (Nat.pow_le_pow_right (by decide) hN)

private theorem enumerate_support {r k : ℕ} (S : Finset (Fin r)) (hS : S.card ≤ k) :
    ∃ list : Fin k → Option (Fin r), ∀ i ∈ S, ∃ j, list j = some i := by
  classical
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let list (j : Fin k) : Option (Fin r) :=
    if h : j.val < S.card then some ((e.symm ⟨j.val,h⟩).val) else none
  refine ⟨list, ?_⟩
  intro i hi
  let j := e ⟨i,hi⟩
  refine ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hS⟩, ?_⟩
  dsimp only [list]
  rw [dite_eq_left j.isLt]
  exact congrArg some (congrArg Subtype.val (e.symm_apply_apply ⟨i, hi⟩))

theorem sparse_column_bound {m n r k : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (g : Fin r → Fin m → ℝ)
    (hbin : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hsparse : ∀ j, ∃ S : Finset (Fin r), S.card ≤ k ∧
      M.col j ∈ Submodule.span ℝ (g '' (S : Set (Fin r)))) :
    (Finset.univ.image M.col).card ≤ (2 * (r + 1)) ^ k := by
  classical
  let C := Finset.univ.image M.col
  let vec (o : Option (Fin r)) : Fin m → ℝ := o.elim 0 g
  let W (list : Fin k → Option (Fin r)) := Submodule.span ℝ (Set.range (vec ∘ list))
  let block (list : Fin k → Option (Fin r)) := C.filter (fun t => t ∈ W list)
  have hcover : C ⊆ Finset.univ.biUnion block := by
    intro t ht
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨S, hS, hmem⟩ := hsparse j
    obtain ⟨list, hl⟩ := enumerate_support S hS
    refine Finset.mem_biUnion.mpr ⟨list, Finset.mem_univ _, Finset.mem_filter.mpr ⟨ht, ?_⟩⟩
    apply (Submodule.span_mono ?_) hmem
    rintro _ ⟨i,hi,rfl⟩
    obtain ⟨q,hq⟩ := hl i hi
    exact ⟨q, by simp [Function.comp, hq, vec]⟩
  have hblock (list) : (block list).card ≤ 2^k := by
    apply (card_binary_in_subspace (block list) (W list) (fun t ht => (Finset.mem_filter.mp ht).2) ?_).trans
    · apply Nat.pow_le_pow_right (by decide)
      simpa only [Fintype.card_fin, Set.finrank, W] using
        (finrank_range_le_card (R := ℝ) (vec ∘ list))
    · intro t ht i
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
      exact hbin i j
  calc
    C.card ≤ (Finset.univ.biUnion block).card := Finset.card_le_card hcover
    _ ≤ Finset.univ.card * (2^k) :=
      Finset.card_biUnion_le_card_mul Finset.univ block (2^k) (fun list _ => hblock list)
    _ = (2 * (r+1))^k := by simp [mul_pow, Nat.mul_comm]
theorem sparse_expansion_column_bound {m n r k : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (pick : Fin r → Fin n) (coeff : Fin n → Fin r → ℝ)
    (hbin : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hentries : ∀ i j, M i j = ∑ q, coeff j q * M i (pick q))
    (hsupp : ∀ j, (Finset.univ.filter (fun q => coeff j q ≠ 0)).card ≤ k) :
    (Finset.univ.image M.col).card ≤ (2 * (r + 1)) ^ k := by
  classical
  apply sparse_column_bound M (fun q => M.col (pick q)) hbin
  intro j
  let S : Finset (Fin r) := Finset.univ.filter (fun q => coeff j q ≠ 0)
  let W := Submodule.span ℝ ((fun q => M.col (pick q)) '' (S : Set (Fin r)))
  refine ⟨S, hsupp j, ?_⟩
  have hexp : M.col j = ∑ q, coeff j q • M.col (pick q) := by
    funext i
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply] using hentries i j
  rw [hexp]
  apply W.sum_mem
  intro q _
  by_cases hq : coeff j q = 0
  · simp [hq]
  · apply W.smul_mem
    exact Submodule.subset_span ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩, rfl⟩

end GoldbachProgress.SparseSpan

end

open scoped Classical

theorem Conjectures.Cuts.Taskf81caa01383b0450ec691026 : (∀ (x1 x2 : ℕ) (x3 : Matrix (Fin x1) (Fin x2) ℝ), (0 : ℕ) < x2 → (∀ (x5 : Fin x1) (x6 : Fin x2), x3 x5 x6 = (0 : ℝ) ∨ x3 x5 x6 = (1 : ℝ)) → ∃ (x6 : ℕ), (x6 + (1 : ℕ)) * (Finset.image x3.row Finset.univ).card ^ (2 : ℕ) ≤ (4 : ℕ) * ((2 : ℕ) ^ x3.rank) ^ (2 : ℕ) ∧ (Finset.image x3.col Finset.univ).card ≤ ((2 : ℕ) * (x3.rank + (1 : ℕ))) ^ x6) := by
  intro m n M hn hbool
  classical
  obtain ⟨pick, coeff, code, bits, entries, fibers⟩ := gb_boolean_column_basis M hbool
  obtain ⟨counts, hsub⟩ := gb_row_pattern_stats M hbool code coeff entries fibers
  let size (j : Fin n) := (Finset.univ.filter (fun q => coeff j q ≠ 0)).card
  obtain ⟨j, _, largest⟩ := Finset.exists_max_image Finset.univ size
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨size j, ?_, ?_⟩
  · have bound := GoldbachProgress.Concentration.support_density_sq (coeff j) (Finset.univ.image code)
      (fun b hb => (Finset.mem_filter.mp (hsub j hb)).2)
    simpa only [size, counts, Fintype.card_fin] using bound
  · apply GoldbachProgress.SparseSpan.sparse_expansion_column_bound M pick coeff hbool _ (fun l => largest l (Finset.mem_univ l))
    intro i l
    rw [← entries i l]
    apply Finset.sum_congr rfl
    intro q _
    rw [← bits i q]
    cases code i q <;> simp
