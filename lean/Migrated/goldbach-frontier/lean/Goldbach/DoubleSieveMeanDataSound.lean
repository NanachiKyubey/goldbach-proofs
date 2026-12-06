import Goldbach.DoubleSieveDefs
import Goldbach.DoubleSieveSignAuxMass
import Goldbach.DoubleSieveMeanDataCompute

/-!
# Double sieve mean certificate: soundness of the kernel computations (module D-data)

For arbitrary storage words `T1 T2 T3` and grid data `G`:

* `meanLB_eq`: `dsMeanLB τ (dsGV G)` for `τ = tabN neg T1 T2 T3` (`dsTableOf T1 T2 T3`, or its
  negation `dsNeg` when `neg`), as `lbOf` of the five natural totals `dsTot q` (`q = 0, …, 4`) of
  `Goldbach/DoubleSieveMeanDataCompute.lean`: `MID = tot 0 - tot 1`, `ERR = tot 2`,
  `SIMP = tot 3 - tot 4`.
* `net_ge`: a lower bound for `dsNet` from the values of its parts.
* `gridOK_of`: `dsGridOK (dsGV G)` from the two loop checks of the grid.
* Join lemmas of the chunk sums (`dsS1_join`, …) for the assembly.

Proof: each frozen term of a box is `P - N` with `P N : ℕ` the positive and negative parts
(`Int` floor division of a natural or of the negative of a natural by a natural, `ediv_nat`,
`ediv_neg_nat`); the sums over `dsMarkBoxes` are the loops `dsS1/2/3F` by `dsBoxSum_eq` of S-core.
-/

namespace Goldbach.DSMean

open Goldbach Goldbach.DSSign

set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem ediv_nat (a d : ℕ) : (a : ℤ) / (d : ℤ) = ((a / d : ℕ) : ℤ) := Int.ofNat_ediv_ofNat

theorem ediv_neg_nat (a d : ℕ) : (-(a : ℤ)) / (d : ℤ) = -(((a + d - 1) / d : ℕ) : ℤ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have e1 := Nat.div_add_mod (a + d - 1) d
  have e2 := Nat.mod_lt (a + d - 1) hd
  set t := (a + d - 1) / d
  set r := (a + d - 1) % d
  have hdz : (0 : ℤ) < d := by exact_mod_cast hd
  exact ((Int.ediv_emod_unique hdz (a := -(a:ℤ)) (r := (d:ℤ) * t - a) (q := -(t:ℤ))).mpr
    ⟨by ring, by zify [show 1 ≤ a + d by omega] at e1; nlinarith,
      by zify [show 1 ≤ a + d by omega] at e1; nlinarith⟩).1

theorem pred_div_self (d : ℕ) : (d - 1) / d = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rfl
  · exact Nat.div_eq_of_lt (by omega)

/-- `e = A - B` with `A = 0 ∨ B = 0`: floor division by a natural. -/
theorem signed_div (A B D : ℕ) (hz : A = 0 ∨ B = 0) (e : ℤ) (he : e = (A : ℤ) - B) :
    e / (D : ℤ) = ((A / D : ℕ) : ℤ) - (((B + D - 1) / D : ℕ) : ℤ) := by
  rcases hz with rfl | rfl
  · rw [he, Nat.zero_div]; simp only [Nat.cast_zero, zero_sub]; exact ediv_neg_nat B D
  · rw [he, Nat.zero_add, pred_div_self]; simp only [Nat.cast_zero, sub_zero]; exact ediv_nat A D

theorem div_pos' (A D : ℕ) (e : ℤ) (he : e = (A : ℤ)) :
    e / (D : ℤ) = ((A / D : ℕ) : ℤ) - ((0 : ℕ) : ℤ) := by
  rw [he, ediv_nat]; simp

theorem div_neg' (B D : ℕ) (e : ℤ) (he : e = -(B : ℤ)) :
    e / (D : ℤ) = ((0 : ℕ) : ℤ) - (((B + D - 1) / D : ℕ) : ℤ) := by
  rw [he, ediv_neg_nat]; simp

theorem simplex_core (cP cN : ℕ) (hz : cP = 0 ∨ cN = 0) (F ic D0 pnA pnB pdA pdB : ℕ) :
    (let c : ℤ := (cP : ℤ) - cN
     let base : ℤ := 19200 * (F : ℤ)
     let dev : ℤ := 30020000000 * (ic : ℤ)
     let (nf, pn, pd) : ℤ × ℕ × ℕ :=
       if 0 ≤ c then (base - dev, pnA, pdA) else (base + dev, pnB, pdB)
     (c * nf * (pd : ℤ)) / ((D0 * ic * pn : ℕ) : ℤ)) =
    ((if cN = 0 then
        (if 30020000000 * ic ≤ 19200 * F then cP * (19200 * F - 30020000000 * ic) * pdA / (D0 * ic * pnA)
         else 0) else 0 : ℕ) : ℤ) -
    ((if cN = 0 then
        (if 30020000000 * ic ≤ 19200 * F then 0 else
          (cP * (30020000000 * ic - 19200 * F) * pdA + D0 * ic * pnA - 1) / (D0 * ic * pnA))
      else (cN * (19200 * F + 30020000000 * ic) * pdB + D0 * ic * pnB - 1) / (D0 * ic * pnB) : ℕ) : ℤ) := by
  dsimp only
  by_cases hN : cN = 0
  · subst hN
    have h0 : (0 : ℤ) ≤ (cP : ℤ) - ((0 : ℕ) : ℤ) := by simp
    simp only [if_pos h0, if_true]
    by_cases hd : 30020000000 * ic ≤ 19200 * F
    · simp only [if_pos hd]
      apply div_pos'
      push_cast [hd]; ring
    · simp only [if_neg hd]
      apply div_neg'
      push_cast [show 19200 * F ≤ 30020000000 * ic by omega]; ring
  · have hP : cP = 0 := hz.resolve_right hN
    subst hP
    have h0 : ¬ (0 : ℤ) ≤ ((0 : ℕ) : ℤ) - (cN : ℤ) := by omega
    simp only [if_neg h0, if_neg hN]
    apply div_neg'
    push_cast; ring

section Box

variable (τ : DSTable) (G : List ℕ) (b : List ℕ) (nP nN : ℕ) (hz : nP = 0 ∨ nN = 0)
  (hn : dsNum τ b = (nP : ℤ) - nN) (k s sym p p1 p2 m kf : ℕ)

include hz hn in
theorem box_mid (hk : b.length = k) (hs : b.sum = s) (hsym : sr3Sym b = sym)
    (hp2 : (b.map fun v => 2 * v + 1).prod = p2) :
    (if dsCubeBox b then dsMidTerm τ (dsGV G) b else 0) =
      (dsQ 0 G nP nN k s sym p p1 p2 m kf : ℤ) - (dsQ 1 G nP nN k s sym p p1 p2 m kf : ℤ) := by
  have hc : dsCubeBox b = true ↔ (s + k ≤ 170 ∨ (k = 3 ∧ s = 168)) := by
    simp [dsCubeBox, dsU, hk, hs]
  unfold dsQ
  simp only [↓reduceIte, Nat.reduceEqDiff]
  by_cases h : s + k ≤ 170 ∨ (k = 3 ∧ s = 168)
  · rw [if_pos (hc.mpr h), if_pos h, if_pos h]
    unfold dsMidTerm dsNode
    simp only [hk, hs, hsym, hp2]
    apply signed_div _ _ _ (by rcases hz with rfl | rfl <;> simp)
    rw [hn]; push_cast; ring
  · rw [if_neg (by rwa [hc]), if_neg h, if_neg h]; simp

include hz hn in
theorem box_err (hk : b.length = k) (hs : b.sum = s) (hsym : sr3Sym b = sym) (hp : b.prod = p) :
    (if dsCubeBox b then dsErrorTerm τ b else 0) = dsQ 2 G nP nN k s sym p p1 p2 m kf := by
  have hc : dsCubeBox b = true ↔ (s + k ≤ 170 ∨ (k = 3 ∧ s = 168)) := by
    simp [dsCubeBox, dsU, hk, hs]
  unfold dsQ
  simp only [↓reduceIte, Nat.reduceEqDiff]
  by_cases h : s + k ≤ 170 ∨ (k = 3 ∧ s = 168)
  · rw [if_pos (hc.mpr h), if_pos h]
    unfold dsErrorTerm
    have ha : (dsNum τ b).natAbs = nP + nN := by
      rw [hn]; rcases hz with rfl | rfl <;> simp
    simp only [hk, hsym, hp, ha]
  · rw [if_neg (by rwa [hc]), if_neg h]

include hz hn in
theorem box_simp (hk : b.length = k) (hs : b.sum = s) (hsym : sr3Sym b = sym) (hp : b.prod = p)
    (hp1 : (b.map (· + 1)).prod = p1) (hm : b.foldr min 300 = m) (hkf : k.factorial = kf) :
    (if dsSimplexBox b then dsSimplexTerm τ (dsGV G) b else 0) =
      (dsQ 3 G nP nN k s sym p p1 p2 m kf : ℤ) - (dsQ 4 G nP nN k s sym p p1 p2 m kf : ℤ) := by
  have hc : dsSimplexBox b = true ↔ 170 < s + k := by
    simp [dsSimplexBox, dsU, hk, hs]
  unfold dsQ
  simp only [↓reduceIte, Nat.reduceEqDiff]
  by_cases h : 170 < s + k
  · rw [if_pos (hc.mpr h), if_pos h, if_pos h]
    unfold dsSimplexTerm
    simp only [hk, hs, hsym, hp, hp1, hm, hkf]
    by_cases hlow : s = 169
    · simp only [if_pos hlow, hn]
      unfold dsSimpP dsSimpN dsNodeS
      simp only [if_pos hlow]
      exact simplex_core nP nN hz _ _ _ _ _ _ _
    · simp only [if_neg hlow, hn, neg_sub]
      unfold dsSimpP dsSimpN dsNodeS
      simp only [if_neg hlow]
      exact simplex_core nN nP hz.symm _ _ _ _ _ _ _
  · rw [if_neg (by rwa [hc]), if_neg h, if_neg h]; simp

end Box


/-! ## The two tables -/

/-- The table `dsTableOf T1 T2 T3`, negated when `neg`. -/
noncomputable def tabN (neg : Bool) (T1 T2 : ℕ) (T3 : List ℕ) : DSTable :=
  if neg then dsNeg (dsTableOf T1 T2 T3) else dsTableOf T1 T2 T3

theorem dsNum_neg (τ : DSTable) (S : List ℕ) : dsNum (dsNeg τ) S = -dsNum τ S := by
  unfold dsNum dsNeg
  dsimp only
  split_ifs <;> simp

theorem num_field (neg : Bool) (T1 T2 : ℕ) (T3 : List ℕ) (S : List ℕ) (fd : ℕ)
    (hS : S.Pairwise (· ≤ ·)) (h40 : ∀ x ∈ S, 40 ≤ x)
    (hv : 1 ≤ S.length ∧ S.length ≤ 3 ∧ S.sum < 170) (hfd : dsTableOf T1 T2 T3 S = dsFieldVal fd) :
    dsNum (tabN neg T1 T2 T3) S = (dsNP neg fd : ℤ) - (dsNN neg fd : ℤ) := by
  have h0 : dsNum (dsTableOf T1 T2 T3) S = dsFieldVal fd := by
    rw [dsNum_sorted _ S hS h40, if_pos hv, hfd]
  unfold tabN dsNP dsNN dsFieldVal at *
  cases neg
  · simp only [Bool.false_eq_true, if_false, h0]; omega
  · simp only [if_true, dsNum_neg, h0]; omega

theorem nz (neg : Bool) (fd : ℕ) : dsNP neg fd = 0 ∨ dsNN neg fd = 0 := by
  unfold dsNP dsNN; cases neg <;> simp <;> omega

/-! ## One box of each shape -/

/-- The quantities of a box as a function of the cell list. -/
noncomputable def gq (q : ℕ) (neg : Bool) (G : List ℕ) (T1 T2 : ℕ) (T3 : List ℕ) : List ℕ → ℕ
  | [a] => dsQ1 q neg G T1 a
  | [a, b] => dsQ2 q neg G T2 a b
  | [a, b, c] => dsQ3 q neg G T3 a b c
  | _ => 0

/-- A mark box: one to three sorted cells `≥ 40` with sum `≤ 169`. -/
def MarkBox (b : List ℕ) : Prop :=
  1 ≤ b.length ∧ b.length ≤ 3 ∧ b.Pairwise (· ≤ ·) ∧ (∀ x ∈ b, 40 ≤ x) ∧ b.sum ≤ 169

theorem box_all (neg : Bool) (G : List ℕ) (T1 T2 : ℕ) (T3 : List ℕ) (b : List ℕ) (hb : MarkBox b) :
    (if dsCubeBox b then dsMidTerm (tabN neg T1 T2 T3) (dsGV G) b else 0) =
        (gq 0 neg G T1 T2 T3 b : ℤ) - (gq 1 neg G T1 T2 T3 b : ℤ) ∧
    (if dsCubeBox b then dsErrorTerm (tabN neg T1 T2 T3) b else 0) = gq 2 neg G T1 T2 T3 b ∧
    (if dsSimplexBox b then dsSimplexTerm (tabN neg T1 T2 T3) (dsGV G) b else 0) =
        (gq 3 neg G T1 T2 T3 b : ℤ) - (gq 4 neg G T1 T2 T3 b : ℤ) := by
  obtain ⟨hl1, hl3, hp, h40, hs⟩ := hb
  match b, hl1, hl3, hp, h40, hs with
  | [a], _, _, _, h40, hs =>
    simp only [List.sum_cons, List.sum_nil] at hs
    have ha : 40 ≤ a := h40 a (by simp)
    have hn := num_field neg T1 T2 T3 [a] (dsF1 T1 a) (by simp) h40 (by simp <;> omega) rfl
    exact ⟨box_mid _ G _ _ _ (nz _ _) hn 1 a 1 a (a + 1) (2 * a + 1) a 1 rfl (by simp) rfl (by simp),
      box_err _ G _ _ _ (nz _ _) hn 1 a 1 a (a + 1) (2 * a + 1) a 1 rfl (by simp) rfl (by simp),
      box_simp _ G _ _ _ (nz _ _) hn 1 a 1 a (a + 1) (2 * a + 1) a 1 rfl (by simp) rfl (by simp)
        (by simp) (by simp <;> omega) rfl⟩
  | [a, c], _, _, hp, h40, hs =>
    simp only [List.sum_cons, List.sum_nil] at hs
    have hac : a ≤ c := List.rel_of_pairwise_cons hp (by simp)
    have ha : 40 ≤ a := h40 a (by simp)
    have hn := num_field neg T1 T2 T3 [a, c] (dsF2 T2 a c) hp h40 (by simp <;> omega) rfl
    have hsym : sr3Sym [a, c] = if a = c then 2 else 1 := rfl
    exact ⟨box_mid _ G _ _ _ (nz _ _) hn 2 (a + c) _ (a * c) ((a + 1) * (c + 1))
        ((2 * a + 1) * (2 * c + 1)) a 2 rfl (by simp <;> ring) hsym (by simp),
      box_err _ G _ _ _ (nz _ _) hn 2 (a + c) _ (a * c) ((a + 1) * (c + 1))
        ((2 * a + 1) * (2 * c + 1)) a 2 rfl (by simp <;> ring) hsym (by simp),
      box_simp _ G _ _ _ (nz _ _) hn 2 (a + c) _ (a * c) ((a + 1) * (c + 1))
        ((2 * a + 1) * (2 * c + 1)) a 2 rfl (by simp <;> ring) hsym (by simp) (by simp)
        (by simp <;> omega) rfl⟩
  | [a, b, c], _, _, hp, h40, hs =>
    simp only [List.sum_cons, List.sum_nil] at hs
    have hab : a ≤ b := List.rel_of_pairwise_cons hp (by simp)
    have hbc : b ≤ c := List.rel_of_pairwise_cons hp.of_cons (by simp)
    have ha : 40 ≤ a := h40 a (by simp)
    have hn := num_field neg T1 T2 T3 [a, b, c] (dsFd3 T3 a b c) hp h40 (by simp <;> omega) rfl
    have hsym : sr3Sym [a, b, c] = if a = c then 6 else if a = b ∨ b = c then 2 else 1 := rfl
    exact ⟨box_mid _ G _ _ _ (nz _ _) hn 3 (a + b + c) _ (a * b * c) ((a + 1) * (b + 1) * (c + 1))
        ((2 * a + 1) * (2 * b + 1) * (2 * c + 1)) a 6 rfl (by simp <;> ring) hsym (by simp <;> ring),
      box_err _ G _ _ _ (nz _ _) hn 3 (a + b + c) _ (a * b * c) ((a + 1) * (b + 1) * (c + 1))
        ((2 * a + 1) * (2 * b + 1) * (2 * c + 1)) a 6 rfl (by simp <;> ring) hsym (by simp <;> ring),
      box_simp _ G _ _ _ (nz _ _) hn 3 (a + b + c) _ (a * b * c) ((a + 1) * (b + 1) * (c + 1))
        ((2 * a + 1) * (2 * b + 1) * (2 * c + 1)) a 6 rfl (by simp <;> ring) hsym (by simp <;> ring)
        (by simp <;> ring) (by simp <;> omega) rfl⟩


/-! ## Sums over the mark boxes -/

theorem sum_filter_ite {β : Type*} [AddCommMonoid β] (L : List (List ℕ)) (p : List ℕ → Bool)
    (t : List ℕ → β) :
    ((L.filter p).map t).sum = (L.map fun x => if p x then t x else 0).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.filter_cons]
    by_cases h : p x
    · simp [h, ih]
    · simp [h, ih]

theorem sum_sub_of (L : List (List ℕ)) (t : List ℕ → ℤ) (P N : List ℕ → ℕ)
    (h : ∀ x ∈ L, t x = (P x : ℤ) - (N x : ℤ)) :
    (L.map t).sum = (((L.map P).sum : ℕ) : ℤ) - (((L.map N).sum : ℕ) : ℤ) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    ring

theorem sum_eq_of (L : List (List ℕ)) (t : List ℕ → ℕ) (P : List ℕ → ℕ)
    (h : ∀ x ∈ L, t x = P x) : (L.map t).sum = (L.map P).sum := by
  rw [List.map_congr_left h]

theorem markBoxes_eq : dsMarkBoxes =
    dsBoxesBetween 1 40 0 169 ++ (dsBoxesBetween 2 40 0 169 ++ dsBoxesBetween 3 40 0 169) := by
  simp only [dsMarkBoxes, dsL0, dsU, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem markBox_of (b : List ℕ) (hb : b ∈ dsMarkBoxes) : MarkBox b := by
  rw [markBoxes_eq] at hb
  simp only [List.mem_append] at hb
  rcases hb with hb | hb | hb <;>
  · obtain ⟨h1, h2, h3, _, h5⟩ := mem_dsBoxesBetween _ _ _ _ b hb
    exact ⟨by omega, by omega, h3, h2, h5⟩

theorem boxSum_succ (g : List ℕ → ℕ) (k lo smin smax : ℕ) (pre : List ℕ) :
    dsBoxSum g (k + 1) lo smin smax pre =
      dsLoopSum (fun b => dsBoxSum g k b (smin - b) (smax - b) (dsSnoc pre b)) lo
        (smax / (k + 1) + 1) := rfl

theorem boxSum_zero (g : List ℕ → ℕ) (lo smax : ℕ) (pre : List ℕ) :
    dsBoxSum g 0 lo 0 smax pre = g pre := rfl

section Loops

variable (q : ℕ) (neg : Bool) (G : List ℕ) (T1 T2 : ℕ) (T3 : List ℕ)

theorem loops_one :
    dsBoxSum (gq q neg G T1 T2 T3) 1 40 0 169 [] = dsS1 q neg G T1 40 170 := by
  rw [boxSum_succ]
  unfold dsS1
  rw [show 169 / (0 + 1) + 1 = 170 by norm_num]
  apply dsLoopSum_congr
  intro a _ _
  rw [Nat.zero_sub, boxSum_zero]; rfl

theorem loops_two :
    dsBoxSum (gq q neg G T1 T2 T3) 2 40 0 169 [] = dsS2 q neg G T2 40 85 := by
  rw [boxSum_succ]
  unfold dsS2
  rw [show 169 / (1 + 1) + 1 = 85 by norm_num]
  apply dsLoopSum_congr
  intro a _ ha
  rw [Nat.zero_sub, boxSum_succ, show (169 - a) / (0 + 1) + 1 = 170 - a by omega]
  apply dsLoopSum_congr
  intro b _ _
  rw [Nat.zero_sub, boxSum_zero]; rfl

theorem loops_three :
    dsBoxSum (gq q neg G T1 T2 T3) 3 40 0 169 [] = dsS3F q neg G T3 40 57 := by
  rw [boxSum_succ]
  unfold dsS3F
  rw [show 169 / (2 + 1) + 1 = 57 by norm_num]
  apply dsLoopSum_congr
  intro a _ ha
  rw [Nat.zero_sub, boxSum_succ]
  unfold dsS3
  rw [show (169 - a) / (1 + 1) + 1 = (169 - a) / 2 + 1 by norm_num]
  apply dsLoopSum_congr
  intro b _ hb
  rw [Nat.zero_sub, boxSum_succ, show (169 - a - b) / (0 + 1) + 1 = 170 - a - b by omega]
  apply dsLoopSum_congr
  intro c _ _
  rw [Nat.zero_sub, boxSum_zero]; rfl

theorem sum_gq : ((dsMarkBoxes.map (gq q neg G T1 T2 T3)).sum) = dsTot q neg G T1 T2 T3 := by
  have h1 := dsBoxSum_eq (gq q neg G T1 T2 T3) 1 40 0 169 []
  have h2 := dsBoxSum_eq (gq q neg G T1 T2 T3) 2 40 0 169 []
  have h3 := dsBoxSum_eq (gq q neg G T1 T2 T3) 3 40 0 169 []
  simp only [List.nil_append] at h1 h2 h3
  rw [markBoxes_eq, List.map_append, List.map_append, List.sum_append, List.sum_append, ← h1, ← h2,
    ← h3, loops_one, loops_two, loops_three]
  unfold dsTot
  ring

end Loops

/-- **The three certificate integers** of `dsMeanLB` for the table `tabN neg T1 T2 T3` and the
grid `dsGV G`, as the natural totals of the loops. -/
theorem sums_eq (neg : Bool) (G : List ℕ) (T1 T2 : ℕ) (T3 : List ℕ) :
    ((dsMarkBoxes.filter dsCubeBox).map (dsMidTerm (tabN neg T1 T2 T3) (dsGV G))).sum =
        (dsTot 0 neg G T1 T2 T3 : ℤ) - (dsTot 1 neg G T1 T2 T3 : ℤ) ∧
    ((dsMarkBoxes.filter dsCubeBox).map (dsErrorTerm (tabN neg T1 T2 T3))).sum =
        dsTot 2 neg G T1 T2 T3 ∧
    ((dsMarkBoxes.filter dsSimplexBox).map (dsSimplexTerm (tabN neg T1 T2 T3) (dsGV G))).sum =
        (dsTot 3 neg G T1 T2 T3 : ℤ) - (dsTot 4 neg G T1 T2 T3 : ℤ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_filter_ite, sum_sub_of _ _ (gq 0 neg G T1 T2 T3) (gq 1 neg G T1 T2 T3)
      (fun x hx => (box_all neg G T1 T2 T3 x (markBox_of x hx)).1), sum_gq, sum_gq]
  · rw [sum_filter_ite, sum_eq_of _ _ (gq 2 neg G T1 T2 T3)
      (fun x hx => (box_all neg G T1 T2 T3 x (markBox_of x hx)).2.1), sum_gq]
  · rw [sum_filter_ite, sum_sub_of _ _ (gq 3 neg G T1 T2 T3) (gq 4 neg G T1 T2 T3)
      (fun x hx => (box_all neg G T1 T2 T3 x (markBox_of x hx)).2.2), sum_gq, sum_gq]

/-- The value of `dsMeanLB` from the three certificate integers `v0 - v1`, `v2`, `v3 - v4`. -/
noncomputable def lbOf (v0 v1 v2 v3 v4 : ℕ) : ℝ :=
  (((v0 : ℤ) - (v1 : ℤ) : ℤ) : ℝ) / 10 ^ 12 - (dsBoxRemainder + dsGridErr) * ((v2 : ℕ) : ℝ) / 10 ^ 8 +
    (((v3 : ℤ) - (v4 : ℤ) : ℤ) : ℝ) / 10 ^ 12

/-- `dsMeanLB` of the table `tabN neg T1 T2 T3` with the grid `dsGV G`. -/
theorem meanLB_eq (neg : Bool) (G : List ℕ) (T1 T2 : ℕ) (T3 : List ℕ) :
    dsMeanLB (tabN neg T1 T2 T3) (dsGV G) =
      lbOf (dsTot 0 neg G T1 T2 T3) (dsTot 1 neg G T1 T2 T3) (dsTot 2 neg G T1 T2 T3)
        (dsTot 3 neg G T1 T2 T3) (dsTot 4 neg G T1 T2 T3) := by
  obtain ⟨h1, h2, h3⟩ := sums_eq neg G T1 T2 T3
  unfold dsMeanLB lbOf
  rw [h1, h2, h3]

/-- The certified net from the values of its parts (`dsRMass` enters through an upper bound). -/
theorem net_ge (τm τp : DSTable) (f : ℕ → ℕ) (c Z mM mP Rb : ℝ)
    (hZ : (f 19200 : ℝ) / 10 ^ 12 = Z) (hM : dsMeanLB τm f = mM) (hP : dsMeanLB (dsNeg τp) f = mP)
    (hR : dsRMass τm ≤ Rb) (hB : 0 ≤ Z + dsGridErr - mP)
    (hc : c ≤ (Z - dsGridErr + mM) - (Z + dsGridErr - mP) * (129 / 128) * Rb) :
    c ≤ dsNet τm τp f := by
  unfold dsNet
  rw [hZ, hM, hP]
  have h : (Z + dsGridErr - mP) * (129 / 128) * dsRMass τm ≤ (Z + dsGridErr - mP) * (129 / 128) * Rb :=
    mul_le_mul_of_nonneg_left hR (by positivity)
  linarith

/-! ## The grid -/

theorem dsLoop_join (f : ℕ → Bool) (lo mid hi : ℕ) (h1 : dsLoop f lo mid = true)
    (h2 : dsLoop f mid hi = true) : dsLoop f lo hi = true := by
  rw [dsLoop_iff] at h1 h2 ⊢
  intro k hk1 hk2
  by_cases h : k < mid
  · exact h1 k hk1 h
  · exact h2 k (by omega) hk2

theorem gridOK_of (G : List ℕ) (hI : dsLoop (dsGridInit G) 2560 5121 = true)
    (hS : dsLoop (dsGridStep G) 5121 19201 = true) : dsGridOK (dsGV G) := by
  rw [dsLoop_iff] at hI hS
  constructor
  · intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
    have := hI i h1 (by omega)
    unfold dsGridInit at this
    exact Nat.eq_of_beq_eq_true this
  · intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
    have := hS i h1 (by omega)
    unfold dsGridStep at this
    exact Nat.eq_of_beq_eq_true this

/-! ## Join lemmas of the chunk sums -/

section Joins

variable (q : ℕ) (neg : Bool) (G : List ℕ) (T1 T2 : ℕ) (T3 : List ℕ)

theorem dsTot_eq : dsTot q neg G T1 T2 T3 =
    dsS1 q neg G T1 40 170 + dsS2 q neg G T2 40 85 + dsS3F q neg G T3 40 57 := rfl

theorem dsS1_join (lo mid hi : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    dsS1 q neg G T1 lo hi = dsS1 q neg G T1 lo mid + dsS1 q neg G T1 mid hi :=
  dsLoopSum_join _ _ _ _ h1 h2

theorem dsS2_join (lo mid hi : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    dsS2 q neg G T2 lo hi = dsS2 q neg G T2 lo mid + dsS2 q neg G T2 mid hi :=
  dsLoopSum_join _ _ _ _ h1 h2

theorem dsS3_join (a lo mid hi : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    dsS3 q neg G T3 a lo hi = dsS3 q neg G T3 a lo mid + dsS3 q neg G T3 a mid hi :=
  dsLoopSum_join _ _ _ _ h1 h2

theorem dsS3F_join (lo mid hi : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    dsS3F q neg G T3 lo hi = dsS3F q neg G T3 lo mid + dsS3F q neg G T3 mid hi :=
  dsLoopSum_join _ _ _ _ h1 h2

theorem dsS3F_one (a b e : ℕ) (hb : a + 1 = b) (he : (169 - a) / 2 + 1 = e) :
    dsS3F q neg G T3 a b = dsS3 q neg G T3 a a e := by
  subst hb he
  unfold dsS3F
  rw [dsLoopSum_succ, if_neg (lt_irrefl a), dsLoopSum_empty _ _ _ le_rfl, Nat.add_zero]

end Joins

end Goldbach.DSMean
