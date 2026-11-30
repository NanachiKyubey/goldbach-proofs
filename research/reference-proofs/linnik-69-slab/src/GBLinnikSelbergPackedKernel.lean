import GBLinnikSelbergFastFactors

open Finset
namespace GBLinnikSelbergFiniteReference
open GBLinnikSelbergWeighted

def codeBase : Nat := 2^90

/-- Little-endian digit encoding; arithmetic on codes reduces to a single Nat
operation regardless of the number of certificate accumulators. -/
def digitPack : List Nat → Nat
  | [] => 0
  | x :: xs => x + codeBase * digitPack xs

private theorem pack_zipWith : ∀ {xs ys : List ℕ}, xs.length = ys.length →
    digitPack (List.zipWith (·+·) xs ys) = digitPack xs + digitPack ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    have : ys = [] := List.length_eq_zero_iff.mp h.symm
    subst ys; rfl
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.zipWith_cons_cons, digitPack, ih h, Nat.mul_add]
      omega

private theorem pack_injective_bounded {xs ys : List ℕ} (hlen : xs.length = ys.length)
    (hx : ∀ n ∈ xs, n < codeBase) (hy : ∀ n ∈ ys, n < codeBase)
    (h : digitPack xs = digitPack ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hxy : x = y := by
        have hc := congrArg (· % codeBase) h
        simp only [digitPack, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (hx x (by simp)), Nat.mod_eq_of_lt (hy y (by simp))] at hc
        exact hc
      have hb : 0 < codeBase := by decide
      have ht : digitPack xs = digitPack ys := by
        apply (Nat.mul_right_inj hb.ne').mp
        have hh : x + codeBase * digitPack xs = x + codeBase * digitPack ys := by
          simpa only [digitPack, hxy] using h
        exact Nat.add_left_cancel hh
      rw [hxy, ih (by simpa using hlen)
        (fun _ hn => hx _ (List.mem_cons_of_mem _ hn))
        (fun _ hn => hy _ (List.mem_cons_of_mem _ hn)) ht]

private def valueIf (n mask value : Nat) : Nat :=
  if mask.Coprime n then value else 0

/-- Specialized fixed-width encoder, avoiding dependent arrays in the
kernel evaluator and sharing the arithmetic factor result across all masks. -/
def packedTerm (n : Nat) : Nat :=
  if Odd n then
    let f := fastFactors 18 n
    if f.Nodup then
      let d := (f.map (·-2)).prod
      let a := (scale*n+d-1)/d
      digitPack [1, scale/d, a, valueIf n 3 a, valueIf n 5 a, valueIf n 15 a,
        valueIf n 7 a, valueIf n 21 a, valueIf n 35 a, valueIf n 105 a]
    else 0
  else 0

private theorem packedTerm_eq {n : Nat} (hn : n ≤ 220000) :
    packedTerm n = digitPack (contribVector n).toList := by
  unfold packedTerm contribVector
  rw [fastFactors_eq 18 n (by exact hn.trans_lt (by decide)) hn]
  by_cases ho : Odd n
  · rw [ite_eq_left ho, ite_eq_left ho]
    by_cases hf : n.primeFactorsList.Nodup
    · rw [ite_eq_left hf, ite_eq_left hf]
      let d := (n.primeFactorsList.map (·-2)).prod
      let a := (scale*n+d-1)/d
      apply congrArg digitPack
      change [1, scale/d, a, valueIf n 3 a, valueIf n 5 a, valueIf n 15 a,
        valueIf n 7 a, valueIf n 21 a, valueIf n 35 a, valueIf n 105 a] =
        (Vector.ofFn (fun i : Fin 10 =>
          if i.val = 0 then 1 else if i.val = 1 then scale / d else
            let m := (selbergMaskRows[i.val-2]?.getD (1,1,1)).1
            if m.Coprime n then a else 0)).toList
      simp [Vector.toList_ofFn, List.ofFn_succ, selbergMaskRows, valueIf]
    · rw [ite_eq_right hf, ite_eq_right hf]
      decide +kernel
  · rw [ite_eq_right ho, ite_eq_right ho]
    decide +kernel

def packedBatch (a b : Nat) : Nat :=
  (List.range' a (b-a)).foldl (fun acc n => acc+packedTerm n) 0

private theorem pack_fold {L : List Nat} (hn : ∀ n ∈ L, n ≤ 220000)
    (v : Vector Nat 10) :
    digitPack ((L.foldl (fun r n => r.zipWith (·+·) (contribVector n)) v).toList) =
      L.foldl (fun acc n => acc+packedTerm n) (digitPack v.toList) := by
  induction L generalizing v with
  | nil => rfl
  | cons f L ih =>
    simp only [List.foldl_cons]
    rw [ih (fun n hm => hn n (List.mem_cons_of_mem _ hm)),
      Vector.toList_zipWith, pack_zipWith (by simp), packedTerm_eq (hn f (by simp))]

theorem packedBatch_eq {a b : Nat} (hab : a ≤ b) (hb : b ≤ 220000) :
    packedBatch a b = digitPack (batchVector a b).toList := by
  unfold packedBatch batchVector
  rw [pack_fold (fun n hn => by have := (List.mem_range'_1.mp hn).2; omega)]
  have he : digitPack (Vector.replicate 10 0 : Vector Nat 10).toList = 0 := by
    decide +kernel
  rw [he]

private theorem batchTerm_le {i n : Nat} (hn : n ≤ 220000) :
    batchTerm i n ≤ (scale+1)*220000 := by
  unfold batchTerm
  dsimp only
  split_ifs with h hi hj hk
  · decide
  · exact (Nat.div_le_self _ _).trans (by decide)
  · have hp : phiStarNat n ≤ n := by
      unfold phiStarNat
      exact (Finset.prod_le_prod (s := n.primeFactors) (fun p _ => Nat.sub_le p 2)).trans_eq
        (Nat.prod_primeFactors_of_squarefree h.2)
    apply (Nat.div_le_self _ _).trans
    calc
      _ ≤ scale*n + phiStarNat n := Nat.sub_le _ _
      _ ≤ scale*n + n := Nat.add_le_add_left hp _
      _ = (scale+1)*n := by ring
      _ ≤ (scale+1)*220000 := Nat.mul_le_mul_left _ hn
  all_goals simp

private theorem mathBatch_bound {a b : Nat} (hab : a ≤ b) (hb : b ≤ 220000) {i : Nat}
    (hi : i < 10) : (batchVector a b)[i] < codeBase := by
  rw [batchVector_get hab]
  unfold batch
  calc
    _ ≤ ∑ _ ∈ Ico a b, ((scale+1)*220000) :=
      sum_le_sum (fun n hn => batchTerm_le ((mem_Ico.mp hn).2.le.trans hb))
    _ = (b-a)*((scale+1)*220000) := by simp
    _ ≤ 220000*((scale+1)*220000) :=
      Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans hb)
    _ < codeBase := by decide

/-- The only closed computation needed to prove a whole batch is one
integer equality. Every digit is recovered by mathematical uniqueness. -/
theorem vector_of_packed_eq {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 220000)
    (v : Vector Nat 10) (hv : ∀ n ∈ v.toList, n < codeBase)
    (hc : packedBatch a b = digitPack v.toList) :
    batchVector a b = v := by
  apply Vector.toList_inj.mp
  refine pack_injective_bounded (by simp) ?_ hv ((packedBatch_eq hab hb).symm.trans hc)
  intro n hn
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hn
  subst n
  simpa using (mathBatch_bound hab hb (i := i) (by simpa using hi))

end GBLinnikSelbergFiniteReference

#print axioms GBLinnikSelbergFiniteReference.vector_of_packed_eq
