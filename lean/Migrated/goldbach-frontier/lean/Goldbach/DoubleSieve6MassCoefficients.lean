import Goldbach.DoubleSieve6MassList
import Goldbach.DoubleSieve6MassCompute
import Goldbach.DoubleSieve6MassTail

/-! Reflection of the truncated complete homogeneous coefficient row. -/

namespace Goldbach.DS6.Finite

open Finset
open scoped Classical

noncomputable section

private theorem homogeneous_cons {k : ℕ} (a : ℝ) (q : Fin k → ℝ) (r : ℕ) :
    homogeneous (Fin.cons a q) r = (List.Nat.antidiagonal r |>.map fun pair =>
      a ^ pair.1 * homogeneous q pair.2).sum := by
  unfold homogeneous
  change ((List.Nat.antidiagonalTuple (k + 1) r).map fun e => ∏ i, Fin.cons a q i ^ e i).sum =
    (List.map (fun pair => a ^ pair.1 * ((List.Nat.antidiagonalTuple k pair.2).map fun e => ∏ i, q i ^ e i).sum)
      (List.Nat.antidiagonal r)).sum
  simp only [List.Nat.antidiagonalTuple, List.map_flatMap, sum_flatMap, List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro pair _
  rw [mul_sum_list]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  rw [Fin.prod_univ_succ]
  simp

private theorem homogeneous_cons_zero {k : ℕ} (a : ℝ) (q : Fin k → ℝ) :
    homogeneous (Fin.cons a q) 0 = homogeneous q 0 := by
  rw [homogeneous_cons]
  simp

private theorem homogeneous_cons_succ {k : ℕ} (a : ℝ) (q : Fin k → ℝ) (r : ℕ) :
    homogeneous (Fin.cons a q) (r + 1) = homogeneous q (r + 1) + a * homogeneous (Fin.cons a q) r := by
  rw [homogeneous_cons a q (r + 1), List.Nat.antidiagonal_succ, homogeneous_cons a q r]
  simp only [List.map_cons, List.sum_cons, pow_zero, one_mul, List.map_map, Function.comp_def, Prod.map_fst,
    Prod.map_snd, id_eq, mul_sum_list]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro pair _
  rw [pow_succ']
  ring

private def geomFrom (a prev : ℕ) : List ℕ → List ℕ
  | [] => []
  | b :: bs => let next := b + a * prev; next :: geomFrom a next bs

private theorem geomFrom_eq (a : ℕ) (row : List ℕ) (prev : ℕ) (rev : List ℕ) :
    (row.foldl (fun (prev, rev) b => let next := b + a * prev; (next, next :: rev)) (prev, rev)).2.reverse =
      rev.reverse ++ geomFrom a prev row := by
  induction row generalizing prev rev with
  | nil => simp [geomFrom]
  | cons b bs ih =>
    rw [List.foldl_cons, ih]
    simp [geomFrom, List.reverse_cons, List.append_assoc]

private theorem geomFrom_length (a prev : ℕ) (row : List ℕ) : (geomFrom a prev row).length = row.length := by
  induction row generalizing prev with
  | nil => rfl
  | cons b bs ih => simp [geomFrom, ih]

private theorem geomStep_length (a : ℕ) (row : List ℕ) : (geomStep a row).length = row.length := by
  simp [geomStep, geomFrom_eq, geomFrom_length]

private theorem geomFrom_values (a : ℕ) (row : List ℕ) (F G : ℕ → ℝ)
    (hrec : ∀ j, G (j + 1) = F j + (a : ℝ) * G j)
    (prev start : ℕ) (hp : (prev : ℝ) = G start)
    (hF : ∀ j (hj : j < row.length), (row[j] : ℝ) = F (start + j)) :
    ∀ j (hj : j < row.length), (((geomFrom a prev row)[j]! : ℕ) : ℝ) = G (start + j + 1) := by
  induction row generalizing prev start with
  | nil => intro j hj; simp at hj
  | cons b bs ih =>
    intro j hj
    have hb : (b : ℝ) = F start := by
      have h := hF 0 (by simp)
      change (b : ℝ) = F (start + 0) at h
      exact h
    have he : ((b + a * prev : ℕ) : ℝ) = G (start + 1) := by simp [hrec, hb, hp]
    cases j with
    | zero => simpa [geomFrom] using he
    | succ j =>
      have hj' : j < bs.length := by simpa using hj
      have hs (l : ℕ) (hl : l < bs.length) : (bs[l] : ℝ) = F (start + 1 + l) := by
        have h := hF (l + 1) (by simpa using hl)
        change ((bs[l] : ℕ) : ℝ) = F (start + (l + 1)) at h
        simpa only [Nat.add_assoc, Nat.add_comm 1 l] using h
      simpa [geomFrom, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (b + a * prev) (start+1) he hs j hj'

private theorem geomStep_homogeneous {k : ℕ} (a : ℕ) (q : Fin k → ℝ) (row : List ℕ)
    (hrow : ∀ j (hj : j < row.length), (row[j] : ℝ) = homogeneous q j) :
    ∀ j (_hj : j < row.length), (((geomStep a row)[j]! : ℕ) : ℝ) = homogeneous (Fin.cons (a : ℝ) q) j := by
  let G : ℕ → ℝ
    | 0 => 0
    | j + 1 => homogeneous (Fin.cons (a : ℝ) q) j
  have hrec (j : ℕ) : G (j + 1) = homogeneous q j + (a : ℝ) * G j := by
    cases j with
    | zero => simpa [G] using homogeneous_cons_zero (a : ℝ) q
    | succ j => exact homogeneous_cons_succ (a : ℝ) q j
  intro j hj
  simp only [geomStep, geomFrom_eq, List.reverse_nil, List.nil_append]
  simpa [G] using geomFrom_values a row (homogeneous q) G hrec 0 0 (by simp [G])
    (fun j hj => by simpa using hrow j hj) j hj

private theorem geomFoldr_homogeneous {k : ℕ} (q : Fin k → ℕ) (row : List ℕ)
    (hrow : ∀ j (hj : j < row.length), row[j] = if j = 0 then 1 else 0) :
    ∀ j (_hj : j < row.length),
      ((((List.ofFn q).foldr geomStep row)[j]! : ℕ) : ℝ) = homogeneous (fun i => (q i : ℝ)) j := by
  induction k with
  | zero =>
    intro j hj
    simp only [List.ofFn_zero, List.foldr_nil]
    rw [getElem!_pos row j hj, hrow j hj]
    cases j <;> simp [homogeneous]
  | succ k ih =>
    intro j hj
    rw [List.ofFn_succ, List.foldr_cons]
    let tail := (List.ofFn fun i => q i.succ).foldr geomStep row
    have hlen : tail.length = row.length := by
      dsimp only [tail]
      generalize List.ofFn (fun i : Fin k => q i.succ) = L
      induction L with
      | nil => rfl
      | cons a L h => simp [List.foldr_cons, geomStep_length, h]
    have htail l (hl : l < tail.length) : (tail[l] : ℝ) = homogeneous (fun i : Fin k => (q i.succ : ℝ)) l := by
      have he := ih (fun i => q i.succ) l (hlen ▸ hl)
      change (((tail[l]! : ℕ) : ℝ)) = _ at he
      rwa [getElem!_pos tail l hl] at he
    have h := geomStep_homogeneous (q 0) (fun i : Fin k => (q i.succ : ℝ)) tail htail j (hlen.symm ▸ hj)
    change (((geomStep (q 0) tail)[j]! : ℕ) : ℝ) = _
    rw [h]
    congr 1
    funext i
    refine Fin.cases rfl (fun _ => rfl) i

/-- The homogeneous coefficients are invariant under a permutation of
the coordinates. -/
theorem homogeneous_perm {k : ℕ} (q : Fin k → ℝ) (perm : Equiv.Perm (Fin k)) (r : ℕ) :
    homogeneous (q ∘ perm) r = homogeneous q r := by
  unfold homogeneous
  let E : (Fin k → ℕ) ≃ (Fin k → ℕ) := (Equiv.arrowCongr perm (Equiv.refl ℕ))
  apply Finset.sum_equiv E
  · intro e
    rw [Nat.mem_antidiagonalTuple, Nat.mem_antidiagonalTuple]
    have he : (∑ i, E e i) = ∑ i, e i := by
      apply Fintype.sum_equiv perm.symm
      intro i
      rfl
    rw [he]
  · intro e _
    apply Fintype.prod_equiv perm
    intro i
    simp [E, Function.comp_def]

/-- The integer coefficient is the numerator of the homogeneous coefficient
when the ratios use a common denominator. -/
theorem geomCoeff_sound {k : ℕ} (q : Fin k → ℕ) (scale r : ℕ) :
    (geomCoeff (List.ofFn q) r : ℝ) / (scale : ℝ) ^ r =
      homogeneous (fun i => (q i : ℝ) / scale) r := by
  let row : List ℕ := 1 :: List.replicate r 0
  have hrow j (hj : j < row.length) : row[j] = if j = 0 then 1 else 0 := by
    cases j <;> simp [row]
  have hget : r < row.length := by simp [row]
  have hv := geomFoldr_homogeneous (q ∘ Fin.rev) row hrow r hget
  have hrev : List.ofFn (q ∘ Fin.rev) = (List.ofFn q).reverse := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn, Function.comp_apply]
      congr 1
      apply Fin.ext
      simp only [Fin.val_rev]
      omega
  rw [hrev, List.foldr_reverse] at hv
  change (geomCoeff (List.ofFn q) r : ℝ) = _ at hv
  have hperm : (fun i => ((q ∘ Fin.rev) i : ℝ)) = (fun i => (q i : ℝ)) ∘ Fin.revPerm := rfl
  rw [hperm, homogeneous_perm] at hv
  rw [hv]
  unfold homogeneous
  rw [sum_div]
  apply sum_congr rfl
  intro e he
  simp only [div_pow, prod_div_distrib, prod_pow_eq_pow_sum, Nat.mem_antidiagonalTuple.mp he]

end
end Goldbach.DS6.Finite
