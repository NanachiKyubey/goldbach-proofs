import Mathlib

open Polynomial
open scoped BigOperators

namespace GoldbachPolynomialCollisions

private theorem taylor_difference_ne_zero (P : Polynomial ℤ) (hd : 2 ≤ P.natDegree)
    {r c : ℤ} (hr : r ≠ 0) : P.taylor r - P - C c ≠ 0 := by
  let d := P.natDegree - 1
  have h₀ : d ≠ 0 := by dsimp [d]; omega
  have h₁ : d + 1 = P.natDegree := by dsimp [d]; omega
  have h₁' : 1 + d = P.natDegree := by omega
  have hP : P ≠ 0 := by intro h; simp [h] at hd
  have hderiv : hasseDeriv d P = C (P.coeff d) + C (((d + 1 : ℕ) : ℤ) * P.leadingCoeff) * X := by
    ext k
    rcases k with _ | k
    · simp [hasseDeriv_coeff]
    rcases k with _ | k
    · rw [hasseDeriv_coeff, coeff_add, coeff_C_mul]
      have hc : (1 + d).choose d = d + 1 := by
        rw [Nat.add_comm 1 d, Nat.choose_succ_self_right]
      rw [hc, h₁', coeff_natDegree]
      norm_num [coeff_C, coeff_X]
      exact coeff_C_of_ne_zero (by norm_num : (1 : ℕ) ≠ 0)
    · have hk : P.natDegree < k.succ.succ + d := by omega
      rw [hasseDeriv_coeff, coeff_eq_zero_of_natDegree_lt hk, mul_zero, coeff_add,
        coeff_C, ite_eq_right (by omega), coeff_C_mul, coeff_X, ite_eq_right (by omega), mul_zero, add_zero]
  intro h
  have hz := congrArg (fun q : Polynomial ℤ => q.coeff d) h
  simp only [coeff_sub, coeff_zero] at hz
  rw [coeff_C, ite_eq_right h₀, sub_zero, taylor_coeff, hderiv] at hz
  simp only [eval_add, eval_C, eval_mul, eval_X, add_sub_cancel_left] at hz
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast (Nat.succ_ne_zero d))
    (leadingCoeff_ne_zero.mpr hP)) hr hz

private theorem taylor_difference_natDegree_le (P : Polynomial ℤ) (r c : ℤ) :
    (P.taylor r - P - C c).natDegree ≤ P.natDegree := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact (natDegree_sub_le _ _).trans (max_le (by simp) le_rfl)
  · simp

/-- Every nonzero fixed horizontal displacement has at most `natDegree P` solutions. -/
theorem fixed_shift_roots_card_le (P : Polynomial ℤ) (hd : 2 ≤ P.natDegree)
    {r c : ℤ} (hr : r ≠ 0) (S : Finset ℤ)
    (hS : ∀ v ∈ S, P.eval (v + r) - P.eval v = c) : S.card ≤ P.natDegree := by
  classical
  let Q := P.taylor r - P - C c
  have hQ : Q ≠ 0 := taylor_difference_ne_zero P hd hr
  have hsub : S ⊆ Q.roots.toFinset := by
    intro v hv
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hQ).2
    simp [Q, Polynomial.IsRoot.def, taylor_apply, eval_comp, hS v hv]
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le Q.roots).trans ((card_roots' Q).trans (taylor_difference_natDegree_le P r c)))

/-- The difference of two input values divides the corresponding polynomial difference. -/
theorem gap_dvd_value_difference {P : Polynomial ℤ} {a b : ℕ} {c : ℤ}
    (hab : b ≤ a) (hc : P.eval (a : ℤ) - P.eval (b : ℤ) = c) : a - b ∣ c.natAbs := by
  have h := sub_dvd_eval_sub (a : ℤ) (b : ℤ) P
  rw [hc, ← Int.ofNat_sub hab] at h
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h

private def positiveDifferencePairs (P : Polynomial ℤ) (S : Finset ℕ) (c : ℤ) : Finset (ℕ × ℕ) :=
  (S.product S).filter (fun z => z.2 < z.1 ∧ P.eval (z.1 : ℤ) - P.eval (z.2 : ℤ) = c)

/-- For a prescribed nonzero value difference, count pairs by positive input displacement. -/
theorem positive_difference_pairs_card_le (P : Polynomial ℤ) (hd : 2 ≤ P.natDegree)
    (S : Finset ℕ) {c : ℤ} (hc : c ≠ 0) :
    (positiveDifferencePairs P S c).card ≤ c.natAbs.divisors.card * P.natDegree := by
  classical
  let T := positiveDifferencePairs P S c
  let gap (z : ℕ × ℕ) := z.1 - z.2
  let D := c.natAbs.divisors
  have hD (z : ℕ × ℕ) (hz : z ∈ T) : gap z ∈ D := by
    obtain ⟨_, hlt, he⟩ := Finset.mem_filter.mp hz
    exact Nat.mem_divisors.mpr ⟨gap_dvd_value_difference hlt.le he, by simpa using hc⟩
  have hfiber (r : ℕ) (hr : r ∈ D) : (T.filter (fun z => gap z = r)).card ≤ P.natDegree := by
    let V := T.filter (fun z => gap z = r)
    have hr0 : r ≠ 0 := by
      have h := (Nat.mem_divisors.mp hr).1
      intro h0
      rw [h0, zero_dvd_iff] at h
      exact hc (by simpa using h)
    let W := V.image (fun z => (z.2 : ℤ))
    have hW (b : ℤ) (hb : b ∈ W) : P.eval (b + r) - P.eval b = c := by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨hz, hgap⟩ := Finset.mem_filter.mp hz
      obtain ⟨_, hlt, he⟩ := Finset.mem_filter.mp hz
      have he' : (z.2 : ℤ) + (r : ℤ) = (z.1 : ℤ) := by dsimp [gap] at hgap; omega
      rwa [he']
    have hcard : W.card = V.card := by
      apply Finset.card_image_of_injOn
      intro a ha b hb he
      have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hb
      have hltA := (Finset.mem_filter.mp ha'.1).2.1
      have hltB := (Finset.mem_filter.mp hb'.1).2.1
      have hgapA := ha'.2
      have hgapB := hb'.2
      dsimp [gap] at hgapA hgapB
      change (a.2 : ℤ) = (b.2 : ℤ) at he
      exact Prod.ext (by omega) (by omega)
    have hbound := fixed_shift_roots_card_le P hd (r := (r : ℤ)) (by exact_mod_cast hr0) W hW
    rwa [hcard] at hbound
  change T.card ≤ D.card * P.natDegree
  rw [Finset.card_eq_sum_card_fiberwise hD]
  exact (Finset.sum_le_sum (fun r hr => hfiber r hr)).trans_eq (by simp)

def differencePairs (P : Polynomial ℤ) (S : Finset ℕ) (c : ℤ) : Finset (ℕ × ℕ) :=
  (S.product S).filter (fun z => P.eval (z.1 : ℤ) - P.eval (z.2 : ℤ) = c)

theorem difference_pairs_ne_zero_card_le (P : Polynomial ℤ) (hd : 2 ≤ P.natDegree)
    (S : Finset ℕ) {c : ℤ} (hc : c ≠ 0) :
    (differencePairs P S c).card ≤ 2 * c.natAbs.divisors.card * P.natDegree := by
  classical
  let A := positiveDifferencePairs P S c
  let B := positiveDifferencePairs P S (-c)
  let swap : ℕ × ℕ ↪ ℕ × ℕ := (Equiv.prodComm ℕ ℕ).toEmbedding
  have hsub : differencePairs P S c ⊆ A ∪ B.map swap := by
    intro z hz
    obtain ⟨hS, h⟩ := Finset.mem_filter.mp hz
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hS
    have hne : z.1 ≠ z.2 := by
      intro he
      exact hc (by simpa [he] using h.symm)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · apply Finset.mem_union_right
      refine Finset.mem_map.mpr ⟨z.swap, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt, ?_⟩, by simp [swap]⟩
      change P.eval (z.2 : ℤ) - P.eval (z.1 : ℤ) = -c
      linarith
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hS, hgt, h⟩)
  have hA := positive_difference_pairs_card_le P hd S hc
  have hB := positive_difference_pairs_card_le P hd S (neg_ne_zero.mpr hc)
  rw [Int.natAbs_neg] at hB
  calc
    _ ≤ (A ∪ B.map swap).card := Finset.card_le_card hsub
    _ ≤ A.card + (B.map swap).card := Finset.card_union_le _ _
    _ ≤ _ := by rw [Finset.card_map]; exact (add_le_add hA hB).trans_eq (by ring)

/-- Bound a polynomial value fiber by the roots of `P - C value`. -/
theorem value_fiber_card_le (P : Polynomial ℤ) (hd : 0 < P.natDegree)
    (S : Finset ℕ) (v : ℤ) : (S.filter (fun (a : ℕ) => P.eval (a : ℤ) = v)).card ≤ P.natDegree := by
  classical
  let Q := P - C v
  have hQ : Q ≠ 0 := by
    intro h
    have he := congrArg (fun p : ℤ[X] => p.coeff P.natDegree) h
    dsimp only [Q] at he
    rw [coeff_sub, coeff_natDegree, coeff_C, ite_eq_right hd.ne', sub_zero, coeff_zero] at he
    have hP : P ≠ 0 := by intro z; simp [z] at hd
    exact (leadingCoeff_ne_zero.mpr hP) he
  have hm : Set.MapsTo (fun a : ℕ => (a : ℤ)) (S.filter (fun (a : ℕ) => P.eval (a : ℤ) = v) : Set ℕ)
      (Q.roots.toFinset : Set ℤ) := by
    intro a ha
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hQ).2
    simpa [Q, Polynomial.IsRoot.def, sub_eq_zero] using (Finset.mem_filter.mp ha).2
  have hi : Set.InjOn (fun a : ℕ => (a : ℤ)) (S.filter (fun (a : ℕ) => P.eval (a : ℤ) = v) : Set ℕ) := by
    intro a _ b _ h
    change (a : ℤ) = (b : ℤ) at h
    exact_mod_cast h
  have hN : Q.natDegree ≤ P.natDegree := (natDegree_sub_le _ _).trans (max_le le_rfl (by simp))
  exact (Finset.card_le_card_of_injOn _ hm hi).trans
    ((Multiset.toFinset_card_le Q.roots).trans ((Polynomial.card_roots' Q).trans hN))

/-- The zero difference fiber has a separate linear-in-support estimate. -/
theorem difference_pairs_zero_card_le (P : Polynomial ℤ) (hd : 0 < P.natDegree)
    (S : Finset ℕ) : (differencePairs P S 0).card ≤ S.card * P.natDegree := by
  classical
  let F := differencePairs P S 0
  have hm : Set.MapsTo Prod.fst (F : Set (ℕ × ℕ)) (S : Set ℕ) := by
    intro x hx
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
  have hf (a : ℕ) : (F.filter (fun z => z.1 = a)).card ≤ P.natDegree := by
    let V := F.filter (fun z => z.1 = a)
    let W := S.filter (fun (q : ℕ) => P.eval (q : ℤ) = P.eval (a : ℤ))
    have hmem : Set.MapsTo Prod.snd (V : Set (ℕ × ℕ)) (W : Set ℕ) := by
      intro p hp
      obtain ⟨hp, ha⟩ := Finset.mem_filter.mp hp
      obtain ⟨hs, hz⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hs).2, by
        change P.eval (p.1 : ℤ) - P.eval (p.2 : ℤ) = 0 at hz
        rw [ha] at hz
        exact (sub_eq_zero.mp hz).symm⟩
    have hinj : Set.InjOn Prod.snd (V : Set (ℕ × ℕ)) := by
      intro p hp q hq he
      exact Prod.ext ((Finset.mem_filter.mp hp).2.trans ((Finset.mem_filter.mp hq).2).symm) he
    exact (Finset.card_le_card_of_injOn _ hmem hinj).trans (value_fiber_card_le P hd S _)
  change F.card ≤ _
  rw [Finset.card_eq_sum_card_fiberwise hm]
  exact (Finset.sum_le_sum (fun a _ => hf a)).trans_eq (by simp)

end GoldbachPolynomialCollisions

open Filter
open scoped BigOperators Topology

namespace GoldbachPolynomialCollisions

private theorem exp_domination {u : ℝ} (hu : 1 < u) (a : ℕ) :
    (a : ℝ) + 1 ≤ (1 + 1 / (u - 1)) * u ^ a := by
  have hu0 : 0 < u - 1 := sub_pos.mpr hu
  have hBernoulli := one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ u by linarith) a
  have h1 : 1 ≤ u ^ a := one_le_pow₀ hu.le
  have ha : (a : ℝ) ≤ u ^ a / (u - 1) := by
    apply (le_div_iff₀ hu0).2
    linarith [hBernoulli]
  calc
    _ ≤ u ^ a / (u - 1) + u ^ a := add_le_add ha h1
    _ = _ := by ring

private theorem rpow_pow_comm {p : ℝ} (hp : 0 ≤ p) (a : ℕ) (ε : ℝ) :
    (p ^ ε) ^ a = (p ^ a) ^ ε := by
  rw [← Real.rpow_natCast (p ^ ε) a, ← Real.rpow_mul hp, mul_comm ε (a : ℝ),
    Real.rpow_natCast_mul hp]

/-- For every positive exponent, the divisor count is bounded by a fixed multiple of that power. -/
theorem divisor_card_rpow_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  classical
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2 : ℝ)))
  let u : ℝ := (2 : ℝ) ^ ε
  have hu : 1 < u := Real.one_lt_rpow (by norm_num) hε
  let C : ℝ := 1 + 1 / (u - 1)
  have hC : 1 ≤ C := by dsimp [C]; linarith [one_div_pos.mpr (sub_pos.mpr hu)]
  refine ⟨C ^ M, by positivity, ?_⟩
  intro n hn
  let a (p : ℕ) := n.factorization p
  let w (p : ℕ) : ℝ := if p < M then C else 1
  have hpterm (p : ℕ) (hp : p ∈ n.primeFactors) :
      (a p : ℝ) + 1 ≤ w p * (((p : ℝ) ^ a p) ^ ε) := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp0 : (0 : ℝ) ≤ p := by positivity
    rw [← rpow_pow_comm hp0]
    by_cases hpM : p < M
    · rw [show w p = C by simp [w, hpM]]
      apply (exp_domination hu (a p)).trans
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      apply pow_le_pow_left₀ (by positivity)
      exact Real.rpow_le_rpow (by norm_num) hp2 hε.le
    · rw [show w p = 1 by simp [w, hpM], one_mul]
      have h2 := hM p (le_of_not_gt hpM)
      have hBernoulli := one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ (2 : ℝ) by norm_num) (a p)
      refine (show (a p : ℝ) + 1 ≤ (2 : ℝ) ^ a p by linarith).trans ?_
      exact pow_le_pow_left₀ (by norm_num) h2 _
  have hprod_power : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ a p) ^ ε) = (n : ℝ) ^ ε := by
    rw [Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    congr 1
    exact_mod_cast (show ∏ p ∈ n.primeFactors, p ^ a p = n from Nat.prod_factorization_pow_eq_self hn)
  have hprod_w : (∏ p ∈ n.primeFactors, w p) ≤ C ^ M := by
    let B := n.primeFactors.filter (fun p => p < M)
    have hcard : B.card ≤ M := (Finset.card_le_card (t := Finset.range M)
      (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)).trans_eq (Finset.card_range _)
    have he : ∏ p ∈ n.primeFactors, w p = C ^ B.card := by
      simp [w, B, Finset.prod_ite, Finset.prod_const]
    rw [he]
    exact pow_le_pow_right₀ hC hcard
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((a p : ℝ) + 1) := by
      rw [Nat.card_divisors hn]
      push_cast
      rfl
    _ ≤ ∏ p ∈ n.primeFactors, w p * (((p : ℝ) ^ a p) ^ ε) :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) hpterm
    _ = (∏ p ∈ n.primeFactors, w p) * (n : ℝ) ^ ε := by
      rw [Finset.prod_mul_distrib, hprod_power]
    _ ≤ _ := mul_le_mul_of_nonneg_right hprod_w (by positivity)

end GoldbachPolynomialCollisions

open Polynomial
open scoped BigOperators

namespace GoldbachPolynomialCollisions

private theorem fiber_sum_upper {α β : Type*} [DecidableEq β] (T : Finset α)
    (S : Finset β) (f : α → β) (g : β → ℤ) (C D : ℝ) (hC : 0 ≤ C) (_hD : 0 ≤ D)
    (hmap : Set.MapsTo f (T : Set α) (S : Set β))
    (hnonzero : ∀ x ∈ S, g x ≠ 0 → ((T.filter (fun t => f t = x)).card : ℝ) ≤ C)
    (hzero : ∀ x ∈ S, g x = 0 → ((T.filter (fun t => f t = x)).card : ℝ) ≤ D) :
    (T.card : ℝ) ≤ (S.card : ℝ) * C + ((S.filter (fun x => g x = 0)).card : ℝ) * D := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise hmap, Nat.cast_sum]
  calc
    _ ≤ ∑ x ∈ S, (C + if g x = 0 then D else 0) := by
      apply Finset.sum_le_sum
      intro x hx
      by_cases hz : g x = 0
      · simpa only [ite_eq_left hz] using (hzero x hx hz).trans (le_add_of_nonneg_left hC)
      · simpa only [ite_eq_right hz, add_zero] using hnonzero x hx hz
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_filter]; simp [nsmul_eq_mul]

def pairEqualDiff (P : Polynomial ℤ) (S : Finset ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((S.product S).product (S.product S)).filter (fun t =>
    P.eval (t.2.1 : ℤ) - P.eval (t.2.2 : ℤ) = P.eval (t.1.1 : ℤ) - P.eval (t.1.2 : ℤ))

private theorem relation_card_upper {β : Type*} [DecidableEq β] (P : Polynomial ℤ)
    (S : Finset ℕ) (B : Finset β) (g : β → ℤ) (D C : ℝ) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hnonzero : ∀ b ∈ B, g b ≠ 0 → ((differencePairs P S (g b)).card : ℝ) ≤ C)
    (hzero : ((differencePairs P S 0).card : ℝ) ≤ D) :
    (((B.product (S.product S)).filter (fun z =>
      P.eval (z.2.1 : ℤ) - P.eval (z.2.2 : ℤ) = g z.1)).card : ℝ) ≤
      (B.card : ℝ) * C + ((B.filter (fun b => g b = 0)).card : ℝ) * D := by
  classical
  let T := (B.product (S.product S)).filter (fun z =>
    P.eval (z.2.1 : ℤ) - P.eval (z.2.2 : ℤ) = g z.1)
  have hproj : Set.MapsTo Prod.fst (T : Set (β × (ℕ × ℕ))) (B : Set β) := by
    intro z hz
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
  have hrow (b : β) : ((T.filter (fun z => z.1 = b)).card : ℝ) ≤ (differencePairs P S (g b)).card := by
    have hm : Set.MapsTo Prod.snd ((T.filter (fun z => z.1 = b)) : Set (β × (ℕ × ℕ)))
        ((differencePairs P S (g b)) : Set (ℕ × ℕ)) := by
      intro z hz
      obtain ⟨hz, hfst⟩ := Finset.mem_filter.mp hz
      obtain ⟨hprod, he⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hprod).2, ?_⟩
      change P.eval (z.2.1 : ℤ) - P.eval (z.2.2 : ℤ) = g z.1 at he
      rwa [hfst] at he
    have hi : Set.InjOn Prod.snd ((T.filter (fun z => z.1 = b)) : Set (β × (ℕ × ℕ))) := by
      intro x hx y hy he
      exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) he
    exact_mod_cast (Finset.card_le_card_of_injOn _ hm hi)
  exact fiber_sum_upper T B Prod.fst g C D hC hD hproj
    (fun b hb hne => (hrow b).trans (hnonzero b hb hne))
    (fun b _ he => (hrow b).trans (by rw [he]; exact hzero))

theorem pair_equal_diff_card_le (P : Polynomial ℤ) (S : Finset ℕ) (d : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hzero : (differencePairs P S 0).card ≤ S.card * d)
    (hpair : ∀ a ∈ S, ∀ b ∈ S, P.eval (a : ℤ) - P.eval (b : ℤ) ≠ 0 →
      ((differencePairs P S (P.eval (a : ℤ) - P.eval (b : ℤ))).card : ℝ) ≤ C) :
    ((pairEqualDiff P S).card : ℝ) ≤ (C + (d : ℝ) ^ 2) * (S.card : ℝ) ^ 2 := by
  classical
  let B := S.product S
  let g (z : ℕ × ℕ) := P.eval (z.1 : ℤ) - P.eval (z.2 : ℤ)
  have D_nonneg : 0 ≤ (S.card : ℝ) * d := by positivity
  have hzero' : ((differencePairs P S 0).card : ℝ) ≤ (S.card : ℝ) * d := by exact_mod_cast hzero
  have hmain := relation_card_upper P S B g ((S.card : ℝ) * d) C D_nonneg hC (by
    intro z hz hne
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hz
    exact hpair z.1 h1 z.2 h2 hne) hzero'
  change ((pairEqualDiff P S).card : ℝ) ≤ _
  calc
    _ ≤ (B.card : ℝ) * C + ((differencePairs P S 0).card : ℝ) * ((S.card : ℝ) * d) := hmain
    _ ≤ (B.card : ℝ) * C + ((S.card : ℝ) * d) * ((S.card : ℝ) * d) := by gcongr
    _ = _ := by simp [B, Finset.card_product]; ring

def coefficientBound (P : Polynomial ℤ) : ℝ :=
  1 + ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖

private theorem coefficientBound_pos (P : Polynomial ℤ) : 0 < coefficientBound P := by
  unfold coefficientBound
  positivity

private theorem norm_eval_le_coeff_bound (P : Polynomial ℤ) {a M : ℕ} (hM : 1 ≤ M)
    (ha : a ≤ M) : ‖P.eval (a : ℤ)‖ ≤ coefficientBound P * (M : ℝ) ^ P.natDegree := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rw [Polynomial.eval_eq_sum_range]
  calc
    _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i * (a : ℤ) ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * (M : ℝ) ^ P.natDegree := by
      apply Finset.sum_le_sum
      intro i hi
      simp only [Int.norm_eq_abs, Int.cast_mul, Int.cast_pow, abs_mul, abs_pow, Int.cast_natCast,
        abs_of_nonneg (show (0 : ℝ) ≤ (a : ℝ) from Nat.cast_nonneg a)]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have hs : i ≤ P.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact (pow_le_pow_left₀ (Nat.cast_nonneg a) (by exact_mod_cast ha) _).trans
        (pow_le_pow_right₀ hMr hs)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (by dsimp [coefficientBound]; linarith) (by positivity)

private theorem int_norm_twice (z : ℤ) : ‖2 * z‖ = 2 * ‖z‖ := by
  simp [Int.norm_eq_abs]

private theorem natAbs_cast_eq_norm (z : ℤ) : (z.natAbs : ℝ) = ‖z‖ := by
  simpa using congrArg NNReal.toReal (NNReal.natCast_natAbs z)

/-- A polynomial difference with polynomially bounded magnitude has a subpower many pairs. -/
theorem uniformly_bounded_difference_pairs (P : Polynomial ℤ) (hd : 2 ≤ P.natDegree)
    {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 1 ≤ M → ∀ (S : Finset ℕ) (c : ℤ),
      c ≠ 0 → ‖c‖ ≤ 4 * coefficientBound P * (M : ℝ) ^ P.natDegree →
      ((differencePairs P S c).card : ℝ) ≤ C * (M : ℝ) ^ ε := by
  let d := P.natDegree
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by dsimp [d]; omega)
  let e := ε / (d : ℝ)
  have he : 0 < e := div_pos hε hd'
  obtain ⟨D, hD, hτ⟩ := divisor_card_rpow_bound he
  let K := 4 * coefficientBound P
  have hK : 0 < K := mul_pos (by norm_num) (coefficientBound_pos P)
  let C := 2 * (d : ℝ) * D * K ^ e
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro M hM S c hc hval
  have hcard : ((differencePairs P S c).card : ℝ) ≤ 2 * (c.natAbs.divisors.card : ℝ) * d :=
    by exact_mod_cast difference_pairs_ne_zero_card_le P hd S hc
  have hsize : (c.natAbs : ℝ) ≤ K * (M : ℝ) ^ d := by rw [natAbs_cast_eq_norm]; exact hval
  have hpow : ((M : ℝ) ^ d) ^ e = (M : ℝ) ^ ε := by
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg M), show (d : ℝ) * e = ε by dsimp [e]; field_simp]
  calc
    _ ≤ 2 * (c.natAbs.divisors.card : ℝ) * d := hcard
    _ ≤ 2 * (D * (c.natAbs : ℝ) ^ e) * d := by
      gcongr
      exact hτ c.natAbs (by simpa using hc)
    _ ≤ 2 * (D * (K * (M : ℝ) ^ d) ^ e) * d := by
      gcongr
    _ = _ := by rw [Real.mul_rpow hK.le (by positivity), hpow]; dsimp [C]; ring


end GoldbachPolynomialCollisions

namespace GoldbachCubicAffinePairs

def linearSum (x : ℕ × ℕ) : ℤ := (x.1 : ℤ) + x.2

def valueSum (P : Polynomial ℤ) (x : ℕ × ℕ) : ℤ :=
  P.eval (x.1 : ℤ) + P.eval (x.2 : ℤ)

def defect (P : Polynomial ℤ) (z : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ :=
  valueSum P z.1 - valueSum P z.2

def affinePairs (P : Polynomial ℤ) (A : Finset ℕ) (v : ℤ) :
    Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((A.product A).product (A.product A)).filter (fun z =>
    linearSum z.1 = linearSum z.2 ∧ defect P z = v)

private theorem cubic_eval (P : Polynomial ℤ) (hP : P.natDegree = 3) (x : ℤ) :
    P.eval x = P.coeff 3 * x ^ 3 + P.coeff 2 * x ^ 2 + P.coeff 1 * x + P.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range' (n := 4) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
  ring

private theorem coefficient_nonzero (P : Polynomial ℤ) (hP : P.natDegree = 3) :
    P.coeff 3 ≠ 0 := by
  rw [← hP, ← Polynomial.leadingCoeff]
  exact Polynomial.leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hP)

private def firstGap (z : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ := (z.1.1 : ℤ) - z.2.1

private def secondGap (z : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ := (z.1.2 : ℤ) - z.2.1

private def linearFactor (P : Polynomial ℤ) (z : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ :=
  3 * P.coeff 3 * linearSum z.1 + 2 * P.coeff 2

private theorem affine_identity (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (z : (ℕ × ℕ) × (ℕ × ℕ)) (he : linearSum z.1 = linearSum z.2) :
    firstGap z * secondGap z * linearFactor P z = -defect P z := by
  have hz : (z.2.2 : ℤ) = (z.1.1 : ℤ) + z.1.2 - z.2.1 := by
    unfold linearSum at he
    omega
  simp only [firstGap, secondGap, linearFactor, defect, valueSum, linearSum, cubic_eval P hP]
  rw [hz]
  ring

private def signedDivisors (n : ℕ) : Finset ℤ :=
  (n.divisors.image (fun k : ℕ => (k : ℤ))) ∪ (n.divisors.image (fun k : ℕ => -(k : ℤ)))

private theorem mem_signedDivisors {k n : ℤ} (h : k ∣ n) (hn : n ≠ 0) :
    k ∈ signedDivisors n.natAbs := by
  have hh := Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr h, Int.natAbs_ne_zero.mpr hn⟩
  by_cases hk : 0 ≤ k
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨_, hh, by rw [Int.natCast_natAbs, abs_of_nonneg hk]⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨_, hh, by rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge hk), neg_neg]⟩)

private theorem card_signedDivisors (n : ℕ) :
    (signedDivisors n).card ≤ 2 * n.divisors.card :=
  (Finset.card_union_le _ _).trans ((add_le_add Finset.card_image_le Finset.card_image_le).trans_eq
    (two_mul _).symm)

theorem affinePairs_ne_zero_card (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (A : Finset ℕ) {v : ℤ} (hv : v ≠ 0) :
    (affinePairs P A v).card ≤ (2 * v.natAbs.divisors.card) ^ 2 := by
  classical
  let lift (z : (ℕ × ℕ) × (ℕ × ℕ)) := (firstGap z, secondGap z)
  let V := signedDivisors (-v).natAbs
  have hm : Set.MapsTo lift (affinePairs P A v : Set ((ℕ × ℕ) × (ℕ × ℕ)))
      (V.product V : Set (ℤ × ℤ)) := by
    intro z hz
    obtain ⟨_, hz₁, hz₂⟩ := Finset.mem_filter.mp hz
    have hi := (affine_identity P hP z hz₁).trans (congrArg Neg.neg hz₂)
    refine Finset.mem_product.mpr ⟨mem_signedDivisors ?_ (neg_ne_zero.mpr hv),
      mem_signedDivisors ?_ (neg_ne_zero.mpr hv)⟩
    · exact ⟨secondGap z * linearFactor P z, by rw [← hi, mul_assoc]⟩
    · exact ⟨firstGap z * linearFactor P z, by rw [← hi]; ring⟩
  have hi : Set.InjOn lift (affinePairs P A v : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
    intro x hx y hy e
    obtain ⟨_, hx₁, hx₂⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, hy₁, hy₂⟩ := Finset.mem_filter.mp hy
    have ex := (affine_identity P hP x hx₁).trans (congrArg Neg.neg hx₂)
    have ey := (affine_identity P hP y hy₁).trans (congrArg Neg.neg hy₂)
    have e₁ : firstGap x = firstGap y := congrArg (fun z : ℤ × ℤ => z.1) e
    have e₂ : secondGap x = secondGap y := congrArg (fun z : ℤ × ℤ => z.2) e
    have hnonzero : firstGap y * secondGap y ≠ 0 := by
      intro hz
      exact hv (by simpa [hz] using ey.symm)
    rw [e₁, e₂, ← ey] at ex
    have es := mul_left_cancel₀ hnonzero ex
    have hl : linearSum x.1 = linearSum y.1 := by
      unfold linearFactor at es
      exact mul_left_cancel₀ (mul_ne_zero (by decide) (coefficient_nonzero P hP))
        (add_right_cancel es)
    unfold firstGap at e₁
    unfold secondGap at e₂
    unfold linearSum at hl hx₁ hy₁
    exact Prod.ext (Prod.ext (by omega) (by omega)) (Prod.ext (by omega) (by omega))
  calc
    _ ≤ (V.product V).card := Finset.card_le_card_of_injOn lift hm hi
    _ = V.card ^ 2 := (Finset.card_product _ _).trans (pow_two _).symm
    _ ≤ _ := by
      apply Nat.pow_le_pow_left _
      simpa [V] using card_signedDivisors (-v).natAbs

theorem affinePairs_zero_card (P : Polynomial ℤ) (hP : P.natDegree = 3) (A : Finset ℕ) :
    (affinePairs P A 0).card ≤ 3 * A.card ^ 2 := by
  classical
  let T := affinePairs P A 0
  let H₁ := T.filter (fun z => firstGap z = 0)
  let H₂ := T.filter (fun z => secondGap z = 0)
  let H₃ := T.filter (fun z => linearFactor P z = 0)
  have hu : T ⊆ (H₁ ∪ H₂) ∪ H₃ := by
    intro z hz
    obtain ⟨_, hz₁, hz₂⟩ := Finset.mem_filter.mp hz
    have he := (affine_identity P hP z hz₁).trans (congrArg Neg.neg hz₂)
    rw [neg_zero, mul_eq_zero, mul_eq_zero] at he
    rcases he with (h₁ | h₂) | h₃
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, h₁⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, h₂⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, h₃⟩)
  have hbound {Q : Finset ((ℕ × ℕ) × (ℕ × ℕ))} (hsub : Q ⊆ T)
      (map : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ × ℕ)
      (hmap : ∀ z ∈ T, map z ∈ A.product A) (hinj : Set.InjOn map (Q : Set _)) :
      Q.card ≤ A.card ^ 2 :=
    (Finset.card_le_card_of_injOn map (fun z hz => hmap z (hsub hz)) hinj).trans_eq
      ((Finset.card_product _ _).trans (pow_two _).symm)
  have hf₁ : H₁.card ≤ A.card ^ 2 := by
    refine hbound (Q := H₁) (fun _ hz => (Finset.mem_filter.mp hz).1) Prod.fst ?_ ?_
    · intro z hz
      change z ∈ affinePairs P A 0 at hz
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
    · intro x hx y hy e
      obtain ⟨hx, hx₁⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy, hy₁⟩ := Finset.mem_filter.mp hy
      have sx := (Finset.mem_filter.mp hx).2.1
      have sy := (Finset.mem_filter.mp hy).2.1
      have e₁ : x.1.1 = y.1.1 := congrArg Prod.fst e
      have e₂ : x.1.2 = y.1.2 := congrArg Prod.snd e
      unfold firstGap at hx₁ hy₁
      unfold linearSum at sx sy
      exact Prod.ext e (Prod.ext (by omega) (by omega))
  have hf₂ : H₂.card ≤ A.card ^ 2 := by
    refine hbound (Q := H₂) (fun _ hz => (Finset.mem_filter.mp hz).1) Prod.fst ?_ ?_
    · intro z hz
      change z ∈ affinePairs P A 0 at hz
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
    · intro x hx y hy e
      obtain ⟨hx, hx₁⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy, hy₁⟩ := Finset.mem_filter.mp hy
      have sx := (Finset.mem_filter.mp hx).2.1
      have sy := (Finset.mem_filter.mp hy).2.1
      have e₁ : x.1.1 = y.1.1 := congrArg Prod.fst e
      have e₂ : x.1.2 = y.1.2 := congrArg Prod.snd e
      unfold secondGap at hx₁ hy₁
      unfold linearSum at sx sy
      exact Prod.ext e (Prod.ext (by omega) (by omega))
  have hf₃ : H₃.card ≤ A.card ^ 2 := by
    refine hbound (Q := H₃) (fun _ hz => (Finset.mem_filter.mp hz).1)
      (fun z => (z.1.1, z.2.1)) ?_ ?_
    · intro z hz
      change z ∈ affinePairs P A 0 at hz
      obtain ⟨hz₁, hz₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
      exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp hz₁).1, (Finset.mem_product.mp hz₂).1⟩
    · intro x hx y hy e
      change (x.1.1, x.2.1) = (y.1.1, y.2.1) at e
      obtain ⟨hx, hx₁⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy, hy₁⟩ := Finset.mem_filter.mp hy
      have sx := (Finset.mem_filter.mp hx).2.1
      have sy := (Finset.mem_filter.mp hy).2.1
      have h := hx₁.trans hy₁.symm
      unfold linearFactor at h
      have hs := mul_left_cancel₀ (mul_ne_zero (by decide) (coefficient_nonzero P hP))
        (add_right_cancel h)
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      unfold linearSum at sx sy hs
      exact Prod.ext (Prod.ext e₁ (by omega)) (Prod.ext e₂ (by omega))
  have hcount := (Finset.card_le_card hu).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  change T.card ≤ _
  omega

end GoldbachCubicAffinePairs

namespace GoldbachCubicNearDisplacement

open GoldbachPolynomialCollisions

private def monotonicityThreshold (P : Polynomial ℤ) : ℕ :=
  (P.coeff 3 * P.coeff 2).natAbs + (P.coeff 3 * P.coeff 1).natAbs + 1

private theorem orientedFactor_pos (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (x y : ℤ) (hx : (monotonicityThreshold P : ℤ) ≤ x)
    (hy : (monotonicityThreshold P : ℤ) ≤ y) :
    0 < P.coeff 3 ^ 2 * (x ^ 2 + x * y + y ^ 2) +
      (P.coeff 3 * P.coeff 2) * (x + y) + P.coeff 3 * P.coeff 1 := by
  let a := P.coeff 3
  let b := P.coeff 2
  let c := P.coeff 1
  let N : ℤ := monotonicityThreshold P
  have hN : N = |a * b| + |a * c| + 1 := by
    simp only [N, monotonicityThreshold, Nat.cast_add, Int.natCast_natAbs, Nat.cast_one, a, b, c]
  change N ≤ x at hx
  change N ≤ y at hy
  have hNx : 1 ≤ x := by linarith [abs_nonneg (a*b), abs_nonneg (a*c)]
  have hNy : 1 ≤ y := by linarith [abs_nonneg (a*b), abs_nonneg (a*c)]
  have hsq : 1 ≤ a ^ 2 := by
    have hp : 0 < a ^ 2 := sq_pos_of_ne_zero (GoldbachCubicAffinePairs.coefficient_nonzero P hP)
    omega
  have hmain : N * (x+y) ≤ x^2 + x*y + y^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x by omega),
      mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ y by omega),
      mul_nonneg (show 0 ≤ x by omega) (show 0 ≤ y by omega)]
  have hsq' : x^2 + x*y + y^2 ≤ a^2 * (x^2 + x*y + y^2) := by
    have hpos : 0 ≤ x^2 + x*y + y^2 := by positivity [show 0 ≤ x by omega, show 0 ≤ y by omega]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hsq hpos
  have hb : -|a*b| * (x+y) ≤ (a*b) * (x+y) :=
    mul_le_mul_of_nonneg_right (neg_abs_le _) (by omega)
  have hc : -|a*c| ≤ a*c := neg_abs_le _
  have hn : 0 ≤ |a*c| * (x+y-1) := mul_nonneg (abs_nonneg _) (by omega)
  rw [hN] at hmain
  change 0 < a^2 * (x^2+x*y+y^2) + (a*b)*(x+y) + a*c
  nlinarith only [hNx, hNy, hmain, hsq', hb, hc, hn]

private theorem orientedDifference (P : Polynomial ℤ) (hP : P.natDegree = 3) (u v : ℤ) :
    P.coeff 3 * (P.eval u - P.eval v) =
      (u-v) * (P.coeff 3 ^ 2 * (u ^ 2 + u * v + v ^ 2) +
        (P.coeff 3 * P.coeff 2) * (u + v) + P.coeff 3 * P.coeff 1) := by
  simp only [GoldbachCubicAffinePairs.cubic_eval P hP]
  ring

private theorem valueDifference_add_dvd (P : Polynomial ℤ) (x d : ℤ) :
    d ∣ P.eval (x+d) - P.eval x := by
  simpa only [add_sub_cancel_left] using Polynomial.sub_dvd_eval_sub (x+d) x P

private theorem near_gap_numerator (P : Polynomial ℤ)
    (x y d k ℓ : ℤ) (he : P.eval (x+d) - P.eval x + (P.eval (y+d+k) - P.eval y) = ℓ) :
    d ∣ ℓ - (P.eval (y+k) - P.eval y) := by
  convert dvd_add (valueDifference_add_dvd P x d) (valueDifference_add_dvd P (y+k) d) using 1
  have harg : y+d+k = y+k+d := by ring
  rw [harg] at he
  omega

/-- An exceptional vanishing numerator forces a small coordinate in the selected pairs. -/
private theorem near_gap_exception (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (x y d k : ℤ) (hd : d ≠ 0)
    (he : P.eval (x+d) - P.eval x + (P.eval (y+d+k) - P.eval (y+k)) = 0) :
    let N : ℤ := monotonicityThreshold P
    x < N + |k| ∨ x+d < N + |k| ∨ y < N + |k| ∨ y+d+k < N + |k| := by
  dsimp only
  by_contra! hn
  obtain ⟨hx, hxd, hy, hyd⟩ := hn
  have hk : -|k| ≤ k := neg_abs_le _
  have hk' : 0 ≤ |k| := abs_nonneg _
  have hx₁ := orientedFactor_pos P hP (x+d) x (by omega) (by omega)
  have hy₁ := orientedFactor_pos P hP (y+d+k) (y+k) (by omega) (by omega)
  have hz := congrArg (fun t : ℤ => P.coeff 3 * t) he
  rw [mul_add, mul_zero, orientedDifference P hP, orientedDifference P hP] at hz
  rw [show x+d-x = d by ring, show y+d+k-(y+k) = d by ring, ← mul_add] at hz
  exact (ne_of_gt (add_pos hx₁ hy₁)) ((mul_eq_zero.mp hz).resolve_left hd)

private def nearPairs (P : Polynomial ℤ) (A : Finset ℕ) (y k l : ℤ) : Finset (ℕ × ℕ) :=
  (A.product A).filter (fun z => (z.1 : ℤ) ≠ z.2 ∧
    P.eval (z.1 : ℤ) - P.eval (z.2 : ℤ) +
      (P.eval (y + ((z.1 : ℤ) - z.2) + k) - P.eval y) = l)

private theorem nearPairs_card_nonzero (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (A : Finset ℕ) (y k l : ℤ) (hn : l - (P.eval (y+k) - P.eval y) ≠ 0) :
    (nearPairs P A y k l).card ≤ 6 * (l - (P.eval (y+k) - P.eval y)).natAbs.divisors.card := by
  classical
  let S := nearPairs P A y k l
  let n := l - (P.eval (y+k) - P.eval y)
  let V := GoldbachCubicAffinePairs.signedDivisors n.natAbs
  let shift (z : ℕ × ℕ) := (z.1 : ℤ) - z.2
  have hm : Set.MapsTo shift (S : Set (ℕ × ℕ)) (V : Set ℤ) := by
    intro z hz
    have he := (Finset.mem_filter.mp hz).2.2
    have hpoint : (z.2 : ℤ) + shift z = z.1 := by dsimp only [shift]; ring
    have h := near_gap_numerator P (z.2 : ℤ) y (shift z) k l (by rwa [hpoint])
    exact GoldbachCubicAffinePairs.mem_signedDivisors h hn
  have hRow (d : ℤ) : (S.filter (fun z => shift z = d)).card ≤ 3 := by
    let T := S.filter (fun z => shift z = d)
    let roots := T.image (fun z => (z.2 : ℤ))
    by_cases hd : d = 0
    · have hempty : T = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨hz, hs⟩ := Finset.mem_filter.mp hz
        exact (Finset.mem_filter.mp hz).2.1 (by dsimp only [shift] at hs; omega)
      change T.card ≤ 3
      rw [hempty]
      decide
    · have hCard : T.card ≤ roots.card := by
        apply Finset.card_le_card_of_injOn (fun z : ℕ × ℕ => (z.2 : ℤ))
        · intro z hz
          exact Finset.mem_image.mpr ⟨z,hz,rfl⟩
        · intro z hz w hw e
          have hz' := (Finset.mem_filter.mp hz).2
          have hw' := (Finset.mem_filter.mp hw).2
          unfold shift at hz' hw'
          change (z.2 : ℤ) = (w.2 : ℤ) at e
          exact Prod.ext (by omega) (by omega)
      apply hCard.trans
      rw [← hP]
      apply fixed_shift_roots_card_le P (by omega) hd roots
        (c := l - (P.eval (y+d+k) - P.eval y))
      intro x hx
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hz, hzd⟩ := Finset.mem_filter.mp hz
      have hh := (Finset.mem_filter.mp hz).2.2
      rw [show (z.1 : ℤ) - z.2 = d from hzd] at hh
      rw [show (z.2 : ℤ) + d = z.1 by dsimp only [shift] at hzd; omega]
      omega
  change S.card ≤ _
  rw [Finset.card_eq_sum_card_fiberwise hm]
  calc
    _ ≤ V.card * 3 := (Finset.sum_le_card_nsmul _ _ _ (fun d _ => hRow d)).trans_eq (nsmul_eq_mul _ _)
    _ ≤ (2 * n.natAbs.divisors.card) * 3 :=
      Nat.mul_le_mul_right 3 (GoldbachCubicAffinePairs.card_signedDivisors n.natAbs)
    _ = _ := by unfold n; ring

private abbrev Quad := Fin 4 → ℕ
private abbrev QuadPair := Quad × Quad

private def quadSum (P : Polynomial ℤ) (z : Quad) : ℤ := ∑ i, P.eval (z i : ℤ)

private def noValueMatch (P : Polynomial ℤ) (z : QuadPair) : Prop :=
  ∀ i j : Fin 4, P.eval (z.1 i : ℤ) ≠ P.eval (z.2 j : ℤ)

private noncomputable def unsplit (P : Polynomial ℤ) (A : Finset ℕ) : Finset QuadPair := by
  classical
  let B := Fintype.piFinset (fun _ : Fin 4 => A)
  exact (B.product B).filter (fun z => quadSum P z.1 = quadSum P z.2 ∧ noValueMatch P z)

private theorem uniform_row_bound {α β : Type*} [DecidableEq β]
    (T : Finset α) (B : Finset β) (proj : α → β) (C : ℝ)
    (hproj : Set.MapsTo proj (T : Set α) (B : Set β))
    (hRow : ∀ b ∈ B, ((T.filter (fun z => proj z = b)).card : ℝ) ≤ C) :
    (T.card : ℝ) ≤ (B.card : ℝ) * C := by
  rw [Finset.card_eq_sum_card_fiberwise hproj, Nat.cast_sum, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ hRow

private theorem lowAtZero_count (P : Polynomial ℤ) (hP : P.natDegree = 3) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M, ∀ S ⊆ A,
      (((unsplit P A).filter (fun z => z.1 0 ∈ S)).card : ℝ) ≤
        C * (M : ℝ) ^ δ * (S.card : ℝ) * (A.card : ℝ) ^ 5 := by
  classical
  obtain ⟨K,hK,hUnif⟩ := uniformly_bounded_difference_pairs P (by omega) hδ
  refine ⟨K * (2 : ℝ) ^ δ, by positivity, ?_⟩
  intro M hM A hA S hS
  let T := (unsplit P A).filter (fun z => z.1 0 ∈ S)
  let B := S.product (Fintype.piFinset (fun _ : Fin 5 => A))
  let proj (z : QuadPair) := (z.1 0, ![z.1 1,z.1 2,z.2 0,z.2 1,z.2 2])
  let f (x : ℕ) := P.eval (x : ℤ)
  let residual (b : ℕ × (Fin 5 → ℕ)) :=
    (f (b.2 2) + f (b.2 3) + f (b.2 4)) - (f b.1 + f (b.2 0) + f (b.2 1))
  have hm : Set.MapsTo proj (T : Set QuadPair) (B : Set (ℕ × (Fin 5 → ℕ))) := by
    intro z hz
    obtain ⟨hz, hlow⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz, _⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_product.mp hz
    have ha := Fintype.mem_piFinset.mp hz₁
    have hb := Fintype.mem_piFinset.mp hz₂
    exact Finset.mem_product.mpr ⟨hlow, Fintype.mem_piFinset.mpr (by
      intro i; fin_cases i <;> first | exact ha _ | exact hb _)⟩
  let V := coefficientBound P * (M : ℝ) ^ P.natDegree
  have hV : 0 ≤ V := by dsimp [V]; positivity [coefficientBound_pos P]
  have hEval (a : ℕ) (ha : a ∈ A) : ‖f a‖ ≤ V :=
    norm_eval_le_coeff_bound P (by omega) (Finset.mem_Icc.mp (hA ha)).2
  have hRes (b : ℕ × (Fin 5 → ℕ)) (hb : b ∈ B) : ‖residual b‖ ≤ 6 * V := by
    obtain ⟨hb₁,hb₂⟩ := Finset.mem_product.mp hb
    have hb' := Fintype.mem_piFinset.mp hb₂
    have h₁ := (norm_add_le (f (b.2 2) + f (b.2 3)) (f (b.2 4))).trans
      (add_le_add (norm_add_le (f (b.2 2)) (f (b.2 3))) (le_refl ‖f (b.2 4)‖))
    have h₂ := (norm_add_le (f b.1 + f (b.2 0)) (f (b.2 1))).trans
      (add_le_add (norm_add_le (f b.1) (f (b.2 0))) (le_refl ‖f (b.2 1)‖))
    have htotal := (norm_sub_le (f (b.2 2) + f (b.2 3) + f (b.2 4))
      (f b.1 + f (b.2 0) + f (b.2 1))).trans (add_le_add h₁ h₂)
    change ‖f (b.2 2) + f (b.2 3) + f (b.2 4) - (f b.1 + f (b.2 0) + f (b.2 1))‖ ≤ _
    linarith only [htotal, hEval _ (hS hb₁), hEval _ (hb' 0), hEval _ (hb' 1),
      hEval _ (hb' 2), hEval _ (hb' 3), hEval _ (hb' 4)]
  let E := K * ((2 * M : ℕ) : ℝ) ^ δ
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hRow (b : ℕ × (Fin 5 → ℕ)) (hb : b ∈ B) :
      (((T.filter (fun z => proj z = b)).card : ℝ)) ≤ E := by
    let row := T.filter (fun z => proj z = b)
    have hData (z : QuadPair) (hz : z ∈ row) : f (z.1 3) - f (z.2 3) = residual b ∧
        noValueMatch P z ∧ z.1 3 ∈ A ∧ z.2 3 ∈ A := by
      obtain ⟨hz,hproj⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz,_⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz,he,hno⟩ := Finset.mem_filter.mp hz
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hz
      refine ⟨?_, hno, Fintype.mem_piFinset.mp ha _, Fintype.mem_piFinset.mp hb _⟩
      rw [← hproj]
      simp only [quadSum, Fin.sum_univ_four] at he
      change f (z.1 3) - f (z.2 3) = (f (z.2 0) + f (z.2 1) + f (z.2 2)) -
        (f (z.1 0) + f (z.1 1) + f (z.1 2))
      dsimp only [f]
      omega
    by_cases hNe : residual b = 0
    · have hEmpty : row = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨hh,hno,_,_⟩ := hData z hz
        exact hno 3 3 (sub_eq_zero.mp (hh.trans hNe))
      rw [show T.filter (fun z => proj z = b) = row by rfl, hEmpty, Finset.card_empty, Nat.cast_zero]
      exact hE
    · have hSize : ‖residual b‖ ≤ 4 * coefficientBound P * ((2 * M : ℕ) : ℝ) ^ P.natDegree := by
        have h := hRes b hb
        dsimp only [V] at h hV
        rw [hP] at h hV ⊢
        push_cast
        nlinarith only [h,hV]
      have hp := hUnif (2*M) (by omega) A _ hNe hSize
      have hle : row.card ≤ (differencePairs P A (residual b)).card := by
        apply Finset.card_le_card_of_injOn (fun z => (z.1 3,z.2 3))
        · intro z hz
          obtain ⟨hDiff,_,hz₁,hz₂⟩ := hData z hz
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz₁,hz₂⟩,hDiff⟩
        · intro z hz w hw e
          have ep := (Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hw).2.symm
          have ec := congrArg (fun b : ℕ × (Fin 5 → ℕ) => b.1) ep
          have es := congrArg (fun b : ℕ × (Fin 5 → ℕ) => b.2) ep
          change (z.1 3,z.2 3) = (w.1 3,w.2 3) at e
          obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
          apply Prod.ext <;> funext i <;> fin_cases i
          · exact ec
          · exact congrFun es 0
          · exact congrFun es 1
          · exact e₁
          · exact congrFun es 2
          · exact congrFun es 3
          · exact congrFun es 4
          · exact e₂
      exact (by exact_mod_cast hle : (row.card : ℝ) ≤ (differencePairs P A (residual b)).card).trans hp
  have hCard := uniform_row_bound T B proj E hm hRow
  have hB : B.card = S.card * A.card ^ 5 := by
    calc
      _ = S.card * (Fintype.piFinset (fun _ : Fin 5 => A)).card := Finset.card_product _ _
      _ = _ := by simp
  change (T.card : ℝ) ≤ _
  rw [hB] at hCard
  refine hCard.trans (le_of_eq ?_)
  push_cast
  dsimp only [E]
  push_cast
  rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg M)]
  ring

private theorem union_card_le_of_bound {ι α : Type*} [Fintype ι] [DecidableEq α]
    (F : ι → Finset α) (H : ℝ) (h : ∀ i : ι, ((F i).card : ℝ) ≤ H) :
    ((Finset.univ.biUnion F).card : ℝ) ≤ (Fintype.card ι : ℝ) * H := by
  calc
    _ ≤ ∑ i : ι, ((F i).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ _ := by
      rw [← nsmul_eq_mul, ← Finset.card_univ]
      exact Finset.sum_le_card_nsmul _ _ _ (fun i _ => h i)

private def permute (π σ : Equiv.Perm (Fin 4)) (z : QuadPair) : QuadPair :=
  (z.1 ∘ π, z.2 ∘ σ)

private theorem permute_injective (π σ : Equiv.Perm (Fin 4)) : Function.Injective (permute π σ) := by
  intro x y e
  have e₁ := congrArg Prod.fst e
  have e₂ := congrArg Prod.snd e
  apply Prod.ext
  · funext i
    have h := congrFun e₁ (π.symm i)
    simpa [permute] using h
  · funext i
    have h := congrFun e₂ (σ.symm i)
    simpa [permute] using h

private theorem permute_mem (P : Polynomial ℤ) (A : Finset ℕ) (π σ : Equiv.Perm (Fin 4))
    {z : QuadPair} (hz : z ∈ unsplit P A) : permute π σ z ∈ unsplit P A := by
  classical
  obtain ⟨hz,hS,hN⟩ := Finset.mem_filter.mp hz
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hz
  have h₁' := Fintype.mem_piFinset.mp h₁
  have h₂' := Fintype.mem_piFinset.mp h₂
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Fintype.mem_piFinset.mpr (fun i => h₁' (π i)), Fintype.mem_piFinset.mpr (fun i => h₂' (σ i))⟩,
      ?_, fun i j => hN (π i) (σ j)⟩
  change (∑ i, P.eval (z.1 (π i) : ℤ)) = ∑ i, P.eval (z.2 (σ i) : ℤ)
  exact (Equiv.sum_comp π (fun i => P.eval (z.1 i : ℤ))).trans
    (hS.trans (Equiv.sum_comp σ (fun i => P.eval (z.2 i : ℤ))).symm)

private theorem swap_mem (P : Polynomial ℤ) (A : Finset ℕ) {z : QuadPair}
    (hz : z ∈ unsplit P A) : z.swap ∈ unsplit P A := by
  classical
  obtain ⟨hz,hS,hN⟩ := Finset.mem_filter.mp hz
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hz
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₂,h₁⟩, hS.symm,
    fun i j => (hN j i).symm⟩

private def coordinate (bi : Bool × Fin 4) (z : QuadPair) : ℕ :=
  if bi.1 then z.2 bi.2 else z.1 bi.2

private theorem lowAny_count (P : Polynomial ℤ) (hP : P.natDegree = 3) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M, ∀ S ⊆ A,
      (((unsplit P A).filter (fun z => ∃ bi : Bool × Fin 4, coordinate bi z ∈ S)).card : ℝ) ≤
        C * (M : ℝ) ^ δ * (S.card : ℝ) * (A.card : ℝ) ^ 5 := by
  classical
  obtain ⟨C,hC,hBound⟩ := lowAtZero_count P hP δ hδ
  refine ⟨8*C, by positivity, ?_⟩
  intro M hM A hA S hSA
  let F (bi : Bool × Fin 4) := (unsplit P A).filter (fun z => coordinate bi z ∈ S)
  let T := (unsplit P A).filter (fun z => z.1 0 ∈ S)
  let E := C * (M : ℝ) ^ δ * (S.card : ℝ) * (A.card : ℝ) ^ 5
  have hCover : (unsplit P A).filter (fun z => ∃ bi : Bool × Fin 4, coordinate bi z ∈ S) ⊆
      Finset.univ.biUnion F := by
    intro z hz
    obtain ⟨hz,bi,hbi⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_biUnion.mpr ⟨bi,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hz,hbi⟩⟩
  have hfiber (bi : Bool × Fin 4) : (F bi).card ≤ T.card := by
    rcases bi with ⟨b,i⟩
    cases b
    · let map := permute (Equiv.swap (0 : Fin 4) i) (Equiv.refl (Fin 4))
      apply Finset.card_le_card_of_injOn map _ (permute_injective _ _).injOn
      intro z hz
      obtain ⟨hz,hz₁⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨permute_mem P A _ _ hz, by simpa [map, permute, coordinate] using hz₁⟩
    · let map (z : QuadPair) := permute (Equiv.swap (0 : Fin 4) i) (Equiv.refl (Fin 4)) z.swap
      have hInj : Function.Injective map := (permute_injective _ _).comp (Equiv.prodComm Quad Quad).injective
      apply Finset.card_le_card_of_injOn map _ hInj.injOn
      intro z hz
      obtain ⟨hz,hz₁⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr
        ⟨permute_mem P A _ _ (swap_mem P A hz), by simpa [map, permute, coordinate] using hz₁⟩
  have hF (bi : Bool × Fin 4) : ((F bi).card : ℝ) ≤ E :=
    (by exact_mod_cast hfiber bi : ((F bi).card : ℝ) ≤ T.card).trans (hBound M hM A hA S hSA)
  calc
    _ ≤ ((Finset.univ.biUnion F).card : ℝ) := by exact_mod_cast Finset.card_le_card hCover
    _ ≤ (Fintype.card (Bool × Fin 4) : ℝ) * E := union_card_le_of_bound F E hF
    _ = _ := by
      have h : Fintype.card (Bool × Fin 4) = 8 := by decide
      rw [h]
      dsimp [E]
      ring

private theorem norm_eval_signed (P : Polynomial ℤ) (u : ℤ) (V : ℝ) (hV : 1 ≤ V) (hu : ‖u‖ ≤ V) :
    ‖P.eval u‖ ≤ coefficientBound P * V ^ P.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  calc
    _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i * u ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * V ^ P.natDegree := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (norm_nonneg _) hu _).trans
          (pow_le_pow_right₀ hV (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (by dsimp [coefficientBound]; linarith) (by positivity)

private theorem linear_divisor_bound (K δ : ℝ) (hK : 0 < K) (hδ : 0 < δ) :
    ∃ U : ℝ, 0 < U ∧ ∀ M : ℕ, ∀ n : ℤ, n ≠ 0 → ‖n‖ ≤ K * (M : ℝ) ^ 3 →
      6 * (n.natAbs.divisors.card : ℝ) ≤ U * (M : ℝ) ^ δ := by
  let e := δ / 3
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨D,hD,hDiv⟩ := divisor_card_rpow_bound he
  refine ⟨6 * D * K ^ e, by positivity, ?_⟩
  intro M n hn hN
  have hN' : (n.natAbs : ℝ) ≤ K * (M : ℝ) ^ 3 := (natAbs_cast_eq_norm n).le.trans hN
  have hpow : ((M : ℝ) ^ (3 : ℕ)) ^ e = (M : ℝ) ^ δ := by
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg M)]
    congr 1
    dsimp [e]
    ring
  calc
    _ ≤ 6 * (D * (n.natAbs : ℝ) ^ e) := by gcongr; exact hDiv _ (by simpa using hn)
    _ ≤ 6 * (D * (K * (M : ℝ) ^ 3) ^ e) := by gcongr
    _ = _ := by rw [Real.mul_rpow hK.le (by positivity), hpow]; ring

private noncomputable def signedRange (R : ℝ) : Finset ℤ :=
  ((Finset.range (⌊R⌋₊+1)).image (fun i : ℕ => (i : ℤ))) ∪
    ((Finset.range (⌊R⌋₊+1)).image (fun i : ℕ => -(i : ℤ)))

private theorem mem_signedRange {R : ℝ} (hR : 0 ≤ R) {x : ℤ} (hx : (x.natAbs : ℝ) ≤ R) :
    x ∈ signedRange R := by
  have hN : x.natAbs ∈ Finset.range (⌊R⌋₊+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff hR).mpr hx))
  by_cases hp : 0 ≤ x
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨_, hN, by rw [Int.natCast_natAbs, abs_of_nonneg hp]⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨_, hN, by rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge hp), neg_neg]⟩)

private theorem signedRange_card (R : ℝ) (hR : 1 ≤ R) : ((signedRange R).card : ℝ) ≤ 4*R := by
  have hC : (signedRange R).card ≤ (⌊R⌋₊+1)+(⌊R⌋₊+1) := by
    let G := Finset.range (⌊R⌋₊+1)
    calc
      _ ≤ (G.image (fun i : ℕ => (i : ℤ))).card + (G.image (fun i : ℕ => -(i : ℤ))).card :=
        Finset.card_union_le _ _
      _ ≤ G.card + G.card := add_le_add Finset.card_image_le Finset.card_image_le
      _ = _ := by simp [G]
  have hC' : ((signedRange R).card : ℝ) ≤ (⌊R⌋₊ : ℝ) + 1 + ((⌊R⌋₊ : ℝ) + 1) := by
    exact_mod_cast hC
  linarith [Nat.floor_le (show 0 ≤ R by linarith)]

private def firstDisplacement (z : QuadPair) : ℤ := (z.1 0 : ℤ) - z.2 0
private def secondDisplacement (z : QuadPair) : ℤ := (z.1 1 : ℤ) - z.2 1
private def displacementDefect (z : QuadPair) : ℤ := secondDisplacement z - firstDisplacement z

private def complementValue (P : Polynomial ℤ) (z : QuadPair) : ℤ :=
  (P.eval (z.2 2 : ℤ) + P.eval (z.2 3 : ℤ)) - (P.eval (z.1 2 : ℤ) + P.eval (z.1 3 : ℤ))

private def divisorNumerator (P : Polynomial ℤ) (z : QuadPair) : ℤ :=
  complementValue P z - (P.eval ((z.2 1 : ℤ) + displacementDefect z) - P.eval (z.2 1 : ℤ))

private theorem selected_values (P : Polynomial ℤ) {z : QuadPair}
    (he : quadSum P z.1 = quadSum P z.2) :
    P.eval (z.1 0 : ℤ) - P.eval (z.2 0 : ℤ) +
      (P.eval (z.1 1 : ℤ) - P.eval (z.2 1 : ℤ)) = complementValue P z := by
  simp only [quadSum, Fin.sum_univ_four] at he
  unfold complementValue
  omega

private theorem selected_numerator_size (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (M : ℕ) (hM : 2 ≤ M) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 M) {z : QuadPair}
    (hz : z ∈ unsplit P A) : ‖divisorNumerator P z‖ ≤
      (162 * coefficientBound P) * (M : ℝ) ^ 3 := by
  classical
  obtain ⟨hz,_,_⟩ := Finset.mem_filter.mp hz
  obtain ⟨hz₁,hz₂⟩ := Finset.mem_product.mp hz
  have ha (i : Fin 4) := (Finset.mem_Icc.mp (hA (Fintype.mem_piFinset.mp hz₁ i))).2
  have hb (i : Fin 4) := (Finset.mem_Icc.mp (hA (Fintype.mem_piFinset.mp hz₂ i))).2
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  let V := coefficientBound P * (3 * (M : ℝ)) ^ 3
  have hEval (u : ℤ) (hu : ‖u‖ ≤ 3 * (M : ℝ)) : ‖P.eval u‖ ≤ V := by
    rw [show V = coefficientBound P * (3 * (M : ℝ)) ^ P.natDegree by dsimp [V]; rw [hP]]
    exact norm_eval_signed P u _ (by linarith) hu
  have hLeft (i : Fin 4) : ‖P.eval (z.1 i : ℤ)‖ ≤ V := by
    apply hEval
    have hi : (z.1 i : ℝ) ≤ M := by exact_mod_cast ha i
    simpa [Int.norm_natCast] using (hi.trans (by linarith : (M : ℝ) ≤ 3*M))
  have hRight (i : Fin 4) : ‖P.eval (z.2 i : ℤ)‖ ≤ V := by
    apply hEval
    have hi : (z.2 i : ℝ) ≤ M := by exact_mod_cast hb i
    simpa [Int.norm_natCast] using (hi.trans (by linarith : (M : ℝ) ≤ 3*M))
  have hLinear : (z.2 1 : ℤ) + displacementDefect z = (z.1 1 : ℤ) - z.1 0 + z.2 0 := by
    unfold displacementDefect firstDisplacement secondDisplacement
    ring
  have hEvalShift : ‖P.eval ((z.2 1 : ℤ) + displacementDefect z)‖ ≤ V := by
    apply hEval
    rw [hLinear]
    have hi : (z.1 1 : ℝ) ≤ M := by exact_mod_cast ha 1
    have hj : (z.1 0 : ℝ) ≤ M := by exact_mod_cast ha 0
    have hk : (z.2 0 : ℝ) ≤ M := by exact_mod_cast hb 0
    apply ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (le_refl _))).trans
    simp only [Int.norm_natCast]
    linarith only [hi,hj,hk]
  have hLeftTwo := norm_add_le (P.eval (z.1 2 : ℤ)) (P.eval (z.1 3 : ℤ))
  have hRightTwo := norm_add_le (P.eval (z.2 2 : ℤ)) (P.eval (z.2 3 : ℤ))
  have hComp := norm_sub_le (P.eval (z.2 2 : ℤ) + P.eval (z.2 3 : ℤ))
    (P.eval (z.1 2 : ℤ) + P.eval (z.1 3 : ℤ))
  have hShift := norm_sub_le (P.eval ((z.2 1 : ℤ) + displacementDefect z)) (P.eval (z.2 1 : ℤ))
  have hAll := norm_sub_le (complementValue P z)
    (P.eval ((z.2 1 : ℤ) + displacementDefect z) - P.eval (z.2 1 : ℤ))
  unfold divisorNumerator
  change ‖(P.eval (z.2 2 : ℤ) + P.eval (z.2 3 : ℤ)) -
     (P.eval (z.1 2 : ℤ) + P.eval (z.1 3 : ℤ)) -
     (P.eval ((z.2 1 : ℤ) + displacementDefect z) - P.eval (z.2 1 : ℤ))‖ ≤ _
  unfold complementValue at hAll
  have hSix : 6 * V = (162 * coefficientBound P) * (M : ℝ) ^ 3 := by dsimp [V]; ring
  rw [← hSix]
  linarith only [hAll,hShift,hComp,hLeftTwo,hRightTwo,hEvalShift,hLeft 2,hLeft 3,hRight 1,hRight 2,hRight 3]

private noncomputable def nearAt (P : Polynomial ℤ) (A : Finset ℕ) (R : ℝ) : Finset QuadPair := by
  classical
  exact (unsplit P A).filter (fun z => ((displacementDefect z).natAbs : ℝ) ≤ R)

private theorem nearGood_count (P : Polynomial ℤ) (hP : P.natDegree = 3) (δ : ℝ) (hδ : 0 < δ) :
    ∃ U : ℝ, 0 < U ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M, ∀ R : ℝ, 1 ≤ R →
      (((nearAt P A R).filter (fun z => divisorNumerator P z ≠ 0)).card : ℝ) ≤
        (4 * U) * ((M : ℝ) ^ δ * R) * (A.card : ℝ) ^ 5 := by
  classical
  obtain ⟨U,hU,hB⟩ := linear_divisor_bound (162 * coefficientBound P) δ
    (mul_pos (by norm_num) (coefficientBound_pos P)) hδ
  refine ⟨U,hU,?_⟩
  intro M hM A hA R hR
  let T := (nearAt P A R).filter (fun z => divisorNumerator P z ≠ 0)
  let B := (signedRange R).product (Fintype.piFinset (fun _ : Fin 5 => A))
  let proj (z : QuadPair) := (displacementDefect z, ![z.2 1,z.1 2,z.1 3,z.2 2,z.2 3])
  let y (b : ℤ × (Fin 5 → ℕ)) : ℤ := b.2 0
  let ell (b : ℤ × (Fin 5 → ℕ)) : ℤ :=
    (P.eval (b.2 3 : ℤ) + P.eval (b.2 4 : ℤ)) - (P.eval (b.2 1 : ℤ) + P.eval (b.2 2 : ℤ))
  have hm : Set.MapsTo proj (T : Set QuadPair) (B : Set (ℤ × (Fin 5 → ℕ))) := by
    intro z hz
    obtain ⟨hz,_⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz,hnear⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz,_,_⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz₁,hz₂⟩ := Finset.mem_product.mp hz
    have ha := Fintype.mem_piFinset.mp hz₁
    have hb := Fintype.mem_piFinset.mp hz₂
    exact Finset.mem_product.mpr ⟨mem_signedRange (by linarith) hnear,
      Fintype.mem_piFinset.mpr (by intro i; fin_cases i <;> first | exact ha _ | exact hb _)⟩
  have hRow (b : ℤ × (Fin 5 → ℕ)) (_ : b ∈ B) :
      (((T.filter (fun z => proj z = b)).card : ℝ)) ≤ U * (M : ℝ) ^ δ := by
    let row := T.filter (fun z => proj z = b)
    by_cases he : row.Nonempty
    · obtain ⟨z₀,hz₀⟩ := he
      obtain ⟨ht₀,hproj₀⟩ := Finset.mem_filter.mp hz₀
      obtain ⟨hnear₀,hn₀⟩ := Finset.mem_filter.mp ht₀
      have hu₀ := (Finset.mem_filter.mp hnear₀).1
      have hNorm := selected_numerator_size P hP M hM A hA hu₀
      let n := ell b - (P.eval (y b + b.1) - P.eval (y b))
      have hEq : n = divisorNumerator P z₀ := by dsimp only [n]; rw [← hproj₀]; rfl
      have hn : n ≠ 0 := hEq ▸ hn₀
      have hSize : ‖n‖ ≤ (162 * coefficientBound P) * (M : ℝ) ^ 3 := hEq ▸ hNorm
      have hb₀ := hB M n hn hSize
      have hle : row.card ≤ (nearPairs P A (y b) b.1 (ell b)).card := by
        apply Finset.card_le_card_of_injOn (fun z : QuadPair => (z.1 0,z.2 0))
        · intro z hz
          obtain ⟨hz,hproj⟩ := Finset.mem_filter.mp hz
          obtain ⟨hz,_⟩ := Finset.mem_filter.mp hz
          obtain ⟨hz,_⟩ := Finset.mem_filter.mp hz
          obtain ⟨hz,hS,hN⟩ := Finset.mem_filter.mp hz
          obtain ⟨ha,hc⟩ := Finset.mem_product.mp hz
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Fintype.mem_piFinset.mp ha _,Fintype.mem_piFinset.mp hc _⟩,?_,?_⟩
          · intro e
            exact hN 0 0 (congrArg (fun u : ℤ => P.eval u) e)
          · rw [← hproj]
            have harg : (z.2 1 : ℤ) + ((z.1 0 : ℤ) - z.2 0) + displacementDefect z = z.1 1 := by
              unfold displacementDefect firstDisplacement secondDisplacement
              ring
            change P.eval (z.1 0 : ℤ) - P.eval (z.2 0 : ℤ) +
              (P.eval ((z.2 1 : ℤ) + ((z.1 0 : ℤ) - z.2 0) + displacementDefect z) -
                P.eval (z.2 1 : ℤ)) = complementValue P z
            rw [harg]
            exact selected_values P hS
        · intro z hz w hw e
          have ep := (Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hw).2.symm
          have ek := congrArg (fun b : ℤ × (Fin 5 → ℕ) => b.1) ep
          have es := congrArg (fun b : ℤ × (Fin 5 → ℕ) => b.2) ep
          change (z.1 0,z.2 0) = (w.1 0,w.2 0) at e
          obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
          have hY : z.2 1 = w.2 1 := congrFun es 0
          change displacementDefect z = displacementDefect w at ek
          unfold displacementDefect firstDisplacement secondDisplacement at ek
          apply Prod.ext <;> funext i <;> fin_cases i
          · exact e₁
          · change z.1 1 = w.1 1
            omega
          · exact congrFun es 1
          · exact congrFun es 2
          · exact e₂
          · exact hY
          · exact congrFun es 3
          · exact congrFun es 4
      have hCard : (row.card : ℝ) ≤ 6 * (n.natAbs.divisors.card : ℝ) := by
        exact_mod_cast hle.trans (nearPairs_card_nonzero P hP A (y b) b.1 (ell b) hn)
      exact hCard.trans hb₀
    · have hEmpty : row = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
      change (row.card : ℝ) ≤ _
      simp only [hEmpty, Finset.card_empty, Nat.cast_zero]
      positivity
  have h := uniform_row_bound T B proj (U * (M : ℝ) ^ δ) hm hRow
  have hC : B.card = (signedRange R).card * A.card ^ 5 := by
    calc
      _ = (signedRange R).card * (Fintype.piFinset (fun _ : Fin 5 => A)).card := Finset.card_product _ _
      _ = _ := by simp
  rw [hC] at h
  calc
    _ ≤ _ := h
    _ = (((signedRange R).card : ℝ) * (A.card : ℝ) ^ 5) * (U * (M : ℝ) ^ δ) := by push_cast; ring
    _ ≤ ((4*R) * (A.card : ℝ) ^ 5) * (U * (M : ℝ) ^ δ) := by gcongr; exact signedRange_card R hR
    _ = _ := by ring

private theorem near_zero_has_small (P : Polynomial ℤ) (hP : P.natDegree = 3)
    {z : QuadPair} (hS : quadSum P z.1 = quadSum P z.2) (hN : noValueMatch P z)
    (hZero : divisorNumerator P z = 0) :
    ∃ bi : Bool × Fin 4, coordinate bi z < monotonicityThreshold P + (displacementDefect z).natAbs := by
  let x : ℤ := z.2 0
  let y : ℤ := z.2 1
  let d := firstDisplacement z
  let k := displacementDefect z
  have hX : x+d = z.1 0 := by unfold x d firstDisplacement; ring
  have hY : y+d+k = z.1 1 := by unfold y d k displacementDefect firstDisplacement secondDisplacement; ring
  have hd : d ≠ 0 := by
    intro e
    have e' := congrArg (fun a : ℤ => P.eval a) (sub_eq_zero.mp e)
    exact hN 0 0 e'
  have hV := selected_values P hS
  have hComp : complementValue P z = P.eval (y+k) - P.eval y := sub_eq_zero.mp hZero
  have hz : P.eval (x+d) - P.eval x + (P.eval (y+d+k) - P.eval (y+k)) = 0 := by
    rw [hX,hY]
    change P.eval (z.1 0 : ℤ) - P.eval (z.2 0 : ℤ) +
      (P.eval (z.1 1 : ℤ) - P.eval (y+k)) = 0
    change complementValue P z = P.eval (y+k) - P.eval (z.2 1 : ℤ) at hComp
    omega
  have hl := near_gap_exception P hP x y d k hd hz
  dsimp only at hl
  rw [hX,hY,← Int.natCast_natAbs] at hl
  rcases hl with h | h | h | h
  · refine ⟨(true,0), ?_⟩
    change z.2 0 < monotonicityThreshold P + k.natAbs
    change (z.2 0 : ℤ) < (monotonicityThreshold P : ℤ) + (k.natAbs : ℤ) at h
    exact_mod_cast h
  · refine ⟨(false,0), ?_⟩
    change z.1 0 < monotonicityThreshold P + k.natAbs
    exact_mod_cast h
  · refine ⟨(true,1), ?_⟩
    change z.2 1 < monotonicityThreshold P + k.natAbs
    change (z.2 1 : ℤ) < (monotonicityThreshold P : ℤ) + (k.natAbs : ℤ) at h
    exact_mod_cast h
  · refine ⟨(false,1), ?_⟩
    change z.1 1 < monotonicityThreshold P + k.natAbs
    exact_mod_cast h

private theorem nearAt_count (P : Polynomial ℤ) (hP : P.natDegree = 3) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M, ∀ R : ℝ, 1 ≤ R →
      ((nearAt P A R).card : ℝ) ≤ C * ((M : ℝ) ^ δ * R) * (A.card : ℝ) ^ 5 := by
  classical
  obtain ⟨U,hU,hGood⟩ := nearGood_count P hP δ hδ
  obtain ⟨D,hD,hLow⟩ := lowAny_count P hP δ hδ
  let N := monotonicityThreshold P
  refine ⟨4*U + D*((N:ℝ)+1), by positivity, ?_⟩
  intro M hM A hA R hR
  let Good := (nearAt P A R).filter (fun z => divisorNumerator P z ≠ 0)
  let S := A ∩ Finset.range (N + ⌊R⌋₊)
  let Low := (unsplit P A).filter (fun z => ∃ bi : Bool × Fin 4, coordinate bi z ∈ S)
  have hS : S ⊆ A := Finset.inter_subset_left
  have hSCard : (S.card : ℝ) ≤ ((N:ℝ)+1)*R := by
    have h : S.card ≤ N + ⌊R⌋₊ := by
      exact (Finset.card_le_card Finset.inter_subset_right).trans_eq (Finset.card_range _)
    have h' : (S.card : ℝ) ≤ (N : ℝ) + (⌊R⌋₊ : ℝ) := by exact_mod_cast h
    have h'' : (N : ℝ) ≤ (N : ℝ) * R := by simpa using mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg N)
    linarith only [h',h'',Nat.floor_le (show 0 ≤ R by linarith)]
  have hCover : nearAt P A R ⊆ Good ∪ Low := by
    intro z hz
    by_cases hzero : divisorNumerator P z = 0
    · obtain ⟨hz,hr⟩ := Finset.mem_filter.mp hz
      obtain ⟨hm,hs,hn⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz₁,hz₂⟩ := Finset.mem_product.mp hm
      obtain ⟨bi,hSmall⟩ := near_zero_has_small P hP hs hn hzero
      have hFloor : (displacementDefect z).natAbs ≤ ⌊R⌋₊ := (Nat.le_floor_iff (by linarith)).mpr hr
      have hA' : coordinate bi z ∈ A := by
        rcases bi with ⟨b,i⟩
        cases b
        · exact Fintype.mem_piFinset.mp hz₁ i
        · exact Fintype.mem_piFinset.mp hz₂ i
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,bi,
        Finset.mem_inter.mpr ⟨hA',Finset.mem_range.mpr (by omega)⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,hzero⟩)
  have hLe : (nearAt P A R).card ≤ Good.card + Low.card :=
    (Finset.card_le_card hCover).trans (Finset.card_union_le _ _)
  have h₁ := hGood M hM A hA R hR
  have h₂ := hLow M hM A hA S hS
  calc
    _ ≤ (Good.card : ℝ) + Low.card := by exact_mod_cast hLe
    _ ≤ (4*U) * ((M : ℝ) ^ δ * R) * (A.card : ℝ)^5 +
        D * (M : ℝ) ^ δ * (S.card : ℝ) * (A.card : ℝ)^5 := add_le_add h₁ h₂
    _ ≤ (4*U) * ((M : ℝ) ^ δ * R) * (A.card : ℝ)^5 +
        D * (M : ℝ) ^ δ * (((N:ℝ)+1)*R) * (A.card : ℝ)^5 := by gcongr
    _ = _ := by ring

private theorem coordinate_permutation (i j : Fin 4) (hij : i ≠ j) :
    ∃ π : Equiv.Perm (Fin 4), π 0 = i ∧ π 1 = j := by
  let π := Equiv.swap (0 : Fin 4) i
  let j' := π.symm j
  have h0 : j' ≠ 0 := by
    intro h
    have he : π j' = j := π.apply_symm_apply j
    rw [h] at he
    exact hij (by simpa [π] using he)
  refine ⟨(Equiv.swap (1 : Fin 4) j').trans π, ?_, ?_⟩
  · change π (Equiv.swap (1 : Fin 4) j' 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm h0)]
    simp [π]
  · change π (Equiv.swap (1 : Fin 4) j' 1) = j
    simpa only [Equiv.swap_apply_left] using π.apply_symm_apply j

private def originalGap (z : QuadPair) (i j k l : Fin 4) : ℕ :=
  (((z.1 i : ℤ) - z.2 k) - ((z.1 j : ℤ) - z.2 l)).natAbs

private abbrev Label := Fin 4 × Fin 4 × Fin 4 × Fin 4

private noncomputable def nearLabel (P : Polynomial ℤ) (A : Finset ℕ) (R : ℝ) (b : Label) :
    Finset QuadPair := by
  classical
  exact (unsplit P A).filter (fun z => b.1 ≠ b.2.1 ∧ b.2.2.1 ≠ b.2.2.2 ∧
    (originalGap z b.1 b.2.1 b.2.2.1 b.2.2.2 : ℝ) ≤ R)

private theorem nearLabel_le (P : Polynomial ℤ) (A : Finset ℕ) (R : ℝ) (b : Label) :
    (nearLabel P A R b).card ≤ (nearAt P A R).card := by
  classical
  rcases b with ⟨i,j,k,l⟩
  by_cases hij : i = j
  · have hEmpty : nearLabel P A R (i,j,k,l) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact (Finset.mem_filter.mp hz).2.1 hij
    simp only [hEmpty,Finset.card_empty,zero_le]
  by_cases hkl : k = l
  · have hEmpty : nearLabel P A R (i,j,k,l) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact (Finset.mem_filter.mp hz).2.2.1 hkl
    simp only [hEmpty,Finset.card_empty,zero_le]
  obtain ⟨π,hπ₀,hπ₁⟩ := coordinate_permutation i j hij
  obtain ⟨σ,hσ₀,hσ₁⟩ := coordinate_permutation k l hkl
  apply Finset.card_le_card_of_injOn (permute π σ) _ (permute_injective π σ).injOn
  intro z hz
  obtain ⟨hz,_,_,hGap⟩ := Finset.mem_filter.mp hz
  refine Finset.mem_filter.mpr ⟨permute_mem P A _ _ hz,?_⟩
  have hEQ : displacementDefect (permute π σ z) =
      -(((z.1 i : ℤ) - z.2 k) - ((z.1 j : ℤ) - z.2 l)) := by
    simp only [displacementDefect, firstDisplacement, secondDisplacement, permute,
      Function.comp_apply, hπ₀,hπ₁,hσ₀,hσ₁]
    ring
  change ((displacementDefect (permute π σ z)).natAbs : ℝ) ≤ R
  rw [hEQ, Int.natAbs_neg]
  exact hGap

private theorem nearUnion_le (P : Polynomial ℤ) (A : Finset ℕ) (R : ℝ) (C : ℝ)
    (h : ((nearAt P A R).card : ℝ) ≤ C) :
    ((Finset.univ.biUnion (nearLabel P A R)).card : ℝ) ≤ 256 * C := by
  have hF (b : Label) : ((nearLabel P A R b).card : ℝ) ≤ C :=
    (by exact_mod_cast nearLabel_le P A R b : ((nearLabel P A R b).card : ℝ) ≤ (nearAt P A R).card).trans h
  have hCard : Fintype.card Label = 256 := by norm_num [Label, Fintype.card_prod]
  simpa only [hCard, Nat.cast_ofNat] using union_card_le_of_bound (nearLabel P A R) C hF

private theorem near_mem_union (P : Polynomial ℤ) (A : Finset ℕ) (R : ℝ) {z : QuadPair}
    (hz : z ∈ unsplit P A)
    (hw : ∃ i j k l : Fin 4, i ≠ j ∧ k ≠ l ∧ (originalGap z i j k l : ℝ) ≤ R) :
    z ∈ Finset.univ.biUnion (nearLabel P A R) := by
  obtain ⟨i,j,k,l,hij,hkl,hGap⟩ := hw
  exact Finset.mem_biUnion.mpr ⟨(i,j,k,l),Finset.mem_univ _,
    Finset.mem_filter.mpr ⟨hz,hij,hkl,hGap⟩⟩

theorem collision_count_near_displacement :
  ∀ (P : Polynomial ℤ), P.natDegree = 3 → ∀ ε : ℝ, 0 < ε →
  ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
    let B := Fintype.piFinset (fun _ : Fin 4 => A);
    let f := fun n : ℕ => P.eval (n : ℤ);
    let W := fun x : Fin 4 → ℕ => ∑ i, f (x i);
    let D := fun (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) (i j k l : Fin 4) =>
      (((z.1 i : ℤ) - z.2 k) - ((z.1 j : ℤ) - z.2 l)).natAbs;
    (↑((B.product B).filter (fun z => W z.1 = W z.2 ∧
      (∀ i j : Fin 4, f (z.1 i) ≠ f (z.2 j)) ∧
      ∃ i j k l : Fin 4, i ≠ j ∧ k ≠ l ∧ (D z i j k l : ℝ) ≤ (M : ℝ) ^ (ε / 3))).card : ℝ) ≤
       C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
  classical
  intro P hP ε hε
  let δ := ε / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C,hC,hCount⟩ := nearAt_count P hP δ hδ
  refine ⟨256*C, by positivity, ?_⟩
  intro M hM A hA
  dsimp only
  let R := (M : ℝ) ^ δ
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hR : 1 ≤ R := Real.one_le_rpow hM' hδ.le
  have hp : R*R ≤ (M : ℝ) ^ ε := by
    dsimp [R]
    rw [← Real.rpow_add (by positivity : 0 < (M : ℝ))]
    exact Real.rpow_le_rpow_of_exponent_le hM' (by dsimp [δ]; linarith)
  refine le_trans ?_ (nearUnion_le P A R _ (hCount M hM A hA R hR) |>.trans ?_)
  · apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro z hz
    obtain ⟨hz,hSum,hNo,hGap⟩ := Finset.mem_filter.mp hz
    exact near_mem_union P A R (Finset.mem_filter.mpr ⟨hz,hSum,hNo⟩) hGap
  calc
    _ = (256*C) * (R*R) * (A.card : ℝ)^5 := by
      change 256 * (C * (R*R) * (A.card : ℝ)^5) = _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)

end GoldbachCubicNearDisplacement


theorem Conjectures.Cuts.Task38238f533dbde388d73ff32a :
∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   have x11 : ℕ → ℤ := fun (x11 : ℕ) => Polynomial.eval (↑x11 : ℤ) x1;                   have x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), x11 (x12 x13);                   have x13 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Fin (4 : ℕ) → Fin (4 : ℕ) → Fin (4 : ℕ) → Fin (4 : ℕ) → ℕ := fun (x13 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) (x14 x15 x16 x17 : Fin (4 : ℕ)) => ((↑(x13.1 x14) : ℤ) - (↑(x13.2 x16) : ℤ) - ((↑(x13.1 x15) : ℤ) - (↑(x13.2 x17) : ℤ))).natAbs;                   (↑{x14 ∈ x10.product x10 | x12 x14.1 = x12 x14.2 ∧ (∀ (x15 x16 : Fin (4 : ℕ)), x11 (x14.1 x15) ≠ x11 (x14.2 x16)) ∧ ∃ (x15 : Fin (4 : ℕ)) (x16 : Fin (4 : ℕ)) (x17 : Fin (4 : ℕ)) (x18 : Fin (4 : ℕ)), x15 ≠ x16 ∧ x17 ≠ x18 ∧ (↑(x13 x14 x15 x16 x17 x18) : ℝ) ≤ (↑x6 : ℝ) ^ (x3 / (3 : ℝ))}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (5 : ℕ) := GoldbachCubicNearDisplacement.collision_count_near_displacement
