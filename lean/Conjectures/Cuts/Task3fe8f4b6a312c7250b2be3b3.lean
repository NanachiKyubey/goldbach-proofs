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

namespace GoldbachShiftedFiberCounts

def correlation {α β : Type*} [DecidableEq β] [Add β]
    (s : Finset α) (g : α → β) (h : β) : Finset (α × α) :=
  (s.product s).filter (fun z => g z.1 = g z.2 + h)

private theorem correlation_card_eq_sum {α β : Type*} [DecidableEq β] [Add β]
    (s : Finset α) (g : α → β) (h : β) :
    (correlation s g h).card = ∑ b ∈ s.image g,
      (s.filter (fun x => g x = b + h)).card * (s.filter (fun x => g x = b)).card := by
  classical
  have hm : Set.MapsTo (fun z : α × α => g z.2) (correlation s g h : Set (α × α))
      (s.image g : Set β) := by
    intro z hz
    exact Finset.mem_image.mpr ⟨z.2, (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).2, rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise hm]
  apply Finset.sum_congr rfl
  intro b _
  have hfiber : (correlation s g h).filter (fun z => g z.2 = b) =
      (s.filter (fun x => g x = b + h)).product (s.filter (fun x => g x = b)) := by
    apply Finset.ext
    intro z
    constructor
    · intro hz
      obtain ⟨hz, hb⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz, he⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz₁, hz₂⟩ := Finset.mem_product.mp hz
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨hz₁, he.trans (congrArg (fun x => x + h) hb)⟩, Finset.mem_filter.mpr ⟨hz₂, hb⟩⟩
    · intro hz
      obtain ⟨hz₁, hz₂⟩ := Finset.mem_product.mp hz
      obtain ⟨hz₁, he⟩ := Finset.mem_filter.mp hz₁
      obtain ⟨hz₂, hb⟩ := Finset.mem_filter.mp hz₂
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hz₁, hz₂⟩, he.trans (congrArg (fun x => x + h) hb.symm)⟩,
        hb⟩
  rw [hfiber]
  exact Finset.card_product _ _

/-- A count over shifted fibers is maximized at zero shift. -/
theorem correlation_card_le_zero {α β : Type*} [DecidableEq β] [AddGroup β]
    (s : Finset α) (g : α → β) (h : β) :
    (correlation s g h).card ≤ (correlation s g 0).card := by
  classical
  let S := s.image g
  let r (b : β) := (s.filter (fun x => g x = b)).card
  have rzero (b : β) (hb : b ∉ S) : r b = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx, he⟩ := Finset.mem_filter.mp hx
    exact hb (Finset.mem_image.mpr ⟨x, hx, he⟩)
  have hshift : (∑ b ∈ S, r (b+h)^2) ≤ ∑ b ∈ S, r b^2 := by
    let T := S.image (fun b => b + h)
    calc
      _ = ∑ b ∈ T, r b^2 := by
        exact (Finset.sum_image (s := S) (g := fun b => b + h)
          (f := fun b => r b ^ 2) (fun _ _ _ _ e => add_right_cancel e)).symm
      _ ≤ ∑ b ∈ T ∪ S, r b^2 := Finset.sum_le_sum_of_subset (Finset.subset_union_left)
      _ = ∑ b ∈ S, r b^2 := by
        symm
        apply Finset.sum_subset Finset.subset_union_right
        intro x _ hx
        simp [rzero x hx]
  have htwo : 2 * (∑ b ∈ S, r (b+h) * r b) ≤ 2 * (∑ b ∈ S, r b^2) := by
    calc
      _ = ∑ b ∈ S, 2 * (r (b+h) * r b) := by rw [Finset.mul_sum]
      _ ≤ ∑ b ∈ S, (r (b+h)^2 + r b^2) := by
        apply Finset.sum_le_sum
        intro b _
        have hsq : (0 : ℤ) ≤ ((r (b+h) : ℤ) - r b)^2 := sq_nonneg _
        exact_mod_cast (show (2 : ℤ) * ((r (b+h) : ℤ) * r b) ≤
          (r (b+h) : ℤ)^2 + (r b : ℤ)^2 by nlinarith only [hsq])
      _ = (∑ b ∈ S, r (b+h)^2) + ∑ b ∈ S, r b^2 := Finset.sum_add_distrib
      _ ≤ _ := by rw [two_mul]; exact Nat.add_le_add_right hshift _
  rw [correlation_card_eq_sum, correlation_card_eq_sum]
  simp only [add_zero, ← pow_two]
  change (∑ b ∈ S, r (b+h) * r b) ≤ ∑ b ∈ S, r b^2
  omega

end GoldbachShiftedFiberCounts

namespace GoldbachCubicSmallDifference

open GoldbachCubicAffinePairs GoldbachPolynomialCollisions GoldbachShiftedFiberCounts

private abbrev Pair := ℕ × ℕ
private abbrev TwoPairs := Pair × Pair

private def state (P : Polynomial ℤ) (u : TwoPairs) : ℤ × ℤ :=
  (linearSum u.1, valueSum P u.1 + valueSum P u.2)

private def swapMiddle (z : TwoPairs) : TwoPairs :=
  ((z.1.1, z.2.1), (z.2.2, z.1.2))

private theorem zeroValue_card (P : Polynomial ℤ) (A : Finset ℕ) :
    (((A.product A).product (A.product A)).filter (fun z => defect P z = 0)).card ≤
      (pairEqualDiff P A).card := by
  classical
  apply Finset.card_le_card_of_injOn swapMiddle
  · intro z hz
    obtain ⟨hz, hzero⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_product.mp hz
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hz₁
    obtain ⟨hc, hd⟩ := Finset.mem_product.mp hz₂
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨ha, hc⟩, Finset.mem_product.mpr ⟨hd, hb⟩⟩, ?_⟩
    simp only [swapMiddle]
    unfold defect valueSum at hzero
    omega
  · intro x _ y _ e
    have e₁ := congrArg (fun z : TwoPairs => z.1.1) e
    have e₂ := congrArg (fun z : TwoPairs => z.1.2) e
    have e₃ := congrArg (fun z : TwoPairs => z.2.1) e
    have e₄ := congrArg (fun z : TwoPairs => z.2.2) e
    exact Prod.ext (Prod.ext e₁ e₄) (Prod.ext e₂ e₃)

private theorem uniform_affine_pair_bounds (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (δ : ℝ) (hδ : 0 < δ) : ∃ K D : ℝ, 0 < K ∧ 0 < D ∧ ∀ M : ℕ, 1 ≤ M →
      ∀ A ⊆ Finset.Icc 1 M,
        ((pairEqualDiff P A).card : ℝ) ≤ D * (M : ℝ) ^ δ * (A.card : ℝ) ^ 2 ∧
        ∀ z ∈ (A.product A).product (A.product A), defect P z ≠ 0 →
          ((affinePairs P A (-defect P z)).card : ℝ) ≤ K * (M : ℝ) ^ δ := by
  obtain ⟨C, hC, hunif⟩ := uniformly_bounded_difference_pairs P (by omega) hδ
  let e := δ / 6
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨K₀, hK₀, hdiv⟩ := divisor_card_rpow_bound he
  let V := 4 * coefficientBound P
  have hV : 0 < V := mul_pos (by norm_num) (coefficientBound_pos P)
  let K := (2 * K₀ * V ^ e) ^ 2
  refine ⟨K, C + 9, by dsimp [K]; positivity, by positivity, ?_⟩
  intro M hM A hA
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMδ : 1 ≤ (M : ℝ) ^ δ := Real.one_le_rpow hMr hδ.le
  have hm (a : ℕ) (ha : a ∈ A) : ‖P.eval (a : ℤ)‖ ≤ coefficientBound P * (M : ℝ) ^ 3 :=
    hP ▸ norm_eval_le_coeff_bound P hM (Finset.mem_Icc.mp (hA ha)).2
  constructor
  · have hnonzero (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A)
        (hne : P.eval (a : ℤ) - P.eval (b : ℤ) ≠ 0) :
        ((differencePairs P A (P.eval (a : ℤ) - P.eval (b : ℤ))).card : ℝ) ≤
          C * (M : ℝ) ^ δ := by
      apply hunif M hM A _ hne
      rw [hP]
      have h := (norm_sub_le (P.eval (a : ℤ)) (P.eval (b : ℤ))).trans
        (add_le_add (hm a ha) (hm b hb))
      have hv : 0 ≤ coefficientBound P * (M : ℝ) ^ 3 := by positivity [coefficientBound_pos P]
      linarith
    have hbound := pair_equal_diff_card_le P A 3 (C * (M : ℝ) ^ δ)
      (by positivity) (by simpa [hP] using difference_pairs_zero_card_le P (by omega) A) hnonzero
    apply hbound.trans
    have h : (9 : ℝ) ≤ 9 * (M : ℝ) ^ δ := by linarith only [hMδ]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    push_cast
    linarith only [h]
  · intro z hz hne
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_product.mp hz
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hz₁
    obtain ⟨hc, hd⟩ := Finset.mem_product.mp hz₂
    have hnorm : ‖defect P z‖ ≤ V * (M : ℝ) ^ 3 := by
      unfold defect valueSum
      calc
        _ ≤ (‖P.eval (z.1.1 : ℤ)‖ + ‖P.eval (z.1.2 : ℤ)‖) +
            (‖P.eval (z.2.1 : ℤ)‖ + ‖P.eval (z.2.2 : ℤ)‖) :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
        _ ≤ _ := by dsimp [V]; linarith only [hm _ ha, hm _ hb, hm _ hc, hm _ hd]
    have hsize : ((-defect P z).natAbs : ℝ) ≤ V * (M : ℝ) ^ 3 := by
      rw [natAbs_cast_eq_norm, norm_neg]
      exact hnorm
    have hpow : (((M : ℝ) ^ (3 : ℕ)) ^ e) ^ (2 : ℕ) = (M : ℝ) ^ δ := by
      have hbase : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      calc
        _ = ((M : ℝ) ^ ((3 : ℝ) * e)) ^ (2 : ℕ) :=
          congrArg (fun x : ℝ => x ^ (2 : ℕ)) (Real.rpow_natCast_mul hbase 3 e).symm
        _ = (M : ℝ) ^ ((3 : ℝ) * e * 2) := (Real.rpow_mul_natCast hbase ((3 : ℝ) * e) 2).symm
        _ = _ := by congr 1; dsimp [e]; ring
    calc
      _ ≤ (2 * ((-defect P z).natAbs.divisors.card : ℝ)) ^ 2 := by
        exact_mod_cast affinePairs_ne_zero_card P hP A (neg_ne_zero.mpr hne)
      _ ≤ (2 * (K₀ * ((-defect P z).natAbs : ℝ) ^ e)) ^ 2 := by
        gcongr
        exact hdiv _ (by simpa using hne)
      _ ≤ (2 * (K₀ * (V * (M : ℝ) ^ 3) ^ e)) ^ 2 := by gcongr
      _ = _ := by
        rw [Real.mul_rpow hV.le (by positivity)]
        dsimp [K]
        rw [← hpow]
        ring

private theorem zeroShift_bound (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (A : Finset ℕ) (U D : ℝ) (hU : 0 ≤ U)
    (hDiff : ((pairEqualDiff P A).card : ℝ) ≤ D * (A.card : ℝ) ^ 2)
    (hAff : ∀ z ∈ (A.product A).product (A.product A), defect P z ≠ 0 →
      ((affinePairs P A (-defect P z)).card : ℝ) ≤ U) :
    let B := (A.product A).product (A.product A)
    ((correlation B (state P) 0).card : ℝ) ≤ (U + 3 * D) * (A.card : ℝ) ^ 4 := by
  classical
  dsimp only
  let B := (A.product A).product (A.product A)
  let T := correlation B (state P) 0
  let proj (z : TwoPairs × TwoPairs) := (z.1.2,z.2.2)
  let row (b : TwoPairs) := T.filter (fun z => proj z = b)
  let good := B.filter (fun b => defect P b = 0)
  let bad := B.filter (fun b => defect P b ≠ 0)
  have hproj : Set.MapsTo proj (T : Set (TwoPairs × TwoPairs)) (B : Set TwoPairs) := by
    intro z hz
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
    exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp hz₁).2, (Finset.mem_product.mp hz₂).2⟩
  have hrow (b : TwoPairs) : (row b).card ≤ (affinePairs P A (-defect P b)).card := by
    let map (z : TwoPairs × TwoPairs) := (z.1.1,z.2.1)
    apply Finset.card_le_card_of_injOn map
    · intro z hz
      obtain ⟨hz, hprojZ⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz, he⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz₁, hz₂⟩ := Finset.mem_product.mp hz
      have hs : state P z.1 = state P z.2 := by simpa only [add_zero] using he
      have hs₁ : linearSum z.1.1 = linearSum z.2.1 := congrArg Prod.fst hs
      have hs₂ : valueSum P z.1.1 + valueSum P z.1.2 = valueSum P z.2.1 + valueSum P z.2.2 :=
        congrArg Prod.snd hs
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(Finset.mem_product.mp hz₁).1, (Finset.mem_product.mp hz₂).1⟩, hs₁, ?_⟩
      rw [← hprojZ]
      change valueSum P z.1.1 - valueSum P z.2.1 = -(valueSum P z.1.2 - valueSum P z.2.2)
      omega
    · intro x hx y hy e
      have ep := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
      change (x.1.2,x.2.2) = (y.1.2,y.2.2) at ep
      change (x.1.1,x.2.1) = (y.1.1,y.2.1) at e
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
      obtain ⟨e₃,e₄⟩ := Prod.mk.inj ep
      exact Prod.ext (Prod.ext e₁ e₃) (Prod.ext e₂ e₄)
  have hGood (b : TwoPairs) (hb : b ∈ good) : ((row b).card : ℝ) ≤ 3 * (A.card : ℝ) ^ 2 := by
    have e := (Finset.mem_filter.mp hb).2
    have hl : (row b).card ≤ 3 * A.card ^ 2 := (hrow b).trans (by
      rw [e, neg_zero]
      exact affinePairs_zero_card P hP A)
    exact_mod_cast hl
  have hBad (b : TwoPairs) (hb : b ∈ bad) : ((row b).card : ℝ) ≤ U := by
    obtain ⟨hb, he⟩ := Finset.mem_filter.mp hb
    exact (by exact_mod_cast hrow b : ((row b).card : ℝ) ≤ (affinePairs P A (-defect P b)).card).trans
      (hAff b hb he)
  have hGoodCard : (good.card : ℝ) ≤ D * (A.card : ℝ) ^ 2 :=
    (by exact_mod_cast zeroValue_card P A : (good.card : ℝ) ≤ (pairEqualDiff P A).card).trans hDiff
  have hBadCard : (bad.card : ℝ) ≤ (A.card : ℝ) ^ 4 := by
    have hle : bad.card ≤ B.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hEq : B.card = A.card ^ 4 := by
      calc
        _ = (A.product A).card * (A.product A).card := Finset.card_product _ _
        _ = (A.card * A.card) * (A.card * A.card) :=
          congrArg (fun n : ℕ => n * n) (Finset.card_product A A)
        _ = _ := by ring
    rw [hEq] at hle
    exact_mod_cast hle
  have hPartition : (∑ b ∈ B, ((row b).card : ℝ)) =
      (∑ b ∈ good, ((row b).card : ℝ)) + ∑ b ∈ bad, ((row b).card : ℝ) := by
    exact (Finset.sum_filter_add_sum_filter_not B (fun b => defect P b = 0)
      (fun b => ((row b).card : ℝ))).symm
  change (T.card : ℝ) ≤ _
  rw [Finset.card_eq_sum_card_fiberwise hproj, Nat.cast_sum]
  change (∑ b ∈ B, ((row b).card : ℝ)) ≤ _
  rw [hPartition]
  calc
    _ ≤ (good.card : ℝ) * (3 * (A.card : ℝ) ^ 2) + (bad.card : ℝ) * U := by
      apply add_le_add
      · exact Finset.sum_le_card_nsmul good _ _ (fun x hx => hGood x hx) |>.trans_eq (nsmul_eq_mul _ _)
      · exact Finset.sum_le_card_nsmul bad _ _ (fun x hx => hBad x hx) |>.trans_eq (nsmul_eq_mul _ _)
    _ ≤ (D * (A.card : ℝ) ^ 2) * (3 * (A.card : ℝ) ^ 2) + (A.card : ℝ) ^ 4 * U := by
      exact add_le_add (mul_le_mul_of_nonneg_right hGoodCard (by positivity))
        (mul_le_mul_of_nonneg_right hBadCard hU)
    _ = _ := by ring

theorem collision_count_small_difference :
  ∀ (P : Polynomial ℤ), P.natDegree = 3 → ∀ ε : ℝ, 0 < ε →
  ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
    let B := Fintype.piFinset (fun _ : Fin 4 => A);
    let f := fun n : ℕ => P.eval (n : ℤ);
    let W := fun x : Fin 4 → ℕ => ∑ i, f (x i);
    let sums := (A.product A).image (fun p => (p.1 : ℤ) + p.2);
    let H := ((sums.product sums).image (fun p => p.1 - p.2)).card;
    (H : ℝ) ≤ (M : ℝ) ^ (ε / 2) * (A.card : ℝ) →
    (↑((B.product B).filter (fun z => W z.1 = W z.2)).card : ℝ) ≤
       C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
  classical
  intro P hP ε hε
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K,D,hK,hD,hAff⟩ := uniform_affine_pair_bounds P hP δ hδ
  refine ⟨K + 3 * D, by positivity, ?_⟩
  intro M hM A hA
  dsimp only
  intro hH
  let B := (A.product A).product (A.product A)
  let Q := Fintype.piFinset (fun _ : Fin 4 => A)
  let sums := (A.product A).image linearSum
  let differences := (sums.product sums).image (fun p => p.1 - p.2)
  let W (u : Fin 4 → ℕ) := ∑ i, P.eval (u i : ℤ)
  let T := (Q.product Q).filter (fun z => W z.1 = W z.2)
  let total (z : TwoPairs) := valueSum P z.1 + valueSum P z.2
  let U := (B.product B).filter (fun z => total z.1 = total z.2)
  let lift (u : Fin 4 → ℕ) : TwoPairs := ((u 0,u 1),(u 2,u 3))
  have hm : Set.MapsTo lift (Q : Set (Fin 4 → ℕ)) (B : Set TwoPairs) := by
    intro u hu
    have h := Fintype.mem_piFinset.mp hu
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h 0,h 1⟩,
      Finset.mem_product.mpr ⟨h 2,h 3⟩⟩
  have hi : Function.Injective lift := by
    intro x y e
    have e₀ := congrArg (fun z : TwoPairs => z.1.1) e
    have e₁ := congrArg (fun z : TwoPairs => z.1.2) e
    have e₂ := congrArg (fun z : TwoPairs => z.2.1) e
    have e₃ := congrArg (fun z : TwoPairs => z.2.2) e
    funext i
    fin_cases i <;> assumption
  have htotal (u : Fin 4 → ℕ) : total (lift u) = W u := by
    simp only [total, lift, valueSum, W, Fin.sum_univ_four]
    ring
  have hle : T.card ≤ U.card := by
    apply Finset.card_le_card_of_injOn (fun z => (lift z.1,lift z.2))
    · intro z hz
      obtain ⟨hz, he⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz₁,hz₂⟩ := Finset.mem_product.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm hz₁, hm hz₂⟩, by simpa [htotal] using he⟩
    · intro x _ y _ e
      exact Prod.ext (hi (congrArg Prod.fst e)) (hi (congrArg Prod.snd e))
  let shift (z : TwoPairs × TwoPairs) := linearSum z.1.1 - linearSum z.2.1
  have hshift : Set.MapsTo shift (U : Set (TwoPairs × TwoPairs)) (differences : Set ℤ) := by
    intro z hz
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
    exact Finset.mem_image.mpr ⟨(linearSum z.1.1,linearSum z.2.1),
      Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨_, (Finset.mem_product.mp hz₁).1, rfl⟩,
        Finset.mem_image.mpr ⟨_, (Finset.mem_product.mp hz₂).1, rfl⟩⟩, rfl⟩
  have hrow (h : ℤ) : U.filter (fun z => shift z = h) = correlation B (state P) (h,0) := by
    apply Finset.ext
    intro z
    constructor
    · intro hz
      obtain ⟨hz, hs⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz, ht⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_filter.mpr ⟨hz, Prod.ext ?_ ?_⟩
      · change linearSum z.1.1 = linearSum z.2.1 + h
        exact sub_eq_iff_eq_add'.mp hs
      · change total z.1 = total z.2 + 0
        rwa [add_zero]
    · intro hz
      obtain ⟨hz, he⟩ := Finset.mem_filter.mp hz
      have h₁ : linearSum z.1.1 = linearSum z.2.1 + h := congrArg Prod.fst he
      have h₂ : total z.1 = total z.2 + 0 := congrArg Prod.snd he
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hz, by simpa only [add_zero] using h₂⟩,
        sub_eq_iff_eq_add'.mpr h₁⟩
  obtain ⟨hDiff, hAf⟩ := hAff M (by omega) A hA
  have hz := zeroShift_bound P hP A (K * (M : ℝ) ^ δ) (D * (M : ℝ) ^ δ) (by positivity) hDiff hAf
  have hz' : ((correlation B (state P) 0).card : ℝ) ≤
      (K + 3 * D) * (M : ℝ) ^ δ * (A.card : ℝ) ^ 4 := by
    apply hz.trans
    apply le_of_eq
    ring
  have hu : (U.card : ℝ) ≤ (differences.card : ℝ) *
      ((K + 3 * D) * (M : ℝ) ^ δ * (A.card : ℝ) ^ 4) := by
    rw [Finset.card_eq_sum_card_fiberwise hshift, Nat.cast_sum]
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ ?_
    intro h _
    rw [hrow]
    have hh : ((correlation B (state P) (h,0)).card : ℝ) ≤
        (correlation B (state P) 0).card := by
      exact_mod_cast correlation_card_le_zero B (state P) (h,0)
    exact hh.trans hz'
  change (T.card : ℝ) ≤ _
  change (differences.card : ℝ) ≤ (M : ℝ) ^ δ * (A.card : ℝ) at hH
  calc
    _ ≤ (U.card : ℝ) := by exact_mod_cast hle
    _ ≤ _ := hu
    _ ≤ ((M : ℝ) ^ δ * (A.card : ℝ)) *
        ((K + 3 * D) * (M : ℝ) ^ δ * (A.card : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_right hH (by positivity)
    _ = _ := by
      have hp : ((M : ℝ) ^ δ) ^ (2 : ℕ) = (M : ℝ) ^ ε := by
        rw [← Real.rpow_mul_natCast (Nat.cast_nonneg M)]
        congr 1
        dsimp [δ]
        ring
      rw [← hp]
      ring

end GoldbachCubicSmallDifference


theorem Conjectures.Cuts.Task3fe8f4b6a312c7250b2be3b3 :
∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   have x11 : ℕ → ℤ := fun (x11 : ℕ) => Polynomial.eval (↑x11 : ℤ) x1;                   have x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), x11 (x12 x13);                   have x13 : Finset ℤ := Finset.image (fun (x13 : ℕ × ℕ) => (↑x13.1 : ℤ) + (↑x13.2 : ℤ)) (x8.product x8);                   have x14 : ℕ := (Finset.image (fun (x14 : ℤ × ℤ) => x14.1 - x14.2) (x13.product x13)).card;                   (↑x14 : ℝ) ≤ (↑x6 : ℝ) ^ (x3 / (2 : ℝ)) * (↑x8.card : ℝ) → (↑{x16 ∈ x10.product x10 | x12 x16.1 = x12 x16.2}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (5 : ℕ) := GoldbachCubicSmallDifference.collision_count_small_difference
