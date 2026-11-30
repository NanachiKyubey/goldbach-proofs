import Mathlib

open Polynomial
open scoped BigOperators

namespace GoldbachCubicQuadrupleValue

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

end GoldbachCubicQuadrupleValue

open Filter
open scoped BigOperators Topology

namespace GoldbachCubicQuadrupleValue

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

end GoldbachCubicQuadrupleValue

open Polynomial
open scoped BigOperators

namespace GoldbachCubicQuadrupleValue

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


private def remainingDefect (P : Polynomial ℤ) (z : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ :=
  (P.eval (z.1.1 : ℤ) - P.eval (z.1.2 : ℤ)) -
    (P.eval (z.2.1 : ℤ) - P.eval (z.2.2 : ℤ))

private def remainingTriples (P : Polynomial ℤ) (A : Finset ℕ) :
    Finset (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) :=
  (((A.product A).product (A.product A)).product (A.product A)).filter (fun z =>
    P.eval (z.2.1 : ℤ) - P.eval (z.2.2 : ℤ) = remainingDefect P z.1)

/-- A matching pair leaves two triples with the same value sum. -/
private theorem value_match_count (P : Polynomial ℤ) (A : Finset ℕ) :
    let B := Fintype.piFinset (fun _ : Fin 4 => A)
    let f := fun a : ℕ => P.eval (a : ℤ)
    let S := fun x : Fin 4 → ℕ => ∑ i, f (x i)
    ((B.product B).filter (fun z => S z.1 = S z.2 ∧
      ∃ i j : Fin 4, f (z.1 i) = f (z.2 j))).card ≤
      16 * ((differencePairs P A 0).card * (remainingTriples P A).card) := by
  classical
  let B := Fintype.piFinset (fun _ : Fin 4 => A)
  let f := fun a : ℕ => P.eval (a : ℤ)
  let S := fun x : Fin 4 → ℕ => ∑ i, f (x i)
  let Q := (B.product B).filter (fun z => S z.1 = S z.2)
  let family := fun t : Fin 4 × Fin 4 => Q.filter (fun z => f (z.1 t.1) = f (z.2 t.2))
  have hcover : ((B.product B).filter (fun z => S z.1 = S z.2 ∧
      ∃ i j : Fin 4, f (z.1 i) = f (z.2 j))) ⊆
        (Finset.univ : Finset (Fin 4 × Fin 4)).biUnion family := by
    intro z hz
    obtain ⟨hz, htotal, i, j, hmatch⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hz, htotal⟩, hmatch⟩⟩
  have fiber (t : Fin 4 × Fin 4) :
      (family t).card ≤ (differencePairs P A 0).card * (remainingTriples P A).card := by
    let e := Equiv.swap (0 : Fin 4) t.1
    let g := Equiv.swap (0 : Fin 4) t.2
    let lift (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
      ((z.1 (e 0), z.2 (g 0)),
        (((z.1 (e 1), z.2 (g 1)), (z.2 (g 2), z.1 (e 2))), (z.2 (g 3), z.1 (e 3))))
    have hsplit (a : Fin 4 → ℕ) (e' : Equiv.Perm (Fin 4)) : S a =
        f (a (e' 0)) + f (a (e' 1)) + (f (a (e' 2)) + f (a (e' 3))) := by
      unfold S
      rw [← Equiv.sum_comp e' (fun x => f (a x))]
      simp only [Fin.sum_univ_four]
      ring
    have hm : Set.MapsTo lift (family t : Set ((Fin 4 → ℕ) × (Fin 4 → ℕ)))
        ((differencePairs P A 0).product (remainingTriples P A) : Set _) := by
      intro z hz
      obtain ⟨hz, hp⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz, ht⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzl, hzr⟩ := Finset.mem_product.mp hz
      have ha := Fintype.mem_piFinset.mp hzl
      have hb := Fintype.mem_piFinset.mp hzr
      have hp' : f (z.1 (e 0)) = f (z.2 (g 0)) := by
        simpa [e, g, family] using hp
      rw [hsplit z.1 e, hsplit z.2 g] at ht
      apply Finset.mem_product.mpr
      constructor <;> apply Finset.mem_filter.mpr
      · refine ⟨Finset.mem_product.mpr ⟨ha _, hb _⟩, ?_⟩
        change f (z.1 (e 0)) - f (z.2 (g 0)) = 0
        exact sub_eq_zero.mpr hp'
      · refine ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨ha _, hb _⟩, Finset.mem_product.mpr ⟨hb _, ha _⟩⟩,
          Finset.mem_product.mpr ⟨hb _, ha _⟩⟩, ?_⟩
        change f (z.2 (g 3)) - f (z.1 (e 3)) =
          (f (z.1 (e 1)) - f (z.2 (g 1))) - (f (z.2 (g 2)) - f (z.1 (e 2)))
        linarith only [ht, hp']
    have hin : Function.Injective lift := by
      intro u v huv
      apply Prod.ext
      · funext q
        obtain ⟨r, rfl⟩ := e.surjective q
        fin_cases r
        · exact congrArg (fun y => y.1.1) huv
        · exact congrArg (fun y => y.2.1.1.1) huv
        · exact congrArg (fun y => y.2.1.2.2) huv
        · exact congrArg (fun y => y.2.2.2) huv
      · funext q
        obtain ⟨r, rfl⟩ := g.surjective q
        fin_cases r
        · exact congrArg (fun y => y.1.2) huv
        · exact congrArg (fun y => y.2.1.1.2) huv
        · exact congrArg (fun y => y.2.1.2.1) huv
        · exact congrArg (fun y => y.2.2.1) huv
    exact (Finset.card_le_card_of_injOn lift hm hin.injOn).trans_eq (Finset.card_product _ _)
  dsimp only
  refine (Finset.card_le_card hcover).trans ?_
  simpa using Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin 4 × Fin 4)) family
    ((differencePairs P A 0).card * (remainingTriples P A).card) (fun t _ => fiber t)

end GoldbachCubicQuadrupleValue

open GoldbachCubicQuadrupleValue

set_option maxHeartbeats 1000000 in
theorem Conjectures.Cuts.Task872ac6054f29efcaabb5fdf1 :
    ∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   have x11 : ℕ → ℤ := fun (x11 : ℕ) => Polynomial.eval (↑x11) x1;                   have x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), x11 (x12 x13);                   ↑{x13 ∈ x10.product x10 | x12 x13.1 = x12 x13.2 ∧ ∃ (x14 : Fin (4 : ℕ)) (x15 : Fin (4 : ℕ)), x11 (x13.1 x14) = x11 (x13.2 x15)}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (5 : ℕ) := by
  classical
  intro P hP ε hε
  have hd : 2 ≤ P.natDegree := by omega
  obtain ⟨C, hC, hunif⟩ := uniformly_bounded_difference_pairs P hd hε
  refine ⟨48 * (4 * C + 27), by positivity, ?_⟩
  intro M hM A hA
  let V : ℝ := coefficientBound P * (M : ℝ) ^ P.natDegree
  let E : ℝ := C * (M : ℝ) ^ ε
  let B := (A.product A).product (A.product A)
  have hV : 0 ≤ V := by dsimp [V]; positivity [coefficientBound_pos P]
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hM1 : 1 ≤ M := by omega
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hpow : 1 ≤ (M : ℝ) ^ ε := Real.one_le_rpow hMr hε.le
  have hm (a : ℕ) (ha : a ∈ A) : ‖P.eval (a : ℤ)‖ ≤ V :=
    norm_eval_le_coeff_bound P hM1 (Finset.mem_Icc.mp (hA ha)).2
  have hdiff (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A) :
      ‖P.eval (a : ℤ) - P.eval (b : ℤ)‖ ≤ V + V :=
    (norm_sub_le _ _).trans (add_le_add (hm a ha) (hm b hb))
  have hnonzero (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A)
      (hne : P.eval (a : ℤ) - P.eval (b : ℤ) ≠ 0) :
      ((differencePairs P A (P.eval (a : ℤ) - P.eval (b : ℤ))).card : ℝ) ≤ E := by
    apply hunif M hM1 A _ hne
    rw [mul_assoc]
    change ‖P.eval (a : ℤ) - P.eval (b : ℤ)‖ ≤ 4 * V
    exact (hdiff a ha b hb).trans (by linarith)
  have hzero := difference_pairs_zero_card_le P (by omega) A
  have hzero' : ((differencePairs P A 0).card : ℝ) ≤ 3 * (A.card : ℝ) := by
    rw [hP, mul_comm] at hzero
    exact_mod_cast hzero
  have hpair : ((pairEqualDiff P A).card : ℝ) ≤ (E + 9) * (A.card : ℝ) ^ 2 := by
    simpa only [hP, Nat.cast_ofNat, show (3 : ℝ) ^ 2 = 9 by norm_num] using
      pair_equal_diff_card_le P A P.natDegree E hE hzero hnonzero
  have hcardA2 : (A.product A).card = A.card ^ 2 :=
    (Finset.card_product _ _).trans (pow_two _).symm
  have hcardB : B.card = A.card ^ 4 := by
    calc
      _ = (A.product A).card * (A.product A).card := Finset.card_product _ _
      _ = _ := by rw [hcardA2]; ring
  have hcardBr : (B.card : ℝ) = (A.card : ℝ) ^ 4 := by exact_mod_cast hcardB
  have hzeroDefect : B.filter (fun t => remainingDefect P t = 0) = pairEqualDiff P A := by
    apply Finset.ext
    intro z
    simp only [pairEqualDiff, Finset.mem_filter, remainingDefect, sub_eq_zero, B]
    exact and_congr_right fun _ => eq_comm
  have htriple : ((remainingTriples P A).card : ℝ) ≤
      (B.card : ℝ) * E + ((B.filter (fun t => remainingDefect P t = 0)).card : ℝ) * (3 * (A.card : ℝ)) := by
    apply relation_card_upper P A B (remainingDefect P) (3 * (A.card : ℝ)) E (by positivity) hE _ hzero'
    intro p hp hne
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp h1
    obtain ⟨hc, hd'⟩ := Finset.mem_product.mp h2
    apply hunif M hM1 A _ hne
    rw [mul_assoc]
    change ‖remainingDefect P p‖ ≤ 4 * V
    have h := (norm_sub_le (P.eval (p.1.1 : ℤ) - P.eval (p.1.2 : ℤ))
      (P.eval (p.2.1 : ℤ) - P.eval (p.2.2 : ℤ))).trans
      (add_le_add (hdiff _ ha _ hb) (hdiff _ hc _ hd'))
    calc
      _ ≤ (V + V) + (V + V) := h
      _ = _ := by ring
  have hcardA : (A.card : ℝ) ^ 3 ≤ (A.card : ℝ) ^ 4 := by
    by_cases hzero : A.card = 0
    · simp [hzero]
    · exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ A.card by omega)) (by decide)
  have htriple' : ((remainingTriples P A).card : ℝ) ≤
      (4 * C + 27) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
    calc
      _ ≤ (B.card : ℝ) * E + ((pairEqualDiff P A).card : ℝ) * (3 * (A.card : ℝ)) := by
        rw [← hzeroDefect]; exact htriple
      _ ≤ (A.card : ℝ) ^ 4 * E + ((E + 9) * (A.card : ℝ) ^ 2) * (3 * (A.card : ℝ)) := by
        rw [hcardBr]; gcongr
      _ = (A.card : ℝ) ^ 4 * E + 3 * (E + 9) * (A.card : ℝ) ^ 3 := by ring
      _ ≤ (A.card : ℝ) ^ 4 * E + 3 * (E + 9) * (A.card : ℝ) ^ 4 := by gcongr
      _ = (4 * E + 27) * (A.card : ℝ) ^ 4 := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp only [E]
        nlinarith only [hpow]
  dsimp only
  calc
    _ ≤ 16 * (((differencePairs P A 0).card : ℝ) * (remainingTriples P A).card) := by
      exact_mod_cast value_match_count P A
    _ ≤ 16 * ((3 * (A.card : ℝ)) * ((4 * C + 27) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4)) := by
      gcongr
    _ = _ := by ring
