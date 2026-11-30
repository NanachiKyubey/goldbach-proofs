import Mathlib

/-!
For every real exponent above one the eighth moment of a degree at least three polynomial over an
arbitrary support A in [1,M] is at most C M^ε |A|^4, so the stated restricted count is too.

Write an equal-sums octuple as x-x'+a+b = y-y'+c+d on polynomial values. Cauchy-Schwarz over the
index difference h = x-x' costs a factor 2M+1 and forces x-x' = y-y'. The remaining equation is a
second difference of P equal to V = P(c)+P(d)-P(a)-P(b). If V is nonzero, both shifts divide V, and
the remaining variable is a root of a nonconstant second difference. If V is zero, the fourth-moment
bound applies. This is the support-sumset argument recorded (Theorem A) in discussion 5542 of
CGandGameEngineLearner/goldbach-proofs, carried out here as a finite count.

The same argument was verified for L-goldbach-cut-847cdd5730c0408d2fb6a5df by the same contributor; here it is
extended to degree three. The divisor growth estimate is adapted from Conjectures.Goldbach.CubicFixedLinearDefect, which in
turn credits the verified B13 far-inner arithmetic cuts (goldbach-proofs PR 2468, Apache-2.0).
-/

namespace Taskffc9a9Aux
open Finset Filter Asymptotics
open scoped BigOperators Topology

theorem divisorPower (K : ℕ) (hK : 0<K) :
    ∃ C : ℝ,1≤C ∧ ∀ n : ℕ, 0<n → (n.divisors.card:ℝ)^K ≤ C*n := by
  have hl := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) K (by norm_num : (1:ℝ)<2)).bound (by norm_num : (0:ℝ)<1)
  obtain ⟨E,hE⟩ := eventually_atTop.mp hl
  let c : ℝ := (2:ℝ)^K*((E:ℝ)+1)^K
  have hc : 1≤c := by
    dsimp [c]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) E]))
  have small (e : ℕ) : ((e:ℝ)+1)^K ≤ c*(2:ℝ)^e := by
    by_cases he : e<E
    · have hle : ((e:ℝ)+1)^K ≤ ((E:ℝ)+1)^K := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show e+1≤E+1 by omega)) _
      have h2 : (1:ℝ)≤2^K := one_le_pow₀ (by norm_num)
      have h3 : (1:ℝ)≤2^e := one_le_pow₀ (by norm_num)
      exact hle.trans ((le_mul_of_one_le_left (by positivity) h2).trans (le_mul_of_one_le_right (by positivity) h3))
    · have hs := hE (e+1) (by omega)
      simp only [Real.norm_eq_abs, Nat.cast_add, Nat.cast_one, abs_of_nonneg (pow_nonneg (by positivity : 0 ≤ (e : ℝ) + 1) K), one_mul, pow_succ] at hs
      rw [abs_of_nonneg (by positivity)] at hs
      have hK1 : (2:ℝ)≤2^K := by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hK)
      have hE1 : (1:ℝ)≤((E:ℝ)+1)^K := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) E])
      have hc2 : (2:ℝ)≤c := hK1.trans (le_mul_of_one_le_right (by positivity) hE1)
      exact hs.trans (by nlinarith [mul_le_mul_of_nonneg_right hc2 (by positivity : 0≤(2:ℝ)^e)])
  let P : ℕ := 2^K
  refine ⟨c^P,one_le_pow₀ hc,?_⟩
  intro n hn
  have hprod : (∏ p ∈ n.primeFactors,(p:ℝ)^(n.factorization p))=n := by
    exact_mod_cast (by simpa [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne' :
      (∏ p ∈ n.primeFactors,p^(n.factorization p))=n)
  have hlocal (p : ℕ) (hp : p∈n.primeFactors) :
      ((n.factorization p:ℝ)+1)^K ≤ (if p<P then c else 1)*(p:ℝ)^(n.factorization p) := by
    have h2 : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs with h
    · exact (small _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h2 _) (by linarith))
    · rw [one_mul]
      have he : ∀ e : ℕ,(e:ℝ)+1 ≤ (2:ℝ)^e := by
        intro e; induction e with
        | zero => norm_num
        | succ e ih => push_cast; rw [pow_succ]; linarith [show (0:ℝ)≤e by positivity]
      calc
        _ ≤ ((2:ℝ)^n.factorization p)^K := pow_le_pow_left₀ (by positivity) (he _) _
        _ = ((2:ℝ)^K)^n.factorization p := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show 2^K≤p by omega)) _
  have hcount : ((n.primeFactors.filter (·<P)).card)≤P := by
    have : n.primeFactors.filter (·<P)⊆range P := fun _ h => mem_range.mpr (mem_filter.mp h).2
    simpa using card_le_card this
  have hfactor : (∏ p ∈ n.primeFactors, if p<P then c else 1)≤c^P := by
    rw [←prod_filter,prod_const]; exact pow_le_pow_right₀ hc hcount
  rw [Nat.card_divisors hn.ne',Nat.cast_prod,←prod_pow]
  simp only [Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p<P then c else 1)*(p:ℝ)^(n.factorization p) :=
      prod_le_prod₀ (fun _ _ => by positivity) hlocal
    _ ≤ _ := by rw [prod_mul_distrib,hprod]; exact mul_le_mul_of_nonneg_right hfactor (by positivity)

theorem divisor_envelope (k : ℕ) (hk : 0 < k) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n m : ℕ, m ≤ n →
    (m.divisors.card : ℝ) ≤ C * (n : ℝ) ^ (1 / (k : ℝ) : ℝ) := by
  obtain ⟨C, CLower, estimate⟩ := divisorPower k hk
  let p : ℝ := 1 / (k : ℝ)
  have CNonnegative : 0 ≤ C := zero_le_one.trans CLower
  refine ⟨C ^ p, Real.one_le_rpow CLower (by unfold p; positivity), fun n m upper => ?_⟩
  by_cases mPositive : 0 < m
  · have mReal : (m : ℝ) ≤ n := by exact_mod_cast upper
    have standard := (estimate m mPositive).trans (mul_le_mul_of_nonneg_left mReal CNonnegative)
    have powered := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg m.divisors.card) k) standard
      (show 0 ≤ p by dsimp [p]; positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m.divisors.card),
      Real.mul_rpow CNonnegative (Nat.cast_nonneg n)] at powered
    have kReal : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have kp : (k : ℝ) * p = 1 := by unfold p; field_simp
    rw [kp, Real.rpow_one] at powered
    exact powered
  · have mZero : m = 0 := by omega
    subst m
    simp only [Nat.divisors_zero, Finset.card_empty, Nat.cast_zero]
    positivity

/-! ### Signed divisors -/

def sdiv (V : ℤ) : Finset ℤ :=
  V.natAbs.divisors.image (fun n : ℕ => (n : ℤ)) ∪
    V.natAbs.divisors.image (fun n : ℕ => -(n : ℤ))

theorem card_sdiv_le (V : ℤ) : (sdiv V).card ≤ 2 * V.natAbs.divisors.card := by
  unfold sdiv
  refine (card_union_le _ _).trans ?_
  have h1 := card_image_le (s := V.natAbs.divisors) (f := fun n : ℕ => (n : ℤ))
  have h2 := card_image_le (s := V.natAbs.divisors) (f := fun n : ℕ => -(n : ℤ))
  omega

theorem mem_sdiv {V z : ℤ} (hV : V ≠ 0) (hz : z ∣ V) : z ∈ sdiv V := by
  have h : z.natAbs ∈ V.natAbs.divisors :=
    Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hz, Int.natAbs_ne_zero.mpr hV⟩
  unfold sdiv
  rw [mem_union, mem_image, mem_image]
  rcases Int.natAbs_eq z with hh | hh
  · exact Or.inl ⟨_, h, hh.symm⟩
  · exact Or.inr ⟨_, h, hh.symm⟩

/-! ### Differences of polynomials -/

noncomputable def dif (r : ℤ) (f : Polynomial ℤ) : Polynomial ℤ := Polynomial.taylor r f - f

theorem eval_dif (r : ℤ) (f : Polynomial ℤ) (x : ℤ) :
    (dif r f).eval x = f.eval (x + r) - f.eval x := by
  simp [dif, Polynomial.taylor_eval, add_comm]

theorem natDegree_dif_le (r : ℤ) (f : Polynomial ℤ) : (dif r f).natDegree ≤ f.natDegree := by
  unfold dif
  refine (Polynomial.natDegree_sub_le _ _).trans ?_
  simp

theorem le_natDegree_dif {r : ℤ} (hr : r ≠ 0) {f : Polynomial ℤ} {n : ℕ}
    (hn : f.natDegree = n + 1) : n ≤ (dif r f).natDegree := by
  apply Polynomial.le_natDegree_of_ne_zero
  have hlead : f.coeff (n + 1) ≠ 0 := by
    rw [← hn]
    exact Polynomial.leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hn)
  have hc : (Polynomial.taylor r f).coeff n = f.coeff n + (n + 1) * f.coeff (n + 1) * r := by
    rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_apply, Polynomial.sum_over_range' _ _ (n + 2) (by omega)]
    · rw [Polynomial.eval_finsetSum, sum_range_succ, sum_range_succ]
      have hz : ∑ i ∈ range n, Polynomial.eval r
          (Polynomial.monomial (i - n) ((i.choose n : ℤ) * f.coeff i)) = 0 := by
        apply sum_eq_zero
        intro i hi
        simp [Nat.choose_eq_zero_of_lt (mem_range.mp hi)]
      rw [hz]
      simp [Polynomial.eval_monomial]
    · intro i; simp
  have : (dif r f).coeff n = (n + 1) * f.coeff (n + 1) * r := by
    simp [dif, hc]
  rw [this]
  have h1 : ((n : ℤ) + 1) ≠ 0 := by positivity
  exact mul_ne_zero (mul_ne_zero h1 hlead) hr

theorem card_level_le (B : Finset ℤ) (f : Polynomial ℤ) (hf : 1 ≤ f.natDegree) (v : ℤ) :
    (B.filter (fun x => f.eval x = v)).card ≤ f.natDegree := by
  classical
  have hne : f - Polynomial.C v ≠ 0 := by
    intro h
    have : (f - Polynomial.C v).natDegree = f.natDegree := Polynomial.natDegree_sub_C
    rw [h] at this
    simp at this
    omega
  calc
    _ ≤ (f - Polynomial.C v).roots.toFinset.card := by
      apply card_le_card
      intro x hx
      rw [mem_filter] at hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
      simp [Polynomial.IsRoot, hx.2]
    _ ≤ Multiset.card (f - Polynomial.C v).roots := Multiset.toFinset_card_le _
    _ ≤ (f - Polynomial.C v).natDegree := Polynomial.card_roots' _
    _ = f.natDegree := Polynomial.natDegree_sub_C

/-! ### Cauchy-Schwarz on fibers -/

theorem pair_card {α γ : Type*} [DecidableEq α] [DecidableEq γ] (s : Finset α) (F : α → γ)
    (T : Finset γ) (hT : ∀ t ∈ s, F t ∈ T) :
    ((s ×ˢ s).filter (fun p => F p.1 = F p.2)).card =
      ∑ v ∈ T, (s.filter (fun t => F t = v)).card ^ 2 := by
  rw [card_eq_sum_card_fiberwise (f := fun p : α × α => F p.1) (t := T)]
  · apply sum_congr rfl
    intro v _
    rw [sq, ← card_product]
    congr 1
    ext p
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨h1, h4⟩, h2, h3 ▸ h4⟩
    · rintro ⟨⟨h1, h4⟩, h2, h3⟩
      exact ⟨⟨⟨h1, h2⟩, h4.trans h3.symm⟩, h4⟩
  · intro p hp
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hp
    exact hT _ hp.1.1

theorem cauchy_count {α : Type*} [DecidableEq α] (s : Finset α) (w g : α → ℤ) (H : Finset ℤ)
    (hg : ∀ t ∈ s, g t ∈ H) :
    ((s ×ˢ s).filter (fun p => w p.1 = w p.2)).card ≤
      H.card * ((s ×ˢ s).filter (fun p => w p.1 = w p.2 ∧ g p.1 = g p.2)).card := by
  have e1 := pair_card s w (s.image w) (fun t ht => mem_image_of_mem _ ht)
  have e2 := pair_card s (fun t => (w t, g t)) (s.image w ×ˢ H)
    (fun t ht => mem_product.mpr ⟨mem_image_of_mem _ ht, hg t ht⟩)
  simp only [Prod.mk.injEq] at e2
  rw [e1, e2, sum_product, mul_sum]
  apply sum_le_sum
  intro v _
  have hsplit : (s.filter (fun t => w t = v)).card =
      ∑ h ∈ H, (s.filter (fun t => w t = v ∧ g t = h)).card := by
    rw [card_eq_sum_card_fiberwise (f := g) (t := H)]
    · simp only [filter_filter]
    · intro t ht
      simp only [coe_filter, Set.mem_ofPred_eq] at ht
      exact hg t ht.1
  rw [hsplit]
  exact sq_sum_le_card_mul_sum_sq

/-! ### The counts -/

section Count
variable (P : Polynomial ℤ) (B : Finset ℤ) (T : ℕ)

abbrev Q4 := ℤ × ℤ × ℤ × ℤ

def quads : Finset Q4 := B ×ˢ B ×ˢ B ×ˢ B

theorem mem_quads {q : Q4} : q ∈ quads B ↔ q.1 ∈ B ∧ q.2.1 ∈ B ∧ q.2.2.1 ∈ B ∧ q.2.2.2 ∈ B := by
  simp [quads]

/-- quadruples with P a + P b = P c + P d, stored as (a,b,c,d) -/
def four : Finset Q4 := (quads B).filter
  (fun q => P.eval q.1 + P.eval q.2.1 = P.eval q.2.2.1 + P.eval q.2.2.2)

theorem four_le (hP : 3 ≤ P.natDegree)
    (hT : ∀ b ∈ B, ∀ d ∈ B, P.eval d - P.eval b ≠ 0 → (sdiv (P.eval d - P.eval b)).card ≤ T) :
    (four P B).card ≤ (P.natDegree ^ 2 + P.natDegree * T) * B.card ^ 2 := by
  classical
  set D := P.natDegree with hD
  have hsplit := card_filter_add_card_filter_not (s := four P B)
    (p := fun q => P.eval q.2.1 = P.eval q.2.2.2)
  have h1 : ((four P B).filter (fun q => P.eval q.2.1 = P.eval q.2.2.2)).card ≤
      D ^ 2 * (B ×ˢ B).card := by
    apply card_le_mul_card_image_of_maps_to (f := fun q : Q4 => (q.1, q.2.1))
    · intro q hq
      simp only [coe_filter, four, mem_filter, Set.mem_ofPred_eq, mem_quads] at hq
      simp only [mem_product]
      exact ⟨hq.1.1.1, hq.1.1.2.1⟩
    · rintro ⟨a, b⟩ _
      calc
        _ ≤ ((B.filter (fun x => P.eval x = P.eval a)) ×ˢ
              (B.filter (fun x => P.eval x = P.eval b))).card := by
          apply card_le_card_of_injOn (fun q : Q4 => (q.2.2.1, q.2.2.2))
          · rintro ⟨a', b', c, d⟩ hq
            simp only [coe_filter, four, mem_filter, Set.mem_ofPred_eq, mem_quads,
              Prod.mk.injEq] at hq
            obtain ⟨⟨⟨⟨_, _, hc, hd⟩, he⟩, hbd⟩, rfl, rfl⟩ := hq
            simp only [coe_product, Set.mem_prod, mem_coe, mem_filter]
            exact ⟨⟨hc, by linarith⟩, hd, hbd.symm⟩
          · rintro ⟨a1, b1, c1, d1⟩ h1 ⟨a2, b2, c2, d2⟩ h2 h
            simp only [coe_filter, Set.mem_ofPred_eq, Prod.mk.injEq] at h1 h2 h
            obtain ⟨_, rfl, rfl⟩ := h1
            obtain ⟨_, rfl, rfl⟩ := h2
            simp [h.1, h.2]
        _ ≤ D ^ 2 := by
          rw [card_product, sq]
          exact Nat.mul_le_mul (card_level_le B P (by omega) _) (card_level_le B P (by omega) _)
  have h2 : ((four P B).filter (fun q => ¬ P.eval q.2.1 = P.eval q.2.2.2)).card ≤
      (D * T) * (B ×ˢ B).card := by
    apply card_le_mul_card_image_of_maps_to (f := fun q : Q4 => (q.2.1, q.2.2.2))
    · intro q hq
      simp only [coe_filter, four, mem_filter, Set.mem_ofPred_eq, mem_quads] at hq
      simp only [mem_product]
      exact ⟨hq.1.1.2.1, hq.1.1.2.2.2⟩
    · rintro ⟨b, d⟩ hbd0
      rw [mem_product] at hbd0
      by_cases hV : P.eval d - P.eval b = 0
      · have : ((four P B).filter (fun q => ¬ P.eval q.2.1 = P.eval q.2.2.2)).filter
            (fun q : Q4 => (q.2.1, q.2.2.2) = (b, d)) = ∅ := by
          apply filter_eq_empty_iff.mpr
          rintro ⟨a', b', c, d'⟩ hq h
          simp only [mem_filter, Prod.mk.injEq] at hq h
          obtain ⟨rfl, rfl⟩ := h
          exact hq.2 (by linarith)
        rw [this]
        simp
      · refine le_trans ?_ (Nat.mul_le_mul_left D (hT b hbd0.1 d hbd0.2 hV))
        apply card_le_mul_card_image_of_maps_to (f := fun q : Q4 => q.1 - q.2.2.1)
        · rintro ⟨a, b', c, d'⟩ hq
          simp only [coe_filter, four, mem_filter, Set.mem_ofPred_eq, Prod.mk.injEq] at hq
          obtain ⟨⟨⟨_, he⟩, _⟩, rfl, rfl⟩ := hq
          apply mem_coe.mpr
          apply mem_sdiv hV
          have := Polynomial.sub_dvd_eval_sub a c P
          rwa [show P.eval a - P.eval c = P.eval d' - P.eval b' by linarith] at this
        · intro h _
          by_cases hh : h = 0
          · refine le_of_eq_of_le (card_eq_zero.mpr ?_) (Nat.zero_le _)
            apply filter_eq_empty_iff.mpr
            rintro ⟨a, b', c, d'⟩ hq h'
            simp only [four, mem_filter, Prod.mk.injEq] at hq h'
            obtain ⟨⟨⟨_, he⟩, hne⟩, _, _⟩ := hq
            have : a = c := by linarith
            subst this
            exact hne (by linarith)
          · refine le_trans ?_ ((card_level_le B (dif h P)
              (by obtain ⟨n, hn⟩ : ∃ n, P.natDegree = n + 1 := ⟨D - 1, by omega⟩
                  have := le_natDegree_dif hh hn
                  omega) (P.eval d - P.eval b)).trans (natDegree_dif_le h P))
            apply card_le_card_of_injOn (fun q : Q4 => q.2.2.1)
            · rintro ⟨a, b', c, d'⟩ hq
              simp only [coe_filter, four, mem_filter, Set.mem_ofPred_eq, mem_quads,
                Prod.mk.injEq] at hq
              obtain ⟨⟨⟨⟨⟨_, _, hc, _⟩, he⟩, _⟩, rfl, rfl⟩, hac⟩ := hq
              simp only [mem_coe, mem_filter, eval_dif]
              refine ⟨hc, ?_⟩
              rw [show c + h = a by linarith]
              linarith
            · rintro ⟨a1, b1, c1, d1⟩ h1 ⟨a2, b2, c2, d2⟩ h2 h'
              simp only [coe_filter, Set.mem_ofPred_eq, mem_filter, Prod.mk.injEq] at h1 h2 h'
              obtain ⟨⟨_, rfl, rfl⟩, e1⟩ := h1
              obtain ⟨⟨_, rfl, rfl⟩, e2⟩ := h2
              subst h'
              simp only [Prod.mk.injEq, and_self, and_true]
              linarith
  rw [card_product] at h1 h2
  calc
    _ = _ := hsplit.symm
    _ ≤ D ^ 2 * (B.card * B.card) + D * T * (B.card * B.card) := Nat.add_le_add h1 h2
    _ = _ := by ring

def wt (q : Q4) : ℤ := P.eval q.1 - P.eval q.2.1 + P.eval q.2.2.1 + P.eval q.2.2.2
def gp (q : Q4) : ℤ := q.1 - q.2.1

def energy : Finset (Q4 × Q4) := (quads B ×ˢ quads B).filter
  (fun p => wt P p.1 = wt P p.2 ∧ gp p.1 = gp p.2)

/-- the four free variables -/
def rest (p : Q4 × Q4) : Q4 := (p.1.2.2.1, p.1.2.2.2, p.2.2.2.1, p.2.2.2.2)

theorem mem_energy {p : Q4 × Q4} : p ∈ energy P B ↔
    (p.1 ∈ quads B ∧ p.2 ∈ quads B) ∧ wt P p.1 = wt P p.2 ∧ gp p.1 = gp p.2 := by
  simp [energy]

theorem energy_le (hP : 3 ≤ P.natDegree)
    (hT : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B,
      P.eval c + P.eval d - P.eval a - P.eval b ≠ 0 →
        (sdiv (P.eval c + P.eval d - P.eval a - P.eval b)).card ≤ T) :
    (energy P B).card ≤ (2 + P.natDegree) * ((four P B).card * B.card ^ 2) +
      (P.natDegree * T ^ 2) * B.card ^ 4 := by
  classical
  set D := P.natDegree with hD
  let S1 := (energy P B).filter (fun p => p.1.1 = p.1.2.1)
  let S2 := (energy P B).filter (fun p => p.1.2.1 = p.2.2.1)
  let S3 := (energy P B).filter (fun p => p.1.1 ≠ p.1.2.1 ∧ p.1.2.1 ≠ p.2.2.1 ∧ rest p ∈ four P B)
  let S4 := (energy P B).filter (fun p => p.1.1 ≠ p.1.2.1 ∧ p.1.2.1 ≠ p.2.2.1 ∧ rest p ∉ four P B)
  have mS1 : ∀ p, p ∈ S1 ↔ p ∈ energy P B ∧ p.1.1 = p.1.2.1 := fun p => mem_filter
  have mS2 : ∀ p, p ∈ S2 ↔ p ∈ energy P B ∧ p.1.2.1 = p.2.2.1 := fun p => mem_filter
  have mS3 : ∀ p, p ∈ S3 ↔ p ∈ energy P B ∧ p.1.1 ≠ p.1.2.1 ∧ p.1.2.1 ≠ p.2.2.1 ∧
    rest p ∈ four P B := fun p => mem_filter
  have mS4 : ∀ p, p ∈ S4 ↔ p ∈ energy P B ∧ p.1.1 ≠ p.1.2.1 ∧ p.1.2.1 ≠ p.2.2.1 ∧
    rest p ∉ four P B := fun p => mem_filter
  have hcov : energy P B ⊆ ((S1 ∪ S2) ∪ S3) ∪ S4 := by
    intro p hp
    simp only [mem_union, mS1, mS2, mS3, mS4]
    by_cases a1 : p.1.1 = p.1.2.1
    · exact Or.inl (Or.inl (Or.inl ⟨hp, a1⟩))
    by_cases a2 : p.1.2.1 = p.2.2.1
    · exact Or.inl (Or.inl (Or.inr ⟨hp, a2⟩))
    by_cases a3 : rest p ∈ four P B
    · exact Or.inl (Or.inr ⟨hp, a1, a2, a3⟩)
    · exact Or.inr ⟨hp, a1, a2, a3⟩
  have b1 : S1.card ≤ ((four P B) ×ˢ (B ×ˢ B)).card := by
    apply card_le_card_of_injOn (fun p => (rest p, (p.1.2.1, p.2.2.1)))
    · rintro ⟨⟨x', x, a, b⟩, ⟨y', y, c, d⟩⟩ hp
      simp only [mS1, mem_coe, coe_filter, Set.mem_ofPred_eq, mem_energy, mem_quads, wt, gp] at hp
      obtain ⟨⟨⟨⟨_, hx, ha, hb⟩, _, hy, hc, hd⟩, hw, hg⟩, rfl⟩ := hp
      have : y' = y := by linarith
      subst this
      simp only [coe_product, Set.mem_prod, mem_coe, four, rest, mem_filter, mem_quads]
      exact ⟨⟨⟨ha, hb, hc, hd⟩, by linarith⟩, hx, hy⟩
    · rintro ⟨⟨x1, x2, x3, x4⟩, ⟨x5, x6, x7, x8⟩⟩ hp ⟨⟨y1, y2, y3, y4⟩, ⟨y5, y6, y7, y8⟩⟩ hq h
      simp only [mS1, mem_coe, coe_filter, Set.mem_ofPred_eq, mem_energy, gp] at hp hq
      simp only [rest, Prod.mk.injEq] at h
      obtain ⟨⟨_, _, hg⟩, e⟩ := hp
      obtain ⟨⟨_, _, hg'⟩, e'⟩ := hq
      simp only [Prod.mk.injEq]
      obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := h
      exact ⟨⟨by linarith, h5, h1, h2⟩, by linarith, h6, h3, h4⟩
  have b2 : S2.card ≤ ((four P B) ×ˢ (B ×ˢ B)).card := by
    apply card_le_card_of_injOn (fun p => (rest p, (p.1.1, p.1.2.1)))
    · rintro ⟨⟨x', x, a, b⟩, ⟨y', y, c, d⟩⟩ hp
      simp only [mS2, mem_coe, coe_filter, Set.mem_ofPred_eq, mem_energy, mem_quads, wt, gp] at hp
      obtain ⟨⟨⟨⟨hx', hx, ha, hb⟩, _, hy, hc, hd⟩, hw, hg⟩, rfl⟩ := hp
      have : x' = y' := by linarith
      subst this
      simp only [coe_product, Set.mem_prod, mem_coe, four, rest, mem_filter, mem_quads]
      exact ⟨⟨⟨ha, hb, hc, hd⟩, by linarith⟩, hx', hx⟩
    · rintro ⟨⟨x1, x2, x3, x4⟩, ⟨x5, x6, x7, x8⟩⟩ hp ⟨⟨y1, y2, y3, y4⟩, ⟨y5, y6, y7, y8⟩⟩ hq h
      simp only [mS2, mem_coe, coe_filter, Set.mem_ofPred_eq, mem_energy, gp] at hp hq
      simp only [rest, Prod.mk.injEq] at h
      obtain ⟨⟨_, _, hg⟩, e⟩ := hp
      obtain ⟨⟨_, _, hg'⟩, e'⟩ := hq
      simp only [Prod.mk.injEq]
      obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := h
      exact ⟨⟨h5, h6, h1, h2⟩, by linarith, by linarith, h3, h4⟩
  have b3 : S3.card ≤ D * ((four P B) ×ˢ (B ×ˢ B)).card := by
    apply card_le_mul_card_image_of_maps_to (f := fun p => (rest p, (p.1.1, p.1.2.1)))
    · rintro p hp
      simp only [mS3, mem_coe, coe_filter, Set.mem_ofPred_eq, mem_energy, mem_quads] at hp
      simp only [mem_product]
      exact ⟨hp.2.2.2, hp.1.1.1.1, hp.1.1.1.2.1⟩
    · rintro ⟨r, x', x⟩ _
      by_cases hh : x' - x = 0
      · refine le_of_eq_of_le (card_eq_zero.mpr ?_) (Nat.zero_le _)
        apply filter_eq_empty_iff.mpr
        intro p hp h
        simp only [mS3, mem_coe, mem_filter, Prod.mk.injEq] at hp h
        apply hp.2.1
        rw [h.2.1, h.2.2]
        linarith
      · refine le_trans ?_ ((card_level_le B (dif (x' - x) P)
          (by obtain ⟨n, hn⟩ : ∃ n, P.natDegree = n + 1 := ⟨D - 1, by omega⟩
              have := le_natDegree_dif hh hn
              omega) (P.eval x' - P.eval x)).trans (natDegree_dif_le _ P))
        apply card_le_card_of_injOn (fun p => p.2.2.1)
        · rintro ⟨⟨x1', x1, a, b⟩, ⟨y', y, c, d⟩⟩ hp
          simp only [mS3, mem_coe, coe_filter, Set.mem_ofPred_eq, mem_filter, mem_energy, mem_quads, wt, gp,
            rest, four, Prod.mk.injEq] at hp
          obtain ⟨⟨⟨⟨_, _, hy, _, _⟩, hw, hg⟩, _, _, _, h4⟩, _, rfl, rfl⟩ := hp
          simp only [mem_coe, mem_filter, eval_dif]
          refine ⟨hy, ?_⟩
          rw [show y + (x1' - x1) = y' by linarith]
          linarith
        · rintro ⟨⟨x1, x2, x3, x4⟩, ⟨x5, x6, x7, x8⟩⟩ hp ⟨⟨y1, y2, y3, y4⟩, ⟨y5, y6, y7, y8⟩⟩ hq h
          simp only [mS3, mem_coe, coe_filter, Set.mem_ofPred_eq, mem_filter, mem_energy, gp, rest,
            Prod.mk.injEq] at hp hq h
          obtain ⟨⟨⟨_, _, hg⟩, _⟩, hr, e1, e2⟩ := hp
          obtain ⟨⟨⟨_, _, hg'⟩, _⟩, hr', e1', e2'⟩ := hq
          have hrr := hr.trans hr'.symm
          simp only [Prod.mk.injEq] at hrr
          obtain ⟨h1, h2, h3, h4⟩ := hrr
          simp only [Prod.mk.injEq]
          exact ⟨⟨by linarith, by linarith, h1, h2⟩, by linarith, h, h3, h4⟩
  have b4 : S4.card ≤ (D * T ^ 2) * (quads B).card := by
    apply card_le_mul_card_image_of_maps_to (f := rest)
    · rintro p hp
      simp only [mS4, mem_coe, coe_filter, Set.mem_ofPred_eq, mem_energy, mem_quads] at hp
      simp only [rest, mem_coe, mem_quads]
      exact ⟨hp.1.1.1.2.2.1, hp.1.1.1.2.2.2, hp.1.1.2.2.2.1, hp.1.1.2.2.2.2⟩
    · rintro ⟨a, b, c, d⟩ hr
      rw [mem_quads] at hr
      set V := P.eval c + P.eval d - P.eval a - P.eval b with hVdef
      by_cases hV : V = 0
      · refine le_of_eq_of_le (card_eq_zero.mpr ?_) (Nat.zero_le _)
        apply filter_eq_empty_iff.mpr
        intro p hp h
        simp only [mS4, mem_coe, mem_filter] at hp
        apply hp.2.2.2
        rw [h]
        simp only [four, mem_filter, mem_quads]
        exact ⟨hr, by linarith⟩
      · have hTV := hT a hr.1 b hr.2.1 c hr.2.2.1 d hr.2.2.2 hV
        refine le_trans ?_ (show D * (sdiv V ×ˢ sdiv V).card ≤ D * T ^ 2 by
          rw [card_product, sq]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hTV hTV))
        apply card_le_mul_card_image_of_maps_to
          (f := fun p : Q4 × Q4 => (p.1.1 - p.1.2.1, p.2.2.1 - p.1.2.1))
        · rintro ⟨⟨x', x, a', b'⟩, ⟨y', y, c', d'⟩⟩ hp
          simp only [mS4, mem_coe, coe_filter, Set.mem_ofPred_eq, mem_filter, mem_energy, wt, gp, rest,
            Prod.mk.injEq] at hp
          obtain ⟨⟨⟨_, hw, hg⟩, _⟩, rfl, rfl, rfl, rfl⟩ := hp
          simp only [mem_product]
          constructor
          · apply mem_sdiv hV
            have k1 := Polynomial.sub_dvd_eval_sub x' x P
            have k2 := Polynomial.sub_dvd_eval_sub y' y P
            rw [← hg] at k2
            have := dvd_sub k1 k2
            rwa [show P.eval x' - P.eval x - (P.eval y' - P.eval y) = V by
              rw [hVdef]; linarith] at this
          · apply mem_sdiv hV
            have k1 := Polynomial.sub_dvd_eval_sub y x P
            have k2 := Polynomial.sub_dvd_eval_sub y' x' P
            rw [show y' - x' = y - x by linarith] at k2
            have := dvd_sub k1 k2
            rwa [show P.eval y - P.eval x - (P.eval y' - P.eval x') = V by
              rw [hVdef]; linarith] at this
        · rintro ⟨h, k⟩ _
          by_cases hhk : h = 0 ∨ k = 0
          · refine le_of_eq_of_le (card_eq_zero.mpr ?_) (Nat.zero_le _)
            apply filter_eq_empty_iff.mpr
            intro p hp hp'
            simp only [mS4, mem_coe, mem_filter, Prod.mk.injEq] at hp hp'
            rcases hhk with h0 | h0
            · exact hp.1.2.1 (by linarith [hp'.1])
            · exact hp.1.2.2.1 (by linarith [hp'.2])
          · push Not at hhk
            obtain ⟨n, hn⟩ : ∃ n, P.natDegree = n + 2 := ⟨D - 2, by omega⟩
            have d1 : n + 1 ≤ (dif h P).natDegree := le_natDegree_dif hhk.1 hn
            obtain ⟨m, hm⟩ : ∃ m, (dif h P).natDegree = m + 1 :=
              ⟨(dif h P).natDegree - 1, by omega⟩
            have d2 := le_natDegree_dif hhk.2 hm
            refine le_trans ?_ ((card_level_le B (dif k (dif h P)) (by omega) (-V)).trans
              ((natDegree_dif_le _ _).trans (natDegree_dif_le _ _)))
            apply card_le_card_of_injOn (fun p => p.1.2.1)
            · rintro ⟨⟨x', x, a', b'⟩, ⟨y', y, c', d'⟩⟩ hp
              simp only [mS4, mem_coe, coe_filter, Set.mem_ofPred_eq, mem_filter, mem_energy, mem_quads,
                wt, gp, rest, Prod.mk.injEq] at hp
              obtain ⟨⟨⟨⟨⟨⟨_, hx, _⟩, _⟩, hw, hg⟩, _⟩, rfl, rfl, rfl, rfl⟩, e1, e2⟩ := hp
              simp only [mem_coe, mem_filter, eval_dif]
              refine ⟨hx, ?_⟩
              rw [show x + k + h = y' by linarith, show x + k = y by linarith,
                show x + h = x' by linarith, hVdef]
              linarith
            · rintro ⟨⟨x1, x2, x3, x4⟩, ⟨x5, x6, x7, x8⟩⟩ hp
                ⟨⟨y1, y2, y3, y4⟩, ⟨y5, y6, y7, y8⟩⟩ hq hh
              simp only [mS4, mem_coe, coe_filter, Set.mem_ofPred_eq, mem_filter, mem_energy, gp, rest,
                Prod.mk.injEq] at hp hq hh
              obtain ⟨⟨⟨⟨_, _, hg⟩, _⟩, h1, h2, h3, h4⟩, e1, e2⟩ := hp
              obtain ⟨⟨⟨⟨_, _, hg'⟩, _⟩, h1', h2', h3', h4'⟩, e1', e2'⟩ := hq
              simp only [Prod.mk.injEq]
              exact ⟨⟨by linarith, hh, by linarith, by linarith⟩,
                by linarith, by linarith, by linarith, by linarith⟩
  have hq : (quads B).card = B.card ^ 4 := by
    simp only [quads, card_product]; ring
  rw [hq] at b4
  simp only [card_product] at b1 b2 b3
  calc
    _ ≤ (((S1 ∪ S2) ∪ S3) ∪ S4).card := card_le_card hcov
    _ ≤ S1.card + S2.card + S3.card + S4.card := by
      have u1 := card_union_le ((S1 ∪ S2) ∪ S3) S4
      have u2 := card_union_le (S1 ∪ S2) S3
      have u3 := card_union_le S1 S2
      omega
    _ ≤ (four P B).card * (B.card * B.card) + (four P B).card * (B.card * B.card) +
        D * ((four P B).card * (B.card * B.card)) + D * T ^ 2 * B.card ^ 4 := by
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add b1 b2) b3) b4
    _ = _ := by ring

end Count

/-- Combined count with a uniform signed divisor bound. -/
theorem eighth_le (P : Polynomial ℤ) (hP : 3 ≤ P.natDegree) (B : Finset ℤ) (M T : ℕ)
    (hM : 1 ≤ M) (hT1 : 1 ≤ T) (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ (M : ℤ))
    (hT : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B,
      P.eval c + P.eval d - P.eval a - P.eval b ≠ 0 →
        (sdiv (P.eval c + P.eval d - P.eval a - P.eval b)).card ≤ T) :
    ((quads B ×ˢ quads B).filter (fun p => wt P p.1 = wt P p.2)).card ≤
      (21 * P.natDegree ^ 3 * T ^ 2) * M * B.card ^ 4 := by
  set D := P.natDegree with hD
  have hcs := cauchy_count (quads B) (wt P) gp (Icc (-(M : ℤ)) M) (by
    intro t ht
    rw [mem_quads] at ht
    have := hB _ ht.1
    have := hB _ ht.2.1
    simp only [gp, mem_Icc]
    constructor <;> linarith)
  have hH : (Icc (-(M : ℤ)) M).card ≤ 3 * M := by
    rw [Int.card_Icc]; omega
  have h4 := four_le P B T hP (by
    intro b hb d hd hne
    have := hT b hb b hb d hd b hb
    rw [show P.eval d + P.eval b - P.eval b - P.eval b = P.eval d - P.eval b by ring] at this
    exact this hne)
  have he := energy_le P B T hP hT
  rw [← hD] at h4 he
  have h4' : (four P B).card ≤ (2 * D ^ 2 * T) * B.card ^ 2 := by
    refine h4.trans (Nat.mul_le_mul_right _ ?_)
    have : D * T ≤ D ^ 2 * T := by
      apply Nat.mul_le_mul_right; nlinarith
    have : D ^ 2 ≤ D ^ 2 * T := Nat.le_mul_of_pos_right _ hT1
    nlinarith
  have he' : (energy P B).card ≤ (7 * D ^ 3 * T ^ 2) * B.card ^ 4 := by
    refine he.trans ?_
    calc
      _ ≤ (2 + D) * ((2 * D ^ 2 * T) * B.card ^ 2 * B.card ^ 2) + D * T ^ 2 * B.card ^ 4 := by
        gcongr
      _ = ((2 + D) * (2 * D ^ 2 * T) + D * T ^ 2) * B.card ^ 4 := by ring
      _ ≤ _ := by
        apply Nat.mul_le_mul_right
        have t : T ≤ T ^ 2 := by nlinarith
        have k1 : (2 + D) * (2 * D ^ 2 * T) ≤ (2 + D) * (2 * D ^ 2 * T ^ 2) := by gcongr
        have k2 : (2 + D) * (2 * D ^ 2) + D ≤ 7 * D ^ 3 := by nlinarith [sq_nonneg D]
        calc
          _ ≤ (2 + D) * (2 * D ^ 2 * T ^ 2) + D * T ^ 2 := by omega
          _ = ((2 + D) * (2 * D ^ 2) + D) * T ^ 2 := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ k2
  calc
    _ ≤ _ := hcs
    _ ≤ (3 * M) * ((7 * D ^ 3 * T ^ 2) * B.card ^ 4) := Nat.mul_le_mul hH he'
    _ = _ := by ring

/-! ### Size of polynomial values and the uniform divisor bound -/

def lsum (P : Polynomial ℤ) : ℤ := ∑ i ∈ range (P.natDegree + 1), |P.coeff i|

theorem abs_eval_le (P : Polynomial ℤ) (M : ℕ) (hM : 1 ≤ M) (x : ℤ) (hx : 1 ≤ x ∧ x ≤ (M : ℤ)) :
    |P.eval x| ≤ lsum P * (M : ℤ) ^ P.natDegree := by
  rw [Polynomial.eval_eq_sum_range, lsum, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  rw [abs_mul, abs_pow, abs_of_nonneg (by linarith : (0 : ℤ) ≤ x)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    x ^ i ≤ (M : ℤ) ^ i := pow_le_pow_left₀ (by linarith) hx.2 i
    _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast hM) (by rw [mem_range] at hi; omega)

theorem uniform (K d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → ∀ V : ℤ, V.natAbs ≤ K * M ^ d →
      ((sdiv V).card : ℝ) ≤ C * (M : ℝ) ^ ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((d : ℝ) / ε)
  have hk0 : 0 < k + 1 := by omega
  obtain ⟨C, hC, H⟩ := divisor_envelope (k + 1) hk0
  set δ : ℝ := 1 / ((k + 1 : ℕ) : ℝ) with hδd
  have hδ : 0 < δ := by rw [hδd]; positivity
  have hexp : (d : ℝ) * δ ≤ ε := by
    have h := (div_lt_iff₀ hε).mp hk
    rw [hδd, mul_one_div, div_le_iff₀ (by positivity)]
    push_cast
    nlinarith
  refine ⟨2 * C * ((K : ℝ) + 1) ^ δ, ?_, ?_⟩
  · have : (1 : ℝ) ≤ ((K : ℝ) + 1) ^ δ :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) K]) hδ.le
    nlinarith
  intro M hM V hV
  have hMK : V.natAbs ≤ (K + 1) * M ^ d := hV.trans (Nat.mul_le_mul_right _ (Nat.le_succ K))
  have h := H _ _ hMK
  have hb : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hrw : (((K + 1) * M ^ d : ℕ) : ℝ) ^ δ = ((K : ℝ) + 1) ^ δ * (M : ℝ) ^ ((d : ℝ) * δ) := by
    push_cast
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (Nat.cast_nonneg M)]
  have hs : ((sdiv V).card : ℝ) ≤ 2 * (V.natAbs.divisors.card : ℝ) := by
    exact_mod_cast card_sdiv_le V
  have hM2 : (M : ℝ) ^ ((d : ℝ) * δ) ≤ (M : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hb hexp
  calc
    _ ≤ 2 * (C * (((K : ℝ) + 1) ^ δ * (M : ℝ) ^ ((d : ℝ) * δ))) := by
      refine hs.trans ?_
      rw [← hrw]
      linarith
    _ ≤ 2 * (C * (((K : ℝ) + 1) ^ δ * (M : ℝ) ^ ε)) := by gcongr
    _ = _ := by ring

/-- The full eighth-moment count for exponents above one. -/
theorem main (P : Polynomial ℤ) (hP : 3 ≤ P.natDegree) (ε : ℝ) (hε : 1 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      ((((Fintype.piFinset fun _ : Fin 4 => A) ×ˢ (Fintype.piFinset fun _ : Fin 4 => A)).filter
        (fun p => ∑ i, P.eval ((p.1 i : ℕ) : ℤ) = ∑ i, P.eval ((p.2 i : ℕ) : ℤ))).card : ℝ) ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
  classical
  obtain ⟨C, hC, hU⟩ := uniform (4 * (lsum P).natAbs) P.natDegree ((ε - 1) / 2) (by linarith)
  refine ⟨21 * (P.natDegree : ℝ) ^ 3 * C ^ 2, by
    have : (0 : ℝ) < P.natDegree := by exact_mod_cast (by omega : 0 < P.natDegree)
    positivity, ?_⟩
  intro M hM A hA
  have hM1 : 1 ≤ M := by omega
  have hb : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  set B : Finset ℤ := A.image (fun n : ℕ => (n : ℤ)) with hBdef
  have hBc : B.card = A.card := card_image_of_injective _ Nat.cast_injective
  have hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ (M : ℤ) := by
    intro x hx
    rw [hBdef, mem_image] at hx
    obtain ⟨n, hn, rfl⟩ := hx
    have := mem_Icc.mp (hA hn)
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  have hl : 0 ≤ lsum P := sum_nonneg (fun _ _ => abs_nonneg _)
  set R : ℝ := C * (M : ℝ) ^ ((ε - 1) / 2) with hR
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ (M : ℝ) ^ ((ε - 1) / 2) := Real.one_le_rpow hb (by linarith)
    rw [hR]; nlinarith
  have hT1 : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by simpa using hR1)
  have key := eighth_le P hP B M ⌊R⌋₊ hM1 hT1 hB (by
    intro a ha b hb' c hc d hd _
    apply Nat.le_floor
    apply hU M hM1
    have e1 := abs_eval_le P M hM1 a (hB a ha)
    have e2 := abs_eval_le P M hM1 b (hB b hb')
    have e3 := abs_eval_le P M hM1 c (hB c hc)
    have e4 := abs_eval_le P M hM1 d (hB d hd)
    have : |P.eval c + P.eval d - P.eval a - P.eval b| ≤ 4 * (lsum P * (M : ℤ) ^ P.natDegree) := by
      rw [abs_le] at *
      constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]
    zify
    rw [abs_of_nonneg hl]
    linarith)
  have hinj : (((Fintype.piFinset fun _ : Fin 4 => A) ×ˢ (Fintype.piFinset fun _ : Fin 4 => A)).filter
        (fun p => ∑ i, P.eval ((p.1 i : ℕ) : ℤ) = ∑ i, P.eval ((p.2 i : ℕ) : ℤ))).card ≤
      ((quads B ×ˢ quads B).filter (fun p => wt P p.1 = wt P p.2)).card := by
    apply card_le_card_of_injOn (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) =>
      ((((p.1 0 : ℕ) : ℤ), ((p.2 0 : ℕ) : ℤ), ((p.1 1 : ℕ) : ℤ), ((p.1 2 : ℕ) : ℤ)),
       (((p.2 1 : ℕ) : ℤ), ((p.1 3 : ℕ) : ℤ), ((p.2 2 : ℕ) : ℤ), ((p.2 3 : ℕ) : ℤ))))
    · rintro ⟨y, z⟩ hp
      simp only [coe_filter, mem_product, Fintype.mem_piFinset, Set.mem_ofPred_eq,
        Fin.sum_univ_four] at hp
      have mB : ∀ n ∈ A, ((n : ℕ) : ℤ) ∈ B := fun n hn => mem_image_of_mem _ hn
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨(mem_quads B).mpr
        ⟨mB _ (hp.1.1 0), mB _ (hp.1.2 0), mB _ (hp.1.1 1), mB _ (hp.1.1 2)⟩,
        (mem_quads B).mpr
        ⟨mB _ (hp.1.2 1), mB _ (hp.1.1 3), mB _ (hp.1.2 2), mB _ (hp.1.2 3)⟩⟩, ?_⟩)
      simp only [wt]
      linarith [hp.2]
    · rintro ⟨y, z⟩ _ ⟨y', z'⟩ _ h
      simp only [Prod.mk.injEq, Nat.cast_inj] at h
      obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩ := h
      simp only [Prod.mk.injEq]
      constructor
      · funext i; fin_cases i <;> assumption
      · funext i; fin_cases i <;> assumption
  have hfl : ((⌊R⌋₊ : ℕ) : ℝ) ≤ R := Nat.floor_le (by linarith)
  have hRsq : R ^ 2 * M = C ^ 2 * (M : ℝ) ^ ε := by
    have hM0 : (0 : ℝ) < M := by linarith
    have : ((M : ℝ) ^ ((ε - 1) / 2)) ^ 2 * M = (M : ℝ) ^ ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]
      nth_rewrite 2 [← Real.rpow_one (M : ℝ)]
      rw [← Real.rpow_add hM0]
      congr 1
      push_cast
      ring
    rw [hR, mul_pow, mul_assoc, this]
  calc
    _ ≤ ((((21 * P.natDegree ^ 3 * ⌊R⌋₊ ^ 2) * M * B.card ^ 4 : ℕ)) : ℝ) := by
      exact_mod_cast hinj.trans key
    _ = 21 * (P.natDegree : ℝ) ^ 3 * ((⌊R⌋₊ : ℕ) : ℝ) ^ 2 * M * (A.card : ℝ) ^ 4 := by
      rw [hBc]; push_cast; ring
    _ ≤ 21 * (P.natDegree : ℝ) ^ 3 * R ^ 2 * M * (A.card : ℝ) ^ 4 := by gcongr
    _ = 21 * (P.natDegree : ℝ) ^ 3 * (R ^ 2 * M) * (A.card : ℝ) ^ 4 := by ring
    _ = _ := by rw [hRsq]; ring

end Taskffc9a9Aux

theorem Conjectures.Cuts.Taskffc9a9dcbdebfc0802fe3e56 : (∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (1 : ℝ) < x3 →         (0 : ℝ) < x3 →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7,                     have x11 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x9;                     have x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12 x13)) x1;                     have x13 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Fin (4 : ℕ) × Fin (4 : ℕ)), x13.1 x14.1 ≠ x13.2 x14.2};                     have x14 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x14 ∈ x13 | ∀ (x15 x16 : Fin (4 : ℕ) × Fin (4 : ℕ)), x15.1 ≠ x15.2 → x16.1 ≠ x16.2 → x14.1 x15.1 + x14.1 x15.2 ≠ x14.2 x16.1 + x14.2 x16.2 ∧ x14.1 x15.1 ^ (2 : ℕ) + x14.1 x15.2 ^ (2 : ℕ) ≠ x14.2 x16.1 ^ (2 : ℕ) + x14.2 x16.2 ^ (2 : ℕ)};                     let x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Prop := fun (x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => if x1.natDegree = (3 : ℕ) then ¬Function.Injective x15.1 ∨ ¬Function.Injective x15.2 else ¬Function.Injective x15.1 ∧ ¬Function.Injective x15.2;                     ↑{x16 ∈ x14 | ¬x15 x16}.card ≤ x6 * ↑x7 ^ x3 * ↑x9.card ^ if x1.natDegree = (3 : ℕ) then (5 : ℕ) else (4 : ℕ)) := by
  intro P hP ε hε _
  obtain ⟨C, hC, h⟩ := Taskffc9a9Aux.main P hP ε hε
  refine ⟨C, hC, ?_⟩
  intro M hM A hA
  have hpow : (A.card : ℝ) ^ 4 ≤ (A.card : ℝ) ^ (if P.natDegree = (3 : ℕ) then (5 : ℕ) else (4 : ℕ)) := by
    split_ifs
    · rcases Nat.eq_zero_or_pos A.card with h0 | h0
      · simp [h0]
      · exact pow_le_pow_right₀ (by exact_mod_cast h0) (by norm_num)
    · exact le_rfl
  refine le_trans ?_ ((h M hM A hA).trans
    (mul_le_mul_of_nonneg_left hpow (by positivity)))
  refine Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro p hp
  have h1 := (Finset.mem_filter.mp hp).1
  have h2 := (Finset.mem_filter.mp h1).1
  have h3 := Finset.mem_filter.mp h2
  exact Finset.mem_filter.mpr ⟨h3.1, h3.2.1⟩
