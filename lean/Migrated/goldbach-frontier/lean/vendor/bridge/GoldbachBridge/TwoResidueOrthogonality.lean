import GoldbachBridge.ProgressionPairs

namespace GoldbachBridge.RoughReflection

open Finset

/-- Number of distinct forbidden classes, zero and the target modulo the prime. -/
noncomputable def twoResidueCount (Y p : ℕ) : ℝ := if p ∣ Y then 1 else 2

noncomputable def twoResidueOdds (Y p : ℕ) : ℝ :=
  twoResidueCount Y p / ((p : ℝ) - twoResidueCount Y p)

noncomputable def twoResidueTest (Y p n : ℕ) : ℝ :=
  if n % p = 0 ∨ n % p = Y % p then -1 else twoResidueOdds Y p

noncomputable def twoResidueTensor (Y : ℕ) (s : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ p ∈ s, twoResidueTest Y p n

private theorem count_bounds (Y p : ℕ) : 1 ≤ twoResidueCount Y p ∧ twoResidueCount Y p ≤ 2 := by
  unfold twoResidueCount
  split <;> norm_num

theorem twoResidueOdds_nonneg (Y : ℕ) {p : ℕ} (hp : 5 ≤ p) : 0 ≤ twoResidueOdds Y p := by
  have h : (5 : ℝ) ≤ p := by exact_mod_cast hp
  obtain ⟨hl,hu⟩ := count_bounds Y p
  exact div_nonneg (by linarith) (by linarith)

theorem twoResidueOdds_le_one (Y : ℕ) {p : ℕ} (hp : 5 ≤ p) : twoResidueOdds Y p ≤ 1 := by
  have h : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have hu := (count_bounds Y p).2
  unfold twoResidueOdds
  apply (div_le_iff₀ (by linarith)).mpr
  linarith

private noncomputable def residueValue (Y p r : ℕ) : ℝ :=
  if r = 0 ∨ r = Y % p then -1 else twoResidueOdds Y p

private theorem sum_residue_value (Y p : ℕ) (hp : 0 < p) (f : ℝ → ℝ) :
    (∑ r ∈ range p, f (residueValue Y p r)) =
      twoResidueCount Y p * f (-1) + ((p : ℝ)-twoResidueCount Y p)*f (twoResidueOdds Y p) := by
  let bad : Finset ℕ := {0,Y%p}
  have hb (r : ℕ) : r ∈ bad ↔ r = 0 ∨ r = Y%p := by simp [bad]
  have hs : bad ⊆ range p := by
    intro r hr
    rcases (hb r).mp hr with rfl | rfl
    · exact mem_range.mpr hp
    · exact mem_range.mpr (Nat.mod_lt _ hp)
  have hcount : (bad.card : ℝ) = twoResidueCount Y p := by
    by_cases h : p ∣ Y
    · simp [bad, twoResidueCount, h, Nat.mod_eq_zero_of_dvd h]
    · have hne : Y%p ≠ 0 := fun hz => h (Nat.dvd_of_mod_eq_zero hz)
      simp [bad, twoResidueCount, h, hne.symm]
  have hcard : bad.card ≤ p := (card_le_card hs).trans_eq (card_range p)
  calc
    _ = (∑ r ∈ range p \ bad, f (residueValue Y p r)) +
        ∑ r ∈ bad, f (residueValue Y p r) := (sum_sdiff hs).symm
    _ = (∑ _ ∈ range p \ bad, f (twoResidueOdds Y p)) +
        ∑ _ ∈ bad, f (-1) := by
      congr 1
      · apply sum_congr rfl
        intro r hr
        rw [residueValue, if_neg (fun h => (mem_sdiff.mp hr).2 ((hb r).mpr h))]
      · apply sum_congr rfl
        intro r hr
        rw [residueValue, if_pos ((hb r).mp hr)]
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, card_sdiff_of_subset hs, card_range,
        Nat.cast_sub hcard, hcount]
      ring

private theorem residue_moments (Y p : ℕ) (hp : 5 ≤ p) :
    (∑ r ∈ range p, residueValue Y p r) = 0 ∧
      (∑ r ∈ range p, (residueValue Y p r)^2) = (p : ℝ)*twoResidueOdds Y p := by
  have hpos : 0 < p := by omega
  have h₁ := sum_residue_value Y p hpos id
  have h₂ := sum_residue_value Y p hpos (fun a => a^2)
  simp only [id_eq] at h₁
  have h : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have hne : (p : ℝ)-twoResidueCount Y p ≠ 0 := by linarith [(count_bounds Y p).2]
  rw [h₁, h₂]
  unfold twoResidueOdds
  constructor <;> field_simp <;> ring

private theorem crt_pair_sum {p d : ℕ} (hp : 0 < p) (hd : 0 < d) (hc : p.Coprime d)
    (f g : ℕ → ℝ) :
    (∑ n ∈ range (p*d), f (n%p)*g (n%d)) =
      (∑ a ∈ range p, f a) * ∑ b ∈ range d, g b := by
  calc
    _ = ∑ ab ∈ range p ×ˢ range d, f ab.1 * g ab.2 := by
      apply sum_bij (fun n _ => (n%p,n%d))
      · intro n _
        exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp), mem_range.mpr (Nat.mod_lt _ hd)⟩
      · intro a ha b hb h
        exact ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp (Prod.mk.inj h)).eq_of_lt_of_lt
          (mem_range.mp ha) (mem_range.mp hb)
      · rintro ⟨a,b⟩ hab
        obtain ⟨ha,hb⟩ := mem_product.mp hab
        let n := Nat.chineseRemainder hc a b
        refine ⟨n, mem_range.mpr (Nat.chineseRemainder_lt_mul hc a b hp.ne' hd.ne'), ?_⟩
        exact Prod.ext ((show (n : ℕ)%p = a%p from n.prop.1).trans (Nat.mod_eq_of_lt (mem_range.mp ha)))
          ((show (n : ℕ)%d = b%d from n.prop.2).trans (Nat.mod_eq_of_lt (mem_range.mp hb)))
      · intro _ _; rfl
    _ = _ := by rw [sum_product, sum_mul_sum]

private theorem crt_product_sum (s : Finset ℕ) (hp : ∀ p ∈ s, Nat.Prime p) (f : ℕ → ℕ → ℝ) :
    (∑ n ∈ range (∏ p ∈ s, p), ∏ p ∈ s, f p (n%p)) = ∏ p ∈ s, ∑ r ∈ range p, f p r := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hnot ih =>
    have hps (r : ℕ) (hr : r ∈ s) := hp r (mem_insert_of_mem hr)
    have hprime := hp p (mem_insert_self _ _)
    let D := ∏ r ∈ s, r
    have hD : 0 < D := prod_pos fun r hr => (hps r hr).pos
    have hcop : p.Coprime D := Nat.coprime_prod_right_iff.mpr fun r hr =>
      (Nat.coprime_primes hprime (hps r hr)).mpr fun he => hnot (he ▸ hr)
    simp only [prod_insert hnot]
    calc
      _ = ∑ n ∈ range (p*D), f p (n%p) * ∏ r ∈ s, f r (n%D%r) := by
        apply sum_congr rfl
        intro n _
        congr 1
        apply prod_congr rfl
        intro r hr
        rw [Nat.mod_mod_of_dvd _ (dvd_prod_of_mem (fun v : ℕ => v) hr)]
      _ = (∑ r ∈ range p, f p r) * ∑ n ∈ range D, ∏ r ∈ s, f r (n%r) :=
        crt_pair_sum hprime.pos hD hcop (f p) (fun n => ∏ r ∈ s, f r (n%r))
      _ = _ := by rw [show (∑ n ∈ range D, ∏ r ∈ s, f r (n%r)) = _ from ih hps]

/-- Over the squarefree common period, distinct tensors are exactly orthogonal.
The diagonal mean is the product of their local second moments. -/
theorem two_residue_gram_period (Y : ℕ) (s t : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ 5 ≤ p) (ht : ∀ p ∈ t, Nat.Prime p ∧ 5 ≤ p) :
    let D := ∏ p ∈ s ∪ t, p
    (∑ n ∈ range D, twoResidueTensor Y s n * twoResidueTensor Y t n) =
      (D : ℝ)*(if s=t then ∏ p ∈ s, twoResidueOdds Y p else 0) := by
  intro D
  let g (p r : ℕ) := (if p ∈ s then residueValue Y p r else 1) *
    (if p ∈ t then residueValue Y p r else 1)
  have hu (p : ℕ) (hp : p ∈ s ∪ t) : Nat.Prime p ∧ 5 ≤ p :=
    (mem_union.mp hp).elim (hs p) (ht p)
  have expand (n : ℕ) : twoResidueTensor Y s n * twoResidueTensor Y t n =
      ∏ p ∈ s ∪ t, g p (n%p) := by
    dsimp only [g]
    rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem,
      inter_eq_right.mpr subset_union_left, inter_eq_right.mpr subset_union_right]
    rfl
  simp_rw [expand]
  rw [crt_product_sum _ (fun p hp => (hu p hp).1)]
  by_cases he : s=t
  · subst t
    simp only [D, if_true, union_self]
    change (∏ p ∈ s, ∑ r ∈ range p, g p r) = (↑(∏ p ∈ s, p) : ℝ) * ∏ p ∈ s, twoResidueOdds Y p
    rw [Nat.cast_prod, ← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    simpa only [g, if_pos hp, ← sq] using (residue_moments Y p (hs p hp).2).2
  · rw [if_neg he, mul_zero]
    have hx : ∃ p, (p ∈ s ∧ p ∉ t) ∨ (p ∈ t ∧ p ∉ s) := by
      by_contra! h
      apply he
      ext p
      by_cases hs' : p ∈ s <;> by_cases ht' : p ∈ t <;> simp_all
    obtain ⟨p,hp | hp⟩ := hx
    · exact prod_eq_zero (mem_union_left _ hp.1)
        (by simpa [g,hp.1,hp.2] using (residue_moments Y p (hs p hp.1).2).1)
    · exact prod_eq_zero (mem_union_right _ hp.1)
        (by simpa [g,hp.1,hp.2] using (residue_moments Y p (ht p hp.1).2).1)

private theorem tensor_abs_le_one (Y n : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, 5 ≤ p) :
    |twoResidueTensor Y s n| ≤ 1 := by
  rw [twoResidueTensor, abs_prod]
  apply prod_le_one (fun _ _ => abs_nonneg _)
  intro p hp
  unfold twoResidueTest
  split
  · norm_num
  · rw [abs_of_nonneg (twoResidueOdds_nonneg Y (hs p hp))]
    exact twoResidueOdds_le_one Y (hs p hp)

private theorem periodic_upper (f : ℕ → ℝ) {D : ℕ} (hD : 0 < D) {M : ℝ} (hm : 0 ≤ M)
    (hf : ∀ n, f n ≤ 1) (hper : ∀ n, f (D+n) = f n)
    (hsum : (∑ n ∈ range D, f n) = (D : ℝ)*M) (N : ℕ) :
    (∑ n ∈ range N, f n) ≤ (N : ℝ)*M+D := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hsmall : N < D
    · have hrow : (∑ n ∈ range N, f n) ≤ (N : ℝ) := by
        have := sum_le_sum (s := range N) (fun n _ => hf n)
        simpa using this
      have hND : (N : ℝ) ≤ D := by exact_mod_cast hsmall.le
      linarith [mul_nonneg (Nat.cast_nonneg N) hm]
    · have hND : D ≤ N := le_of_not_gt hsmall
      have he : (∑ n ∈ range N, f n) = (∑ n ∈ range D, f n) + ∑ n ∈ range (N-D), f n := by
        conv_lhs => rw [show N=D+(N-D) by omega, sum_range_add]
        simp_rw [hper]
      have hrec := ih (N-D) (by omega)
      rw [Nat.cast_sub hND] at hrec
      rw [he, hsum]
      linarith

/-- On an initial interval the Gram sum is bounded by its diagonal mean, plus the
cost of one partial common period. The product of the two moduli bounds that cost. -/
theorem two_residue_gram_upper (Y N : ℕ) (s t : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ 5 ≤ p) (ht : ∀ p ∈ t, Nat.Prime p ∧ 5 ≤ p) :
    (∑ n ∈ range N, twoResidueTensor Y s n * twoResidueTensor Y t n) ≤
      (if s=t then (N : ℝ)*(∏ p ∈ s, twoResidueOdds Y p) else 0) +
      ((∏ p ∈ s, p : ℕ) : ℝ)*((∏ p ∈ t, p : ℕ) : ℝ) := by
  let D := ∏ p ∈ s ∪ t, p
  let M := if s=t then ∏ p ∈ s, twoResidueOdds Y p else 0
  have hu (p : ℕ) (hp : p ∈ s ∪ t) : Nat.Prime p ∧ 5 ≤ p :=
    (mem_union.mp hp).elim (hs p) (ht p)
  have hD : 0 < D := prod_pos fun p hp => (hu p hp).1.pos
  have hM : 0 ≤ M := by
    dsimp only [M]
    split
    · exact prod_nonneg fun p hp => twoResidueOdds_nonneg Y (hs p hp).2
    · exact le_rfl
  have hper (u : Finset ℕ) (hsub : u ⊆ s ∪ t) (n : ℕ) :
      twoResidueTensor Y u (D+n) = twoResidueTensor Y u n := by
    apply prod_congr rfl
    intro p hp
    have hdvd : p ∣ D := dvd_prod_of_mem (fun p : ℕ => p) (hsub hp)
    simp only [twoResidueTest, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, zero_add, Nat.mod_mod]
  have hrow (n : ℕ) : twoResidueTensor Y s n * twoResidueTensor Y t n ≤ 1 := by
    have h₁ := tensor_abs_le_one Y n s fun p hp => (hs p hp).2
    have h₂ := tensor_abs_le_one Y n t fun p hp => (ht p hp).2
    calc
      _ ≤ |twoResidueTensor Y s n * twoResidueTensor Y t n| := le_abs_self _
      _ ≤ 1 := by rw [abs_mul]; simpa using mul_le_mul h₁ h₂ (abs_nonneg _) zero_le_one
  have hbound := periodic_upper (fun n => twoResidueTensor Y s n * twoResidueTensor Y t n)
    hD hM hrow (fun n => by rw [hper s subset_union_left n, hper t subset_union_right n])
    (two_residue_gram_period Y s t hs ht) N
  have hI : 0 < ∏ p ∈ s ∩ t, p := prod_pos fun p hp => (hs p (mem_inter.mp hp).1).1.pos
  have hdle : D ≤ (∏ p ∈ s, p)*(∏ p ∈ t, p) :=
    (Nat.le_mul_of_pos_right D hI).trans_eq Finset.prod_union_inter
  have hdle' : (D : ℝ) ≤ ((∏ p ∈ s, p : ℕ) : ℝ)*((∏ p ∈ t, p : ℕ) : ℝ) := by
    exact_mod_cast hdle
  refine hbound.trans ?_
  by_cases he : s=t
  · simp only [M, if_pos he]
    linarith only [hdle']
  · simpa only [M, if_neg he, mul_zero, zero_add] using hdle'

end GoldbachBridge.RoughReflection
