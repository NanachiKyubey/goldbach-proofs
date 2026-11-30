import Mathlib
import Conjectures.Goldbach.BinaryShiftThirteen


namespace KumchevPart1

open Finset ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- Truncate an arithmetic function to `n ≤ H`. -/
noncomputable def truncate (f : ArithmeticFunction ℝ) (H : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ H then f n else 0, by simp⟩

@[simp]
lemma truncate_apply (f : ArithmeticFunction ℝ) (H n : ℕ) :
    truncate f H n = if n ≤ H then f n else 0 := rfl

lemma conv_vanishes_below {f g : ArithmeticFunction ℝ} {a b : ℕ}
    (hf : ∀ n < a, f n = 0) (hg : ∀ n < b, g n = 0) :
    ∀ n < a * b, (f * g) n = 0 := by
  intro n hn
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro p hp
  have hmul := (Nat.mem_divisorsAntidiagonal.mp hp).1
  by_cases ha : p.1 < a
  · rw [hf _ ha, zero_mul]
  · have hb : p.2 < b := by
      by_contra h
      push_neg at ha h
      exact (not_le_of_gt hn) (hmul ▸ Nat.mul_le_mul ha h)
    rw [hg _ hb, mul_zero]

lemma pow_vanishes_below {f : ArithmeticFunction ℝ} {a : ℕ}
    (hf : ∀ n < a, f n = 0) (k : ℕ) :
    ∀ n < a ^ k, (f ^ k) n = 0 := by
  induction k with
  | zero =>
    intro n hn
    have hn0 : n = 0 := by simpa using hn
    simp [hn0]
  | succ k ih =>
    simpa only [pow_succ] using conv_vanishes_below ih hf

lemma heathBrown_remainder_vanishes (H k n : ℕ) (hn : n < (H + 1) ^ k) :
    ((Λ : ArithmeticFunction ℝ) * (1 - truncate (μ : ArithmeticFunction ℝ) H * (ζ : ArithmeticFunction ℝ)) ^ k) n = 0 := by
  have hinv : (μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) = 1 :=
    ArithmeticFunction.coe_moebius_mul_coe_zeta
  have heq : (1 : ArithmeticFunction ℝ) - truncate (μ : ArithmeticFunction ℝ) H * (ζ : ArithmeticFunction ℝ) =
      ((μ : ArithmeticFunction ℝ) - truncate (μ : ArithmeticFunction ℝ) H) * (ζ : ArithmeticFunction ℝ) := by
    rw [sub_mul, hinv]
  have hcut : ∀ m < H + 1, ((μ : ArithmeticFunction ℝ) - truncate (μ : ArithmeticFunction ℝ) H) m = 0 := by
    intro m hm
    change (μ : ArithmeticFunction ℝ) m - truncate (μ : ArithmeticFunction ℝ) H m = 0
    simp [Nat.le_of_lt_succ hm]
  have hbase (f : ArithmeticFunction ℝ) : ∀ m < 1, f m = 0 := by
    intro m hm
    have hm0 : m = 0 := by omega
    simp [hm0]
  have herror : ∀ m < H + 1,
      ((1 : ArithmeticFunction ℝ) - truncate (μ : ArithmeticFunction ℝ) H * (ζ : ArithmeticFunction ℝ)) m = 0 := by
    rw [heq]
    simpa only [mul_one] using conv_vanishes_below hcut (hbase (ζ : ArithmeticFunction ℝ))
  exact conv_vanishes_below (hbase Λ) (pow_vanishes_below herror k) n (by simpa using hn)

lemma af_mul_natCast (f : ArithmeticFunction ℝ) (k m : ℕ) :
    (f * (k : ArithmeticFunction ℝ)) m = (k : ℝ) * f m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, mul_add, mul_one, ArithmeticFunction.add_apply, ih]
    push_cast
    ring

lemma af_neg_pow (f : ArithmeticFunction ℝ) (j m : ℕ) :
    ((-f) ^ j) m = (-1 : ℝ) ^ j * (f ^ j) m := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    have h1 : (-f) ^ (j + 1) = -((-f) ^ j * f) := by rw [pow_succ]; ring
    have h2 : f ^ (j + 1) = f ^ j * f := pow_succ f j
    rw [h1, h2, neg_apply, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
    simp_rw [ih, pow_succ]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring

/-- Generalized Heath-Brown identity for `n < (H + 1) ^ K`. -/
theorem heathBrown_identity (H K n : ℕ) (hn : n < (H + 1) ^ K) :
    (Λ : ArithmeticFunction ℝ) n =
      ∑ j ∈ Finset.Icc 1 K,
        ((-1 : ℝ) ^ (j - 1) * (Nat.choose K j : ℝ)) *
          (ArithmeticFunction.log * (ζ : ArithmeticFunction ℝ) ^ (j - 1) *
            (truncate (μ : ArithmeticFunction ℝ) H) ^ j) n := by
  have hrem := heathBrown_remainder_vanishes H K n hn
  set g : ArithmeticFunction ℝ := truncate (μ : ArithmeticFunction ℝ) H * (ζ : ArithmeticFunction ℝ)
  have hbin : (1 - g) ^ K = ∑ j ∈ Finset.range (K + 1),
      ((-g) ^ j) * (Nat.choose K j : ArithmeticFunction ℝ) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    apply Finset.sum_congr rfl
    intro j _
    simp only [one_pow, mul_one]
  have hmul : (Λ : ArithmeticFunction ℝ) * (1 - g) ^ K =
      ∑ j ∈ Finset.range (K + 1),
        ((Λ : ArithmeticFunction ℝ) * (-g) ^ j) * (Nat.choose K j : ArithmeticFunction ℝ) := by
    rw [hbin, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hsum_apply : ∀ (s : Finset ℕ) (F : ℕ → ArithmeticFunction ℝ),
      (∑ j ∈ s, F j) n = ∑ j ∈ s, F j n := by
    intro s F
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp [ih]
  have h0 : (∑ j ∈ Finset.range (K + 1),
      ((-1 : ℝ) ^ j * (Nat.choose K j : ℝ)) * ((Λ : ArithmeticFunction ℝ) * g ^ j) n) = 0 := by
    have hev : (∑ j ∈ Finset.range (K + 1),
        ((Λ : ArithmeticFunction ℝ) * (-g) ^ j) * (Nat.choose K j : ArithmeticFunction ℝ)) n = 0 := by
      rw [← hmul]; exact hrem
    rw [hsum_apply] at hev
    rw [← hev]
    apply Finset.sum_congr rfl
    intro j _
    rw [af_mul_natCast, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
    simp_rw [af_neg_pow]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos K)] at h0
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one] at h0
  have hIco : Finset.Ico 1 (K + 1) = Finset.Icc 1 K := rfl
  rw [hIco] at h0
  have hsplit : (Λ : ArithmeticFunction ℝ) n =
      - ∑ j ∈ Finset.Icc 1 K,
          ((-1 : ℝ) ^ j * (Nat.choose K j : ℝ)) * ((Λ : ArithmeticFunction ℝ) * g ^ j) n := by
    linarith
  rw [hsplit, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hsign : -((-1 : ℝ) ^ j * (Nat.choose K j : ℝ)) = (-1 : ℝ) ^ (j - 1) * (Nat.choose K j : ℝ) := by
    have hj_eq : j = (j - 1) + 1 := by omega
    conv_lhs => arg 1; arg 1; rw [hj_eq, pow_succ]
    ring
  have hterm : (Λ : ArithmeticFunction ℝ) * g ^ j =
      ArithmeticFunction.log * (ζ : ArithmeticFunction ℝ) ^ (j - 1) *
        (truncate (μ : ArithmeticFunction ℝ) H) ^ j := by
    have hj_eq : j = (j - 1) + 1 := by omega
    have hlog : (Λ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) = ArithmeticFunction.log :=
      ArithmeticFunction.vonMangoldt_mul_zeta
    have hζ : (ζ : ArithmeticFunction ℝ) ^ j = (ζ : ArithmeticFunction ℝ) ^ (j - 1) * (ζ : ArithmeticFunction ℝ) := by
      conv_lhs => rw [hj_eq, pow_succ]
    dsimp [g]
    rw [mul_pow, hζ, ← hlog]
    ring
  rw [hterm]
  set hval := (ArithmeticFunction.log * (ζ : ArithmeticFunction ℝ) ^ (j - 1) *
      (truncate (μ : ArithmeticFunction ℝ) H) ^ j) n
  calc -(((-1 : ℝ) ^ j * (Nat.choose K j : ℝ)) * hval)
      = (-((-1 : ℝ) ^ j * (Nat.choose K j : ℝ))) * hval := by ring
    _ = (-1 : ℝ) ^ (j - 1) * (Nat.choose K j : ℝ) * hval := by rw [hsign]

/-- Restrict an arithmetic function to integers coprime to `q`. -/
noncomputable def coprimeRestrict (q : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if Nat.Coprime n q then f n else 0, by simp⟩

@[simp]
lemma coprimeRestrict_apply (q : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    coprimeRestrict q f n = if Nat.Coprime n q then f n else 0 := rfl

lemma coprimeRestrict_mul (q : ℕ) (f g : ArithmeticFunction ℝ) :
    coprimeRestrict q (f * g) = coprimeRestrict q f * coprimeRestrict q g := by
  ext n
  simp only [coprimeRestrict_apply, ArithmeticFunction.mul_apply]
  by_cases hnq : Nat.Coprime n q
  · rw [if_pos hnq]
    apply Finset.sum_congr rfl
    intro p hp
    have hmul := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have hc : Nat.Coprime p.1 q ∧ Nat.Coprime p.2 q := by
      rw [← Nat.coprime_mul_iff_left, hmul]; exact hnq
    rw [if_pos hc.1, if_pos hc.2]
  · rw [if_neg hnq]
    symm
    apply Finset.sum_eq_zero
    intro p hp
    have hmul := (Nat.mem_divisorsAntidiagonal.mp hp).1
    by_cases h1 : Nat.Coprime p.1 q
    · have h2 : ¬ Nat.Coprime p.2 q := by
        intro h2
        exact hnq (hmul ▸ Nat.Coprime.mul_left h1 h2)
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

lemma coprimeRestrict_pow (q : ℕ) (f : ArithmeticFunction ℝ) (k : ℕ) :
    coprimeRestrict q (f ^ k) = (coprimeRestrict q f) ^ k := by
  induction k with
  | zero =>
    ext n
    by_cases hn : n = 1
    · subst hn; simp
    · simp [ArithmeticFunction.one_apply, hn]
  | succ k ih =>
    rw [pow_succ, pow_succ, coprimeRestrict_mul, ih]

/-- Multi-fold Dirichlet convolution of `r` arithmetic functions. -/
noncomputable def multiConv : ∀ {r : ℕ}, (Fin r → ArithmeticFunction ℝ) → ArithmeticFunction ℝ
  | 0, _ => 1
  | _ + 1, f => f 0 * multiConv (fun i => f i.succ)

lemma multiConv_apply {r : ℕ} (f : Fin r → ArithmeticFunction ℝ) (n : ℕ) (hn : 1 ≤ n) :
    multiConv f n =
      ∑ v ∈ (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n)).filter (fun v => ∏ i, v i = n),
        ∏ i, f i (v i) := by
  induction r generalizing n with
  | zero =>
    by_cases hn1 : n = 1
    · subst hn1
      simp [multiConv, Finset.filter_true_of_mem]
    · simp only [multiConv, ArithmeticFunction.one_apply, if_neg hn1]
      symm
      apply Finset.sum_eq_zero
      intro v hv
      have := (Finset.mem_filter.mp hv).2
      simp at this
      exact absurd this.symm hn1
  | succ r ih =>
    simp only [multiConv, ArithmeticFunction.mul_apply]
    have hdiv : ∀ p ∈ n.divisorsAntidiagonal, 1 ≤ p.1 ∧ p.1 ≤ n ∧ 1 ≤ p.2 ∧ p.2 ≤ n := by
      intro p hp
      have hmul := (Nat.mem_divisorsAntidiagonal.mp hp).1
      have hne : n ≠ 0 := by omega
      have hp1 : 1 ≤ p.1 := Nat.pos_of_ne_zero (fun h => by rw [h, zero_mul] at hmul; exact hne hmul.symm)
      have hp2 : 1 ≤ p.2 := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hmul; exact hne hmul.symm)
      exact ⟨hp1, hmul ▸ Nat.le_mul_of_pos_right p.1 hp2, hp2, hmul ▸ Nat.le_mul_of_pos_left p.2 hp1⟩
    calc ∑ p ∈ n.divisorsAntidiagonal, f 0 p.1 * multiConv (fun i => f i.succ) p.2
        = ∑ p ∈ n.divisorsAntidiagonal,
            ∑ w ∈ (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n)).filter
                (fun w => ∏ i, w i = p.2),
              f 0 p.1 * ∏ i, f i.succ (w i) := by
          apply Finset.sum_congr rfl
          intro p hp
          obtain ⟨_, _, hp2, hp2le⟩ := hdiv p hp
          rw [ih (fun i => f i.succ) p.2 hp2, Finset.mul_sum]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext w
          simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
          constructor
          · intro ⟨hw, hprod⟩
            refine ⟨fun i => ⟨(hw i).1, (hw i).2.trans hp2le⟩, hprod⟩
          · intro ⟨hw, hprod⟩
            refine ⟨fun i => ⟨(hw i).1, ?_⟩, hprod⟩
            have hdiv_w : w i ∣ ∏ j, w j := Finset.dvd_prod_of_mem w (Finset.mem_univ i)
            rw [hprod] at hdiv_w
            exact Nat.le_of_dvd (by omega) hdiv_w
      _ = ∑ v ∈ (Fintype.piFinset (fun _ : Fin (r + 1) => Finset.Icc 1 n)).filter
            (fun v => ∏ i, v i = n), ∏ i, f i (v i) := by
          rw [Finset.sum_sigma']
          refine Finset.sum_bij (fun x _ => Fin.cons x.1.1 x.2) ?_ ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset,
              Finset.mem_Icc] at hx ⊢
            obtain ⟨hp, hw, hprod⟩ := hx
            obtain ⟨hp1, hp1le, _, _⟩ := hdiv x.1 hp
            refine ⟨?_, ?_⟩
            · intro i
              refine Fin.cases ⟨hp1, hp1le⟩ (fun j => hw j) i
            · rw [Fin.prod_univ_succ]
              simp only [Fin.cons_zero, Fin.cons_succ]
              rw [hprod, (Nat.mem_divisorsAntidiagonal.mp hp).1]
          · intro x1 hx1 x2 hx2 heq
            have h0 : x1.1.1 = x2.1.1 := by simpa using congrFun heq 0
            have ht : x1.2 = x2.2 := by
              funext j
              simpa using congrFun heq j.succ
            have hp1 : x1.1.2 = x2.1.2 := by
              have h1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx1).2).2
              have h2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx2).2).2
              rw [← h1, ← h2, ht]
            cases x1; cases x2
            simp only [Sigma.mk.inj_iff, heq_eq_eq] at *
            refine ⟨Prod.ext h0 hp1, ?_⟩
            simpa [Prod.ext h0 hp1] using ht
          · intro v hv
            simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hv
            have hmul : v 0 * ∏ j : Fin r, v j.succ = n := by
              simpa [Fin.prod_univ_succ] using hv.2
            refine ⟨⟨(v 0, ∏ j : Fin r, v j.succ), fun j => v j.succ⟩, ?_, ?_⟩
            · simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal, Finset.mem_filter,
                Fintype.mem_piFinset, Finset.mem_Icc]
              exact ⟨⟨hmul, by omega⟩, ⟨fun j => hv.1 j.succ, trivial⟩⟩
            · funext i
              refine Fin.cases rfl (fun j => rfl) i
          · intro x _
            rw [Fin.prod_univ_succ]
            simp

/-- For a Heath-Brown term of index `j` (`1 ≤ j ≤ 5`), build the `2 * j` coprime-restricted factors. -/
noncomputable def hbFactors (q H j : ℕ) : Fin (2 * j) → ArithmeticFunction ℝ :=
  fun i =>
    if i.val < j then coprimeRestrict q (truncate (μ : ArithmeticFunction ℝ) H)
    else if i.val = j then coprimeRestrict q ArithmeticFunction.log
    else coprimeRestrict q (ζ : ArithmeticFunction ℝ)

lemma multiConv_hbFactors (q H j : ℕ) (hj : 1 ≤ j) :
    multiConv (hbFactors q H j) =
      coprimeRestrict q (ArithmeticFunction.log * (ζ : ArithmeticFunction ℝ) ^ (j - 1) *
        (truncate (μ : ArithmeticFunction ℝ) H) ^ j) := by
  have hprod : ∀ {r : ℕ} (g : Fin r → ArithmeticFunction ℝ),
      multiConv g = ∏ i : Fin r, g i := by
    intro r
    induction r with
    | zero => intro g; simp [multiConv]
    | succ r ih =>
      intro g
      rw [Fin.prod_univ_succ, multiConv, ih]
  rw [hprod, coprimeRestrict_mul, coprimeRestrict_mul, coprimeRestrict_pow, coprimeRestrict_pow]
  set fμ := coprimeRestrict q (truncate (μ : ArithmeticFunction ℝ) H)
  set fl := coprimeRestrict q ArithmeticFunction.log
  set fζ := coprimeRestrict q (ζ : ArithmeticFunction ℝ)
  have hsplit : (Finset.univ : Finset (Fin (2 * j))) =
      (Finset.univ.filter fun i : Fin (2 * j) => i.val < j) ∪
      ({⟨j, by omega⟩} ∪ Finset.univ.filter fun i : Fin (2 * j) => j < i.val) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
      true_and, true_iff, Fin.ext_iff]
    omega
  have hd1 : Disjoint (Finset.univ.filter fun i : Fin (2 * j) => i.val < j)
      ({⟨j, by omega⟩} ∪ Finset.univ.filter fun i : Fin (2 * j) => j < i.val) := by
    rw [Finset.disjoint_left]
    intro i hi h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.ext_iff] at h2
    omega
  have hd2 : Disjoint ({⟨j, by omega⟩} : Finset (Fin (2 * j)))
      (Finset.univ.filter fun i : Fin (2 * j) => j < i.val) := by
    rw [Finset.disjoint_singleton_left]
    simp
  rw [hsplit, Finset.prod_union hd1, Finset.prod_union hd2, Finset.prod_singleton]
  have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * j) => i.val < j), hbFactors q H j i = fμ ^ j := by
    have hcongr : ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * j) => i.val < j), hbFactors q H j i =
        ∏ _i ∈ Finset.univ.filter (fun i : Fin (2 * j) => i.val < j), fμ := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [hbFactors, (Finset.mem_filter.mp hi).2, fμ]
    rw [hcongr, Finset.prod_const]
    congr 1
    have hcard : (Finset.univ.filter (fun i : Fin (2 * j) => i.val < j)).card = j := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_ |>.trans (Finset.card_range j)
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i1 _ i2 _ h; exact Fin.ext h
      · intro b hb
        have hb' := Finset.mem_range.mp hb
        exact ⟨⟨b, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'⟩, rfl⟩
    exact hcard
  have h2 : hbFactors q H j ⟨j, by omega⟩ = fl := by
    simp [hbFactors, fl]
  have h3 : ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * j) => j < i.val), hbFactors q H j i =
      fζ ^ (j - 1) := by
    have hcongr : ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * j) => j < i.val), hbFactors q H j i =
        ∏ _i ∈ Finset.univ.filter (fun i : Fin (2 * j) => j < i.val), fζ := by
      apply Finset.prod_congr rfl
      intro i hi
      have hgt : j < i.val := (Finset.mem_filter.mp hi).2
      have hnotlt : ¬ i.val < j := by omega
      have hne : i.val ≠ j := by omega
      simp [hbFactors, hnotlt, hne, fζ]
    rw [hcongr, Finset.prod_const]
    congr 1
    refine Finset.card_bij (fun i _ => i.val - (j + 1)) ?_ ?_ ?_ |>.trans (Finset.card_range (j - 1))
    · intro i hi
      have hgt : j < i.val := (Finset.mem_filter.mp hi).2
      exact Finset.mem_range.mpr (by omega)
    · intro i1 hi1 i2 hi2 h
      have h1' : j < i1.val := (Finset.mem_filter.mp hi1).2
      have h2' : j < i2.val := (Finset.mem_filter.mp hi2).2
      exact Fin.ext (by omega)
    · intro b hb
      have hb' := Finset.mem_range.mp hb
      exact ⟨⟨b + j + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
  rw [h1, h2, h3]
  ring

/-- Dyadic box for `Option (Fin E)`: `none` is `{1}`, `some e` is `Ioc (2^e) (2 * 2^e)`. -/
def dyadBox {E : ℕ} : Option (Fin E) → Finset ℕ
  | none => {1}
  | some e => Finset.Ioc (2 ^ e.val) (2 * 2 ^ e.val)

lemma dyadBox_disjoint {E : ℕ} {a b : Option (Fin E)} (hab : a ≠ b) :
    Disjoint (dyadBox a) (dyadBox b) := by
  rw [Finset.disjoint_left]
  intro m hma hmb
  cases a with
  | none =>
    cases b with
    | none => exact hab rfl
    | some e =>
      simp only [dyadBox, Finset.mem_singleton] at hma
      simp only [dyadBox, Finset.mem_Ioc] at hmb
      have h1 : 1 ≤ 2 ^ e.val := Nat.one_le_two_pow
      omega
  | some e1 =>
    cases b with
    | none =>
      simp only [dyadBox, Finset.mem_Ioc] at hma
      simp only [dyadBox, Finset.mem_singleton] at hmb
      have h1 : 1 ≤ 2 ^ e1.val := Nat.one_le_two_pow
      omega
    | some e2 =>
      have hne : e1.val ≠ e2.val := fun h => hab (congrArg some (Fin.ext h))
      simp only [dyadBox, Finset.mem_Ioc] at hma hmb
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpow : 2 * 2 ^ e1.val ≤ 2 ^ e2.val := by
          rw [mul_comm, ← pow_succ]
          exact Nat.pow_le_pow_right (by norm_num) hlt
        omega
      · have hpow : 2 * 2 ^ e2.val ≤ 2 ^ e1.val := by
          rw [mul_comm, ← pow_succ]
          exact Nat.pow_le_pow_right (by norm_num) hgt
        omega

lemma biUnion_dyadBox (E : ℕ) :
    (Finset.univ : Finset (Option (Fin E))).biUnion dyadBox = Finset.Icc 1 (2 ^ E) := by
  ext m
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Icc]
  constructor
  · rintro ⟨o, hm⟩
    cases o with
    | none =>
      simp only [dyadBox, Finset.mem_singleton] at hm
      subst hm
      exact ⟨le_rfl, Nat.one_le_two_pow⟩
    | some e =>
      simp only [dyadBox, Finset.mem_Ioc] at hm
      have h1 : 1 ≤ 2 ^ e.val := Nat.one_le_two_pow
      have h2 : 2 * 2 ^ e.val ≤ 2 ^ E := by
        rw [mul_comm, ← pow_succ]
        exact Nat.pow_le_pow_right (by norm_num) e.isLt
      omega
  · rintro ⟨hm1, hm2⟩
    by_cases hm_eq : m = 1
    · exact ⟨none, by simp [dyadBox, hm_eq]⟩
    · have hm_ge2 : 2 ≤ m := by omega
      let e := Nat.log 2 (m - 1)
      have he_lt : e < E := by
        have hlt : m - 1 < 2 ^ E := by omega
        exact (Nat.log_lt_of_lt_pow (by omega) hlt)
      refine ⟨some ⟨e, he_lt⟩, ?_⟩
      simp only [dyadBox, Finset.mem_Ioc]
      have hlo : 2 ^ e ≤ m - 1 := Nat.pow_log_le_self 2 (by omega)
      have hhi : m - 1 < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by norm_num) (m - 1)
      rw [pow_succ] at hhi
      omega

/-- Sum of `multiConv f n * w n` over `Ioc X X'` splits cleanly into dyadic boxes `b : Fin r → Option (Fin E)`. -/
theorem sum_multiConv_dyadic {r E X X' : ℕ} (hX : 1 ≤ X) (hXX' : X' ≤ 2 ^ E)
    (f : Fin r → ArithmeticFunction ℝ) (w : ℕ → ℂ) :
    (∑ n ∈ Finset.Ioc X X', ((multiConv f n : ℝ) : ℂ) * w n) =
      ∑ b : Fin r → Option (Fin E),
        ∑ v ∈ (Fintype.piFinset (fun i => dyadBox (b i))).filter
            (fun v => X < ∏ i, v i ∧ ∏ i, v i ≤ X'),
          ((∏ i, f i (v i) : ℝ) : ℂ) * w (∏ i, v i) := by
  have h1 : ∑ n ∈ Finset.Ioc X X', ((multiConv f n : ℝ) : ℂ) * w n =
      ∑ n ∈ Finset.Ioc X X',
        ∑ v ∈ (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 (2 ^ E))).filter
            (fun v => ∏ i, v i = n),
          ((∏ i, f i (v i) : ℝ) : ℂ) * w (∏ i, v i) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hnE : n ≤ 2 ^ E := (Finset.mem_Ioc.mp hn).2.trans hXX'
    rw [multiConv_apply f n hn1, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr ?_ ?_
    · ext v
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      constructor
      · intro ⟨hv, hp⟩; exact ⟨fun i => ⟨(hv i).1, (hv i).2.trans hnE⟩, hp⟩
      · intro ⟨hv, hp⟩
        refine ⟨fun i => ⟨(hv i).1, ?_⟩, hp⟩
        have hd : v i ∣ ∏ j, v j := Finset.dvd_prod_of_mem v (Finset.mem_univ i)
        rw [hp] at hd
        exact Nat.le_of_dvd (by omega) hd
    · intro v hv
      rw [(Finset.mem_filter.mp hv).2]
  rw [h1]
  have h2 : (∑ n ∈ Finset.Ioc X X',
      ∑ v ∈ (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 (2 ^ E))).filter
          (fun v => ∏ i, v i = n),
        ((∏ i, f i (v i) : ℝ) : ℂ) * w (∏ i, v i)) =
      ∑ v ∈ (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 (2 ^ E))).filter
          (fun v => X < ∏ i, v i ∧ ∏ i, v i ≤ X'),
        ((∏ i, f i (v i) : ℝ) : ℂ) * w (∏ i, v i) := by
    symm
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun v => ∏ i, v i) (t := Finset.Ioc X X')]
    · apply Finset.sum_congr rfl
      intro n hn
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext v
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
      constructor
      · intro ⟨⟨hv, _⟩, hp⟩; exact ⟨hv, hp⟩
      · intro ⟨hv, hp⟩; exact ⟨⟨hv, hp ▸ hn⟩, hp⟩
    · intro v hv
      exact Finset.mem_Ioc.mpr (Finset.mem_filter.mp hv).2
  rw [h2]
  have hpi : Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 (2 ^ E)) =
      (Finset.univ : Finset (Fin r → Option (Fin E))).biUnion
        (fun b => Fintype.piFinset (fun i => dyadBox (b i))) := by
    ext v
    simp only [Fintype.mem_piFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro hv
      have hex : ∀ i : Fin r, ∃ o : Option (Fin E), v i ∈ dyadBox o := by
        intro i
        have := hv i
        rw [← biUnion_dyadBox E] at this
        simpa using this
      choose b hb using hex
      exact ⟨b, hb⟩
    · rintro ⟨b, hb⟩ i
      rw [← biUnion_dyadBox E]
      exact Finset.mem_biUnion.mpr ⟨b i, Finset.mem_univ _, hb i⟩
  rw [hpi, Finset.filter_biUnion, Finset.sum_biUnion]
  intro b1 _ b2 _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  have h1' := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv1).1
  have h2' := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv2).1
  have hex : ∃ i, b1 i ≠ b2 i := by
    by_contra h
    push_neg at h
    exact hne (funext h)
  obtain ⟨i, hi⟩ := hex
  exact Finset.disjoint_left.mp (dyadBox_disjoint hi) (h1' i) (h2' i)

end KumchevPart1

namespace KumchevPart2

open Finset Real Complex
open scoped BigOperators

/-- Additive character `e(x) = exp(2 * pi * i * x)`. -/
noncomputable def eChar (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

lemma eChar_add (x y : ℝ) : eChar (x + y) = eChar x * eChar y := by
  unfold eChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eChar_int (k : ℤ) : eChar (k : ℝ) = 1 := by
  unfold eChar
  rw [show (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma eChar_norm (x : ℝ) : ‖eChar x‖ = 1 := by
  unfold eChar
  exact Complex.norm_exp_ofReal_mul_I _

/-- Distance to the nearest integer, in `[0, 1/2]`. -/
noncomputable def distInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

lemma distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

lemma distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := abs_sub_round x

lemma distInt_le_abs_sub_int (x : ℝ) (k : ℤ) : distInt x ≤ |x - (k : ℝ)| := by
  unfold distInt
  by_cases h : k = round x
  · subst h; exact le_rfl
  · have hge1 : (1 : ℝ) ≤ |(round x : ℝ) - (k : ℝ)| := by
      have hne : round x - k ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      have h1 : (1 : ℤ) ≤ |round x - k| := Int.one_le_abs hne
      have h2 : (1 : ℝ) ≤ ((|round x - k| : ℤ) : ℝ) := by exact_mod_cast h1
      simpa only [Int.cast_abs, Int.cast_sub] using h2
    have htri : |(round x : ℝ) - (k : ℝ)| ≤ |x - (round x : ℝ)| + |x - (k : ℝ)| := by
      have heq : (round x : ℝ) - (k : ℝ) = -(x - (round x : ℝ)) + (x - (k : ℝ)) := by ring
      rw [heq]
      simpa only [abs_neg] using abs_add_le (-(x - (round x : ℝ))) (x - (k : ℝ))
    have hhalf := abs_sub_round x
    linarith

lemma distInt_add_int (x : ℝ) (k : ℤ) : distInt (x + (k : ℝ)) = distInt x := by
  unfold distInt
  rw [round_add_intCast]
  push_cast
  ring_nf

lemma norm_eChar_sub_one (x : ℝ) : 4 * distInt x ≤ ‖eChar x - 1‖ := by
  set t : ℝ := x - (round x : ℝ)
  have ht_abs : |t| = distInt x := rfl
  have ht_le : |t| ≤ 1 / 2 := distInt_le_half x
  have heq : eChar x = eChar t := by
    have hx : x = t + (round x : ℝ) := by dsimp [t]; ring
    rw [hx, eChar_add, eChar_int, mul_one]
  rw [heq]
  have hnorm : ‖eChar t - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
    unfold eChar
    have h1 : Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) - 1 =
        Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((-(Real.pi * t) : ℝ) : ℂ) * Complex.I)) := by
      symm
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      · congr 1; push_cast; ring
      · have h0 : (((Real.pi * t : ℝ) : ℂ) * Complex.I + ((-(Real.pi * t) : ℝ) : ℂ) * Complex.I) = 0 := by
          push_cast; ring
        rw [h0, Complex.exp_zero]
    rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hsin : Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((-(Real.pi * t) : ℝ) : ℂ) * Complex.I) =
        (2 * Complex.I) * (Real.sin (Real.pi * t) : ℂ) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rw [Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    rw [hsin, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  have hpi_t : Real.pi * |t| ≤ Real.pi / 2 := by
    nlinarith [Real.pi_pos]
  have hsin_abs : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * |t|) := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h] at hpi_t ⊢
      rw [abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le h) (by linarith [Real.pi_pos])
    · rw [abs_of_nonpos h] at hpi_t ⊢
      have hneg : Real.pi * t = -(Real.pi * (-t)) := by ring
      rw [hneg, Real.sin_neg, abs_neg, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [hsin_abs]
  have hjordan := Real.mul_le_sin (mul_nonneg Real.pi_pos.le (abs_nonneg t)) hpi_t
  have hcancel : (2 / Real.pi) * (Real.pi * |t|) = 2 * |t| := by
    field_simp [Real.pi_pos.ne']
  rw [hcancel] at hjordan
  linarith [ht_abs]

/-- Geometric series bound on `Ioc u v`. -/
lemma norm_sum_eChar_Ioc_le (u v : ℕ) (x : ℝ) :
    ‖∑ k ∈ Finset.Ioc u v, eChar ((k : ℝ) * x)‖ ≤
      if distInt x = 0 then ((v - u : ℕ) : ℝ)
      else min ((v - u : ℕ) : ℝ) (1 / (2 * distInt x)) := by
  have htriv : ‖∑ k ∈ Finset.Ioc u v, eChar ((k : ℝ) * x)‖ ≤ ((v - u : ℕ) : ℝ) := by
    calc ‖∑ k ∈ Finset.Ioc u v, eChar ((k : ℝ) * x)‖
        ≤ ∑ k ∈ Finset.Ioc u v, ‖eChar ((k : ℝ) * x)‖ := norm_sum_le _ _
      _ = ∑ _k ∈ Finset.Ioc u v, (1 : ℝ) := Finset.sum_congr rfl fun k _ => eChar_norm _
      _ = ((Finset.Ioc u v).card : ℝ) := by simp
      _ = ((v - u : ℕ) : ℝ) := by rw [Nat.card_Ioc]
  split_ifs with h0
  · exact htriv
  · apply le_min htriv
    have hd_pos : 0 < distInt x := lt_of_le_of_ne (distInt_nonneg x) (Ne.symm h0)
    have hden : 4 * distInt x ≤ ‖eChar x - 1‖ := norm_eChar_sub_one x
    have hden_pos : 0 < ‖eChar x - 1‖ := by linarith
    by_cases huv : v ≤ u
    · have hempty : Finset.Ioc u v = ∅ := Finset.Ioc_eq_empty_of_le huv
      rw [hempty, Finset.sum_empty, norm_zero]
      positivity
    · push Not at huv
      have htel : (eChar x - 1) * (∑ k ∈ Finset.Ioc u v, eChar ((k : ℝ) * x)) =
          eChar (((v + 1 : ℕ) : ℝ) * x) - eChar (((u + 1 : ℕ) : ℝ) * x) := by
        rw [Finset.mul_sum]
        have hstep : ∀ k : ℕ, (eChar x - 1) * eChar ((k : ℝ) * x) =
            eChar (((k + 1 : ℕ) : ℝ) * x) - eChar ((k : ℝ) * x) := by
          intro k
          rw [sub_mul, one_mul, ← eChar_add]
          congr 2; push_cast; ring
        simp_rw [hstep]
        have hlen : v = u + (v - u) := by omega
        set d := v - u
        have hIoc : Finset.Ioc u (u + d) = (Finset.range d).image (fun j => u + 1 + j) := by
          ext k
          simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨k - (u + 1), by omega, by omega⟩
          · rintro ⟨j, hj, rfl⟩; omega
        rw [hlen, hIoc, Finset.sum_image (by intro a _ b _ h; dsimp at h; omega)]
        have hcongr : ∑ j ∈ Finset.range d,
            (eChar (((u + 1 + j + 1 : ℕ) : ℝ) * x) - eChar (((u + 1 + j : ℕ) : ℝ) * x)) =
            ∑ j ∈ Finset.range d,
            (eChar (((u + 1 + (j + 1) : ℕ) : ℝ) * x) - eChar (((u + 1 + j : ℕ) : ℝ) * x)) := by
          apply Finset.sum_congr rfl; intro j _; rfl
        rw [hcongr, Finset.sum_range_sub (fun j => eChar (((u + 1 + j : ℕ) : ℝ) * x))]
        have hd1 : u + 1 + d = u + d + 1 := by omega
        rw [hd1, add_zero]
      have hmul_le : ‖eChar x - 1‖ * ‖∑ k ∈ Finset.Ioc u v, eChar ((k : ℝ) * x)‖ ≤ 2 := by
        rw [← norm_mul, htel]
        calc ‖eChar (((v + 1 : ℕ) : ℝ) * x) - eChar (((u + 1 : ℕ) : ℝ) * x)‖
            ≤ ‖eChar (((v + 1 : ℕ) : ℝ) * x)‖ + ‖eChar (((u + 1 : ℕ) : ℝ) * x)‖ := norm_sub_le _ _
          _ = 1 + 1 := by rw [eChar_norm, eChar_norm]
          _ = 2 := by norm_num
      have hmul2 : 4 * distInt x * ‖∑ k ∈ Finset.Ioc u v, eChar ((k : ℝ) * x)‖ ≤ 2 :=
        (mul_le_mul_of_nonneg_right hden (norm_nonneg _)).trans hmul_le
      rw [le_div_iff₀ (by positivity)]
      linarith

/-- Convenient non-branching upper bound for geometric sums. -/
noncomputable def geoBound (L x : ℝ) : ℝ :=
  if distInt x = 0 then L else min L (1 / (2 * distInt x))

lemma geoBound_nonneg {L : ℝ} (hL : 0 ≤ L) (x : ℝ) : 0 ≤ geoBound L x := by
  unfold geoBound
  split_ifs with h
  · exact hL
  · exact le_min hL (by have := distInt_nonneg x; positivity)

lemma geoBound_mono_left {L1 L2 : ℝ} (h : L1 ≤ L2) (x : ℝ) :
    geoBound L1 x ≤ geoBound L2 x := by
  unfold geoBound
  split_ifs
  · exact h
  · exact min_le_min_right _ h

lemma norm_sum_eChar_Ioc_le_geoBound (u v : ℕ) (x : ℝ) :
    ‖∑ k ∈ Finset.Ioc u v, eChar ((k : ℝ) * x)‖ ≤ geoBound ((v - u : ℕ) : ℝ) x :=
  norm_sum_eChar_Ioc_le u v x

/-- Summation by parts for non-negative monotone weights on `Ioc u v`. -/
lemma norm_sum_monotone_eChar_Ioc_le (u v : ℕ) (w : ℕ → ℝ) (W : ℝ) (x : ℝ)
    (hw0 : ∀ k ∈ Finset.Ioc u v, 0 ≤ w k)
    (hwW : ∀ k ∈ Finset.Ioc u v, w k ≤ W)
    (hw_mono : ∀ k1 k2, k1 ∈ Finset.Ioc u v → k2 ∈ Finset.Ioc u v → k1 ≤ k2 → w k1 ≤ w k2) :
    ‖∑ k ∈ Finset.Ioc u v, (w k : ℂ) * eChar ((k : ℝ) * x)‖ ≤
      2 * W * geoBound ((v - u : ℕ) : ℝ) x := by
  by_cases huv : v ≤ u
  · have hempty : Finset.Ioc u v = ∅ := Finset.Ioc_eq_empty_of_le huv
    rw [hempty, Finset.sum_empty, norm_zero]
    have hdiff : v - u = 0 := Nat.sub_eq_zero_of_le huv
    have hg0 : geoBound ((v - u : ℕ) : ℝ) x = 0 := by
      unfold geoBound
      rw [hdiff, Nat.cast_zero]
      split_ifs
      · rfl
      · exact min_eq_left (by have := distInt_nonneg x; positivity)
    rw [hg0, mul_zero]
  · push Not at huv
    set S : ℕ → ℂ := fun k => ∑ j ∈ Finset.Ioc u k, eChar ((j : ℝ) * x)
    set M : ℝ := geoBound ((v - u : ℕ) : ℝ) x
    have hM0 : 0 ≤ M := geoBound_nonneg (Nat.cast_nonneg _) x
    have hS_le : ∀ k, u ≤ k → k ≤ v → ‖S k‖ ≤ M := by
      intro k huk hkv
      exact (norm_sum_eChar_Ioc_le_geoBound u k x).trans
        (geoBound_mono_left (by exact_mod_cast Nat.sub_le_sub_right hkv u) x)
    have hab : ∑ k ∈ Finset.Ioc u v, (w k : ℂ) * eChar ((k : ℝ) * x) =
        (w v : ℂ) * S v - ∑ k ∈ Finset.Ioc u (v - 1), ((w (k + 1) - w k : ℝ) : ℂ) * S k := by
      have hid : ∀ n, u ≤ n →
          ∑ k ∈ Finset.Ioc u n, (w k : ℂ) * eChar ((k : ℝ) * x) =
          (w n : ℂ) * S n - ∑ k ∈ Finset.Ioc u (n - 1), ((w (k + 1) - w k : ℝ) : ℂ) * S k := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base =>
          simp [S]
        | succ n hn ih =>
          have hIoc_succ : Finset.Ioc u (n + 1) = insert (n + 1) (Finset.Ioc u n) := by
            ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hnotmem : n + 1 ∉ Finset.Ioc u n := by simp
          rw [hIoc_succ, Finset.sum_insert hnotmem, ih]
          have hS_succ : S (n + 1) = eChar (((n + 1 : ℕ) : ℝ) * x) + S n := by
            dsimp [S]; rw [hIoc_succ, Finset.sum_insert hnotmem]
          have hsub_succ : n + 1 - 1 = n := Nat.add_sub_cancel n 1
          rw [hsub_succ]
          by_cases hnu : u = n
          · subst hnu
            have hSu : S u = 0 := by simp [S]
            simp [hS_succ, hSu]
          · have hult : u < n := by omega
            have hIoc_n : Finset.Ioc u n = insert n (Finset.Ioc u (n - 1)) := by
              ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
            have hnotmem_n : n ∉ Finset.Ioc u (n - 1) := by simp; omega
            rw [hIoc_n, Finset.sum_insert hnotmem_n, hS_succ]
            push_cast
            ring
      exact hid v huv.le
    rw [hab]
    have hv_mem : v ∈ Finset.Ioc u v := Finset.mem_Ioc.mpr ⟨huv, le_rfl⟩
    have hwv0 : 0 ≤ w v := hw0 v hv_mem
    have hwvW : w v ≤ W := hwW v hv_mem
    have hsum_diff : ∑ k ∈ Finset.Ioc u (v - 1), (w (k + 1) - w k) = w v - w (u + 1) := by
      have hlen : v - 1 = u + (v - 1 - u) := by omega
      set d := v - 1 - u
      have hIoc : Finset.Ioc u (u + d) = (Finset.range d).image (fun j => u + 1 + j) := by
        ext k
        simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨k - (u + 1), by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega
      rw [hlen, hIoc, Finset.sum_image (by intro a _ b _ h; dsimp at h; omega)]
      have hcongr : ∑ j ∈ Finset.range d, (w (u + 1 + j + 1) - w (u + 1 + j)) =
          ∑ j ∈ Finset.range d, (w (u + 1 + (j + 1)) - w (u + 1 + j)) := by
        apply Finset.sum_congr rfl; intro j _; rfl
      rw [hcongr, Finset.sum_range_sub (fun j => w (u + 1 + j))]
      have hd1 : u + 1 + d = v := by dsimp [d]; omega
      rw [hd1, add_zero]
    calc ‖(w v : ℂ) * S v - ∑ k ∈ Finset.Ioc u (v - 1), ((w (k + 1) - w k : ℝ) : ℂ) * S k‖
        ≤ ‖(w v : ℂ) * S v‖ + ‖∑ k ∈ Finset.Ioc u (v - 1), ((w (k + 1) - w k : ℝ) : ℂ) * S k‖ :=
          norm_sub_le _ _
      _ ≤ w v * M + ∑ k ∈ Finset.Ioc u (v - 1), (w (k + 1) - w k) * M := by
          gcongr
          · rw [norm_mul, Complex.norm_of_nonneg hwv0]
            exact mul_le_mul_of_nonneg_left (hS_le v huv.le le_rfl) hwv0
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
            have hk' := Finset.mem_Ioc.mp hk
            have hk_mem : k ∈ Finset.Ioc u v := Finset.mem_Ioc.mpr ⟨hk'.1, by omega⟩
            have hk1_mem : k + 1 ∈ Finset.Ioc u v := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
            have hdiff0 : 0 ≤ w (k + 1) - w k :=
              sub_nonneg.mpr (hw_mono k (k + 1) hk_mem hk1_mem (Nat.le_succ k))
            rw [norm_mul, Complex.norm_of_nonneg hdiff0]
            exact mul_le_mul_of_nonneg_left (hS_le k hk'.1.le (by omega)) hdiff0
      _ = (w v + (w v - w (u + 1))) * M := by
          rw [← Finset.sum_mul, hsum_diff]; ring
      _ ≤ 2 * W * M := by
          have hu1_mem : u + 1 ∈ Finset.Ioc u v := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
          have hwu1 : 0 ≤ w (u + 1) := hw0 (u + 1) hu1_mem
          nlinarith

/-- Mobius inversion for coprimality to `q` on `Ioc u v`. -/
lemma sum_coprime_Ioc_eq_moebius (q u v : ℕ) (hq : 1 ≤ q) (F : ℕ → ℂ) :
    (∑ n ∈ (Finset.Ioc u v).filter (fun n => Nat.Coprime n q), F n) =
      ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ l ∈ Finset.Ioc (u / d) (v / d), F (d * l) := by
  have hind : ∀ n : ℕ, 1 ≤ n →
      (if Nat.Coprime n q then (1 : ℂ) else 0) =
        ∑ d ∈ q.divisors, if d ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0 := by
    intro n hn
    have hgcd_pos : 1 ≤ Nat.gcd n q := Nat.gcd_pos_of_pos_left q (by omega)
    have hsub : (Nat.gcd n q).divisors = q.divisors.filter (fun d => d ∣ n) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨hdn, hdq⟩, _⟩; exact ⟨⟨hdq, by omega⟩, hdn⟩
      · rintro ⟨⟨hdq, _⟩, hdn⟩; exact ⟨⟨hdn, hdq⟩, by omega⟩
    rw [← Finset.sum_filter, ← hsub]
    by_cases hcop : Nat.Coprime n q
    · rw [if_pos hcop]
      have hg1 : Nat.gcd n q = 1 := hcop
      rw [hg1]
      simp
    · rw [if_neg hcop]
      have hgt1 : 1 < Nat.gcd n q := by
        have hne1 : Nat.gcd n q ≠ 1 := hcop
        omega
      have hzero : ∑ d ∈ (Nat.gcd n q).divisors, ArithmeticFunction.moebius d = 0 := by
        have h := ArithmeticFunction.moebius_mul_coe_zeta
        have hval := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd n q)) h
        rw [ArithmeticFunction.mul_apply] at hval
        simp only [ArithmeticFunction.one_apply, show Nat.gcd n q ≠ 1 by omega, ite_false] at hval
        rw [← hval]
        symm
        rw [Nat.sum_divisorsAntidiagonal (f := fun a b =>
          ArithmeticFunction.moebius a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)]
        apply Finset.sum_congr rfl
        intro d hd
        have hpos : Nat.gcd n q / d ≠ 0 := by
          have hdvd := Nat.dvd_of_mem_divisors hd
          have hd_pos := Nat.pos_of_dvd_of_pos hdvd (by omega)
          have hdiv_pos := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd_pos
          omega
        simp [ArithmeticFunction.zeta_apply, hpos]
      have hc : (∑ d ∈ (Nat.gcd n q).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ)) =
          (((∑ d ∈ (Nat.gcd n q).divisors, ArithmeticFunction.moebius d : ℤ) : ℂ)) := by
        push_cast; rfl
      rw [hc, hzero, Int.cast_zero]
  calc ∑ n ∈ (Finset.Ioc u v).filter (fun n => Nat.Coprime n q), F n
      = ∑ n ∈ Finset.Ioc u v, (if Nat.Coprime n q then (1 : ℂ) else 0) * F n := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro n _; split_ifs <;> simp
    _ = ∑ n ∈ Finset.Ioc u v,
          (∑ d ∈ q.divisors, if d ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) * F n := by
        apply Finset.sum_congr rfl
        intro n hn
        have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
        rw [hind n hn1]
    _ = ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          ∑ n ∈ (Finset.Ioc u v).filter (fun n => d ∣ n), F n := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro d _
        rw [Finset.mul_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n _; split_ifs <;> simp
    _ = ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          ∑ l ∈ Finset.Ioc (u / d) (v / d), F (d * l) := by
        apply Finset.sum_congr rfl
        intro d hd
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (by omega)
        congr 1
        refine Finset.sum_bij (fun n _ => n / d) ?_ ?_ ?_ ?_
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
          obtain ⟨⟨hun, hnv⟩, ⟨k, rfl⟩⟩ := hn
          rw [Nat.mul_div_cancel_left k hd_pos]
          exact ⟨(Nat.div_lt_iff_lt_mul hd_pos).mpr (by rw [mul_comm]; exact hun),
            (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hnv)⟩
        · intro n1 hn1 n2 hn2 hdiv
          obtain ⟨_, h1⟩ := Finset.mem_filter.mp hn1
          obtain ⟨_, h2⟩ := Finset.mem_filter.mp hn2
          rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, hdiv]
        · intro l hl
          simp only [Finset.mem_Ioc] at hl
          refine ⟨d * l, ?_, Nat.mul_div_cancel_left l hd_pos⟩
          simp only [Finset.mem_filter, Finset.mem_Ioc]
          exact ⟨⟨by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hd_pos).mp hl.1,
            by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd_pos).mp hl.2⟩, dvd_mul_right d l⟩
        · intro n hn
          obtain ⟨_, hdvd⟩ := Finset.mem_filter.mp hn
          rw [Nat.mul_div_cancel' hdvd]

/-- Harmonic sum bound: `∑ k ∈ Icc 1 n, (1 / k : ℝ) ≤ 1 + Real.log n`. -/
lemma harmonic_le_one_add_log (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlog : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
      rw [inv_div] at h1
      have heq : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      linarith
    linarith

/-- For any nonempty finite set `T` of positive naturals, `∑ j ∈ T, 1 / j ≤ 1 + log |T|`. -/
lemma sum_inv_finset_pos_le {T : Finset ℕ} (hT : T.Nonempty) (hpos : ∀ j ∈ T, 1 ≤ j) :
    (∑ j ∈ T, (1 : ℝ) / (j : ℝ)) ≤ 1 + Real.log (T.card : ℝ) := by
  let e : Fin T.card ↪o ℕ := T.orderEmbOfFin rfl
  have hge : ∀ i : Fin T.card, i.val + 1 ≤ e i := by
    intro ⟨m, hm⟩
    induction m with
    | zero =>
      exact hpos (e ⟨0, hm⟩) (Finset.orderEmbOfFin_mem T rfl ⟨0, hm⟩)
    | succ m ih =>
      have hlt : e ⟨m, by omega⟩ < e ⟨m + 1, hm⟩ := e.strictMono (by show m < m + 1; omega)
      have hprev := ih (by omega)
      dsimp at hprev ⊢
      omega
  have hsum_eq : ∑ j ∈ T, (1 : ℝ) / (j : ℝ) = ∑ i : Fin T.card, (1 : ℝ) / (e i : ℝ) := by
    symm
    refine Finset.sum_bij (fun i _ => e i) (fun i _ => Finset.orderEmbOfFin_mem T rfl i)
      (fun _ _ _ _ h => e.injective h) ?_ (fun _ _ => rfl)
    intro j hj
    have hr := Finset.range_orderEmbOfFin T rfl
    have hj' : j ∈ Set.range e := by rw [hr]; exact hj
    obtain ⟨i, rfl⟩ := hj'
    exact ⟨i, Finset.mem_univ i, rfl⟩
  rw [hsum_eq]
  have hle : ∑ i : Fin T.card, (1 : ℝ) / (e i : ℝ) ≤
      ∑ i : Fin T.card, (1 : ℝ) / ((i.val + 1 : ℕ) : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hge i)
  have hIcc : ∑ i : Fin T.card, (1 : ℝ) / ((i.val + 1 : ℕ) : ℝ) =
      ∑ j ∈ Finset.Icc 1 T.card, (1 : ℝ) / (j : ℝ) := by
    refine Finset.sum_bij (fun i _ => i.val + 1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i _; exact Finset.mem_Icc.mpr ⟨by omega, i.isLt⟩
    · intro i1 _ i2 _ h; exact Fin.ext (by omega)
    · intro j hj
      have hj' := Finset.mem_Icc.mp hj
      exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  exact (hle.trans_eq hIcc).trans (harmonic_le_one_add_log T.card (Finset.card_pos.mpr hT))

/-- Sum of `min(L, 1 / (2 * |x0 + k * Δ|))` along any finite set `S ⊆ ℕ` with step `Δ > 0`. -/
lemma sum_min_linear_prog {S : Finset ℕ} {L x0 Δ : ℝ}
    (hL : 0 ≤ L) (hΔ : 0 < Δ) (hS : S.Nonempty) :
    (∑ k ∈ S, if x0 + (k : ℝ) * Δ = 0 then L else min L (1 / (2 * |x0 + (k : ℝ) * Δ|))) ≤
      3 * L + (1 / Δ) * (1 + Real.log (S.card : ℝ)) := by
  set c : ℤ := round (-x0 / Δ)
  have hbound : ∀ k ∈ S,
      (if x0 + (k : ℝ) * Δ = 0 then L else min L (1 / (2 * |x0 + (k : ℝ) * Δ|))) ≤
        if ((k : ℤ) - c).natAbs ≤ 1 then L
        else 1 / (2 * (((((k : ℤ) - c).natAbs - 1 : ℕ) : ℝ) * Δ)) := by
    intro k _
    split_ifs with h0 h1 h1
    · exact le_rfl
    · exfalso
      have hkc : (k : ℝ) = -x0 / Δ := by
        field_simp [hΔ.ne']
        linarith
      have hdiff : |(k : ℝ) - (c : ℝ)| ≤ 1 / 2 := by
        rw [hkc]; exact abs_sub_round (-x0 / Δ)
      have hnat : (((k : ℤ) - c).natAbs : ℝ) ≤ 1 / 2 := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast]
        exact hdiff
      have : ((k : ℤ) - c).natAbs = 0 := by
        by_contra hne
        have : (1 : ℝ) ≤ (((k : ℤ) - c).natAbs : ℝ) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
        linarith
      omega
    · exact min_le_left _ _
    · apply le_trans (min_le_right _ _)
      have hge2 : 2 ≤ ((k : ℤ) - c).natAbs := by omega
      have habs_sub : |((k : ℤ) : ℝ) - (-x0 / Δ)| ≥ (((k : ℤ) - c).natAbs : ℝ) - 1 / 2 := by
        have htri : |((k : ℤ) : ℝ) - (c : ℝ)| ≤
            |((k : ℤ) : ℝ) - (-x0 / Δ)| + |(-x0 / Δ) - (c : ℝ)| := by
          simpa only [sub_add_sub_cancel] using
            abs_add_le (((k : ℤ) : ℝ) - (-x0 / Δ)) ((-x0 / Δ) - (c : ℝ))
        have hround : |(-x0 / Δ) - (c : ℝ)| ≤ 1 / 2 := abs_sub_round _
        have heq_kc : |((k : ℤ) : ℝ) - (c : ℝ)| = (((k : ℤ) - c).natAbs : ℝ) := by
          calc |((k : ℤ) : ℝ) - (c : ℝ)| = |(((k : ℤ) - c : ℤ) : ℝ)| := by push_cast; rfl
            _ = ((|(k : ℤ) - c| : ℤ) : ℝ) := by rw [Int.cast_abs]
            _ = (((k : ℤ) - c).natAbs : ℝ) := by rw [← Int.natCast_natAbs, Int.cast_natCast]
        linarith
      have hge_nat : ((((k : ℤ) - c).natAbs - 1 : ℕ) : ℝ) ≤ |((k : ℤ) : ℝ) - (-x0 / Δ)| := by
        have hcast : ((((k : ℤ) - c).natAbs - 1 : ℕ) : ℝ) = (((k : ℤ) - c).natAbs : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        linarith
      have hmul : ((((k : ℤ) - c).natAbs - 1 : ℕ) : ℝ) * Δ ≤ |x0 + (k : ℝ) * Δ| := by
        have heq0 : x0 + (k : ℝ) * Δ = (((k : ℤ) : ℝ) - (-x0 / Δ)) * Δ := by
          push_cast; field_simp [hΔ.ne']; ring
        have heq : |x0 + (k : ℝ) * Δ| = |((k : ℤ) : ℝ) - (-x0 / Δ)| * Δ := by
          rw [heq0, abs_mul, abs_of_pos hΔ]
        rw [heq]
        exact mul_le_mul_of_nonneg_right hge_nat hΔ.le
      have hpos_lhs : 0 < 2 * (((((k : ℤ) - c).natAbs - 1 : ℕ) : ℝ) * Δ) := by
        have : (1 : ℝ) ≤ ((((k : ℤ) - c).natAbs - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ ((k : ℤ) - c).natAbs - 1)
        positivity
      exact one_div_le_one_div_of_le hpos_lhs (by linarith)
  refine (Finset.sum_le_sum hbound).trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not S (fun k : ℕ => ((k : ℤ) - c).natAbs ≤ 1)]
  have hnear : ∑ k ∈ S.filter (fun k : ℕ => ((k : ℤ) - c).natAbs ≤ 1),
      (if ((k : ℤ) - c).natAbs ≤ 1 then L
       else 1 / (2 * (((((k : ℤ) - c).natAbs - 1 : ℕ) : ℝ) * Δ))) ≤ 3 * L := by
    have hcongr : ∑ k ∈ S.filter (fun k : ℕ => ((k : ℤ) - c).natAbs ≤ 1),
        (if ((k : ℤ) - c).natAbs ≤ 1 then L
         else 1 / (2 * (((((k : ℤ) - c).natAbs - 1 : ℕ) : ℝ) * Δ))) =
        ((S.filter (fun k : ℕ => ((k : ℤ) - c).natAbs ≤ 1)).card : ℝ) * L := by
      calc ∑ k ∈ S.filter (fun k : ℕ => ((k : ℤ) - c).natAbs ≤ 1),
            (if ((k : ℤ) - c).natAbs ≤ 1 then L
             else 1 / (2 * (((((k : ℤ) - c).natAbs - 1 : ℕ) : ℝ) * Δ)))
          = ∑ _k ∈ S.filter (fun k : ℕ => ((k : ℤ) - c).natAbs ≤ 1), L :=
            Finset.sum_congr rfl fun k hk => if_pos (Finset.mem_filter.mp hk).2
        _ = ((S.filter (fun k : ℕ => ((k : ℤ) - c).natAbs ≤ 1)).card : ℝ) * L := by simp
    rw [hcongr]
    have hcard3 : (S.filter (fun k : ℕ => ((k : ℤ) - c).natAbs ≤ 1)).card ≤ 3 := by
      have hinj : (S.filter (fun k : ℕ => ((k : ℤ) - c).natAbs ≤ 1)).card ≤
          (({c - 1, c, c + 1} : Finset ℤ)).card := by
        refine Finset.card_le_card_of_injOn (fun k : ℕ => (k : ℤ)) ?_ ?_
        · intro k hk
          have hle := (Finset.mem_filter.mp hk).2
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
          omega
        · intro a _ b _ h; dsimp at h; exact_mod_cast h
      have hc3 : ({c - 1, c, c + 1} : Finset ℤ).card ≤ 3 := by
        have h1 := Finset.card_insert_le (c - 1) {c, c + 1}
        have h2 := Finset.card_insert_le c {c + 1}
        rw [Finset.card_singleton] at h2
        omega
      exact hinj.trans hc3
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard3) hL
  have hfar : ∑ k ∈ S.filter (fun k : ℕ => ¬ ((k : ℤ) - c).natAbs ≤ 1),
      (if ((k : ℤ) - c).natAbs ≤ 1 then L
       else 1 / (2 * (((((k : ℤ) - c).natAbs - 1 : ℕ) : ℝ) * Δ))) ≤
      (1 / Δ) * (1 + Real.log (S.card : ℝ)) := by
    set Sfar : Finset ℕ := S.filter (fun k : ℕ => ¬ ((k : ℤ) - c).natAbs ≤ 1)
    have hrewrite : ∑ k ∈ Sfar,
        (if ((k : ℤ) - c).natAbs ≤ 1 then L
         else 1 / (2 * (((((k : ℤ) - c).natAbs - 1 : ℕ) : ℝ) * Δ))) =
        (1 / (2 * Δ)) * ∑ k ∈ Sfar, (1 : ℝ) / ((((k : ℤ) - c).natAbs - 1 : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [if_neg (Finset.mem_filter.mp hk).2]
      ring
    rw [hrewrite]
    -- Split Sfar into k > c (Spos) and k < c (Sneg), each injecting into ℕ+
    rw [← Finset.sum_filter_add_sum_filter_not Sfar (fun k : ℕ => c < (k : ℤ))]
    have hside : ∀ (U : Finset ℕ), U ⊆ Sfar →
        (∀ k1 ∈ U, ∀ k2 ∈ U, ((k1 : ℤ) - c).natAbs = ((k2 : ℤ) - c).natAbs → k1 = k2) →
        ∑ k ∈ U, (1 : ℝ) / ((((k : ℤ) - c).natAbs - 1 : ℕ) : ℝ) ≤ 1 + Real.log (S.card : ℝ) := by
      intro U hU hinj
      by_cases hUne : U.Nonempty
      · set T : Finset ℕ := U.image (fun k : ℕ => ((k : ℤ) - c).natAbs - 1)
        have hTne : T.Nonempty := hUne.image _
        have hTpos : ∀ j ∈ T, 1 ≤ j := by
          intro j hj
          obtain ⟨k, hkU, rfl⟩ := Finset.mem_image.mp hj
          have hkfar := (Finset.mem_filter.mp (hU hkU)).2
          omega
        have hinj' : Set.InjOn (fun k : ℕ => ((k : ℤ) - c).natAbs - 1) (U : Set ℕ) := by
          intro k1 hk1 k2 hk2 heq
          dsimp at heq
          have h1 := (Finset.mem_filter.mp (hU hk1)).2
          have h2 := (Finset.mem_filter.mp (hU hk2)).2
          exact hinj k1 hk1 k2 hk2 (by omega)
        have hsum_img : ∑ k ∈ U, (1 : ℝ) / ((((k : ℤ) - c).natAbs - 1 : ℕ) : ℝ) =
            ∑ j ∈ T, (1 : ℝ) / (j : ℝ) :=
          (Finset.sum_image (f := fun j : ℕ => (1 : ℝ) / (j : ℝ)) hinj').symm
        rw [hsum_img]
        refine (sum_inv_finset_pos_le hTne hTpos).trans ?_
        have hcard_le : T.card ≤ S.card := by
          calc T.card ≤ U.card := Finset.card_image_le
            _ ≤ Sfar.card := Finset.card_le_card hU
            _ ≤ S.card := Finset.card_filter_le _ _
        have hTcard_pos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hTne
        have hlog_le : Real.log (T.card : ℝ) ≤ Real.log (S.card : ℝ) :=
          Real.log_le_log hTcard_pos (by exact_mod_cast hcard_le)
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hUne, Finset.sum_empty]
        have hS1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
        linarith [Real.log_nonneg hS1]
    have h1 := hside (Sfar.filter (fun k : ℕ => c < (k : ℤ))) (Finset.filter_subset _ _) (by
      intro k1 hk1 k2 hk2 heq
      have hlt1 := (Finset.mem_filter.mp hk1).2
      have hlt2 := (Finset.mem_filter.mp hk2).2
      omega)
    have h2 := hside (Sfar.filter (fun k : ℕ => ¬ c < (k : ℤ))) (Finset.filter_subset _ _) (by
      intro k1 hk1 k2 hk2 heq
      have hle1 := (Finset.mem_filter.mp hk1).2
      have hle2 := (Finset.mem_filter.mp hk2).2
      omega)
    have hsum2 : (∑ k ∈ Sfar.filter (fun k : ℕ => c < (k : ℤ)),
          (1 : ℝ) / ((((k : ℤ) - c).natAbs - 1 : ℕ) : ℝ)) +
        (∑ k ∈ Sfar.filter (fun k : ℕ => ¬ c < (k : ℤ)),
          (1 : ℝ) / ((((k : ℤ) - c).natAbs - 1 : ℕ) : ℝ)) ≤ 2 * (1 + Real.log (S.card : ℝ)) := by
      linarith
    calc (1 / (2 * Δ)) * ((∑ k ∈ Sfar.filter (fun k : ℕ => c < (k : ℤ)),
            (1 : ℝ) / ((((k : ℤ) - c).natAbs - 1 : ℕ) : ℝ)) +
          (∑ k ∈ Sfar.filter (fun k : ℕ => ¬ c < (k : ℤ)),
            (1 : ℝ) / ((((k : ℤ) - c).natAbs - 1 : ℕ) : ℝ)))
        ≤ (1 / (2 * Δ)) * (2 * (1 + Real.log (S.card : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum2 (by positivity)
      _ = (1 / Δ) * (1 + Real.log (S.card : ℝ)) := by field_simp [hΔ.ne']
  linarith

/-- Helper: injectivity of `r ↦ (a * r + t0) mod q'` on `range q'` when `gcd(|a|, q') = 1`. -/
lemma coprime_affine_mod_inj {q' : ℕ} {a t0 : ℤ} (hq' : 1 ≤ q') (hcop : a.natAbs.Coprime q') :
    Set.InjOn (fun r : ℕ => ((a * (r : ℤ) + t0).emod (q' : ℤ)).toNat) (Finset.range q' : Set ℕ) := by
  intro r1 hr1 r2 hr2 heq
  have hr1' : r1 < q' := Finset.mem_range.mp hr1
  have hr2' : r2 < q' := Finset.mem_range.mp hr2
  have hq'_pos : (0 : ℤ) < (q' : ℤ) := by exact_mod_cast hq'
  have hnn1 : 0 ≤ (a * (r1 : ℤ) + t0).emod (q' : ℤ) := Int.emod_nonneg _ hq'_pos.ne'
  have hnn2 : 0 ≤ (a * (r2 : ℤ) + t0).emod (q' : ℤ) := Int.emod_nonneg _ hq'_pos.ne'
  have hmod : (a * (r1 : ℤ) + t0).emod (q' : ℤ) = (a * (r2 : ℤ) + t0).emod (q' : ℤ) := by
    have := congrArg (fun n : ℕ => (n : ℤ)) heq
    rwa [Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2] at this
  have hdvd : (q' : ℤ) ∣ a * ((r1 : ℤ) - (r2 : ℤ)) := by
    have h1 : (q' : ℤ) ∣ (a * (r1 : ℤ) + t0) - (a * (r2 : ℤ) + t0) :=
      Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod)
    have h2 : a * (r1 : ℤ) + t0 - (a * (r2 : ℤ) + t0) = a * ((r1 : ℤ) - (r2 : ℤ)) := by ring
    rwa [h2] at h1
  have hdvd_nat : q' ∣ (a * ((r1 : ℤ) - (r2 : ℤ))).natAbs := Int.natCast_dvd.mp hdvd
  rw [Int.natAbs_mul] at hdvd_nat
  have hdvd_diff : q' ∣ ((r1 : ℤ) - (r2 : ℤ)).natAbs := hcop.symm.dvd_of_dvd_mul_left hdvd_nat
  have hlt : ((r1 : ℤ) - (r2 : ℤ)).natAbs < q' := by omega
  have h0 : ((r1 : ℤ) - (r2 : ℤ)).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_diff hlt
  omega

/-- Core Diophantine sum bound: for `q' ≥ 1`, `gcd(|a|, q') = 1`, `y = a / q' + β'`,
    and `q' * (q' * |β'|) ≤ 1 / 4`, we have
    `∑ m ∈ Icc 1 M, geoBound L' (m * y) ≤ 8*(M + q')*(1 + log q') +
      min(M*L'/q', (1 + log M)/(2*q'*|β'|)) + 12*q'*M*L'*|β'| + 4*M*(1 + log M)`. -/
theorem sum_geoBound_diophantine
    {M q' : ℕ} {a : ℤ} {L' β' : ℝ}
    (hM : 1 ≤ M) (hq' : 1 ≤ q') (hcop : a.natAbs.Coprime q')
    (hL' : 0 ≤ L') (hsmall : (q' : ℝ) * ((q' : ℝ) * |β'|) ≤ 1 / 4) :
    (∑ m ∈ Finset.Icc 1 M, geoBound L' ((m : ℝ) * ((a : ℝ) / (q' : ℝ) + β'))) ≤
      8 * ((M : ℝ) + (q' : ℝ)) * (1 + Real.log (q' : ℝ)) +
      (if β' = 0 then (M : ℝ) * L' / (q' : ℝ)
       else min ((M : ℝ) * L' / (q' : ℝ)) ((1 + Real.log (M : ℝ)) / (2 * (q' : ℝ) * |β'|))) +
      12 * (q' : ℝ) * (M : ℝ) * L' * |β'| +
      4 * (M : ℝ) * (1 + Real.log (M : ℝ)) := by
  set y : ℝ := (a : ℝ) / (q' : ℝ) + β'
  have hq'_pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hlogq0 : 0 ≤ Real.log (q' : ℝ) := Real.log_nonneg (by exact_mod_cast hq')
  have hlogM0 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M)
    (fun m : ℕ => (1 : ℝ) / (2 * (q' : ℝ)) ≤ distInt ((m : ℝ) * y))]
  -- PART A: Far terms
  have hfar : ∑ m ∈ (Finset.Icc 1 M).filter (fun m : ℕ => (1 : ℝ) / (2 * (q' : ℝ)) ≤ distInt ((m : ℝ) * y)),
      geoBound L' ((m : ℝ) * y) ≤
      8 * ((M : ℝ) + (q' : ℝ)) * (1 + Real.log (q' : ℝ)) := by
    set K := M / q' + 1
    have hK_le : (K : ℝ) * (q' : ℝ) ≤ (M : ℝ) + (q' : ℝ) := by
      have h1 : (M / q') * q' ≤ M := Nat.div_mul_le_self M q'
      have h2 : K * q' ≤ M + q' := by dsimp [K]; nlinarith
      exact_mod_cast h2
    set Sfar : Finset ℕ := (Finset.Icc 1 M).filter (fun m : ℕ => (1 : ℝ) / (2 * (q' : ℝ)) ≤ distInt ((m : ℝ) * y))
    have hcover : ∑ m ∈ Sfar, geoBound L' ((m : ℝ) * y) ≤
        ∑ k ∈ Finset.range K,
          ∑ r ∈ (Finset.range q').filter (fun r => k * q' + r ∈ Sfar),
            1 / (2 * distInt (((k * q' + r : ℕ) : ℝ) * y)) := by
      have h1 : ∑ m ∈ Sfar, geoBound L' ((m : ℝ) * y) ≤
          ∑ m ∈ Sfar, (1 / (2 * distInt ((m : ℝ) * y))) := by
        apply Finset.sum_le_sum
        intro m hm
        have hd := (Finset.mem_filter.mp hm).2
        have hd_pos : 0 < distInt ((m : ℝ) * y) := lt_of_lt_of_le (by positivity) hd
        unfold geoBound
        rw [if_neg hd_pos.ne']
        exact min_le_right _ _
      refine h1.trans_eq ?_
      have hprod_eq :
          ∑ k ∈ Finset.range K,
            ∑ r ∈ (Finset.range q').filter (fun r => k * q' + r ∈ Sfar),
              1 / (2 * distInt (((k * q' + r : ℕ) : ℝ) * y)) =
          ∑ p ∈ ((Finset.range K) ×ˢ (Finset.range q')).filter (fun p => p.1 * q' + p.2 ∈ Sfar),
            1 / (2 * distInt (((p.1 * q' + p.2 : ℕ) : ℝ) * y)) := by
        rw [Finset.sum_filter, Finset.sum_product]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_filter]
      rw [hprod_eq]
      refine Finset.sum_bij (fun m _ => (m / q', m % q')) ?_ ?_ ?_ ?_
      · intro m hm
        have hm' := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
          Finset.mem_range.mpr (Nat.mod_lt m hq')⟩, ?_⟩
        · have := Nat.div_le_div_right (c := q') hm'.2; omega
        · dsimp only
          have hdiv := Nat.div_add_mod m q'
          rw [mul_comm] at hdiv
          rwa [hdiv]
      · intro m1 _ m2 _ heq
        have h1 : m1 / q' = m2 / q' := congrArg Prod.fst heq
        have h2 : m1 % q' = m2 % q' := congrArg Prod.snd heq
        have hd1 := Nat.div_add_mod m1 q'
        have hd2 := Nat.div_add_mod m2 q'
        rw [h1, h2] at hd1
        omega
      · intro p hp
        obtain ⟨hp_prod, hp_far⟩ := Finset.mem_filter.mp hp
        obtain ⟨hk, hr⟩ := Finset.mem_product.mp hp_prod
        have hr' : p.2 < q' := Finset.mem_range.mp hr
        refine ⟨p.1 * q' + p.2, hp_far, Prod.ext ?_ ?_⟩
        · dsimp only; rw [mul_comm, Nat.mul_add_div hq', Nat.div_eq_of_lt hr', add_zero]
        · dsimp only; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr']
      · intro m _
        dsimp only
        have hdiv := Nat.div_add_mod m q'
        rw [mul_comm] at hdiv
        rw [hdiv]
    refine hcover.trans ?_
    have hblock : ∀ k ∈ Finset.range K,
        (∑ r ∈ (Finset.range q').filter (fun r => k * q' + r ∈ Sfar),
          1 / (2 * distInt (((k * q' + r : ℕ) : ℝ) * y))) ≤
        8 * (q' : ℝ) * (1 + Real.log (q' : ℝ)) := by
      intro k _
      set θ : ℝ := ((k * q' : ℕ) : ℝ) * β'
      set t0 : ℤ := round ((q' : ℝ) * θ)
      set res : ℕ → ℕ := fun r => ((a * (r : ℤ) + t0) % (q' : ℤ)).toNat
      set dr : ℕ → ℕ := fun r => min (res r) (q' - res r)
      set U := (Finset.range q').filter (fun r => k * q' + r ∈ Sfar)
      have hres_lt : ∀ r, res r < q' := by
        intro r
        have hq'_pos_z : (0 : ℤ) < (q' : ℤ) := by exact_mod_cast hq'
        have hlt := Int.emod_lt_of_pos (a * (r : ℤ) + t0) hq'_pos_z
        have hnn := Int.emod_nonneg (a * (r : ℤ) + t0) hq'_pos_z.ne'
        dsimp [res]
        omega
      have hdist_lb : ∀ r ∈ U, 2 ≤ dr r →
          (((dr r - 1 : ℕ) : ℝ)) / (q' : ℝ) ≤ distInt (((k * q' + r : ℕ) : ℝ) * y) := by
        intro r hr hdr
        have hr_lt : r < q' := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        set z : ℝ := ((k * q' + r : ℕ) : ℝ) * y
        set j : ℤ := round z
        have hdist_z : distInt z = |z - (j : ℝ)| := rfl
        have hdecomp : z = ((a * (r : ℤ) + t0 : ℤ) : ℝ) / (q' : ℝ) +
            (θ - (t0 : ℝ) / (q' : ℝ)) + (r : ℝ) * β' + ((k * a : ℤ) : ℝ) := by
          dsimp [z, y, θ]
          push_cast
          field_simp [hq'_pos.ne']
          ring
        have herr : |(θ - (t0 : ℝ) / (q' : ℝ)) + (r : ℝ) * β'| ≤ 3 / (4 * (q' : ℝ)) := by
          have h1 : |θ - (t0 : ℝ) / (q' : ℝ)| ≤ 1 / (2 * (q' : ℝ)) := by
            have hrnd : |(q' : ℝ) * θ - (t0 : ℝ)| ≤ 1 / 2 := abs_sub_round _
            have hmul : |θ - (t0 : ℝ) / (q' : ℝ)| = |(q' : ℝ) * θ - (t0 : ℝ)| / (q' : ℝ) := by
              have h_eq : θ - (t0 : ℝ) / (q' : ℝ) = ((q' : ℝ) * θ - (t0 : ℝ)) / (q' : ℝ) := by
                field_simp [hq'_pos.ne']
              rw [h_eq, abs_div, abs_of_pos hq'_pos]
            rw [hmul, div_le_iff₀ hq'_pos]
            have : (1 / (2 * (q' : ℝ))) * (q' : ℝ) = 1 / 2 := by field_simp [hq'_pos.ne']
            linarith
          have h2 : |(r : ℝ) * β'| ≤ 1 / (4 * (q' : ℝ)) := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
            have hr_le : (r : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hr_lt.le
            have hq2 : (r : ℝ) * |β'| ≤ (q' : ℝ) * |β'| := mul_le_mul_of_nonneg_right hr_le (abs_nonneg _)
            rw [le_div_iff₀ (by positivity)]
            nlinarith
          have htri := abs_add_le (θ - (t0 : ℝ) / (q' : ℝ)) ((r : ℝ) * β')
          have hadd : 1 / (2 * (q' : ℝ)) + 1 / (4 * (q' : ℝ)) = 3 / (4 * (q' : ℝ)) := by
            field_simp [hq'_pos.ne']; ring
          linarith
        have hdist_rat : (dr r : ℝ) / (q' : ℝ) ≤
            |((a * (r : ℤ) + t0 : ℤ) : ℝ) / (q' : ℝ) + ((k * a : ℤ) : ℝ) - (j : ℝ)| := by
          set m_int : ℤ := a * (r : ℤ) + t0 + (q' : ℤ) * (k * a - j)
          have hnum : ((a * (r : ℤ) + t0 : ℤ) : ℝ) / (q' : ℝ) + ((k * a : ℤ) : ℝ) - (j : ℝ) =
              (m_int : ℝ) / (q' : ℝ) := by
            dsimp [m_int]; push_cast; field_simp [hq'_pos.ne']; ring
          rw [hnum, abs_div, abs_of_pos hq'_pos]
          apply div_le_div_of_nonneg_right _ hq'_pos.le
          have hq'_pos_z : (0 : ℤ) < (q' : ℤ) := by exact_mod_cast hq'
          have hmod_eq : m_int % (q' : ℤ) = (res r : ℤ) := by
            dsimp [m_int, res]
            rw [Int.add_mul_emod_self_left]
            exact (Int.toNat_of_nonneg (Int.emod_nonneg _ hq'_pos_z.ne')).symm
          have hdiv := Int.emod_add_mul_ediv m_int (q' : ℤ)
          rw [hmod_eq] at hdiv
          set qv := m_int / (q' : ℤ)
          have hres_lt' := hres_lt r
          have hnat_le : (dr r : ℤ) ≤ |m_int| := by
            by_cases hqv : 0 ≤ qv
            · have hle1 : (res r : ℤ) ≤ m_int := by nlinarith
              have h1 : (dr r : ℤ) ≤ (res r : ℤ) := by exact_mod_cast Nat.min_le_left _ _
              have h2 : m_int ≤ |m_int| := le_abs_self m_int
              linarith
            · have hqv_le : qv ≤ -1 := by omega
              have hle2 : m_int ≤ (res r : ℤ) - (q' : ℤ) := by nlinarith
              have h2 : (q' - res r : ℤ) ≤ -m_int := by linarith
              have h1 : (dr r : ℤ) ≤ ((q' - res r : ℕ) : ℤ) := by
                exact_mod_cast Nat.min_le_right (res r) (q' - res r)
              have hcast : ((q' - res r : ℕ) : ℤ) = (q' : ℤ) - (res r : ℤ) := by omega
              have h3 : -m_int ≤ |m_int| := neg_le_abs m_int
              linarith
          exact_mod_cast hnat_le
        have htri2 : |((a * (r : ℤ) + t0 : ℤ) : ℝ) / (q' : ℝ) + ((k * a : ℤ) : ℝ) - (j : ℝ)| ≤
            |z - (j : ℝ)| + |(θ - (t0 : ℝ) / (q' : ℝ)) + (r : ℝ) * β'| := by
          have heq : ((a * (r : ℤ) + t0 : ℤ) : ℝ) / (q' : ℝ) + ((k * a : ℤ) : ℝ) - (j : ℝ) =
              (z - (j : ℝ)) + -((θ - (t0 : ℝ) / (q' : ℝ)) + (r : ℝ) * β') := by
            rw [hdecomp]; ring
          rw [heq]
          simpa only [abs_neg] using abs_add_le (z - (j : ℝ)) (-((θ - (t0 : ℝ) / (q' : ℝ)) + (r : ℝ) * β'))
        have hcast : (((dr r - 1 : ℕ) : ℝ)) = (dr r : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hcast, hdist_z]
        have hsub : ((dr r : ℝ) - 1) / (q' : ℝ) ≤ (dr r : ℝ) / (q' : ℝ) - 3 / (4 * (q' : ℝ)) := by
          rw [sub_div]
          have : (3 : ℝ) / (4 * (q' : ℝ)) ≤ 1 / (q' : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hq'_pos]; linarith
          linarith
        linarith
      rw [← Finset.sum_filter_add_sum_filter_not U (fun r => dr r ≤ 1)]
      have hU_near : ∑ r ∈ U.filter (fun r => dr r ≤ 1),
          1 / (2 * distInt (((k * q' + r : ℕ) : ℝ) * y)) ≤ 3 * (q' : ℝ) := by
        have hterm : ∀ r ∈ U.filter (fun r => dr r ≤ 1),
            1 / (2 * distInt (((k * q' + r : ℕ) : ℝ) * y)) ≤ (q' : ℝ) := by
          intro r hr
          have hfar_r := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2).2
          have hd_pos : 0 < distInt (((k * q' + r : ℕ) : ℝ) * y) := lt_of_lt_of_le (by positivity) hfar_r
          rw [div_le_iff₀ (by positivity)]
          have hmul : (q' : ℝ) * (2 * distInt (((k * q' + r : ℕ) : ℝ) * y)) ≥ 1 := by
            have := mul_le_mul_of_nonneg_left hfar_r (by positivity : (0 : ℝ) ≤ 2 * (q' : ℝ))
            have hc : 2 * (q' : ℝ) * (1 / (2 * (q' : ℝ))) = 1 := by field_simp [hq'_pos.ne']
            linarith
          linarith
        have hcard3 : (U.filter (fun r => dr r ≤ 1)).card ≤ 3 := by
          have hinj : Set.InjOn res ((U.filter (fun r => dr r ≤ 1)) : Set ℕ) :=
            (coprime_affine_mod_inj hq' hcop).mono (by
              intro r hr
              have hr' := Finset.mem_coe.mp hr
              exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hr').1).1)
          have hmaps : ∀ r ∈ U.filter (fun r => dr r ≤ 1), res r ∈ ({0, 1, q' - 1} : Finset ℕ) := by
            intro r hr
            have hdr := (Finset.mem_filter.mp hr).2
            have hlt := hres_lt r
            simp only [Finset.mem_insert, Finset.mem_singleton]
            dsimp [dr] at hdr
            omega
          calc (U.filter (fun r => dr r ≤ 1)).card
              ≤ ({0, 1, q' - 1} : Finset ℕ).card := Finset.card_le_card_of_injOn res hmaps hinj
            _ ≤ 3 := by
              exact (Finset.card_insert_le _ _).trans (by
                have := Finset.card_insert_le 1 {q' - 1}; simp at this; omega)
        calc ∑ r ∈ U.filter (fun r => dr r ≤ 1), 1 / (2 * distInt (((k * q' + r : ℕ) : ℝ) * y))
            ≤ ∑ _r ∈ U.filter (fun r => dr r ≤ 1), (q' : ℝ) := Finset.sum_le_sum hterm
          _ = ((U.filter (fun r => dr r ≤ 1)).card : ℝ) * (q' : ℝ) := by simp
          _ ≤ 3 * (q' : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard3) hq'_pos.le
      have hU_far : ∑ r ∈ U.filter (fun r => ¬ dr r ≤ 1),
          1 / (2 * distInt (((k * q' + r : ℕ) : ℝ) * y)) ≤ (q' : ℝ) * (1 + Real.log (q' : ℝ)) := by
        set Ufar := U.filter (fun r => ¬ dr r ≤ 1)
        have hterm : ∀ r ∈ Ufar,
            1 / (2 * distInt (((k * q' + r : ℕ) : ℝ) * y)) ≤
            ((q' : ℝ) / 2) * (1 / (((dr r - 1 : ℕ) : ℝ))) := by
          intro r hr
          have hge2 : 2 ≤ dr r := by have := (Finset.mem_filter.mp hr).2; omega
          have hlb := hdist_lb r (Finset.mem_filter.mp hr).1 hge2
          have hpos1 : (0 : ℝ) < (((dr r - 1 : ℕ) : ℝ)) := by exact_mod_cast (by omega : 0 < dr r - 1)
          have hpos2 : 0 < 2 * ((((dr r - 1 : ℕ) : ℝ)) / (q' : ℝ)) := by positivity
          have h1 := one_div_le_one_div_of_le hpos2 (by linarith : 2 * ((((dr r - 1 : ℕ) : ℝ)) / (q' : ℝ)) ≤
            2 * distInt (((k * q' + r : ℕ) : ℝ) * y))
          refine h1.trans_eq ?_
          field_simp [hq'_pos.ne', hpos1.ne']
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [← Finset.mul_sum]
        rw [← Finset.sum_filter_add_sum_filter_not Ufar (fun r => res r ≤ q' - res r)]
        have hside : ∀ (V : Finset ℕ), V ⊆ Ufar →
            (∀ r1 ∈ V, ∀ r2 ∈ V, dr r1 = dr r2 → r1 = r2) →
            ∑ r ∈ V, (1 : ℝ) / (((dr r - 1 : ℕ) : ℝ)) ≤ 1 + Real.log (q' : ℝ) := by
          intro V hV hinjV
          by_cases hVne : V.Nonempty
          · set T := V.image (fun r => dr r - 1)
            have hTne : T.Nonempty := hVne.image _
            have hTpos : ∀ j ∈ T, 1 ≤ j := by
              intro j hj
              obtain ⟨r, hrV, rfl⟩ := Finset.mem_image.mp hj
              have hnot := (Finset.mem_filter.mp (hV hrV)).2
              omega
            have hTcard : T.card ≤ q' := by
              have hsub : V ⊆ Finset.range q' := fun r hr =>
                (Finset.mem_filter.mp (Finset.mem_filter.mp (hV hr)).1).1
              calc T.card ≤ V.card := Finset.card_image_le
                _ ≤ (Finset.range q').card := Finset.card_le_card hsub
                _ = q' := Finset.card_range q'
            have hinj' : Set.InjOn (fun r => dr r - 1) (V : Set ℕ) := by
              intro r1 hr1 r2 hr2 heq
              dsimp at heq
              have h1 := (Finset.mem_filter.mp (hV hr1)).2
              have h2 := (Finset.mem_filter.mp (hV hr2)).2
              exact hinjV r1 hr1 r2 hr2 (by omega)
            rw [← Finset.sum_image (f := fun j : ℕ => (1 : ℝ) / (j : ℝ)) hinj']
            refine (sum_inv_finset_pos_le hTne hTpos).trans ?_
            have hTpos_r : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hTne
            have hTle_r : (T.card : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hTcard
            have hlog := Real.log_le_log hTpos_r hTle_r
            linarith
          · rw [Finset.not_nonempty_iff_eq_empty.mp hVne, Finset.sum_empty]
            linarith
        have hs1 := hside (Ufar.filter (fun r => res r ≤ q' - res r)) (Finset.filter_subset _ _) (by
          intro r1 hr1 r2 hr2 hdr_eq
          have hle1 := (Finset.mem_filter.mp hr1).2
          have hle2 := (Finset.mem_filter.mp hr2).2
          have heq1 : dr r1 = res r1 := min_eq_left hle1
          have heq2 : dr r2 = res r2 := min_eq_left hle2
          have hres_eq : res r1 = res r2 := by omega
          exact coprime_affine_mod_inj hq' hcop
            (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr1).1).1).1)
            (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr2).1).1).1)
            hres_eq)
        have hs2 := hside (Ufar.filter (fun r => ¬ res r ≤ q' - res r)) (Finset.filter_subset _ _) (by
          intro r1 hr1 r2 hr2 hdr_eq
          have hgt1 := (Finset.mem_filter.mp hr1).2
          have hgt2 := (Finset.mem_filter.mp hr2).2
          have heq1 : dr r1 = q' - res r1 := min_eq_right (le_of_not_ge hgt1)
          have heq2 : dr r2 = q' - res r2 := min_eq_right (le_of_not_ge hgt2)
          have hlt1 := hres_lt r1
          have hlt2 := hres_lt r2
          have hres_eq : res r1 = res r2 := by omega
          exact coprime_affine_mod_inj hq' hcop
            (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr1).1).1).1)
            (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr2).1).1).1)
            hres_eq)
        have htot : (∑ r ∈ Ufar.filter (fun r => res r ≤ q' - res r), (1 : ℝ) / (((dr r - 1 : ℕ) : ℝ))) +
            (∑ r ∈ Ufar.filter (fun r => ¬ res r ≤ q' - res r), (1 : ℝ) / (((dr r - 1 : ℕ) : ℝ))) ≤
            2 * (1 + Real.log (q' : ℝ)) := by linarith
        calc ((q' : ℝ) / 2) * _ ≤ ((q' : ℝ) / 2) * (2 * (1 + Real.log (q' : ℝ))) :=
              mul_le_mul_of_nonneg_left htot (by positivity)
          _ = (q' : ℝ) * (1 + Real.log (q' : ℝ)) := by ring
      nlinarith
    calc ∑ k ∈ Finset.range K,
          ∑ r ∈ (Finset.range q').filter (fun r => k * q' + r ∈ Sfar),
            1 / (2 * distInt (((k * q' + r : ℕ) : ℝ) * y))
        ≤ ∑ _k ∈ Finset.range K, 8 * (q' : ℝ) * (1 + Real.log (q' : ℝ)) := Finset.sum_le_sum hblock
      _ = (K : ℝ) * (8 * (q' : ℝ) * (1 + Real.log (q' : ℝ))) := by simp
      _ = 8 * ((K : ℝ) * (q' : ℝ)) * (1 + Real.log (q' : ℝ)) := by ring
      _ ≤ 8 * ((M : ℝ) + (q' : ℝ)) * (1 + Real.log (q' : ℝ)) := by gcongr
  -- PART B: Near terms
  have hnear : ∑ m ∈ (Finset.Icc 1 M).filter (fun m : ℕ => ¬ (1 : ℝ) / (2 * (q' : ℝ)) ≤ distInt ((m : ℝ) * y)),
      geoBound L' ((m : ℝ) * y) ≤
      (if β' = 0 then (M : ℝ) * L' / (q' : ℝ)
       else min ((M : ℝ) * L' / (q' : ℝ)) ((1 + Real.log (M : ℝ)) / (2 * (q' : ℝ) * |β'|))) +
      12 * (q' : ℝ) * (M : ℝ) * L' * |β'| +
      4 * (M : ℝ) * (1 + Real.log (M : ℝ)) := by
    set Snear : Finset ℕ := (Finset.Icc 1 M).filter (fun m : ℕ => ¬ (1 : ℝ) / (2 * (q' : ℝ)) ≤ distInt ((m : ℝ) * y))
    let sval : ℕ → ℤ := fun m => (q' : ℤ) * round ((m : ℝ) * y) - (m : ℤ) * a
    have hsval_prop : ∀ m ∈ Snear,
        |(q' : ℝ) * (m : ℝ) * β' - (sval m : ℝ)| < 1 / 2 ∧
        distInt ((m : ℝ) * y) = |(m : ℝ) * β' - (sval m : ℝ) / (q' : ℝ)| := by
      intro m hm
      have hlt : distInt ((m : ℝ) * y) < 1 / (2 * (q' : ℝ)) :=
        lt_of_not_ge (Finset.mem_filter.mp hm).2
      have heq : (m : ℝ) * y - (round ((m : ℝ) * y) : ℝ) = (m : ℝ) * β' - (sval m : ℝ) / (q' : ℝ) := by
        dsimp [y, sval]
        push_cast
        field_simp [hq'_pos.ne']
        ring
      have hdist : distInt ((m : ℝ) * y) = |(m : ℝ) * β' - (sval m : ℝ) / (q' : ℝ)| := by
        unfold distInt; rw [heq]
      refine ⟨?_, hdist⟩
      have hmul : |(q' : ℝ) * (m : ℝ) * β' - (sval m : ℝ)| = (q' : ℝ) * distInt ((m : ℝ) * y) := by
        have h_eq : (q' : ℝ) * (m : ℝ) * β' - (sval m : ℝ) =
            (q' : ℝ) * ((m : ℝ) * β' - (sval m : ℝ) / (q' : ℝ)) := by
          field_simp [hq'_pos.ne']
        rw [hdist, h_eq, abs_mul, abs_of_pos hq'_pos]
      rw [hmul]
      have h2 := mul_lt_mul_of_pos_left hlt hq'_pos
      have hc : (q' : ℝ) * (1 / (2 * (q' : ℝ))) = 1 / 2 := by field_simp [hq'_pos.ne']
      linarith
    rw [← Finset.sum_filter_add_sum_filter_not Snear (fun m => sval m = 0)]
    have hs0 : ∑ m ∈ Snear.filter (fun m => sval m = 0), geoBound L' ((m : ℝ) * y) ≤
        if β' = 0 then (M : ℝ) * L' / (q' : ℝ)
        else min ((M : ℝ) * L' / (q' : ℝ)) ((1 + Real.log (M : ℝ)) / (2 * (q' : ℝ) * |β'|)) := by
      set S0 := Snear.filter (fun m => sval m = 0)
      have hdiv_q : ∀ m ∈ S0, q' ∣ m := by
        intro m hm
        have hs := (Finset.mem_filter.mp hm).2
        have hdvd_z : (q' : ℤ) ∣ (m : ℤ) * a := by
          refine ⟨round ((m : ℝ) * y), ?_⟩
          dsimp [sval] at hs; linarith
        have hdvd_n : q' ∣ ((m : ℤ) * a).natAbs := Int.natCast_dvd.mp hdvd_z
        rw [Int.natAbs_mul, Int.natAbs_natCast] at hdvd_n
        exact hcop.symm.dvd_of_dvd_mul_right hdvd_n
      have hcard_le : (S0.card : ℝ) ≤ (M : ℝ) / (q' : ℝ) := by
        have hsub : S0.image (fun m => m / q') ⊆ Finset.Icc 1 (M / q') := by
          intro k hk
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
          have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
          have hdvd := hdiv_q m hm
          refine Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hm_icc.2⟩
          have hpos : 0 < m / q' := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hq'
          omega
        have hinj : Set.InjOn (fun m => m / q') (S0 : Set ℕ) := by
          intro m1 hm1 m2 hm2 heq
          dsimp at heq
          rw [← Nat.mul_div_cancel' (hdiv_q m1 hm1), ← Nat.mul_div_cancel' (hdiv_q m2 hm2), heq]
        have hc : S0.card ≤ M / q' := by
          calc S0.card = (S0.image (fun m => m / q')).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.Icc 1 (M / q')).card := Finset.card_le_card hsub
            _ = M / q' := by rw [Nat.card_Icc]; simp
        have hdiv_le : ((M / q' : ℕ) : ℝ) ≤ (M : ℝ) / (q' : ℝ) := by
          rw [le_div_iff₀ hq'_pos]
          exact_mod_cast Nat.div_mul_le_self M q'
        exact (by exact_mod_cast hc : (S0.card : ℝ) ≤ ((M / q' : ℕ) : ℝ)).trans hdiv_le
      have htriv : ∑ m ∈ S0, geoBound L' ((m : ℝ) * y) ≤ (M : ℝ) * L' / (q' : ℝ) := by
        calc ∑ m ∈ S0, geoBound L' ((m : ℝ) * y)
            ≤ ∑ _m ∈ S0, L' := Finset.sum_le_sum fun m _ => by
              unfold geoBound; split_ifs; exact le_rfl; exact min_le_left _ _
          _ = (S0.card : ℝ) * L' := by simp
          _ ≤ ((M : ℝ) / (q' : ℝ)) * L' := mul_le_mul_of_nonneg_right hcard_le hL'
          _ = (M : ℝ) * L' / (q' : ℝ) := by ring
      split_ifs with hβ0
      · exact htriv
      · apply le_min htriv
        have hβ_pos : 0 < |β'| := abs_pos.mpr hβ0
        by_cases hS0ne : S0.Nonempty
        · have hterm : ∀ m ∈ S0,
              geoBound L' ((m : ℝ) * y) ≤
              (1 / (2 * (q' : ℝ) * |β'|)) * (1 / ((m / q' : ℕ) : ℝ)) := by
            intro m hm
            have hsp := (hsval_prop m (Finset.mem_filter.mp hm).1).2
            have hs0_m := (Finset.mem_filter.mp hm).2
            rw [hs0_m, Int.cast_zero, zero_div, sub_zero] at hsp
            have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
            have hdvd := hdiv_q m hm
            have hm_eq : (m : ℝ) = ((m / q' : ℕ) : ℝ) * (q' : ℝ) := by
              have := Nat.mul_div_cancel' hdvd
              have : m = (m / q') * q' := by linarith
              exact_mod_cast this
            have hk_pos : (0 : ℝ) < ((m / q' : ℕ) : ℝ) := by
              exact_mod_cast Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hq'
            have hdist_eq : distInt ((m : ℝ) * y) = ((m / q' : ℕ) : ℝ) * (q' : ℝ) * |β'| := by
              rw [hsp, hm_eq, abs_mul, abs_mul, abs_of_pos hk_pos, abs_of_pos hq'_pos]
            have hdist_pos : 0 < distInt ((m : ℝ) * y) := by rw [hdist_eq]; positivity
            unfold geoBound
            rw [if_neg hdist_pos.ne']
            refine (min_le_right _ _).trans_eq ?_
            rw [hdist_eq]; field_simp [hq'_pos.ne', hβ_pos.ne', hk_pos.ne']
          refine (Finset.sum_le_sum hterm).trans ?_
          rw [← Finset.mul_sum]
          have hinj : Set.InjOn (fun m => m / q') (S0 : Set ℕ) := by
            intro m1 hm1 m2 hm2 heq
            dsimp at heq
            rw [← Nat.mul_div_cancel' (hdiv_q m1 hm1), ← Nat.mul_div_cancel' (hdiv_q m2 hm2), heq]
          set T := S0.image (fun m => m / q')
          have hTne : T.Nonempty := hS0ne.image _
          have hTpos : ∀ k ∈ T, 1 ≤ k := by
            intro k hk
            obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
            have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
            exact Nat.div_pos (Nat.le_of_dvd (by omega) (hdiv_q m hm)) hq'
          have hTcard : T.card ≤ M := by
            have hsub : S0 ⊆ Finset.Icc 1 M := fun m hm =>
              (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
            calc T.card ≤ S0.card := Finset.card_image_le
              _ ≤ (Finset.Icc 1 M).card := Finset.card_le_card hsub
              _ = M := by rw [Nat.card_Icc]; omega
          rw [← Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) hinj]
          have hsum_le : ∑ k ∈ T, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (M : ℝ) := by
            refine (sum_inv_finset_pos_le hTne hTpos).trans ?_
            have hTpos_r : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hTne
            have hTle_r : (T.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hTcard
            have hlog := Real.log_le_log hTpos_r hTle_r
            linarith
          calc (1 / (2 * (q' : ℝ) * |β'|)) * ∑ k ∈ T, (1 : ℝ) / (k : ℝ)
              ≤ (1 / (2 * (q' : ℝ) * |β'|)) * (1 + Real.log (M : ℝ)) :=
                mul_le_mul_of_nonneg_left hsum_le (by positivity)
            _ = (1 + Real.log (M : ℝ)) / (2 * (q' : ℝ) * |β'|) := by ring
        · rw [Finset.not_nonempty_iff_eq_empty.mp hS0ne, Finset.sum_empty]
          positivity
    have hsne : ∑ m ∈ Snear.filter (fun m => sval m ≠ 0), geoBound L' ((m : ℝ) * y) ≤
        12 * (q' : ℝ) * (M : ℝ) * L' * |β'| + 4 * (M : ℝ) * (1 + Real.log (M : ℝ)) := by
      set Sne := Snear.filter (fun m => sval m ≠ 0)
      by_cases hSne : Sne.Nonempty
      · obtain ⟨m0, hm0⟩ := hSne
        have hsp0 := (hsval_prop m0 (Finset.mem_filter.mp hm0).1).1
        have hs0_ne : sval m0 ≠ 0 := (Finset.mem_filter.mp hm0).2
        have hs0_ge1 : (1 : ℝ) ≤ |(sval m0 : ℝ)| := by
          have h1 : 1 ≤ (sval m0).natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hs0_ne)
          have h2 : ((sval m0).natAbs : ℝ) = |(sval m0 : ℝ)| := by
            rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
          rw [← h2]; exact_mod_cast h1
        have hm0_le : (m0 : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm0).1).1).2
        have hqMβ : 1 / 2 < (q' : ℝ) * (M : ℝ) * |β'| := by
          have htri : |(sval m0 : ℝ)| ≤ |(q' : ℝ) * (m0 : ℝ) * β'| +
              |(q' : ℝ) * (m0 : ℝ) * β' - (sval m0 : ℝ)| := by
            have heq : (sval m0 : ℝ) = (q' : ℝ) * (m0 : ℝ) * β' -
                ((q' : ℝ) * (m0 : ℝ) * β' - (sval m0 : ℝ)) := by ring
            calc |(sval m0 : ℝ)| = _ := by rw [← heq]
              _ ≤ _ := abs_sub _ _
          have hm0_abs : |(q' : ℝ) * (m0 : ℝ) * β'| ≤ (q' : ℝ) * (M : ℝ) * |β'| := by
            rw [abs_mul, abs_mul, abs_of_pos hq'_pos, abs_of_nonneg (Nat.cast_nonneg m0)]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm0_le hq'_pos.le) (abs_nonneg _)
          linarith
        have hβ_pos : 0 < |β'| := by
          by_contra h0
          have : |β'| = 0 := le_antisymm (le_of_not_gt h0) (abs_nonneg _)
          rw [this, mul_zero] at hqMβ
          linarith
        set Smax : ℕ := ⌊2 * (q' : ℝ) * (M : ℝ) * |β'|⌋₊
        set Svals : Finset ℤ := (Finset.Icc (-(Smax : ℤ)) (Smax : ℤ)).erase 0
        have hmaps : ∀ m ∈ Sne, sval m ∈ Svals := by
          intro m hm
          have hsp := (hsval_prop m (Finset.mem_filter.mp hm).1).1
          have hne := (Finset.mem_filter.mp hm).2
          have hm_le : (m : ℝ) ≤ (M : ℝ) := by
            exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).2
          have habs_s : |(sval m : ℝ)| < 2 * (q' : ℝ) * (M : ℝ) * |β'| := by
            have htri : |(sval m : ℝ)| ≤ |(q' : ℝ) * (m : ℝ) * β'| +
                |(q' : ℝ) * (m : ℝ) * β' - (sval m : ℝ)| := by
              have heq : (sval m : ℝ) = (q' : ℝ) * (m : ℝ) * β' -
                  ((q' : ℝ) * (m : ℝ) * β' - (sval m : ℝ)) := by ring
              calc |(sval m : ℝ)| = _ := by rw [← heq]
                _ ≤ _ := abs_sub _ _
            have hm_abs : |(q' : ℝ) * (m : ℝ) * β'| ≤ (q' : ℝ) * (M : ℝ) * |β'| := by
              rw [abs_mul, abs_mul, abs_of_pos hq'_pos, abs_of_nonneg (Nat.cast_nonneg m)]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le hq'_pos.le) (abs_nonneg _)
            linarith
          have hnat_le : (sval m).natAbs ≤ Smax := by
            apply Nat.le_floor
            have hcast_abs : ((sval m).natAbs : ℝ) = |(sval m : ℝ)| := by
              rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
            rw [hcast_abs]
            exact habs_s.le
          refine Finset.mem_erase.mpr ⟨hne, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩ <;> omega
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        have hfiber : ∀ s ∈ Svals,
            ∑ m ∈ Sne.filter (fun m => sval m = s), geoBound L' ((m : ℝ) * y) ≤
            3 * L' + (1 / ((q' : ℝ) * |β'|)) * (1 + Real.log (M : ℝ)) := by
          intro s _
          set Fs := Sne.filter (fun m => sval m = s)
          by_cases hFs : Fs.Nonempty
          · obtain ⟨m1, hm1⟩ := hFs
            set r0 := m1 % q'
            have hsame_mod : ∀ m ∈ Fs, m % q' = r0 := by
              intro m hm
              have hs1 : (q' : ℤ) * round ((m1 : ℝ) * y) - (m1 : ℤ) * a = s :=
                (Finset.mem_filter.mp hm1).2
              have hs2 : (q' : ℤ) * round ((m : ℝ) * y) - (m : ℤ) * a = s :=
                (Finset.mem_filter.mp hm).2
              have hdvd_z : (q' : ℤ) ∣ ((m : ℤ) - (m1 : ℤ)) * a := by
                refine ⟨round ((m : ℝ) * y) - round ((m1 : ℝ) * y), ?_⟩
                linarith
              have hdvd_n : q' ∣ (((m : ℤ) - (m1 : ℤ)) * a).natAbs := Int.natCast_dvd.mp hdvd_z
              rw [Int.natAbs_mul] at hdvd_n
              have hdvd_diff : q' ∣ ((m : ℤ) - (m1 : ℤ)).natAbs :=
                hcop.symm.dvd_of_dvd_mul_right hdvd_n
              have hmod_z : ((m : ℤ) - (m1 : ℤ)) % (q' : ℤ) = 0 :=
                Int.emod_eq_zero_of_dvd (Int.natCast_dvd.mpr hdvd_diff)
              have hmod_eq : (m : ℤ) % (q' : ℤ) = (m1 : ℤ) % (q' : ℤ) :=
                Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hmod_z
              have hcast1 : (m : ℤ) % (q' : ℤ) = ((m % q' : ℕ) : ℤ) := by
                exact_mod_cast rfl
              have hcast2 : (m1 : ℤ) % (q' : ℤ) = ((m1 % q' : ℕ) : ℤ) := by
                exact_mod_cast rfl
              omega
            have hinj : Set.InjOn (fun m => m / q') (Fs : Set ℕ) := by
              intro mA hmA mB hmB heq
              dsimp at heq
              have h1 := Nat.div_add_mod mA q'
              have h2 := Nat.div_add_mod mB q'
              have hrA := hsame_mod mA hmA
              have hrB := hsame_mod mB hmB
              rw [heq, hrA, ← hrB] at h1
              omega
            set Simg := Fs.image (fun m => m / q')
            have hSimg_ne : Simg.Nonempty := ⟨m1 / q', Finset.mem_image_of_mem _ hm1⟩
            have hSimg_card : Simg.card ≤ M := by
              have hsub : Fs ⊆ Finset.Icc 1 M := fun m hm =>
                (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).1
              calc Simg.card ≤ Fs.card := Finset.card_image_le
                _ ≤ (Finset.Icc 1 M).card := Finset.card_le_card hsub
                _ = M := by rw [Nat.card_Icc]; omega
            set sgn : ℝ := if 0 ≤ β' then 1 else -1
            have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
            have hsgn_β : sgn * β' = |β'| := by
              dsimp [sgn]; split_ifs with h
              · rw [one_mul, abs_of_nonneg h]
              · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
            set x0 : ℝ := sgn * ((r0 : ℝ) * β' - (s : ℝ) / (q' : ℝ))
            set Δ : ℝ := (q' : ℝ) * |β'|
            have hΔ_pos : 0 < Δ := by positivity
            have hrew : ∀ m ∈ Fs,
                geoBound L' ((m : ℝ) * y) =
                (if x0 + ((m / q' : ℕ) : ℝ) * Δ = 0 then L'
                 else min L' (1 / (2 * |x0 + ((m / q' : ℕ) : ℝ) * Δ|))) := by
              intro m hm
              have hsp := (hsval_prop m (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).2
              have hsm := (Finset.mem_filter.mp hm).2
              have hm_eq : (m : ℝ) = ((m / q' : ℕ) : ℝ) * (q' : ℝ) + (r0 : ℝ) := by
                have hd := Nat.div_add_mod m q'
                rw [hsame_mod m hm, mul_comm] at hd
                exact_mod_cast hd.symm
              have hval_eq : |(m : ℝ) * β' - (s : ℝ) / (q' : ℝ)| =
                  |x0 + ((m / q' : ℕ) : ℝ) * Δ| := by
                have hinner : sgn * ((m : ℝ) * β' - (s : ℝ) / (q' : ℝ)) =
                    x0 + ((m / q' : ℕ) : ℝ) * Δ := by
                  dsimp [x0, Δ]
                  rw [hm_eq, ← hsgn_β]
                  ring
                rw [← hinner, abs_mul, hsgn_abs, one_mul]
              have hdist_eq : distInt ((m : ℝ) * y) = |x0 + ((m / q' : ℕ) : ℝ) * Δ| := by
                rw [hsp, hsm, hval_eq]
              unfold geoBound
              rw [hdist_eq]
              simp only [abs_eq_zero]
            calc ∑ m ∈ Fs, geoBound L' ((m : ℝ) * y)
                = ∑ m ∈ Fs, (if x0 + ((m / q' : ℕ) : ℝ) * Δ = 0 then L'
                    else min L' (1 / (2 * |x0 + ((m / q' : ℕ) : ℝ) * Δ|))) := Finset.sum_congr rfl hrew
              _ = ∑ k ∈ Simg, (if x0 + (k : ℝ) * Δ = 0 then L'
                    else min L' (1 / (2 * |x0 + (k : ℝ) * Δ|))) :=
                  (Finset.sum_image (f := fun k : ℕ =>
                    if x0 + (k : ℝ) * Δ = 0 then L'
                    else min L' (1 / (2 * |x0 + (k : ℝ) * Δ|))) hinj).symm
              _ ≤ 3 * L' + (1 / Δ) * (1 + Real.log (Simg.card : ℝ)) :=
                    sum_min_linear_prog hL' hΔ_pos hSimg_ne
              _ ≤ 3 * L' + (1 / ((q' : ℝ) * |β'|)) * (1 + Real.log (M : ℝ)) := by
                    gcongr
          · rw [Finset.not_nonempty_iff_eq_empty.mp hFs, Finset.sum_empty]
            positivity
        have hSvals_card : (Svals.card : ℝ) ≤ 4 * (q' : ℝ) * (M : ℝ) * |β'| := by
          have hc : Svals.card ≤ 2 * Smax := by
            have h0 : (0 : ℤ) ∈ Finset.Icc (-(Smax : ℤ)) (Smax : ℤ) := Finset.mem_Icc.mpr (by omega)
            rw [Finset.card_erase_of_mem h0, Int.card_Icc]
            omega
          have hfl : (Smax : ℝ) ≤ 2 * (q' : ℝ) * (M : ℝ) * |β'| := Nat.floor_le (by positivity)
          have hcr : (Svals.card : ℝ) ≤ 2 * (Smax : ℝ) := by exact_mod_cast hc
          linarith
        calc ∑ s ∈ Svals, ∑ m ∈ Sne.filter (fun m => sval m = s), geoBound L' ((m : ℝ) * y)
            ≤ ∑ _s ∈ Svals, (3 * L' + (1 / ((q' : ℝ) * |β'|)) * (1 + Real.log (M : ℝ))) :=
              Finset.sum_le_sum hfiber
          _ = (Svals.card : ℝ) * (3 * L' + (1 / ((q' : ℝ) * |β'|)) * (1 + Real.log (M : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (4 * (q' : ℝ) * (M : ℝ) * |β'|) *
                (3 * L' + (1 / ((q' : ℝ) * |β'|)) * (1 + Real.log (M : ℝ))) :=
              mul_le_mul_of_nonneg_right hSvals_card (by positivity)
          _ = 12 * (q' : ℝ) * (M : ℝ) * L' * |β'| + 4 * (M : ℝ) * (1 + Real.log (M : ℝ)) := by
              field_simp [hq'_pos.ne', hβ_pos.ne']
              ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.sum_empty]
        positivity
    linarith
  linarith

/-- Complete Direct Type I bound with coprimality restriction `Nat.Coprime n q`
    and non-negative monotone weight `w` bounded by `W`. -/
theorem typeI_coprime_bound
    {X M L q : ℕ} {a : ℤ} {α Cmax W : ℝ}
    {c : ℕ → ℂ} {u v : ℕ → ℕ} {w : ℕ → ℝ}
    (hX : 2 ≤ X) (hM : 1 ≤ M) (hL : 1 ≤ L) (hq : 1 ≤ q)
    (hcop : a.natAbs.Coprime q) (hML : M * L ≤ 2 * X)
    (hCmax : 0 ≤ Cmax) (hc : ∀ m ∈ Finset.Icc 1 M, ‖c m‖ ≤ Cmax)
    (hW : 0 ≤ W)
    (huv_len : ∀ m ∈ Finset.Icc 1 M, v m - u m ≤ 2 * L)
    (hw0 : ∀ m ∈ Finset.Icc 1 M, ∀ n ∈ Finset.Ioc (u m) (v m), 0 ≤ w n)
    (hwW : ∀ m ∈ Finset.Icc 1 M, ∀ n ∈ Finset.Ioc (u m) (v m), w n ≤ W)
    (hw_mono : ∀ m ∈ Finset.Icc 1 M, ∀ n1 n2,
      n1 ∈ Finset.Ioc (u m) (v m) → n2 ∈ Finset.Ioc (u m) (v m) → n1 ≤ n2 → w n1 ≤ w n2)
    (hsmall : (q : ℝ) * ((q : ℝ) * |α - (a : ℝ) / (q : ℝ)|) ≤ 1 / 4) :
    let β := α - (a : ℝ) / (q : ℝ)
    let BX := max (q : ℝ) ((q : ℝ) * (X : ℝ) * |β|)
    ‖∑ m ∈ Finset.Icc 1 M, c m *
        ∑ n ∈ (Finset.Ioc (u m) (v m)).filter (fun n => Nat.Coprime n q),
          (w n : ℂ) * eChar ((m * n : ℕ) * α)‖ ≤
      240 * Cmax * W * (q.divisors.card : ℝ) * (1 + Real.log ((max q M : ℕ) : ℝ)) *
        ((X : ℝ) / BX + (M : ℝ) + BX) := by
  intro β BX
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hBX_pos : 0 < BX := lt_of_lt_of_le hq_pos (le_max_left _ _)
  have hlog_ge : 0 ≤ Real.log ((max q M : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (hq.trans (le_max_left q M)))
  have hlogq : Real.log (q : ℝ) ≤ Real.log ((max q M : ℕ) : ℝ) :=
    Real.log_le_log hq_pos (by exact_mod_cast le_max_left q M)
  have hlogM : Real.log (M : ℝ) ≤ Real.log ((max q M : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast hM) (by exact_mod_cast le_max_right q M)
  have hswap : (∑ m ∈ Finset.Icc 1 M, c m *
        ∑ n ∈ (Finset.Ioc (u m) (v m)).filter (fun n => Nat.Coprime n q),
          (w n : ℂ) * eChar ((m * n : ℕ) * α)) =
      ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ m ∈ Finset.Icc 1 M, c m *
          ∑ l ∈ Finset.Ioc (u m / d) (v m / d),
            (w (d * l) : ℂ) * eChar ((l : ℝ) * ((m : ℝ) * ((d : ℝ) * α))) := by
    have h1 : ∀ m ∈ Finset.Icc 1 M,
        c m * ∑ n ∈ (Finset.Ioc (u m) (v m)).filter (fun n => Nat.Coprime n q),
          (w n : ℂ) * eChar ((m * n : ℕ) * α) =
        ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          (c m * ∑ l ∈ Finset.Ioc (u m / d) (v m / d),
            (w (d * l) : ℂ) * eChar ((l : ℝ) * ((m : ℝ) * ((d : ℝ) * α)))) := by
      intro m _
      rw [sum_coprime_Ioc_eq_moebius q (u m) (v m) hq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      have heq_inner : ∑ l ∈ Finset.Ioc (u m / d) (v m / d),
          (w (d * l) : ℂ) * eChar (((m * (d * l) : ℕ) : ℝ) * α) =
          ∑ l ∈ Finset.Ioc (u m / d) (v m / d),
            (w (d * l) : ℂ) * eChar ((l : ℝ) * ((m : ℝ) * ((d : ℝ) * α))) := by
        apply Finset.sum_congr rfl
        intro l _
        congr 2; push_cast; ring
      rw [heq_inner]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [← Finset.mul_sum]
  rw [hswap]
  refine (norm_sum_le _ _).trans ?_
  have hd_bound : ∀ d ∈ q.divisors,
      ‖((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ m ∈ Finset.Icc 1 M, c m *
          ∑ l ∈ Finset.Ioc (u m / d) (v m / d),
            (w (d * l) : ℂ) * eChar ((l : ℝ) * ((m : ℝ) * ((d : ℝ) * α)))‖ ≤
      240 * Cmax * W * (1 + Real.log ((max q M : ℕ) : ℝ)) *
        ((X : ℝ) / BX + (M : ℝ) + BX) := by
    intro d hd
    have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hd_pos_nat : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hq
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos_nat
    have hμ_le : ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      have hsq : |ArithmeticFunction.moebius d| ≤ 1 := by
        by_cases hsf : Squarefree d
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf, abs_pow]
          norm_num
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
          norm_num
      exact_mod_cast hsq
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right hμ_le (norm_nonneg _)).trans ?_
    rw [one_mul]
    set q' : ℕ := q / d
    have hq'_pos_nat : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd hq hd_dvd) hd_pos_nat
    have hq'_pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'_pos_nat
    have hq'_mul : (q' : ℝ) * (d : ℝ) = (q : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hd_dvd
    have hcop' : a.natAbs.Coprime q' :=
      hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hd_dvd)
    set β' : ℝ := (d : ℝ) * β
    have hdα : (d : ℝ) * α = (a : ℝ) / (q' : ℝ) + β' := by
      dsimp [β', β]
      rw [← hq'_mul]
      field_simp [hq'_pos.ne', hd_pos.ne']
      ring
    have hsmall' : (q' : ℝ) * ((q' : ℝ) * |β'|) ≤ 1 / 4 := by
      have h1 : (q' : ℝ) * |β'| = (q : ℝ) * |β| := by
        dsimp [β']; rw [abs_mul, abs_of_pos hd_pos, ← mul_assoc, hq'_mul]
      rw [h1]
      have hq'_le : (q' : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.div_le_self q d
      exact (mul_le_mul_of_nonneg_right hq'_le (by positivity)).trans hsmall
    set L' : ℝ := (2 * (L : ℝ)) / (d : ℝ) + 1
    have hL'0 : 0 ≤ L' := by positivity
    have hinner_le : ∀ m ∈ Finset.Icc 1 M,
        ‖c m * ∑ l ∈ Finset.Ioc (u m / d) (v m / d),
          (w (d * l) : ℂ) * eChar ((l : ℝ) * ((m : ℝ) * ((d : ℝ) * α)))‖ ≤
        2 * Cmax * W * geoBound L' ((m : ℝ) * ((a : ℝ) / (q' : ℝ) + β')) := by
      intro m hm
      rw [norm_mul, hdα]
      have habel := norm_sum_monotone_eChar_Ioc_le (u m / d) (v m / d) (fun l => w (d * l)) W
        ((m : ℝ) * ((a : ℝ) / (q' : ℝ) + β'))
        (fun l hl => by
          have hl' := Finset.mem_Ioc.mp hl
          refine hw0 m hm (d * l) (Finset.mem_Ioc.mpr ⟨?_, ?_⟩)
          · rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hd_pos_nat).mp hl'.1
          · rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd_pos_nat).mp hl'.2)
        (fun l hl => by
          have hl' := Finset.mem_Ioc.mp hl
          refine hwW m hm (d * l) (Finset.mem_Ioc.mpr ⟨?_, ?_⟩)
          · rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hd_pos_nat).mp hl'.1
          · rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd_pos_nat).mp hl'.2)
        (fun l1 l2 hl1 hl2 h12 => by
          have hl1' := Finset.mem_Ioc.mp hl1
          have hl2' := Finset.mem_Ioc.mp hl2
          refine hw_mono m hm (d * l1) (d * l2)
            (Finset.mem_Ioc.mpr ⟨by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hd_pos_nat).mp hl1'.1,
              by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd_pos_nat).mp hl1'.2⟩)
            (Finset.mem_Ioc.mpr ⟨by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hd_pos_nat).mp hl2'.1,
              by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd_pos_nat).mp hl2'.2⟩)
            (Nat.mul_le_mul_left d h12))
      have hlen_le : ((v m / d - u m / d : ℕ) : ℝ) ≤ L' := by
        by_cases huv : v m ≤ u m
        · have hsub : v m / d - u m / d = 0 := Nat.sub_eq_zero_of_le (Nat.div_le_div_right huv)
          rw [hsub, Nat.cast_zero]; exact hL'0
        · push Not at huv
          have h1 : (v m / d - u m / d) * d ≤ v m - u m + d := by
            have ha := Nat.div_mul_le_self (v m) d
            have hb : u m < u m / d * d + d := Nat.lt_div_mul_add hd_pos_nat
            have hle : u m / d ≤ v m / d := Nat.div_le_div_right huv.le
            rw [Nat.sub_mul]
            omega
          have h2 : ((v m / d - u m / d : ℕ) : ℝ) * (d : ℝ) ≤ 2 * (L : ℝ) + (d : ℝ) := by
            have h3 : (v m / d - u m / d) * d ≤ 2 * L + d := h1.trans (Nat.add_le_add_right (huv_len m hm) d)
            exact_mod_cast h3
          dsimp [L']
          rw [div_add_one hd_pos.ne', le_div_iff₀ hd_pos]
          linarith
      have hgeo_le := geoBound_mono_left hlen_le ((m : ℝ) * ((a : ℝ) / (q' : ℝ) + β'))
      have h1 := mul_le_mul (hc m hm) (habel.trans (mul_le_mul_of_nonneg_left hgeo_le (by positivity)))
        (norm_nonneg _) hCmax
      linarith
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hinner_le).trans ?_)
    rw [← Finset.mul_sum]
    have hdio := sum_geoBound_diophantine hM hq'_pos_nat hcop' hL'0 hsmall'
    have hML_r : (M : ℝ) * (L : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hML
    have hML'_le : (M : ℝ) * L' ≤ 4 * (X : ℝ) / (d : ℝ) + (M : ℝ) := by
      dsimp [L']; rw [mul_add, mul_one]; field_simp [hd_pos.ne']; linarith
    have hq'β' : (q' : ℝ) * |β'| = (q : ℝ) * |β| := by
      dsimp [β']; rw [abs_mul, abs_of_pos hd_pos, ← mul_assoc, hq'_mul]
    have hq'_le_q : (q' : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.div_le_self q d
    have hq'_le_BX : (q' : ℝ) ≤ BX := hq'_le_q.trans (le_max_left _ _)
    have hlogq'_le : Real.log (q' : ℝ) ≤ Real.log ((max q M : ℕ) : ℝ) :=
      (Real.log_le_log hq'_pos hq'_le_q).trans hlogq
    have hterm_s0 : (if β' = 0 then (M : ℝ) * L' / (q' : ℝ)
        else min ((M : ℝ) * L' / (q' : ℝ)) ((1 + Real.log (M : ℝ)) / (2 * (q' : ℝ) * |β'|))) ≤
        4 * (1 + Real.log ((max q M : ℕ) : ℝ)) * ((X : ℝ) / BX) + (M : ℝ) := by
      have hML'_div : (M : ℝ) * L' / (q' : ℝ) ≤ 4 * (X : ℝ) / (q : ℝ) + (M : ℝ) := by
        calc (M : ℝ) * L' / (q' : ℝ)
            ≤ (4 * (X : ℝ) / (d : ℝ) + (M : ℝ)) / (q' : ℝ) :=
              div_le_div_of_nonneg_right hML'_le hq'_pos.le
          _ = 4 * (X : ℝ) / ((q' : ℝ) * (d : ℝ)) + (M : ℝ) / (q' : ℝ) := by
              field_simp [hd_pos.ne', hq'_pos.ne']
          _ = 4 * (X : ℝ) / (q : ℝ) + (M : ℝ) / (q' : ℝ) := by rw [hq'_mul]
          _ ≤ 4 * (X : ℝ) / (q : ℝ) + (M : ℝ) := by
              have : (M : ℝ) / (q' : ℝ) ≤ (M : ℝ) := div_le_self (Nat.cast_nonneg M) (by exact_mod_cast hq'_pos_nat)
              linarith
      split_ifs with hβ'0
      · have hβ0 : β = 0 := by
          dsimp [β'] at hβ'0; rcases mul_eq_zero.mp hβ'0 with h | h
          · exact absurd h hd_pos.ne'
          · exact h
        have hBX_eq : BX = (q : ℝ) := by
          dsimp [BX]; rw [hβ0, abs_zero, mul_zero]; exact max_eq_left hq_pos.le
        rw [hBX_eq]
        have : 4 * (X : ℝ) / (q : ℝ) ≤ 4 * (1 + Real.log ((max q M : ℕ) : ℝ)) * ((X : ℝ) / (q : ℝ)) := by
          have : 4 * (X : ℝ) / (q : ℝ) = 4 * 1 * ((X : ℝ) / (q : ℝ)) := by ring
          rw [this]; gcongr; linarith
        linarith
      · rcases le_total ((q : ℝ) * (X : ℝ) * |β|) (q : ℝ) with hle | hge
        · have hBX_eq : BX = (q : ℝ) := max_eq_left hle
          rw [hBX_eq]
          refine (min_le_left _ _).trans (hML'_div.trans ?_)
          have : 4 * (X : ℝ) / (q : ℝ) ≤ 4 * (1 + Real.log ((max q M : ℕ) : ℝ)) * ((X : ℝ) / (q : ℝ)) := by
            have : 4 * (X : ℝ) / (q : ℝ) = 4 * 1 * ((X : ℝ) / (q : ℝ)) := by ring
            rw [this]; gcongr; linarith
          linarith
        · have hBX_eq : BX = (q : ℝ) * (X : ℝ) * |β| := max_eq_right hge
          refine (min_le_right _ _).trans ?_
          rw [mul_assoc (2 : ℝ) (q' : ℝ) |β'|, hq'β', ← mul_assoc, hBX_eq]
          have hβ_pos : 0 < |β| := by
            have hpos_prod : 0 < (q : ℝ) * (X : ℝ) * |β| := lt_of_lt_of_le hq_pos hge
            by_contra h0; push Not at h0
            have h0' : |β| = 0 := le_antisymm h0 (abs_nonneg _)
            rw [h0', mul_zero] at hpos_prod; linarith
          have heq : (1 + Real.log (M : ℝ)) / (2 * (q : ℝ) * |β|) =
              ((1 + Real.log (M : ℝ)) / 2) * ((X : ℝ) / ((q : ℝ) * (X : ℝ) * |β|)) := by
            field_simp [hq_pos.ne', hX_pos.ne', hβ_pos.ne']
          rw [heq]
          have h1 : (1 + Real.log (M : ℝ)) / 2 ≤ 4 * (1 + Real.log ((max q M : ℕ) : ℝ)) := by linarith
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (X : ℝ) / ((q : ℝ) * (X : ℝ) * |β|))
          linarith [Nat.cast_nonneg (α := ℝ) M]
    have hterm_12 : 12 * (q' : ℝ) * (M : ℝ) * L' * |β'| ≤ 48 * BX + 12 * (M : ℝ) := by
      have h1 : (q' : ℝ) * |β'| ≤ 1 / 4 := by
        have hq'1 : (1 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hq'_pos_nat
        nlinarith [abs_nonneg β']
      calc 12 * (q' : ℝ) * (M : ℝ) * L' * |β'|
          = 12 * ((q' : ℝ) * |β'|) * ((M : ℝ) * L') := by ring
        _ ≤ 12 * ((q' : ℝ) * |β'|) * (4 * (X : ℝ) / (d : ℝ) + (M : ℝ)) :=
            mul_le_mul_of_nonneg_left hML'_le (by positivity)
        _ = 48 * (((q : ℝ) * (X : ℝ) * |β|) / (d : ℝ)) + 12 * ((q' : ℝ) * |β'|) * (M : ℝ) := by
            rw [hq'β']; ring
        _ ≤ 48 * ((q : ℝ) * (X : ℝ) * |β|) + 12 * (M : ℝ) := by
            have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos_nat
            have hdiv : ((q : ℝ) * (X : ℝ) * |β|) / (d : ℝ) ≤ (q : ℝ) * (X : ℝ) * |β| :=
              div_le_self (by positivity) hd1
            nlinarith [Nat.cast_nonneg (α := ℝ) M]
        _ ≤ 48 * BX + 12 * (M : ℝ) := by
            have := le_max_right (q : ℝ) ((q : ℝ) * (X : ℝ) * |β|)
            linarith
    have h1log : 1 ≤ 1 + Real.log ((max q M : ℕ) : ℝ) := by linarith
    have hdio_simp : (∑ m ∈ Finset.Icc 1 M, geoBound L' ((m : ℝ) * ((a : ℝ) / (q' : ℝ) + β'))) ≤
        120 * (1 + Real.log ((max q M : ℕ) : ℝ)) * ((X : ℝ) / BX + (M : ℝ) + BX) := by
      have h8 : 8 * ((M : ℝ) + (q' : ℝ)) * (1 + Real.log (q' : ℝ)) ≤
          8 * ((M : ℝ) + BX) * (1 + Real.log ((max q M : ℕ) : ℝ)) := by
        gcongr
      have h4 : 4 * (M : ℝ) * (1 + Real.log (M : ℝ)) ≤
          4 * (M : ℝ) * (1 + Real.log ((max q M : ℕ) : ℝ)) := by
        gcongr
      have hBX0 : 0 ≤ BX := hBX_pos.le
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hXBX0 : 0 ≤ (X : ℝ) / BX := by positivity
      nlinarith only [hdio, h8, h4, hterm_s0, hterm_12, h1log, hBX0, hM0, hXBX0]
    calc 2 * Cmax * W * (∑ m ∈ Finset.Icc 1 M, geoBound L' ((m : ℝ) * ((a : ℝ) / (q' : ℝ) + β')))
        ≤ 2 * Cmax * W * (120 * (1 + Real.log ((max q M : ℕ) : ℝ)) * ((X : ℝ) / BX + (M : ℝ) + BX)) :=
          mul_le_mul_of_nonneg_left hdio_simp (by positivity)
      _ = 240 * Cmax * W * (1 + Real.log ((max q M : ℕ) : ℝ)) * ((X : ℝ) / BX + (M : ℝ) + BX) := by ring
  calc ∑ d ∈ q.divisors, ‖((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ m ∈ Finset.Icc 1 M, c m *
          ∑ l ∈ Finset.Ioc (u m / d) (v m / d),
            (w (d * l) : ℂ) * eChar ((l : ℝ) * ((m : ℝ) * ((d : ℝ) * α)))‖
      ≤ ∑ _d ∈ q.divisors, 240 * Cmax * W * (1 + Real.log ((max q M : ℕ) : ℝ)) *
          ((X : ℝ) / BX + (M : ℝ) + BX) := Finset.sum_le_sum hd_bound
    _ = (q.divisors.card : ℝ) * (240 * Cmax * W * (1 + Real.log ((max q M : ℕ) : ℝ)) *
          ((X : ℝ) / BX + (M : ℝ) + BX)) := by simp
    _ = 240 * Cmax * W * (q.divisors.card : ℝ) * (1 + Real.log ((max q M : ℕ) : ℝ)) *
          ((X : ℝ) / BX + (M : ℝ) + BX) := by ring

end KumchevPart2

namespace KumchevPart3

open Finset

noncomputable def credit (k : ℕ) (y : ℝ) : ℝ :=
  if (9 / 5 : ℝ) - 2 * (k : ℝ) * y ≤ 0 then 1 / (2 * (k : ℝ))
  else min (1 / (2 * (k : ℝ))) (y / ((9 / 5 : ℝ) - 2 * (k : ℝ) * y))

noncomputable def bestCredit (y : ℝ) : ℝ :=
  max (credit 2 y) (max (credit 3 y) (credit 4 y))

lemma credit_pos {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) : 0 < credit k y := by
  unfold credit
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  split_ifs with h
  · positivity
  · push_neg at h
    exact lt_min (by positivity) (div_pos hy h)

lemma credit_le_inv_two_mul {k : ℕ} (hk : 1 ≤ k) (y : ℝ) :
    credit k y ≤ 1 / (2 * (k : ℝ)) := by
  unfold credit
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma credit_mul_le {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) :
    credit k y * ((9 / 5 : ℝ) - 2 * (k : ℝ) * y) ≤ y := by
  unfold credit
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  split_ifs with h
  · have hnonpos : (1 / (2 * (k : ℝ))) * ((9 / 5 : ℝ) - 2 * (k : ℝ) * y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  · push_neg at h
    have hle : min (1 / (2 * (k : ℝ))) (y / ((9 / 5 : ℝ) - 2 * (k : ℝ) * y)) ≤
        y / ((9 / 5 : ℝ) - 2 * (k : ℝ) * y) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_right hle h.le
    rw [div_mul_cancel₀ _ h.ne'] at hmul
    exact hmul

lemma credit1_eq {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 9 / 20) :
    credit 1 y = y / ((9 / 5 : ℝ) - 2 * y) := by
  unfold credit
  have hden : (0 : ℝ) < 9 / 5 - 2 * (1 : ℕ) * y := by norm_num; linarith
  rw [if_neg (not_le.mpr hden)]
  norm_num
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

lemma credit2_eq {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 9 / 40) :
    credit 2 y = y / ((9 / 5 : ℝ) - 4 * y) := by
  unfold credit
  have hden : (0 : ℝ) < 9 / 5 - 2 * (2 : ℕ) * y := by norm_num; linarith
  rw [if_neg (not_le.mpr hden)]
  norm_num
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

lemma credit3_eq_of_le {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 3 / 20) :
    credit 3 y = y / ((9 / 5 : ℝ) - 6 * y) := by
  unfold credit
  have hden : (0 : ℝ) < 9 / 5 - 2 * (3 : ℕ) * y := by norm_num; linarith
  rw [if_neg (not_le.mpr hden)]
  norm_num
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

lemma credit3_eq_of_ge {y : ℝ} (hy : 3 / 20 ≤ y) :
    credit 3 y = 1 / 6 := by
  unfold credit
  split_ifs with h
  · norm_num
  · push Not at h
    norm_num at h ⊢
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith

lemma credit4_eq_of_le {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 9 / 80) :
    credit 4 y = y / ((9 / 5 : ℝ) - 8 * y) := by
  unfold credit
  have hden : (0 : ℝ) < 9 / 5 - 2 * (4 : ℕ) * y := by norm_num; linarith
  rw [if_neg (not_le.mpr hden)]
  norm_num
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

lemma credit4_eq_of_ge {y : ℝ} (hy : 9 / 80 ≤ y) :
    credit 4 y = 1 / 8 := by
  unfold credit
  split_ifs with h
  · norm_num
  · push Not at h
    norm_num at h ⊢
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith

lemma credit1_tangent {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 9 / 20) :
    (9 / 5 : ℝ) * y - 8 / 25 ≤ credit 1 y := by
  rw [credit1_eq hy0 hy]
  have hden : (0 : ℝ) < 9 / 5 - 2 * y := by linarith
  rw [le_div_iff₀ hden]
  nlinarith [sq_nonneg (5 * y - 2)]

lemma credit2_tangent {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 9 / 40) :
    (9 / 5 : ℝ) * y - 4 / 25 ≤ credit 2 y := by
  rw [credit2_eq hy0 hy]
  have hden : (0 : ℝ) < 9 / 5 - 4 * y := by linarith
  rw [le_div_iff₀ hden]
  nlinarith [sq_nonneg (5 * y - 1)]

lemma credit3_tangent {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 3 / 20) :
    (9 / 5 : ℝ) * y - 8 / 75 ≤ credit 3 y := by
  rw [credit3_eq_of_le hy0 hy]
  have hden : (0 : ℝ) < 9 / 5 - 6 * y := by linarith
  rw [le_div_iff₀ hden]
  nlinarith [sq_nonneg (15 * y - 2)]

lemma bestCredit_ge_linear {y : ℝ} (hy0 : 1 / 10 ≤ y) (hy : y ≤ 9 / 40) :
    (5 / 6 : ℝ) * y + 1 / 60 ≤ bestCredit y := by
  unfold bestCredit
  by_cases h1 : y ≤ 9 / 80
  · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
    rw [credit4_eq_of_le (by linarith) h1]
    have hden : (0 : ℝ) < 9 / 5 - 8 * y := by linarith
    rw [le_div_iff₀ hden]
    nlinarith
  · push_neg at h1
    by_cases h2 : y ≤ 13 / 100
    · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
      rw [credit4_eq_of_ge h1.le]
      linarith
    · push_neg at h2
      by_cases h3 : y ≤ 3 / 20
      · refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
        rw [credit3_eq_of_le (by linarith) h3]
        have hden : (0 : ℝ) < 9 / 5 - 6 * y := by linarith
        rw [le_div_iff₀ hden]
        nlinarith
      · push_neg at h3
        by_cases h4 : y ≤ 9 / 50
        · refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
          rw [credit3_eq_of_ge h3.le]
          linarith
        · push_neg at h4
          refine le_trans ?_ (le_max_left _ _)
          rw [credit2_eq (by linarith) hy]
          have hden : (0 : ℝ) < 9 / 5 - 4 * y := by linarith
          rw [le_div_iff₀ hden]
          nlinarith

lemma bestCredit_ge_self_on_small {y : ℝ} (hy0 : 1 / 10 ≤ y) (hy : y ≤ 1 / 8) :
    y ≤ bestCredit y := by
  unfold bestCredit
  refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
  by_cases h1 : y ≤ 9 / 80
  · rw [credit4_eq_of_le (by linarith) h1]
    have hden : (0 : ℝ) < 9 / 5 - 8 * y := by linarith
    rw [le_div_iff₀ hden]
    nlinarith
  · rw [credit4_eq_of_ge (le_of_not_ge h1)]
    linarith

lemma bestCredit_ge_self_on_mid {y : ℝ} (hy0 : 2 / 15 ≤ y) (hy : y ≤ 1 / 6) :
    y ≤ bestCredit y := by
  unfold bestCredit
  refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
  by_cases h1 : y ≤ 3 / 20
  · rw [credit3_eq_of_le (by linarith) h1]
    have hden : (0 : ℝ) < 9 / 5 - 6 * y := by linarith
    rw [le_div_iff₀ hden]
    nlinarith
  · rw [credit3_eq_of_ge (le_of_not_ge h1)]
    linarith

lemma bestCredit_ge_sub_defect_on_low {y : ℝ} (hy0 : 1 / 10 ≤ y) (hy : y ≤ 1 / 6) :
    y - 1 / 280 ≤ bestCredit y := by
  by_cases h1 : y ≤ 1 / 8
  · linarith [bestCredit_ge_self_on_small hy0 h1]
  · by_cases h2 : y ≤ 9 / 70
    · unfold bestCredit
      have hc4 : credit 4 y = 1 / 8 := credit4_eq_of_ge (by linarith)
      have hle : credit 4 y ≤ max (credit 2 y) (max (credit 3 y) (credit 4 y)) :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
    · by_cases h3 : y ≤ 2 / 15
      · unfold bestCredit
        refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
        rw [credit3_eq_of_le (by linarith) (by linarith)]
        have hden : (0 : ℝ) < 9 / 5 - 6 * y := by linarith
        rw [le_div_iff₀ hden]
        nlinarith
      · linarith [bestCredit_ge_self_on_mid (le_of_not_ge h3) hy]

lemma credit1_ge_on_431 {y : ℝ} (hy1 : 431 / 1000 ≤ y) (hy2 : y ≤ 9 / 20) :
    1 ≤ credit 1 y + (5 / 6 : ℝ) * (1 - y) + 1 / 15 := by
  rw [credit1_eq (by linarith) hy2]
  have hden : (0 : ℝ) < 9 / 5 - 2 * y := by linarith
  have haux : 1 - ((5 / 6 : ℝ) * (1 - y) + 1 / 15) ≤ y / ((9 / 5 : ℝ) - 2 * y) := by
    rw [le_div_iff₀ hden]
    nlinarith
  linarith

lemma credit1_surplus_ge_5_12 {y : ℝ} (hy1 : 5 / 12 ≤ y) (hy2 : y ≤ 9 / 20) :
    y + 1 / 70 ≤ credit 1 y := by
  rw [credit1_eq (by linarith) hy2]
  have hden : (0 : ℝ) < 9 / 5 - 2 * y := by linarith
  rw [le_div_iff₀ hden]
  nlinarith

lemma case_card_three {y a b c : ℝ}
    (hy0 : 0 ≤ y) (hy : y < 9 / 20)
    (ha0 : 0 ≤ a) (ha : a ≤ 9 / 40)
    (hb0 : 0 ≤ b) (hb : b ≤ 9 / 40)
    (hc0 : 0 ≤ c) (hc : c ≤ 9 / 40)
    (hsum : y + a + b + c = 1) :
    1 ≤ credit 1 y + bestCredit a + bestCredit b + bestCredit c := by
  have hy1 := credit1_tangent hy0 hy.le
  have ha2 : (9 / 5 : ℝ) * a - 4 / 25 ≤ bestCredit a :=
    (credit2_tangent ha0 ha).trans (le_max_left _ _)
  have hb2 : (9 / 5 : ℝ) * b - 4 / 25 ≤ bestCredit b :=
    (credit2_tangent hb0 hb).trans (le_max_left _ _)
  have hc2 : (9 / 5 : ℝ) * c - 4 / 25 ≤ bestCredit c :=
    (credit2_tangent hc0 hc).trans (le_max_left _ _)
  linarith

lemma case_card_five {y a1 a2 a3 a4 a5 : ℝ}
    (hy : y < 9 / 20)
    (hlo1 : 11 / 20 - y < a1) (hlo2 : 11 / 20 - y < a2) (hlo3 : 11 / 20 - y < a3)
    (hlo4 : 11 / 20 - y < a4) (hlo5 : 11 / 20 - y < a5)
    (hsum : y + a1 + a2 + a3 + a4 + a5 = 1) :
    1 ≤ credit 1 y + bestCredit a1 + bestCredit a2 + bestCredit a3 + bestCredit a4 + bestCredit a5 := by
  have hy_lo : 7 / 16 < y := by linarith
  have hup1 : a1 < 3 / 20 := by linarith
  have hup2 : a2 < 3 / 20 := by linarith
  have hup3 : a3 < 3 / 20 := by linarith
  have hup4 : a4 < 3 / 20 := by linarith
  have hup5 : a5 < 3 / 20 := by linarith
  have h1 := bestCredit_ge_sub_defect_on_low (by linarith) (by linarith : a1 ≤ 1 / 6)
  have h2 := bestCredit_ge_sub_defect_on_low (by linarith) (by linarith : a2 ≤ 1 / 6)
  have h3 := bestCredit_ge_sub_defect_on_low (by linarith) (by linarith : a3 ≤ 1 / 6)
  have h4 := bestCredit_ge_sub_defect_on_low (by linarith) (by linarith : a4 ≤ 1 / 6)
  have h5 := bestCredit_ge_sub_defect_on_low (by linarith) (by linarith : a5 ≤ 1 / 6)
  have hc1 : y + 1 / 30 ≤ credit 1 y := by
    rw [credit1_eq (by linarith) hy.le]
    have hden : (0 : ℝ) < 9 / 5 - 2 * y := by linarith
    rw [le_div_iff₀ hden]
    nlinarith
  linarith

lemma case_card_four_sorted {y a1 a2 a3 a4 : ℝ}
    (hy : y < 9 / 20)
    (hlo1 : 11 / 20 - y < a1)
    (hord1 : a1 ≤ a2) (hord2 : a2 ≤ a3) (hord3 : a3 ≤ a4)
    (hhi4 : a4 ≤ 9 / 40)
    (hsum : y + a1 + a2 + a3 + a4 = 1) :
    1 ≤ credit 1 y + bestCredit a1 + bestCredit a2 + bestCredit a3 + bestCredit a4 := by
  have hy_lo : 2 / 5 < y := by linarith
  have ha1_pos : 1 / 10 < a1 := by linarith
  by_cases hy_big : 431 / 1000 ≤ y
  · have hb1 := bestCredit_ge_linear (by linarith) (by linarith : a1 ≤ 9 / 40)
    have hb2 := bestCredit_ge_linear (by linarith) (by linarith : a2 ≤ 9 / 40)
    have hb3 := bestCredit_ge_linear (by linarith) (by linarith : a3 ≤ 9 / 40)
    have hb4 := bestCredit_ge_linear (by linarith) hhi4
    have hc1 := credit1_ge_on_431 hy_big hy.le
    linarith
  · push_neg at hy_big
    by_cases ha4_le : a4 ≤ 1 / 6
    · by_cases hy_small : y ≤ 5 / 12
      · have h1 := bestCredit_ge_self_on_mid (by linarith) (by linarith : a1 ≤ 1 / 6)
        have h2 := bestCredit_ge_self_on_mid (by linarith) (by linarith : a2 ≤ 1 / 6)
        have h3 := bestCredit_ge_self_on_mid (by linarith) (by linarith : a3 ≤ 1 / 6)
        have h4 := bestCredit_ge_self_on_mid (by linarith) ha4_le
        have hc1 : y ≤ credit 1 y := by
          rw [credit1_eq (by linarith) hy.le]
          have hden : (0 : ℝ) < 9 / 5 - 2 * y := by linarith
          rw [le_div_iff₀ hden]; nlinarith
        linarith
      · push_neg at hy_small
        have h1 := bestCredit_ge_sub_defect_on_low (by linarith) (by linarith : a1 ≤ 1 / 6)
        have h2 := bestCredit_ge_sub_defect_on_low (by linarith) (by linarith : a2 ≤ 1 / 6)
        have h3 := bestCredit_ge_sub_defect_on_low (by linarith) (by linarith : a3 ≤ 1 / 6)
        have h4 := bestCredit_ge_sub_defect_on_low (by linarith) ha4_le
        have hc1 := credit1_surplus_ge_5_12 hy_small.le hy.le
        linarith
    · push_neg at ha4_le
      have ha3_le : a3 ≤ 1 / 6 := by linarith
      have ha2_le : a2 ≤ 3 / 20 := by linarith
      have ha1_le : a1 ≤ 3 / 20 := by linarith
      have h1 : (9 / 5 : ℝ) * a1 - 8 / 75 ≤ bestCredit a1 :=
        (credit3_tangent (by linarith) ha1_le).trans
          (le_trans (le_max_left _ _) (le_max_right _ _))
      have h2 : (9 / 5 : ℝ) * a2 - 8 / 75 ≤ bestCredit a2 :=
        (credit3_tangent (by linarith) ha2_le).trans
          (le_trans (le_max_left _ _) (le_max_right _ _))
      by_cases ha3_mid : a3 ≤ 3 / 20
      · have h3 : (9 / 5 : ℝ) * a3 - 8 / 75 ≤ bestCredit a3 :=
          (credit3_tangent (by linarith) ha3_mid).trans
            (le_trans (le_max_left _ _) (le_max_right _ _))
        have hc1 := credit1_tangent (by linarith) hy.le
        by_cases ha4_mid : a4 ≤ 9 / 50
        · have h4 : (1 / 6 : ℝ) ≤ bestCredit a4 := by
            rw [← credit3_eq_of_ge (by linarith : (3 / 20 : ℝ) ≤ a4)]
            exact le_trans (le_max_left _ _) (le_max_right _ _)
          linarith
        · have h4 : (9 / 5 : ℝ) * a4 - 4 / 25 ≤ bestCredit a4 :=
            (credit2_tangent (by linarith) hhi4).trans (le_max_left _ _)
          linarith
      · push_neg at ha3_mid
        have h3 : (1 / 6 : ℝ) ≤ bestCredit a3 := by
          rw [← credit3_eq_of_ge ha3_mid.le]
          exact le_trans (le_max_left _ _) (le_max_right _ _)
        have hy_gt : 5 / 12 < y := by linarith
        by_cases ha4_mid : a4 ≤ 9 / 50
        · have h4 : (1 / 6 : ℝ) ≤ bestCredit a4 := by
            rw [← credit3_eq_of_ge (by linarith : (3 / 20 : ℝ) ≤ a4)]
            exact le_trans (le_max_left _ _) (le_max_right _ _)
          have h12_lb : 11 / 10 - 2 * y < a1 + a2 := by linarith
          have hgoal : 1 ≤ credit 1 y + (9 / 5 : ℝ) * (11 / 10 - 2 * y) - 16 / 75 + 1 / 3 := by
            rw [credit1_eq (by linarith) hy.le]
            have hden : (0 : ℝ) < 9 / 5 - 2 * y := by linarith
            have haux : 1 - ((9 / 5 : ℝ) * (11 / 10 - 2 * y) - 16 / 75 + 1 / 3) ≤
                y / ((9 / 5 : ℝ) - 2 * y) := by
              rw [le_div_iff₀ hden]
              nlinarith only [hy_gt, hy_big]
            linarith
          linarith
        · push Not at ha4_mid
          have h4 : (9 / 5 : ℝ) * a4 - 4 / 25 ≤ bestCredit a4 :=
            (credit2_tangent (by linarith) hhi4).trans (le_max_left _ _)
          have hy_ge3 : 43 / 100 < y := by linarith
          have h124_lb : 32 / 25 - 2 * y < a1 + a2 + a4 := by linarith
          have hgoal : 1 ≤ credit 1 y + (9 / 5 : ℝ) * (32 / 25 - 2 * y) - 16 / 75 - 4 / 25 + 1 / 6 := by
            rw [credit1_eq (by linarith) hy.le]
            have hden : (0 : ℝ) < 9 / 5 - 2 * y := by linarith
            have haux : 1 - ((9 / 5 : ℝ) * (32 / 25 - 2 * y) - 16 / 75 - 4 / 25 + 1 / 6) ≤
                y / ((9 / 5 : ℝ) - 2 * y) := by
              rw [le_div_iff₀ hden]
              nlinarith only [hy_ge3, hy_big]
            linarith
          linarith

lemma case_card_four {y a1 a2 a3 a4 : ℝ}
    (hy : y < 9 / 20)
    (hlo1 : 11 / 20 - y < a1) (hlo2 : 11 / 20 - y < a2)
    (hlo3 : 11 / 20 - y < a3) (hlo4 : 11 / 20 - y < a4)
    (hhi1 : a1 ≤ 9 / 40) (hhi2 : a2 ≤ 9 / 40)
    (hhi3 : a3 ≤ 9 / 40) (hhi4 : a4 ≤ 9 / 40)
    (hsum : y + a1 + a2 + a3 + a4 = 1) :
    1 ≤ credit 1 y + bestCredit a1 + bestCredit a2 + bestCredit a3 + bestCredit a4 := by
  let L : List ℝ := [a1, a2, a3, a4]
  let S : List ℝ := L.mergeSort (· ≤ ·)
  have hperm : S.Perm L := List.mergeSort_perm L (· ≤ ·)
  have hlen : S.length = 4 := by rw [hperm.length_eq]; rfl
  have hsorted : S.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) L
  rcases List.length_eq_four.mp hlen with ⟨b1, b2, b3, b4, hS⟩
  rw [hS] at hperm hsorted
  have hmem : ∀ z ∈ [b1, b2, b3, b4], 11 / 20 - y < z ∧ z ≤ 9 / 40 := by
    intro z hz
    have hz' : z ∈ L := hperm.subset hz
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hz'
    rcases hz' with rfl | rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩
  have hb1 := hmem b1 (by simp)
  have hb4 := hmem b4 (by simp)
  have hord : b1 ≤ b2 ∧ b2 ≤ b3 ∧ b3 ≤ b4 := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hsorted
    exact ⟨hsorted.1 b2 (Or.inl rfl), hsorted.2.1 b3 (Or.inl rfl), hsorted.2.2.1 b4 rfl⟩
  have hsum_eq : b1 + b2 + b3 + b4 = a1 + a2 + a3 + a4 := by
    have := hperm.sum_eq
    simp only [L, List.sum_cons, List.sum_nil, add_zero] at this
    linarith
  have hcr_eq : bestCredit b1 + bestCredit b2 + bestCredit b3 + bestCredit b4 =
      bestCredit a1 + bestCredit a2 + bestCredit a3 + bestCredit a4 := by
    have := (hperm.map bestCredit).sum_eq
    simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
    linarith
  have hmain := case_card_four_sorted hy hb1.1 hord.1 hord.2.1 hord.2.2 hb4.2 (by linarith)
  linarith

lemma exists_k_bestCredit (y : ℝ) : ∃ k : ℕ, (k = 2 ∨ k = 3 ∨ k = 4) ∧ credit k y = bestCredit y := by
  unfold bestCredit
  rcases le_total (credit 3 y) (credit 4 y) with h34 | h43
  · rw [max_eq_right h34]
    rcases le_total (credit 2 y) (credit 4 y) with h24 | h42
    · exact ⟨4, Or.inr (Or.inr rfl), (max_eq_right h24).symm⟩
    · exact ⟨2, Or.inl rfl, (max_eq_left h42).symm⟩
  · rw [max_eq_left h43]
    rcases le_total (credit 2 y) (credit 3 y) with h23 | h32
    · exact ⟨3, Or.inr (Or.inl rfl), (max_eq_right h23).symm⟩
    · exact ⟨2, Or.inl rfl, (max_eq_left h32).symm⟩

theorem combinatorial_partition {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ)
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hxhi : ∀ i ∈ s, x i ≤ 9 / 40)
    (hsum : ∑ i ∈ s, x i = 1) :
    (∃ t ⊆ s, (9 / 20 : ℝ) ≤ ∑ i ∈ t, x i ∧ ∑ i ∈ t, x i ≤ 11 / 20) ∨
    (∃ (t : Finset ι) (k : ι → ℕ),
      t ⊆ s ∧
      0 < ∑ i ∈ t, x i ∧
      ∑ i ∈ t, x i < 9 / 20 ∧
      (∀ i ∈ s \ t, 11 / 20 - ∑ j ∈ t, x j < x i ∧ (k i = 2 ∨ k i = 3 ∨ k i = 4)) ∧
      3 ≤ (s \ t).card ∧ (s \ t).card ≤ 5 ∧
      1 ≤ credit 1 (∑ i ∈ t, x i) + ∑ i ∈ s \ t, credit (k i) (x i)) := by
  by_cases htype2 : ∃ t ⊆ s, (9 / 20 : ℝ) ≤ ∑ i ∈ t, x i ∧ ∑ i ∈ t, x i ≤ 11 / 20
  · exact Or.inl htype2
  · right
    push_neg at htype2
    let C := s.powerset.filter (fun u => ∑ i ∈ u, x i < 9 / 20)
    have hCne : C.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset s, by norm_num⟩⟩
    obtain ⟨t0, ht0C, ht0max⟩ := C.exists_max_image (fun u => ∑ i ∈ u, x i) hCne
    let t := t0 ∪ s.filter (fun i => x i = 0)
    have ht0_sub : t0 ⊆ s := Finset.mem_powerset.mp (Finset.mem_filter.mp ht0C).1
    have ht_sub : t ⊆ s := Finset.union_subset ht0_sub (Finset.filter_subset _ _)
    have ht_sum_eq : ∑ i ∈ t, x i = ∑ i ∈ t0, x i := by
      have hu := Finset.sum_union_inter (s₁ := t0) (s₂ := s.filter (fun i => x i = 0)) (f := x)
      have h1 : ∑ i ∈ s.filter (fun i => x i = 0), x i = 0 :=
        Finset.sum_eq_zero fun i hi => (Finset.mem_filter.mp hi).2
      have h2 : ∑ i ∈ t0 ∩ s.filter (fun i => x i = 0), x i = 0 :=
        Finset.sum_eq_zero fun i hi => (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
      change ∑ i ∈ t0 ∪ s.filter (fun i => x i = 0), x i = _
      linarith
    have ht_lt : ∑ i ∈ t, x i < 9 / 20 := by rw [ht_sum_eq]; exact (Finset.mem_filter.mp ht0C).2
    set y : ℝ := ∑ i ∈ t, x i
    have hy0 : 0 ≤ y := Finset.sum_nonneg fun i hi => hx0 i (ht_sub hi)
    have hrest_sum : ∑ i ∈ s \ t, x i = 1 - y := by
      have := Finset.sum_sdiff ht_sub (f := x)
      linarith
    have hstep : ∀ i ∈ s \ t, 11 / 20 - y < x i := by
      intro i hi
      have his : i ∈ s := (Finset.mem_sdiff.mp hi).1
      have hit : i ∉ t := (Finset.mem_sdiff.mp hi).2
      have hxi_ne : x i ≠ 0 := by
        intro h0
        exact hit (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨his, h0⟩))
      have hxi_pos : 0 < x i := lt_of_le_of_ne (hx0 i his) (Ne.symm hxi_ne)
      have hsub : insert i t ⊆ s := Finset.insert_subset_iff.mpr ⟨his, ht_sub⟩
      have hsum_ins : ∑ j ∈ insert i t, x j = x i + y := Finset.sum_insert hit
      have hge : (9 / 20 : ℝ) ≤ x i + y := by
        by_contra hlt
        push Not at hlt
        have hinsC : insert i t ∈ C := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr hsub, by linarith⟩
        have hle := ht0max (insert i t) hinsC
        rw [hsum_ins, ← ht_sum_eq] at hle
        linarith
      have hgt := htype2 (insert i t) hsub (by rw [hsum_ins]; exact hge)
      rw [hsum_ins] at hgt
      linarith
    have hcard_ge3 : 3 ≤ (s \ t).card := by
      by_contra hlt
      push Not at hlt
      have hub : ∑ i ∈ s \ t, x i ≤ ((s \ t).card : ℝ) * (9 / 40 : ℝ) := by
        calc ∑ i ∈ s \ t, x i ≤ ∑ _i ∈ s \ t, (9 / 40 : ℝ) :=
              Finset.sum_le_sum fun i hi => hxhi i (Finset.mem_sdiff.mp hi).1
          _ = ((s \ t).card : ℝ) * (9 / 40 : ℝ) := by simp
      have hc2 : ((s \ t).card : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp hlt
      linarith
    have hcard_le5 : (s \ t).card ≤ 5 := by
      by_contra hgt
      push Not at hgt
      have hne : (s \ t).Nonempty := Finset.card_pos.mp (by omega)
      have hlb : ((s \ t).card : ℝ) * (11 / 20 - y) < ∑ i ∈ s \ t, x i := by
        calc ((s \ t).card : ℝ) * (11 / 20 - y) = ∑ _i ∈ s \ t, (11 / 20 - y) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ i ∈ s \ t, x i := Finset.sum_lt_sum_of_nonempty hne hstep
      have hc6 : (6 : ℝ) ≤ ((s \ t).card : ℝ) := by exact_mod_cast hgt
      have hpos_diff : 0 < 11 / 20 - y := by linarith
      nlinarith
    have hy_pos : 0 < y := by
      have hne : (s \ t).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i, hi⟩ := hne
      have h1 := hstep i hi
      have h2 := hxhi i (Finset.mem_sdiff.mp hi).1
      linarith
    have hbest : 1 ≤ credit 1 y + ∑ i ∈ s \ t, bestCredit (x i) := by
      have hcases : (s \ t).card = 3 ∨ (s \ t).card = 4 ∨ (s \ t).card = 5 := by omega
      rcases hcases with hc3 | hc4 | hc5
      · rw [Finset.card_eq_three] at hc3
        obtain ⟨i1, i2, i3, h12, h13, h23, heq⟩ := hc3
        have hmem1 : i1 ∈ s \ t := by rw [heq]; simp
        have hmem2 : i2 ∈ s \ t := by rw [heq]; simp
        have hmem3 : i3 ∈ s \ t := by rw [heq]; simp
        rw [heq] at hrest_sum ⊢
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          Finset.sum_singleton, h12, h13, h23, or_self, not_false_eq_true] at hrest_sum ⊢
        have hmain := case_card_three hy0 ht_lt
          (hx0 i1 (Finset.mem_sdiff.mp hmem1).1) (hxhi i1 (Finset.mem_sdiff.mp hmem1).1)
          (hx0 i2 (Finset.mem_sdiff.mp hmem2).1) (hxhi i2 (Finset.mem_sdiff.mp hmem2).1)
          (hx0 i3 (Finset.mem_sdiff.mp hmem3).1) (hxhi i3 (Finset.mem_sdiff.mp hmem3).1)
          (by linarith)
        linarith
      · obtain ⟨i1, s1, hi1, hs1, hc3⟩ := Finset.card_eq_succ.mp hc4
        rw [Finset.card_eq_three] at hc3
        obtain ⟨i2, i3, i4, h23, h24, h34, hs1eq⟩ := hc3
        have heq : s \ t = insert i1 {i2, i3, i4} := by rw [← hs1, hs1eq]
        rw [hs1eq] at hi1
        have hmem1 : i1 ∈ s \ t := by rw [heq]; simp
        have hmem2 : i2 ∈ s \ t := by rw [heq]; simp
        have hmem3 : i3 ∈ s \ t := by rw [heq]; simp
        have hmem4 : i4 ∈ s \ t := by rw [heq]; simp
        have hlo1 := hstep i1 hmem1
        have hlo2 := hstep i2 hmem2
        have hlo3 := hstep i3 hmem3
        have hlo4 := hstep i4 hmem4
        have hhi1 := hxhi i1 (Finset.mem_sdiff.mp hmem1).1
        have hhi2 := hxhi i2 (Finset.mem_sdiff.mp hmem2).1
        have hhi3 := hxhi i3 (Finset.mem_sdiff.mp hmem3).1
        have hhi4 := hxhi i4 (Finset.mem_sdiff.mp hmem4).1
        rw [heq, Finset.sum_insert hi1] at hrest_sum ⊢
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          Finset.sum_singleton, h23, h24, h34, or_self, not_false_eq_true] at hrest_sum ⊢
        have hmain := case_card_four ht_lt hlo1 hlo2 hlo3 hlo4 hhi1 hhi2 hhi3 hhi4 (by linarith)
        linarith
      · obtain ⟨i1, s1, hi1, hs1, hc4'⟩ := Finset.card_eq_succ.mp hc5
        obtain ⟨i2, s2, hi2, hs2, hc3'⟩ := Finset.card_eq_succ.mp hc4'
        rw [Finset.card_eq_three] at hc3'
        obtain ⟨i3, i4, i5, h34, h35, h45, hs2eq⟩ := hc3'
        have heq : s \ t = insert i1 (insert i2 {i3, i4, i5}) := by rw [← hs1, ← hs2, hs2eq]
        rw [← hs2, hs2eq] at hi1
        rw [hs2eq] at hi2
        have hmem1 : i1 ∈ s \ t := by rw [heq]; simp
        have hmem2 : i2 ∈ s \ t := by rw [heq]; simp
        have hmem3 : i3 ∈ s \ t := by rw [heq]; simp
        have hmem4 : i4 ∈ s \ t := by rw [heq]; simp
        have hmem5 : i5 ∈ s \ t := by rw [heq]; simp
        have hlo1 := hstep i1 hmem1
        have hlo2 := hstep i2 hmem2
        have hlo3 := hstep i3 hmem3
        have hlo4 := hstep i4 hmem4
        have hlo5 := hstep i5 hmem5
        rw [heq, Finset.sum_insert hi1, Finset.sum_insert hi2] at hrest_sum ⊢
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          Finset.sum_singleton, h34, h35, h45, or_self, not_false_eq_true] at hrest_sum ⊢
        have hmain := case_card_five ht_lt hlo1 hlo2 hlo3 hlo4 hlo5 (by linarith)
        linarith
    choose k hk_mem hk_eq using fun i => exists_k_bestCredit (x i)
    refine ⟨t, k, ht_sub, hy_pos, ht_lt, ?_, hcard_ge3, hcard_le5, ?_⟩
    · intro i hi
      exact ⟨hstep i hi, hk_mem i⟩
    · have hsum_k : ∑ i ∈ s \ t, credit (k i) (x i) = ∑ i ∈ s \ t, bestCredit (x i) :=
        Finset.sum_congr rfl fun i _ => hk_eq i
      linarith

end KumchevPart3

namespace KumchevPart4

open Finset Real Complex MeasureTheory Set
open scoped BigOperators

/-- Additive character `e(x) = exp(2 * pi * i * x)`. -/
noncomputable def eChar (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

lemma eChar_add (x y : ℝ) : eChar (x + y) = eChar x * eChar y := by
  unfold eChar
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma eChar_sub (x y : ℝ) : eChar (x - y) = eChar x * eChar (-y) := by
  rw [sub_eq_add_neg, eChar_add]

lemma eChar_norm (x : ℝ) : ‖eChar x‖ = 1 := by
  unfold eChar
  exact Complex.norm_exp_ofReal_mul_I _

/-- Continuous piecewise-linear trapezoid on `ℝ`:
    0 outside `(u0 - δ, u1 + δ)`, 1 on `[u0, u1]`, linear ramps of width `δ`. -/
noncomputable def trapWeight (u0 u1 δ u : ℝ) : ℝ :=
  max 0 (min 1 (min ((u - (u0 - δ)) / δ) (((u1 + δ) - u) / δ)))

lemma trapWeight_continuous (u0 u1 δ : ℝ) : Continuous (trapWeight u0 u1 δ) := by
  unfold trapWeight
  fun_prop

lemma trapWeight_nonneg (u0 u1 δ u : ℝ) : 0 ≤ trapWeight u0 u1 δ u :=
  le_max_left _ _

lemma trapWeight_le_one (u0 u1 δ u : ℝ) : trapWeight u0 u1 δ u ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

lemma trapWeight_eq_zero_of_le {u0 u1 δ u : ℝ} (hδ : 0 < δ) (hu : u ≤ u0 - δ) :
    trapWeight u0 u1 δ u = 0 := by
  unfold trapWeight
  apply max_eq_left
  refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le

lemma trapWeight_eq_zero_of_ge {u0 u1 δ u : ℝ} (hδ : 0 < δ) (hu : u1 + δ ≤ u) :
    trapWeight u0 u1 δ u = 0 := by
  unfold trapWeight
  apply max_eq_left
  refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le

lemma trapWeight_eq_one_of_mem_Icc {u0 u1 δ u : ℝ} (hδ : 0 < δ)
    (hu0 : u0 ≤ u) (hu1 : u ≤ u1) :
    trapWeight u0 u1 δ u = 1 := by
  unfold trapWeight
  have h1 : 1 ≤ (u - (u0 - δ)) / δ := by rw [le_div_iff₀ hδ]; linarith
  have h2 : 1 ≤ ((u1 + δ) - u) / δ := by rw [le_div_iff₀ hδ]; linarith
  rw [min_eq_left (le_min h1 h2), max_eq_right (by norm_num)]

lemma trapWeight_eq_left_ramp {u0 u1 δ u : ℝ} (hδ : 0 < δ) (hu01 : u0 ≤ u1)
    (hlo : u0 - δ ≤ u) (hhi : u ≤ u0) :
    trapWeight u0 u1 δ u = (u - (u0 - δ)) / δ := by
  unfold trapWeight
  have h0 : 0 ≤ (u - (u0 - δ)) / δ := div_nonneg (by linarith) hδ.le
  have h1 : (u - (u0 - δ)) / δ ≤ 1 := by rw [div_le_iff₀ hδ]; linarith
  have h2 : 1 ≤ ((u1 + δ) - u) / δ := by rw [le_div_iff₀ hδ]; linarith
  rw [min_eq_left (h1.trans h2), min_eq_right h1, max_eq_right h0]

lemma trapWeight_eq_right_ramp {u0 u1 δ u : ℝ} (hδ : 0 < δ) (hu01 : u0 ≤ u1)
    (hlo : u1 ≤ u) (hhi : u ≤ u1 + δ) :
    trapWeight u0 u1 δ u = ((u1 + δ) - u) / δ := by
  unfold trapWeight
  have h0 : 0 ≤ ((u1 + δ) - u) / δ := div_nonneg (by linarith) hδ.le
  have h1 : ((u1 + δ) - u) / δ ≤ 1 := by rw [div_le_iff₀ hδ]; linarith
  have h2 : 1 ≤ (u - (u0 - δ)) / δ := by rw [le_div_iff₀ hδ]; linarith
  rw [min_eq_right (h1.trans h2), min_eq_right h1, max_eq_right h0]

/-- Elementary derivative helper: `d/du exp(i * φ(u)) = i * φ'(u) * exp(i * φ(u))`. -/
lemma hasDerivAt_exp_ofReal_mul_I {φ : ℝ → ℝ} {φ' u : ℝ} (hφ : HasDerivAt φ φ' u) :
    HasDerivAt (fun t : ℝ => Complex.exp ((φ t : ℂ) * Complex.I))
      (((φ' : ℂ) * Complex.I) * Complex.exp ((φ u : ℂ) * Complex.I)) u := by
  have h1 : HasDerivAt (fun t : ℝ => (φ t : ℂ)) (φ' : ℂ) u := hφ.ofReal_comp
  have h2 : HasDerivAt (fun t : ℝ => (φ t : ℂ) * Complex.I) ((φ' : ℂ) * Complex.I) u :=
    h1.mul_const Complex.I
  simpa [mul_comm] using h2.cexp

/-- Van der Corput 1st derivative bound for affine weight `w(u) = c0 + c1 * u` and
    phase `φ` with monotone `φ'` bounded below by `m > 0` in absolute value. -/
lemma norm_integral_affine_exp_le_of_deriv_lb
    {a b c0 c1 m : ℝ} {φ φ' φ'' : ℝ → ℝ}
    (hab : a ≤ b) (hm : 0 < m)
    (hφ : ∀ u ∈ Icc a b, HasDerivAt φ (φ' u) u)
    (hφ' : ∀ u ∈ Icc a b, HasDerivAt φ' (φ'' u) u)
    (hφ''_cont : ContinuousOn φ'' (Icc a b))
    (hsign : (∀ u ∈ Icc a b, 0 ≤ φ'' u) ∨ (∀ u ∈ Icc a b, φ'' u ≤ 0))
    (hlb : ∀ u ∈ Icc a b, m ≤ |φ' u|)
    (hw : ∀ u ∈ Icc a b, |c0 + c1 * u| ≤ 1) :
    ‖∫ u in a..b, ((c0 + c1 * u : ℝ) : ℂ) * Complex.exp ((φ u : ℂ) * Complex.I)‖ ≤
      (4 + (b - a) * |c1|) / m := by
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hφ'_ne : ∀ u ∈ Icc a b, φ' u ≠ 0 := fun u hu h0 => by
    have := hlb u hu; rw [h0, abs_zero] at this; linarith
  have hφ'_cont : ContinuousOn φ' (Icc a b) :=
    fun u hu => (hφ' u hu).continuousAt.continuousWithinAt
  have hφ_cont : ContinuousOn φ (Icc a b) :=
    fun u hu => (hφ u hu).continuousAt.continuousWithinAt
  let U : ℝ → ℂ := fun u => (((c0 + c1 * u) / φ' u : ℝ) : ℂ) / Complex.I
  let U' : ℝ → ℂ := fun u =>
    (((c1 * φ' u - (c0 + c1 * u) * φ'' u) / (φ' u) ^ 2 : ℝ) : ℂ) / Complex.I
  let V : ℝ → ℂ := fun u => Complex.exp ((φ u : ℂ) * Complex.I)
  let V' : ℝ → ℂ := fun u => (((φ' u : ℂ) * Complex.I) * V u)
  have hU_deriv : ∀ u ∈ uIcc a b, HasDerivAt U (U' u) u := by
    intro u hu
    rw [huIcc] at hu
    have hnum : HasDerivAt (fun t : ℝ => c0 + c1 * t) c1 u := by
      have h1 := ((hasDerivAt_id u).const_mul c1).const_add c0
      simpa only [id_eq, mul_one] using h1
    have hq : HasDerivAt (fun t : ℝ => (c0 + c1 * t) / φ' t)
        ((c1 * φ' u - (c0 + c1 * u) * φ'' u) / (φ' u) ^ 2) u :=
      hnum.div (hφ' u hu) (hφ'_ne u hu)
    exact (hq.ofReal_comp).div_const Complex.I
  have hV_deriv : ∀ u ∈ uIcc a b, HasDerivAt V (V' u) u := by
    intro u hu
    rw [huIcc] at hu
    exact hasDerivAt_exp_ofReal_mul_I (hφ u hu)
  have hU'_cont : ContinuousOn U' (uIcc a b) := by
    rw [huIcc]
    have hr : ContinuousOn (fun u : ℝ => (c1 * φ' u - (c0 + c1 * u) * φ'' u) / (φ' u) ^ 2) (Icc a b) := by
      refine ContinuousOn.div ?_ (hφ'_cont.pow 2) (fun u hu => pow_ne_zero 2 (hφ'_ne u hu))
      exact (continuousOn_const.mul hφ'_cont).sub
        ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).mul hφ''_cont)
    exact (Complex.continuous_ofReal.comp_continuousOn hr).div_const Complex.I
  have hV'_cont : ContinuousOn V' (uIcc a b) := by
    rw [huIcc]
    have hV_cont : ContinuousOn V (Icc a b) :=
      Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn hφ_cont).mul continuousOn_const)
    exact ((Complex.continuous_ofReal.comp_continuousOn hφ'_cont).mul continuousOn_const).mul hV_cont
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hU_deriv hV_deriv
    (hU'_cont.intervalIntegrable) (hV'_cont.intervalIntegrable)
  have hlhs_eq : (∫ u in a..b, ((c0 + c1 * u : ℝ) : ℂ) * Complex.exp ((φ u : ℂ) * Complex.I)) =
      ∫ u in a..b, U u * V' u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [huIcc] at hu
    dsimp only [U, V', V]
    have hne : (φ' u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hφ'_ne u hu)
    push_cast
    field_simp [hne, Complex.I_ne_zero]
  rw [hlhs_eq, hibp]
  have hnorm_U : ∀ u ∈ Icc a b, ‖U u * V u‖ ≤ 1 / m := by
    intro u hu
    dsimp only [U, V]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div, Complex.norm_I, div_one,
      Complex.norm_real, Real.norm_eq_abs, abs_div]
    have h1 := hw u hu
    have h2 := hlb u hu
    have hpos : 0 < |φ' u| := lt_of_lt_of_le hm h2
    calc |c0 + c1 * u| / |φ' u|
        ≤ 1 / |φ' u| := div_le_div_of_nonneg_right h1 hpos.le
      _ ≤ 1 / m := one_div_le_one_div_of_le hm h2
  have hnorm_U'V : ∀ u ∈ Icc a b, ‖U' u * V u‖ ≤ |c1| / m + |φ'' u| / (φ' u) ^ 2 := by
    intro u hu
    dsimp only [U', V]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div, Complex.norm_I, div_one,
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, sq_abs]
    have hpos : 0 < |φ' u| := lt_of_lt_of_le hm (hlb u hu)
    have hsq : 0 < (φ' u) ^ 2 := sq_pos_of_ne_zero (hφ'_ne u hu)
    have htri : |c1 * φ' u - (c0 + c1 * u) * φ'' u| ≤ |c1| * |φ' u| + |φ'' u| := by
      calc |c1 * φ' u - (c0 + c1 * u) * φ'' u|
          ≤ |c1 * φ' u| + |(c0 + c1 * u) * φ'' u| := abs_sub _ _
        _ = |c1| * |φ' u| + |c0 + c1 * u| * |φ'' u| := by rw [abs_mul, abs_mul]
        _ ≤ |c1| * |φ' u| + 1 * |φ'' u| := by gcongr; exact hw u hu
        _ = |c1| * |φ' u| + |φ'' u| := by rw [one_mul]
    calc |c1 * φ' u - (c0 + c1 * u) * φ'' u| / (φ' u) ^ 2
        ≤ (|c1| * |φ' u| + |φ'' u|) / (φ' u) ^ 2 := div_le_div_of_nonneg_right htri hsq.le
      _ = |c1| / |φ' u| + |φ'' u| / (φ' u) ^ 2 := by
          rw [add_div, ← sq_abs (φ' u), sq, mul_div_mul_right _ _ hpos.ne']
      _ ≤ |c1| / m + |φ'' u| / (φ' u) ^ 2 := by
          gcongr; exact hlb u hu
  have hint_le : ‖∫ u in a..b, U' u * V u‖ ≤ (b - a) * (|c1| / m) + 2 / m := by
    have hcont_rhs : ContinuousOn (fun u => |c1| / m + |φ'' u| / (φ' u) ^ 2) (uIcc a b) := by
      rw [huIcc]
      exact continuousOn_const.add
        ((continuous_abs.comp_continuousOn hφ''_cont).div (hφ'_cont.pow 2)
          (fun u hu => pow_ne_zero 2 (hφ'_ne u hu)))
    have h1 : ‖∫ u in a..b, U' u * V u‖ ≤ ∫ u in a..b, (|c1| / m + |φ'' u| / (φ' u) ^ 2) := by
      refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
      refine intervalIntegral.integral_mono_on hab ?_ hcont_rhs.intervalIntegrable hnorm_U'V
      exact (continuous_norm.comp_continuousOn
        (hU'_cont.mul (Complex.continuous_exp.comp_continuousOn
          ((Complex.continuous_ofReal.comp_continuousOn (by rwa [huIcc])).mul continuousOn_const)))).intervalIntegrable
    have h2 : (∫ u in a..b, (|c1| / m + |φ'' u| / (φ' u) ^ 2)) =
        (b - a) * (|c1| / m) + ∫ u in a..b, |φ'' u| / (φ' u) ^ 2 := by
      have hcont2 : ContinuousOn (fun u => |φ'' u| / (φ' u) ^ 2) (uIcc a b) := by
        rw [huIcc]
        exact (continuous_abs.comp_continuousOn hφ''_cont).div (hφ'_cont.pow 2)
          (fun u hu => pow_ne_zero 2 (hφ'_ne u hu))
      rw [intervalIntegral.integral_add intervalIntegrable_const hcont2.intervalIntegrable,
        intervalIntegral.integral_const, smul_eq_mul]
    have h3 : (∫ u in a..b, |φ'' u| / (φ' u) ^ 2) ≤ 2 / m := by
      rcases hsign with hpos | hneg
      · have hcongr : (∫ u in a..b, |φ'' u| / (φ' u) ^ 2) = ∫ u in a..b, φ'' u / (φ' u) ^ 2 := by
          apply intervalIntegral.integral_congr
          intro u hu; rw [huIcc] at hu; dsimp only; rw [abs_of_nonneg (hpos u hu)]
        rw [hcongr]
        have hftc : (∫ u in a..b, φ'' u / (φ' u) ^ 2) = (-(1 / φ' b)) - (-(1 / φ' a)) := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun u => -(1 / φ' u)) (f' := fun u => φ'' u / (φ' u) ^ 2) (fun u hu => ?_) ?_
          · rw [huIcc] at hu
            have hd := ((hφ' u hu).inv (hφ'_ne u hu)).neg
            convert hd using 1
            · ext t; simp [one_div]
            · ring
          · rw [← huIcc] at hφ''_cont hφ'_cont
            exact (hφ''_cont.div (hφ'_cont.pow 2)
              (fun u hu => pow_ne_zero 2 (hφ'_ne u (by rwa [← huIcc])))).intervalIntegrable
        rw [hftc]
        have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
        have hb_mem : b ∈ Icc a b := ⟨hab, le_rfl⟩
        calc -(1 / φ' b) - -(1 / φ' a)
            ≤ |-(1 / φ' b)| + |1 / φ' a| := by
              have : -(1 / φ' b) - -(1 / φ' a) = -(1 / φ' b) + (1 / φ' a) := by ring
              rw [this]; exact (le_abs_self _).trans (abs_add_le _ _)
          _ = 1 / |φ' b| + 1 / |φ' a| := by rw [abs_neg, abs_div, abs_div, abs_one]
          _ ≤ 1 / m + 1 / m := add_le_add
              (one_div_le_one_div_of_le hm (hlb b hb_mem))
              (one_div_le_one_div_of_le hm (hlb a ha_mem))
          _ = 2 / m := by ring
      · have hcongr : (∫ u in a..b, |φ'' u| / (φ' u) ^ 2) = ∫ u in a..b, (-φ'' u) / (φ' u) ^ 2 := by
          apply intervalIntegral.integral_congr
          intro u hu; rw [huIcc] at hu; dsimp only; rw [abs_of_nonpos (hneg u hu)]
        rw [hcongr]
        have hftc : (∫ u in a..b, (-φ'' u) / (φ' u) ^ 2) = (1 / φ' b) - (1 / φ' a) := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun u => 1 / φ' u) (f' := fun u => (-φ'' u) / (φ' u) ^ 2) (fun u hu => ?_) ?_
          · rw [huIcc] at hu
            have hd := (hφ' u hu).inv (hφ'_ne u hu)
            convert hd using 1
            ext t; simp [one_div]
          · rw [← huIcc] at hφ''_cont hφ'_cont
            exact ((hφ''_cont.neg).div (hφ'_cont.pow 2)
              (fun u hu => pow_ne_zero 2 (hφ'_ne u (by rwa [← huIcc])))).intervalIntegrable
        rw [hftc]
        have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
        have hb_mem : b ∈ Icc a b := ⟨hab, le_rfl⟩
        calc 1 / φ' b - 1 / φ' a
            ≤ |1 / φ' b| + |1 / φ' a| := (le_abs_self _).trans (abs_sub _ _)
          _ = 1 / |φ' b| + 1 / |φ' a| := by rw [abs_div, abs_div, abs_one]
          _ ≤ 1 / m + 1 / m := add_le_add
              (one_div_le_one_div_of_le hm (hlb b hb_mem))
              (one_div_le_one_div_of_le hm (hlb a ha_mem))
          _ = 2 / m := by ring
    linarith
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Icc a b := ⟨hab, le_rfl⟩
  calc ‖U b * V b - U a * V a - ∫ u in a..b, U' u * V u‖
      ≤ ‖U b * V b - U a * V a‖ + ‖∫ u in a..b, U' u * V u‖ := norm_sub_le _ _
    _ ≤ (‖U b * V b‖ + ‖U a * V a‖) + ‖∫ u in a..b, U' u * V u‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (1 / m + 1 / m) + ((b - a) * (|c1| / m) + 2 / m) := by
        linarith [hnorm_U b hb_mem, hnorm_U a ha_mem, hint_le]
    _ = (4 + (b - a) * |c1|) / m := by ring

/-- Van der Corput 2nd derivative bound for `∫_a^b exp(i * φ(u)) du` when `|φ''(u)| ≥ M2 > 0`
    with constant sign on `[a, b]`. -/
lemma norm_integral_exp_le_of_second_deriv_lb
    {a b M2 : ℝ} {φ φ' φ'' : ℝ → ℝ}
    (hab : a ≤ b) (hM2 : 0 < M2)
    (hφ : ∀ u ∈ Icc a b, HasDerivAt φ (φ' u) u)
    (hφ' : ∀ u ∈ Icc a b, HasDerivAt φ' (φ'' u) u)
    (hφ''_cont : ContinuousOn φ'' (Icc a b))
    (hsign : (∀ u ∈ Icc a b, M2 ≤ φ'' u) ∨ (∀ u ∈ Icc a b, φ'' u ≤ -M2)) :
    ‖∫ u in a..b, Complex.exp ((φ u : ℂ) * Complex.I)‖ ≤ 10 / Real.sqrt M2 := by
  -- First prove the positive-second-derivative case, then deduce the negative case by conjugation.
  have hpos_case : ∀ (ψ ψ' ψ'' : ℝ → ℝ),
      (∀ u ∈ Icc a b, HasDerivAt ψ (ψ' u) u) →
      (∀ u ∈ Icc a b, HasDerivAt ψ' (ψ'' u) u) →
      ContinuousOn ψ'' (Icc a b) →
      (∀ u ∈ Icc a b, M2 ≤ ψ'' u) →
      ‖∫ u in a..b, Complex.exp ((ψ u : ℂ) * Complex.I)‖ ≤ 10 / Real.sqrt M2 := by
    intro ψ ψ' ψ'' hψ hψ' hψ''_cont hψ''_ge
    have hψ_cont : ContinuousOn ψ (Icc a b) :=
      fun u hu => (hψ u hu).continuousAt.continuousWithinAt
    have hψ'_cont : ContinuousOn ψ' (Icc a b) :=
      fun u hu => (hψ' u hu).continuousAt.continuousWithinAt
    have hdiff_ge : ∀ x y, x ∈ Icc a b → y ∈ Icc a b → x ≤ y → M2 * (y - x) ≤ ψ' y - ψ' x := by
      intro x y hx hy hxy
      have hsub : uIcc x y ⊆ Icc a b := by
        rw [uIcc_of_le hxy]; exact Icc_subset_Icc hx.1 hy.2
      have hftc : ψ' y - ψ' x = ∫ u in x..y, ψ'' u := by
        symm
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u hu => hψ' u (hsub hu))
          ((hψ''_cont.mono hsub).intervalIntegrable)
      rw [hftc]
      have hconst : M2 * (y - x) = ∫ _u in x..y, M2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [hconst]
      exact intervalIntegral.integral_mono_on hxy intervalIntegrable_const
        ((hψ''_cont.mono hsub).intervalIntegrable)
        (fun u hu => hψ''_ge u (Icc_subset_Icc hx.1 hy.2 hu))
    -- Find critical point c ∈ [a, b] with |ψ'(u)| ≥ M2 * |u - c|
    have hcrit : ∃ c ∈ Icc a b, ∀ u ∈ Icc a b, M2 * |u - c| ≤ |ψ' u| := by
      by_cases ha0 : 0 ≤ ψ' a
      · refine ⟨a, ⟨le_rfl, hab⟩, fun u hu => ?_⟩
        have h1 := hdiff_ge a u ⟨le_rfl, hab⟩ hu hu.1
        rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
        have h2 : 0 ≤ ψ' u := by nlinarith [hu.1]
        rw [abs_of_nonneg h2]; linarith
      · by_cases hb0 : ψ' b ≤ 0
        · refine ⟨b, ⟨hab, le_rfl⟩, fun u hu => ?_⟩
          have h1 := hdiff_ge u b hu ⟨hab, le_rfl⟩ hu.2
          have habs : |u - b| = b - u := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu.2)]
          rw [habs]
          have h2 : ψ' u ≤ 0 := by nlinarith [hu.2]
          rw [abs_of_nonpos h2]; linarith
        · push Not at ha0 hb0
          have h0_mem : (0 : ℝ) ∈ Icc (ψ' a) (ψ' b) := ⟨ha0.le, hb0.le⟩
          obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc hab hψ'_cont h0_mem
          refine ⟨c, hc_mem, fun u hu => ?_⟩
          rcases le_total c u with hcu | huc
          · have h1 := hdiff_ge c u hc_mem hu hcu
            rw [hc0, sub_zero] at h1
            rw [abs_of_nonneg (sub_nonneg.mpr hcu)]
            have h2 : 0 ≤ ψ' u := by nlinarith
            rw [abs_of_nonneg h2]; exact h1
          · have h1 := hdiff_ge u c hu hc_mem huc
            rw [hc0, zero_sub] at h1
            have habs : |u - c| = c - u := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huc)]
            rw [habs]
            have h2 : ψ' u ≤ 0 := by nlinarith
            rw [abs_of_nonpos h2]; linarith
    obtain ⟨c, hc_mem, hcrit_lb⟩ := hcrit
    set ρ : ℝ := 1 / Real.sqrt M2
    have hsq_pos : 0 < Real.sqrt M2 := Real.sqrt_pos.mpr hM2
    have hρ_pos : 0 < ρ := by positivity
    set a1 : ℝ := max a (c - ρ)
    set b1 : ℝ := min b (c + ρ)
    have ha_a1 : a ≤ a1 := le_max_left _ _
    have ha1_b1 : a1 ≤ b1 := by
      apply max_le
      · exact le_min hab (by linarith [hc_mem.1])
      · exact le_min (by linarith [hc_mem.2]) (by linarith)
    have hb1_b : b1 ≤ b := min_le_left _ _
    have hexp_cont : ContinuousOn (fun u : ℝ => Complex.exp ((ψ u : ℂ) * Complex.I)) (Icc a b) :=
      Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn hψ_cont).mul continuousOn_const)
    have hint_sub : ∀ x y, a ≤ x → x ≤ y → y ≤ b →
        IntervalIntegrable (fun u : ℝ => Complex.exp ((ψ u : ℂ) * Complex.I)) volume x y := by
      intro x y hax hxy hyb
      exact (hexp_cont.mono (by rw [uIcc_of_le hxy]; exact Icc_subset_Icc hax hyb)).intervalIntegrable
    have hsplit : (∫ u in a..b, Complex.exp ((ψ u : ℂ) * Complex.I)) =
        (∫ u in a..a1, Complex.exp ((ψ u : ℂ) * Complex.I)) +
        (∫ u in a1..b1, Complex.exp ((ψ u : ℂ) * Complex.I)) +
        (∫ u in b1..b, Complex.exp ((ψ u : ℂ) * Complex.I)) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hint_sub a a1 le_rfl ha_a1 (ha1_b1.trans hb1_b))
        (hint_sub a1 b1 ha_a1 ha1_b1 hb1_b)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hint_sub a b1 le_rfl (ha_a1.trans ha1_b1) hb1_b)
        (hint_sub b1 b (ha_a1.trans ha1_b1) hb1_b le_rfl)
      rw [← h2, ← h1]
    rw [hsplit]
    have hM2ρ : M2 * ρ = Real.sqrt M2 := by
      dsimp [ρ]
      rw [mul_one_div, div_eq_iff hsq_pos.ne', Real.mul_self_sqrt hM2.le]
    have hleft : ‖∫ u in a..a1, Complex.exp ((ψ u : ℂ) * Complex.I)‖ ≤ 4 / Real.sqrt M2 := by
      by_cases hlt : a < a1
      · have ha1_eq : a1 = c - ρ := by
          dsimp [a1] at hlt ⊢; exact max_eq_right_of_lt (by rwa [lt_max_iff, lt_self_iff_false, false_or] at hlt)
        have hsub : Icc a a1 ⊆ Icc a b := Icc_subset_Icc le_rfl (ha1_b1.trans hb1_b)
        have h1 := norm_integral_affine_exp_le_of_deriv_lb ha_a1 hsq_pos
          (fun u hu => hψ u (hsub hu)) (fun u hu => hψ' u (hsub hu))
          (hψ''_cont.mono hsub) (Or.inl fun u hu => hM2.le.trans (hψ''_ge u (hsub hu)))
          (fun u hu => by
            have hge : ρ ≤ |u - c| := by
              have huc : u ≤ c - ρ := by linarith [hu.2]
              have : |u - c| = c - u := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
              linarith
            calc Real.sqrt M2 = M2 * ρ := hM2ρ.symm
              _ ≤ M2 * |u - c| := mul_le_mul_of_nonneg_left hge hM2.le
              _ ≤ |ψ' u| := hcrit_lb u (hsub hu))
          (c0 := 1) (c1 := 0) (fun _ _ => by norm_num)
        simpa using h1
      · have heq : a = a1 := le_antisymm ha_a1 (le_of_not_gt hlt)
        rw [heq, intervalIntegral.integral_same, norm_zero]
        positivity
    have hmid : ‖∫ u in a1..b1, Complex.exp ((ψ u : ℂ) * Complex.I)‖ ≤ 2 / Real.sqrt M2 := by
      have hlen : b1 - a1 ≤ 2 * ρ := by
        have h1 : c - ρ ≤ a1 := le_max_right _ _
        have h2 : b1 ≤ c + ρ := min_le_right _ _
        linarith
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a1) (b := b1) (C := 1)
        (f := fun u => Complex.exp ((ψ u : ℂ) * Complex.I))
        (fun u _ => le_of_eq (Complex.norm_exp_ofReal_mul_I (ψ u)))
      rw [one_mul, abs_of_nonneg (sub_nonneg.mpr ha1_b1)] at h1
      calc ‖∫ u in a1..b1, Complex.exp ((ψ u : ℂ) * Complex.I)‖
          ≤ b1 - a1 := h1
        _ ≤ 2 * ρ := hlen
        _ = 2 / Real.sqrt M2 := by dsimp [ρ]; ring
    have hright : ‖∫ u in b1..b, Complex.exp ((ψ u : ℂ) * Complex.I)‖ ≤ 4 / Real.sqrt M2 := by
      by_cases hlt : b1 < b
      · have hb1_eq : b1 = c + ρ := by
          dsimp [b1] at hlt ⊢; exact min_eq_right_of_lt (by rwa [min_lt_iff, lt_self_iff_false, false_or] at hlt)
        have hsub : Icc b1 b ⊆ Icc a b := Icc_subset_Icc (ha_a1.trans ha1_b1) le_rfl
        have h1 := norm_integral_affine_exp_le_of_deriv_lb hb1_b hsq_pos
          (fun u hu => hψ u (hsub hu)) (fun u hu => hψ' u (hsub hu))
          (hψ''_cont.mono hsub) (Or.inl fun u hu => hM2.le.trans (hψ''_ge u (hsub hu)))
          (fun u hu => by
            have hge : ρ ≤ |u - c| := by
              have hcu : c + ρ ≤ u := by linarith [hu.1]
              have : |u - c| = u - c := abs_of_nonneg (by linarith)
              linarith
            calc Real.sqrt M2 = M2 * ρ := hM2ρ.symm
              _ ≤ M2 * |u - c| := mul_le_mul_of_nonneg_left hge hM2.le
              _ ≤ |ψ' u| := hcrit_lb u (hsub hu))
          (c0 := 1) (c1 := 0) (fun _ _ => by norm_num)
        simpa using h1
      · have heq : b1 = b := le_antisymm hb1_b (le_of_not_gt hlt)
        rw [heq, intervalIntegral.integral_same, norm_zero]
        positivity
    calc ‖(∫ u in a..a1, Complex.exp ((ψ u : ℂ) * Complex.I)) +
            (∫ u in a1..b1, Complex.exp ((ψ u : ℂ) * Complex.I)) +
            (∫ u in b1..b, Complex.exp ((ψ u : ℂ) * Complex.I))‖
        ≤ ‖(∫ u in a..a1, Complex.exp ((ψ u : ℂ) * Complex.I)) +
            (∫ u in a1..b1, Complex.exp ((ψ u : ℂ) * Complex.I))‖ +
            ‖∫ u in b1..b, Complex.exp ((ψ u : ℂ) * Complex.I)‖ := norm_add_le _ _
      _ ≤ ‖∫ u in a..a1, Complex.exp ((ψ u : ℂ) * Complex.I)‖ +
            ‖∫ u in a1..b1, Complex.exp ((ψ u : ℂ) * Complex.I)‖ +
            ‖∫ u in b1..b, Complex.exp ((ψ u : ℂ) * Complex.I)‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ 4 / Real.sqrt M2 + 2 / Real.sqrt M2 + 4 / Real.sqrt M2 := by linarith
      _ = 10 / Real.sqrt M2 := by ring
  rcases hsign with hpos | hneg
  · exact hpos_case φ φ' φ'' hφ hφ' hφ''_cont hpos
  · have hconj_norm : ‖∫ u in a..b, Complex.exp ((φ u : ℂ) * Complex.I)‖ =
        ‖∫ u in a..b, Complex.exp (((-φ u : ℝ) : ℂ) * Complex.I)‖ := by
      have heq : (∫ u in a..b, Complex.exp (((-φ u : ℝ) : ℂ) * Complex.I)) =
          starRingEnd ℂ (∫ u in a..b, Complex.exp ((φ u : ℂ) * Complex.I)) := by
        rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab, ← integral_conj]
        apply setIntegral_congr_fun measurableSet_Ioc
        intro u _
        dsimp only
        rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
        congr 1; ring
      rw [heq, Complex.norm_conj]
    rw [hconj_norm]
    exact hpos_case (fun u => -φ u) (fun u => -φ' u) (fun u => -φ'' u)
      (fun u hu => (hφ u hu).neg) (fun u hu => (hφ' u hu).neg)
      hφ''_cont.neg (fun u hu => by linarith [hneg u hu])

/-- Tail sum bound: `∑' k : ℤ, (if k ∈ Icc (-K) K then 0 else C / (k : ℝ)^2) ≤ 2 * C / K`. -/
lemma tsum_inv_sq_tail_int {K : ℕ} {C : ℝ} (hK : 1 ≤ K) (hC : 0 ≤ C) :
    Summable (fun k : ℤ => if k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then (0 : ℝ) else C / ((k : ℝ) ^ 2)) ∧
    (∑' k : ℤ, if k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then (0 : ℝ) else C / ((k : ℝ) ^ 2)) ≤
      2 * C / (K : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  -- Positive tail on ℕ: n > K
  let fpos : ℕ → ℝ := fun n => if n ≤ K then 0 else C / ((n : ℝ) ^ 2)
  have hfpos_nn : ∀ n, 0 ≤ fpos n := fun n => by dsimp [fpos]; split_ifs <;> positivity
  have hfin_pos : ∀ s : Finset ℕ, ∑ n ∈ s, fpos n ≤ C / (K : ℝ) := by
    intro s
    by_cases hs : s.Nonempty
    · set M := s.sup id + K + 1
      have hsub : s ⊆ Finset.range (M + 1) := by
        intro n hn
        exact Finset.mem_range.mpr (by have := Finset.le_sup (f := id) hn; dsimp [M] at *; omega)
      calc ∑ n ∈ s, fpos n
          ≤ ∑ n ∈ Finset.range (M + 1), fpos n :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hfpos_nn n)
        _ = ∑ n ∈ Finset.Ioc K M, C / ((n : ℝ) ^ 2) := by
            have h1 : (Finset.range (M + 1)).filter (fun n => ¬ n ≤ K) = Finset.Ioc K M := by
              ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]; omega
            calc ∑ n ∈ Finset.range (M + 1), fpos n
                = ∑ n ∈ (Finset.range (M + 1)).filter (fun n => ¬ n ≤ K), C / ((n : ℝ) ^ 2) := by
                  rw [Finset.sum_filter]
                  apply Finset.sum_congr rfl; intro n _; dsimp [fpos]; split_ifs <;> rfl
              _ = ∑ n ∈ Finset.Ioc K M, C / ((n : ℝ) ^ 2) := by rw [h1]
        _ ≤ ∑ n ∈ Finset.Ioc K M, C * (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
            apply Finset.sum_le_sum
            intro n hn
            have hn' := Finset.mem_Ioc.mp hn
            have hn1 : 1 ≤ n - 1 := by omega
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hn1
            have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
            have hinv : 1 / ((n : ℝ) ^ 2) ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
              rw [hcast]
              have hdiff : 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
                field_simp [hn_pos.ne', show (n : ℝ) - 1 ≠ 0 by linarith]; ring
              rw [hdiff]
              apply one_div_le_one_div_of_le (by nlinarith)
              nlinarith
            calc C / ((n : ℝ) ^ 2) = C * (1 / ((n : ℝ) ^ 2)) := by ring
              _ ≤ C * (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hinv hC
        _ = C * ∑ n ∈ Finset.Ioc K M, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by rw [Finset.mul_sum]
        _ = C * (1 / (K : ℝ) - 1 / (M : ℝ)) := by
            congr 1
            have hlen : M = K + (M - K) := by dsimp [M]; omega
            set d := M - K
            have hIoc : Finset.Ioc K (K + d) = (Finset.range d).image (fun j => K + 1 + j) := by
              ext n; simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
              constructor
              · intro ⟨h1, h2⟩; exact ⟨n - (K + 1), by omega, by omega⟩
              · rintro ⟨j, hj, rfl⟩; omega
            rw [hlen, hIoc, Finset.sum_image (f := fun n => (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ))
              (by intro a _ b _ h; dsimp at h; omega)]
            have hcongr : ∑ j ∈ Finset.range d,
                ((1 : ℝ) / (((K + 1 + j - 1 : ℕ) : ℝ)) - 1 / ((K + 1 + j : ℕ) : ℝ)) =
                ∑ j ∈ Finset.range d,
                ((1 : ℝ) / ((K + j : ℕ) : ℝ) - 1 / ((K + (j + 1) : ℕ) : ℝ)) := by
              apply Finset.sum_congr rfl; intro j _
              have h1 : K + 1 + j - 1 = K + j := by omega
              have h2 : K + 1 + j = K + (j + 1) := by omega
              rw [h1, h2]
            rw [hcongr, Finset.sum_range_sub' (fun j => (1 : ℝ) / ((K + j : ℕ) : ℝ)) d]
            simp only [add_zero]
        _ ≤ C / (K : ℝ) := by
            have hM_pos : (0 : ℝ) < (M : ℝ) := by dsimp [M]; positivity
            have : 1 / (K : ℝ) - 1 / (M : ℝ) ≤ 1 / (K : ℝ) := by linarith [one_div_pos.mpr hM_pos]
            calc C * (1 / (K : ℝ) - 1 / (M : ℝ)) ≤ C * (1 / (K : ℝ)) :=
                  mul_le_mul_of_nonneg_left this hC
              _ = C / (K : ℝ) := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
      positivity
  have hsum_pos : Summable fpos := summable_of_sum_le hfpos_nn hfin_pos
  have htsum_pos : ∑' n : ℕ, fpos n ≤ C / (K : ℝ) := hsum_pos.tsum_le_of_sum_le hfin_pos
  -- Now transfer to ℤ via `summable_int_iff_summable_nat_and_neg`
  let g : ℤ → ℝ := fun k => if k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then 0 else C / ((k : ℝ) ^ 2)
  have hg_pos : (fun n : ℕ => g (n : ℤ)) = fpos := by
    ext n; dsimp [g, fpos]
    by_cases hn : n ≤ K
    · rw [if_pos (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), if_pos hn]
    · rw [if_neg (by intro h; have := (Finset.mem_Icc.mp h).2; omega), if_neg hn]
      push_cast; rfl
  have hg_neg : (fun n : ℕ => g (-(n : ℤ))) = fpos := by
    ext n; dsimp [g, fpos]
    by_cases hn : n ≤ K
    · rw [if_pos (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), if_pos hn]
    · rw [if_neg (by intro h; have := (Finset.mem_Icc.mp h).1; omega), if_neg hn]
      push_cast; ring_nf
  have hsum_g : Summable g := by
    rw [summable_int_iff_summable_nat_and_neg, hg_pos, hg_neg]
    exact ⟨hsum_pos, hsum_pos⟩
  refine ⟨hsum_g, ?_⟩
  have h0 : g 0 = 0 := by
    dsimp [g]; exact if_pos (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have htsum_int : ∑' k : ℤ, g k = (∑' n : ℕ, g (n : ℤ)) + (∑' n : ℕ, g (-(n : ℤ))) - g 0 := by
    have hneg_succ_eq : (fun n : ℕ => g (-((n : ℤ) + 1))) = fun n : ℕ => fpos (n + 1) := by
      ext n
      have hcast : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
      rw [hcast]; exact congrFun hg_neg (n + 1)
    have hsplit := tsum_of_nat_of_neg_add_one (f := g) (by rwa [hg_pos])
      (by rw [hneg_succ_eq]; exact (summable_nat_add_iff 1).mpr hsum_pos)
    have hshift : (∑' n : ℕ, g (-(n : ℤ))) = g 0 + ∑' n : ℕ, g (-((n : ℤ) + 1)) := by
      have h1 := (hsum_pos.congr (fun n => (congrFun hg_neg n).symm)).tsum_eq_zero_add
      have h2 : (∑' n : ℕ, g (-((n + 1 : ℕ) : ℤ))) = ∑' n : ℕ, g (-((n : ℤ) + 1)) := by
        congr 1
      simpa [h2] using h1
    linarith
  rw [htsum_int, hg_pos, hg_neg, h0, sub_zero]
  change (∑' n : ℕ, fpos n) + (∑' n : ℕ, fpos n) ≤ 2 * C / (K : ℝ)
  have h2C : C / (K : ℝ) + C / (K : ℝ) = 2 * C / (K : ℝ) := by ring
  linarith

/-- Specific Fourier coefficient `gHat` of the trapezoidal bump times `e(β * L0 * exp(12 * u))`. -/
noncomputable def trapFunc (u0 u1 δ L0 β : ℝ) (u : ℝ) : ℂ :=
  (trapWeight u0 u1 δ u : ℂ) * eChar (β * L0 * Real.exp (12 * u))

noncomputable def trapFourierCoeff (u0 u1 δ L0 β : ℝ) (k : ℤ) : ℂ :=
  ∫ u in (0 : ℝ)..1, trapFunc u0 u1 δ L0 β u * eChar (-(k : ℝ) * u)

/-- Splitting `trapFourierCoeff` into the 3 smooth subintervals `[u0 - δ, u0]`, `[u0, u1]`, `[u1, u1 + δ]`. -/
lemma trapFourierCoeff_eq_three_integrals
    {u0 u1 δ L0 β : ℝ} (hδ : 0 < δ) (h0 : 0 < u0 - δ) (hu01 : u0 ≤ u1) (h1 : u1 + δ < 1) (k : ℤ) :
    trapFourierCoeff u0 u1 δ L0 β k =
      (∫ u in (u0 - δ)..u0, (((u - (u0 - δ)) / δ : ℝ) : ℂ) *
        Complex.exp ((2 * Real.pi * (β * L0 * Real.exp (12 * u) - (k : ℝ) * u) : ℝ) * Complex.I)) +
      (∫ u in u0..u1,
        Complex.exp ((2 * Real.pi * (β * L0 * Real.exp (12 * u) - (k : ℝ) * u) : ℝ) * Complex.I)) +
      (∫ u in u1..(u1 + δ), ((((u1 + δ) - u) / δ : ℝ) : ℂ) *
        Complex.exp ((2 * Real.pi * (β * L0 * Real.exp (12 * u) - (k : ℝ) * u) : ℝ) * Complex.I)) := by
  let F : ℝ → ℂ := fun u => trapFunc u0 u1 δ L0 β u * eChar (-(k : ℝ) * u)
  have hF_cont : Continuous F := by
    dsimp only [F, trapFunc, eChar]
    exact (Complex.continuous_ofReal.comp (trapWeight_continuous u0 u1 δ)).mul
      (Complex.continuous_exp.comp (by fun_prop)) |>.mul
      (Complex.continuous_exp.comp (by fun_prop))
  have hint : ∀ x y : ℝ, IntervalIntegrable F volume x y :=
    fun x y => hF_cont.intervalIntegrable x y
  have hsplit : (∫ u in (0 : ℝ)..1, F u) =
      (∫ u in (0 : ℝ)..(u0 - δ), F u) +
      (∫ u in (u0 - δ)..u0, F u) +
      (∫ u in u0..u1, F u) +
      (∫ u in u1..(u1 + δ), F u) +
      (∫ u in (u1 + δ)..1, F u) := by
    have s1 := intervalIntegral.integral_add_adjacent_intervals (hint 0 (u0 - δ)) (hint (u0 - δ) u0)
    have s2 := intervalIntegral.integral_add_adjacent_intervals (hint 0 u0) (hint u0 u1)
    have s3 := intervalIntegral.integral_add_adjacent_intervals (hint 0 u1) (hint u1 (u1 + δ))
    have s4 := intervalIntegral.integral_add_adjacent_intervals (hint 0 (u1 + δ)) (hint (u1 + δ) 1)
    rw [← s4, ← s3, ← s2, ← s1]
  have hzero_l : (∫ u in (0 : ℝ)..(u0 - δ), F u) = 0 := by
    trans (∫ _u in (0 : ℝ)..(u0 - δ), (0 : ℂ))
    · apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le h0.le] at hu
      dsimp only [F, trapFunc]
      rw [trapWeight_eq_zero_of_le hδ hu.2, Complex.ofReal_zero, zero_mul, zero_mul]
    · exact intervalIntegral.integral_zero
  have hzero_r : (∫ u in (u1 + δ)..1, F u) = 0 := by
    trans (∫ _u in (u1 + δ)..1, (0 : ℂ))
    · apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le h1.le] at hu
      dsimp only [F, trapFunc]
      rw [trapWeight_eq_zero_of_ge hδ hu.1, Complex.ofReal_zero, zero_mul, zero_mul]
    · exact intervalIntegral.integral_zero
  have hphase : ∀ u : ℝ, eChar (β * L0 * Real.exp (12 * u)) * eChar (-(k : ℝ) * u) =
      Complex.exp ((2 * Real.pi * (β * L0 * Real.exp (12 * u) - (k : ℝ) * u) : ℝ) * Complex.I) := by
    intro u
    rw [← eChar_add]; unfold eChar; congr 2; push_cast; ring
  have hl : (∫ u in (u0 - δ)..u0, F u) = ∫ u in (u0 - δ)..u0, (((u - (u0 - δ)) / δ : ℝ) : ℂ) *
      Complex.exp ((2 * Real.pi * (β * L0 * Real.exp (12 * u) - (k : ℝ) * u) : ℝ) * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    dsimp only [F, trapFunc]
    rw [mul_assoc, hphase u, trapWeight_eq_left_ramp hδ hu01 hu.1 hu.2]
  have hm : (∫ u in u0..u1, F u) = ∫ u in u0..u1,
      Complex.exp ((2 * Real.pi * (β * L0 * Real.exp (12 * u) - (k : ℝ) * u) : ℝ) * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hu01] at hu
    dsimp only [F, trapFunc]
    rw [mul_assoc, hphase u, trapWeight_eq_one_of_mem_Icc hδ hu.1 hu.2, Complex.ofReal_one, one_mul]
  have hr : (∫ u in u1..(u1 + δ), F u) = ∫ u in u1..(u1 + δ), ((((u1 + δ) - u) / δ : ℝ) : ℂ) *
      Complex.exp ((2 * Real.pi * (β * L0 * Real.exp (12 * u) - (k : ℝ) * u) : ℝ) * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    dsimp only [F, trapFunc]
    rw [mul_assoc, hphase u, trapWeight_eq_right_ramp hδ hu01 hu.1 hu.2]
  change (∫ u in (0 : ℝ)..1, F u) = _
  rw [hsplit, hzero_l, hzero_r, zero_add, add_zero, hl, hm, hr]

/-- Derivatives of `φ(u) = 2π (β L0 exp(12 u) - k u)`. -/
lemma hasDerivAt_phase (L0 β : ℝ) (k : ℤ) (u : ℝ) :
    HasDerivAt (fun t : ℝ => 2 * Real.pi * (β * L0 * Real.exp (12 * t) - (k : ℝ) * t))
      (2 * Real.pi * (12 * β * L0 * Real.exp (12 * u) - (k : ℝ))) u := by
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (12 * t)) (12 * Real.exp (12 * u)) u := by
    have h1 := ((hasDerivAt_id u).const_mul (12 : ℝ)).exp
    simpa [mul_comm] using h1
  have hlin : HasDerivAt (fun t : ℝ => (k : ℝ) * t) (k : ℝ) u := by
    simpa using (hasDerivAt_id u).const_mul (k : ℝ)
  have hsub := (hexp.const_mul (β * L0)).sub hlin
  have hmul := hsub.const_mul (2 * Real.pi)
  convert hmul using 1; ring

lemma hasDerivAt_phase_deriv (L0 β : ℝ) (k : ℤ) (u : ℝ) :
    HasDerivAt (fun t : ℝ => 2 * Real.pi * (12 * β * L0 * Real.exp (12 * t) - (k : ℝ)))
      (288 * Real.pi * β * L0 * Real.exp (12 * u)) u := by
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (12 * t)) (12 * Real.exp (12 * u)) u := by
    have h1 := ((hasDerivAt_id u).const_mul (12 : ℝ)).exp
    simpa [mul_comm] using h1
  have hsub := (hexp.const_mul (12 * β * L0)).sub (hasDerivAt_const u (k : ℝ))
  have hmul := hsub.const_mul (2 * Real.pi)
  convert hmul using 1; ring

/-- Region 2 bound (`|k| ≥ 96 * (X * |β| + 1)`): `‖trapFourierCoeff ... k‖ ≤ 6 / |k|`. -/
lemma trapFourierCoeff_region2_bound
    {u0 u1 δ L0 β Xr : ℝ} (hδ : 0 < δ) (h0 : 0 < u0 - δ) (hu01 : u0 ≤ u1) (h1 : u1 + δ < 1)
    (hXr : 0 < Xr) (hL0 : 0 < L0)
    (hupper : ∀ u ∈ Icc (u0 - δ) (u1 + δ), L0 * Real.exp (12 * u) ≤ 4 * Xr)
    (k : ℤ) (hk : 96 * (Xr * |β| + 1) ≤ |(k : ℝ)|) :
    ‖trapFourierCoeff u0 u1 δ L0 β k‖ ≤ 6 / |(k : ℝ)| := by
  rw [trapFourierCoeff_eq_three_integrals hδ h0 hu01 h1 k]
  let φ : ℝ → ℝ := fun u => 2 * Real.pi * (β * L0 * Real.exp (12 * u) - (k : ℝ) * u)
  let φ' : ℝ → ℝ := fun u => 2 * Real.pi * (12 * β * L0 * Real.exp (12 * u) - (k : ℝ))
  let φ'' : ℝ → ℝ := fun u => 288 * Real.pi * β * L0 * Real.exp (12 * u)
  have hk_pos : 0 < |(k : ℝ)| := by nlinarith [abs_nonneg β]
  have hm_pos : 0 < Real.pi * |(k : ℝ)| := mul_pos Real.pi_pos hk_pos
  have hlb : ∀ u ∈ Icc (u0 - δ) (u1 + δ), Real.pi * |(k : ℝ)| ≤ |φ' u| := by
    intro u hu
    have h12 : |12 * β * L0 * Real.exp (12 * u)| ≤ |(k : ℝ)| / 2 := by
      have hu_le := hupper u hu
      have hexp_pos : 0 < Real.exp (12 * u) := Real.exp_pos _
      have heq : |12 * β * L0 * Real.exp (12 * u)| = 12 * |β| * (L0 * Real.exp (12 * u)) := by
        rw [show 12 * β * L0 * Real.exp (12 * u) = 12 * β * (L0 * Real.exp (12 * u)) by ring]
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12),
          abs_of_pos (mul_pos hL0 hexp_pos)]
      rw [heq]
      nlinarith [abs_nonneg β]
    have htri : |(k : ℝ)| / 2 ≤ |12 * β * L0 * Real.exp (12 * u) - (k : ℝ)| := by
      have hsub := abs_sub_abs_le_abs_sub (k : ℝ) (12 * β * L0 * Real.exp (12 * u))
      rw [abs_sub_comm] at hsub
      linarith
    dsimp only [φ']
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  have hsign : (∀ u ∈ Icc (u0 - δ) (u1 + δ), 0 ≤ φ'' u) ∨
      (∀ u ∈ Icc (u0 - δ) (u1 + δ), φ'' u ≤ 0) := by
    rcases le_total 0 β with hβ | hβ
    · left; intro u _; dsimp only [φ'']; have := Real.exp_pos (12 * u); positivity
    · right; intro u _; dsimp only [φ'']
      have hpos : 0 ≤ 288 * Real.pi * L0 * Real.exp (12 * u) := by
        have := Real.exp_pos (12 * u); positivity
      nlinarith
  have hφ''_cont : Continuous φ'' := by dsimp only [φ'']; fun_prop
  -- Bound the 3 subintegrals via Helper Lemma A
  have hsub1 : Icc (u0 - δ) u0 ⊆ Icc (u0 - δ) (u1 + δ) := Icc_subset_Icc le_rfl (by linarith)
  have hsub2 : Icc u0 u1 ⊆ Icc (u0 - δ) (u1 + δ) := Icc_subset_Icc (by linarith) (by linarith)
  have hsub3 : Icc u1 (u1 + δ) ⊆ Icc (u0 - δ) (u1 + δ) := Icc_subset_Icc (by linarith) le_rfl
  have hb1 : ‖∫ u in (u0 - δ)..u0, (((u - (u0 - δ)) / δ : ℝ) : ℂ) * Complex.exp ((φ u : ℂ) * Complex.I)‖ ≤
      5 / (Real.pi * |(k : ℝ)|) := by
    have hrew : (∫ u in (u0 - δ)..u0, (((u - (u0 - δ)) / δ : ℝ) : ℂ) * Complex.exp ((φ u : ℂ) * Complex.I)) =
        ∫ u in (u0 - δ)..u0, (((-(u0 - δ) / δ) + (1 / δ) * u : ℝ) : ℂ) * Complex.exp ((φ u : ℂ) * Complex.I) := by
      apply intervalIntegral.integral_congr; intro u _; congr 2; ring
    rw [hrew]
    have hA := norm_integral_affine_exp_le_of_deriv_lb (by linarith : u0 - δ ≤ u0) hm_pos
      (fun u _ => hasDerivAt_phase L0 β k u) (fun u _ => hasDerivAt_phase_deriv L0 β k u)
      hφ''_cont.continuousOn (hsign.imp (fun h u hu => h u (hsub1 hu)) (fun h u hu => h u (hsub1 hu)))
      (fun u hu => hlb u (hsub1 hu)) (c0 := -(u0 - δ) / δ) (c1 := 1 / δ) (fun u hu => by
        have heq : -(u0 - δ) / δ + 1 / δ * u = (u - (u0 - δ)) / δ := by ring
        rw [heq, abs_of_nonneg (div_nonneg (by linarith [hu.1]) hδ.le), div_le_iff₀ hδ]
        linarith [hu.2])
    have hsimp : (4 + (u0 - (u0 - δ)) * |1 / δ|) = 5 := by
      rw [abs_of_pos (one_div_pos.mpr hδ)]; field_simp [hδ.ne']; ring
    rwa [hsimp] at hA
  have hb2 : ‖∫ u in u0..u1, Complex.exp ((φ u : ℂ) * Complex.I)‖ ≤ 4 / (Real.pi * |(k : ℝ)|) := by
    have hA := norm_integral_affine_exp_le_of_deriv_lb hu01 hm_pos
      (fun u _ => hasDerivAt_phase L0 β k u) (fun u _ => hasDerivAt_phase_deriv L0 β k u)
      hφ''_cont.continuousOn (hsign.imp (fun h u hu => h u (hsub2 hu)) (fun h u hu => h u (hsub2 hu)))
      (fun u hu => hlb u (hsub2 hu)) (c0 := 1) (c1 := 0) (fun _ _ => by norm_num)
    simpa only [zero_mul, add_zero, Complex.ofReal_one, one_mul, abs_zero, mul_zero] using hA
  have hb3 : ‖∫ u in u1..(u1 + δ), ((((u1 + δ) - u) / δ : ℝ) : ℂ) * Complex.exp ((φ u : ℂ) * Complex.I)‖ ≤
      5 / (Real.pi * |(k : ℝ)|) := by
    have hrew : (∫ u in u1..(u1 + δ), ((((u1 + δ) - u) / δ : ℝ) : ℂ) * Complex.exp ((φ u : ℂ) * Complex.I)) =
        ∫ u in u1..(u1 + δ), ((((u1 + δ) / δ) + (-(1 / δ)) * u : ℝ) : ℂ) * Complex.exp ((φ u : ℂ) * Complex.I) := by
      apply intervalIntegral.integral_congr; intro u _; congr 2; ring
    rw [hrew]
    have hA := norm_integral_affine_exp_le_of_deriv_lb (by linarith : u1 ≤ u1 + δ) hm_pos
      (fun u _ => hasDerivAt_phase L0 β k u) (fun u _ => hasDerivAt_phase_deriv L0 β k u)
      hφ''_cont.continuousOn (hsign.imp (fun h u hu => h u (hsub3 hu)) (fun h u hu => h u (hsub3 hu)))
      (fun u hu => hlb u (hsub3 hu)) (c0 := (u1 + δ) / δ) (c1 := -(1 / δ)) (fun u hu => by
        have heq : (u1 + δ) / δ + -(1 / δ) * u = ((u1 + δ) - u) / δ := by ring
        rw [heq, abs_of_nonneg (div_nonneg (by linarith [hu.2]) hδ.le), div_le_iff₀ hδ]
        linarith [hu.1])
    have hsimp : (4 + (u1 + δ - u1) * |-(1 / δ)|) = 5 := by
      rw [abs_neg, abs_of_pos (one_div_pos.mpr hδ)]; field_simp [hδ.ne']; ring
    rwa [hsimp] at hA
  calc ‖(∫ u in (u0 - δ)..u0, (((u - (u0 - δ)) / δ : ℝ) : ℂ) * Complex.exp ((φ u : ℂ) * Complex.I)) +
          (∫ u in u0..u1, Complex.exp ((φ u : ℂ) * Complex.I)) +
          (∫ u in u1..(u1 + δ), ((((u1 + δ) - u) / δ : ℝ) : ℂ) * Complex.exp ((φ u : ℂ) * Complex.I))‖
      ≤ ‖(∫ u in (u0 - δ)..u0, (((u - (u0 - δ)) / δ : ℝ) : ℂ) * Complex.exp ((φ u : ℂ) * Complex.I)) +
          (∫ u in u0..u1, Complex.exp ((φ u : ℂ) * Complex.I))‖ +
          ‖∫ u in u1..(u1 + δ), ((((u1 + δ) - u) / δ : ℝ) : ℂ) * Complex.exp ((φ u : ℂ) * Complex.I)‖ :=
        norm_add_le _ _
    _ ≤ ‖∫ u in (u0 - δ)..u0, (((u - (u0 - δ)) / δ : ℝ) : ℂ) * Complex.exp ((φ u : ℂ) * Complex.I)‖ +
          ‖∫ u in u0..u1, Complex.exp ((φ u : ℂ) * Complex.I)‖ +
          ‖∫ u in u1..(u1 + δ), ((((u1 + δ) - u) / δ : ℝ) : ℂ) * Complex.exp ((φ u : ℂ) * Complex.I)‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ 5 / (Real.pi * |(k : ℝ)|) + 4 / (Real.pi * |(k : ℝ)|) + 5 / (Real.pi * |(k : ℝ)|) := by linarith
    _ = 14 / (Real.pi * |(k : ℝ)|) := by ring
    _ ≤ 6 / |(k : ℝ)| := by
        rw [div_le_div_iff₀ hm_pos hk_pos]
        have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        nlinarith

/-- Universal / Region 1 bound: `‖trapFourierCoeff ... k‖ ≤ 2 * δ + 2 / √(1 + Xr * |β|)`. -/
lemma trapFourierCoeff_region1_bound
    {u0 u1 δ L0 β Xr : ℝ} (hδ : 0 < δ) (h0 : 0 < u0 - δ) (hu01 : u0 ≤ u1) (h1 : u1 + δ < 1)
    (hXr : 0 < Xr) (hL0 : 0 < L0)
    (hlower : ∀ u ∈ Icc u0 u1, Xr / 2 ≤ L0 * Real.exp (12 * u))
    (k : ℤ) :
    ‖trapFourierCoeff u0 u1 δ L0 β k‖ ≤ 2 * δ + 2 / Real.sqrt (1 + Xr * |β|) := by
  have htriv : ‖trapFourierCoeff u0 u1 δ L0 β k‖ ≤ 1 := by
    unfold trapFourierCoeff
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
      (a := (0 : ℝ)) (b := 1) (f := fun u => trapFunc u0 u1 δ L0 β u * eChar (-(k : ℝ) * u))
      (fun u _ => by
        dsimp only [trapFunc]
        rw [norm_mul, norm_mul, eChar_norm, eChar_norm, mul_one, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (trapWeight_nonneg _ _ _ _)]
        exact trapWeight_le_one _ _ _ _)
    simpa using hle
  by_cases hsmall : Xr * |β| ≤ 1
  · have hsq : Real.sqrt (1 + Xr * |β|) ≤ 2 := by
      have : 1 + Xr * |β| ≤ 4 := by linarith
      exact (Real.sqrt_le_sqrt this).trans_eq (by norm_num)
    have hsq_pos : 0 < Real.sqrt (1 + Xr * |β|) := Real.sqrt_pos.mpr (by positivity)
    have hge1 : 1 ≤ 2 / Real.sqrt (1 + Xr * |β|) := by rw [le_div_iff₀ hsq_pos]; linarith
    linarith
  · push Not at hsmall
    have hβ_pos : 0 < |β| := by
      by_contra h; push Not at h
      have : |β| = 0 := le_antisymm h (abs_nonneg _)
      rw [this, mul_zero] at hsmall; linarith
    rw [trapFourierCoeff_eq_three_integrals hδ h0 hu01 h1 k]
    let φ : ℝ → ℝ := fun u => 2 * Real.pi * (β * L0 * Real.exp (12 * u) - (k : ℝ) * u)
    let φ' : ℝ → ℝ := fun u => 2 * Real.pi * (12 * β * L0 * Real.exp (12 * u) - (k : ℝ))
    let φ'' : ℝ → ℝ := fun u => 288 * Real.pi * β * L0 * Real.exp (12 * u)
    have hleft : ‖∫ u in (u0 - δ)..u0, (((u - (u0 - δ)) / δ : ℝ) : ℂ) * Complex.exp ((φ u : ℂ) * Complex.I)‖ ≤ δ := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
        (a := u0 - δ) (b := u0)
        (f := fun u => (((u - (u0 - δ)) / δ : ℝ) : ℂ) * Complex.exp ((φ u : ℂ) * Complex.I))
        (fun u hu => by
          rw [Set.uIoc_of_le (by linarith)] at hu
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg (by linarith [hu.1]) hδ.le), div_le_iff₀ hδ]
          linarith [hu.2])
      simpa [abs_of_pos hδ] using hle
    have hright : ‖∫ u in u1..(u1 + δ), ((((u1 + δ) - u) / δ : ℝ) : ℂ) * Complex.exp ((φ u : ℂ) * Complex.I)‖ ≤ δ := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
        (a := u1) (b := u1 + δ)
        (f := fun u => ((((u1 + δ) - u) / δ : ℝ) : ℂ) * Complex.exp ((φ u : ℂ) * Complex.I))
        (fun u hu => by
          rw [Set.uIoc_of_le (by linarith)] at hu
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg (by linarith [hu.2]) hδ.le), div_le_iff₀ hδ]
          linarith [hu.1])
      simpa [abs_of_pos hδ] using hle
    set M2 : ℝ := 144 * Real.pi * Xr * |β|
    have hM2_pos : 0 < M2 := by positivity
    have hsign : (∀ u ∈ Icc u0 u1, M2 ≤ φ'' u) ∨ (∀ u ∈ Icc u0 u1, φ'' u ≤ -M2) := by
      rcases le_total 0 β with hβ | hβ
      · left; intro u hu
        dsimp only [φ'', M2]
        rw [abs_of_nonneg hβ]
        have hlo := hlower u hu
        have heq : 288 * Real.pi * β * L0 * Real.exp (12 * u) =
            288 * Real.pi * β * (L0 * Real.exp (12 * u)) := by ring
        rw [heq]
        have : 0 ≤ 288 * Real.pi * β := by positivity
        nlinarith [Real.pi_pos]
      · right; intro u hu
        dsimp only [φ'', M2]
        rw [abs_of_nonpos hβ]
        have hlo := hlower u hu
        have heq : 288 * Real.pi * β * L0 * Real.exp (12 * u) =
            -(288 * Real.pi * (-β) * (L0 * Real.exp (12 * u))) := by ring
        rw [heq]
        have : 0 ≤ 288 * Real.pi * (-β) := by nlinarith [Real.pi_pos]
        nlinarith [Real.pi_pos]
    have hmid := norm_integral_exp_le_of_second_deriv_lb hu01 hM2_pos
      (fun u _ => hasDerivAt_phase L0 β k u) (fun u _ => hasDerivAt_phase_deriv L0 β k u)
      (by dsimp only [φ'']; fun_prop : Continuous φ'').continuousOn hsign
    have hmid2 : 10 / Real.sqrt M2 ≤ 2 / Real.sqrt (1 + Xr * |β|) := by
      have hsq1 : 0 < Real.sqrt (1 + Xr * |β|) := Real.sqrt_pos.mpr (by positivity)
      have hsq2 : 0 < Real.sqrt M2 := Real.sqrt_pos.mpr hM2_pos
      rw [div_le_div_iff₀ hsq2 hsq1]
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hcmp : 25 * (1 + Xr * |β|) ≤ M2 := by dsimp [M2]; nlinarith
      have hsq_le := Real.sqrt_le_sqrt hcmp
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 25), show Real.sqrt 25 = 5 by norm_num] at hsq_le
      linarith
    calc ‖(∫ u in (u0 - δ)..u0, (((u - (u0 - δ)) / δ : ℝ) : ℂ) * Complex.exp ((φ u : ℂ) * Complex.I)) +
            (∫ u in u0..u1, Complex.exp ((φ u : ℂ) * Complex.I)) +
            (∫ u in u1..(u1 + δ), ((((u1 + δ) - u) / δ : ℝ) : ℂ) * Complex.exp ((φ u : ℂ) * Complex.I))‖
        ≤ ‖(∫ u in (u0 - δ)..u0, (((u - (u0 - δ)) / δ : ℝ) : ℂ) * Complex.exp ((φ u : ℂ) * Complex.I)) +
            (∫ u in u0..u1, Complex.exp ((φ u : ℂ) * Complex.I))‖ +
            ‖∫ u in u1..(u1 + δ), ((((u1 + δ) - u) / δ : ℝ) : ℂ) * Complex.exp ((φ u : ℂ) * Complex.I)‖ :=
          norm_add_le _ _
      _ ≤ ‖∫ u in (u0 - δ)..u0, (((u - (u0 - δ)) / δ : ℝ) : ℂ) * Complex.exp ((φ u : ℂ) * Complex.I)‖ +
            ‖∫ u in u0..u1, Complex.exp ((φ u : ℂ) * Complex.I)‖ +
            ‖∫ u in u1..(u1 + δ), ((((u1 + δ) - u) / δ : ℝ) : ℂ) * Complex.exp ((φ u : ℂ) * Complex.I)‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ δ + 2 / Real.sqrt (1 + Xr * |β|) + δ := by linarith
      _ = 2 * δ + 2 / Real.sqrt (1 + Xr * |β|) := by ring

/-- One integration by parts against `eChar(-k * u)` for a smooth affine-weighted exponential. -/
lemma ibp_affine_eChar {a b c0 c1 L0 β : ℝ} {k : ℤ} (hk : k ≠ 0) :
    let h : ℝ → ℝ := fun u => 2 * Real.pi * β * L0 * Real.exp (12 * u)
    let f : ℝ → ℂ := fun u => ((c0 + c1 * u : ℝ) : ℂ) * Complex.exp ((h u : ℂ) * Complex.I)
    let f' : ℝ → ℂ := fun u =>
      ((c1 : ℂ) + ((c0 + c1 * u : ℝ) : ℂ) * ((12 * h u : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((h u : ℂ) * Complex.I)
    let Ck : ℂ := (-2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I)⁻¹
    (∫ u in a..b, f u * eChar (-(k : ℝ) * u)) =
      (f b * eChar (-(k : ℝ) * b) - f a * eChar (-(k : ℝ) * a)) * Ck -
      Ck * (∫ u in a..b, f' u * eChar (-(k : ℝ) * u)) := by
  intro h f f' Ck
  have hden : (-2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I) ≠ 0 := by
    have hk_c : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi_c) hk_c) Complex.I_ne_zero
  have hh_deriv : ∀ u : ℝ, HasDerivAt h (12 * h u) u := fun u => by
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (12 * t)) (12 * Real.exp (12 * u)) u := by
      have h1 := ((hasDerivAt_id u).const_mul (12 : ℝ)).exp
      simpa [mul_comm] using h1
    convert hexp.const_mul (2 * Real.pi * β * L0) using 1
    dsimp only [h]; ring
  have hf_deriv : ∀ u : ℝ, HasDerivAt f (f' u) u := fun u => by
    have hw : HasDerivAt (fun t : ℝ => ((c0 + c1 * t : ℝ) : ℂ)) (c1 : ℂ) u := by
      have h1 : HasDerivAt (fun t : ℝ => c0 + c1 * t) c1 u := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id u).const_mul c1).const_add c0
      exact h1.ofReal_comp
    have hexp := hasDerivAt_exp_ofReal_mul_I (hh_deriv u)
    convert hw.mul hexp using 1
    dsimp only [f']; ring
  have he_deriv : ∀ u : ℝ, HasDerivAt (fun t : ℝ => Ck * eChar (-(k : ℝ) * t))
      (eChar (-(k : ℝ) * u)) u := fun u => by
    have hlin : HasDerivAt (fun t : ℝ => 2 * Real.pi * (-(k : ℝ) * t)) (-(2 * Real.pi * (k : ℝ))) u := by
      have h1 := (hasDerivAt_id u).const_mul (-(2 * Real.pi * (k : ℝ)))
      convert h1 using 1
      · ext t; dsimp; ring
      · ring
    have hexp := hasDerivAt_exp_ofReal_mul_I hlin
    have hmul := hexp.const_mul Ck
    convert hmul using 1
    unfold eChar; dsimp only [Ck]
    push_cast
    have h1 : (-2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I)⁻¹ *
        (-((2 : ℂ) * (Real.pi : ℂ) * (k : ℂ)) * Complex.I) = 1 := by
      field_simp [hden]
    symm
    rw [← mul_assoc, h1, one_mul]
    congr 1; push_cast; ring
  have hf'_cont : Continuous f' := by dsimp only [f', h]; fun_prop
  have he_cont : Continuous (fun u : ℝ => eChar (-(k : ℝ) * u)) := by unfold eChar; fun_prop
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun u _ => hf_deriv u) (fun u _ => he_deriv u)
    (hf'_cont.intervalIntegrable a b) (he_cont.intervalIntegrable a b)
  rw [hibp]
  have hpull : (∫ u in a..b, f' u * (Ck * eChar (-(k : ℝ) * u))) =
      Ck * (∫ u in a..b, f' u * eChar (-(k : ℝ) * u)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro u _; ring
  rw [hpull]; ring

/-- Second IBP bound for `∫_a^b f'(u) * eChar(-k u) du` on `[a, b]`. -/
lemma norm_integral_fderiv_eChar_le {a b c0 c1 L0 β Mφ : ℝ} {k : ℤ}
    (hab : a ≤ b) (hk : k ≠ 0) (hMφ : 0 ≤ Mφ)
    (hw : ∀ u ∈ Icc a b, |c0 + c1 * u| ≤ 1)
    (hh_le : ∀ u ∈ Icc a b, |12 * (2 * Real.pi * β * L0 * Real.exp (12 * u))| ≤ Mφ) :
    let h : ℝ → ℝ := fun u => 2 * Real.pi * β * L0 * Real.exp (12 * u)
    let f' : ℝ → ℂ := fun u =>
      ((c1 : ℂ) + ((c0 + c1 * u : ℝ) : ℂ) * ((12 * h u : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((h u : ℂ) * Complex.I)
    ‖∫ u in a..b, f' u * eChar (-(k : ℝ) * u)‖ ≤
      (2 * (|c1| + Mφ) + (b - a) * (2 * |c1| * Mφ + 12 * Mφ + Mφ ^ 2)) /
        (2 * Real.pi * |(k : ℝ)|) := by
  intro h f'
  let Ck : ℂ := (-2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I)⁻¹
  have hden : (-2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I) ≠ 0 := by
    have hk_c : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi_c) hk_c) Complex.I_ne_zero
  have hCk_norm : ‖Ck‖ = 1 / (2 * Real.pi * |(k : ℝ)|) := by
    dsimp only [Ck]
    rw [norm_inv, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
      norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      Complex.norm_intCast, one_div]
  have hh_deriv : ∀ u : ℝ, HasDerivAt h (12 * h u) u := fun u => by
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (12 * t)) (12 * Real.exp (12 * u)) u := by
      have h1 := ((hasDerivAt_id u).const_mul (12 : ℝ)).exp
      simpa [mul_comm] using h1
    convert hexp.const_mul (2 * Real.pi * β * L0) using 1
    dsimp only [h]; ring
  let f'' : ℝ → ℂ := fun u =>
    ((2 * (c1 : ℂ) * ((12 * h u : ℝ) : ℂ) * Complex.I) +
      ((c0 + c1 * u : ℝ) : ℂ) *
        (((12 * (12 * h u) : ℝ) : ℂ) * Complex.I - (((12 * h u : ℝ) : ℂ)) ^ 2)) *
      Complex.exp ((h u : ℂ) * Complex.I)
  have hf'_deriv : ∀ u : ℝ, HasDerivAt f' (f'' u) u := fun u => by
    have hp1 : HasDerivAt (fun t : ℝ => ((c0 + c1 * t : ℝ) : ℂ)) (c1 : ℂ) u := by
      have h1 : HasDerivAt (fun t : ℝ => c0 + c1 * t) c1 u := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id u).const_mul c1).const_add c0
      exact h1.ofReal_comp
    have hp2 : HasDerivAt (fun t : ℝ => ((12 * h t : ℝ) : ℂ)) ((12 * (12 * h u) : ℝ) : ℂ) u := by
      have h1 : HasDerivAt (fun t : ℝ => 12 * h t) (12 * (12 * h u)) u := (hh_deriv u).const_mul 12
      exact h1.ofReal_comp
    have hcoeff : HasDerivAt
        (fun t : ℝ => (c1 : ℂ) + ((c0 + c1 * t : ℝ) : ℂ) * ((12 * h t : ℝ) : ℂ) * Complex.I)
        (((c1 : ℂ) * ((12 * h u : ℝ) : ℂ) + ((c0 + c1 * u : ℝ) : ℂ) * ((12 * (12 * h u) : ℝ) : ℂ)) * Complex.I) u := by
      exact ((hp1.mul hp2).mul_const Complex.I).const_add (c1 : ℂ)
    have hexp := hasDerivAt_exp_ofReal_mul_I (hh_deriv u)
    convert hcoeff.mul hexp using 1
    dsimp only [f'']
    ring_nf
    rw [Complex.I_sq]
    ring
  have he_deriv : ∀ u : ℝ, HasDerivAt (fun t : ℝ => Ck * eChar (-(k : ℝ) * t))
      (eChar (-(k : ℝ) * u)) u := fun u => by
    have hlin : HasDerivAt (fun t : ℝ => 2 * Real.pi * (-(k : ℝ) * t)) (-(2 * Real.pi * (k : ℝ))) u := by
      have h1 := (hasDerivAt_id u).const_mul (-(2 * Real.pi * (k : ℝ)))
      convert h1 using 1
      · ext t; dsimp; ring
      · ring
    have hexp := hasDerivAt_exp_ofReal_mul_I hlin
    have hmul := hexp.const_mul Ck
    convert hmul using 1
    unfold eChar; dsimp only [Ck]
    push_cast
    have h1 : (-2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I)⁻¹ *
        (-((2 : ℂ) * (Real.pi : ℂ) * (k : ℂ)) * Complex.I) = 1 := by
      field_simp [hden]
    symm
    rw [← mul_assoc, h1, one_mul]
    congr 1; push_cast; ring
  have hf''_cont : Continuous f'' := by dsimp only [f'', h]; fun_prop
  have he_cont : Continuous (fun u : ℝ => eChar (-(k : ℝ) * u)) := by unfold eChar; fun_prop
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun u _ => hf'_deriv u) (fun u _ => he_deriv u)
    (hf''_cont.intervalIntegrable a b) (he_cont.intervalIntegrable a b)
  rw [hibp]
  have hf'_bound : ∀ u ∈ Icc a b, ‖f' u‖ ≤ |c1| + Mφ := by
    intro u hu
    dsimp only [f']
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    calc ‖(c1 : ℂ) + ((c0 + c1 * u : ℝ) : ℂ) * ((12 * h u : ℝ) : ℂ) * Complex.I‖
        ≤ ‖(c1 : ℂ)‖ + ‖((c0 + c1 * u : ℝ) : ℂ) * ((12 * h u : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |c1| + |c0 + c1 * u| * |12 * h u| := by
          rw [norm_mul, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ |c1| + 1 * Mφ := by
          gcongr
          · exact hw u hu
          · exact hh_le u hu
      _ = |c1| + Mφ := by rw [one_mul]
  have hf''_bound : ∀ u ∈ Icc a b, ‖f'' u‖ ≤ 2 * |c1| * Mφ + 12 * Mφ + Mφ ^ 2 := by
    intro u hu
    dsimp only [f'']
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have h12u : |12 * h u| ≤ Mφ := hh_le u hu
    have hwu : |c0 + c1 * u| ≤ 1 := hw u hu
    have ht1 : ‖2 * (c1 : ℂ) * ((12 * h u : ℝ) : ℂ) * Complex.I‖ ≤ 2 * |c1| * Mφ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      gcongr
    have ht2 : ‖((c0 + c1 * u : ℝ) : ℂ) *
        (((12 * (12 * h u) : ℝ) : ℂ) * Complex.I - (((12 * h u : ℝ) : ℂ)) ^ 2)‖ ≤
        12 * Mφ + Mφ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hinner : ‖((12 * (12 * h u) : ℝ) : ℂ) * Complex.I - (((12 * h u : ℝ) : ℂ)) ^ 2‖ ≤
          12 * Mφ + Mφ ^ 2 := by
        calc ‖((12 * (12 * h u) : ℝ) : ℂ) * Complex.I - (((12 * h u : ℝ) : ℂ)) ^ 2‖
            ≤ ‖((12 * (12 * h u) : ℝ) : ℂ) * Complex.I‖ + ‖(((12 * h u : ℝ) : ℂ)) ^ 2‖ := norm_sub_le _ _
          _ = |12 * (12 * h u)| + |12 * h u| ^ 2 := by
              rw [norm_mul, Complex.norm_I, mul_one, norm_pow, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs]
          _ = 12 * |12 * h u| + |12 * h u| ^ 2 := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
          _ ≤ 12 * Mφ + Mφ ^ 2 := by gcongr
      calc |c0 + c1 * u| * ‖((12 * (12 * h u) : ℝ) : ℂ) * Complex.I - (((12 * h u : ℝ) : ℂ)) ^ 2‖
          ≤ 1 * (12 * Mφ + Mφ ^ 2) := mul_le_mul hwu hinner (norm_nonneg _) (by norm_num)
        _ = 12 * Mφ + Mφ ^ 2 := one_mul _
    exact (norm_add_le _ _).trans (add_le_add ht1 ht2) |>.trans_eq (by ring)
  have hint_le : ‖∫ u in a..b, f'' u * (Ck * eChar (-(k : ℝ) * u))‖ ≤
      (b - a) * (2 * |c1| * Mφ + 12 * Mφ + Mφ ^ 2) * ‖Ck‖ := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (2 * |c1| * Mφ + 12 * Mφ + Mφ ^ 2) * ‖Ck‖)
      (a := a) (b := b) (f := fun u => f'' u * (Ck * eChar (-(k : ℝ) * u))) (fun u hu => by
        rw [Set.uIoc_of_le hab] at hu
        rw [norm_mul (f'' u), norm_mul Ck, eChar_norm, mul_one]
        exact mul_le_mul_of_nonneg_right (hf''_bound u ⟨hu.1.le, hu.2⟩) (norm_nonneg _))
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hle
    linarith
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Icc a b := ⟨hab, le_rfl⟩
  calc ‖f' b * (Ck * eChar (-(k : ℝ) * b)) - f' a * (Ck * eChar (-(k : ℝ) * a)) -
          ∫ u in a..b, f'' u * (Ck * eChar (-(k : ℝ) * u))‖
      ≤ ‖f' b * (Ck * eChar (-(k : ℝ) * b)) - f' a * (Ck * eChar (-(k : ℝ) * a))‖ +
          ‖∫ u in a..b, f'' u * (Ck * eChar (-(k : ℝ) * u))‖ := norm_sub_le _ _
    _ ≤ (‖f' b * (Ck * eChar (-(k : ℝ) * b))‖ + ‖f' a * (Ck * eChar (-(k : ℝ) * a))‖) +
          ‖∫ u in a..b, f'' u * (Ck * eChar (-(k : ℝ) * u))‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ ((|c1| + Mφ) * ‖Ck‖ + (|c1| + Mφ) * ‖Ck‖) +
          (b - a) * (2 * |c1| * Mφ + 12 * Mφ + Mφ ^ 2) * ‖Ck‖ := by
        have hb : ‖f' b * (Ck * eChar (-(k : ℝ) * b))‖ ≤ (|c1| + Mφ) * ‖Ck‖ := by
          rw [norm_mul (f' b), norm_mul Ck, eChar_norm, mul_one]
          exact mul_le_mul_of_nonneg_right (hf'_bound b hb_mem) (norm_nonneg _)
        have ha : ‖f' a * (Ck * eChar (-(k : ℝ) * a))‖ ≤ (|c1| + Mφ) * ‖Ck‖ := by
          rw [norm_mul (f' a), norm_mul Ck, eChar_norm, mul_one]
          exact mul_le_mul_of_nonneg_right (hf'_bound a ha_mem) (norm_nonneg _)
        linarith
    _ = (2 * (|c1| + Mφ) + (b - a) * (2 * |c1| * Mφ + 12 * Mφ + Mφ ^ 2)) /
          (2 * Real.pi * |(k : ℝ)|) := by
        rw [hCk_norm]; ring

/-- Tail decay bound (`1 / k^2`) for `trapFourierCoeff` for all `k ≠ 0`. -/
lemma trapFourierCoeff_tail_bound
    {u0 u1 δ L0 β Xr : ℝ} (hδ : 0 < δ) (h0 : 0 < u0 - δ) (hu01 : u0 ≤ u1) (h1 : u1 + δ < 1)
    (hXr : 0 < Xr) (hL0 : 0 < L0)
    (hupper : ∀ u ∈ Icc (u0 - δ) (u1 + δ), L0 * Real.exp (12 * u) ≤ 4 * Xr)
    (k : ℤ) (hk : k ≠ 0) :
    ‖trapFourierCoeff u0 u1 δ L0 β k‖ ≤
      (1 / δ + 20000 * (1 + Xr * |β|) ^ 2) / ((k : ℝ) ^ 2) := by
  have hk_pos : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  let h : ℝ → ℝ := fun u => 2 * Real.pi * β * L0 * Real.exp (12 * u)
  let Ck : ℂ := (-2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I)⁻¹
  have hCk_norm : ‖Ck‖ = 1 / (2 * Real.pi * |(k : ℝ)|) := by
    dsimp only [Ck]
    rw [norm_inv, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
      norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      Complex.norm_intCast, one_div]
  -- Rewrite the 3 pieces using `ibp_affine_eChar` so boundary terms cancel identically
  rw [trapFourierCoeff_eq_three_integrals hδ h0 hu01 h1 k]
  have hphase_split : ∀ u : ℝ,
      Complex.exp ((2 * Real.pi * (β * L0 * Real.exp (12 * u) - (k : ℝ) * u) : ℝ) * Complex.I) =
      Complex.exp ((h u : ℂ) * Complex.I) * eChar (-(k : ℝ) * u) := by
    intro u; unfold eChar; rw [← Complex.exp_add]; congr 1; dsimp only [h]; push_cast; ring
  have hl_eq : (∫ u in (u0 - δ)..u0, (((u - (u0 - δ)) / δ : ℝ) : ℂ) *
      Complex.exp ((2 * Real.pi * (β * L0 * Real.exp (12 * u) - (k : ℝ) * u) : ℝ) * Complex.I)) =
      ∫ u in (u0 - δ)..u0, (((( -(u0 - δ) / δ + (1 / δ) * u : ℝ) : ℂ) *
        Complex.exp ((h u : ℂ) * Complex.I)) * eChar (-(k : ℝ) * u)) := by
    apply intervalIntegral.integral_congr; intro u _; dsimp only; rw [hphase_split u, ← mul_assoc]; congr 3; ring
  have hm_eq : (∫ u in u0..u1,
      Complex.exp ((2 * Real.pi * (β * L0 * Real.exp (12 * u) - (k : ℝ) * u) : ℝ) * Complex.I)) =
      ∫ u in u0..u1, ((((1 + 0 * u : ℝ) : ℂ) *
        Complex.exp ((h u : ℂ) * Complex.I)) * eChar (-(k : ℝ) * u)) := by
    apply intervalIntegral.integral_congr; intro u _; dsimp only; rw [hphase_split u]; simp
  have hr_eq : (∫ u in u1..(u1 + δ), ((((u1 + δ) - u) / δ : ℝ) : ℂ) *
      Complex.exp ((2 * Real.pi * (β * L0 * Real.exp (12 * u) - (k : ℝ) * u) : ℝ) * Complex.I)) =
      ∫ u in u1..(u1 + δ), (((( (u1 + δ) / δ + (-(1 / δ)) * u : ℝ) : ℂ) *
        Complex.exp ((h u : ℂ) * Complex.I)) * eChar (-(k : ℝ) * u)) := by
    apply intervalIntegral.integral_congr; intro u _; dsimp only; rw [hphase_split u, ← mul_assoc]; congr 3; ring
  rw [hl_eq, hm_eq, hr_eq]
  have ibp1 := ibp_affine_eChar (a := u0 - δ) (b := u0) (c0 := -(u0 - δ) / δ) (c1 := 1 / δ) (L0 := L0) (β := β) hk
  have ibp2 := ibp_affine_eChar (a := u0) (b := u1) (c0 := 1) (c1 := 0) (L0 := L0) (β := β) hk
  have ibp3 := ibp_affine_eChar (a := u1) (b := u1 + δ) (c0 := (u1 + δ) / δ) (c1 := -(1 / δ)) (L0 := L0) (β := β) hk
  dsimp only at ibp1 ibp2 ibp3
  rw [ibp1, ibp2, ibp3]
  -- Boundary terms cancel identically
  have hcancel :
      ((((( -(u0 - δ) / δ + (1 / δ) * u0 : ℝ) : ℂ) * Complex.exp ((h u0 : ℂ) * Complex.I)) * eChar (-(k : ℝ) * u0) -
        ((( -(u0 - δ) / δ + (1 / δ) * (u0 - δ) : ℝ) : ℂ) * Complex.exp ((h (u0 - δ) : ℂ) * Complex.I)) * eChar (-(k : ℝ) * (u0 - δ))) * Ck) +
      (((((1 + 0 * u1 : ℝ) : ℂ) * Complex.exp ((h u1 : ℂ) * Complex.I)) * eChar (-(k : ℝ) * u1) -
        (((1 + 0 * u0 : ℝ) : ℂ) * Complex.exp ((h u0 : ℂ) * Complex.I)) * eChar (-(k : ℝ) * u0)) * Ck) +
      ((((( (u1 + δ) / δ + (-(1 / δ)) * (u1 + δ) : ℝ) : ℂ) * Complex.exp ((h (u1 + δ) : ℂ) * Complex.I)) * eChar (-(k : ℝ) * (u1 + δ)) -
        ((( (u1 + δ) / δ + (-(1 / δ)) * u1 : ℝ) : ℂ) * Complex.exp ((h u1 : ℂ) * Complex.I)) * eChar (-(k : ℝ) * u1)) * Ck) = 0 := by
    have e1 : -(u0 - δ) / δ + 1 / δ * u0 = 1 := by field_simp [hδ.ne']; ring
    have e2 : -(u0 - δ) / δ + 1 / δ * (u0 - δ) = 0 := by field_simp [hδ.ne']; ring
    have e3 : (u1 + δ) / δ + -(1 / δ) * (u1 + δ) = 0 := by field_simp [hδ.ne']; ring
    have e4 : (u1 + δ) / δ + -(1 / δ) * u1 = 1 := by field_simp [hδ.ne']; ring
    rw [e1, e2, e3, e4]; simp; ring
  have htotal : ∀ (A1 B1 A2 B2 A3 B3 : ℂ), A1 + A2 + A3 = 0 →
      (A1 - B1) + (A2 - B2) + (A3 - B3) = -(B1 + B2 + B3) := fun _ _ _ _ _ _ h => by linear_combination h
  rw [htotal _ _ _ _ _ _ hcancel, norm_neg]
  -- Apply 2nd IBP to each of the 3 pieces
  set Mφ : ℝ := 96 * Real.pi * Xr * |β|
  have hMφ_nn : 0 ≤ Mφ := by positivity
  have hh_le : ∀ u ∈ Icc (u0 - δ) (u1 + δ), |12 * h u| ≤ Mφ := by
    intro u hu
    dsimp only [h, Mφ]
    have hu_le := hupper u hu
    have hexp_pos : 0 < Real.exp (12 * u) := Real.exp_pos _
    have heq : |12 * (2 * Real.pi * β * L0 * Real.exp (12 * u))| =
        24 * Real.pi * |β| * (L0 * Real.exp (12 * u)) := by
      rw [show 12 * (2 * Real.pi * β * L0 * Real.exp (12 * u)) =
          24 * Real.pi * β * (L0 * Real.exp (12 * u)) by ring]
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 24 * Real.pi),
        abs_of_pos (mul_pos hL0 hexp_pos)]
    rw [heq]
    nlinarith [Real.pi_pos, abs_nonneg β]
  have hsub1 : Icc (u0 - δ) u0 ⊆ Icc (u0 - δ) (u1 + δ) := Icc_subset_Icc le_rfl (by linarith)
  have hsub2 : Icc u0 u1 ⊆ Icc (u0 - δ) (u1 + δ) := Icc_subset_Icc (by linarith) (by linarith)
  have hsub3 : Icc u1 (u1 + δ) ⊆ Icc (u0 - δ) (u1 + δ) := Icc_subset_Icc (by linarith) le_rfl
  have hb1 := norm_integral_fderiv_eChar_le (a := u0 - δ) (b := u0)
    (c0 := -(u0 - δ) / δ) (c1 := 1 / δ) (L0 := L0) (β := β) (Mφ := Mφ)
    (by linarith) hk hMφ_nn (fun u hu => by
      have heq : -(u0 - δ) / δ + 1 / δ * u = (u - (u0 - δ)) / δ := by ring
      rw [heq, abs_of_nonneg (div_nonneg (by linarith [hu.1]) hδ.le), div_le_iff₀ hδ]; linarith [hu.2])
    (fun u hu => hh_le u (hsub1 hu))
  have hb2 := norm_integral_fderiv_eChar_le (a := u0) (b := u1)
    (c0 := 1) (c1 := 0) (L0 := L0) (β := β) (Mφ := Mφ)
    hu01 hk hMφ_nn (fun _ _ => by norm_num) (fun u hu => hh_le u (hsub2 hu))
  have hb3 := norm_integral_fderiv_eChar_le (a := u1) (b := u1 + δ)
    (c0 := (u1 + δ) / δ) (c1 := -(1 / δ)) (L0 := L0) (β := β) (Mφ := Mφ)
    (by linarith) hk hMφ_nn (fun u hu => by
      have heq : (u1 + δ) / δ + -(1 / δ) * u = ((u1 + δ) - u) / δ := by ring
      rw [heq, abs_of_nonneg (div_nonneg (by linarith [hu.2]) hδ.le), div_le_iff₀ hδ]; linarith [hu.1])
    (fun u hu => hh_le u (hsub3 hu))
  dsimp only at hb1 hb2 hb3
  have hlen_le : u1 - u0 ≤ 1 := by linarith
  have hδ_le : δ ≤ 1 := by linarith
  have h1_simp : 2 * (|1 / δ| + Mφ) + (u0 - (u0 - δ)) * (2 * |1 / δ| * Mφ + 12 * Mφ + Mφ ^ 2) ≤
      2 / δ + 16 * Mφ + Mφ ^ 2 := by
    rw [abs_of_pos (one_div_pos.mpr hδ)]
    have hmul : (u0 - (u0 - δ)) * (2 * (1 / δ) * Mφ + 12 * Mφ + Mφ ^ 2) =
        2 * Mφ + δ * (12 * Mφ + Mφ ^ 2) := by field_simp [hδ.ne']; ring
    have hmul_le : δ * (12 * Mφ + Mφ ^ 2) ≤ 1 * (12 * Mφ + Mφ ^ 2) :=
      mul_le_mul_of_nonneg_right hδ_le (by positivity)
    have h2d : 2 * (1 / δ) = 2 / δ := by ring
    rw [hmul]; linarith
  have h2_simp : 2 * (|(0 : ℝ)| + Mφ) + (u1 - u0) * (2 * |(0 : ℝ)| * Mφ + 12 * Mφ + Mφ ^ 2) ≤
      14 * Mφ + Mφ ^ 2 := by
    simp only [abs_zero, zero_add, mul_zero, zero_mul]
    have hmul_le : (u1 - u0) * (12 * Mφ + Mφ ^ 2) ≤ 1 * (12 * Mφ + Mφ ^ 2) :=
      mul_le_mul_of_nonneg_right hlen_le (by positivity)
    linarith
  have h3_simp : 2 * (|-(1 / δ)| + Mφ) + (u1 + δ - u1) * (2 * |-(1 / δ)| * Mφ + 12 * Mφ + Mφ ^ 2) ≤
      2 / δ + 16 * Mφ + Mφ ^ 2 := by
    rw [abs_neg, abs_of_pos (one_div_pos.mpr hδ)]
    have hmul : (u1 + δ - u1) * (2 * (1 / δ) * Mφ + 12 * Mφ + Mφ ^ 2) =
        2 * Mφ + δ * (12 * Mφ + Mφ ^ 2) := by field_simp [hδ.ne']; ring
    have hmul_le : δ * (12 * Mφ + Mφ ^ 2) ≤ 1 * (12 * Mφ + Mφ ^ 2) :=
      mul_le_mul_of_nonneg_right hδ_le (by positivity)
    have h2d : 2 * (1 / δ) = 2 / δ := by ring
    rw [hmul]; linarith
  have hden_pos : 0 < 2 * Real.pi * |(k : ℝ)| := by positivity
  have hb1' := hb1.trans (div_le_div_of_nonneg_right h1_simp hden_pos.le)
  have hb2' := hb2.trans (div_le_div_of_nonneg_right h2_simp hden_pos.le)
  have hb3' := hb3.trans (div_le_div_of_nonneg_right h3_simp hden_pos.le)
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  rw [norm_mul, norm_mul, norm_mul]
  have hCk0 : 0 ≤ ‖Ck‖ := norm_nonneg _
  have hbound3 := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hb1' hCk0)
    (mul_le_mul_of_nonneg_left hb2' hCk0)) (mul_le_mul_of_nonneg_left hb3' hCk0)
  refine hbound3.trans ?_
  have hstep : ‖Ck‖ * ((2 / δ + 16 * Mφ + Mφ ^ 2) / (2 * Real.pi * |(k : ℝ)|)) +
      ‖Ck‖ * ((14 * Mφ + Mφ ^ 2) / (2 * Real.pi * |(k : ℝ)|)) +
      ‖Ck‖ * ((2 / δ + 16 * Mφ + Mφ ^ 2) / (2 * Real.pi * |(k : ℝ)|)) =
      (4 / δ + 46 * Mφ + 3 * Mφ ^ 2) / (4 * Real.pi ^ 2 * ((k : ℝ) ^ 2)) := by
    rw [hCk_norm, ← sq_abs (k : ℝ)]; ring
  rw [hstep]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < (4 : ℝ) := Real.pi_lt_four
  have hMφ_le : Mφ ≤ 384 * (Xr * |β|) := by
    dsimp [Mφ]; have hxt : 0 ≤ Xr * |β| := by positivity
    nlinarith only [hpi4, hxt]
  have hMφ_sq : Mφ ^ 2 ≤ (384 * (Xr * |β|)) ^ 2 := by
    nlinarith only [hMφ_nn, hMφ_le]
  have hnum : 4 / δ + 46 * Mφ + 3 * Mφ ^ 2 ≤
      4 * Real.pi ^ 2 * (1 / δ + 20000 * (1 + Xr * |β|) ^ 2) := by
    have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith only [hpi3]
    have h1 : 4 / δ ≤ 4 * Real.pi ^ 2 * (1 / δ) := by
      have hd_pos : 0 < 1 / δ := one_div_pos.mpr hδ
      have h4d : 4 / δ = 4 * (1 / δ) := by ring
      nlinarith only [hpi2, hd_pos, h4d]
    have h2 : 46 * Mφ + 3 * Mφ ^ 2 ≤ 4 * Real.pi ^ 2 * (20000 * (1 + Xr * |β|) ^ 2) := by
      have ht : 0 ≤ Xr * |β| := by positivity
      nlinarith only [hMφ_le, hMφ_sq, hpi2, ht]
    linarith only [h1, h2]
  have hk2_nn : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
  nlinarith only [hnum, hk2_nn]

/-- Pointwise Fourier series inversion for `trapFunc` on `u ∈ [0, 1)`. -/
lemma trapFunc_hasSum_fourier
    {u0 u1 δ L0 β Xr : ℝ} (hδ : 0 < δ) (h0 : 0 < u0 - δ) (hu01 : u0 ≤ u1) (h1 : u1 + δ < 1)
    (hXr : 0 < Xr) (hL0 : 0 < L0)
    (hupper : ∀ u ∈ Icc (u0 - δ) (u1 + δ), L0 * Real.exp (12 * u) ≤ 4 * Xr)
    {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    HasSum (fun k : ℤ => trapFourierCoeff u0 u1 δ L0 β k * eChar ((k : ℝ) * u))
      (trapFunc u0 u1 δ L0 β u) := by
  have : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  have hcont_g : Continuous (trapFunc u0 u1 δ L0 β) := by
    unfold trapFunc eChar
    exact (Complex.continuous_ofReal.comp (trapWeight_continuous u0 u1 δ)).mul
      (Complex.continuous_exp.comp (by fun_prop))
  have hg0 : trapFunc u0 u1 δ L0 β 0 = 0 := by
    unfold trapFunc; rw [trapWeight_eq_zero_of_le hδ (by linarith), Complex.ofReal_zero, zero_mul]
  have hg1 : trapFunc u0 u1 δ L0 β 1 = 0 := by
    unfold trapFunc; rw [trapWeight_eq_zero_of_ge hδ (by linarith), Complex.ofReal_zero, zero_mul]
  let F : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIco 1 0 (trapFunc u0 u1 δ L0 β),
      AddCircle.liftIco_zero_continuous (by rw [hg0, hg1]) hcont_g.continuousOn⟩
  have hcoeff : ∀ k : ℤ, fourierCoeff F k = trapFourierCoeff u0 u1 δ L0 β k := by
    intro k
    change fourierCoeff (AddCircle.liftIco (1 : ℝ) 0 (trapFunc u0 u1 δ L0 β)) k = _
    rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral]
    simp only [sub_zero, zero_add, div_one, one_smul]
    unfold trapFourierCoeff
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [smul_eq_mul, mul_comm, fourier_coe_apply]
    unfold eChar
    congr 2; push_cast; ring
  have hsummable : Summable (fourierCoeff F) := by
    refine Summable.of_norm ?_
    set Ctail : ℝ := 1 / δ + 20000 * (1 + Xr * |β|) ^ 2
    have hCtail_nn : 0 ≤ Ctail := by positivity
    have htail_sum := (tsum_inv_sq_tail_int (K := 1) (C := Ctail) le_rfl hCtail_nn).1
    have hdom : Summable (fun k : ℤ =>
        (if k ∈ Finset.Icc (-(1 : ℤ)) 1 then ‖fourierCoeff F k‖ else 0) +
        (if k ∈ Finset.Icc (-(1 : ℤ)) 1 then 0 else Ctail / ((k : ℝ) ^ 2))) := by
      refine Summable.add ?_ htail_sum
      exact summable_of_ne_finset_zero (s := Finset.Icc (-(1 : ℤ)) 1) (fun k hk => if_neg hk)
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) hdom
    by_cases hk : k ∈ Finset.Icc (-(1 : ℤ)) 1
    · simp only [hk, ite_true, add_zero]; exact le_rfl
    · simp only [hk, ite_false, zero_add]
      have hne : k ≠ 0 := by
        intro h0'; exact hk (by rw [h0']; exact Finset.mem_Icc.mpr (by omega))
      rw [hcoeff k]
      exact trapFourierCoeff_tail_bound hδ h0 hu01 h1 hXr hL0 hupper k hne
  have hpt := has_pointwise_sum_fourier_series_of_summable hsummable (u : AddCircle (1 : ℝ))
  have hFu : F (u : AddCircle (1 : ℝ)) = trapFunc u0 u1 δ L0 β u := by
    change AddCircle.liftIco (1 : ℝ) 0 (trapFunc u0 u1 δ L0 β) (u : AddCircle (1 : ℝ)) = _
    exact AddCircle.liftIco_zero_coe_apply hu
  rw [hFu] at hpt
  convert hpt using 1
  ext k
  rw [hcoeff k, smul_eq_mul, fourier_coe_apply]
  unfold eChar
  congr 2; push_cast; ring

/-- Master Fourier Decoupling Theorem for a dyadic box `Ioc Lprod (2^10 * Lprod)` intersected
    with `Ioc X X'`. Outputs explicit coefficients `c_k` (`k ∈ Icc (-Kcut) Kcut`, `Kcut = 100000 * X^3`)
    such that:
    1. `∀ n ∈ Ioc Lprod (2^10 * Lprod)`,
       `‖(if X < n ∧ n ≤ X' then eChar (n * β) else 0) - ∑ k ∈ Icc (-Kcut) Kcut, c k * (n : ℂ)^(-(2π * (-k/12) * I))‖ ≤ 4 / X`
    2. `∀ k : ℤ, ‖c k‖ ≤ 3 / √(1 + X * |β|)`
    3. `∀ k : ℤ, 96 * (X * |β| + 1) ≤ |k| → ‖c k‖ ≤ 6 / |k|`. -/
theorem fourier_decouple_box
    {X X' Lprod : ℕ} {β : ℝ}
    (hX : 16 ≤ X) (hXX' : X < X') (hX'2 : X' ≤ 2 * X) (hLprod : 1 ≤ Lprod)
    (hnonempty : max Lprod X < min (2 ^ 10 * Lprod) X')
    (hβ : |β| ≤ 1) :
    let Kcut : ℕ := 100000 * X ^ 3
    ∃ c : ℤ → ℂ,
      (∀ n ∈ Finset.Ioc Lprod (2 ^ 10 * Lprod),
        ‖(if X < n ∧ n ≤ X' then eChar ((n : ℝ) * β) else 0) -
          ∑ k ∈ Finset.Icc (-(Kcut : ℤ)) (Kcut : ℤ),
            c k * ((n : ℂ) ^ (-(((2 * Real.pi * (-(k : ℝ) / 12) : ℝ) : ℂ) * Complex.I)))‖ ≤
          4 / (X : ℝ)) ∧
      (∀ k : ℤ, ‖c k‖ ≤ 3 / Real.sqrt (1 + (X : ℝ) * |β|)) ∧
      (∀ k : ℤ, 96 * ((X : ℝ) * |β| + 1) ≤ |(k : ℝ)| → ‖c k‖ ≤ 6 / |(k : ℝ)|) := by
  intro Kcut
  set A : ℕ := max Lprod X
  set B : ℕ := min (2 ^ 10 * Lprod) X'
  have hAB : A < B := hnonempty
  have hA_ge_L : Lprod ≤ A := le_max_left _ _
  have hA_ge_X : X ≤ A := le_max_right _ _
  have hB_le_2L : B ≤ 2 ^ 10 * Lprod := min_le_left _ _
  have hB_le_X' : B ≤ X' := min_le_right _ _
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hLprod_pos : (0 : ℝ) < (Lprod : ℝ) := by exact_mod_cast (by omega : 0 < Lprod)
  set L0 : ℝ := (Lprod : ℝ) / 2
  have hL0_pos : 0 < L0 := by positivity
  set u0 : ℝ := Real.log (((A + 1 : ℕ) : ℝ) / L0) / 12
  set u1 : ℝ := Real.log ((B : ℝ) / L0) / 12
  set δ : ℝ := 1 / (48 * (X : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 768 := by
    dsimp [δ]; rw [one_div_le_one_div (by positivity) (by norm_num)]
    have : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  -- Geometry of [u0 - δ, u1 + δ] ⊂ (0, 1)
  have hu0_gt : 0.05 < u0 := by
    have hratio : (2 : ℝ) < ((A + 1 : ℕ) : ℝ) / L0 := by
      dsimp [L0]
      rw [lt_div_iff₀ (by positivity)]
      have : Lprod < A + 1 := by omega
      have : (Lprod : ℝ) < ((A + 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hlog2 := Real.log_two_gt_d9
    have hlog_gt : Real.log 2 < Real.log (((A + 1 : ℕ) : ℝ) / L0) :=
      Real.log_lt_log (by norm_num) hratio
    dsimp [u0]; linarith
  have hu01 : u0 ≤ u1 := by
    dsimp [u0, u1]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Real.log_le_log (by positivity)
    apply div_le_div_of_nonneg_right _ hL0_pos.le
    exact_mod_cast (by omega : A + 1 ≤ B)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hu1_lt : u1 < 0.65 := by
    have hratio : (B : ℝ) / L0 ≤ (2 : ℝ) ^ (11 : ℕ) := by
      dsimp [L0]
      rw [div_le_iff₀ (by positivity)]
      have hB_r : (B : ℝ) ≤ (2 ^ 10 : ℝ) * (Lprod : ℝ) := by exact_mod_cast hB_le_2L
      linarith
    have hlog2 := Real.log_two_lt_d9
    have hlog_le : Real.log ((B : ℝ) / L0) ≤ 11 * Real.log 2 := by
      have h1 := Real.log_le_log (div_pos hB_pos hL0_pos) hratio
      rwa [Real.log_pow] at h1
    dsimp [u1]; linarith
  have h0 : 0 < u0 - δ := by linarith
  have h1 : u1 + δ < 1 := by linarith
  -- Range bounds for L0 * exp(12 * u) on [u0 - δ, u1 + δ]
  have h12δ : 12 * δ ≤ 1 / 64 := by linarith
  have hexp_12δ : Real.exp (12 * δ) ≤ 2 := by
    have h1 := Real.add_one_le_exp (-(12 * δ))
    have hinv : Real.exp (-(12 * δ)) = (Real.exp (12 * δ))⁻¹ := Real.exp_neg _
    rw [hinv] at h1
    have hpos : 0 < Real.exp (12 * δ) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    nlinarith
  have hupper : ∀ u ∈ Icc (u0 - δ) (u1 + δ), L0 * Real.exp (12 * u) ≤ 4 * (X : ℝ) := by
    intro u hu
    have h1 : Real.exp (12 * u) ≤ Real.exp (12 * (u1 + δ)) :=
      Real.exp_le_exp.mpr (by linarith [hu.2])
    have h2 : L0 * Real.exp (12 * (u1 + δ)) = (B : ℝ) * Real.exp (12 * δ) := by
      rw [show 12 * (u1 + δ) = 12 * u1 + 12 * δ by ring, Real.exp_add, ← mul_assoc]
      congr 1
      dsimp [u1]
      rw [show 12 * (Real.log ((B : ℝ) / L0) / 12) = Real.log ((B : ℝ) / L0) by ring,
        Real.exp_log (div_pos hB_pos hL0_pos), mul_div_cancel₀ _ hL0_pos.ne']
    have hB_le : (B : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (hB_le_X'.trans hX'2)
    calc L0 * Real.exp (12 * u)
        ≤ L0 * Real.exp (12 * (u1 + δ)) := mul_le_mul_of_nonneg_left h1 hL0_pos.le
      _ = (B : ℝ) * Real.exp (12 * δ) := h2
      _ ≤ (2 * (X : ℝ)) * 2 := mul_le_mul hB_le hexp_12δ (Real.exp_pos _).le (by positivity)
      _ = 4 * (X : ℝ) := by ring
  have hlower : ∀ u ∈ Icc u0 u1, (X : ℝ) / 2 ≤ L0 * Real.exp (12 * u) := by
    intro u hu
    have h1 : Real.exp (12 * u0) ≤ Real.exp (12 * u) := Real.exp_le_exp.mpr (by linarith [hu.1])
    have h2 : L0 * Real.exp (12 * u0) = ((A + 1 : ℕ) : ℝ) := by
      dsimp [u0]
      rw [show 12 * (Real.log (((A + 1 : ℕ) : ℝ) / L0) / 12) = Real.log (((A + 1 : ℕ) : ℝ) / L0) by ring,
        Real.exp_log (by positivity), mul_div_cancel₀ _ hL0_pos.ne']
    have hA_ge : (X : ℝ) ≤ ((A + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : X ≤ A + 1)
    calc (X : ℝ) / 2 ≤ (X : ℝ) := by linarith
      _ ≤ ((A + 1 : ℕ) : ℝ) := hA_ge
      _ = L0 * Real.exp (12 * u0) := h2.symm
      _ ≤ L0 * Real.exp (12 * u) := mul_le_mul_of_nonneg_left h1 hL0_pos.le
  -- Define shifted Fourier coefficients c k = gHat k * eChar (-k * log L0 / 12)
  let c : ℤ → ℂ := fun k =>
    trapFourierCoeff u0 u1 δ L0 β k * eChar (-(k : ℝ) * Real.log L0 / 12)
  have hc_norm : ∀ k : ℤ, ‖c k‖ = ‖trapFourierCoeff u0 u1 δ L0 β k‖ := fun k => by
    dsimp only [c]; rw [norm_mul, eChar_norm, mul_one]
  refine ⟨c, ?_, ?_, ?_⟩
  · -- Part 1: Pointwise approximation on Ioc Lprod (2^10 * Lprod)
    intro n hn
    have hn' := Finset.mem_Ioc.mp hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    set un : ℝ := Real.log ((n : ℝ) / L0) / 12
    have hun_mem : un ∈ Ico (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · have hgt : (1 : ℝ) ≤ (n : ℝ) / L0 := by
          dsimp [L0]; rw [le_div_iff₀ (by positivity)]
          have : (Lprod : ℝ) < (n : ℝ) := by exact_mod_cast hn'.1
          linarith
        dsimp [un]; exact div_nonneg (Real.log_nonneg hgt) (by norm_num)
      · have hle : (n : ℝ) / L0 ≤ (2 : ℝ) ^ (11 : ℕ) := by
          dsimp [L0]; rw [div_le_iff₀ (by positivity)]
          have : (n : ℝ) ≤ (2 ^ 10 : ℝ) * (Lprod : ℝ) := by exact_mod_cast hn'.2
          linarith
        have hlog2 := Real.log_two_lt_d9
        have hlog_le : Real.log ((n : ℝ) / L0) ≤ 11 * Real.log 2 := by
          have := Real.log_le_log (by positivity) hle
          rwa [Real.log_pow] at this
        dsimp [un]; linarith
    -- Exact indicator property: trapFunc at un equals indicator * eChar(n * β)
    have hlog_step : ∀ m : ℕ, 1 ≤ m → (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
        Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
      intro m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have h1 := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at h1
      rw [Real.log_div hm1_pos.ne' hm_pos.ne']
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
      have hdiff : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
        rw [hcast]; field_simp [hm1_pos.ne']; ring
      linarith
    have htrap_ind : trapFunc u0 u1 δ L0 β un = if X < n ∧ n ≤ X' then eChar ((n : ℝ) * β) else 0 := by
      have hexp_un : L0 * Real.exp (12 * un) = (n : ℝ) := by
        dsimp [un]
        rw [show 12 * (Real.log ((n : ℝ) / L0) / 12) = Real.log ((n : ℝ) / L0) by ring,
          Real.exp_log (by positivity), mul_div_cancel₀ _ hL0_pos.ne']
      unfold trapFunc
      rw [mul_assoc, hexp_un, mul_comm β (n : ℝ)]
      have hiff : (X < n ∧ n ≤ X') ↔ (A + 1 ≤ n ∧ n ≤ B) := by omega
      by_cases hcond : X < n ∧ n ≤ X'
      · rw [if_pos hcond]
        have hcond' := hiff.mp hcond
        have hlo : u0 ≤ un := by
          dsimp [u0, un]
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast hcond'.1) hL0_pos.le)
        have hhi : un ≤ u1 := by
          dsimp [u1, un]
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast hcond'.2) hL0_pos.le)
        rw [trapWeight_eq_one_of_mem_Icc hδ_pos hlo hhi, Complex.ofReal_one, one_mul]
      · rw [if_neg hcond]
        have hnot : n ≤ A ∨ B + 1 ≤ n := by omega
        rcases hnot with hleA | hgeB
        · have hun_le : un ≤ u0 - δ := by
            have hA1 : 1 ≤ A := by omega
            have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA1
            have hstep := hlog_step A hA1
            have hA1_le : ((A + 1 : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (by omega : A + 1 ≤ 2 * X)
            have hdiff : u0 - Real.log ((A : ℝ) / L0) / 12 ≥ δ := by
              dsimp [u0, δ]
              have hsub : Real.log (((A + 1 : ℕ) : ℝ) / L0) - Real.log ((A : ℝ) / L0) =
                  Real.log (((A + 1 : ℕ) : ℝ) / (A : ℝ)) := by
                rw [Real.log_div (by positivity) hL0_pos.ne', Real.log_div hA_pos.ne' hL0_pos.ne',
                  Real.log_div (by positivity) hA_pos.ne']; ring
              have h1 : (1 : ℝ) / (2 * (X : ℝ)) ≤ 1 / ((A + 1 : ℕ) : ℝ) :=
                one_div_le_one_div_of_le (by positivity) hA1_le
              have : 1 / (48 * (X : ℝ)) ≤ (1 / (2 * (X : ℝ))) / 12 := by
                field_simp [hX_pos.ne']; norm_num
              linarith
            have hle_uA : un ≤ Real.log ((A : ℝ) / L0) / 12 := by
              dsimp [un]
              apply div_le_div_of_nonneg_right _ (by norm_num)
              exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast hleA) hL0_pos.le)
            linarith
          rw [trapWeight_eq_zero_of_le hδ_pos hun_le, Complex.ofReal_zero, zero_mul]
        · have hun_ge : u1 + δ ≤ un := by
            have hB1 : 1 ≤ B := by omega
            have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB1
            have hstep := hlog_step B hB1
            have hB1_le : ((B + 1 : ℕ) : ℝ) ≤ 3 * (X : ℝ) := by exact_mod_cast (by omega : B + 1 ≤ 3 * X)
            have hdiff : Real.log (((B + 1 : ℕ) : ℝ) / L0) / 12 - u1 ≥ δ := by
              dsimp [u1, δ]
              have hsub : Real.log (((B + 1 : ℕ) : ℝ) / L0) - Real.log ((B : ℝ) / L0) =
                  Real.log (((B + 1 : ℕ) : ℝ) / (B : ℝ)) := by
                rw [Real.log_div (by positivity) hL0_pos.ne', Real.log_div hB_pos.ne' hL0_pos.ne',
                  Real.log_div (by positivity) hB_pos.ne']; ring
              have h1 : (1 : ℝ) / (3 * (X : ℝ)) ≤ 1 / ((B + 1 : ℕ) : ℝ) :=
                one_div_le_one_div_of_le (by positivity) hB1_le
              have : 1 / (48 * (X : ℝ)) ≤ (1 / (3 * (X : ℝ))) / 12 := by
                field_simp [hX_pos.ne']; norm_num
              linarith
            have hge_uB : Real.log (((B + 1 : ℕ) : ℝ) / L0) / 12 ≤ un := by
              dsimp [un]
              apply div_le_div_of_nonneg_right _ (by norm_num)
              exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast hgeB) hL0_pos.le)
            linarith
          rw [trapWeight_eq_zero_of_ge hδ_pos hun_ge, Complex.ofReal_zero, zero_mul]
    -- Match Fourier mode with Dirichlet power n^(-i * 2π * (-k/12))
    have hmode : ∀ k : ℤ, trapFourierCoeff u0 u1 δ L0 β k * eChar ((k : ℝ) * un) =
        c k * ((n : ℂ) ^ (-(((2 * Real.pi * (-(k : ℝ) / 12) : ℝ) : ℂ) * Complex.I))) := by
      intro k
      dsimp only [c, un]
      rw [mul_assoc]
      congr 1
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega : n ≠ 0))]
      have hlog_n : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
      rw [hlog_n]
      unfold eChar
      rw [← Complex.exp_add, Real.log_div hn_pos.ne' hL0_pos.ne']
      congr 1; push_cast; ring
    -- Apply Fourier inversion and bound the tail beyond Kcut
    have hhasSum := trapFunc_hasSum_fourier (β := β) hδ_pos h0 hu01 h1 hX_pos hL0_pos hupper hun_mem
    set S : Finset ℤ := Finset.Icc (-(Kcut : ℤ)) (Kcut : ℤ)
    set Ctail : ℝ := 1 / δ + 20000 * (1 + (X : ℝ) * |β|) ^ 2
    have hCtail_nn : 0 ≤ Ctail := by positivity
    have hKcut_ge1 : 1 ≤ Kcut := by
      dsimp [Kcut]; have h1 : 1 ≤ X ^ 3 := Nat.one_le_pow 3 X (by omega); omega
    have htail_int := tsum_inv_sq_tail_int (K := Kcut) (C := Ctail) hKcut_ge1 hCtail_nn
    let term : ℤ → ℂ := fun k => trapFourierCoeff u0 u1 δ L0 β k * eChar ((k : ℝ) * un)
    have hterm_norm : ∀ k : ℤ, k ∉ S → ‖term k‖ ≤ Ctail / ((k : ℝ) ^ 2) := by
      intro k hk
      dsimp only [term]
      rw [norm_mul, eChar_norm, mul_one]
      have hne : k ≠ 0 := by
        intro h0'; exact hk (by rw [h0']; exact Finset.mem_Icc.mpr (by omega))
      exact trapFourierCoeff_tail_bound hδ_pos h0 hu01 h1 hX_pos hL0_pos hupper k hne
    have htail_summable : Summable (fun k : ℤ => if k ∈ S then (0 : ℂ) else term k) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) htail_int.1
      split_ifs with hk
      · simp
      · exact hterm_norm k hk
    have hhead_summable : Summable (fun k : ℤ => if k ∈ S then term k else 0) :=
      summable_of_ne_finset_zero (s := S) (fun k hk => if_neg hk)
    have htsum_eq : trapFunc u0 u1 δ L0 β un =
        (∑ k ∈ S, term k) + (∑' k : ℤ, if k ∈ S then (0 : ℂ) else term k) := by
      rw [← hhasSum.tsum_eq]
      change (∑' k : ℤ, term k) = _
      have hdecomp : term = fun k => (if k ∈ S then term k else 0) + (if k ∈ S then 0 else term k) := by
        ext k; split_ifs <;> simp
      conv_lhs => rw [hdecomp]
      rw [hhead_summable.tsum_add htail_summable]
      congr 1
      rw [tsum_eq_sum (s := S) (fun k hk => if_neg hk)]
      exact Finset.sum_congr rfl (fun k hk => if_pos hk)
    rw [← htrap_ind]
    have hsum_eq : ∑ k ∈ S, c k * ((n : ℂ) ^ (-(((2 * Real.pi * (-(k : ℝ) / 12) : ℝ) : ℂ) * Complex.I))) =
        ∑ k ∈ S, term k := Finset.sum_congr rfl (fun k _ => (hmode k).symm)
    rw [hsum_eq, htsum_eq, add_sub_cancel_left]
    calc ‖∑' k : ℤ, if k ∈ S then (0 : ℂ) else term k‖
        ≤ ∑' k : ℤ, ‖if k ∈ S then (0 : ℂ) else term k‖ := norm_tsum_le_tsum_norm htail_summable.norm
      _ ≤ ∑' k : ℤ, (if k ∈ S then (0 : ℝ) else Ctail / ((k : ℝ) ^ 2)) := by
          refine Summable.tsum_le_tsum (fun k => ?_) htail_summable.norm htail_int.1
          split_ifs with hk
          · simp
          · exact hterm_norm k hk
      _ ≤ 2 * Ctail / (Kcut : ℝ) := htail_int.2
      _ ≤ 4 / (X : ℝ) := by
          have hKcut_r : (Kcut : ℝ) = 100000 * (X : ℝ) ^ 3 := by dsimp [Kcut]; push_cast; ring
          rw [hKcut_r, div_le_div_iff₀ (by positivity) hX_pos]
          have hX16 : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
          have hC_le : Ctail ≤ 90000 * (X : ℝ) ^ 2 := by
            dsimp [Ctail, δ]
            have h1 : 1 / (1 / (48 * (X : ℝ))) = 48 * (X : ℝ) := by field_simp [hX_pos.ne']
            rw [h1]
            have h2 : 1 + (X : ℝ) * |β| ≤ 2 * (X : ℝ) := by nlinarith
            have h3 : (1 + (X : ℝ) * |β|) ^ 2 ≤ (2 * (X : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
            nlinarith
          nlinarith
  · -- Part 2: Universal / Region 1 bound
    intro k
    rw [hc_norm k]
    have hb := trapFourierCoeff_region1_bound (β := β) hδ_pos h0 hu01 h1 hX_pos hL0_pos hlower k
    refine hb.trans ?_
    have hsq_le : Real.sqrt (1 + (X : ℝ) * |β|) ≤ 2 * (X : ℝ) := by
      have hX16 : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      have h1 : 1 + (X : ℝ) * |β| ≤ (2 * (X : ℝ)) ^ 2 := by nlinarith
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    have hsq_pos : 0 < Real.sqrt (1 + (X : ℝ) * |β|) := Real.sqrt_pos.mpr (by positivity)
    have h2δ : 2 * δ ≤ 1 / Real.sqrt (1 + (X : ℝ) * |β|) := by
      dsimp [δ]
      rw [show 2 * (1 / (48 * (X : ℝ))) = 1 / (24 * (X : ℝ)) by ring]
      exact one_div_le_one_div_of_le hsq_pos (by linarith)
    have h3 : 1 / Real.sqrt (1 + (X : ℝ) * |β|) + 2 / Real.sqrt (1 + (X : ℝ) * |β|) =
        3 / Real.sqrt (1 + (X : ℝ) * |β|) := by ring
    linarith
  · -- Part 3: Region 2 bound
    intro k hk
    rw [hc_norm k]
    exact trapFourierCoeff_region2_bound hδ_pos h0 hu01 h1 hX_pos hL0_pos hupper k hk

end KumchevPart4

namespace KumchevPart5

open Finset Real Complex
open scoped BigOperators

/-! ### Section 1: Arithmetic bounds, discrete Hölder, and algebraic helper -/

/-- Additive character `e(x) = exp(2 * pi * i * x)`. -/
noncomputable def eChar (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

lemma eChar_norm (x : ℝ) : ‖eChar x‖ = 1 := by
  unfold eChar; exact Complex.norm_exp_ofReal_mul_I _

/-- `e + 1 ≤ 2 ^ e` for all `e : ℕ`. -/
lemma nat_succ_le_two_pow (e : ℕ) : e + 1 ≤ 2 ^ e := by
  induction e with
  | zero => norm_num
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    calc k + 1 + 1 ≤ 2 ^ k + 1 := by omega
      _ ≤ 2 ^ k + 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by ring

/-- `(∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y` for nonnegative real factors. -/
lemma finset_prod_rpow {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) (y : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Divisor function bound: `∀ δ > 0, ∃ C > 0, ∀ n ≥ 1, (n.divisors.card : ℝ) ≤ C * n ^ δ`. -/
theorem divisor_card_le_rpow (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ := by
  set P0 : ℕ := ⌈(2 : ℝ) ^ (1 / δ)⌉₊ + 1
  set B : ℝ := 1 + 1 / (δ * Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB_ge1 : 1 ≤ B := by
    dsimp [B]
    have hpos : 0 < 1 / (δ * Real.log 2) := by positivity
    linarith
  have hB_pos : 0 < B := by linarith
  refine ⟨B ^ P0, pow_pos hB_pos P0, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hcard : (n.divisors.card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    rw [Nat.card_divisors hn0]; push_cast; rfl
  have hprod_n : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ) := by
    have h1 := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at h1
    exact_mod_cast h1.symm
  have hrpow_n : (n : ℝ) ^ δ = ∏ p ∈ n.primeFactors, (((p ^ n.factorization p : ℕ) : ℝ) ^ δ) := by
    rw [hprod_n, finset_prod_rpow _ _ _ (fun p _ => Nat.cast_nonneg _)]
  have hfactor : ∀ p ∈ n.primeFactors,
      ((n.factorization p + 1 : ℕ) : ℝ) ≤
        (if p < P0 then B else 1) * (((p ^ n.factorization p : ℕ) : ℝ) ^ δ) := by
    intro p hp
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    set e := n.factorization p
    have hrpow_eq : (((p ^ e : ℕ) : ℝ) ^ δ) = ((p : ℝ) ^ δ) ^ e := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul (by positivity),
        mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast]
    rw [hrpow_eq]
    split_ifs with hlt
    · -- p < P0: use (p ^ δ)^e ≥ (2^δ)^e = exp(e * δ * log 2) ≥ 1 + e * δ * log 2
      have h2_le : (2 : ℝ) ^ δ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by norm_num) hp2 hδ.le
      have hpow_le : ((2 : ℝ) ^ δ) ^ e ≤ ((p : ℝ) ^ δ) ^ e := pow_le_pow_left₀ (by positivity) h2_le e
      have hexp : 1 + (e : ℝ) * (δ * Real.log 2) ≤ ((2 : ℝ) ^ δ) ^ e := by
        have h1 : ((2 : ℝ) ^ δ) ^ e = Real.exp ((e : ℝ) * (δ * Real.log 2)) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul]
          congr 1; ring
        rw [h1]
        linarith [Real.add_one_le_exp ((e : ℝ) * (δ * Real.log 2))]
      have hB_mul : ((e + 1 : ℕ) : ℝ) ≤ B * (1 + (e : ℝ) * (δ * Real.log 2)) := by
        push_cast
        have hcancel : (1 / (δ * Real.log 2)) * (δ * Real.log 2) = 1 :=
          one_div_mul_cancel (mul_pos hδ hlog2).ne'
        have he0 : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
        have h1 : 0 ≤ (1 / (δ * Real.log 2)) := by positivity
        have h2 : 0 ≤ (e : ℝ) * (δ * Real.log 2) := by positivity
        dsimp [B]
        have hexp2 : (1 + 1 / (δ * Real.log 2)) * (1 + (e : ℝ) * (δ * Real.log 2)) =
            1 + (e : ℝ) + (1 / (δ * Real.log 2)) + (e : ℝ) * (δ * Real.log 2) := by
          calc (1 + 1 / (δ * Real.log 2)) * (1 + (e : ℝ) * (δ * Real.log 2))
              = 1 + (e : ℝ) * ((1 / (δ * Real.log 2)) * (δ * Real.log 2)) +
                  (1 / (δ * Real.log 2)) + (e : ℝ) * (δ * Real.log 2) := by ring
            _ = 1 + (e : ℝ) + (1 / (δ * Real.log 2)) + (e : ℝ) * (δ * Real.log 2) := by rw [hcancel, mul_one]
        linarith
      exact hB_mul.trans (mul_le_mul_of_nonneg_left (hexp.trans hpow_le) hB_pos.le)
    · -- p ≥ P0: p ^ δ ≥ 2, so (e + 1) ≤ 2^e ≤ (p^δ)^e
      rw [one_mul]
      have hp_ge : (2 : ℝ) ^ (1 / δ) ≤ (p : ℝ) := by
        have h1 : P0 ≤ p := le_of_not_gt hlt
        have h2 : (⌈(2 : ℝ) ^ (1 / δ)⌉₊ : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : ⌈(2 : ℝ) ^ (1 / δ)⌉₊ ≤ p)
        exact (Nat.le_ceil _).trans h2
      have h2_le : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
        have h1 := Real.rpow_le_rpow (by positivity) hp_ge hδ.le
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hδ.ne', Real.rpow_one] at h1
        exact h1
      have h2e : ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e := by exact_mod_cast nat_succ_le_two_pow e
      exact h2e.trans (pow_le_pow_left₀ (by norm_num) h2_le e)
  rw [hcard, hrpow_n]
  calc ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ)
      ≤ ∏ p ∈ n.primeFactors, ((if p < P0 then B else 1) * (((p ^ n.factorization p : ℕ) : ℝ) ^ δ)) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) hfactor
    _ = (∏ p ∈ n.primeFactors, if p < P0 then B else 1) *
          ∏ p ∈ n.primeFactors, (((p ^ n.factorization p : ℕ) : ℝ) ^ δ) := Finset.prod_mul_distrib
    _ ≤ B ^ P0 * ∏ p ∈ n.primeFactors, (((p ^ n.factorization p : ℕ) : ℝ) ^ δ) := by
        gcongr
        rw [← Finset.prod_filter]
        have hcard_lt : (n.primeFactors.filter (fun p => p < P0)).card ≤ P0 := by
          have hsub : n.primeFactors.filter (fun p => p < P0) ⊆ Finset.range P0 :=
            fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
          exact (Finset.card_le_card hsub).trans_eq (Finset.card_range P0)
        rw [Finset.prod_const]
        exact pow_le_pow_right₀ hB_ge1 hcard_lt

/-- Euler totient lower bound: `∀ δ > 0, ∃ c > 0, ∀ q ≥ 1, c * q ^ (1 - δ) ≤ (q.totient : ℝ)`. -/
theorem totient_ge_rpow (δ : ℝ) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 1 ≤ q → c * (q : ℝ) ^ (1 - δ) ≤ (q.totient : ℝ) := by
  set P0 : ℕ := ⌈(2 : ℝ) ^ (1 / δ)⌉₊ + 2
  refine ⟨(1 / 2 : ℝ) ^ P0, by positivity, fun q hq => ?_⟩
  have hq0 : q ≠ 0 := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have htot : (q.totient : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) := by
    have hq_rat := Nat.totient_eq_mul_prod_factors q
    have hcast := congrArg (fun x : ℚ => (x : ℝ)) hq_rat
    push_cast at hcast
    simpa only [one_div] using hcast
  have hprod_q : (q : ℝ) = ∏ p ∈ q.primeFactors, ((p ^ q.factorization p : ℕ) : ℝ) := by
    have h1 := Nat.prod_factorization_pow_eq_self hq0
    rw [Finsupp.prod, Nat.support_factorization] at h1
    exact_mod_cast h1.symm
  have hrpow_q : (q : ℝ) ^ (-δ) = ∏ p ∈ q.primeFactors, (((p ^ q.factorization p : ℕ) : ℝ) ^ (-δ)) := by
    rw [hprod_q, finset_prod_rpow _ _ _ (fun p _ => Nat.cast_nonneg _)]
  have hfactor : ∀ p ∈ q.primeFactors,
      (if p < P0 then (1 / 2 : ℝ) else 1) * (((p ^ q.factorization p : ℕ) : ℝ) ^ (-δ)) ≤
        1 - 1 / (p : ℝ) := by
    intro p hp
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have h1_le_pe : (p : ℝ) ≤ ((p ^ q.factorization p : ℕ) : ℝ) := by
      have he1 : 1 ≤ q.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
      exact_mod_cast Nat.le_self_pow (by omega : q.factorization p ≠ 0) p
    have hpe_le1 : (((p ^ q.factorization p : ℕ) : ℝ) ^ (-δ)) ≤ 1 := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) hδ.le)
    have hpe_le_p : (((p ^ q.factorization p : ℕ) : ℝ) ^ (-δ)) ≤ (p : ℝ) ^ (-δ) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) h1_le_pe hδ.le)
    have hhalf : (1 / 2 : ℝ) ≤ 1 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    split_ifs with hlt
    · calc (1 / 2 : ℝ) * (((p ^ q.factorization p : ℕ) : ℝ) ^ (-δ))
          ≤ (1 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left hpe_le1 (by norm_num)
        _ ≤ 1 - 1 / (p : ℝ) := by linarith
    · rw [one_mul]
      have hp_ge : (2 : ℝ) ^ (1 / δ) ≤ (p : ℝ) := by
        have h1 : P0 ≤ p := le_of_not_gt hlt
        have h2 : (⌈(2 : ℝ) ^ (1 / δ)⌉₊ : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : ⌈(2 : ℝ) ^ (1 / δ)⌉₊ ≤ p)
        exact (Nat.le_ceil _).trans h2
      have h2_le : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
        have h1 := Real.rpow_le_rpow (by positivity) hp_ge hδ.le
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hδ.ne', Real.rpow_one] at h1
        exact h1
      have hp_neg_le : (p : ℝ) ^ (-δ) ≤ 1 / 2 := by
        rw [Real.rpow_neg (by positivity), one_div]
        exact inv_anti₀ (by norm_num) h2_le
      exact hpe_le_p.trans (hp_neg_le.trans hhalf)
  have hprod_ge : (1 / 2 : ℝ) ^ P0 * (q : ℝ) ^ (-δ) ≤ ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) := by
    rw [hrpow_q]
    have hcard_lt : (q.primeFactors.filter (fun p => p < P0)).card ≤ P0 := by
      have hsub : q.primeFactors.filter (fun p => p < P0) ⊆ Finset.range P0 :=
        fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_range P0)
    calc (1 / 2 : ℝ) ^ P0 * ∏ p ∈ q.primeFactors, (((p ^ q.factorization p : ℕ) : ℝ) ^ (-δ))
        ≤ (1 / 2 : ℝ) ^ (q.primeFactors.filter (fun p => p < P0)).card *
            ∏ p ∈ q.primeFactors, (((p ^ q.factorization p : ℕ) : ℝ) ^ (-δ)) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hcard_lt)
            (Finset.prod_nonneg fun _ _ => by positivity)
      _ = (∏ p ∈ q.primeFactors, if p < P0 then (1 / 2 : ℝ) else 1) *
            ∏ p ∈ q.primeFactors, (((p ^ q.factorization p : ℕ) : ℝ) ^ (-δ)) := by
          congr 1; rw [← Finset.prod_filter, Finset.prod_const]
      _ = ∏ p ∈ q.primeFactors, ((if p < P0 then (1 / 2 : ℝ) else 1) *
            (((p ^ q.factorization p : ℕ) : ℝ) ^ (-δ))) := Finset.prod_mul_distrib.symm
      _ ≤ ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) :=
          Finset.prod_le_prod₀ (fun _ _ => by split_ifs <;> positivity) hfactor
  rw [htot, show (q : ℝ) ^ (1 - δ) = (q : ℝ) * (q : ℝ) ^ (-δ) by
    rw [sub_eq_add_neg, Real.rpow_add hq_pos, Real.rpow_one]]
  calc (1 / 2 : ℝ) ^ P0 * ((q : ℝ) * (q : ℝ) ^ (-δ))
      = (q : ℝ) * ((1 / 2 : ℝ) ^ P0 * (q : ℝ) ^ (-δ)) := by ring
    _ ≤ (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod_ge hq_pos.le

/-- Algebraic solver for Huxley's inequality: `R ≤ A + B * R^(2/3) → R ≤ 2*A + 8*B^3`. -/
lemma rpow_two_thirds_solve {R A B : ℝ} (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : R ≤ A + B * R ^ (2 / 3 : ℝ)) :
    R ≤ 2 * A + 8 * B ^ 3 := by
  by_cases hRA : R ≤ 2 * A
  · have : 0 ≤ 8 * B ^ 3 := by positivity
    linarith
  · push Not at hRA
    have hR_pos : 0 < R := by linarith
    have hhalf : R / 2 ≤ B * R ^ (2 / 3 : ℝ) := by linarith
    have hR13 : R ^ (1 / 3 : ℝ) ≤ 2 * B := by
      have hsplit : R = R ^ (1 / 3 : ℝ) * R ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add hR_pos]; norm_num
      have hpos23 : 0 < R ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hR_pos _
      rw [hsplit] at hhalf
      have hmul : (R ^ (1 / 3 : ℝ)) * R ^ (2 / 3 : ℝ) ≤ (2 * B) * R ^ (2 / 3 : ℝ) := by linarith
      exact le_of_mul_le_mul_right hmul hpos23
    have hcube : R ≤ 8 * B ^ 3 := by
      have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hR _) hR13 3
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR] at h1
      have h3 : (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 := by norm_num
      rw [h3, Real.rpow_one] at h1
      linarith [show (2 * B) ^ 3 = 8 * B ^ 3 by ring]
    linarith

/-- Weighted discrete multi-factor Hölder inequality (`∑_{j ∈ S} θ j = 1`). -/
lemma finset_holder_rpow {κ ι : Type*} [DecidableEq κ]
    (S : Finset κ) (R : Finset ι) (g : κ → ι → ℝ) (θ : κ → ℝ)
    (hg : ∀ j ∈ S, ∀ i ∈ R, 0 ≤ g j i)
    (hθ_pos : ∀ j ∈ S, 0 < θ j)
    (hθ_sum : ∑ j ∈ S, θ j = 1) :
    ∑ i ∈ R, ∏ j ∈ S, (g j i) ^ (θ j) ≤ ∏ j ∈ S, (∑ i ∈ R, g j i) ^ (θ j) := by
  induction S using Finset.induction_on generalizing θ with
  | empty => simp at hθ_sum
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hθ_sum
    by_cases hs : s = ∅
    · subst hs
      simp only [Finset.sum_empty, add_zero] at hθ_sum
      simp only [Finset.prod_insert (Finset.notMem_empty a), Finset.prod_empty, mul_one, hθ_sum, Real.rpow_one]
      exact le_rfl
    · have hs_ne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
      set t : ℝ := ∑ j ∈ s, θ j
      have ht_pos : 0 < t := Finset.sum_pos (fun j hj => hθ_pos j (Finset.mem_insert_of_mem hj)) hs_ne
      have ha_pos : 0 < θ a := hθ_pos a (Finset.mem_insert_self a s)
      have ha_lt1 : θ a < 1 := by linarith
      have ht_lt1 : t < 1 := by linarith
      set P : ℝ := 1 / θ a
      set Q : ℝ := 1 / t
      have hPQ : Real.HolderConjugate P Q := by
        rw [Real.holderConjugate_iff]
        refine ⟨by dsimp [P]; rw [one_lt_div ha_pos]; exact ha_lt1, ?_⟩
        dsimp [P, Q]; rw [one_div, inv_inv, one_div, inv_inv]; exact hθ_sum
      have hrewrite : ∑ i ∈ R, ∏ j ∈ insert a s, (g j i) ^ (θ j) =
          ∑ i ∈ R, (g a i) ^ (θ a) * (∏ j ∈ s, (g j i) ^ (θ j)) := by
        apply Finset.sum_congr rfl; intro i _; rw [Finset.prod_insert ha]
      rw [hrewrite, Finset.prod_insert ha]
      have h2 := Real.inner_le_Lp_mul_Lq_of_nonneg (s := R)
        (f := fun i => (g a i) ^ (θ a)) (g := fun i => ∏ j ∈ s, (g j i) ^ (θ j)) hPQ
        (fun i hi => Real.rpow_nonneg (hg a (Finset.mem_insert_self a s) i hi) (θ a))
        (fun i hi => Finset.prod_nonneg fun j hj => Real.rpow_nonneg (hg j (Finset.mem_insert_of_mem hj) i hi) (θ j))
      refine h2.trans ?_
      have h1P : 1 / P = θ a := by dsimp [P]; rw [one_div_one_div]
      have h1Q : 1 / Q = t := by dsimp [Q]; rw [one_div_one_div]
      rw [h1P, h1Q]
      have hlhs_eq : ∑ i ∈ R, ((g a i) ^ (θ a)) ^ P = ∑ i ∈ R, g a i := by
        apply Finset.sum_congr rfl; intro i hi
        rw [← Real.rpow_mul (hg a (Finset.mem_insert_self a s) i hi)]
        dsimp [P]; rw [mul_one_div_cancel ha_pos.ne', Real.rpow_one]
      have hrhs_eq : ∑ i ∈ R, (∏ j ∈ s, (g j i) ^ (θ j)) ^ Q =
          ∑ i ∈ R, ∏ j ∈ s, (g j i) ^ (θ j / t) := by
        apply Finset.sum_congr rfl; intro i hi
        rw [finset_prod_rpow _ _ _ (fun j hj => Real.rpow_nonneg (hg j (Finset.mem_insert_of_mem hj) i hi) _)]
        apply Finset.prod_congr rfl; intro j hj
        rw [← Real.rpow_mul (hg j (Finset.mem_insert_of_mem hj) i hi)]
        dsimp [Q]; rw [mul_one_div]
      rw [hlhs_eq, hrhs_eq]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Finset.sum_nonneg fun i hi =>
        hg a (Finset.mem_insert_self a s) i hi) _)
      have hIH := ih (fun j => θ j / t)
        (fun j hj i hi => hg j (Finset.mem_insert_of_mem hj) i hi)
        (fun j hj => div_pos (hθ_pos j (Finset.mem_insert_of_mem hj)) ht_pos)
        (by rw [← Finset.sum_div]; exact div_self ht_pos.ne')
      have hrpow_ih := Real.rpow_le_rpow
        (Finset.sum_nonneg fun i hi => Finset.prod_nonneg fun j hj =>
          Real.rpow_nonneg (hg j (Finset.mem_insert_of_mem hj) i hi) _)
        hIH ht_pos.le
      refine hrpow_ih.trans_eq ?_
      rw [finset_prod_rpow _ _ _ (fun j hj => Real.rpow_nonneg
        (Finset.sum_nonneg fun i hi => hg j (Finset.mem_insert_of_mem hj) i hi) _)]
      apply Finset.prod_congr rfl; intro j hj
      rw [← Real.rpow_mul (Finset.sum_nonneg fun i hi => hg j (Finset.mem_insert_of_mem hj) i hi),
        div_mul_cancel₀ _ ht_pos.ne']

/-- Standard multi-factor discrete Hölder inequality (`∑_{j ∈ S} 1 / p j = 1`). -/
theorem finset_holder_prod {κ ι : Type*} [DecidableEq κ]
    (S : Finset κ) (R : Finset ι) (f : κ → ι → ℝ) (p : κ → ℝ)
    (hf : ∀ j ∈ S, ∀ i ∈ R, 0 ≤ f j i)
    (hp_pos : ∀ j ∈ S, 0 < p j)
    (hp_sum : ∑ j ∈ S, 1 / p j = 1) :
    ∑ i ∈ R, ∏ j ∈ S, f j i ≤ ∏ j ∈ S, (∑ i ∈ R, (f j i) ^ (p j)) ^ (1 / p j) := by
  have h := finset_holder_rpow S R (fun j i => (f j i) ^ (p j)) (fun j => 1 / p j)
    (fun j hj i hi => Real.rpow_nonneg (hf j hj i hi) _)
    (fun j hj => one_div_pos.mpr (hp_pos j hj)) hp_sum
  have heq : ∑ i ∈ R, ∏ j ∈ S, f j i = ∑ i ∈ R, ∏ j ∈ S, ((f j i) ^ (p j)) ^ (1 / p j) := by
    apply Finset.sum_congr rfl; intro i hi
    apply Finset.prod_congr rfl; intro j hj
    rw [← Real.rpow_mul (hf j hj i hi), mul_one_div_cancel (hp_pos j hj).ne', Real.rpow_one]
  rwa [heq]

/-! ### Section 2: Character expansion of `e(a * n / q)` via Gauss sums -/

/-- `ZMod.stdAddChar` evaluated on an integer cast agrees with `eChar (z / q)`. -/
lemma stdAddChar_intCast_eq_eChar {q : ℕ} [NeZero q] (z : ℤ) :
    ZMod.stdAddChar (z : ZMod q) = eChar ((z : ℝ) / (q : ℝ)) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_intCast]
  unfold eChar
  congr 1
  push_cast
  ring

/-- Gauss sum expansion of `e(a * n / q)` for `gcd(|a|, q) = 1` and `gcd(n, q) = 1`. -/
theorem eChar_div_eq_char_sum {q : ℕ} [NeZero q] (a : ℤ) (n : ℕ)
    (ha : a.natAbs.Coprime q) (hn : n.Coprime q) :
    eChar (((a * (n : ℤ) : ℤ) : ℝ) / (q : ℝ)) =
      (1 / (q.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ q,
          gaussSum χ⁻¹ ZMod.stdAddChar * χ (a : ZMod q) * χ (n : ZMod q) := by
  have hq_pos : 0 < q := NeZero.pos q
  have hφ_ne : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq_pos).ne'
  have ha_unit : IsUnit (a : ZMod q) := by
    have hnat : IsUnit (a.natAbs : ZMod q) := (ZMod.isUnit_iff_coprime a.natAbs q).mpr ha
    rcases Int.natAbs_eq a with hpos | hneg
    · rw [hpos, Int.cast_natCast]; exact hnat
    · have hcast : (a : ZMod q) = -(a.natAbs : ZMod q) := by
        have := congrArg (Int.cast (R := ZMod q)) hneg
        simpa using this
      rw [hcast]; exact hnat.neg
  have hn_unit : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hn
  have hu : IsUnit ((a : ZMod q) * (n : ZMod q)) := ha_unit.mul hn_unit
  set u : ZMod q := (a : ZMod q) * (n : ZMod q)
  have he : eChar (((a * (n : ℤ) : ℤ) : ℝ) / (q : ℝ)) = ZMod.stdAddChar u := by
    rw [← stdAddChar_intCast_eq_eChar (q := q) (a * (n : ℤ))]
    dsimp [u]; push_cast; rfl
  rw [he, one_div]; symm; rw [inv_mul_eq_iff_eq_mul₀ hφ_ne]
  calc ∑ χ : DirichletCharacter ℂ q, gaussSum χ⁻¹ ZMod.stdAddChar * χ (a : ZMod q) * χ (n : ZMod q)
      = ∑ χ : DirichletCharacter ℂ q, (∑ x : ZMod q, χ⁻¹ x * ZMod.stdAddChar x) * χ u := by
        apply Finset.sum_congr rfl; intro χ _
        rw [gaussSum, mul_assoc, ← map_mul]
    _ = ∑ χ : DirichletCharacter ℂ q, ∑ x : ZMod q, ZMod.stdAddChar x * (χ⁻¹ x * χ u) := by
        apply Finset.sum_congr rfl; intro χ _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro x _; ring
    _ = ∑ x : ZMod q, ZMod.stdAddChar x * ∑ χ : DirichletCharacter ℂ q, χ⁻¹ x * χ u := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x _; rw [← Finset.mul_sum]
    _ = ∑ x : ZMod q, ZMod.stdAddChar x * ∑ χ : DirichletCharacter ℂ q, χ u⁻¹ * χ x := by
        apply Finset.sum_congr rfl; intro x _
        congr 1
        refine Fintype.sum_equiv (Equiv.inv (DirichletCharacter ℂ q)) _ _ (fun χ => ?_)
        change χ⁻¹ x * χ u = χ⁻¹ u⁻¹ * χ⁻¹ x
        rw [mul_comm]
        congr 1
        have hmul : χ u * χ u⁻¹ = 1 := by
          rw [← map_mul, ZMod.mul_inv_of_unit u hu, map_one]
        rw [MulChar.inv_apply_eq_inv, Ring.inverse_eq_inv']
        exact eq_inv_of_mul_eq_one_left hmul
    _ = ∑ x : ZMod q, ZMod.stdAddChar x * (if u = x then (q.totient : ℂ) else 0) := by
        apply Finset.sum_congr rfl; intro x _
        rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu x]
    _ = (q.totient : ℂ) * ZMod.stdAddChar u := by
        simp [mul_comm]

/-- Norm of `gaussSum χ⁻¹ ZMod.stdAddChar` is at most `√(χ.conductor)`. -/
lemma norm_gaussSum_inv_le_sqrt_conductor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ ≤ Real.sqrt (χ.conductor : ℝ) := by
  have h := u9.Cn.ag4 χ⁻¹
  rwa [DirichletCharacter.conductor_inv] at h

/-- When `Nat.Coprime n q`, `χ (n : ZMod q)` equals `χ.primitiveCharacter (n : ZMod χ.conductor)`. -/
lemma char_eval_eq_primitive {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : n.Coprime q) :
    χ (n : ZMod q) = χ.primitiveCharacter (n : ZMod χ.conductor) := by
  have hcop : IsCoprime (n : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hn
  have h := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ.primitiveCharacter χ.conductor_dvd_level hcop
  rw [DirichletCharacter.changeLevel_primitiveCharacter] at h
  simpa using h

/-! ### Section 3: Mod-3 primitive character & unified MVT / Huxley for all conductors `r ≥ 1` -/

/-- The unique nontrivial primitive Dirichlet character modulo 3: `0 ↦ 0, 1 ↦ 1, 2 ↦ -1`. -/
noncomputable def mod3DirichletChar : DirichletCharacter ℂ 3 where
  toFun x := if x.val = 0 then 0 else if x.val = 1 then 1 else -1
  map_one' := by
    change (if (1 : ZMod 3).val = 0 then (0 : ℂ) else if (1 : ZMod 3).val = 1 then 1 else -1) = 1
    rw [show (1 : ZMod 3).val = 1 from rfl]; norm_num
  map_mul' x y := by
    have hcases : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
    have h0 : (0 : ZMod 3).val = 0 := rfl
    have h1 : (1 : ZMod 3).val = 1 := rfl
    have h2 : (2 : ZMod 3).val = 2 := rfl
    have h22 : (2 : ZMod 3) * 2 = 1 := by decide
    rcases hcases x with rfl | rfl | rfl <;> rcases hcases y with rfl | rfl | rfl <;>
      simp only [mul_zero, zero_mul, mul_one, one_mul, h22, h0, h1, h2] <;> norm_num
  map_nonunit' x hx := by
    fin_cases x
    · change (if (0 : ZMod 3).val = 0 then (0 : ℂ) else if (0 : ZMod 3).val = 1 then 1 else -1) = 0
      rw [show (0 : ZMod 3).val = 0 from rfl]; norm_num
    · exfalso; exact hx isUnit_one
    · exfalso
      have hu : IsUnit (2 : ZMod 3) := (ZMod.isUnit_iff_coprime 2 3).mpr (by decide)
      exact hx hu

lemma mod3DirichletChar_ne_one : mod3DirichletChar ≠ 1 := by
  intro h
  have h2 := congrArg (fun χ : DirichletCharacter ℂ 3 => χ (2 : ZMod 3)) h
  have hl : mod3DirichletChar (2 : ZMod 3) = -1 := by
    change (if (2 : ZMod 3).val = 0 then (0 : ℂ) else if (2 : ZMod 3).val = 1 then 1 else -1) = -1
    rw [show (2 : ZMod 3).val = 2 from rfl]; norm_num
  have hr : (1 : DirichletCharacter ℂ 3) (2 : ZMod 3) = 1 := by
    have hu : IsUnit (2 : ZMod 3) := (ZMod.isUnit_iff_coprime 2 3).mpr (by decide)
    exact MulChar.one_apply hu
  rw [hl, hr] at h2
  norm_num at h2

lemma mod3DirichletChar_isPrimitive : mod3DirichletChar.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd : mod3DirichletChar.conductor ∣ 3 := mod3DirichletChar.conductor_dvd_level
  have hne1 : mod3DirichletChar.conductor ≠ 1 := by
    intro h1
    apply mod3DirichletChar_ne_one
    have hprim := mod3DirichletChar.changeLevel_primitiveCharacter
    have htriv : mod3DirichletChar.primitiveCharacter = 1 := by
      have hsubZ : Subsingleton (ZMod mod3DirichletChar.conductor) := by rw [h1]; infer_instance
      have hsubU : Subsingleton (ZMod mod3DirichletChar.conductor)ˣ :=
        ⟨fun a b => Units.ext (Subsingleton.elim _ _)⟩
      ext x
      have hx : x = 1 := Subsingleton.elim _ _
      rw [hx, Units.val_one, map_one, map_one]
    rw [htriv, map_one] at hprim
    exact hprim.symm
  have hp3 : Nat.Prime 3 := by decide
  rcases hp3.eq_one_or_self_of_dvd _ hdvd with h | h
  · exact absurd h hne1
  · exact h

noncomputable def mod3PrimChar : OAI.Ostmann.PrimitiveComplexCharacter where
  modulus := 3
  positive := by decide
  character := mod3DirichletChar
  primitive := mod3DirichletChar_isPrimitive
  nontrivial := mod3DirichletChar_ne_one

lemma mod3Char_eval_nat (m : ℕ) (h1 : m % 3 = 1 ∨ m % 3 = 2) :
    mod3DirichletChar (m : ZMod 3) = if m % 3 = 1 then 1 else -1 := by
  change (if (m : ZMod 3).val = 0 then (0 : ℂ) else if (m : ZMod 3).val = 1 then 1 else -1) =
    if m % 3 = 1 then 1 else -1
  rw [ZMod.val_natCast]
  rcases h1 with h | h <;> simp [h]

/-- Cardinality of a 1-separated set in `[-T, T]` for fixed modulus `r ≥ 1` is at most `3 * r * (T + 1)`. -/
lemma card_separated_le {ι : Type*} [DecidableEq ι] {r : ℕ} (hr : 1 ≤ r) {T : ℝ} (hT : 1 ≤ T)
    (R : Finset ι) (χ_of : ι → DirichletCharacter ℂ r) (t : ι → ℝ)
    (ht : ∀ i ∈ R, |t i| ≤ T)
    (hsep : ∀ i ∈ R, ∀ j ∈ R, χ_of i = χ_of j → i ≠ j → 1 ≤ |t i - t j|) :
    (R.card : ℝ) ≤ 3 * (r : ℝ) * (T + 1) := by
  have : NeZero r := ⟨by omega⟩
  have hfiber : ∀ χ : DirichletCharacter ℂ r,
      ((R.filter (fun i => χ_of i = χ)).card : ℝ) ≤ 3 * (T + 1) := by
    intro χ
    set F := R.filter (fun i => χ_of i = χ)
    set M := ⌊2 * T⌋₊ + 1
    have hmaps : ∀ i ∈ F, ⌊t i + T⌋₊ ∈ Finset.range M := by
      intro i hi
      have hti := ht i (Finset.mem_filter.mp hi).1
      have hle : t i + T ≤ 2 * T := by linarith [(abs_le.mp hti).2]
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hle))
    have hinj : Set.InjOn (fun i => ⌊t i + T⌋₊) (F : Set ι) := by
      intro i hi j hj heq
      by_contra hne
      have hi' := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
      have hj' := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
      have hgap := hsep i hi'.1 j hj'.1 (hi'.2.trans hj'.2.symm) hne
      have hi_nn : 0 ≤ t i + T := by linarith [(abs_le.mp (ht i hi'.1)).1]
      have hj_nn : 0 ≤ t j + T := by linarith [(abs_le.mp (ht j hj'.1)).1]
      have hi_lo := Nat.floor_le hi_nn
      have hi_hi := Nat.lt_floor_add_one (t i + T)
      have hj_lo := Nat.floor_le hj_nn
      have hj_hi := Nat.lt_floor_add_one (t j + T)
      dsimp at heq
      rw [heq] at hi_lo hi_hi
      have hlt1 : |t i - t j| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
    have hc : F.card ≤ M := (Finset.card_le_card_of_injOn _ hmaps hinj).trans_eq (Finset.card_range M)
    have hM_le : (M : ℝ) ≤ 2 * T + 1 := by
      dsimp [M]; push_cast
      linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * T)]
    calc (F.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hc
      _ ≤ 2 * T + 1 := hM_le
      _ ≤ 3 * (T + 1) := by linarith
  have hpart : R.card = ∑ χ : DirichletCharacter ℂ r, (R.filter (fun i => χ_of i = χ)).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := χ_of) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro χ _; rw [← Finset.card_eq_sum_ones]
  have htot_le : (Fintype.card (DirichletCharacter ℂ r) : ℝ) ≤ (r : ℝ) := by
    have hsum := DirichletCharacter.sum_char_inv_mul_char_eq ℂ (isUnit_one : IsUnit (1 : ZMod r)) 1
    have h1inv : (1 : ZMod r)⁻¹ = 1 := by
      simpa using (Units.val_inv_eq_inv_val (1 : (ZMod r)ˣ)).symm
    rw [h1inv] at hsum
    have hre := congrArg Complex.re hsum
    simp only [map_one, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ite_true, Complex.natCast_re, Complex.re_sum, Complex.one_re] at hre
    rw [hre]
    exact_mod_cast Nat.totient_le r
  calc (R.card : ℝ)
      = ∑ χ : DirichletCharacter ℂ r, ((R.filter (fun i => χ_of i = χ)).card : ℝ) := by
        rw [hpart]; push_cast; rfl
    _ ≤ ∑ _χ : DirichletCharacter ℂ r, 3 * (T + 1) := Finset.sum_le_sum (fun χ _ => hfiber χ)
    _ = (Fintype.card (DirichletCharacter ℂ r) : ℝ) * (3 * (T + 1)) := by simp
    _ ≤ (r : ℝ) * (3 * (T + 1)) := mul_le_mul_of_nonneg_right htot_le (by positivity)
    _ = 3 * (r : ℝ) * (T + 1) := by ring

/-- Helper: `log(2 * K) + 2 ≤ C * K^ε` for `K ≥ 1`, `ε > 0`. -/
lemma log_two_mul_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 1 ≤ K → (Nat.log 3 (2 * K) + 1 : ℝ) ≤ C * (K : ℝ) ^ ε := by
  refine ⟨2 + 1 / (ε * Real.log 3), by have := Real.log_pos (by norm_num : (1 : ℝ) < 3); positivity, fun K hK => ?_⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog_le : (Nat.log 3 (2 * K) : ℝ) ≤ Real.log (2 * (K : ℝ)) / Real.log 3 := by
    rw [le_div_iff₀ hlog3]
    have hpow : 3 ^ Nat.log 3 (2 * K) ≤ 2 * K := Nat.pow_log_le_self 3 (by omega)
    have hpow_r : ((3 : ℝ) ^ Nat.log 3 (2 * K)) ≤ 2 * (K : ℝ) := by exact_mod_cast hpow
    have hlog := Real.log_le_log (by positivity) hpow_r
    rwa [Real.log_pow] at hlog
  have hlogK : Real.log (K : ℝ) ≤ (K : ℝ) ^ ε / ε := by
    have h1 := Real.add_one_le_exp (ε * Real.log (K : ℝ))
    have h2 : Real.exp (ε * Real.log (K : ℝ)) = (K : ℝ) ^ ε := by
      rw [Real.rpow_def_of_pos hK_pos, mul_comm]
    rw [h2] at h1
    rw [le_div_iff₀ hε]; linarith
  have hlog2_le : Real.log 2 / Real.log 3 ≤ 1 := by
    rw [div_le_one hlog3]; exact Real.log_le_log (by norm_num) (by norm_num)
  have hsplit : Real.log (2 * (K : ℝ)) / Real.log 3 =
      Real.log 2 / Real.log 3 + Real.log (K : ℝ) / Real.log 3 := by
    rw [Real.log_mul (by norm_num) hK_pos.ne', add_div]
  have hKε_ge1 : 1 ≤ (K : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hK) hε.le
  calc (Nat.log 3 (2 * K) + 1 : ℝ)
      ≤ Real.log 2 / Real.log 3 + Real.log (K : ℝ) / Real.log 3 + 1 := by linarith
    _ ≤ 2 + ((K : ℝ) ^ ε / ε) / Real.log 3 := by
        have := div_le_div_of_nonneg_right hlogK hlog3.le
        linarith
    _ = 2 + (1 / (ε * Real.log 3)) * (K : ℝ) ^ ε := by ring
    _ ≤ 2 * (K : ℝ) ^ ε + (1 / (ε * Real.log 3)) * (K : ℝ) ^ ε := by linarith
    _ = (2 + 1 / (ε * Real.log 3)) * (K : ℝ) ^ ε := by ring

/-- Unified MVT (`aZ.qv.JO`) covering ALL conductors `r ≥ 1`, including `r = 1` via mod-3 twisting. -/
theorem mvt_all_cond (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ K r : ℕ, 1 ≤ K → 1 ≤ r → ∀ T : ℝ, 1 ≤ T →
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 K → ∀ a : ℕ → ℂ,
      ∀ {ι : Type} [DecidableEq ι] (R : Finset ι) (χ_of : ι → DirichletCharacter ℂ r) (t : ι → ℝ),
      (∀ i ∈ R, (χ_of i).IsPrimitive) →
      (∀ i ∈ R, |t i| ≤ T) →
      (∀ i ∈ R, ∀ j ∈ R, χ_of i = χ_of j → i ≠ j → 1 ≤ |t i - t j|) →
      (∑ i ∈ R, ‖aZ.aP (χ_of i) A a (((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I)‖ ^ 2) ≤
        C * ((K : ℝ) + (r : ℝ) * (T + 1)) * (K : ℝ) ^ ε * (∑ n ∈ A, ‖a n‖ ^ 2) := by
  obtain ⟨C1, hC1, hJO⟩ := aZ.qv.JO (ε / 2) (by linarith)
  obtain ⟨Clog, hClog, hlog⟩ := log_two_mul_le_rpow (ε / 2) (by linarith)
  refine ⟨max C1 (6 * Clog * C1), by positivity, fun K r hK hr T hT A hA a ι _ R χ_of t hprim ht hsep => ?_⟩
  by_cases hr1 : r = 1
  · subst hr1
    -- For r = 1, χ_of i = 1 on all integers, so twist by mod-3 primitive character!
    set Vmax := Nat.log 3 (2 * K) + 1
    let piece (v : ℕ) (b : ℕ) : Finset ℕ :=
      (Finset.Icc 1 K).filter (fun m => 3 ^ v * m ∈ A ∧ m % 3 = b)
    have hdecomp : ∀ i ∈ R,
        aZ.aP (χ_of i) A a (((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I) =
        ∑ p ∈ (Finset.range Vmax) ×ˢ ({1, 2} : Finset ℕ),
          ((if p.2 = 1 then (1 : ℂ) else -1) *
            ((3 ^ p.1 : ℕ) : ℂ) ^ (-(((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I))) *
          aZ.aP mod3PrimChar.character (piece p.1 p.2) (fun m => a (3 ^ p.1 * m))
            (((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I) := by
      intro i _
      set s : ℂ := ((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I
      -- Every n ∈ A has χ_of i (n : ZMod 1) = 1
      have hχ1 : ∀ n ∈ A, χ_of i (n : ZMod 1) = 1 := fun n _ => by
        have h01 : (n : ZMod 1) = 1 := Subsingleton.elim _ _
        rw [h01, map_one]
      have hA_eq : aZ.aP (χ_of i) A a s = ∑ n ∈ A, a n * (n : ℂ) ^ (-s) := by
        unfold aZ.aP
        apply Finset.sum_congr rfl; intro n hn; rw [hχ1 n hn, mul_one]
      rw [hA_eq]
      -- Partition A by (v = n.factorization 3, b = (n / 3^v) % 3)
      let fkey (n : ℕ) : ℕ × ℕ := (n.factorization 3, (n / 3 ^ n.factorization 3) % 3)
      have hmaps : ∀ n ∈ A, fkey n ∈ (Finset.range Vmax) ×ˢ ({1, 2} : Finset ℕ) := by
        intro n hn
        have hn' := Finset.mem_Icc.mp (hA hn)
        have hn0 : n ≠ 0 := by omega
        refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
        · have hdvd : 3 ^ n.factorization 3 ∣ n := Nat.ordProj_dvd n 3
          have hle : 3 ^ n.factorization 3 ≤ 2 * K := (Nat.le_of_dvd (by omega) hdvd).trans (by omega)
          have hlog_le : n.factorization 3 ≤ Nat.log 3 (2 * K) :=
            Nat.le_log_of_pow_le (by decide) hle
          dsimp [fkey, Vmax]; omega
        · have hnotdvd : ¬ 3 ∣ (n / 3 ^ n.factorization 3) := Nat.not_dvd_ordCompl (by decide) hn0
          have hmod0 : (n / 3 ^ n.factorization 3) % 3 ≠ 0 := fun h0 => hnotdvd (Nat.dvd_of_mod_eq_zero h0)
          have hlt3 : (n / 3 ^ n.factorization 3) % 3 < 3 := Nat.mod_lt _ (by decide)
          dsimp [fkey]; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨hv, hb⟩ := Finset.mem_product.mp hp
      have hb12 : p.2 = 1 ∨ p.2 = 2 := by simpa using hb
      unfold aZ.aP
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun n _ => n / 3 ^ p.1) ?_ ?_ ?_ ?_
      · intro n hn
        obtain ⟨hnA, hkey⟩ := Finset.mem_filter.mp hn
        have hn' := Finset.mem_Icc.mp (hA hnA)
        have hv_eq : n.factorization 3 = p.1 := congrArg Prod.fst hkey
        have hb_eq : (n / 3 ^ p.1) % 3 = p.2 := by rw [← hv_eq]; exact congrArg Prod.snd hkey
        have hdvd : 3 ^ p.1 ∣ n := by rw [← hv_eq]; exact Nat.ordProj_dvd n 3
        have hmul : 3 ^ p.1 * (n / 3 ^ p.1) = n := Nat.mul_div_cancel' hdvd
        have hm_pos : 1 ≤ n / 3 ^ p.1 := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by positivity)
        have hm_le : n / 3 ^ p.1 ≤ K := (Nat.div_le_self n _).trans hn'.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, by rwa [hmul], hb_eq⟩
      · intro n1 hn1 n2 hn2 heq
        have hv1 : n1.factorization 3 = p.1 := congrArg Prod.fst (Finset.mem_filter.mp hn1).2
        have hv2 : n2.factorization 3 = p.1 := congrArg Prod.fst (Finset.mem_filter.mp hn2).2
        have h1 : 3 ^ p.1 * (n1 / 3 ^ p.1) = n1 := Nat.mul_div_cancel' (by rw [← hv1]; exact Nat.ordProj_dvd n1 3)
        have h2 : 3 ^ p.1 * (n2 / 3 ^ p.1) = n2 := Nat.mul_div_cancel' (by rw [← hv2]; exact Nat.ordProj_dvd n2 3)
        rw [← h1, ← h2, heq]
      · intro m hm
        obtain ⟨hm_icc, hmA, hmb⟩ := Finset.mem_filter.mp hm
        have hm' := Finset.mem_Icc.mp hm_icc
        have hnotdvd : ¬ 3 ∣ m := by intro hd; have := Nat.mod_eq_zero_of_dvd hd; omega
        have hv_eq : (3 ^ p.1 * m).factorization 3 = p.1 := by
          rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
            Nat.Prime.factorization_pow (by decide), Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hnotdvd, add_zero]
        have hdiv : (3 ^ p.1 * m) / 3 ^ p.1 = m := Nat.mul_div_cancel_left m (by positivity)
        refine ⟨3 ^ p.1 * m, Finset.mem_filter.mpr ⟨hmA, Prod.ext hv_eq ?_⟩, hdiv⟩
        dsimp [fkey]; rw [hv_eq, hdiv, hmb]
      · intro n hn
        obtain ⟨hnA, hkey⟩ := Finset.mem_filter.mp hn
        have hv_eq : n.factorization 3 = p.1 := congrArg Prod.fst hkey
        have hb_eq : (n / 3 ^ p.1) % 3 = p.2 := by rw [← hv_eq]; exact congrArg Prod.snd hkey
        have hdvd : 3 ^ p.1 ∣ n := by rw [← hv_eq]; exact Nat.ordProj_dvd n 3
        have hmul : 3 ^ p.1 * (n / 3 ^ p.1) = n := Nat.mul_div_cancel' hdvd
        have hmod3 := mod3Char_eval_nat (n / 3 ^ p.1) (by rw [hb_eq]; exact hb12)
        rw [hb_eq] at hmod3
        change _ = ((if p.2 = 1 then (1 : ℂ) else -1) * ((3 ^ p.1 : ℕ) : ℂ) ^ (-s)) *
          (a (3 ^ p.1 * (n / 3 ^ p.1)) * mod3DirichletChar ((n / 3 ^ p.1 : ℕ) : ZMod 3) *
            ((n / 3 ^ p.1 : ℕ) : ℂ) ^ (-s))
        rw [hmul, hmod3]
        have hsq1 : (if p.2 = 1 then (1 : ℂ) else -1) * (if p.2 = 1 then (1 : ℂ) else -1) = 1 := by
          split_ifs <;> norm_num
        have hcpow : ((3 ^ p.1 : ℕ) : ℂ) ^ (-s) * ((n / 3 ^ p.1 : ℕ) : ℂ) ^ (-s) = (n : ℂ) ^ (-s) := by
          rw [← Complex.natCast_mul_natCast_cpow, ← Nat.cast_mul, hmul]
        calc a n * (n : ℂ) ^ (-s)
            = 1 * a n * ((3 ^ p.1 : ℕ) : ℂ) ^ (-s) * ((n / 3 ^ p.1 : ℕ) : ℂ) ^ (-s) := by
              rw [one_mul, mul_assoc, hcpow]
          _ = ((if p.2 = 1 then (1 : ℂ) else -1) * ((3 ^ p.1 : ℕ) : ℂ) ^ (-s)) *
                (a n * (if p.2 = 1 then (1 : ℂ) else -1) * ((n / 3 ^ p.1 : ℕ) : ℂ) ^ (-s)) := by
              linear_combination - a n * ((3 ^ p.1 : ℕ) : ℂ) ^ (-s) * ((n / 3 ^ p.1 : ℕ) : ℂ) ^ (-s) * hsq1
    -- Apply Cauchy-Schwarz over the ≤ 2 * Vmax pieces, then aZ.qv.JO on mod3PrimChar!
    set idx := (Finset.range Vmax) ×ˢ ({1, 2} : Finset ℕ)
    have hidx_card : (idx.card : ℝ) ≤ 2 * (Vmax : ℝ) := by
      have hc : idx.card ≤ 2 * Vmax := by
        rw [Finset.card_product, Finset.card_range]
        have h2 : ({1, 2} : Finset ℕ).card = 2 := by decide
        rw [h2]; ring_nf; exact le_rfl
      exact_mod_cast hc
    have hcs : ∑ i ∈ R, ‖aZ.aP (χ_of i) A a (((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤
        (idx.card : ℝ) * ∑ p ∈ idx,
          ∑ i ∈ R, ‖aZ.aP mod3PrimChar.character (piece p.1 p.2) (fun m => a (3 ^ p.1 * m))
            (((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      rw [hdecomp i hi]
      refine (aZ.azc idx _).trans ?_
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum; intro p _
      rw [norm_mul, norm_mul]
      have hn1 : ‖(if p.2 = 1 then (1 : ℂ) else -1)‖ = 1 := by split_ifs <;> simp
      have hn2 : ‖((3 ^ p.1 : ℕ) : ℂ) ^ (-(((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I))‖ = 1 := by
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by positivity))]
        have hlog_p : Complex.log ((3 ^ p.1 : ℕ) : ℂ) = (Real.log ((3 ^ p.1 : ℕ) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_log (by positivity)]
        rw [hlog_p]
        have heq : (Real.log ((3 ^ p.1 : ℕ) : ℝ) : ℂ) * -(((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I) =
            ((-(Real.log ((3 ^ p.1 : ℕ) : ℝ) * (2 * Real.pi * t i)) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [heq, Complex.norm_exp_ofReal_mul_I]
      rw [hn1, hn2, mul_one, one_mul]
    -- Apply aZ.qv.JO (ε / 2) to each piece (p.1, p.2) with constant character mod3PrimChar
    have hpiece : ∀ p ∈ idx,
        ∑ i ∈ R, ‖aZ.aP mod3PrimChar.character (piece p.1 p.2) (fun m => a (3 ^ p.1 * m))
          (((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤
        C1 * ((K : ℝ) + 3 * (T + 1)) * (K : ℝ) ^ (ε / 2) *
          ∑ m ∈ piece p.1 p.2, ‖a (3 ^ p.1 * m)‖ ^ 2 := by
      intro p _
      have hsep3 : ∀ i ∈ R, ∀ j ∈ R,
          (fun _ : ι => mod3PrimChar) i = (fun _ : ι => mod3PrimChar) j → i ≠ j → 1 ≤ |t i - t j| := by
        intro i hi j hj _ hne
        exact hsep i hi j hj (Subsingleton.elim _ _) hne
      have hsub : piece p.1 p.2 ⊆ Finset.Icc 1 K := Finset.filter_subset _ _
      exact hJO K 3 hK (by decide) T hT (piece p.1 p.2) hsub (fun m => a (3 ^ p.1 * m))
        R (fun _ => mod3PrimChar) t (fun _ _ => rfl) ht hsep3
    -- Sum of piece L² norms equals ∑ n ∈ A, ‖a n‖ ^ 2 (pairwise disjoint!)
    have hG_sum : ∑ p ∈ idx, ∑ m ∈ piece p.1 p.2, ‖a (3 ^ p.1 * m)‖ ^ 2 ≤ ∑ n ∈ A, ‖a n‖ ^ 2 := by
      let fkey (n : ℕ) : ℕ × ℕ := (n.factorization 3, (n / 3 ^ n.factorization 3) % 3)
      have hmaps : ∀ n ∈ A, fkey n ∈ idx := by
        intro n hn
        have hn' := Finset.mem_Icc.mp (hA hn)
        have hn0 : n ≠ 0 := by omega
        refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
        · have hdvd : 3 ^ n.factorization 3 ∣ n := Nat.ordProj_dvd n 3
          have hle : 3 ^ n.factorization 3 ≤ 2 * K := (Nat.le_of_dvd (by omega) hdvd).trans (by omega)
          exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) hle)
        · have hnotdvd : ¬ 3 ∣ (n / 3 ^ n.factorization 3) := Nat.not_dvd_ordCompl (by decide) hn0
          have hmod0 : (n / 3 ^ n.factorization 3) % 3 ≠ 0 := fun h0 => hnotdvd (Nat.dvd_of_mod_eq_zero h0)
          have hlt3 : (n / 3 ^ n.factorization 3) % 3 < 3 := Nat.mod_lt _ (by decide)
          dsimp [fkey]; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨_, hb⟩ := Finset.mem_product.mp hp
      have hb12 : p.2 = 1 ∨ p.2 = 2 := by simpa using hb
      refine le_of_eq ?_
      refine Finset.sum_bij (fun m _ => 3 ^ p.1 * m) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro m hm
        obtain ⟨hm_icc, hmA, hmb⟩ := Finset.mem_filter.mp hm
        have hm' := Finset.mem_Icc.mp hm_icc
        have hnotdvd : ¬ 3 ∣ m := by intro hd; have := Nat.mod_eq_zero_of_dvd hd; omega
        have hv_eq : (3 ^ p.1 * m).factorization 3 = p.1 := by
          rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
            Nat.Prime.factorization_pow (by decide), Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hnotdvd, add_zero]
        have hdiv : (3 ^ p.1 * m) / 3 ^ p.1 = m := Nat.mul_div_cancel_left m (by positivity)
        exact Finset.mem_filter.mpr ⟨hmA, Prod.ext hv_eq (by dsimp [fkey]; rw [hv_eq, hdiv, hmb])⟩
      · intro m1 _ m2 _ h; exact Nat.eq_of_mul_eq_mul_left (by positivity) h
      · intro n hn
        obtain ⟨hnA, hkey⟩ := Finset.mem_filter.mp hn
        have hn' := Finset.mem_Icc.mp (hA hnA)
        have hv_eq : n.factorization 3 = p.1 := congrArg Prod.fst hkey
        have hb_eq : (n / 3 ^ p.1) % 3 = p.2 := by rw [← hv_eq]; exact congrArg Prod.snd hkey
        have hdvd : 3 ^ p.1 ∣ n := by rw [← hv_eq]; exact Nat.ordProj_dvd n 3
        have hmul : 3 ^ p.1 * (n / 3 ^ p.1) = n := Nat.mul_div_cancel' hdvd
        have hm_pos : 1 ≤ n / 3 ^ p.1 := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by positivity)
        have hm_le : n / 3 ^ p.1 ≤ K := (Nat.div_le_self n _).trans hn'.2
        exact ⟨n / 3 ^ p.1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, by rwa [hmul], hb_eq⟩, hmul⟩
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hK_pow : (K : ℝ) ^ (ε / 2) * (K : ℝ) ^ (ε / 2) = (K : ℝ) ^ ε := by
      rw [← Real.rpow_add hK_pos]; ring_nf
    calc ∑ i ∈ R, ‖aZ.aP (χ_of i) A a (((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I)‖ ^ 2
        ≤ (idx.card : ℝ) * ∑ p ∈ idx,
            (C1 * ((K : ℝ) + 3 * (T + 1)) * (K : ℝ) ^ (ε / 2) * ∑ m ∈ piece p.1 p.2, ‖a (3 ^ p.1 * m)‖ ^ 2) :=
          hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpiece) (Nat.cast_nonneg _))
      _ = (idx.card : ℝ) * (C1 * ((K : ℝ) + 3 * (T + 1)) * (K : ℝ) ^ (ε / 2)) *
            ∑ p ∈ idx, ∑ m ∈ piece p.1 p.2, ‖a (3 ^ p.1 * m)‖ ^ 2 := by rw [← Finset.mul_sum]; ring
      _ ≤ (2 * (Clog * (K : ℝ) ^ (ε / 2))) * (C1 * (3 * ((K : ℝ) + (1 : ℕ) * (T + 1))) * (K : ℝ) ^ (ε / 2)) *
            ∑ n ∈ A, ‖a n‖ ^ 2 := by
          have hVmax_le : (Vmax : ℝ) ≤ Clog * (K : ℝ) ^ (ε / 2) := by
            dsimp [Vmax]; push_cast; exact hlog K hK
          have h1 : (idx.card : ℝ) ≤ 2 * (Clog * (K : ℝ) ^ (ε / 2)) :=
            hidx_card.trans (mul_le_mul_of_nonneg_left hVmax_le (by norm_num))
          have h2 : (K : ℝ) + 3 * (T + 1) ≤ 3 * ((K : ℝ) + ((1 : ℕ) : ℝ) * (T + 1)) := by
            push_cast; linarith
          have hG0 : 0 ≤ ∑ n ∈ A, ‖a n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hsum0 : 0 ≤ ∑ p ∈ idx, ∑ m ∈ piece p.1 p.2, ‖a (3 ^ p.1 * m)‖ ^ 2 :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hfac : (idx.card : ℝ) * (C1 * ((K : ℝ) + 3 * (T + 1)) * (K : ℝ) ^ (ε / 2)) ≤
              (2 * (Clog * (K : ℝ) ^ (ε / 2))) * (C1 * (3 * ((K : ℝ) + ((1 : ℕ) : ℝ) * (T + 1))) * (K : ℝ) ^ (ε / 2)) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC1.le) (by positivity))
              (by positivity) (by positivity)
          exact mul_le_mul hfac hG_sum hsum0 (by positivity)
      _ = (6 * Clog * C1) * ((K : ℝ) + ((1 : ℕ) : ℝ) * (T + 1)) *
            ((K : ℝ) ^ (ε / 2) * (K : ℝ) ^ (ε / 2)) * ∑ n ∈ A, ‖a n‖ ^ 2 := by ring
      _ ≤ max C1 (6 * Clog * C1) * ((K : ℝ) + ((1 : ℕ) : ℝ) * (T + 1)) *
            (K : ℝ) ^ ε * ∑ n ∈ A, ‖a n‖ ^ 2 := by
          rw [hK_pow]
          have hG0 : 0 ≤ ∑ n ∈ A, ‖a n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          gcongr; exact le_max_right _ _
  · -- r > 1: every primitive character mod r is nontrivial!
    have hr_gt1 : 1 < r := by omega
    have : NeZero r := ⟨by omega⟩
    have hne1 : ∀ i ∈ R, χ_of i ≠ 1 := by
      intro i hi h1
      have hc := (DirichletCharacter.isPrimitive_def _).mp (hprim i hi)
      rw [h1, DirichletCharacter.conductor_one] at hc
      omega
    let c : ι → OAI.Ostmann.PrimitiveComplexCharacter := fun i =>
      if hi : i ∈ R then
        ⟨r, by omega, χ_of i, hprim i hi, hne1 i hi⟩
      else mod3PrimChar
    have hc_mod : ∀ i ∈ R, (c i).modulus = r := fun i hi => by
      simp only [c, dif_pos hi]
    have hc_sep : ∀ i ∈ R, ∀ j ∈ R, c i = c j → i ≠ j → 1 ≤ |t i - t j| := by
      intro i hi j hj heq hne
      have hχ_eq : χ_of i = χ_of j := by
        simpa only [c, dif_pos hi, dif_pos hj, OAI.Ostmann.PrimitiveComplexCharacter.mk.injEq,
          heq_eq_eq, true_and] using heq
      exact hsep i hi j hj hχ_eq hne
    have hbound := hJO K r hK hr T hT A hA a R c t hc_mod ht hc_sep
    have heq_sum : ∑ i ∈ R, ‖aZ.aP (χ_of i) A a (((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
        ∑ i ∈ R, ‖aZ.aP (c i).character A a (((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
      apply Finset.sum_congr rfl; intro i hi
      have hci : c i = ⟨r, by omega, χ_of i, hprim i hi, hne1 i hi⟩ := dif_pos hi
      generalize hci' : c i = ci
      rw [hci'] at hci; subst hci; rfl
    rw [heq_sum]
    refine hbound.trans ?_
    have hK_le : (K : ℝ) ^ (ε / 2) ≤ (K : ℝ) ^ ε :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hK) (by linarith)
    have hG0 : 0 ≤ ∑ n ∈ A, ‖a n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : C1 ≤ max C1 (6 * Clog * C1) := le_max_left _ _
    gcongr

/-- Helper decomposition of a dyadic Dirichlet polynomial for conductor `r = 1` into `3 * (log_3(2N) + 1)`
    mod-3 pieces and endpoint pieces, together with the exact L² mass bound. -/
private lemma huxley_cond_one_decomp (N : ℕ) (hN : 1 ≤ N)
    (A : Finset ℕ) (hA : A ⊆ Finset.Ioc N (2 * N)) (a : ℕ → ℂ) :
    let Vmax := Nat.log 3 (2 * N) + 1
    let Mv := fun v : ℕ => N / 3 ^ v
    let pieceIoc := fun v b : ℕ => (Finset.Ioc (Mv v) (2 * Mv v)).filter (fun m => 3 ^ v * m ∈ A ∧ m % 3 = b)
    let pieceEnd := fun v : ℕ => ({2 * Mv v + 1} : Finset ℕ).filter (fun m => 3 ^ v * m ∈ A ∧ (3 ^ v * m).factorization 3 = v)
    let idx := (Finset.range Vmax) ×ˢ ({1, 2, 3} : Finset ℕ)
    (∀ (χ : DirichletCharacter ℂ 1) (s : ℂ),
      aZ.aP χ A a s = ∑ p ∈ idx,
        if p.2 = 3 then
          ∑ m ∈ pieceEnd p.1, a (3 ^ p.1 * m) * ((3 ^ p.1 * m : ℕ) : ℂ) ^ (-s)
        else
          ((if p.2 = 1 then (1 : ℂ) else -1) * ((3 ^ p.1 : ℕ) : ℂ) ^ (-s)) *
            aZ.aP mod3PrimChar.character (pieceIoc p.1 p.2) (fun m => a (3 ^ p.1 * m)) s) ∧
    (∑ p ∈ idx, (if p.2 = 3 then ∑ m ∈ pieceEnd p.1, ‖a (3 ^ p.1 * m)‖ ^ 2
        else ∑ m ∈ pieceIoc p.1 p.2, ‖a (3 ^ p.1 * m)‖ ^ 2)) ≤
      ∑ n ∈ A, ‖a n‖ ^ 2 := by
  intro Vmax Mv pieceIoc pieceEnd idx
  let endpt (v : ℕ) : ℕ := 2 * Mv v + 1
  let fkey (n : ℕ) : ℕ × ℕ :=
    let v := n.factorization 3
    let m := n / 3 ^ v
    if m = endpt v then (v, 3) else (v, m % 3)
  have hmaps : ∀ n ∈ A, fkey n ∈ idx := by
    intro n hn
    have hn' := Finset.mem_Ioc.mp (hA hn)
    have hn0 : n ≠ 0 := by omega
    have hdvd : 3 ^ n.factorization 3 ∣ n := Nat.ordProj_dvd n 3
    have hv_lt : n.factorization 3 < Vmax := by
      have hle : 3 ^ n.factorization 3 ≤ 2 * N := (Nat.le_of_dvd (by omega) hdvd).trans hn'.2
      exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) hle)
    dsimp only [fkey]
    split_ifs
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hv_lt, by simp⟩
    · have hnotdvd : ¬ 3 ∣ (n / 3 ^ n.factorization 3) := Nat.not_dvd_ordCompl (by decide) hn0
      have hmod0 : (n / 3 ^ n.factorization 3) % 3 ≠ 0 := fun h0 => hnotdvd (Nat.dvd_of_mod_eq_zero h0)
      have hlt3 : (n / 3 ^ n.factorization 3) % 3 < 3 := Nat.mod_lt _ (by decide)
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr hv_lt, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hquot_range : ∀ n ∈ A, Mv (n.factorization 3) < n / 3 ^ n.factorization 3 ∧
      n / 3 ^ n.factorization 3 ≤ endpt (n.factorization 3) := by
    intro n hn
    have hn' := Finset.mem_Ioc.mp (hA hn)
    set v := n.factorization 3
    have hp3 : 0 < 3 ^ v := by positivity
    have hdvd : 3 ^ v ∣ n := Nat.ordProj_dvd n 3
    have hmul : 3 ^ v * (n / 3 ^ v) = n := Nat.mul_div_cancel' hdvd
    constructor
    · have h1 : N / 3 ^ v * 3 ^ v ≤ N := Nat.div_mul_le_self N (3 ^ v)
      by_contra hle; push Not at hle
      have h2 : n ≤ Mv v * 3 ^ v := by rw [← hmul, mul_comm]; exact Nat.mul_le_mul_right _ hle
      dsimp [Mv] at h2; omega
    · have hlt : N < (Mv v + 1) * 3 ^ v := by
        dsimp [Mv]; rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hp3
      have h2 : 3 ^ v * (n / 3 ^ v) ≤ 2 * N := by rw [hmul]; exact hn'.2
      have h3 : 2 * N < (2 * Mv v + 2) * 3 ^ v := by nlinarith
      have h4 : (n / 3 ^ v) * 3 ^ v < (2 * Mv v + 2) * 3 ^ v := by nlinarith
      have h5 : n / 3 ^ v < 2 * Mv v + 2 := Nat.lt_of_mul_lt_mul_right h4
      dsimp [endpt]; omega
  constructor
  · intro χ s
    have hχ1 : ∀ n ∈ A, χ (n : ZMod 1) = 1 := fun n _ => by
      have h01 : (n : ZMod 1) = 1 := Subsingleton.elim _ _; rw [h01, map_one]
    have hA_eq : aZ.aP χ A a s = ∑ n ∈ A, a n * (n : ℂ) ^ (-s) := by
      unfold aZ.aP; apply Finset.sum_congr rfl; intro n hn; rw [hχ1 n hn, mul_one]
    rw [hA_eq, ← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨_, hb⟩ := Finset.mem_product.mp hp
    by_cases hp3 : p.2 = 3
    · rw [if_pos hp3]
      refine Finset.sum_bij (fun n _ => n / 3 ^ p.1) ?_ ?_ ?_ ?_
      · intro n hn
        obtain ⟨hnA, hkey⟩ := Finset.mem_filter.mp hn
        have hne_end : n / 3 ^ n.factorization 3 = endpt (n.factorization 3) := by
          by_contra hne
          dsimp only [fkey] at hkey; rw [if_neg hne] at hkey
          have h2 := congrArg Prod.snd hkey
          have hlt3 : (n / 3 ^ n.factorization 3) % 3 < 3 := Nat.mod_lt _ (by decide); omega
        dsimp only [fkey] at hkey; rw [if_pos hne_end] at hkey
        have hv_eq : n.factorization 3 = p.1 := congrArg Prod.fst hkey
        have hdvd : 3 ^ p.1 ∣ n := by rw [← hv_eq]; exact Nat.ordProj_dvd n 3
        have hmul : 3 ^ p.1 * (n / 3 ^ p.1) = n := Nat.mul_div_cancel' hdvd
        exact Finset.mem_filter.mpr ⟨Finset.mem_singleton.mpr (by rwa [← hv_eq]), by rwa [hmul], by rwa [hmul]⟩
      · intro n1 hn1 n2 hn2 heq
        have h1 : n1.factorization 3 = p.1 := by
          have hk := (Finset.mem_filter.mp hn1).2
          dsimp only [fkey] at hk; split_ifs at hk <;> exact congrArg Prod.fst hk
        have h2 : n2.factorization 3 = p.1 := by
          have hk := (Finset.mem_filter.mp hn2).2
          dsimp only [fkey] at hk; split_ifs at hk <;> exact congrArg Prod.fst hk
        have hm1 : 3 ^ p.1 * (n1 / 3 ^ p.1) = n1 := Nat.mul_div_cancel' (by rw [← h1]; exact Nat.ordProj_dvd n1 3)
        have hm2 : 3 ^ p.1 * (n2 / 3 ^ p.1) = n2 := Nat.mul_div_cancel' (by rw [← h2]; exact Nat.ordProj_dvd n2 3)
        rw [← hm1, ← hm2, heq]
      · intro m hm
        obtain ⟨hm_sing, hmA, hmv⟩ := Finset.mem_filter.mp hm
        have hm_eq : m = endpt p.1 := Finset.mem_singleton.mp hm_sing
        have hdiv : (3 ^ p.1 * m) / 3 ^ p.1 = m := Nat.mul_div_cancel_left m (by positivity)
        refine ⟨3 ^ p.1 * m, Finset.mem_filter.mpr ⟨hmA, ?_⟩, hdiv⟩
        dsimp only [fkey]; rw [hmv, hdiv, if_pos hm_eq]; exact Prod.ext rfl hp3.symm
      · intro n hn
        have h1 : n.factorization 3 = p.1 := by
          have hk := (Finset.mem_filter.mp hn).2
          dsimp only [fkey] at hk; split_ifs at hk <;> exact congrArg Prod.fst hk
        have hm1 : 3 ^ p.1 * (n / 3 ^ p.1) = n := Nat.mul_div_cancel' (by rw [← h1]; exact Nat.ordProj_dvd n 3)
        rw [hm1]
    · rw [if_neg hp3]
      have hb12 : p.2 = 1 ∨ p.2 = 2 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb; omega
      unfold aZ.aP; rw [Finset.mul_sum]
      refine Finset.sum_bij (fun n _ => n / 3 ^ p.1) ?_ ?_ ?_ ?_
      · intro n hn
        obtain ⟨hnA, hkey⟩ := Finset.mem_filter.mp hn
        have hne_end : n / 3 ^ n.factorization 3 ≠ endpt (n.factorization 3) := by
          intro heq; dsimp only [fkey] at hkey; rw [if_pos heq] at hkey
          exact hp3 (congrArg Prod.snd hkey).symm
        dsimp only [fkey] at hkey; rw [if_neg hne_end] at hkey
        have hv_eq : n.factorization 3 = p.1 := congrArg Prod.fst hkey
        have hb_eq : (n / 3 ^ p.1) % 3 = p.2 := by rw [← hv_eq]; exact congrArg Prod.snd hkey
        have hdvd : 3 ^ p.1 ∣ n := by rw [← hv_eq]; exact Nat.ordProj_dvd n 3
        have hmul : 3 ^ p.1 * (n / 3 ^ p.1) = n := Nat.mul_div_cancel' hdvd
        have hrng := hquot_range n hnA; rw [hv_eq] at hrng hne_end
        have hm_le : n / 3 ^ p.1 ≤ 2 * Mv p.1 := by dsimp [endpt] at hrng hne_end; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hrng.1, hm_le⟩, by rwa [hmul], hb_eq⟩
      · intro n1 hn1 n2 hn2 heq
        have h1 : n1.factorization 3 = p.1 := by
          have hk := (Finset.mem_filter.mp hn1).2
          dsimp only [fkey] at hk; split_ifs at hk <;> exact congrArg Prod.fst hk
        have h2 : n2.factorization 3 = p.1 := by
          have hk := (Finset.mem_filter.mp hn2).2
          dsimp only [fkey] at hk; split_ifs at hk <;> exact congrArg Prod.fst hk
        have hm1 : 3 ^ p.1 * (n1 / 3 ^ p.1) = n1 := Nat.mul_div_cancel' (by rw [← h1]; exact Nat.ordProj_dvd n1 3)
        have hm2 : 3 ^ p.1 * (n2 / 3 ^ p.1) = n2 := Nat.mul_div_cancel' (by rw [← h2]; exact Nat.ordProj_dvd n2 3)
        rw [← hm1, ← hm2, heq]
      · intro m hm
        obtain ⟨hm_ioc, hmA, hmb⟩ := Finset.mem_filter.mp hm
        have hm' := Finset.mem_Ioc.mp hm_ioc
        have hnotdvd : ¬ 3 ∣ m := by intro hd; have := Nat.mod_eq_zero_of_dvd hd; omega
        have hv_eq : (3 ^ p.1 * m).factorization 3 = p.1 := by
          rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
            Nat.Prime.factorization_pow (by decide), Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hnotdvd, add_zero]
        have hdiv : (3 ^ p.1 * m) / 3 ^ p.1 = m := Nat.mul_div_cancel_left m (by positivity)
        have hne_end : m ≠ endpt p.1 := by dsimp [endpt]; omega
        refine ⟨3 ^ p.1 * m, Finset.mem_filter.mpr ⟨hmA, ?_⟩, hdiv⟩
        dsimp only [fkey]; rw [hv_eq, hdiv, if_neg hne_end, hmb]
      · intro n hn
        obtain ⟨hnA, hkey⟩ := Finset.mem_filter.mp hn
        have hne_end : n / 3 ^ n.factorization 3 ≠ endpt (n.factorization 3) := by
          intro heq; dsimp only [fkey] at hkey; rw [if_pos heq] at hkey
          exact hp3 (congrArg Prod.snd hkey).symm
        dsimp only [fkey] at hkey; rw [if_neg hne_end] at hkey
        have hv_eq : n.factorization 3 = p.1 := congrArg Prod.fst hkey
        have hb_eq : (n / 3 ^ p.1) % 3 = p.2 := by rw [← hv_eq]; exact congrArg Prod.snd hkey
        have hdvd : 3 ^ p.1 ∣ n := by rw [← hv_eq]; exact Nat.ordProj_dvd n 3
        have hmul : 3 ^ p.1 * (n / 3 ^ p.1) = n := Nat.mul_div_cancel' hdvd
        have hmod3 := mod3Char_eval_nat (n / 3 ^ p.1) (by rw [hb_eq]; exact hb12)
        rw [hb_eq] at hmod3
        change _ = ((if p.2 = 1 then (1 : ℂ) else -1) * ((3 ^ p.1 : ℕ) : ℂ) ^ (-s)) *
          (a (3 ^ p.1 * (n / 3 ^ p.1)) * mod3DirichletChar ((n / 3 ^ p.1 : ℕ) : ZMod 3) *
            ((n / 3 ^ p.1 : ℕ) : ℂ) ^ (-s))
        rw [hmul, hmod3]
        have hsq1 : (if p.2 = 1 then (1 : ℂ) else -1) * (if p.2 = 1 then (1 : ℂ) else -1) = 1 := by
          split_ifs <;> norm_num
        have hcpow : ((3 ^ p.1 : ℕ) : ℂ) ^ (-s) * ((n / 3 ^ p.1 : ℕ) : ℂ) ^ (-s) = (n : ℂ) ^ (-s) := by
          rw [← Complex.natCast_mul_natCast_cpow, ← Nat.cast_mul, hmul]
        calc a n * (n : ℂ) ^ (-s)
            = 1 * a n * ((3 ^ p.1 : ℕ) : ℂ) ^ (-s) * ((n / 3 ^ p.1 : ℕ) : ℂ) ^ (-s) := by
              rw [one_mul, mul_assoc, hcpow]
          _ = ((if p.2 = 1 then (1 : ℂ) else -1) * ((3 ^ p.1 : ℕ) : ℂ) ^ (-s)) *
                (a n * (if p.2 = 1 then (1 : ℂ) else -1) * ((n / 3 ^ p.1 : ℕ) : ℂ) ^ (-s)) := by
              linear_combination - a n * ((3 ^ p.1 : ℕ) : ℂ) ^ (-s) * ((n / 3 ^ p.1 : ℕ) : ℂ) ^ (-s) * hsq1
  · rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨_, hb⟩ := Finset.mem_product.mp hp
    by_cases hp3 : p.2 = 3
    · rw [if_pos hp3]; refine le_of_eq ?_
      refine Finset.sum_bij (fun m _ => 3 ^ p.1 * m) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro m hm
        obtain ⟨hm_sing, hmA, hmv⟩ := Finset.mem_filter.mp hm
        have hm_eq : m = endpt p.1 := Finset.mem_singleton.mp hm_sing
        have hdiv : (3 ^ p.1 * m) / 3 ^ p.1 = m := Nat.mul_div_cancel_left m (by positivity)
        exact Finset.mem_filter.mpr ⟨hmA, by dsimp only [fkey]; rw [hmv, hdiv, if_pos hm_eq]; exact Prod.ext rfl hp3.symm⟩
      · intro m1 _ m2 _ h; exact Nat.eq_of_mul_eq_mul_left (by positivity) h
      · intro n hn
        obtain ⟨hnA, hkey⟩ := Finset.mem_filter.mp hn
        have hne_end : n / 3 ^ n.factorization 3 = endpt (n.factorization 3) := by
          by_contra hne; dsimp only [fkey] at hkey; rw [if_neg hne] at hkey
          have h2 := congrArg Prod.snd hkey
          have hlt3 : (n / 3 ^ n.factorization 3) % 3 < 3 := Nat.mod_lt _ (by decide); omega
        dsimp only [fkey] at hkey; rw [if_pos hne_end] at hkey
        have hv_eq : n.factorization 3 = p.1 := congrArg Prod.fst hkey
        have hmul : 3 ^ p.1 * (n / 3 ^ p.1) = n := Nat.mul_div_cancel' (by rw [← hv_eq]; exact Nat.ordProj_dvd n 3)
        exact ⟨n / 3 ^ p.1, Finset.mem_filter.mpr ⟨Finset.mem_singleton.mpr (by rwa [← hv_eq]), by rwa [hmul], by rwa [hmul]⟩, hmul⟩
    · rw [if_neg hp3]
      have hb12 : p.2 = 1 ∨ p.2 = 2 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb; omega
      refine le_of_eq ?_
      refine Finset.sum_bij (fun m _ => 3 ^ p.1 * m) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro m hm
        obtain ⟨hm_ioc, hmA, hmb⟩ := Finset.mem_filter.mp hm
        have hm' := Finset.mem_Ioc.mp hm_ioc
        have hnotdvd : ¬ 3 ∣ m := by intro hd; have := Nat.mod_eq_zero_of_dvd hd; omega
        have hv_eq : (3 ^ p.1 * m).factorization 3 = p.1 := by
          rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
            Nat.Prime.factorization_pow (by decide), Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hnotdvd, add_zero]
        have hdiv : (3 ^ p.1 * m) / 3 ^ p.1 = m := Nat.mul_div_cancel_left m (by positivity)
        have hne_end : m ≠ endpt p.1 := by dsimp [endpt]; omega
        exact Finset.mem_filter.mpr ⟨hmA, by dsimp only [fkey]; rw [hv_eq, hdiv, if_neg hne_end, hmb]⟩
      · intro m1 _ m2 _ h; exact Nat.eq_of_mul_eq_mul_left (by positivity) h
      · intro n hn
        obtain ⟨hnA, hkey⟩ := Finset.mem_filter.mp hn
        have hne_end : n / 3 ^ n.factorization 3 ≠ endpt (n.factorization 3) := by
          intro heq; dsimp only [fkey] at hkey; rw [if_pos heq] at hkey
          exact hp3 (congrArg Prod.snd hkey).symm
        dsimp only [fkey] at hkey; rw [if_neg hne_end] at hkey
        have hv_eq : n.factorization 3 = p.1 := congrArg Prod.fst hkey
        have hb_eq : (n / 3 ^ p.1) % 3 = p.2 := by rw [← hv_eq]; exact congrArg Prod.snd hkey
        have hmul : 3 ^ p.1 * (n / 3 ^ p.1) = n := Nat.mul_div_cancel' (by rw [← hv_eq]; exact Nat.ordProj_dvd n 3)
        have hrng := hquot_range n hnA; rw [hv_eq] at hrng hne_end
        have hm_le : n / 3 ^ p.1 ≤ 2 * Mv p.1 := by dsimp [endpt] at hrng hne_end; omega
        exact ⟨n / 3 ^ p.1, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hrng.1, hm_le⟩, by rwa [hmul], hb_eq⟩, hmul⟩

/-- Conductor `r = 1` branch of the unified Huxley bound, separated to keep proof heartbeats small. -/
private lemma huxley_cond_one (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ T : ℝ, 1 ≤ T →
      ∀ A : Finset ℕ, A ⊆ Finset.Ioc N (2 * N) → ∀ a : ℕ → ℂ,
      ∀ {ι : Type} [DecidableEq ι] (R : Finset ι) (χ_of : ι → DirichletCharacter ℂ 1) (t : ι → ℝ),
      (∀ i ∈ R, (χ_of i).IsPrimitive) →
      (∀ i ∈ R, |t i| ≤ T) →
      (∀ i ∈ R, ∀ j ∈ R, χ_of i = χ_of j → i ≠ j → 1 ≤ |t i - t j|) →
      let D : ℝ := ((1 : ℕ) : ℝ) * (T + 1)
      let G : ℝ := ∑ n ∈ A, ‖a n‖ ^ 2
      (∑ i ∈ R, ‖aZ.aP (χ_of i) A a (((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I)‖ ^ 2) ≤
        C * ((N : ℝ) * D) ^ (2 * ε) *
          ((N : ℝ) * G + ((N : ℝ) * D) ^ (1 / 3 : ℝ) * G * (R.card : ℝ) ^ (2 / 3 : ℝ)) := by
  obtain ⟨C1, hC1, hW8⟩ := aZ.qv.W8 (ε / 2) (by linarith) (by linarith)
  obtain ⟨Clog, hClog, hlog⟩ := log_two_mul_le_rpow ε hε
  refine ⟨3 * Clog * (3 * C1 + 3), by positivity, ?_⟩
  intro N hN T hT A hA a ι _ R χ_of t hprim ht hsep D G
  set Vmax := Nat.log 3 (2 * N) + 1
  let Mv (v : ℕ) : ℕ := N / 3 ^ v
  let pieceIoc (v : ℕ) (b : ℕ) : Finset ℕ :=
    (Finset.Ioc (Mv v) (2 * Mv v)).filter (fun m => 3 ^ v * m ∈ A ∧ m % 3 = b)
  let pieceEnd (v : ℕ) : Finset ℕ :=
    ({2 * Mv v + 1} : Finset ℕ).filter (fun m => 3 ^ v * m ∈ A ∧ (3 ^ v * m).factorization 3 = v)
  let idx := (Finset.range Vmax) ×ˢ ({1, 2, 3} : Finset ℕ)
  have hidx_card : (idx.card : ℝ) ≤ 3 * (Vmax : ℝ) := by
    have hc : idx.card ≤ 3 * Vmax := by
      rw [Finset.card_product, Finset.card_range]
      have h3 : ({1, 2, 3} : Finset ℕ).card = 3 := by decide
      rw [h3]; ring_nf; exact le_rfl
    exact_mod_cast hc
  let termVal (p : ℕ × ℕ) (i : ι) : ℂ :=
    let s : ℂ := ((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I
    if p.2 = 3 then
      ∑ m ∈ pieceEnd p.1, a (3 ^ p.1 * m) * ((3 ^ p.1 * m : ℕ) : ℂ) ^ (-s)
    else
      ((if p.2 = 1 then (1 : ℂ) else -1) * ((3 ^ p.1 : ℕ) : ℂ) ^ (-s)) *
        aZ.aP mod3PrimChar.character (pieceIoc p.1 p.2) (fun m => a (3 ^ p.1 * m)) s
  let Gp (p : ℕ × ℕ) : ℝ :=
    if p.2 = 3 then ∑ m ∈ pieceEnd p.1, ‖a (3 ^ p.1 * m)‖ ^ 2
    else ∑ m ∈ pieceIoc p.1 p.2, ‖a (3 ^ p.1 * m)‖ ^ 2
  obtain ⟨hdecomp_raw, hGp_sum⟩ := huxley_cond_one_decomp N hN A hA a
  have hdecomp : ∀ i ∈ R,
      aZ.aP (χ_of i) A a (((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I) =
      ∑ p ∈ idx, termVal p i := fun i _ => hdecomp_raw (χ_of i) _
  have hD_ge2 : (2 : ℝ) ≤ D := by dsimp [D]; push_cast; linarith
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hND_ge1 : (1 : ℝ) ≤ (N : ℝ) * D := by nlinarith
  -- Bound each piece p ∈ idx
  have hpiece_bound : ∀ p ∈ idx,
      ∑ i ∈ R, ‖termVal p i‖ ^ 2 ≤
        (3 * C1 + 3) * ((N : ℝ) * D) ^ ε *
          ((N : ℝ) * Gp p + ((N : ℝ) * D) ^ (1 / 3 : ℝ) * Gp p * (R.card : ℝ) ^ (2 / 3 : ℝ)) := by
    intro p hp
    obtain ⟨_, hb⟩ := Finset.mem_product.mp hp
    dsimp only [termVal, Gp]
    by_cases hp3 : p.2 = 3
    · simp only [hp3, ↓reduceIte]
      have hcard1 : (pieceEnd p.1).card ≤ 1 :=
        (Finset.card_filter_le _ _).trans (by simp)
      have hsingle : ∀ i ∈ R,
          ‖∑ m ∈ pieceEnd p.1, a (3 ^ p.1 * m) *
            ((3 ^ p.1 * m : ℕ) : ℂ) ^ (-(((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I))‖ ^ 2 ≤
          ∑ m ∈ pieceEnd p.1, ‖a (3 ^ p.1 * m)‖ ^ 2 := by
        intro i _
        refine (aZ.azc (pieceEnd p.1) _).trans ?_
        have hc1 : ((pieceEnd p.1).card : ℝ) ≤ 1 := by exact_mod_cast hcard1
        have hsum_eq : ∑ m ∈ pieceEnd p.1, ‖a (3 ^ p.1 * m) *
            ((3 ^ p.1 * m : ℕ) : ℂ) ^ (-(((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I))‖ ^ 2 =
            ∑ m ∈ pieceEnd p.1, ‖a (3 ^ p.1 * m)‖ ^ 2 := by
          apply Finset.sum_congr rfl; intro m hm
          have hm_pos : 0 < 3 ^ p.1 * m := by
            have h1 := (Finset.mem_filter.mp hm).2.1
            have h2 := Finset.mem_Ioc.mp (hA h1); omega
          rw [norm_mul, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hm_pos.ne')]
          have hlog_p : Complex.log ((3 ^ p.1 * m : ℕ) : ℂ) = (Real.log ((3 ^ p.1 * m : ℕ) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_natCast, Complex.ofReal_log (by positivity)]
          rw [hlog_p, show (Real.log ((3 ^ p.1 * m : ℕ) : ℝ) : ℂ) *
              -(((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I) =
              ((-(Real.log ((3 ^ p.1 * m : ℕ) : ℝ) * (2 * Real.pi * t i)) : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [hsum_eq]
        exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) hc1
      set Ge := ∑ m ∈ pieceEnd p.1, ‖a (3 ^ p.1 * m)‖ ^ 2
      have hGe0 : 0 ≤ Ge := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hR_le : (R.card : ℝ) ≤ 3 * D := by
        have := card_separated_le (by decide : 1 ≤ 1) hT R χ_of t ht hsep
        dsimp [D]; simpa using this
      have hR_split : (R.card : ℝ) ≤ 3 * ((N : ℝ) * D) ^ (1 / 3 : ℝ) * (R.card : ℝ) ^ (2 / 3 : ℝ) := by
        by_cases hR0 : R.card = 0
        · rw [hR0, Nat.cast_zero, Real.zero_rpow (by norm_num), mul_zero]
        · have hR_pos : (0 : ℝ) < (R.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hR0
          have h1 : (R.card : ℝ) = (R.card : ℝ) ^ (1 / 3 : ℝ) * (R.card : ℝ) ^ (2 / 3 : ℝ) := by
            rw [← Real.rpow_add hR_pos]; norm_num
          have h2 : (R.card : ℝ) ^ (1 / 3 : ℝ) ≤ (3 * ((N : ℝ) * D)) ^ (1 / 3 : ℝ) := by
            apply Real.rpow_le_rpow hR_pos.le _ (by norm_num)
            have : D ≤ (N : ℝ) * D := le_mul_of_one_le_left (by positivity) hN_ge1
            linarith
          have h3 : (3 : ℝ) ^ (1 / 3 : ℝ) ≤ 3 := by
            calc (3 : ℝ) ^ (1 / 3 : ℝ) ≤ (3 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 3 := Real.rpow_one 3
          rw [Real.mul_rpow (by norm_num) (by positivity)] at h2
          nth_rw 1 [h1]
          have h2' : (R.card : ℝ) ^ (1 / 3 : ℝ) ≤ 3 * ((N : ℝ) * D) ^ (1 / 3 : ℝ) :=
            h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
          exact mul_le_mul_of_nonneg_right h2' (Real.rpow_nonneg hR_pos.le _)
      have hNDε : 1 ≤ ((N : ℝ) * D) ^ ε := Real.one_le_rpow hND_ge1 hε.le
      calc ∑ i ∈ R, ‖∑ m ∈ pieceEnd p.1, a (3 ^ p.1 * m) *
            ((3 ^ p.1 * m : ℕ) : ℂ) ^ (-(((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I))‖ ^ 2
          ≤ ∑ _i ∈ R, Ge := Finset.sum_le_sum hsingle
        _ = (R.card : ℝ) * Ge := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 * ((N : ℝ) * D) ^ (1 / 3 : ℝ) * (R.card : ℝ) ^ (2 / 3 : ℝ)) * Ge :=
            mul_le_mul_of_nonneg_right hR_split hGe0
        _ = 3 * (((N : ℝ) * D) ^ (1 / 3 : ℝ) * Ge * (R.card : ℝ) ^ (2 / 3 : ℝ)) := by ring
        _ ≤ (3 * C1 + 3) * ((N : ℝ) * D) ^ ε *
              ((N : ℝ) * Ge + ((N : ℝ) * D) ^ (1 / 3 : ℝ) * Ge * (R.card : ℝ) ^ (2 / 3 : ℝ)) := by
            have h3le : 3 ≤ (3 * C1 + 3) * ((N : ℝ) * D) ^ ε := by nlinarith
            have hnn1 : 0 ≤ (N : ℝ) * Ge := by positivity
            have hnn2 : 0 ≤ ((N : ℝ) * D) ^ (1 / 3 : ℝ) * Ge * (R.card : ℝ) ^ (2 / 3 : ℝ) := by positivity
            nlinarith
    · simp only [hp3, ↓reduceIte]
      by_cases hM0 : Mv p.1 = 0
      · have hempty : pieceIoc p.1 p.2 = ∅ := by
          dsimp [pieceIoc]; rw [hM0]; simp
        simp only [hempty, aZ.aP, Finset.sum_empty, mul_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
          Finset.sum_const_zero]
        positivity
      · have hM1 : 1 ≤ Mv p.1 := Nat.one_le_iff_ne_zero.mpr hM0
        have hM_le_N : (Mv p.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N (3 ^ p.1)
        have hsep3 : ∀ i ∈ R, ∀ j ∈ R,
            (fun _ : ι => mod3PrimChar) i = (fun _ : ι => mod3PrimChar) j → i ≠ j → 1 ≤ |t i - t j| :=
          fun i hi j hj _ hne => hsep i hi j hj (Subsingleton.elim _ _) hne
        have hW := hW8 (Mv p.1) 3 hM1 (by decide) T hT (pieceIoc p.1 p.2)
          (Finset.filter_subset _ _) (fun m => a (3 ^ p.1 * m)) R (fun _ => mod3PrimChar) t
          (fun _ _ => rfl) ht hsep3
        dsimp only at hW
        have hnorm_eq : ∑ i ∈ R,
            ‖((if p.2 = 1 then (1 : ℂ) else -1) *
                ((3 ^ p.1 : ℕ) : ℂ) ^ (-(((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I))) *
              aZ.aP mod3PrimChar.character (pieceIoc p.1 p.2) (fun m => a (3 ^ p.1 * m))
                (((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
            ∑ i ∈ R, ‖aZ.aP mod3PrimChar.character (pieceIoc p.1 p.2) (fun m => a (3 ^ p.1 * m))
              (((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
          apply Finset.sum_congr rfl; intro i _
          rw [norm_mul, norm_mul]
          have hn1 : ‖(if p.2 = 1 then (1 : ℂ) else -1)‖ = 1 := by split_ifs <;> simp
          have hn2 : ‖((3 ^ p.1 : ℕ) : ℂ) ^ (-(((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I))‖ = 1 := by
            rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by positivity))]
            have hlog_p : Complex.log ((3 ^ p.1 : ℕ) : ℂ) = (Real.log ((3 ^ p.1 : ℕ) : ℝ) : ℂ) := by
              rw [← Complex.ofReal_natCast, Complex.ofReal_log (by positivity)]
            rw [hlog_p, show (Real.log ((3 ^ p.1 : ℕ) : ℝ) : ℂ) *
                -(((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I) =
                ((-(Real.log ((3 ^ p.1 : ℕ) : ℝ) * (2 * Real.pi * t i)) : ℝ) : ℂ) * Complex.I by
                push_cast; ring, Complex.norm_exp_ofReal_mul_I]
          rw [hn1, hn2, mul_one, one_mul]
        rw [hnorm_eq]
        refine hW.trans ?_
        set G0 := ∑ m ∈ pieceIoc p.1 p.2, ‖a (3 ^ p.1 * m)‖ ^ 2
        have hG0 : 0 ≤ G0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hD3 : (Mv p.1 : ℝ) * ((3 : ℕ) * (T + 1)) ≤ 3 * ((N : ℝ) * D) := by
          dsimp [D]; push_cast; nlinarith
        have hpow1 : ((Mv p.1 : ℝ) * ((3 : ℕ) * (T + 1))) ^ (2 * (ε / 2)) ≤
            3 ^ ε * ((N : ℝ) * D) ^ ε := by
          rw [show 2 * (ε / 2) = ε by ring, ← Real.mul_rpow (by norm_num) (by positivity)]
          exact Real.rpow_le_rpow (by positivity) hD3 hε.le
        have h3ε : (3 : ℝ) ^ ε ≤ 3 ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hε1
        have h3_13 : ((Mv p.1 : ℝ) * ((3 : ℕ) * (T + 1))) ^ (1 / 3 : ℝ) ≤
            3 ^ (1 / 3 : ℝ) * ((N : ℝ) * D) ^ (1 / 3 : ℝ) := by
          rw [← Real.mul_rpow (by norm_num) (by positivity)]
          exact Real.rpow_le_rpow (by positivity) hD3 (by norm_num)
        have h3prod : (3 : ℝ) ^ (1 / 2 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ) ≤ 3 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
          calc (3 : ℝ) ^ ((1 / 2 : ℝ) + 1 / 3) ≤ (3 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 3 := Real.rpow_one 3
        have h3_13_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
        have hinner : (Mv p.1 : ℝ) * G0 +
            ((Mv p.1 : ℝ) * ((3 : ℕ) * (T + 1))) ^ (1 / 3 : ℝ) * G0 * (R.card : ℝ) ^ (2 / 3 : ℝ) ≤
            3 ^ (1 / 3 : ℝ) * ((N : ℝ) * G0 + ((N : ℝ) * D) ^ (1 / 3 : ℝ) * G0 * (R.card : ℝ) ^ (2 / 3 : ℝ)) := by
          have hA1 : (Mv p.1 : ℝ) * G0 ≤ 3 ^ (1 / 3 : ℝ) * ((N : ℝ) * G0) := by
            have : (Mv p.1 : ℝ) * G0 ≤ (N : ℝ) * G0 := mul_le_mul_of_nonneg_right hM_le_N hG0
            nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hG0]
          have hA2 : ((Mv p.1 : ℝ) * ((3 : ℕ) * (T + 1))) ^ (1 / 3 : ℝ) * G0 * (R.card : ℝ) ^ (2 / 3 : ℝ) ≤
              3 ^ (1 / 3 : ℝ) * (((N : ℝ) * D) ^ (1 / 3 : ℝ) * G0 * (R.card : ℝ) ^ (2 / 3 : ℝ)) := by
            calc ((Mv p.1 : ℝ) * ((3 : ℕ) * (T + 1))) ^ (1 / 3 : ℝ) * G0 * (R.card : ℝ) ^ (2 / 3 : ℝ)
                ≤ (3 ^ (1 / 3 : ℝ) * ((N : ℝ) * D) ^ (1 / 3 : ℝ)) * G0 * (R.card : ℝ) ^ (2 / 3 : ℝ) := by
                  gcongr
              _ = 3 ^ (1 / 3 : ℝ) * (((N : ℝ) * D) ^ (1 / 3 : ℝ) * G0 * (R.card : ℝ) ^ (2 / 3 : ℝ)) := by ring
          linarith
        have hfac_le : C1 * (((Mv p.1 : ℝ) * ((3 : ℕ) * (T + 1))) ^ (2 * (ε / 2))) * (3 : ℝ) ^ (1 / 3 : ℝ) ≤
            (3 * C1 + 3) * ((N : ℝ) * D) ^ ε := by
          calc C1 * (((Mv p.1 : ℝ) * ((3 : ℕ) * (T + 1))) ^ (2 * (ε / 2))) * (3 : ℝ) ^ (1 / 3 : ℝ)
              ≤ C1 * ((3 : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) * D) ^ ε) * (3 : ℝ) ^ (1 / 3 : ℝ) := by
                have h1 := hpow1.trans (mul_le_mul_of_nonneg_right h3ε (by positivity))
                gcongr
            _ = C1 * ((3 : ℝ) ^ (1 / 2 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ)) * ((N : ℝ) * D) ^ ε := by ring
            _ ≤ C1 * 3 * ((N : ℝ) * D) ^ ε := by gcongr
            _ ≤ (3 * C1 + 3) * ((N : ℝ) * D) ^ ε := by nlinarith [Real.rpow_nonneg (by positivity : 0 ≤ (N : ℝ) * D) ε]
        calc C1 * (((Mv p.1 : ℝ) * ((3 : ℕ) * (T + 1))) ^ (2 * (ε / 2))) *
              ((Mv p.1 : ℝ) * G0 +
                ((Mv p.1 : ℝ) * ((3 : ℕ) * (T + 1))) ^ (1 / 3 : ℝ) * G0 * (R.card : ℝ) ^ (2 / 3 : ℝ))
            ≤ C1 * (((Mv p.1 : ℝ) * ((3 : ℕ) * (T + 1))) ^ (2 * (ε / 2))) *
                ((3 : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) * G0 + ((N : ℝ) * D) ^ (1 / 3 : ℝ) * G0 * (R.card : ℝ) ^ (2 / 3 : ℝ))) :=
              mul_le_mul_of_nonneg_left hinner (by positivity)
          _ = (C1 * (((Mv p.1 : ℝ) * ((3 : ℕ) * (T + 1))) ^ (2 * (ε / 2))) * (3 : ℝ) ^ (1 / 3 : ℝ)) *
                ((N : ℝ) * G0 + ((N : ℝ) * D) ^ (1 / 3 : ℝ) * G0 * (R.card : ℝ) ^ (2 / 3 : ℝ)) := by ring
          _ ≤ (3 * C1 + 3) * ((N : ℝ) * D) ^ ε *
                ((N : ℝ) * G0 + ((N : ℝ) * D) ^ (1 / 3 : ℝ) * G0 * (R.card : ℝ) ^ (2 / 3 : ℝ)) :=
              mul_le_mul_of_nonneg_right hfac_le (by positivity)
  -- Combine via Cauchy-Schwarz over idx!
  have hcs : ∑ i ∈ R, ‖aZ.aP (χ_of i) A a (((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤
      (idx.card : ℝ) * ∑ p ∈ idx, ∑ i ∈ R, ‖termVal p i‖ ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum; intro i hi
    rw [hdecomp i hi]; exact aZ.azc idx (fun p => termVal p i)
  have hidx_le : (idx.card : ℝ) ≤ 3 * Clog * ((N : ℝ) * D) ^ ε := by
    have h1 : (Vmax : ℝ) ≤ Clog * (N : ℝ) ^ ε := by dsimp [Vmax]; push_cast; exact hlog N hN
    have h2 : (N : ℝ) ^ ε ≤ ((N : ℝ) * D) ^ ε :=
      Real.rpow_le_rpow (Nat.cast_nonneg N) (le_mul_of_one_le_right (Nat.cast_nonneg N) (by linarith)) hε.le
    calc (idx.card : ℝ) ≤ 3 * (Vmax : ℝ) := hidx_card
      _ ≤ 3 * (Clog * (N : ℝ) ^ ε) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 3 * (Clog * ((N : ℝ) * D) ^ ε) := by gcongr
      _ = 3 * Clog * ((N : ℝ) * D) ^ ε := by ring
  have hND2ε : ((N : ℝ) * D) ^ ε * ((N : ℝ) * D) ^ ε = ((N : ℝ) * D) ^ (2 * ε) := by
    rw [← Real.rpow_add (by positivity)]; ring_nf
  calc ∑ i ∈ R, ‖aZ.aP (χ_of i) A a (((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I)‖ ^ 2
      ≤ (idx.card : ℝ) * ∑ p ∈ idx,
          ((3 * C1 + 3) * ((N : ℝ) * D) ^ ε *
            ((N : ℝ) * Gp p + ((N : ℝ) * D) ^ (1 / 3 : ℝ) * Gp p * (R.card : ℝ) ^ (2 / 3 : ℝ))) :=
        hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpiece_bound) (Nat.cast_nonneg _))
    _ = (idx.card : ℝ) * ((3 * C1 + 3) * ((N : ℝ) * D) ^ ε) *
          ((N : ℝ) + ((N : ℝ) * D) ^ (1 / 3 : ℝ) * (R.card : ℝ) ^ (2 / 3 : ℝ)) * ∑ p ∈ idx, Gp p := by
        have hfact : ∀ p : ℕ × ℕ,
            (3 * C1 + 3) * ((N : ℝ) * D) ^ ε *
              ((N : ℝ) * Gp p + ((N : ℝ) * D) ^ (1 / 3 : ℝ) * Gp p * (R.card : ℝ) ^ (2 / 3 : ℝ)) =
            ((3 * C1 + 3) * ((N : ℝ) * D) ^ ε *
              ((N : ℝ) + ((N : ℝ) * D) ^ (1 / 3 : ℝ) * (R.card : ℝ) ^ (2 / 3 : ℝ))) * Gp p := fun p => by ring
        simp_rw [hfact]; rw [← Finset.mul_sum]; ring
    _ ≤ (3 * Clog * ((N : ℝ) * D) ^ ε) * ((3 * C1 + 3) * ((N : ℝ) * D) ^ ε) *
          ((N : ℝ) + ((N : ℝ) * D) ^ (1 / 3 : ℝ) * (R.card : ℝ) ^ (2 / 3 : ℝ)) * G := by
        have hGp0 : 0 ≤ ∑ p ∈ idx, Gp p := Finset.sum_nonneg fun p _ => by
          dsimp only [Gp]; split_ifs <;> exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hstep1 : (idx.card : ℝ) * ((3 * C1 + 3) * ((N : ℝ) * D) ^ ε) *
            ((N : ℝ) + ((N : ℝ) * D) ^ (1 / 3 : ℝ) * (R.card : ℝ) ^ (2 / 3 : ℝ)) ≤
            (3 * Clog * ((N : ℝ) * D) ^ ε) * ((3 * C1 + 3) * ((N : ℝ) * D) ^ ε) *
            ((N : ℝ) + ((N : ℝ) * D) ^ (1 / 3 : ℝ) * (R.card : ℝ) ^ (2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hidx_le (by positivity)) (by positivity)
        exact mul_le_mul hstep1 hGp_sum hGp0 (by positivity)
    _ = (3 * Clog * (3 * C1 + 3)) * ((N : ℝ) * D) ^ (2 * ε) *
          ((N : ℝ) * G + ((N : ℝ) * D) ^ (1 / 3 : ℝ) * G * (R.card : ℝ) ^ (2 / 3 : ℝ)) := by
        rw [← hND2ε]; ring

/-- Unified Huxley bound (`aZ.qv.W8`) covering ALL conductors `r ≥ 1`, including `r = 1` via mod-3 twisting. -/
theorem huxley_all_cond (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ N r : ℕ, 1 ≤ N → 1 ≤ r → ∀ T : ℝ, 1 ≤ T →
      ∀ A : Finset ℕ, A ⊆ Finset.Ioc N (2 * N) → ∀ a : ℕ → ℂ,
      ∀ {ι : Type} [DecidableEq ι] (R : Finset ι) (χ_of : ι → DirichletCharacter ℂ r) (t : ι → ℝ),
      (∀ i ∈ R, (χ_of i).IsPrimitive) →
      (∀ i ∈ R, |t i| ≤ T) →
      (∀ i ∈ R, ∀ j ∈ R, χ_of i = χ_of j → i ≠ j → 1 ≤ |t i - t j|) →
      let D : ℝ := (r : ℝ) * (T + 1)
      let G : ℝ := ∑ n ∈ A, ‖a n‖ ^ 2
      (∑ i ∈ R, ‖aZ.aP (χ_of i) A a (((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I)‖ ^ 2) ≤
        C * ((N : ℝ) * D) ^ (2 * ε) *
          ((N : ℝ) * G + ((N : ℝ) * D) ^ (1 / 3 : ℝ) * G * (R.card : ℝ) ^ (2 / 3 : ℝ)) := by
  obtain ⟨C1, hC1, hW8⟩ := aZ.qv.W8 (ε / 2) (by linarith) (by linarith)
  obtain ⟨C0, hC0, hH1⟩ := huxley_cond_one ε hε hε1
  refine ⟨max C1 C0, by positivity, ?_⟩
  intro N r hN hr T hT A hA a ι _ R χ_of t hprim ht hsep D G
  by_cases hr1 : r = 1
  · subst hr1
    refine (hH1 N hN T hT A hA a R χ_of t hprim ht hsep).trans ?_
    have hG0 : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : C0 ≤ max C1 C0 := le_max_right _ _
    dsimp [D]; gcongr
  · -- r > 1: direct application of aZ.qv.W8!
    have hr_gt1 : 1 < r := by omega
    have : NeZero r := ⟨by omega⟩
    have hne1 : ∀ i ∈ R, χ_of i ≠ 1 := by
      intro i hi h1
      have hc := (DirichletCharacter.isPrimitive_def _).mp (hprim i hi)
      rw [h1, DirichletCharacter.conductor_one] at hc
      omega
    let c : ι → OAI.Ostmann.PrimitiveComplexCharacter := fun i =>
      if hi : i ∈ R then ⟨r, by omega, χ_of i, hprim i hi, hne1 i hi⟩ else mod3PrimChar
    have hc_mod : ∀ i ∈ R, (c i).modulus = r := fun i hi => by
      simp only [c, dif_pos hi]
    have hc_sep : ∀ i ∈ R, ∀ j ∈ R, c i = c j → i ≠ j → 1 ≤ |t i - t j| := by
      intro i hi j hj heq hne
      have hχ_eq : χ_of i = χ_of j := by
        simpa only [c, dif_pos hi, dif_pos hj, OAI.Ostmann.PrimitiveComplexCharacter.mk.injEq,
          heq_eq_eq, true_and] using heq
      exact hsep i hi j hj hχ_eq hne
    have hW := hW8 N r hN hr T hT A hA a R c t hc_mod ht hc_sep
    have heq_sum : ∑ i ∈ R, ‖aZ.aP (χ_of i) A a (((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
        ∑ i ∈ R, ‖aZ.aP (c i).character A a (((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
      apply Finset.sum_congr rfl; intro i hi
      have hci : c i = ⟨r, by omega, χ_of i, hprim i hi, hne1 i hi⟩ := dif_pos hi
      generalize hci' : c i = ci
      rw [hci'] at hci; subst hci; rfl
    rw [heq_sum]
    refine hW.trans ?_
    have hND_ge1 : (1 : ℝ) ≤ (N : ℝ) * D := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hr1' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hD1 : (1 : ℝ) ≤ D := by dsimp [D]; nlinarith
      nlinarith
    have hpow_le : ((N : ℝ) * D) ^ (2 * (ε / 2)) ≤ ((N : ℝ) * D) ^ (2 * ε) :=
      Real.rpow_le_rpow_of_exponent_le hND_ge1 (by linarith)
    have hG0 : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : C1 ≤ max C1 C0 := le_max_left _ _
    gcongr

/-! ### Section 4: Convolution, power splitting, and dyadic level-set `p`-th moment bound -/

/-- Fiber bound for multiplication: `((A ×ˢ B).filter (fun nm => nm.1 * nm.2 = r)).card ≤ r.divisors.card`. -/
lemma mul_fiber_card_le_divisors (A B : Finset ℕ) (r : ℕ) (hr : 1 ≤ r) :
    ((A ×ˢ B).filter (fun nm => nm.1 * nm.2 = r)).card ≤ r.divisors.card := by
  refine Finset.card_le_card_of_injOn (fun nm => nm.1) ?_ ?_
  · intro nm hnm
    have heq := (Finset.mem_filter.mp hnm).2
    exact Nat.mem_divisors.mpr ⟨⟨nm.2, heq.symm⟩, by omega⟩
  · intro nm1 h1 nm2 h2 hfst
    have e1 := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
    have e2 := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
    dsimp at hfst
    have hpos : 0 < nm1.1 := by
      by_contra h0; have : nm1.1 = 0 := by omega
      rw [this, zero_mul] at e1; omega
    have hsnd : nm1.2 = nm2.2 := Nat.eq_of_mul_eq_mul_left hpos (by rw [e1, ← e2, hfst])
    exact Prod.ext hfst hsnd

/-- Splitting `Ioc (M^k) (2^k * M^k)` into `k` disjoint dyadic intervals `Ioc (2^j * M^k) (2 * (2^j * M^k))`. -/
lemma sum_Ioc_pow_two_split {E : Type*} [AddCommMonoid E] (L k : ℕ) (f : ℕ → E) :
    ∑ n ∈ Finset.Ioc L (2 ^ k * L), f n =
      ∑ j ∈ Finset.range k, ∑ n ∈ Finset.Ioc (2 ^ j * L) (2 * (2 ^ j * L)), f n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Ioc L (2 ^ (k + 1) * L) =
        Finset.Ioc L (2 ^ k * L) ∪ Finset.Ioc (2 ^ k * L) (2 * (2 ^ k * L)) := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_union]
      have h1 : L ≤ 2 ^ k * L := Nat.le_mul_of_pos_left L (by positivity)
      have h2 : 2 ^ (k + 1) * L = 2 * (2 ^ k * L) := by ring
      rw [h2]; omega
    have hdisj : Disjoint (Finset.Ioc L (2 ^ k * L)) (Finset.Ioc (2 ^ k * L) (2 * (2 ^ k * L))) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    rw [hsplit, Finset.sum_union hdisj, ih, Finset.sum_range_succ]

/-- `k`-th power of a dyadic Dirichlet polynomial (`k ∈ {1, 2, 3, 4}`) expressed as a single convolution
    on `Ioc (M^k) (2^k * M^k)` with controlled `L^2` coefficient norm. -/
lemma aP_pow_conv (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M k : ℕ, 1 ≤ M → 1 ≤ k → k ≤ 4 →
      ∀ A : Finset ℕ, A ⊆ Finset.Ioc M (2 * M) → ∀ a : ℕ → ℂ,
      ∃ b : ℕ → ℂ,
        (∀ {r : ℕ} (χ : DirichletCharacter ℂ r) (s : ℂ),
          (aZ.aP χ A a s) ^ k = aZ.aP χ (Finset.Ioc (M ^ k) (2 ^ k * M ^ k)) b s) ∧
        (∑ n ∈ Finset.Ioc (M ^ k) (2 ^ k * M ^ k), ‖b n‖ ^ 2) ≤
          C * (M : ℝ) ^ (12 * δ) * (∑ n ∈ A, ‖a n‖ ^ 2) ^ k := by
  obtain ⟨Cd, hCd, hdiv⟩ := divisor_card_le_rpow δ hδ
  set C0 := max 1 Cd
  have hC0 : 1 ≤ C0 := le_max_left _ _
  refine ⟨C0 ^ 3 * (16 : ℝ) ^ (3 * δ), by positivity, fun M k hM hk1 hk4 A hA a => ?_⟩
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hD_bound : ∀ S : Finset ℕ, (∀ n ∈ S, 1 ≤ n ∧ n ≤ 16 * M ^ 4) →
      ∀ X Y : Finset ℕ, ∀ n ∈ S,
        (((X ×ˢ Y).filter (fun nm => nm.1 * nm.2 = n)).card : ℝ) ≤ C0 * (16 : ℝ) ^ δ * (M : ℝ) ^ (4 * δ) := by
    intro S hS X Y n hn
    have hn' := hS n hn
    have h1 : (((X ×ˢ Y).filter (fun nm => nm.1 * nm.2 = n)).card : ℝ) ≤ (n.divisors.card : ℝ) := by
      exact_mod_cast mul_fiber_card_le_divisors X Y n hn'.1
    have h2 : (n.divisors.card : ℝ) ≤ Cd * (n : ℝ) ^ δ := hdiv n hn'.1
    have h3 : (n : ℝ) ^ δ ≤ (16 * (M : ℝ) ^ 4) ^ δ := by
      apply Real.rpow_le_rpow (Nat.cast_nonneg n) _ hδ.le
      exact_mod_cast hn'.2
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (M : ℝ) 4,
      ← Real.rpow_mul (Nat.cast_nonneg M)] at h3
    calc (((X ×ˢ Y).filter (fun nm => nm.1 * nm.2 = n)).card : ℝ)
        ≤ Cd * (n : ℝ) ^ δ := h1.trans h2
      _ ≤ C0 * ((16 : ℝ) ^ δ * (M : ℝ) ^ ((4 : ℕ) * δ)) :=
          mul_le_mul (le_max_right _ _) h3 (by positivity) (by positivity)
      _ = C0 * (16 : ℝ) ^ δ * (M : ℝ) ^ (4 * δ) := by push_cast; ring
  -- Handle k = 1, 2, 3, 4 explicitly
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl
  · -- k = 1
    let b : ℕ → ℂ := fun n => if n ∈ A then a n else 0
    refine ⟨b, ?_, ?_⟩
    · intro r χ s; simp only [pow_one]; unfold aZ.aP
      rw [← Finset.sum_subset hA (fun n _ hn => by simp [b, hn])]
      apply Finset.sum_congr rfl; intro n hn; simp [b, hn]
    · simp only [pow_one]
      have heq : ∑ n ∈ Finset.Ioc M (2 * M), ‖b n‖ ^ 2 = ∑ n ∈ A, ‖a n‖ ^ 2 := by
        rw [← Finset.sum_subset hA (fun n _ hn => by simp [b, hn])]
        apply Finset.sum_congr rfl; intro n hn; simp [b, hn]
      rw [heq]
      have h1 : 1 ≤ C0 ^ 3 * (16 : ℝ) ^ (3 * δ) * (M : ℝ) ^ (12 * δ) :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC0) (Real.one_le_rpow (by norm_num) (by positivity)))
          (Real.one_le_rpow hM1 (by positivity))
      exact le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) h1
  · -- k = 2
    set S2 := Finset.Ioc (M ^ 2) (2 ^ 2 * M ^ 2)
    have hS2_mul : ∀ n ∈ A, ∀ m ∈ A, n * m ∈ S2 := by
      intro n hn m hm
      have hn' := Finset.mem_Ioc.mp (hA hn); have hm' := Finset.mem_Ioc.mp (hA hm)
      exact Finset.mem_Ioc.mpr ⟨by nlinarith, by nlinarith⟩
    refine ⟨aZ.xO A A a a, ?_, ?_⟩
    · intro r χ s; rw [sq, aZ.VJ χ A A S2 a a s hS2_mul]
    · have hS2_b : ∀ n ∈ S2, 1 ≤ n ∧ n ≤ 16 * M ^ 4 := by
        intro n hn; have hn' := Finset.mem_Ioc.mp hn
        have hM2 : M ^ 2 ≤ M ^ 4 := Nat.pow_le_pow_right hM (by decide)
        exact ⟨by nlinarith, by nlinarith⟩
      have h2 := aZ.ahY A A S2 a a (C0 * (16 : ℝ) ^ δ * (M : ℝ) ^ (4 * δ)) hS2_mul (hD_bound S2 hS2_b A A)
      refine h2.trans ?_
      rw [mul_assoc, ← sq]
      have hfac : C0 * (16 : ℝ) ^ δ * (M : ℝ) ^ (4 * δ) ≤ C0 ^ 3 * (16 : ℝ) ^ (3 * δ) * (M : ℝ) ^ (12 * δ) := by
        have : C0 ≤ C0 ^ 3 := by calc C0 = C0 ^ 1 := (pow_one C0).symm
          _ ≤ C0 ^ 3 := pow_le_pow_right₀ hC0 (by decide)
        have : (16 : ℝ) ^ δ ≤ (16 : ℝ) ^ (3 * δ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have : (M : ℝ) ^ (4 * δ) ≤ (M : ℝ) ^ (12 * δ) := Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
        gcongr
      have hG0 : 0 ≤ (∑ n ∈ A, ‖a n‖ ^ 2) ^ 2 := sq_nonneg _
      exact mul_le_mul_of_nonneg_right hfac hG0
  · -- k = 3
    set S2 := Finset.Ioc (M ^ 2) (2 ^ 2 * M ^ 2)
    set S3 := Finset.Ioc (M ^ 3) (2 ^ 3 * M ^ 3)
    let a2 := aZ.xO A A a a
    have hS2_mul : ∀ n ∈ A, ∀ m ∈ A, n * m ∈ S2 := by
      intro n hn m hm
      have hn' := Finset.mem_Ioc.mp (hA hn); have hm' := Finset.mem_Ioc.mp (hA hm)
      exact Finset.mem_Ioc.mpr ⟨by nlinarith, by nlinarith⟩
    have hS3_mul : ∀ n ∈ S2, ∀ m ∈ A, n * m ∈ S3 := by
      intro n hn m hm
      have hn' := Finset.mem_Ioc.mp hn; have hm' := Finset.mem_Ioc.mp (hA hm)
      exact Finset.mem_Ioc.mpr ⟨by nlinarith, by nlinarith⟩
    refine ⟨aZ.xO S2 A a2 a, ?_, ?_⟩
    · intro r χ s
      rw [pow_succ, sq, aZ.VJ χ A A S2 a a s hS2_mul, aZ.VJ χ S2 A S3 a2 a s hS3_mul]
    · have hS2_b : ∀ n ∈ S2, 1 ≤ n ∧ n ≤ 16 * M ^ 4 := by
        intro n hn; have hn' := Finset.mem_Ioc.mp hn
        have hM2 : M ^ 2 ≤ M ^ 4 := Nat.pow_le_pow_right hM (by decide)
        exact ⟨by nlinarith, by nlinarith⟩
      have hS3_b : ∀ n ∈ S3, 1 ≤ n ∧ n ≤ 16 * M ^ 4 := by
        intro n hn; have hn' := Finset.mem_Ioc.mp hn
        have hM3 : M ^ 3 ≤ M ^ 4 := Nat.pow_le_pow_right hM (by decide)
        have hM1' : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M hM
        exact ⟨by omega, by nlinarith⟩
      set D0 := C0 * (16 : ℝ) ^ δ * (M : ℝ) ^ (4 * δ)
      set G := ∑ n ∈ A, ‖a n‖ ^ 2
      have h2 : ∑ n ∈ S2, ‖a2 n‖ ^ 2 ≤ D0 * G * G := aZ.ahY A A S2 a a D0 hS2_mul (hD_bound S2 hS2_b A A)
      have h3 := aZ.ahY S2 A S3 a2 a D0 hS3_mul (hD_bound S3 hS3_b S2 A)
      have hG0 : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc ∑ n ∈ S3, ‖aZ.xO S2 A a2 a n‖ ^ 2
          ≤ D0 * (∑ n ∈ S2, ‖a2 n‖ ^ 2) * G := h3
        _ ≤ D0 * (D0 * G * G) * G := by gcongr
        _ = D0 ^ 2 * G ^ 3 := by ring
        _ ≤ C0 ^ 3 * (16 : ℝ) ^ (3 * δ) * (M : ℝ) ^ (12 * δ) * G ^ 3 := by
            gcongr
            have hD02 : D0 ^ 2 = C0 ^ 2 * (16 : ℝ) ^ (2 * δ) * (M : ℝ) ^ (8 * δ) := by
              dsimp [D0]
              rw [mul_pow, mul_pow, ← Real.rpow_natCast ((16 : ℝ) ^ δ) 2, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast ((M : ℝ) ^ (4 * δ)) 2, ← Real.rpow_mul (Nat.cast_nonneg M)]
              push_cast; ring_nf
            rw [hD02]
            have : C0 ^ 2 ≤ C0 ^ 3 := pow_le_pow_right₀ hC0 (by decide)
            have : (16 : ℝ) ^ (2 * δ) ≤ (16 : ℝ) ^ (3 * δ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            have : (M : ℝ) ^ (8 * δ) ≤ (M : ℝ) ^ (12 * δ) := Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
            gcongr
  · -- k = 4
    set S2 := Finset.Ioc (M ^ 2) (2 ^ 2 * M ^ 2)
    set S4 := Finset.Ioc (M ^ 4) (2 ^ 4 * M ^ 4)
    let a2 := aZ.xO A A a a
    have hS2_mul : ∀ n ∈ A, ∀ m ∈ A, n * m ∈ S2 := by
      intro n hn m hm
      have hn' := Finset.mem_Ioc.mp (hA hn); have hm' := Finset.mem_Ioc.mp (hA hm)
      exact Finset.mem_Ioc.mpr ⟨by nlinarith, by nlinarith⟩
    have hS4_mul : ∀ n ∈ S2, ∀ m ∈ S2, n * m ∈ S4 := by
      intro n hn m hm
      have hn' := Finset.mem_Ioc.mp hn; have hm' := Finset.mem_Ioc.mp hm
      exact Finset.mem_Ioc.mpr ⟨by nlinarith, by nlinarith⟩
    refine ⟨aZ.xO S2 S2 a2 a2, ?_, ?_⟩
    · intro r χ s
      rw [show (aZ.aP χ A a s) ^ 4 = (aZ.aP χ A a s * aZ.aP χ A a s) * (aZ.aP χ A a s * aZ.aP χ A a s) by ring]
      rw [aZ.VJ χ A A S2 a a s hS2_mul, aZ.VJ χ S2 S2 S4 a2 a2 s hS4_mul]
    · have hS2_b : ∀ n ∈ S2, 1 ≤ n ∧ n ≤ 16 * M ^ 4 := by
        intro n hn; have hn' := Finset.mem_Ioc.mp hn
        have hM2 : M ^ 2 ≤ M ^ 4 := Nat.pow_le_pow_right hM (by decide)
        exact ⟨by nlinarith, by nlinarith⟩
      have hS4_b : ∀ n ∈ S4, 1 ≤ n ∧ n ≤ 16 * M ^ 4 := by
        intro n hn; have hn' := Finset.mem_Ioc.mp hn
        have hM4 : 1 ≤ M ^ 4 := Nat.one_le_pow 4 M hM
        exact ⟨by omega, by nlinarith⟩
      set D0 := C0 * (16 : ℝ) ^ δ * (M : ℝ) ^ (4 * δ)
      set G := ∑ n ∈ A, ‖a n‖ ^ 2
      have h2 : ∑ n ∈ S2, ‖a2 n‖ ^ 2 ≤ D0 * G * G := aZ.ahY A A S2 a a D0 hS2_mul (hD_bound S2 hS2_b A A)
      have h4 := aZ.ahY S2 S2 S4 a2 a2 D0 hS4_mul (hD_bound S4 hS4_b S2 S2)
      have hG0 : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc ∑ n ∈ S4, ‖aZ.xO S2 S2 a2 a2 n‖ ^ 2
          ≤ D0 * (∑ n ∈ S2, ‖a2 n‖ ^ 2) * (∑ n ∈ S2, ‖a2 n‖ ^ 2) := h4
        _ ≤ D0 * (D0 * G * G) * (D0 * G * G) := by gcongr
        _ = D0 ^ 3 * G ^ 4 := by ring
        _ = C0 ^ 3 * (16 : ℝ) ^ (3 * δ) * (M : ℝ) ^ (12 * δ) * G ^ 4 := by
            congr 1; dsimp [D0]
            rw [mul_pow, mul_pow, ← Real.rpow_natCast ((16 : ℝ) ^ δ) 3, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast ((M : ℝ) ^ (4 * δ)) 3, ← Real.rpow_mul (Nat.cast_nonneg M)]
            push_cast; ring_nf

/-- Convolution of a finite family `t` (`t.card ≤ 10`) of dyadic Dirichlet polynomials into a single
    Dirichlet polynomial on `Ioc L_t U_t` with `L^2` norm bounded by `C * U_t^(10*δ) * U_t * A_t^2`. -/
lemma prod_dyadic_conv (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : Type*} [DecidableEq κ] (t : Finset κ), t.Nonempty → t.card ≤ 10 →
      ∀ (M : κ → ℕ) (a : κ → ℕ → ℂ) (A : κ → ℝ),
      (∀ i ∈ t, 1 ≤ M i) → (∀ i ∈ t, 0 ≤ A i) →
      (∀ i ∈ t, ∀ n ∈ Finset.Ioc (M i) (2 * M i), ‖a i n‖ ≤ A i) →
      let Lt : ℕ := ∏ i ∈ t, M i
      let Ut : ℕ := ∏ i ∈ t, (2 * M i)
      let At : ℝ := ∏ i ∈ t, A i
      ∃ b : ℕ → ℂ,
        (∀ {r : ℕ} (χ : DirichletCharacter ℂ r) (s : ℂ),
          (∏ i ∈ t, aZ.aP χ (Finset.Ioc (M i) (2 * M i)) (a i) s) =
            aZ.aP χ (Finset.Ioc Lt Ut) b s) ∧
        (∑ n ∈ Finset.Ioc Lt Ut, ‖b n‖ ^ 2) ≤ C * (Ut : ℝ) ^ (10 * δ) * (Ut : ℝ) * At ^ 2 := by
  obtain ⟨Cd, hCd, hdiv⟩ := divisor_card_le_rpow δ hδ
  set C0 := max 1 Cd
  have hC0 : 1 ≤ C0 := le_max_left _ _
  refine ⟨C0 ^ 10, pow_pos (by linarith) 10, fun {κ} _ t htne ht M a A hM hA ha => ?_⟩
  -- Prove by induction on nonempty s that we get factor C0 ^ s.card * Us ^ (s.card * δ) * Us * As ^ 2
  suffices hstrong : ∀ (s : Finset κ), s.Nonempty →
      (∀ i ∈ s, 1 ≤ M i) → (∀ i ∈ s, 0 ≤ A i) →
      (∀ i ∈ s, ∀ n ∈ Finset.Ioc (M i) (2 * M i), ‖a i n‖ ≤ A i) →
      ∃ b : ℕ → ℂ,
        (∀ {r : ℕ} (χ : DirichletCharacter ℂ r) (z : ℂ),
          (∏ i ∈ s, aZ.aP χ (Finset.Ioc (M i) (2 * M i)) (a i) z) =
            aZ.aP χ (Finset.Ioc (∏ i ∈ s, M i) (∏ i ∈ s, (2 * M i))) b z) ∧
        (∑ n ∈ Finset.Ioc (∏ i ∈ s, M i) (∏ i ∈ s, (2 * M i)), ‖b n‖ ^ 2) ≤
          C0 ^ s.card * ((∏ i ∈ s, (2 * M i) : ℕ) : ℝ) ^ ((s.card : ℝ) * δ) *
            ((∏ i ∈ s, (2 * M i) : ℕ) : ℝ) * (∏ i ∈ s, A i) ^ 2 by
    obtain ⟨b, hb_eq, hb_l2⟩ := hstrong t htne hM hA ha
    refine ⟨b, hb_eq, hb_l2.trans ?_⟩
    have hUt1 : (1 : ℝ) ≤ ((∏ i ∈ t, (2 * M i) : ℕ) : ℝ) := by
      exact_mod_cast Finset.one_le_prod' fun i hi => by have := hM i hi; omega
    have hC_le : C0 ^ t.card ≤ C0 ^ 10 := pow_le_pow_right₀ hC0 ht
    have hU_le : ((∏ i ∈ t, (2 * M i) : ℕ) : ℝ) ^ ((t.card : ℝ) * δ) ≤
        ((∏ i ∈ t, (2 * M i) : ℕ) : ℝ) ^ (10 * δ) := by
      apply Real.rpow_le_rpow_of_exponent_le hUt1
      have : (t.card : ℝ) ≤ 10 := by exact_mod_cast ht
      nlinarith
    gcongr
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro hsne; exact absurd hsne Finset.not_nonempty_empty
  | insert x s hx ih =>
    intro _ hMs hAs has
    by_cases hs_empty : s = ∅
    · subst hs_empty
      refine ⟨a x, ?_, ?_⟩
      · intro r χ z
        simp only [Finset.prod_insert (Finset.notMem_empty x), Finset.prod_empty, mul_one]
      · simp only [Finset.prod_insert (Finset.notMem_empty x), Finset.prod_empty, mul_one,
          Finset.card_insert_of_notMem (Finset.notMem_empty x), Finset.card_empty, zero_add,
          Nat.cast_one, one_mul, pow_one]
        have hsum_le : ∑ n ∈ Finset.Ioc (M x) (2 * M x), ‖a x n‖ ^ 2 ≤ (M x : ℝ) * A x ^ 2 := by
          calc ∑ n ∈ Finset.Ioc (M x) (2 * M x), ‖a x n‖ ^ 2
              ≤ ∑ _n ∈ Finset.Ioc (M x) (2 * M x), A x ^ 2 :=
                Finset.sum_le_sum fun n hn => pow_le_pow_left₀ (norm_nonneg _)
                  (has x (Finset.mem_insert_self x ∅) n hn) 2
            _ = ((Finset.Ioc (M x) (2 * M x)).card : ℝ) * A x ^ 2 := by simp
            _ = (M x : ℝ) * A x ^ 2 := by rw [Nat.card_Ioc]; congr 1; exact_mod_cast (by omega : 2 * M x - M x = M x)
        refine hsum_le.trans ?_
        have hMx1 : (1 : ℝ) ≤ (2 * M x : ℝ) := by
          have := hMs x (Finset.mem_insert_self x ∅); exact_mod_cast (by omega : 1 ≤ 2 * M x)
        have h1 : 1 ≤ C0 * ((2 * M x : ℕ) : ℝ) ^ δ :=
          one_le_mul_of_one_le_of_one_le hC0 (Real.one_le_rpow (by push_cast; linarith) hδ.le)
        have h2 : (M x : ℝ) ≤ ((2 * M x : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) (M x)]
        have hAx2 : 0 ≤ A x ^ 2 := sq_nonneg _
        calc (M x : ℝ) * A x ^ 2
            = 1 * (M x : ℝ) * A x ^ 2 := by ring
          _ ≤ (C0 * ((2 * M x : ℕ) : ℝ) ^ δ) * ((2 * M x : ℕ) : ℝ) * A x ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)) hAx2
    · obtain ⟨bs, hbs_eq, hbs_l2⟩ := ih (Finset.nonempty_iff_ne_empty.mpr hs_empty)
        (fun i hi => hMs i (Finset.mem_insert_of_mem hi))
        (fun i hi => hAs i (Finset.mem_insert_of_mem hi))
        (fun i hi => has i (Finset.mem_insert_of_mem hi))
      set Ax := Finset.Ioc (M x) (2 * M x)
      set Ls := ∏ i ∈ s, M i
      set Us := ∏ i ∈ s, (2 * M i)
      set S_ins := Finset.Ioc (M x * Ls) ((2 * M x) * Us)
      have hLs1 : 1 ≤ Ls := Finset.one_le_prod' fun i hi => hMs i (Finset.mem_insert_of_mem hi)
      have hUs1 : 1 ≤ Us := Finset.one_le_prod' fun i hi => by
        have := hMs i (Finset.mem_insert_of_mem hi); omega
      have hMx1 : 1 ≤ M x := hMs x (Finset.mem_insert_self x s)
      have hmul_in : ∀ n ∈ Ax, ∀ m ∈ Finset.Ioc Ls Us, n * m ∈ S_ins := by
        intro n hn m hm
        have hn' := Finset.mem_Ioc.mp hn; have hm' := Finset.mem_Ioc.mp hm
        exact Finset.mem_Ioc.mpr ⟨by nlinarith, by nlinarith⟩
      refine ⟨aZ.xO Ax (Finset.Ioc Ls Us) (a x) bs, ?_, ?_⟩
      · intro r χ z
        rw [Finset.prod_insert hx, hbs_eq χ z, Finset.prod_insert hx, Finset.prod_insert hx]
        exact aZ.VJ χ Ax (Finset.Ioc Ls Us) S_ins (a x) bs z hmul_in
      · rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
        have hfib : ∀ n ∈ S_ins,
            (((Ax ×ˢ Finset.Ioc Ls Us).filter (fun nm => nm.1 * nm.2 = n)).card : ℝ) ≤
              C0 * (((2 * M x) * Us : ℕ) : ℝ) ^ δ := by
          intro n hn
          have hn' := Finset.mem_Ioc.mp hn
          have hn1 : 1 ≤ n := by nlinarith
          have h1 : (((Ax ×ˢ Finset.Ioc Ls Us).filter (fun nm => nm.1 * nm.2 = n)).card : ℝ) ≤
              (n.divisors.card : ℝ) := by exact_mod_cast mul_fiber_card_le_divisors Ax (Finset.Ioc Ls Us) n hn1
          have h2 : (n.divisors.card : ℝ) ≤ Cd * (n : ℝ) ^ δ := hdiv n hn1
          have h3 : (n : ℝ) ^ δ ≤ (((2 * M x) * Us : ℕ) : ℝ) ^ δ :=
            Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hn'.2) hδ.le
          exact h1.trans (h2.trans (mul_le_mul (le_max_right _ _) h3 (by positivity) (by positivity)))
        have hah := aZ.ahY Ax (Finset.Ioc Ls Us) S_ins (a x) bs
          (C0 * (((2 * M x) * Us : ℕ) : ℝ) ^ δ) hmul_in hfib
        have hAx_l2 : ∑ n ∈ Ax, ‖a x n‖ ^ 2 ≤ ((2 * M x : ℕ) : ℝ) * A x ^ 2 := by
          calc ∑ n ∈ Ax, ‖a x n‖ ^ 2
              ≤ ∑ _n ∈ Ax, A x ^ 2 :=
                Finset.sum_le_sum fun n hn => pow_le_pow_left₀ (norm_nonneg _)
                  (has x (Finset.mem_insert_self x s) n hn) 2
            _ = (Ax.card : ℝ) * A x ^ 2 := by simp
            _ ≤ ((2 * M x : ℕ) : ℝ) * A x ^ 2 := by
                apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
                rw [Nat.card_Ioc]; exact_mod_cast (by omega : 2 * M x - M x ≤ 2 * M x)
        have hUs_le : (Us : ℝ) ^ ((s.card : ℝ) * δ) ≤ (((2 * M x) * Us : ℕ) : ℝ) ^ ((s.card : ℝ) * δ) := by
          apply Real.rpow_le_rpow (Nat.cast_nonneg Us) _ (by positivity)
          exact_mod_cast Nat.le_mul_of_pos_left Us (by omega : 0 < 2 * M x)
        have hpow_comb : (((2 * M x) * Us : ℕ) : ℝ) ^ δ * (((2 * M x) * Us : ℕ) : ℝ) ^ ((s.card : ℝ) * δ) =
            (((2 * M x) * Us : ℕ) : ℝ) ^ (((s.card + 1 : ℕ) : ℝ) * δ) := by
          rw [← Real.rpow_add (by exact_mod_cast (by nlinarith : 0 < (2 * M x) * Us))]
          congr 1; push_cast; ring
        calc ∑ n ∈ S_ins, ‖aZ.xO Ax (Finset.Ioc Ls Us) (a x) bs n‖ ^ 2
            ≤ C0 * (((2 * M x) * Us : ℕ) : ℝ) ^ δ * (∑ n ∈ Ax, ‖a x n‖ ^ 2) *
                (∑ m ∈ Finset.Ioc Ls Us, ‖bs m‖ ^ 2) := hah
          _ ≤ C0 * (((2 * M x) * Us : ℕ) : ℝ) ^ δ * (((2 * M x : ℕ) : ℝ) * A x ^ 2) *
                (C0 ^ s.card * (Us : ℝ) ^ ((s.card : ℝ) * δ) * (Us : ℝ) * (∏ i ∈ s, A i) ^ 2) := by
              have hnn1 : 0 ≤ ∑ n ∈ Ax, ‖a x n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
              have hnn2 : 0 ≤ ∑ m ∈ Finset.Ioc Ls Us, ‖bs m‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
              gcongr
          _ ≤ C0 * (((2 * M x) * Us : ℕ) : ℝ) ^ δ * (((2 * M x : ℕ) : ℝ) * A x ^ 2) *
                (C0 ^ s.card * (((2 * M x) * Us : ℕ) : ℝ) ^ ((s.card : ℝ) * δ) * (Us : ℝ) * (∏ i ∈ s, A i) ^ 2) := by
              gcongr
          _ = C0 ^ (s.card + 1) *
                ((((2 * M x) * Us : ℕ) : ℝ) ^ δ * (((2 * M x) * Us : ℕ) : ℝ) ^ ((s.card : ℝ) * δ)) *
                (((2 * M x) * Us : ℕ) : ℝ) * (A x * ∏ i ∈ s, A i) ^ 2 := by
              rw [pow_succ, Nat.cast_mul]; ring
          _ = C0 ^ (s.card + 1) * (((2 * M x) * Us : ℕ) : ℝ) ^ (((s.card + 1 : ℕ) : ℝ) * δ) *
                (((2 * M x) * Us : ℕ) : ℝ) * (A x * ∏ i ∈ s, A i) ^ 2 := by rw [hpow_comb]

/-- Combined MVT + Huxley large-values cardinality bound for a level set `S` where `‖F i‖ ≥ V * √G`. -/
private lemma shell_card_bound (δ : ℝ) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M k r : ℕ) (T V : ℝ),
        1 ≤ M → 1 ≤ k → k ≤ 4 → 1 ≤ r → 1 ≤ T → 1 ≤ V →
        ∀ (A : Finset ℕ), A ⊆ Finset.Ioc M (2 * M) → ∀ (a : ℕ → ℂ),
        ∀ {ι : Type} [DecidableEq ι] (S : Finset ι) (χ_of : ι → DirichletCharacter ℂ r) (t : ι → ℝ),
        (∀ i ∈ S, (χ_of i).IsPrimitive) →
        (∀ i ∈ S, |t i| ≤ T) →
        (∀ i ∈ S, ∀ j ∈ S, χ_of i = χ_of j → i ≠ j → 1 ≤ |t i - t j|) →
        let D : ℝ := (r : ℝ) * (T + 1)
        let G : ℝ := ∑ n ∈ A, ‖a n‖ ^ 2
        0 < G →
        (∀ i ∈ S, V * Real.sqrt G ≤ ‖aZ.aP (χ_of i) A a (((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I)‖) →
        (S.card : ℝ) ≤ C * ((M : ℝ) * D) ^ (60 * δ) *
          ((M : ℝ) ^ k / V ^ (2 * k) + min (D / V ^ (2 * k)) ((M : ℝ) ^ k * D / V ^ (6 * k))) := by
  obtain ⟨Cmvt, hCmvt, hMVT⟩ := mvt_all_cond δ hδ
  obtain ⟨Chux, hChux, hHUX⟩ := huxley_all_cond δ hδ (by linarith)
  obtain ⟨Cpow, hCpow, hPOW⟩ := aP_pow_conv δ hδ
  set Cmvt_eff : ℝ := 64 * Cmvt * Cpow * (16 : ℝ) ^ δ
  set Chux_base : ℝ := 32 * Chux * Cpow * (8 : ℝ) ^ (2 * δ)
  set Cshell_coef : ℝ := max Cmvt_eff (2 * Chux_base + 8 * Chux_base ^ 3)
  have hCmvt_eff : 0 < Cmvt_eff := by positivity
  have hChux_base : 0 < Chux_base := by positivity
  have hCshell_coef : 0 < Cshell_coef := lt_of_lt_of_le hCmvt_eff (le_max_left _ _)
  refine ⟨Cshell_coef, hCshell_coef, ?_⟩
  intro M k r T V hM hk1 hk4 hr hT hV A hA a ι _ S χ_of t hprim ht hsep D G hG_pos hlb
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hD_ge2 : (2 : ℝ) ≤ D := by
    dsimp [D]
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have hMD_ge1 : (1 : ℝ) ≤ (M : ℝ) * D := by nlinarith
  have hG0 : 0 ≤ G := hG_pos.le
  have hV_pos : 0 < V := by linarith
  have hG_pos_k : 0 < G ^ k := pow_pos hG_pos k
  have hV_pos_2k : 0 < V ^ (2 * k) := by positivity
  have hk_le4 : (k : ℝ) ≤ 4 := by exact_mod_cast hk4
  set Efac : ℝ := Cshell_coef * ((M : ℝ) * D) ^ (60 * δ)
  have hEfac_pos : 0 < Efac := by positivity
  let F : ι → ℂ := fun i => aZ.aP (χ_of i) A a (((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I)
  obtain ⟨bk, hbk_eq, hbk_l2⟩ := hPOW M k hM hk1 hk4 A hA a
  have h2k_lb : (S.card : ℝ) * V ^ (2 * k) * G ^ k ≤ ∑ i ∈ S, ‖(F i) ^ k‖ ^ 2 := by
    have hterm : ∀ i ∈ S, V ^ (2 * k) * G ^ k ≤ ‖(F i) ^ k‖ ^ 2 := by
      intro i hi
      calc V ^ (2 * k) * G ^ k
          = (V * Real.sqrt G) ^ (2 * k) := by
            rw [mul_pow, show (Real.sqrt G) ^ (2 * k) = ((Real.sqrt G) ^ 2) ^ k by rw [pow_mul],
              Real.sq_sqrt hG0]
        _ ≤ ‖F i‖ ^ (2 * k) := pow_le_pow_left₀ (by positivity) (hlb i hi) (2 * k)
        _ = ‖(F i) ^ k‖ ^ 2 := by rw [norm_pow, ← pow_mul, mul_comm]
    calc (S.card : ℝ) * V ^ (2 * k) * G ^ k
        = ∑ _i ∈ S, (V ^ (2 * k) * G ^ k) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ S, ‖(F i) ^ k‖ ^ 2 := Finset.sum_le_sum hterm
  have hsplit_k : ∀ i : ι, (F i) ^ k =
      ∑ j ∈ Finset.range k,
        aZ.aP (χ_of i) (Finset.Ioc (2 ^ j * M ^ k) (2 * (2 ^ j * M ^ k))) bk
          (((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I) := fun i => by
    dsimp only [F]; rw [hbk_eq]; unfold aZ.aP
    exact sum_Ioc_pow_two_split (M ^ k) k _
  have hcs_k : ∑ i ∈ S, ‖(F i) ^ k‖ ^ 2 ≤
      (k : ℝ) * ∑ j ∈ Finset.range k,
        ∑ i ∈ S, ‖aZ.aP (χ_of i) (Finset.Ioc (2 ^ j * M ^ k) (2 * (2 ^ j * M ^ k))) bk
          (((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    rw [hsplit_k i]
    simpa [Finset.card_range] using aZ.azc (Finset.range k) _
  have hGk_sum : ∑ j ∈ Finset.range k,
      ∑ n ∈ Finset.Ioc (2 ^ j * M ^ k) (2 * (2 ^ j * M ^ k)), ‖bk n‖ ^ 2 ≤
      Cpow * (M : ℝ) ^ (12 * δ) * G ^ k := by
    rw [← sum_Ioc_pow_two_split (M ^ k) k (fun n => ‖bk n‖ ^ 2)]
    exact hbk_l2
  -- (1) MVT bound on S.card
  have hMVT_S : (S.card : ℝ) ≤ Efac * ((M : ℝ) ^ k / V ^ (2 * k) + D / V ^ (2 * k)) := by
    have hsub_mvt : ∀ j ∈ Finset.range k,
        ∑ i ∈ S, ‖aZ.aP (χ_of i) (Finset.Ioc (2 ^ j * M ^ k) (2 * (2 ^ j * M ^ k))) bk
          (((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤
        Cmvt * (16 * (M : ℝ) ^ k + D) * ((16 : ℝ) ^ δ * (M : ℝ) ^ (4 * δ)) *
          ∑ n ∈ Finset.Ioc (2 ^ j * M ^ k) (2 * (2 ^ j * M ^ k)), ‖bk n‖ ^ 2 := by
      intro j hj
      have hj' : j < k := Finset.mem_range.mp hj
      set K0 := 2 * (2 ^ j * M ^ k)
      have hK0_ge1 : 1 ≤ K0 :=
        Nat.mul_pos (by decide) (Nat.mul_pos (Nat.one_le_pow j 2 (by decide)) (Nat.one_le_pow k M hM))
      have hsub_icc : Finset.Ioc (2 ^ j * M ^ k) K0 ⊆ Finset.Icc 1 K0 := fun n hn => by
        have hn' := Finset.mem_Ioc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, hn'.2⟩
      have hm := hMVT K0 r hK0_ge1 hr T hT _ hsub_icc bk S χ_of t hprim ht hsep
      refine hm.trans ?_
      have hK0_le : (K0 : ℝ) ≤ 16 * (M : ℝ) ^ k := by
        have h2j : 2 * 2 ^ j ≤ 16 := by
          have : j ≤ 3 := by omega
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) this
          omega
        dsimp [K0]; push_cast
        have h2jr : 2 * (2 : ℝ) ^ j ≤ 16 := by exact_mod_cast h2j
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h2jr (by positivity)
      have hK0_le4 : (K0 : ℝ) ≤ 16 * (M : ℝ) ^ 4 :=
        hK0_le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM_ge1 hk4) (by norm_num))
      have hK0δ : (K0 : ℝ) ^ δ ≤ (16 : ℝ) ^ δ * (M : ℝ) ^ (4 * δ) := by
        calc (K0 : ℝ) ^ δ ≤ (16 * (M : ℝ) ^ 4) ^ δ :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hK0_le4 hδ.le
          _ = (16 : ℝ) ^ δ * ((M : ℝ) ^ (4 : ℕ)) ^ δ := Real.mul_rpow (by norm_num) (by positivity)
          _ = (16 : ℝ) ^ δ * (M : ℝ) ^ (4 * δ) := by
              rw [← Real.rpow_natCast (M : ℝ) 4, ← Real.rpow_mul hM_pos.le]; norm_num
      have hG0' : 0 ≤ ∑ n ∈ Finset.Ioc (2 ^ j * M ^ k) K0, ‖bk n‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      dsimp [D]; gcongr
    have htot := h2k_lb.trans (hcs_k.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsub_mvt) (Nat.cast_nonneg k)))
    rw [← Finset.mul_sum] at htot
    have h16 : (16 * (M : ℝ) ^ k + D) ≤ 16 * ((M : ℝ) ^ k + D) := by linarith
    have hM16 : (M : ℝ) ^ (4 * δ) * (M : ℝ) ^ (12 * δ) ≤ ((M : ℝ) * D) ^ (60 * δ) := by
      rw [← Real.rpow_add hM_pos, show 4 * δ + 12 * δ = 16 * δ by ring]
      calc (M : ℝ) ^ (16 * δ) ≤ ((M : ℝ) * D) ^ (16 * δ) :=
            Real.rpow_le_rpow hM_pos.le (le_mul_of_one_le_right hM_pos.le (by linarith)) (by positivity)
        _ ≤ ((M : ℝ) * D) ^ (60 * δ) := Real.rpow_le_rpow_of_exponent_le hMD_ge1 (by linarith)
    have hmul_S : (S.card : ℝ) * V ^ (2 * k) * G ^ k ≤ Efac * ((M : ℝ) ^ k + D) * G ^ k := by
      calc (S.card : ℝ) * V ^ (2 * k) * G ^ k
          ≤ (k : ℝ) * (Cmvt * (16 * (M : ℝ) ^ k + D) * ((16 : ℝ) ^ δ * (M : ℝ) ^ (4 * δ)) *
              (Cpow * (M : ℝ) ^ (12 * δ) * G ^ k)) := by
            refine htot.trans ?_
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGk_sum (by positivity)) (Nat.cast_nonneg k)
        _ ≤ 4 * (Cmvt * (16 * ((M : ℝ) ^ k + D)) * ((16 : ℝ) ^ δ * (M : ℝ) ^ (4 * δ)) *
              (Cpow * (M : ℝ) ^ (12 * δ) * G ^ k)) := by gcongr
        _ = Cmvt_eff * ((M : ℝ) ^ (4 * δ) * (M : ℝ) ^ (12 * δ)) * ((M : ℝ) ^ k + D) * G ^ k := by
            dsimp [Cmvt_eff]; ring
        _ ≤ Cshell_coef * ((M : ℝ) * D) ^ (60 * δ) * ((M : ℝ) ^ k + D) * G ^ k := by
            have h1 : Cmvt_eff ≤ Cshell_coef := le_max_left _ _
            gcongr
        _ = Efac * ((M : ℝ) ^ k + D) * G ^ k := rfl
    have hdivG := le_of_mul_le_mul_right hmul_S hG_pos_k
    calc (S.card : ℝ) ≤ (Efac * ((M : ℝ) ^ k + D)) / V ^ (2 * k) :=
          (le_div_iff₀ hV_pos_2k).mpr hdivG
      _ = Efac * (((M : ℝ) ^ k + D) / V ^ (2 * k)) := by ring
      _ = Efac * ((M : ℝ) ^ k / V ^ (2 * k) + D / V ^ (2 * k)) := by rw [add_div]
  -- (2) Huxley bound on S.card
  have hHUX_S : (S.card : ℝ) ≤ Efac * ((M : ℝ) ^ k / V ^ (2 * k) + (M : ℝ) ^ k * D / V ^ (6 * k)) := by
    have hsub_hux : ∀ j ∈ Finset.range k,
        ∑ i ∈ S, ‖aZ.aP (χ_of i) (Finset.Ioc (2 ^ j * M ^ k) (2 * (2 ^ j * M ^ k))) bk
          (((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤
        Chux * ((8 : ℝ) ^ (2 * δ) * ((M : ℝ) * D) ^ (8 * δ)) *
          (8 * (M : ℝ) ^ k + 8 * ((M : ℝ) ^ k * D) ^ (1 / 3 : ℝ) * (S.card : ℝ) ^ (2 / 3 : ℝ)) *
          ∑ n ∈ Finset.Ioc (2 ^ j * M ^ k) (2 * (2 ^ j * M ^ k)), ‖bk n‖ ^ 2 := by
      intro j hj
      have hj' : j < k := Finset.mem_range.mp hj
      set Nj := 2 ^ j * M ^ k
      have hNj_ge1 : 1 ≤ Nj :=
        Nat.mul_pos (Nat.one_le_pow j 2 (by decide)) (Nat.one_le_pow k M hM)
      have hW := hHUX Nj r hNj_ge1 hr T hT (Finset.Ioc Nj (2 * Nj)) Subset.rfl bk S χ_of t hprim ht hsep
      dsimp only at hW
      refine hW.trans ?_
      have hNj_le : (Nj : ℝ) ≤ 8 * (M : ℝ) ^ k := by
        have h2j : 2 ^ j ≤ 8 := by
          have : j ≤ 3 := by omega
          exact (Nat.pow_le_pow_right (by decide : 1 ≤ 2) this).trans (by norm_num)
        dsimp [Nj]; push_cast
        have h2jr : (2 : ℝ) ^ j ≤ 8 := by exact_mod_cast h2j
        exact mul_le_mul_of_nonneg_right h2jr (by positivity)
      have hNjD_le4 : (Nj : ℝ) * D ≤ 8 * ((M : ℝ) * D) ^ 4 := by
        have h1 : (M : ℝ) ^ k ≤ (M : ℝ) ^ 4 := pow_le_pow_right₀ hM_ge1 hk4
        have h2 : D ≤ D ^ 4 := by
          calc D = D ^ 1 := (pow_one D).symm
            _ ≤ D ^ 4 := pow_le_pow_right₀ (by linarith) (by decide)
        calc (Nj : ℝ) * D ≤ (8 * (M : ℝ) ^ k) * D := mul_le_mul_of_nonneg_right hNj_le (by linarith)
          _ ≤ (8 * (M : ℝ) ^ 4) * D ^ 4 := by gcongr
          _ = 8 * ((M : ℝ) * D) ^ 4 := by ring
      have hpow2δ : ((Nj : ℝ) * D) ^ (2 * δ) ≤ (8 : ℝ) ^ (2 * δ) * ((M : ℝ) * D) ^ (8 * δ) := by
        calc ((Nj : ℝ) * D) ^ (2 * δ) ≤ (8 * ((M : ℝ) * D) ^ 4) ^ (2 * δ) :=
              Real.rpow_le_rpow (by positivity) hNjD_le4 (by positivity)
          _ = (8 : ℝ) ^ (2 * δ) * (((M : ℝ) * D) ^ (4 : ℕ)) ^ (2 * δ) :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ = (8 : ℝ) ^ (2 * δ) * ((M : ℝ) * D) ^ (8 * δ) := by
              rw [← Real.rpow_natCast ((M : ℝ) * D) 4, ← Real.rpow_mul (by positivity)]
              congr 2; push_cast; ring
      have hpow13 : ((Nj : ℝ) * D) ^ (1 / 3 : ℝ) ≤ 8 * ((M : ℝ) ^ k * D) ^ (1 / 3 : ℝ) := by
        have h1 : (Nj : ℝ) * D ≤ 8 * ((M : ℝ) ^ k * D) := by
          have := mul_le_mul_of_nonneg_right hNj_le (by linarith : 0 ≤ D)
          linarith
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) (by positivity : 0 ≤ (M : ℝ) ^ k * D)] at h2
        have h8 : (8 : ℝ) ^ (1 / 3 : ℝ) ≤ 8 := by
          calc (8 : ℝ) ^ (1 / 3 : ℝ) ≤ (8 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 8 := Real.rpow_one 8
        exact h2.trans (mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg (by positivity : 0 ≤ (M : ℝ) ^ k * D) _))
      set Gj := ∑ n ∈ Finset.Ioc Nj (2 * Nj), ‖bk n‖ ^ 2
      have hGj0 : 0 ≤ Gj := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hfact : (Nj : ℝ) * Gj + ((Nj : ℝ) * D) ^ (1 / 3 : ℝ) * Gj * (S.card : ℝ) ^ (2 / 3 : ℝ) =
          ((Nj : ℝ) + ((Nj : ℝ) * D) ^ (1 / 3 : ℝ) * (S.card : ℝ) ^ (2 / 3 : ℝ)) * Gj := by ring
      rw [hfact]
      calc Chux * ((Nj : ℝ) * ((r : ℝ) * (T + 1))) ^ (2 * δ) *
            (((Nj : ℝ) + ((Nj : ℝ) * ((r : ℝ) * (T + 1))) ^ (1 / 3 : ℝ) * (S.card : ℝ) ^ (2 / 3 : ℝ)) * Gj)
          = Chux * ((Nj : ℝ) * D) ^ (2 * δ) *
              ((Nj : ℝ) + ((Nj : ℝ) * D) ^ (1 / 3 : ℝ) * (S.card : ℝ) ^ (2 / 3 : ℝ)) * Gj := by dsimp [D]; ring
        _ ≤ Chux * ((8 : ℝ) ^ (2 * δ) * ((M : ℝ) * D) ^ (8 * δ)) *
              (8 * (M : ℝ) ^ k + 8 * ((M : ℝ) ^ k * D) ^ (1 / 3 : ℝ) * (S.card : ℝ) ^ (2 / 3 : ℝ)) * Gj := by
            gcongr
    have htot := h2k_lb.trans (hcs_k.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsub_hux) (Nat.cast_nonneg k)))
    rw [← Finset.mul_sum] at htot
    have hM12 : (M : ℝ) ^ (12 * δ) ≤ ((M : ℝ) * D) ^ (12 * δ) :=
      Real.rpow_le_rpow hM_pos.le (le_mul_of_one_le_right hM_pos.le (by linarith)) (by positivity)
    have hMD20 : ((M : ℝ) * D) ^ (8 * δ) * ((M : ℝ) * D) ^ (12 * δ) = ((M : ℝ) * D) ^ (20 * δ) := by
      rw [← Real.rpow_add (by positivity)]; ring_nf
    have hrec_mul : (S.card : ℝ) * V ^ (2 * k) * G ^ k ≤
        Chux_base * ((M : ℝ) * D) ^ (20 * δ) *
          ((M : ℝ) ^ k + ((M : ℝ) ^ k * D) ^ (1 / 3 : ℝ) * (S.card : ℝ) ^ (2 / 3 : ℝ)) * G ^ k := by
      calc (S.card : ℝ) * V ^ (2 * k) * G ^ k
          ≤ (k : ℝ) * (Chux * ((8 : ℝ) ^ (2 * δ) * ((M : ℝ) * D) ^ (8 * δ)) *
              (8 * (M : ℝ) ^ k + 8 * ((M : ℝ) ^ k * D) ^ (1 / 3 : ℝ) * (S.card : ℝ) ^ (2 / 3 : ℝ)) *
              (Cpow * (M : ℝ) ^ (12 * δ) * G ^ k)) := by
            refine htot.trans ?_
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGk_sum (by positivity)) (Nat.cast_nonneg k)
        _ ≤ 4 * (Chux * ((8 : ℝ) ^ (2 * δ) * ((M : ℝ) * D) ^ (8 * δ)) *
              (8 * ((M : ℝ) ^ k + ((M : ℝ) ^ k * D) ^ (1 / 3 : ℝ) * (S.card : ℝ) ^ (2 / 3 : ℝ))) *
              (Cpow * ((M : ℝ) * D) ^ (12 * δ) * G ^ k)) := by
            have heq8 : 8 * (M : ℝ) ^ k + 8 * ((M : ℝ) ^ k * D) ^ (1 / 3 : ℝ) * (S.card : ℝ) ^ (2 / 3 : ℝ) =
                8 * ((M : ℝ) ^ k + ((M : ℝ) ^ k * D) ^ (1 / 3 : ℝ) * (S.card : ℝ) ^ (2 / 3 : ℝ)) := by ring
            rw [heq8]; gcongr
        _ = Chux_base * (((M : ℝ) * D) ^ (8 * δ) * ((M : ℝ) * D) ^ (12 * δ)) *
              ((M : ℝ) ^ k + ((M : ℝ) ^ k * D) ^ (1 / 3 : ℝ) * (S.card : ℝ) ^ (2 / 3 : ℝ)) * G ^ k := by
            dsimp [Chux_base]; ring
        _ = Chux_base * ((M : ℝ) * D) ^ (20 * δ) *
              ((M : ℝ) ^ k + ((M : ℝ) ^ k * D) ^ (1 / 3 : ℝ) * (S.card : ℝ) ^ (2 / 3 : ℝ)) * G ^ k := by
            rw [hMD20]
    have hrec_div : (S.card : ℝ) ≤
        (Chux_base * ((M : ℝ) * D) ^ (20 * δ) * ((M : ℝ) ^ k / V ^ (2 * k))) +
        (Chux_base * ((M : ℝ) * D) ^ (20 * δ) * (((M : ℝ) ^ k * D) ^ (1 / 3 : ℝ) / V ^ (2 * k))) *
          (S.card : ℝ) ^ (2 / 3 : ℝ) := by
      have h1 := le_of_mul_le_mul_right hrec_mul hG_pos_k
      have h2 := (le_div_iff₀ hV_pos_2k).mpr h1
      refine h2.trans_eq ?_; ring
    have hsol := rpow_two_thirds_solve (Nat.cast_nonneg S.card) (by positivity) (by positivity) hrec_div
    refine hsol.trans ?_
    have hcube_pow : (Chux_base * ((M : ℝ) * D) ^ (20 * δ) * (((M : ℝ) ^ k * D) ^ (1 / 3 : ℝ) / V ^ (2 * k))) ^ 3 =
        Chux_base ^ 3 * ((M : ℝ) * D) ^ (60 * δ) * ((M : ℝ) ^ k * D / V ^ (6 * k)) := by
      rw [mul_pow, mul_pow, div_pow, ← pow_mul, show 2 * k * 3 = 6 * k by ring,
        ← Real.rpow_natCast (((M : ℝ) * D) ^ (20 * δ)) 3, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (((M : ℝ) ^ k * D) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul (by positivity)]
      have h1 : (20 * δ) * ((3 : ℕ) : ℝ) = 60 * δ := by push_cast; ring
      have h2 : (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 := by push_cast; norm_num
      rw [h1, h2, Real.rpow_one]
    rw [hcube_pow]
    have hMD20_le : ((M : ℝ) * D) ^ (20 * δ) ≤ ((M : ℝ) * D) ^ (60 * δ) :=
      Real.rpow_le_rpow_of_exponent_le hMD_ge1 (by linarith)
    have hC1 : 2 * Chux_base ≤ Cshell_coef :=
      (le_add_of_nonneg_right (by positivity : 0 ≤ 8 * Chux_base ^ 3)).trans (le_max_right _ _)
    have hC2 : 8 * Chux_base ^ 3 ≤ Cshell_coef :=
      (le_add_of_nonneg_left (by positivity : 0 ≤ 2 * Chux_base)).trans (le_max_right _ _)
    dsimp [Efac]
    have hA' : 2 * (Chux_base * ((M : ℝ) * D) ^ (20 * δ) * ((M : ℝ) ^ k / V ^ (2 * k))) ≤
        Cshell_coef * ((M : ℝ) * D) ^ (60 * δ) * ((M : ℝ) ^ k / V ^ (2 * k)) := by
      have heq : 2 * (Chux_base * ((M : ℝ) * D) ^ (20 * δ) * ((M : ℝ) ^ k / V ^ (2 * k))) =
          (2 * Chux_base) * ((M : ℝ) * D) ^ (20 * δ) * ((M : ℝ) ^ k / V ^ (2 * k)) := by ring
      rw [heq]; gcongr
    have hB' : 8 * (Chux_base ^ 3 * ((M : ℝ) * D) ^ (60 * δ) * ((M : ℝ) ^ k * D / V ^ (6 * k))) ≤
        Cshell_coef * ((M : ℝ) * D) ^ (60 * δ) * ((M : ℝ) ^ k * D / V ^ (6 * k)) := by
      have heq : 8 * (Chux_base ^ 3 * ((M : ℝ) * D) ^ (60 * δ) * ((M : ℝ) ^ k * D / V ^ (6 * k))) =
          (8 * Chux_base ^ 3) * ((M : ℝ) * D) ^ (60 * δ) * ((M : ℝ) ^ k * D / V ^ (6 * k)) := by ring
      rw [heq]; gcongr
    linarith only [hA', hB']
  rcases le_total (D / V ^ (2 * k)) ((M : ℝ) ^ k * D / V ^ (6 * k)) with hle | hge
  · rw [min_eq_left hle]; exact hMVT_S
  · rw [min_eq_right hge]; exact hHUX_S

/-- Algebraic `V`-shell optimization step for `single_dyadic_moment_bound`. -/
private lemma single_shell_Vp_bound {M k : ℕ} {D P p V : ℝ}
    (hM : 1 ≤ M) (hD0 : 0 ≤ D) (hP_pos : 0 < P)
    (hp_lo : 2 * (k : ℝ) ≤ p) (hV_pos : 0 < V) (hV_le_sqM : V ≤ Real.sqrt (M : ℝ))
    (hM_cross_exp : (M : ℝ) ^ (-((p + 2 * (k : ℝ)) / 4)) ≤ (2 : ℝ) ^ (120 : ℝ) * P ^ (-(9 / 20 : ℝ)))
    (hM_peak_exp : (M : ℝ) ^ (-(2 * (k : ℝ))) ≤ (2 : ℝ) ^ (120 : ℝ) * P ^ (-(9 / 20 : ℝ))) :
    ((M : ℝ) ^ k / V ^ (2 * k) + min (D / V ^ (2 * k)) ((M : ℝ) ^ k * D / V ^ (6 * k))) * V ^ p ≤
      (2 : ℝ) ^ (120 : ℝ) * (M : ℝ) ^ (p / 2) * (1 + D / P ^ (9 / 20 : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hpart1 : ((M : ℝ) ^ k / V ^ (2 * k)) * V ^ p ≤ (M : ℝ) ^ (p / 2) := by
    have hVpow : V ^ p / V ^ (2 * k) = V ^ (p - 2 * (k : ℝ)) := by
      rw [← Real.rpow_natCast V (2 * k), ← Real.rpow_sub hV_pos]; push_cast; rfl
    have h1 : V ^ (p - 2 * (k : ℝ)) ≤ ((M : ℝ) ^ (1 / 2 : ℝ)) ^ (p - 2 * (k : ℝ)) := by
      apply Real.rpow_le_rpow hV_pos.le _ (by linarith)
      rwa [← Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul hM_pos.le] at h1
    calc ((M : ℝ) ^ k / V ^ (2 * k)) * V ^ p
        = (M : ℝ) ^ k * (V ^ p / V ^ (2 * k)) := by ring
      _ = (M : ℝ) ^ k * V ^ (p - 2 * (k : ℝ)) := by rw [hVpow]
      _ ≤ (M : ℝ) ^ k * (M : ℝ) ^ ((1 / 2 : ℝ) * (p - 2 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (M : ℝ) ^ (p / 2) := by
          rw [← Real.rpow_natCast (M : ℝ) k, ← Real.rpow_add hM_pos]; congr 1; ring
  have hpart2 : min (D / V ^ (2 * k)) ((M : ℝ) ^ k * D / V ^ (6 * k)) * V ^ p ≤
      (2 : ℝ) ^ (120 : ℝ) * (M : ℝ) ^ (p / 2) * (D / P ^ (9 / 20 : ℝ)) := by
    by_cases hV4 : V ≤ (M : ℝ) ^ (1 / 4 : ℝ)
    · have h1 := mul_le_mul_of_nonneg_right (min_le_left (D / V ^ (2 * k)) ((M : ℝ) ^ k * D / V ^ (6 * k)))
        (Real.rpow_nonneg hV_pos.le p)
      refine h1.trans ?_
      have hVpow : V ^ p / V ^ (2 * k) = V ^ (p - 2 * (k : ℝ)) := by
        rw [← Real.rpow_natCast V (2 * k), ← Real.rpow_sub hV_pos]; push_cast; rfl
      have hVp_le : V ^ (p - 2 * (k : ℝ)) ≤ (M : ℝ) ^ ((p - 2 * (k : ℝ)) / 4) := by
        calc V ^ (p - 2 * (k : ℝ))
            ≤ ((M : ℝ) ^ (1 / 4 : ℝ)) ^ (p - 2 * (k : ℝ)) :=
              Real.rpow_le_rpow hV_pos.le hV4 (by linarith)
          _ = (M : ℝ) ^ ((p - 2 * (k : ℝ)) / 4) := by
              rw [← Real.rpow_mul hM_pos.le]; congr 1; ring
      calc (D / V ^ (2 * k)) * V ^ p
          = D * V ^ (p - 2 * (k : ℝ)) := by rw [div_mul_eq_mul_div, mul_div_assoc, hVpow]
        _ ≤ D * (M : ℝ) ^ ((p - 2 * (k : ℝ)) / 4) := mul_le_mul_of_nonneg_left hVp_le hD0
        _ = D * (M : ℝ) ^ (p / 2) * (M : ℝ) ^ (-((p + 2 * (k : ℝ)) / 4)) := by
            rw [mul_assoc D, ← Real.rpow_add hM_pos]; congr 2; ring
        _ ≤ D * (M : ℝ) ^ (p / 2) * ((2 : ℝ) ^ (120 : ℝ) * P ^ (-(9 / 20 : ℝ))) := by gcongr
        _ = (2 : ℝ) ^ (120 : ℝ) * (M : ℝ) ^ (p / 2) * (D / P ^ (9 / 20 : ℝ)) := by
            rw [Real.rpow_neg hP_pos.le, div_eq_mul_inv]; ring
    · push Not at hV4
      have h1 := mul_le_mul_of_nonneg_right (min_le_right (D / V ^ (2 * k)) ((M : ℝ) ^ k * D / V ^ (6 * k)))
        (Real.rpow_nonneg hV_pos.le p)
      refine h1.trans ?_
      have hVpow : V ^ p / V ^ (6 * k) = V ^ (p - 6 * (k : ℝ)) := by
        rw [← Real.rpow_natCast V (6 * k), ← Real.rpow_sub hV_pos]; push_cast; rfl
      rw [div_mul_eq_mul_div, mul_div_assoc, hVpow]
      by_cases hp6 : p ≤ 6 * (k : ℝ)
      · have hVp_le : V ^ (p - 6 * (k : ℝ)) ≤ (M : ℝ) ^ ((p - 6 * (k : ℝ)) / 4) := by
          have hneg : 0 ≤ 6 * (k : ℝ) - p := by linarith
          have h2 : ((M : ℝ) ^ (1 / 4 : ℝ)) ^ (6 * (k : ℝ) - p) ≤ V ^ (6 * (k : ℝ) - p) :=
            Real.rpow_le_rpow (by positivity) hV4.le hneg
          rw [show p - 6 * (k : ℝ) = -(6 * (k : ℝ) - p) by ring, Real.rpow_neg hV_pos.le,
            show -(6 * (k : ℝ) - p) / 4 = -((6 * (k : ℝ) - p) / 4) by ring, Real.rpow_neg hM_pos.le]
          apply inv_anti₀ (by positivity)
          calc (M : ℝ) ^ ((6 * (k : ℝ) - p) / 4)
              = ((M : ℝ) ^ (1 / 4 : ℝ)) ^ (6 * (k : ℝ) - p) := by
                rw [← Real.rpow_mul hM_pos.le]; congr 1; ring
            _ ≤ V ^ (6 * (k : ℝ) - p) := h2
        calc (M : ℝ) ^ k * D * V ^ (p - 6 * (k : ℝ))
            ≤ (M : ℝ) ^ k * D * (M : ℝ) ^ ((p - 6 * (k : ℝ)) / 4) :=
              mul_le_mul_of_nonneg_left hVp_le (by positivity)
          _ = D * (M : ℝ) ^ (p / 2) * (M : ℝ) ^ (-((p + 2 * (k : ℝ)) / 4)) := by
              rw [mul_comm ((M : ℝ) ^ k) D, mul_assoc D, ← Real.rpow_natCast (M : ℝ) k,
                ← Real.rpow_add hM_pos, mul_assoc D, ← Real.rpow_add hM_pos]; congr 2; ring
          _ ≤ D * (M : ℝ) ^ (p / 2) * ((2 : ℝ) ^ (120 : ℝ) * P ^ (-(9 / 20 : ℝ))) := by gcongr
          _ = (2 : ℝ) ^ (120 : ℝ) * (M : ℝ) ^ (p / 2) * (D / P ^ (9 / 20 : ℝ)) := by
              rw [Real.rpow_neg hP_pos.le, div_eq_mul_inv]; ring
      · push Not at hp6
        have hVp_le : V ^ (p - 6 * (k : ℝ)) ≤ (M : ℝ) ^ ((p - 6 * (k : ℝ)) / 2) := by
          calc V ^ (p - 6 * (k : ℝ))
              ≤ ((M : ℝ) ^ (1 / 2 : ℝ)) ^ (p - 6 * (k : ℝ)) :=
                Real.rpow_le_rpow hV_pos.le (by rwa [← Real.sqrt_eq_rpow]) (by linarith)
            _ = (M : ℝ) ^ ((p - 6 * (k : ℝ)) / 2) := by
                rw [← Real.rpow_mul hM_pos.le]; congr 1; ring
        calc (M : ℝ) ^ k * D * V ^ (p - 6 * (k : ℝ))
            ≤ (M : ℝ) ^ k * D * (M : ℝ) ^ ((p - 6 * (k : ℝ)) / 2) :=
              mul_le_mul_of_nonneg_left hVp_le (by positivity)
          _ = D * (M : ℝ) ^ (p / 2) * (M : ℝ) ^ (-(2 * (k : ℝ))) := by
              rw [mul_comm ((M : ℝ) ^ k) D, mul_assoc D, ← Real.rpow_natCast (M : ℝ) k,
                ← Real.rpow_add hM_pos, mul_assoc D, ← Real.rpow_add hM_pos]; congr 2; ring
          _ ≤ D * (M : ℝ) ^ (p / 2) * ((2 : ℝ) ^ (120 : ℝ) * P ^ (-(9 / 20 : ℝ))) := by gcongr
          _ = (2 : ℝ) ^ (120 : ℝ) * (M : ℝ) ^ (p / 2) * (D / P ^ (9 / 20 : ℝ)) := by
              rw [Real.rpow_neg hP_pos.le, div_eq_mul_inv]; ring
  have h2_120 : (1 : ℝ) ≤ (2 : ℝ) ^ (120 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have h1' : (M : ℝ) ^ (p / 2) ≤ (2 : ℝ) ^ (120 : ℝ) * (M : ℝ) ^ (p / 2) :=
    le_mul_of_one_le_left (by positivity) h2_120
  rw [add_mul]; linarith

/-- Dyadic level-set `p`-th moment bound for a single dyadic Dirichlet polynomial `A ⊆ Ioc M (2 * M)`. -/
theorem single_dyadic_moment_bound (δ : ℝ) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M k r : ℕ) (T p P y : ℝ),
        1 ≤ M → 1 ≤ k → k ≤ 4 → 1 ≤ r → 1 ≤ T →
        2 * (k : ℝ) ≤ p → p ≤ 24 → 1 ≤ P → 0 < y →
        P ^ y / (2 : ℝ) ^ (10 : ℕ) ≤ (M : ℝ) → (M : ℝ) ≤ P ^ y →
        (9 / 20 : ℝ) ≤ 2 * (k : ℝ) * y →
        (9 / 5 : ℝ) - 2 * (k : ℝ) * y ≤ y * p →
        (9 / 20 : ℝ) ≤ y * p / 2 →
        ∀ (A : Finset ℕ), A ⊆ Finset.Ioc M (2 * M) → ∀ (a : ℕ → ℂ),
        ∀ {ι : Type} [DecidableEq ι] (R : Finset ι) (χ_of : ι → DirichletCharacter ℂ r) (t : ι → ℝ),
        (∀ i ∈ R, (χ_of i).IsPrimitive) →
        (∀ i ∈ R, |t i| ≤ T) →
        (∀ i ∈ R, ∀ j ∈ R, χ_of i = χ_of j → i ≠ j → 1 ≤ |t i - t j|) →
        let D : ℝ := (r : ℝ) * (T + 1)
        let G : ℝ := ∑ n ∈ A, ‖a n‖ ^ 2
        (∑ i ∈ R, ‖aZ.aP (χ_of i) A a (((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I)‖ ^ p) ≤
          C * ((M : ℝ) * D) ^ (65 * δ) * (G * (M : ℝ)) ^ (p / 2) *
            (1 + D / P ^ (9 / 20 : ℝ)) := by
  obtain ⟨Cshell_coef, hCshell_coef, hSHELL⟩ := shell_card_bound δ hδ hδ4
  obtain ⟨Clog, hClog, hlog⟩ := log_two_mul_le_rpow δ hδ
  set Cbig : ℝ := 3 * (2 : ℝ) ^ (120 : ℝ) + 2 * Clog * (2 : ℝ) ^ (144 : ℝ) * Cshell_coef
  have hCbig : 0 < Cbig := by dsimp [Cbig]; positivity
  refine ⟨Cbig, hCbig, ?_⟩
  intro M k r T p P y hM hk1 hk4 hr hT hp_lo hp_hi hP hy hM_lo hM_hi h2ky hcr hhalf A hA a ι _ R χ_of t hprim ht hsep D G
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hD_ge2 : (2 : ℝ) ≤ D := by
    dsimp [D]
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have hMD_ge1 : (1 : ℝ) ≤ (M : ℝ) * D := by nlinarith
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hP_pos : 0 < P := by linarith
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hp_pos : 0 < p := by linarith
  by_cases hG_eq0 : G = 0
  · have ha0 : ∀ n ∈ A, a n = 0 := by
      intro n hn
      have hsq0 : ‖a n‖ ^ 2 = 0 := by
        have hle := Finset.single_le_sum (f := fun m => ‖a m‖ ^ 2) (fun _ _ => sq_nonneg _) hn
        dsimp [G] at hG_eq0; linarith [sq_nonneg ‖a n‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hsum0 : ∑ i ∈ R, ‖aZ.aP (χ_of i) A a (((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I)‖ ^ p = 0 := by
      apply Finset.sum_eq_zero; intro i _
      have haP0 : aZ.aP (χ_of i) A a (((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I) = 0 := by
        unfold aZ.aP; apply Finset.sum_eq_zero; intro n hn; rw [ha0 n hn, zero_mul, zero_mul]
      rw [haP0, norm_zero, Real.zero_rpow hp_pos.ne']
    rw [hsum0]; positivity
  · have hG_pos : 0 < G := lt_of_le_of_ne hG0 (Ne.symm hG_eq0)
    let F : ι → ℂ := fun i => aZ.aP (χ_of i) A a (((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I)
    set U0 : ℝ := Real.sqrt G
    have hU0_pos : 0 < U0 := Real.sqrt_pos.mpr hG_pos
    have hF_triv : ∀ i ∈ R, ‖F i‖ ≤ Real.sqrt (M : ℝ) * U0 := by
      intro i _
      have h1 := aZ.azc A (fun n => a n * χ_of i (n : ZMod r) *
        (n : ℂ) ^ (-(((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I)))
      have hcardA : (A.card : ℝ) ≤ (M : ℝ) := by
        have hle := Finset.card_le_card hA
        rw [Nat.card_Ioc] at hle
        exact_mod_cast (hle.trans_eq (by omega : 2 * M - M = M))
      have hterm : ∑ n ∈ A, ‖a n * χ_of i (n : ZMod r) *
          (n : ℂ) ^ (-(((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I))‖ ^ 2 ≤ G := by
        apply Finset.sum_le_sum; intro n hn
        have hn_pos : 0 < n := by have := (Finset.mem_Ioc.mp (hA hn)).1; omega
        rw [norm_mul, norm_mul, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn_pos.ne')]
        have hlog_n : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_log (by positivity)]
        rw [hlog_n, show (Real.log (n : ℝ) : ℂ) * -(((2 * Real.pi * t i : ℝ) : ℂ) * Complex.I) =
            ((-(Real.log (n : ℝ) * (2 * Real.pi * t i)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        have hχle : ‖χ_of i (n : ZMod r)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
        have hm : ‖a n‖ * ‖χ_of i (n : ZMod r)‖ ≤ ‖a n‖ := mul_le_of_le_one_right (norm_nonneg _) hχle
        exact pow_le_pow_left₀ (by positivity) hm 2
      have hsq : ‖F i‖ ^ 2 ≤ (M : ℝ) * G :=
        h1.trans (mul_le_mul hcardA hterm (Finset.sum_nonneg fun _ _ => sq_nonneg _) hM_pos.le)
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hM_pos.le] at this
    have hM_inv_pow : ∀ (e : ℝ), 0 ≤ e → e ≤ 12 →
        (M : ℝ) ^ (-e) ≤ (2 : ℝ) ^ (120 : ℝ) * P ^ (-(y * e)) := by
      intro e he0 he12
      rw [Real.rpow_neg hM_pos.le, Real.rpow_neg hP_pos.le]
      have h1 : (P ^ y / (2 : ℝ) ^ (10 : ℕ)) ^ e ≤ (M : ℝ) ^ e :=
        Real.rpow_le_rpow (by positivity) hM_lo he0
      have h2 : (P ^ y / (2 : ℝ) ^ (10 : ℕ)) ^ e = P ^ (y * e) / ((2 : ℝ) ^ (10 : ℕ)) ^ e := by
        rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hP_pos.le]
      rw [h2] at h1
      have h3 : ((2 : ℝ) ^ (10 : ℕ)) ^ e ≤ (2 : ℝ) ^ (120 : ℝ) := by
        rw [← Real.rpow_natCast (2 : ℝ) 10, ← Real.rpow_mul (by norm_num)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num); push_cast; linarith
      have hinv := inv_anti₀ (by positivity) h1
      rw [inv_div] at hinv
      calc ((M : ℝ) ^ e)⁻¹ ≤ ((2 : ℝ) ^ (10 : ℕ)) ^ e / P ^ (y * e) := hinv
        _ ≤ (2 : ℝ) ^ (120 : ℝ) / P ^ (y * e) := div_le_div_of_nonneg_right h3 (by positivity)
        _ = (2 : ℝ) ^ (120 : ℝ) * (P ^ (y * e))⁻¹ := by rw [div_eq_mul_inv]
    have hM_small_exp : (M : ℝ) ^ (-(p / 2)) ≤ (2 : ℝ) ^ (120 : ℝ) * P ^ (-(9 / 20 : ℝ)) := by
      refine (hM_inv_pow (p / 2) (by linarith) (by linarith)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.rpow_neg hP_pos.le, Real.rpow_neg hP_pos.le]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hP (by linarith))
    have hM_cross_exp : (M : ℝ) ^ (-((p + 2 * (k : ℝ)) / 4)) ≤ (2 : ℝ) ^ (120 : ℝ) * P ^ (-(9 / 20 : ℝ)) := by
      have hk_r : (k : ℝ) ≤ 4 := by exact_mod_cast hk4
      refine (hM_inv_pow ((p + 2 * (k : ℝ)) / 4) (by linarith) (by linarith)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.rpow_neg hP_pos.le, Real.rpow_neg hP_pos.le]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hP (by linarith))
    have hM_peak_exp : (M : ℝ) ^ (-(2 * (k : ℝ))) ≤ (2 : ℝ) ^ (120 : ℝ) * P ^ (-(9 / 20 : ℝ)) := by
      have hk_r : (k : ℝ) ≤ 4 := by exact_mod_cast hk4
      refine (hM_inv_pow (2 * (k : ℝ)) (by positivity) (by linarith)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.rpow_neg hP_pos.le, Real.rpow_neg hP_pos.le]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hP (by linarith))
    rw [← Finset.sum_filter_add_sum_filter_not R (fun i => ‖F i‖ < U0)]
    have hsmall : ∑ i ∈ R.filter (fun i => ‖F i‖ < U0), ‖F i‖ ^ p ≤
        3 * (2 : ℝ) ^ (120 : ℝ) * (G * (M : ℝ)) ^ (p / 2) * (D / P ^ (9 / 20 : ℝ)) := by
      have hterm : ∀ i ∈ R.filter (fun i => ‖F i‖ < U0), ‖F i‖ ^ p ≤ G ^ (p / 2) := by
        intro i hi
        have hlt := (Finset.mem_filter.mp hi).2
        have h1 := Real.rpow_le_rpow (norm_nonneg _) hlt.le hp_pos.le
        dsimp [U0] at h1
        rwa [Real.sqrt_eq_rpow, ← Real.rpow_mul hG0, show (1 / 2 : ℝ) * p = p / 2 by ring] at h1
      have hcard := card_separated_le hr hT (R.filter (fun i => ‖F i‖ < U0)) χ_of t
        (fun i hi => ht i (Finset.mem_filter.mp hi).1)
        (fun i hi j hj => hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1)
      calc ∑ i ∈ R.filter (fun i => ‖F i‖ < U0), ‖F i‖ ^ p
          ≤ ∑ _i ∈ R.filter (fun i => ‖F i‖ < U0), G ^ (p / 2) := Finset.sum_le_sum hterm
        _ = ((R.filter (fun i => ‖F i‖ < U0)).card : ℝ) * G ^ (p / 2) := by simp
        _ ≤ (3 * D) * G ^ (p / 2) := mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) (by positivity)
        _ = 3 * D * (G * (M : ℝ)) ^ (p / 2) * (M : ℝ) ^ (-(p / 2)) := by
            rw [Real.mul_rpow hG0 hM_pos.le, mul_assoc (3 * D), mul_assoc (G ^ (p / 2)),
              ← Real.rpow_add hM_pos, add_neg_cancel, Real.rpow_zero, mul_one]
        _ ≤ 3 * D * (G * (M : ℝ)) ^ (p / 2) * ((2 : ℝ) ^ (120 : ℝ) * P ^ (-(9 / 20 : ℝ))) := by gcongr
        _ = 3 * (2 : ℝ) ^ (120 : ℝ) * (G * (M : ℝ)) ^ (p / 2) * (D / P ^ (9 / 20 : ℝ)) := by
            rw [Real.rpow_neg hP_pos.le, div_eq_mul_inv]; ring
    set Rlarge := R.filter (fun i => ¬ ‖F i‖ < U0)
    set Msh := Nat.log 2 M + 1
    have hMsh_le : (Msh : ℝ) ≤ 2 * Clog * (M : ℝ) ^ δ := by
      have hlog_cmp : Nat.log 2 M ≤ 2 * Nat.log 3 (2 * M) + 1 := by
        have h1 : 2 ^ Nat.log 2 M ≤ M := Nat.pow_log_le_self 2 (by omega)
        have h2 : 2 * M < 3 ^ (Nat.log 3 (2 * M) + 1) := Nat.lt_pow_succ_log_self (by decide) (2 * M)
        have h3 : 3 ^ (Nat.log 3 (2 * M) + 1) ≤ 4 ^ (Nat.log 3 (2 * M) + 1) :=
          Nat.pow_le_pow_left (by decide) _
        have h4 : 4 ^ (Nat.log 3 (2 * M) + 1) = 2 ^ (2 * Nat.log 3 (2 * M) + 2) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul,
            show 2 * (Nat.log 3 (2 * M) + 1) = 2 * Nat.log 3 (2 * M) + 2 by ring]
        have h5 : 2 ^ Nat.log 2 M < 2 ^ (2 * Nat.log 3 (2 * M) + 2) := by omega
        have h6 : Nat.log 2 M < 2 * Nat.log 3 (2 * M) + 2 := (Nat.pow_lt_pow_iff_right (by decide)).mp h5
        omega
      have h1 : (Msh : ℝ) ≤ 2 * ((Nat.log 3 (2 * M) + 1 : ℕ) : ℝ) := by
        dsimp [Msh]; exact_mod_cast (by omega : Nat.log 2 M + 1 ≤ 2 * (Nat.log 3 (2 * M) + 1))
      have h2 := hlog M hM
      push_cast at h1; linarith
    set shell : ℕ → Finset ι := fun m =>
      Rlarge.filter (fun i => (2 : ℝ) ^ m * U0 ≤ ‖F i‖ ∧ ‖F i‖ < (2 : ℝ) ^ (m + 1) * U0)
    have hcover : Rlarge ⊆ (Finset.range Msh).biUnion shell := by
      intro i hi
      have hiR := (Finset.mem_filter.mp hi).1
      have hgeU0 : U0 ≤ ‖F i‖ := le_of_not_gt (Finset.mem_filter.mp hi).2
      have hle_triv := hF_triv i hiR
      have hratio_ge1 : 1 ≤ ‖F i‖ / U0 := (one_le_div hU0_pos).mpr hgeU0
      set m := Nat.log 2 ⌊‖F i‖ / U0⌋₊
      have hfl_ge1 : 1 ≤ ⌊‖F i‖ / U0⌋₊ := Nat.one_le_iff_ne_zero.mpr (by
        intro h0; have := Nat.floor_eq_zero.mp h0; linarith)
      have hfl_le_M : ⌊‖F i‖ / U0⌋₊ ≤ M := by
        apply Nat.floor_le_of_le
        rw [div_le_iff₀ hU0_pos]
        have hsqM : Real.sqrt (M : ℝ) ≤ (M : ℝ) := by
          have hMsq : (M : ℝ) ≤ (M : ℝ) ^ 2 := by
            simpa [sq] using mul_le_mul_of_nonneg_left hM_ge1 hM_pos.le
          have := Real.sqrt_le_sqrt hMsq
          rwa [Real.sqrt_sq hM_pos.le] at this
        exact hle_triv.trans (mul_le_mul_of_nonneg_right hsqM hU0_pos.le)
      have hm_lt : m < Msh := by
        dsimp [m, Msh]; exact Nat.lt_succ_of_le (Nat.log_mono_right hfl_le_M)
      refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm_lt, Finset.mem_filter.mpr ⟨hi, ?_, ?_⟩⟩
      · have h1 : (2 : ℝ) ^ m ≤ (⌊‖F i‖ / U0⌋₊ : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega : ⌊‖F i‖ / U0⌋₊ ≠ 0)
        have h2 : (⌊‖F i‖ / U0⌋₊ : ℝ) ≤ ‖F i‖ / U0 := Nat.floor_le (by positivity)
        rw [← le_div_iff₀ hU0_pos]; exact h1.trans h2
      · have h1 : ⌊‖F i‖ / U0⌋₊ < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) _
        have h2 : ‖F i‖ / U0 < ((⌊‖F i‖ / U0⌋₊ + 1 : ℕ) : ℝ) := by
          push_cast; exact Nat.lt_floor_add_one _
        have h3 : ((⌊‖F i‖ / U0⌋₊ + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
          exact_mod_cast (by omega : ⌊‖F i‖ / U0⌋₊ + 1 ≤ 2 ^ (m + 1))
        rw [← div_lt_iff₀ hU0_pos]; exact h2.trans_le h3
    have hshell_bound : ∀ m ∈ Finset.range Msh,
        ∑ i ∈ shell m, ‖F i‖ ^ p ≤
          (2 : ℝ) ^ (144 : ℝ) * Cshell_coef * ((M : ℝ) * D) ^ (60 * δ) *
            (G * (M : ℝ)) ^ (p / 2) * (1 + D / P ^ (9 / 20 : ℝ)) := by
      intro m _
      set S := shell m
      by_cases hSne : S.Nonempty
      · obtain ⟨i0, hi0⟩ := hSne
        set V : ℝ := (2 : ℝ) ^ m
        have hV_ge1 : 1 ≤ V := one_le_pow₀ (by norm_num)
        have hV_pos : 0 < V := by linarith
        have hV_le_sqM : V ≤ Real.sqrt (M : ℝ) := by
          have h1 := (Finset.mem_filter.mp hi0).2.1
          have h2 := hF_triv i0 (Finset.mem_filter.mp (Finset.mem_filter.mp hi0).1).1
          exact le_of_mul_le_mul_right (h1.trans h2) hU0_pos
        have hS_sub : S ⊆ R := fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
        set Efac : ℝ := Cshell_coef * ((M : ℝ) * D) ^ (60 * δ)
        have hEfac_pos : 0 < Efac := by positivity
        have hS_comb : (S.card : ℝ) ≤ Efac *
            ((M : ℝ) ^ k / V ^ (2 * k) + min (D / V ^ (2 * k)) ((M : ℝ) ^ k * D / V ^ (6 * k))) :=
          hSHELL M k r T V hM hk1 hk4 hr hT hV_ge1 A hA a S χ_of t
            (fun i hi => hprim i (hS_sub hi)) (fun i hi => ht i (hS_sub hi))
            (fun i hi j hj => hsep i (hS_sub hi) j (hS_sub hj)) hG_pos
            (fun i hi => (Finset.mem_filter.mp hi).2.1)
        -- Multiply by (2 * V * U0)^p ≤ 2^24 * V^p * G^(p/2)
        have h2p : (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (24 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have hshell_up : ∑ i ∈ S, ‖F i‖ ^ p ≤ (2 : ℝ) ^ (24 : ℝ) * ((S.card : ℝ) * V ^ p * G ^ (p / 2)) := by
          have hterm : ∀ i ∈ S, ‖F i‖ ^ p ≤ (2 : ℝ) ^ (24 : ℝ) * (V ^ p * G ^ (p / 2)) := by
            intro i hi
            have hlt := (Finset.mem_filter.mp hi).2.2
            have heq : (2 : ℝ) ^ (m + 1) * U0 = 2 * V * U0 := by dsimp [V]; rw [pow_succ]; ring
            rw [heq] at hlt
            have h1 := Real.rpow_le_rpow (norm_nonneg _) hlt.le (by linarith : 0 ≤ p)
            rw [Real.mul_rpow (by positivity) hU0_pos.le, Real.mul_rpow (by norm_num) hV_pos.le] at h1
            have hU0p : U0 ^ p = G ^ (p / 2) := by
              dsimp [U0]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hG0, show (1 / 2 : ℝ) * p = p / 2 by ring]
            rw [hU0p] at h1
            calc ‖F i‖ ^ p ≤ (2 : ℝ) ^ p * V ^ p * G ^ (p / 2) := h1
              _ ≤ (2 : ℝ) ^ (24 : ℝ) * (V ^ p * G ^ (p / 2)) := by
                  rw [mul_assoc]; exact mul_le_mul_of_nonneg_right h2p (by positivity)
          calc ∑ i ∈ S, ‖F i‖ ^ p
              ≤ ∑ _i ∈ S, ((2 : ℝ) ^ (24 : ℝ) * (V ^ p * G ^ (p / 2))) := Finset.sum_le_sum hterm
            _ = (S.card : ℝ) * ((2 : ℝ) ^ (24 : ℝ) * (V ^ p * G ^ (p / 2))) := by simp
            _ = (2 : ℝ) ^ (24 : ℝ) * ((S.card : ℝ) * V ^ p * G ^ (p / 2)) := by ring
        -- Assemble shell bound via `single_shell_Vp_bound`
        have hS_Vp : (S.card : ℝ) * V ^ p ≤
            (2 : ℝ) ^ (120 : ℝ) * Efac * (M : ℝ) ^ (p / 2) * (1 + D / P ^ (9 / 20 : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_right hS_comb (Real.rpow_nonneg hV_pos.le p)
          have hvp := single_shell_Vp_bound hM (by linarith : 0 ≤ D) hP_pos hp_lo hV_pos
            hV_le_sqM hM_cross_exp hM_peak_exp
          calc (S.card : ℝ) * V ^ p
              ≤ Efac * (((M : ℝ) ^ k / V ^ (2 * k) +
                  min (D / V ^ (2 * k)) ((M : ℝ) ^ k * D / V ^ (6 * k))) * V ^ p) := by
                simpa only [mul_assoc] using h1
            _ ≤ Efac * ((2 : ℝ) ^ (120 : ℝ) * (M : ℝ) ^ (p / 2) * (1 + D / P ^ (9 / 20 : ℝ))) :=
                mul_le_mul_of_nonneg_left hvp hEfac_pos.le
            _ = (2 : ℝ) ^ (120 : ℝ) * Efac * (M : ℝ) ^ (p / 2) * (1 + D / P ^ (9 / 20 : ℝ)) := by ring
        calc ∑ i ∈ S, ‖F i‖ ^ p
            ≤ (2 : ℝ) ^ (24 : ℝ) * ((S.card : ℝ) * V ^ p * G ^ (p / 2)) := hshell_up
          _ ≤ (2 : ℝ) ^ (24 : ℝ) * (((2 : ℝ) ^ (120 : ℝ) * Efac * (M : ℝ) ^ (p / 2) *
                (1 + D / P ^ (9 / 20 : ℝ))) * G ^ (p / 2)) := by gcongr
          _ = (2 : ℝ) ^ (144 : ℝ) * Cshell_coef * ((M : ℝ) * D) ^ (60 * δ) *
                (G * (M : ℝ)) ^ (p / 2) * (1 + D / P ^ (9 / 20 : ℝ)) := by
              have h2pow : (2 : ℝ) ^ (24 : ℝ) * (2 : ℝ) ^ (120 : ℝ) = (2 : ℝ) ^ (144 : ℝ) := by
                rw [← Real.rpow_add (by norm_num)]; norm_num
              rw [Real.mul_rpow hG0 hM_pos.le]
              dsimp [Efac]
              calc (2 : ℝ) ^ (24 : ℝ) * ((2 : ℝ) ^ (120 : ℝ) * (Cshell_coef * ((M : ℝ) * D) ^ (60 * δ)) *
                      (M : ℝ) ^ (p / 2) * (1 + D / P ^ (9 / 20 : ℝ)) * G ^ (p / 2))
                  = ((2 : ℝ) ^ (24 : ℝ) * (2 : ℝ) ^ (120 : ℝ)) * Cshell_coef * ((M : ℝ) * D) ^ (60 * δ) *
                      (G ^ (p / 2) * (M : ℝ) ^ (p / 2)) * (1 + D / P ^ (9 / 20 : ℝ)) := by ring
                _ = (2 : ℝ) ^ (144 : ℝ) * Cshell_coef * ((M : ℝ) * D) ^ (60 * δ) *
                      (G ^ (p / 2) * (M : ℝ) ^ (p / 2)) * (1 + D / P ^ (9 / 20 : ℝ)) := by rw [h2pow]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.sum_empty]; positivity
    -- Sum over shells m < Msh and combine with hsmall
    have hlarge : ∑ i ∈ Rlarge, ‖F i‖ ^ p ≤
        (2 * Clog * (2 : ℝ) ^ (144 : ℝ) * Cshell_coef) * ((M : ℝ) * D) ^ (65 * δ) *
          (G * (M : ℝ)) ^ (p / 2) * (1 + D / P ^ (9 / 20 : ℝ)) := by
      have hshell_disj : Set.PairwiseDisjoint (Finset.range Msh : Set ℕ) shell := by
        intro m1 _ m2 _ hne
        change Disjoint (shell m1) (shell m2)
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        have h1 := (Finset.mem_filter.mp hi1).2
        have h2 := (Finset.mem_filter.mp hi2).2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hp : (2 : ℝ) ^ (m1 + 1) ≤ (2 : ℝ) ^ m2 :=
            pow_le_pow_right₀ (by norm_num) hlt
          nlinarith
        · have hp : (2 : ℝ) ^ (m2 + 1) ≤ (2 : ℝ) ^ m1 :=
            pow_le_pow_right₀ (by norm_num) hgt
          nlinarith
      have hbi : ∑ i ∈ Rlarge, ‖F i‖ ^ p ≤ ∑ m ∈ Finset.range Msh, ∑ i ∈ shell m, ‖F i‖ ^ p := by
        calc ∑ i ∈ Rlarge, ‖F i‖ ^ p
            ≤ ∑ i ∈ (Finset.range Msh).biUnion shell, ‖F i‖ ^ p :=
              Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _)
          _ = ∑ m ∈ Finset.range Msh, ∑ i ∈ shell m, ‖F i‖ ^ p := Finset.sum_biUnion hshell_disj
      have hMsh_MD : (Msh : ℝ) ≤ 2 * Clog * ((M : ℝ) * D) ^ δ :=
        hMsh_le.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hM_pos.le (le_mul_of_one_le_right hM_pos.le (by linarith)) hδ.le) (by positivity))
      have hMD61 : ((M : ℝ) * D) ^ δ * ((M : ℝ) * D) ^ (60 * δ) ≤ ((M : ℝ) * D) ^ (65 * δ) := by
        rw [← Real.rpow_add (by positivity), show δ + 60 * δ = 61 * δ by ring]
        exact Real.rpow_le_rpow_of_exponent_le hMD_ge1 (by linarith)
      calc ∑ i ∈ Rlarge, ‖F i‖ ^ p
          ≤ ∑ m ∈ Finset.range Msh, ∑ i ∈ shell m, ‖F i‖ ^ p := hbi
        _ ≤ ∑ _m ∈ Finset.range Msh,
              ((2 : ℝ) ^ (144 : ℝ) * Cshell_coef * ((M : ℝ) * D) ^ (60 * δ) *
                (G * (M : ℝ)) ^ (p / 2) * (1 + D / P ^ (9 / 20 : ℝ))) := Finset.sum_le_sum hshell_bound
        _ = (Msh : ℝ) * ((2 : ℝ) ^ (144 : ℝ) * Cshell_coef * ((M : ℝ) * D) ^ (60 * δ) *
              (G * (M : ℝ)) ^ (p / 2) * (1 + D / P ^ (9 / 20 : ℝ))) := by simp
        _ ≤ (2 * Clog * ((M : ℝ) * D) ^ δ) * ((2 : ℝ) ^ (144 : ℝ) * Cshell_coef * ((M : ℝ) * D) ^ (60 * δ) *
              (G * (M : ℝ)) ^ (p / 2) * (1 + D / P ^ (9 / 20 : ℝ))) :=
            mul_le_mul_of_nonneg_right hMsh_MD (by positivity)
        _ = (2 * Clog * (2 : ℝ) ^ (144 : ℝ) * Cshell_coef) *
              (((M : ℝ) * D) ^ δ * ((M : ℝ) * D) ^ (60 * δ)) *
              (G * (M : ℝ)) ^ (p / 2) * (1 + D / P ^ (9 / 20 : ℝ)) := by ring
        _ ≤ (2 * Clog * (2 : ℝ) ^ (144 : ℝ) * Cshell_coef) * ((M : ℝ) * D) ^ (65 * δ) *
              (G * (M : ℝ)) ^ (p / 2) * (1 + D / P ^ (9 / 20 : ℝ)) := by gcongr
    have hMD65_ge1 : 1 ≤ ((M : ℝ) * D) ^ (65 * δ) := Real.one_le_rpow hMD_ge1 (by positivity)
    have hsmall2 : ∑ i ∈ R.filter (fun i => ‖F i‖ < U0), ‖F i‖ ^ p ≤
        (3 * (2 : ℝ) ^ (120 : ℝ)) * ((M : ℝ) * D) ^ (65 * δ) *
          (G * (M : ℝ)) ^ (p / 2) * (1 + D / P ^ (9 / 20 : ℝ)) := by
      refine hsmall.trans ?_
      have h1 : D / P ^ (9 / 20 : ℝ) ≤ 1 + D / P ^ (9 / 20 : ℝ) := by linarith
      calc 3 * (2 : ℝ) ^ (120 : ℝ) * (G * (M : ℝ)) ^ (p / 2) * (D / P ^ (9 / 20 : ℝ))
          = (3 * (2 : ℝ) ^ (120 : ℝ)) * 1 * (G * (M : ℝ)) ^ (p / 2) * (D / P ^ (9 / 20 : ℝ)) := by ring
        _ ≤ (3 * (2 : ℝ) ^ (120 : ℝ)) * ((M : ℝ) * D) ^ (65 * δ) *
              (G * (M : ℝ)) ^ (p / 2) * (1 + D / P ^ (9 / 20 : ℝ)) := by gcongr
    calc (∑ i ∈ R.filter (fun i => ‖F i‖ < U0), ‖F i‖ ^ p) + ∑ i ∈ Rlarge, ‖F i‖ ^ p
        ≤ (3 * (2 : ℝ) ^ (120 : ℝ)) * ((M : ℝ) * D) ^ (65 * δ) *
            (G * (M : ℝ)) ^ (p / 2) * (1 + D / P ^ (9 / 20 : ℝ)) +
          (2 * Clog * (2 : ℝ) ^ (144 : ℝ) * Cshell_coef) * ((M : ℝ) * D) ^ (65 * δ) *
            (G * (M : ℝ)) ^ (p / 2) * (1 + D / P ^ (9 / 20 : ℝ)) := add_le_add hsmall2 hlarge
      _ = Cbig * ((M : ℝ) * D) ^ (65 * δ) * (G * (M : ℝ)) ^ (p / 2) * (1 + D / P ^ (9 / 20 : ℝ)) := by
          dsimp [Cbig]; ring

/-- Moment bound for a grouped product `∏ i ∈ t, aP χ (Ioc (M i) (2 * M i)) (a i) s` (`1 ≤ t.card ≤ 10`),
    splitting the convolution into at most `t.card ≤ 10` dyadic intervals. -/
theorem group_dyadic_moment_bound (δ : ℝ) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {κ : Type*} [DecidableEq κ] (t : Finset κ), 1 ≤ t.card → t.card ≤ 10 →
      ∀ (M : κ → ℕ) (a : κ → ℕ → ℂ) (A : κ → ℝ),
      (∀ i ∈ t, 1 ≤ M i) → (∀ i ∈ t, 0 ≤ A i) →
      (∀ i ∈ t, ∀ n ∈ Finset.Ioc (M i) (2 * M i), ‖a i n‖ ≤ A i) →
      ∀ (k r : ℕ) (T p P y : ℝ),
        1 ≤ k → k ≤ 4 → 1 ≤ r → 1 ≤ T →
        2 * (k : ℝ) ≤ p → p ≤ 24 → 1 ≤ P → 0 < y → y ≤ 1 →
        ((∏ i ∈ t, (2 * M i) : ℕ) : ℝ) = P ^ y →
        (9 / 20 : ℝ) ≤ 2 * (k : ℝ) * y →
        (9 / 5 : ℝ) - 2 * (k : ℝ) * y ≤ y * p →
        (9 / 20 : ℝ) ≤ y * p / 2 →
        ∀ {ι : Type} [DecidableEq ι] (R : Finset ι) (χ_of : ι → DirichletCharacter ℂ r) (tf : ι → ℝ),
        (∀ u ∈ R, (χ_of u).IsPrimitive) →
        (∀ u ∈ R, |tf u| ≤ T) →
        (∀ u ∈ R, ∀ v ∈ R, χ_of u = χ_of v → u ≠ v → 1 ≤ |tf u - tf v|) →
        let D : ℝ := (r : ℝ) * (T + 1)
        let At : ℝ := ∏ i ∈ t, A i
        (∑ u ∈ R, ‖∏ i ∈ t, aZ.aP (χ_of u) (Finset.Ioc (M i) (2 * M i)) (a i)
            (((2 * Real.pi * tf u : ℝ) : ℂ) * Complex.I)‖ ^ p) ≤
          C * (P * D) ^ (185 * δ) * (At * P ^ y) ^ p * (1 + D / P ^ (9 / 20 : ℝ)) := by
  obtain ⟨Cconv, hCconv, hCONV⟩ := prod_dyadic_conv δ hδ
  obtain ⟨Cmom, hCmom, hMOM⟩ := single_dyadic_moment_bound δ hδ hδ4
  set Cgrp : ℝ := (10 : ℝ) ^ (25 : ℕ) * Cmom * (max 1 Cconv) ^ (12 : ℕ)
  have hCgrp_pos : 0 < Cgrp := by
    dsimp [Cgrp]
    exact mul_pos (mul_pos (pow_pos (by norm_num) 25) hCmom) (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) 12)
  refine ⟨Cgrp, hCgrp_pos, ?_⟩
  intro κ _ t ht1 ht10 M a A hM hA ha k r T p P y hk1 hk4 hr hT hp_lo hp_hi hP hy hy1 hUt_eq h2ky hcr hhalf ι _ R χ_of tf hprim htf hsep D At
  set Lt : ℕ := ∏ i ∈ t, M i
  set Ut : ℕ := ∏ i ∈ t, (2 * M i)
  have hUt_eq_pow : Ut = 2 ^ t.card * Lt := by
    dsimp [Ut, Lt]; rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hLt_ge1 : 1 ≤ Lt := Finset.one_le_prod' fun i hi => hM i hi
  have htne : t.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨b, hb_eq, hb_l2⟩ := hCONV t htne ht10 M a A hM hA ha
  -- Split b over the t.card dyadic intervals Ioc (2^j * Lt) (2 * (2^j * Lt))
  have hsplit : ∀ u : ι,
      (∏ i ∈ t, aZ.aP (χ_of u) (Finset.Ioc (M i) (2 * M i)) (a i)
        (((2 * Real.pi * tf u : ℝ) : ℂ) * Complex.I)) =
      ∑ j ∈ Finset.range t.card,
        aZ.aP (χ_of u) (Finset.Ioc (2 ^ j * Lt) (2 * (2 ^ j * Lt))) b
          (((2 * Real.pi * tf u : ℝ) : ℂ) * Complex.I) := fun u => by
    rw [hb_eq]
    change aZ.aP (χ_of u) (Finset.Ioc Lt Ut) b (((2 * Real.pi * tf u : ℝ) : ℂ) * Complex.I) = _
    rw [hUt_eq_pow]; unfold aZ.aP; exact sum_Ioc_pow_two_split Lt t.card _
  -- Pointwise norm power inequality: ‖∑ j < m, z_j‖^p ≤ 10^24 * ∑ j < m, ‖z_j‖^p
  have hpow_sum : ∀ u : ι,
      ‖∏ i ∈ t, aZ.aP (χ_of u) (Finset.Ioc (M i) (2 * M i)) (a i)
        (((2 * Real.pi * tf u : ℝ) : ℂ) * Complex.I)‖ ^ p ≤
      (10 : ℝ) ^ (24 : ℕ) * ∑ j ∈ Finset.range t.card,
        ‖aZ.aP (χ_of u) (Finset.Ioc (2 ^ j * Lt) (2 * (2 ^ j * Lt))) b
          (((2 * Real.pi * tf u : ℝ) : ℂ) * Complex.I)‖ ^ p := by
    intro u
    rw [hsplit u]
    have hnorm := norm_sum_le (Finset.range t.card) (fun j =>
      aZ.aP (χ_of u) (Finset.Ioc (2 ^ j * Lt) (2 * (2 ^ j * Lt))) b
        (((2 * Real.pi * tf u : ℝ) : ℂ) * Complex.I))
    set f_u : ℕ → ℝ := fun j =>
      ‖aZ.aP (χ_of u) (Finset.Ioc (2 ^ j * Lt) (2 * (2 ^ j * Lt))) b
        (((2 * Real.pi * tf u : ℝ) : ℂ) * Complex.I)‖
    have hne : (Finset.range t.card).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
    obtain ⟨jmax, hjmax_mem, hjmax_ge⟩ := Finset.exists_max_image (Finset.range t.card) f_u hne
    have hsum_le : ∑ j ∈ Finset.range t.card, f_u j ≤ (t.card : ℝ) * f_u jmax := by
      calc ∑ j ∈ Finset.range t.card, f_u j
          ≤ ∑ _j ∈ Finset.range t.card, f_u jmax := Finset.sum_le_sum hjmax_ge
        _ = (t.card : ℝ) * f_u jmax := by simp
    have hcard_le10 : (t.card : ℝ) ≤ 10 := by exact_mod_cast ht10
    have h1 := Real.rpow_le_rpow (norm_nonneg _) (hnorm.trans hsum_le) (by linarith : 0 ≤ p)
    rw [Real.mul_rpow (Nat.cast_nonneg _) (norm_nonneg _)] at h1
    have h10p : (t.card : ℝ) ^ p ≤ (10 : ℝ) ^ (24 : ℕ) := by
      calc (t.card : ℝ) ^ p ≤ (10 : ℝ) ^ p := Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_le10 (by linarith)
        _ ≤ (10 : ℝ) ^ (24 : ℕ) := by
            rw [← Real.rpow_natCast (10 : ℝ) 24]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    have hsingle : (f_u jmax) ^ p ≤ ∑ j ∈ Finset.range t.card, (f_u j) ^ p :=
      Finset.single_le_sum (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hjmax_mem
    calc ‖∑ j ∈ Finset.range t.card, aZ.aP (χ_of u) (Finset.Ioc (2 ^ j * Lt) (2 * (2 ^ j * Lt))) b
            (((2 * Real.pi * tf u : ℝ) : ℂ) * Complex.I)‖ ^ p
        ≤ (t.card : ℝ) ^ p * (f_u jmax) ^ p := h1
      _ ≤ (10 : ℝ) ^ (24 : ℕ) * ∑ j ∈ Finset.range t.card, (f_u j) ^ p :=
          mul_le_mul h10p hsingle (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
  have hAt0 : 0 ≤ At := Finset.prod_nonneg fun i hi => hA i hi
  have hP_pos : 0 < P := by linarith
  have hD_ge2 : (2 : ℝ) ≤ D := by
    dsimp [D]
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have hPy_le_P : P ^ y ≤ P := by
    calc P ^ y ≤ P ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP hy1
      _ = P := Real.rpow_one P
  -- Bound each dyadic piece j < t.card by single_dyadic_moment_bound
  have hpiece : ∀ j ∈ Finset.range t.card,
      ∑ u ∈ R, ‖aZ.aP (χ_of u) (Finset.Ioc (2 ^ j * Lt) (2 * (2 ^ j * Lt))) b
          (((2 * Real.pi * tf u : ℝ) : ℂ) * Complex.I)‖ ^ p ≤
        Cmom * (max 1 Cconv) ^ (12 : ℕ) * (P * D) ^ (185 * δ) *
          (At * P ^ y) ^ p * (1 + D / P ^ (9 / 20 : ℝ)) := by
    intro j hj
    have hj_lt : j < t.card := Finset.mem_range.mp hj
    set Mj : ℕ := 2 ^ j * Lt
    have hMj1 : 1 ≤ Mj := Nat.mul_pos (by positivity) (by omega)
    have hMj_le_Ut : Mj ≤ Ut := by
      rw [hUt_eq_pow]
      exact Nat.mul_le_mul_right Lt (Nat.pow_le_pow_right (by decide) (by omega))
    have hUt_le_Mj : Ut ≤ 2 ^ 10 * Mj := by
      rw [hUt_eq_pow]
      have h1 : 2 ^ t.card ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) ht10
      have h2 : Lt ≤ Mj := Nat.le_mul_of_pos_left Lt (by positivity)
      exact Nat.mul_le_mul h1 h2
    have hMj_hi : (Mj : ℝ) ≤ P ^ y := by
      rw [← hUt_eq]; exact_mod_cast hMj_le_Ut
    have hMj_lo : P ^ y / (2 : ℝ) ^ (10 : ℕ) ≤ (Mj : ℝ) := by
      rw [div_le_iff₀ (by positivity), ← hUt_eq, mul_comm]
      exact_mod_cast hUt_le_Mj
    have hmom := hMOM Mj k r T p P y hMj1 hk1 hk4 hr hT hp_lo hp_hi hP hy hMj_lo hMj_hi h2ky hcr hhalf
      (Finset.Ioc Mj (2 * Mj)) Subset.rfl b R χ_of tf hprim htf hsep
    dsimp only at hmom
    refine hmom.trans ?_
    set Gj : ℝ := ∑ n ∈ Finset.Ioc Mj (2 * Mj), ‖b n‖ ^ 2
    have hsub : Finset.Ioc Mj (2 * Mj) ⊆ Finset.Ioc Lt Ut := by
      intro n hn
      have hn' := Finset.mem_Ioc.mp hn
      have h1 : Lt ≤ Mj := Nat.le_mul_of_pos_left Lt (by positivity)
      have h2 : 2 * Mj ≤ Ut := by
        rw [hUt_eq_pow, show 2 * Mj = 2 ^ (j + 1) * Lt by dsimp [Mj]; rw [pow_succ]; ring]
        exact Nat.mul_le_mul_right Lt (Nat.pow_le_pow_right (by decide) (by omega))
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    have hGj_le : Gj ≤ (max 1 Cconv) * P ^ (10 * δ) * P ^ y * At ^ 2 := by
      have h1 : Gj ≤ ∑ n ∈ Finset.Ioc Lt Ut, ‖b n‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      refine h1.trans (hb_l2.trans ?_)
      have hUt_eq' : (Ut : ℝ) = P ^ y := hUt_eq
      rw [hUt_eq']
      have hPyδ : (P ^ y) ^ (10 * δ) ≤ P ^ (10 * δ) :=
        Real.rpow_le_rpow (by positivity) hPy_le_P (by positivity)
      have hC_le : Cconv ≤ max 1 Cconv := le_max_right _ _
      gcongr
    have hGjM_le : Gj * (Mj : ℝ) ≤ (max 1 Cconv) * P ^ (10 * δ) * (At * P ^ y) ^ 2 := by
      calc Gj * (Mj : ℝ)
          ≤ ((max 1 Cconv) * P ^ (10 * δ) * P ^ y * At ^ 2) * P ^ y :=
            mul_le_mul hGj_le hMj_hi (Nat.cast_nonneg _) (by positivity)
        _ = (max 1 Cconv) * P ^ (10 * δ) * (At * P ^ y) ^ 2 := by ring
    have hGjM_pow : (Gj * (Mj : ℝ)) ^ (p / 2) ≤
        (max 1 Cconv) ^ (12 : ℕ) * (P * D) ^ (120 * δ) * (At * P ^ y) ^ p := by
      have hp2_nn : 0 ≤ p / 2 := by linarith
      have hp2_le12 : p / 2 ≤ 12 := by linarith
      have hC_pow : (max 1 Cconv) ^ (p / 2) ≤ (max 1 Cconv) ^ (12 : ℕ) := by
        rw [← Real.rpow_natCast (max 1 Cconv) 12]
        exact Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by push_cast; exact hp2_le12)
      have hP_pow : (P ^ (10 * δ)) ^ (p / 2) ≤ (P * D) ^ (120 * δ) := by
        rw [← Real.rpow_mul hP_pos.le]
        calc P ^ (10 * δ * (p / 2))
            ≤ P ^ (120 * δ) := Real.rpow_le_rpow_of_exponent_le hP (by nlinarith)
          _ ≤ (P * D) ^ (120 * δ) :=
              Real.rpow_le_rpow hP_pos.le (le_mul_of_one_le_right hP_pos.le (by linarith)) (by positivity)
      have hAt_pow : ((At * P ^ y) ^ 2) ^ (p / 2) = (At * P ^ y) ^ p := by
        rw [← Real.rpow_natCast (At * P ^ y) 2, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring
      calc (Gj * (Mj : ℝ)) ^ (p / 2)
          ≤ ((max 1 Cconv) * P ^ (10 * δ) * (At * P ^ y) ^ 2) ^ (p / 2) :=
            Real.rpow_le_rpow (by positivity : 0 ≤ Gj * (Mj : ℝ)) hGjM_le hp2_nn
        _ = (max 1 Cconv * P ^ (10 * δ)) ^ (p / 2) * ((At * P ^ y) ^ 2) ^ (p / 2) :=
            Real.mul_rpow (by positivity) (sq_nonneg _)
        _ = (max 1 Cconv) ^ (p / 2) * (P ^ (10 * δ)) ^ (p / 2) * (At * P ^ y) ^ p := by
            rw [Real.mul_rpow (by positivity) (by positivity), hAt_pow]
        _ ≤ (max 1 Cconv) ^ (12 : ℕ) * (P * D) ^ (120 * δ) * (At * P ^ y) ^ p := by gcongr
    have hMjD_pow : ((Mj : ℝ) * D) ^ (65 * δ) ≤ (P * D) ^ (65 * δ) :=
      Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_right (hMj_hi.trans hPy_le_P) (by linarith)) (by positivity)
    have hPD_add : (P * D) ^ (65 * δ) * (P * D) ^ (120 * δ) = (P * D) ^ (185 * δ) := by
      rw [← Real.rpow_add (by positivity)]; ring_nf
    calc Cmom * ((Mj : ℝ) * D) ^ (65 * δ) * (Gj * (Mj : ℝ)) ^ (p / 2) * (1 + D / P ^ (9 / 20 : ℝ))
        ≤ Cmom * (P * D) ^ (65 * δ) *
            ((max 1 Cconv) ^ (12 : ℕ) * (P * D) ^ (120 * δ) * (At * P ^ y) ^ p) *
            (1 + D / P ^ (9 / 20 : ℝ)) := by gcongr
      _ = Cmom * (max 1 Cconv) ^ (12 : ℕ) *
            ((P * D) ^ (65 * δ) * (P * D) ^ (120 * δ)) *
            (At * P ^ y) ^ p * (1 + D / P ^ (9 / 20 : ℝ)) := by ring
      _ = Cmom * (max 1 Cconv) ^ (12 : ℕ) * (P * D) ^ (185 * δ) *
            (At * P ^ y) ^ p * (1 + D / P ^ (9 / 20 : ℝ)) := by rw [hPD_add]
  -- Sum over u ∈ R and swap sums over j ∈ range t.card
  calc ∑ u ∈ R, ‖∏ i ∈ t, aZ.aP (χ_of u) (Finset.Ioc (M i) (2 * M i)) (a i)
          (((2 * Real.pi * tf u : ℝ) : ℂ) * Complex.I)‖ ^ p
      ≤ ∑ u ∈ R, ((10 : ℝ) ^ (24 : ℕ) * ∑ j ∈ Finset.range t.card,
          ‖aZ.aP (χ_of u) (Finset.Ioc (2 ^ j * Lt) (2 * (2 ^ j * Lt))) b
            (((2 * Real.pi * tf u : ℝ) : ℂ) * Complex.I)‖ ^ p) :=
        Finset.sum_le_sum fun u _ => hpow_sum u
    _ = (10 : ℝ) ^ (24 : ℕ) * ∑ j ∈ Finset.range t.card,
          ∑ u ∈ R, ‖aZ.aP (χ_of u) (Finset.Ioc (2 ^ j * Lt) (2 * (2 ^ j * Lt))) b
            (((2 * Real.pi * tf u : ℝ) : ℂ) * Complex.I)‖ ^ p := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (10 : ℝ) ^ (24 : ℕ) * ∑ _j ∈ Finset.range t.card,
          (Cmom * (max 1 Cconv) ^ (12 : ℕ) * (P * D) ^ (185 * δ) *
            (At * P ^ y) ^ p * (1 + D / P ^ (9 / 20 : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpiece) (by positivity)
    _ = (10 : ℝ) ^ (24 : ℕ) * (t.card : ℝ) *
          (Cmom * (max 1 Cconv) ^ (12 : ℕ) * (P * D) ^ (185 * δ) *
            (At * P ^ y) ^ p * (1 + D / P ^ (9 / 20 : ℝ))) := by simp [mul_assoc]
    _ ≤ (10 : ℝ) ^ (24 : ℕ) * 10 *
          (Cmom * (max 1 Cconv) ^ (12 : ℕ) * (P * D) ^ (185 * δ) *
            (At * P ^ y) ^ p * (1 + D / P ^ (9 / 20 : ℝ))) := by
        have ht10r : (t.card : ℝ) ≤ 10 := by exact_mod_cast ht10
        gcongr
    _ = Cgrp * (P * D) ^ (185 * δ) * (At * P ^ y) ^ p * (1 + D / P ^ (9 / 20 : ℝ)) := by
        dsimp [Cgrp]; rw [show (10 : ℝ) ^ (25 : ℕ) = (10 : ℝ) ^ (24 : ℕ) * 10 by norm_num]; ring

/-! ### Section 5: Combined Type II + Huxley-Hölder product moment bound -/

/-- Local copy of the credit function (identical to `Part3_CombPartition.credit`). -/
noncomputable def huxCredit (k : ℕ) (y : ℝ) : ℝ :=
  if (9 / 5 : ℝ) - 2 * (k : ℝ) * y ≤ 0 then 1 / (2 * (k : ℝ))
  else min (1 / (2 * (k : ℝ))) (y / ((9 / 5 : ℝ) - 2 * (k : ℝ) * y))

lemma huxCredit_pos {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) : 0 < huxCredit k y := by
  unfold huxCredit
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  split_ifs with h
  · positivity
  · push Not at h; exact lt_min (by positivity) (div_pos hy h)

lemma huxCredit_le_inv_two_mul {k : ℕ} (y : ℝ) :
    huxCredit k y ≤ 1 / (2 * (k : ℝ)) := by
  unfold huxCredit; split_ifs; exact le_rfl; exact min_le_left _ _

lemma huxCredit_mul_le {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) :
    huxCredit k y * ((9 / 5 : ℝ) - 2 * (k : ℝ) * y) ≤ y := by
  unfold huxCredit
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  split_ifs with h
  · have hnonpos : (1 / (2 * (k : ℝ))) * ((9 / 5 : ℝ) - 2 * (k : ℝ) * y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  · push Not at h
    have hle : min (1 / (2 * (k : ℝ))) (y / ((9 / 5 : ℝ) - 2 * (k : ℝ) * y)) ≤
        y / ((9 / 5 : ℝ) - 2 * (k : ℝ) * y) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_right hle h.le
    rwa [div_mul_cancel₀ _ h.ne'] at hmul

lemma huxCredit_le_ten_ninths {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) :
    huxCredit k y ≤ (10 / 9 : ℝ) * y := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  by_cases h1 : (9 / 10 : ℝ) ≤ 2 * (k : ℝ) * y
  · refine (huxCredit_le_inv_two_mul y).trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · push Not at h1
    have hden : (9 / 10 : ℝ) < (9 / 5 : ℝ) - 2 * (k : ℝ) * y := by linarith
    have hden_pos : (0 : ℝ) < (9 / 5 : ℝ) - 2 * (k : ℝ) * y := by linarith
    unfold huxCredit
    rw [if_neg (not_le.mpr hden_pos)]
    refine (min_le_right _ _).trans ?_
    rw [div_le_iff₀ hden_pos]
    nlinarith

/-- Helper: exact power identity `(∏ i ∈ s, (2 * M i) : ℝ) = P ^ (∑ i ∈ s, log(2*M_i)/log P)`. -/
private lemma prod_two_mul_eq_rpow_log {κ : Type*} [DecidableEq κ] (active s : Finset κ) (hs : s ⊆ active)
    (M : κ → ℕ) (hM : ∀ i ∈ active, 1 ≤ M i) (hP2 : 2 ≤ ∏ i ∈ active, (2 * M i)) :
    let P : ℕ := ∏ i ∈ active, (2 * M i)
    let x : κ → ℝ := fun i => Real.log ((2 * M i : ℕ) : ℝ) / Real.log (P : ℝ)
    ((∏ i ∈ s, (2 * M i) : ℕ) : ℝ) = (P : ℝ) ^ (∑ i ∈ s, x i) := by
  intro P x
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  have hlog_sum : (∑ i ∈ s, x i) * Real.log (P : ℝ) = Real.log ((∏ i ∈ s, (2 * M i) : ℕ) : ℝ) := by
    dsimp only [x]
    rw [Finset.sum_mul]
    have hterm : ∀ i ∈ s, Real.log ((2 * M i : ℕ) : ℝ) / Real.log (P : ℝ) * Real.log (P : ℝ) =
        Real.log ((2 * M i : ℕ) : ℝ) := fun i _ => div_mul_cancel₀ _ hlogP_pos.ne'
    rw [Finset.sum_congr rfl hterm, Nat.cast_prod, Real.log_prod]
    intro i hi; have := hM i (hs hi); positivity
  rw [Real.rpow_def_of_pos hP_pos, mul_comm, hlog_sum, Real.exp_log]
  have h1 : 1 ≤ ∏ i ∈ s, (2 * M i) := Finset.one_le_prod fun i hi => by have := hM i (hs hi); omega
  exact_mod_cast (by omega : 0 < ∏ i ∈ s, (2 * M i))

/-- Type II branch of `product_moment_bound_non_typeI` (Cauchy-Schwarz + MVT). -/
private lemma product_moment_bound_typeII (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {κ : Type*} [DecidableEq κ] (active : Finset κ), active.card ≤ 10 →
      ∀ (M : κ → ℕ) (a : κ → ℕ → ℂ) (A : κ → ℝ),
      (∀ i ∈ active, 1 ≤ M i) → (∀ i ∈ active, 0 ≤ A i) →
      (∀ i ∈ active, ∀ n ∈ Finset.Ioc (M i) (2 * M i), ‖a i n‖ ≤ A i) →
      let P : ℕ := ∏ i ∈ active, (2 * M i)
      2 ≤ P →
      let x : κ → ℝ := fun i => Real.log ((2 * M i : ℕ) : ℝ) / Real.log (P : ℝ)
      (∃ t ⊆ active, (9 / 20 : ℝ) ≤ ∑ i ∈ t, x i ∧ ∑ i ∈ t, x i ≤ 11 / 20) →
      ∀ (r : ℕ) (T : ℝ), 1 ≤ r → 1 ≤ T →
      ∀ {ι : Type} [DecidableEq ι] (R : Finset ι) (χ_of : ι → DirichletCharacter ℂ r) (tf : ι → ℝ),
      (∀ u ∈ R, (χ_of u).IsPrimitive) →
      (∀ u ∈ R, |tf u| ≤ T) →
      (∀ u ∈ R, ∀ v ∈ R, χ_of u = χ_of v → u ≠ v → 1 ≤ |tf u - tf v|) →
      let D : ℝ := (r : ℝ) * (T + 1)
      let Aprod : ℝ := ∏ i ∈ active, A i
      (∑ u ∈ R, ‖∏ i ∈ active, aZ.aP (χ_of u) (Finset.Ioc (M i) (2 * M i)) (a i)
          (((2 * Real.pi * tf u : ℝ) : ℂ) * Complex.I)‖) ≤
        C * ((P : ℝ) * D) ^ (185 * δ) * Aprod * ((P : ℝ) + D * (P : ℝ) ^ (11 / 20 : ℝ)) := by
  obtain ⟨Cmvt, hCmvt, hMVT⟩ := mvt_all_cond δ hδ
  obtain ⟨Cconv, hCconv, hCONV⟩ := prod_dyadic_conv δ hδ
  refine ⟨Cmvt * Cconv, mul_pos hCmvt hCconv, ?_⟩
  intro κ _ active hact10 M a A hM hA ha P hP2 x htypeII r T hr hT ι _ R χ_of tf hprim htf hsep D Aprod
  obtain ⟨t, ht_sub, hy_lo, hy_hi⟩ := htypeII
  have hP_ge2 : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP2
  have hP_ge1 : (1 : ℝ) ≤ (P : ℝ) := by linarith
  have hP_pos : (0 : ℝ) < (P : ℝ) := by linarith
  have hD_ge2 : (2 : ℝ) ≤ D := by
    dsimp [D]
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have hPD_ge1 : (1 : ℝ) ≤ (P : ℝ) * D := by nlinarith
  have hAprod0 : 0 ≤ Aprod := Finset.prod_nonneg fun i hi => hA i hi
  have hprod_eq_rpow : ∀ s : Finset κ, s ⊆ active →
      ((∏ i ∈ s, (2 * M i) : ℕ) : ℝ) = (P : ℝ) ^ (∑ i ∈ s, x i) :=
    fun s hs => prod_two_mul_eq_rpow_log active s hs M hM hP2
  have hsum_x_one : ∑ i ∈ active, x i = 1 := by
    have h1 := hprod_eq_rpow active Subset.rfl
    have h2 : (P : ℝ) ^ (1 : ℝ) = (P : ℝ) ^ (∑ i ∈ active, x i) := by rw [Real.rpow_one]; exact h1
    exact ((Real.rpow_right_inj hP_pos (by linarith)).mp h2).symm
  set y : ℝ := ∑ i ∈ t, x i
  set tc : Finset κ := active \ t
  have hdisj : Disjoint t tc := disjoint_sdiff_self_right
  have hunion : t ∪ tc = active := Finset.union_sdiff_of_subset ht_sub
  have hyc : ∑ i ∈ tc, x i = 1 - y := by
    have := Finset.sum_union hdisj (f := x)
    rw [hunion, hsum_x_one] at this; linarith
  have ht_ne : t.Nonempty := by
    by_contra h
    have h0 : y = 0 := by dsimp [y]; rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp
    linarith
  have htc_ne : tc.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty.mp h] at hyc; simp at hyc; linarith
  have ht10 : t.card ≤ 10 := (Finset.card_le_card ht_sub).trans hact10
  have htc10 : tc.card ≤ 10 := (Finset.card_le_card Finset.sdiff_subset).trans hact10
  set Ut : ℕ := ∏ i ∈ t, (2 * M i)
  set Uc : ℕ := ∏ i ∈ tc, (2 * M i)
  set At : ℝ := ∏ i ∈ t, A i
  set Ac : ℝ := ∏ i ∈ tc, A i
  have hUt_eq : (Ut : ℝ) = (P : ℝ) ^ y := hprod_eq_rpow t ht_sub
  have hUc_eq : (Uc : ℝ) = (P : ℝ) ^ (1 - y) := by rw [← hyc]; exact hprod_eq_rpow tc Finset.sdiff_subset
  have hUtUc : (Ut : ℝ) * (Uc : ℝ) = (P : ℝ) := by
    rw [hUt_eq, hUc_eq, ← Real.rpow_add hP_pos, add_sub_cancel, Real.rpow_one]
  have hAtAc : At * Ac = Aprod := by
    dsimp [At, Ac, Aprod]; rw [← Finset.prod_union hdisj, hunion]
  have hUt_le : (Ut : ℝ) ≤ (P : ℝ) ^ (11 / 20 : ℝ) := by
    rw [hUt_eq]; exact Real.rpow_le_rpow_of_exponent_le hP_ge1 hy_hi
  have hUc_le : (Uc : ℝ) ≤ (P : ℝ) ^ (11 / 20 : ℝ) := by
    rw [hUc_eq]; exact Real.rpow_le_rpow_of_exponent_le hP_ge1 (by linarith)
  have hUt_le_P : (Ut : ℝ) ≤ (P : ℝ) := by
    rw [hUt_eq]; calc (P : ℝ) ^ y ≤ (P : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP_ge1 (by linarith)
      _ = (P : ℝ) := Real.rpow_one _
  have hUc_le_P : (Uc : ℝ) ≤ (P : ℝ) := by
    rw [hUc_eq]; calc (P : ℝ) ^ (1 - y) ≤ (P : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP_ge1 (by linarith)
      _ = (P : ℝ) := Real.rpow_one _
  obtain ⟨bt, hbt_eq, hbt_l2⟩ := hCONV t ht_ne ht10 M a A
    (fun i hi => hM i (ht_sub hi)) (fun i hi => hA i (ht_sub hi)) (fun i hi => ha i (ht_sub hi))
  obtain ⟨bc, hbc_eq, hbc_l2⟩ := hCONV tc htc_ne htc10 M a A
    (fun i hi => hM i (Finset.sdiff_subset hi)) (fun i hi => hA i (Finset.sdiff_subset hi))
    (fun i hi => ha i (Finset.sdiff_subset hi))
  let Ft : ι → ℝ := fun u => ‖∏ i ∈ t, aZ.aP (χ_of u) (Finset.Ioc (M i) (2 * M i)) (a i)
    (((2 * Real.pi * tf u : ℝ) : ℂ) * Complex.I)‖
  let Fc : ι → ℝ := fun u => ‖∏ i ∈ tc, aZ.aP (χ_of u) (Finset.Ioc (M i) (2 * M i)) (a i)
    (((2 * Real.pi * tf u : ℝ) : ℂ) * Complex.I)‖
  have hprod_split : ∀ u ∈ R,
      ‖∏ i ∈ active, aZ.aP (χ_of u) (Finset.Ioc (M i) (2 * M i)) (a i)
        (((2 * Real.pi * tf u : ℝ) : ℂ) * Complex.I)‖ = Ft u * Fc u := fun u _ => by
    rw [← hunion, Finset.prod_union hdisj, norm_mul]
  have hcs : ∑ u ∈ R, Ft u * Fc u ≤ Real.sqrt (∑ u ∈ R, Ft u ^ 2) * Real.sqrt (∑ u ∈ R, Fc u ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq R Ft Fc
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (Finset.sum_nonneg fun u _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      Real.sqrt_mul (Finset.sum_nonneg fun u _ => sq_nonneg _)] at h1
    exact h1
  have hUt_ge1 : 1 ≤ Ut := Finset.one_le_prod fun i hi => by have := hM i (ht_sub hi); omega
  have hUc_ge1 : 1 ≤ Uc := Finset.one_le_prod fun i hi => by have := hM i (Finset.sdiff_subset hi); omega
  have hMVT_t : ∑ u ∈ R, Ft u ^ 2 ≤ Cmvt * Cconv * (P : ℝ) ^ (11 * δ) * ((Ut : ℝ) + D) * (Ut : ℝ) * At ^ 2 := by
    have hsub : Finset.Ioc (∏ i ∈ t, M i) Ut ⊆ Finset.Icc 1 Ut := fun n hn => by
      have hn' := Finset.mem_Ioc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, hn'.2⟩
    have hm := hMVT Ut r hUt_ge1 hr T hT _ hsub bt R χ_of tf hprim htf hsep
    have heq : ∑ u ∈ R, Ft u ^ 2 = ∑ u ∈ R, ‖aZ.aP (χ_of u) (Finset.Ioc (∏ i ∈ t, M i) Ut) bt
        (((2 * Real.pi * tf u : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
      apply Finset.sum_congr rfl; intro u _; dsimp [Ft]; rw [hbt_eq]
    rw [heq]
    refine hm.trans ?_
    have hUt11 : (Ut : ℝ) ^ δ * (Ut : ℝ) ^ (10 * δ) ≤ (P : ℝ) ^ (11 * δ) := by
      rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < Ut)), show δ + 10 * δ = 11 * δ by ring]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hUt_le_P (by positivity)
    calc Cmvt * ((Ut : ℝ) + D) * (Ut : ℝ) ^ δ * ∑ n ∈ Finset.Ioc (∏ i ∈ t, M i) Ut, ‖bt n‖ ^ 2
        ≤ Cmvt * ((Ut : ℝ) + D) * (Ut : ℝ) ^ δ * (Cconv * (Ut : ℝ) ^ (10 * δ) * (Ut : ℝ) * At ^ 2) :=
          mul_le_mul_of_nonneg_left hbt_l2 (by positivity)
      _ = Cmvt * Cconv * ((Ut : ℝ) ^ δ * (Ut : ℝ) ^ (10 * δ)) * ((Ut : ℝ) + D) * (Ut : ℝ) * At ^ 2 := by ring
      _ ≤ Cmvt * Cconv * (P : ℝ) ^ (11 * δ) * ((Ut : ℝ) + D) * (Ut : ℝ) * At ^ 2 := by gcongr
  have hMVT_c : ∑ u ∈ R, Fc u ^ 2 ≤ Cmvt * Cconv * (P : ℝ) ^ (11 * δ) * ((Uc : ℝ) + D) * (Uc : ℝ) * Ac ^ 2 := by
    have hsub : Finset.Ioc (∏ i ∈ tc, M i) Uc ⊆ Finset.Icc 1 Uc := fun n hn => by
      have hn' := Finset.mem_Ioc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, hn'.2⟩
    have hm := hMVT Uc r hUc_ge1 hr T hT _ hsub bc R χ_of tf hprim htf hsep
    have heq : ∑ u ∈ R, Fc u ^ 2 = ∑ u ∈ R, ‖aZ.aP (χ_of u) (Finset.Ioc (∏ i ∈ tc, M i) Uc) bc
        (((2 * Real.pi * tf u : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
      apply Finset.sum_congr rfl; intro u _; dsimp [Fc]; rw [hbc_eq]
    rw [heq]
    refine hm.trans ?_
    have hUc11 : (Uc : ℝ) ^ δ * (Uc : ℝ) ^ (10 * δ) ≤ (P : ℝ) ^ (11 * δ) := by
      rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < Uc)), show δ + 10 * δ = 11 * δ by ring]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hUc_le_P (by positivity)
    calc Cmvt * ((Uc : ℝ) + D) * (Uc : ℝ) ^ δ * ∑ n ∈ Finset.Ioc (∏ i ∈ tc, M i) Uc, ‖bc n‖ ^ 2
        ≤ Cmvt * ((Uc : ℝ) + D) * (Uc : ℝ) ^ δ * (Cconv * (Uc : ℝ) ^ (10 * δ) * (Uc : ℝ) * Ac ^ 2) :=
          mul_le_mul_of_nonneg_left hbc_l2 (by positivity)
      _ = Cmvt * Cconv * ((Uc : ℝ) ^ δ * (Uc : ℝ) ^ (10 * δ)) * ((Uc : ℝ) + D) * (Uc : ℝ) * Ac ^ 2 := by ring
      _ ≤ Cmvt * Cconv * (P : ℝ) ^ (11 * δ) * ((Uc : ℝ) + D) * (Uc : ℝ) * Ac ^ 2 := by gcongr
  have hsq_alg : (P : ℝ) * (((Ut : ℝ) + D) * ((Uc : ℝ) + D)) ≤ ((P : ℝ) + D * (P : ℝ) ^ (11 / 20 : ℝ)) ^ 2 := by
    have hP11_sq : (P : ℝ) ≤ ((P : ℝ) ^ (11 / 20 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast ((P : ℝ) ^ (11 / 20 : ℝ)) 2, ← Real.rpow_mul hP_pos.le]
      calc (P : ℝ) = (P : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (P : ℝ) ^ ((11 / 20 : ℝ) * (2 : ℕ)) :=
            Real.rpow_le_rpow_of_exponent_le hP_ge1 (by push_cast; norm_num)
    have hsum_U : (Ut : ℝ) + (Uc : ℝ) ≤ 2 * (P : ℝ) ^ (11 / 20 : ℝ) := by linarith
    have hexp : ((Ut : ℝ) + D) * ((Uc : ℝ) + D) = (P : ℝ) + D * ((Ut : ℝ) + (Uc : ℝ)) + D ^ 2 := by
      linear_combination hUtUc
    rw [hexp]
    have hD2 : 0 ≤ D ^ 2 := sq_nonneg D
    have h1 : (P : ℝ) * ((P : ℝ) + D * ((Ut : ℝ) + (Uc : ℝ)) + D ^ 2) ≤
        (P : ℝ) * ((P : ℝ) + D * (2 * (P : ℝ) ^ (11 / 20 : ℝ)) + D ^ 2) := by
      have hDsum : D * ((Ut : ℝ) + (Uc : ℝ)) ≤ D * (2 * (P : ℝ) ^ (11 / 20 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_U (by linarith)
      exact mul_le_mul_of_nonneg_left (by linarith only [hDsum]) hP_pos.le
    have h2 : (P : ℝ) * D ^ 2 ≤ ((P : ℝ) ^ (11 / 20 : ℝ)) ^ 2 * D ^ 2 :=
      mul_le_mul_of_nonneg_right hP11_sq hD2
    have h3 : (P : ℝ) * ((P : ℝ) + D * (2 * (P : ℝ) ^ (11 / 20 : ℝ)) + D ^ 2) ≤
        ((P : ℝ) + D * (P : ℝ) ^ (11 / 20 : ℝ)) ^ 2 := by
      have hid : (P : ℝ) * ((P : ℝ) + D * (2 * (P : ℝ) ^ (11 / 20 : ℝ)) + D ^ 2) +
          (((P : ℝ) ^ (11 / 20 : ℝ)) ^ 2 * D ^ 2 - (P : ℝ) * D ^ 2) =
          ((P : ℝ) + D * (P : ℝ) ^ (11 / 20 : ℝ)) ^ 2 := by ring
      linarith only [h2, hid]
    exact h1.trans h3
  have hP11_le : (P : ℝ) ^ (11 * δ) ≤ ((P : ℝ) * D) ^ (185 * δ) := by
    calc (P : ℝ) ^ (11 * δ) ≤ ((P : ℝ) * D) ^ (11 * δ) :=
          Real.rpow_le_rpow hP_pos.le (le_mul_of_one_le_right hP_pos.le (by linarith)) (by positivity)
      _ ≤ ((P : ℝ) * D) ^ (185 * δ) := Real.rpow_le_rpow_of_exponent_le hPD_ge1 (by linarith)
  calc ∑ u ∈ R, ‖∏ i ∈ active, aZ.aP (χ_of u) (Finset.Ioc (M i) (2 * M i)) (a i)
          (((2 * Real.pi * tf u : ℝ) : ℂ) * Complex.I)‖
      = ∑ u ∈ R, Ft u * Fc u := Finset.sum_congr rfl hprod_split
    _ ≤ Real.sqrt (∑ u ∈ R, Ft u ^ 2) * Real.sqrt (∑ u ∈ R, Fc u ^ 2) := hcs
    _ = Real.sqrt ((∑ u ∈ R, Ft u ^ 2) * (∑ u ∈ R, Fc u ^ 2)) :=
        (Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _) _).symm
    _ ≤ Real.sqrt ((Cmvt * Cconv * (P : ℝ) ^ (11 * δ) * ((Ut : ℝ) + D) * (Ut : ℝ) * At ^ 2) *
          (Cmvt * Cconv * (P : ℝ) ^ (11 * δ) * ((Uc : ℝ) + D) * (Uc : ℝ) * Ac ^ 2)) := by
        apply Real.sqrt_le_sqrt
        exact mul_le_mul hMVT_t hMVT_c (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = Real.sqrt ((Cmvt * Cconv * (P : ℝ) ^ (11 * δ) * Aprod) ^ 2 *
          ((P : ℝ) * (((Ut : ℝ) + D) * ((Uc : ℝ) + D)))) := by
        congr 1
        calc (Cmvt * Cconv * (P : ℝ) ^ (11 * δ) * ((Ut : ℝ) + D) * (Ut : ℝ) * At ^ 2) *
              (Cmvt * Cconv * (P : ℝ) ^ (11 * δ) * ((Uc : ℝ) + D) * (Uc : ℝ) * Ac ^ 2)
            = (Cmvt * Cconv * (P : ℝ) ^ (11 * δ) * (At * Ac)) ^ 2 *
                (((Ut : ℝ) * (Uc : ℝ)) * (((Ut : ℝ) + D) * ((Uc : ℝ) + D))) := by ring
          _ = (Cmvt * Cconv * (P : ℝ) ^ (11 * δ) * Aprod) ^ 2 *
                ((P : ℝ) * (((Ut : ℝ) + D) * ((Uc : ℝ) + D))) := by rw [hAtAc, hUtUc]
    _ ≤ Real.sqrt ((Cmvt * Cconv * (P : ℝ) ^ (11 * δ) * Aprod) ^ 2 *
          ((P : ℝ) + D * (P : ℝ) ^ (11 / 20 : ℝ)) ^ 2) := by
        apply Real.sqrt_le_sqrt; gcongr
    _ = Cmvt * Cconv * (P : ℝ) ^ (11 * δ) * Aprod * ((P : ℝ) + D * (P : ℝ) ^ (11 / 20 : ℝ)) := by
        rw [← mul_pow, Real.sqrt_sq (by positivity)]
    _ ≤ Cmvt * Cconv * ((P : ℝ) * D) ^ (185 * δ) * Aprod * ((P : ℝ) + D * (P : ℝ) ^ (11 / 20 : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hP11_le (by positivity)) hAprod0)
          (by positivity)

/-- Huxley-Hölder branch of `product_moment_bound_non_typeI`. -/
private lemma product_moment_bound_huxley (δ : ℝ) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {κ : Type*} [DecidableEq κ] (active : Finset κ), active.card ≤ 10 →
      ∀ (M : κ → ℕ) (a : κ → ℕ → ℂ) (A : κ → ℝ),
      (∀ i ∈ active, 1 ≤ M i) → (∀ i ∈ active, 0 ≤ A i) →
      (∀ i ∈ active, ∀ n ∈ Finset.Ioc (M i) (2 * M i), ‖a i n‖ ≤ A i) →
      let P : ℕ := ∏ i ∈ active, (2 * M i)
      2 ≤ P →
      (∀ i ∈ active, ((2 * M i : ℕ) : ℝ) ≤ (P : ℝ) ^ (9 / 40 : ℝ)) →
      let x : κ → ℝ := fun i => Real.log ((2 * M i : ℕ) : ℝ) / Real.log (P : ℝ)
      (∃ t ⊆ active, ∃ k : κ → ℕ,
        0 < ∑ i ∈ t, x i ∧ ∑ i ∈ t, x i < 9 / 20 ∧
        (∀ i ∈ active \ t, 11 / 20 - ∑ j ∈ t, x j < x i ∧ (k i = 2 ∨ k i = 3 ∨ k i = 4)) ∧
        3 ≤ (active \ t).card ∧ (active \ t).card ≤ 5 ∧
        1 ≤ huxCredit 1 (∑ j ∈ t, x j) + ∑ i ∈ active \ t, huxCredit (k i) (x i)) →
      ∀ (r : ℕ) (T : ℝ), 1 ≤ r → 1 ≤ T →
      ∀ {ι : Type} [DecidableEq ι] (R : Finset ι) (χ_of : ι → DirichletCharacter ℂ r) (tf : ι → ℝ),
      (∀ u ∈ R, (χ_of u).IsPrimitive) →
      (∀ u ∈ R, |tf u| ≤ T) →
      (∀ u ∈ R, ∀ v ∈ R, χ_of u = χ_of v → u ≠ v → 1 ≤ |tf u - tf v|) →
      let D : ℝ := (r : ℝ) * (T + 1)
      let Aprod : ℝ := ∏ i ∈ active, A i
      (∑ u ∈ R, ‖∏ i ∈ active, aZ.aP (χ_of u) (Finset.Ioc (M i) (2 * M i)) (a i)
          (((2 * Real.pi * tf u : ℝ) : ℂ) * Complex.I)‖) ≤
        C * ((P : ℝ) * D) ^ (185 * δ) * Aprod * ((P : ℝ) + D * (P : ℝ) ^ (11 / 20 : ℝ)) := by
  obtain ⟨Cgrp, hCgrp, hGRP⟩ := group_dyadic_moment_bound δ hδ hδ4
  refine ⟨Cgrp, hCgrp, ?_⟩
  intro κ _ active hact10 M a A hM hA ha P hP2 hsmall x hhux r T hr hT ι _ R χ_of tf hprim htf hsep D Aprod
  obtain ⟨t, ht_sub, k, hy_pos, hy_lt, hrest, hcard_ge3, hcard_le5, hcred_ge1⟩ := hhux
  have hP_ge2 : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP2
  have hP_ge1 : (1 : ℝ) ≤ (P : ℝ) := by linarith
  have hP_pos : (0 : ℝ) < (P : ℝ) := by linarith
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by linarith)
  have hD_ge2 : (2 : ℝ) ≤ D := by
    dsimp [D]
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have hprod_eq_rpow : ∀ s : Finset κ, s ⊆ active →
      ((∏ i ∈ s, (2 * M i) : ℕ) : ℝ) = (P : ℝ) ^ (∑ i ∈ s, x i) :=
    fun s hs => prod_two_mul_eq_rpow_log active s hs M hM hP2
  have hsum_x_one : ∑ i ∈ active, x i = 1 := by
    have h1 := hprod_eq_rpow active Subset.rfl
    have h2 : (P : ℝ) ^ (1 : ℝ) = (P : ℝ) ^ (∑ i ∈ active, x i) := by rw [Real.rpow_one]; exact h1
    exact ((Real.rpow_right_inj hP_pos (by linarith)).mp h2).symm
  have hx_le : ∀ i ∈ active, x i ≤ 9 / 40 := by
    intro i hi
    have h1 := hsmall i hi
    have h2Mi_pos : (0 : ℝ) < ((2 * M i : ℕ) : ℝ) := by have := hM i hi; positivity
    have hlog := Real.log_le_log h2Mi_pos h1
    rw [Real.log_rpow hP_pos] at hlog
    exact (div_le_iff₀ hlogP_pos).mpr hlog
  have hx_pos : ∀ i ∈ active, 0 < x i := by
    intro i hi
    have h2Mi_gt1 : (1 : ℝ) < ((2 * M i : ℕ) : ℝ) := by
      have := hM i hi; exact_mod_cast (by omega : 1 < 2 * M i)
    exact div_pos (Real.log_pos h2Mi_gt1) hlogP_pos
  set y : ℝ := ∑ i ∈ t, x i
  set tc : Finset κ := active \ t
  have hdisj : Disjoint t tc := disjoint_sdiff_self_right
  have hunion : t ∪ tc = active := Finset.union_sdiff_of_subset ht_sub
  have ht_ne : t.Nonempty := by
    by_contra h
    have h0 : y = 0 := by dsimp [y]; rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp
    linarith
  have htc_ne : tc.Nonempty := Finset.card_pos.mp (by omega)
  have hy_gt : (13 / 40 : ℝ) < y := by
    obtain ⟨i0, hi0⟩ := htc_ne
    have h1 := (hrest i0 hi0).1
    have h2 := hx_le i0 (Finset.sdiff_subset hi0)
    linarith
  let k' : κ → ℕ := fun i => if (9 / 20 : ℝ) ≤ 2 * (k i : ℝ) * x i then k i else 4
  have hk'_props : ∀ i ∈ tc,
      (1 ≤ k' i ∧ k' i ≤ 4) ∧
      (9 / 20 : ℝ) ≤ 2 * (k' i : ℝ) * x i ∧
      huxCredit (k i) (x i) ≤ huxCredit (k' i) (x i) ∧
      (1 / 12 : ℝ) ≤ huxCredit (k' i) (x i) ∧
      huxCredit (k' i) (x i) ≤ 1 / 4 := by
    intro i hi
    have hxi_gt : (1 / 10 : ℝ) < x i := by linarith [(hrest i hi).1]
    have hxi_le : x i ≤ 9 / 40 := hx_le i (Finset.sdiff_subset hi)
    have hki := (hrest i hi).2
    dsimp only [k']
    split_ifs with hcond
    · refine ⟨by omega, hcond, le_rfl, ?_, ?_⟩
      · rcases hki with hk2 | hk3 | hk4
        · rw [hk2] at hcond ⊢
          have hxi_ge : (9 / 80 : ℝ) ≤ x i := by push_cast at hcond; linarith
          unfold huxCredit; push_cast
          split_ifs with hneg
          · norm_num
          · apply le_min (by norm_num)
            rw [le_div_iff₀ (by linarith)]; linarith
        · rw [hk3]
          unfold huxCredit; push_cast
          split_ifs with hneg
          · norm_num
          · apply le_min (by norm_num)
            rw [le_div_iff₀ (by linarith)]; linarith
        · rw [hk4]
          unfold huxCredit; push_cast
          split_ifs with hneg
          · norm_num
          · apply le_min (by norm_num)
            rw [le_div_iff₀ (by linarith)]; linarith
      · refine (huxCredit_le_inv_two_mul (x i)).trans ?_
        have h2le : (2 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast (by omega : 2 ≤ k i)
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    · push Not at hcond
      have hki2 : k i = 2 := by
        rcases hki with h | h | h
        · exact h
        · rw [h] at hcond; push_cast at hcond; linarith
        · rw [h] at hcond; push_cast at hcond; linarith
      have hxi_lt : x i < 9 / 80 := by rw [hki2] at hcond; push_cast at hcond; linarith
      refine ⟨by omega, by push_cast; linarith, ?_, ?_, ?_⟩
      · rw [hki2]
        unfold huxCredit; push_cast
        rw [if_neg (by linarith), if_neg (by linarith)]
        refine (min_le_right _ _).trans (le_min ?_ ?_)
        · rw [div_le_iff₀ (by linarith)]; linarith
        · exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
      · unfold huxCredit; push_cast
        rw [if_neg (by linarith)]
        apply le_min (by norm_num)
        rw [le_div_iff₀ (by linarith)]; linarith
      · refine (huxCredit_le_inv_two_mul (x i)).trans (by norm_num)
  set c0 : ℝ := huxCredit 1 y
  have hc0_gt : (1 / 4 : ℝ) < c0 := by
    dsimp [c0]; unfold huxCredit; push_cast
    rw [if_neg (by linarith)]
    apply lt_min (by norm_num)
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hc0_le : c0 ≤ 1 / 2 := by
    dsimp [c0]; refine (huxCredit_le_inv_two_mul y).trans (by norm_num)
  set S : ℝ := c0 + ∑ i ∈ tc, huxCredit (k' i) (x i)
  have hS_ge1 : 1 ≤ S := by
    have hsum_le : ∑ i ∈ tc, huxCredit (k i) (x i) ≤ ∑ i ∈ tc, huxCredit (k' i) (x i) :=
      Finset.sum_le_sum fun i hi => (hk'_props i hi).2.2.1
    dsimp [S, c0]; linarith
  have hS_le2 : S ≤ 2 := by
    have hsum_le : ∑ i ∈ tc, huxCredit (k' i) (x i) ≤ (tc.card : ℝ) * (1 / 4 : ℝ) := by
      calc ∑ i ∈ tc, huxCredit (k' i) (x i)
          ≤ ∑ _i ∈ tc, (1 / 4 : ℝ) := Finset.sum_le_sum fun i hi => (hk'_props i hi).2.2.2.2
        _ = (tc.card : ℝ) * (1 / 4 : ℝ) := by simp
    have hcard5 : (tc.card : ℝ) ≤ 5 := by exact_mod_cast hcard_le5
    dsimp [S]; linarith
  have hS_pos : 0 < S := by linarith
  set J : Finset (Option κ) := insert none (tc.image some)
  have hnone_not_mem : (none : Option κ) ∉ tc.image some := by simp
  let c_of : Option κ → ℝ := fun o => match o with
    | none => c0
    | some i => huxCredit (k' i) (x i)
  let w : Option κ → ℝ := fun o => c_of o / S
  let g : Option κ → ι → ℝ := fun o u => match o with
    | none => ‖∏ i ∈ t, aZ.aP (χ_of u) (Finset.Ioc (M i) (2 * M i)) (a i)
        (((2 * Real.pi * tf u : ℝ) : ℂ) * Complex.I)‖
    | some i => ‖aZ.aP (χ_of u) (Finset.Ioc (M i) (2 * M i)) (a i)
        (((2 * Real.pi * tf u : ℝ) : ℂ) * Complex.I)‖
  let A_of : Option κ → ℝ := fun o => match o with
    | none => ∏ i ∈ t, A i
    | some i => A i
  let y_of : Option κ → ℝ := fun o => match o with
    | none => y
    | some i => x i
  have hw_pos : ∀ j ∈ J, 0 < w j := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact div_pos (by linarith) hS_pos
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj'
      exact div_pos (by linarith [(hk'_props i hi).2.2.2.1]) hS_pos
  have hw_sum : ∑ j ∈ J, w j = 1 := by
    rw [Finset.sum_insert hnone_not_mem, Finset.sum_image (fun _ _ _ _ h => Option.some_injective _ h)]
    dsimp [w, c_of]
    rw [← Finset.sum_div, ← add_div]
    exact div_self hS_pos.ne'
  have hprod_g : ∀ u ∈ R,
      ‖∏ i ∈ active, aZ.aP (χ_of u) (Finset.Ioc (M i) (2 * M i)) (a i)
        (((2 * Real.pi * tf u : ℝ) : ℂ) * Complex.I)‖ = ∏ j ∈ J, g j u := fun u _ => by
    rw [Finset.prod_insert hnone_not_mem, Finset.prod_image (fun _ _ _ _ h => Option.some_injective _ h)]
    dsimp [g]
    rw [← hunion, Finset.prod_union hdisj, norm_mul]
    congr 1
    exact norm_prod tc _
  have hholder := finset_holder_prod J R g (fun j => 1 / w j)
    (fun j _ u _ => by cases j <;> exact norm_nonneg _)
    (fun j hj => one_div_pos.mpr (hw_pos j hj))
    (by simp only [one_div_one_div]; exact hw_sum)
  simp only [one_div_one_div] at hholder
  have hfactor : ∀ j ∈ J,
      (∑ u ∈ R, g j u ^ (1 / w j)) ^ w j ≤
        (Cgrp * ((P : ℝ) * D) ^ (185 * δ) * (1 + D / (P : ℝ) ^ (9 / 20 : ℝ))) ^ w j *
          (A_of j * (P : ℝ) ^ y_of j) := by
    intro j hj
    have hwj_pos : 0 < w j := hw_pos j hj
    set pj : ℝ := 1 / w j
    have hpj_eq : pj = S / c_of j := by dsimp [pj, w]; rw [one_div_div]
    have hfactor_sum : ∑ u ∈ R, g j u ^ pj ≤
        Cgrp * ((P : ℝ) * D) ^ (185 * δ) * (A_of j * (P : ℝ) ^ y_of j) ^ pj *
          (1 + D / (P : ℝ) ^ (9 / 20 : ℝ)) := by
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · have ht1 : 1 ≤ t.card := Finset.card_pos.mpr ht_ne
        have ht10 : t.card ≤ 10 := (Finset.card_le_card ht_sub).trans hact10
        have hpj_eq0 : pj = S / c0 := hpj_eq
        have hp_lo : 2 * ((1 : ℕ) : ℝ) ≤ pj := by
          rw [hpj_eq0, le_div_iff₀ (by linarith : 0 < c0)]
          push_cast; nlinarith [hc0_le, hS_ge1]
        have hp_hi : pj ≤ 24 := by
          rw [hpj_eq0, div_le_iff₀ (by linarith : 0 < c0)]; linarith [hc0_gt, hS_le2]
        have hcr : (9 / 5 : ℝ) - 2 * ((1 : ℕ) : ℝ) * y ≤ y * pj := by
          rw [hpj_eq0, ← mul_div_assoc, le_div_iff₀ (by linarith : 0 < c0)]
          have h1 := huxCredit_mul_le (by decide : 1 ≤ 1) hy_pos
          have h2 : y ≤ y * S := le_mul_of_one_le_right hy_pos.le hS_ge1
          dsimp [c0]; linarith
        have hhalf : (9 / 20 : ℝ) ≤ y * pj / 2 := by
          rw [hpj_eq0]
          have h1 : c0 ≤ (10 / 9 : ℝ) * y := huxCredit_le_ten_ninths (by decide : 1 ≤ 1) hy_pos
          have h2 : y ≤ y * S := le_mul_of_one_le_right hy_pos.le hS_ge1
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), ← mul_div_assoc, le_div_iff₀ (by linarith : 0 < c0)]
          linarith
        exact hGRP t ht1 ht10 M a A
          (fun i hi => hM i (ht_sub hi)) (fun i hi => hA i (ht_sub hi)) (fun i hi => ha i (ht_sub hi))
          1 r T pj (P : ℝ) y (by decide) (by decide) hr hT hp_lo hp_hi hP_ge1 hy_pos (by linarith)
          (hprod_eq_rpow t ht_sub) (by push_cast; linarith) hcr hhalf R χ_of tf hprim htf hsep
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj'
        have hi_act : i ∈ active := Finset.sdiff_subset hi
        obtain ⟨⟨hk'1, hk'4⟩, h2ky', _, hci_ge, hci_le⟩ := hk'_props i hi
        have hci_pos : 0 < huxCredit (k' i) (x i) := by linarith
        have hxi_pos : 0 < x i := hx_pos i hi_act
        have hxi_le1 : x i ≤ 1 := by linarith [hx_le i hi_act]
        have hpj_eqi : pj = S / huxCredit (k' i) (x i) := hpj_eq
        have hp_lo : 2 * (k' i : ℝ) ≤ pj := by
          rw [hpj_eqi, le_div_iff₀ hci_pos]
          have h1 : huxCredit (k' i) (x i) ≤ 1 / (2 * (k' i : ℝ)) := huxCredit_le_inv_two_mul (x i)
          have hk'pos : (0 : ℝ) < (k' i : ℝ) := by exact_mod_cast hk'1
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (k' i : ℝ))
          rw [mul_one_div_cancel (by positivity)] at h2
          linarith
        have hp_hi : pj ≤ 24 := by
          rw [hpj_eqi, div_le_iff₀ hci_pos]; linarith
        have hcr : (9 / 5 : ℝ) - 2 * (k' i : ℝ) * x i ≤ x i * pj := by
          rw [hpj_eqi, ← mul_div_assoc (x i), le_div_iff₀ hci_pos]
          have h1 := huxCredit_mul_le hk'1 hxi_pos
          have h2 : x i ≤ x i * S := le_mul_of_one_le_right hxi_pos.le hS_ge1
          linarith
        have hhalf : (9 / 20 : ℝ) ≤ x i * pj / 2 := by
          rw [hpj_eqi]
          have h1 : huxCredit (k' i) (x i) ≤ (10 / 9 : ℝ) * x i := huxCredit_le_ten_ninths hk'1 hxi_pos
          have h2 : x i ≤ x i * S := le_mul_of_one_le_right hxi_pos.le hS_ge1
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), ← mul_div_assoc (x i), le_div_iff₀ hci_pos]
          linarith
        have hgrp := hGRP {i} (by simp) (by simp) M a A
          (fun i' hi' => by rw [Finset.mem_singleton.mp hi']; exact hM i hi_act)
          (fun i' hi' => by rw [Finset.mem_singleton.mp hi']; exact hA i hi_act)
          (fun i' hi' => by rw [Finset.mem_singleton.mp hi']; exact ha i hi_act)
          (k' i) r T pj (P : ℝ) (x i) hk'1 hk'4 hr hT hp_lo hp_hi hP_ge1 hxi_pos hxi_le1
          (by simpa using hprod_eq_rpow {i} (Finset.singleton_subset_iff.mpr hi_act))
          h2ky' hcr hhalf R χ_of tf hprim htf hsep
        simpa [g, A_of, y_of] using hgrp
    have hAj_nn : 0 ≤ A_of j := by
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact Finset.prod_nonneg fun i hi => hA i (ht_sub hi)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj'; exact hA i (Finset.sdiff_subset hi)
    have hbase_nn : 0 ≤ A_of j * (P : ℝ) ^ y_of j := mul_nonneg hAj_nn (by positivity)
    have hrhs_eq : Cgrp * ((P : ℝ) * D) ^ (185 * δ) * (A_of j * (P : ℝ) ^ y_of j) ^ pj *
          (1 + D / (P : ℝ) ^ (9 / 20 : ℝ)) =
        (Cgrp * ((P : ℝ) * D) ^ (185 * δ) * (1 + D / (P : ℝ) ^ (9 / 20 : ℝ))) *
          (A_of j * (P : ℝ) ^ y_of j) ^ pj := by ring
    rw [hrhs_eq] at hfactor_sum
    calc (∑ u ∈ R, g j u ^ pj) ^ w j
        ≤ ((Cgrp * ((P : ℝ) * D) ^ (185 * δ) * (1 + D / (P : ℝ) ^ (9 / 20 : ℝ))) *
            (A_of j * (P : ℝ) ^ y_of j) ^ pj) ^ w j :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun u _ => Real.rpow_nonneg (by cases j <;> exact norm_nonneg _) _)
            hfactor_sum hwj_pos.le
      _ = (Cgrp * ((P : ℝ) * D) ^ (185 * δ) * (1 + D / (P : ℝ) ^ (9 / 20 : ℝ))) ^ w j *
            ((A_of j * (P : ℝ) ^ y_of j) ^ pj) ^ w j :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (Cgrp * ((P : ℝ) * D) ^ (185 * δ) * (1 + D / (P : ℝ) ^ (9 / 20 : ℝ))) ^ w j *
            (A_of j * (P : ℝ) ^ y_of j) := by
          rw [← Real.rpow_mul hbase_nn, show pj * w j = 1 by dsimp [pj]; exact one_div_mul_cancel hwj_pos.ne',
            Real.rpow_one]
  have hprod_A : ∏ j ∈ J, A_of j = Aprod := by
    rw [Finset.prod_insert hnone_not_mem, Finset.prod_image (fun _ _ _ _ h => Option.some_injective _ h)]
    dsimp [A_of, Aprod]; rw [← Finset.prod_union hdisj, hunion]
  have hsum_y : ∑ j ∈ J, y_of j = 1 := by
    rw [Finset.sum_insert hnone_not_mem, Finset.sum_image (fun _ _ _ _ h => Option.some_injective _ h)]
    dsimp [y_of, y]; rw [← Finset.sum_union hdisj, hunion, hsum_x_one]
  have hprod_Py : ∏ j ∈ J, (P : ℝ) ^ y_of j = (P : ℝ) := by
    rw [← Real.rpow_sum_of_pos hP_pos, hsum_y, Real.rpow_one]
  set Bcoef : ℝ := Cgrp * ((P : ℝ) * D) ^ (185 * δ) * (1 + D / (P : ℝ) ^ (9 / 20 : ℝ))
  have hBcoef_pos : 0 < Bcoef := by positivity
  have hprod_B : ∏ j ∈ J, Bcoef ^ w j = Bcoef := by
    rw [← Real.rpow_sum_of_pos hBcoef_pos, hw_sum, Real.rpow_one]
  have hP_factor : (1 + D / (P : ℝ) ^ (9 / 20 : ℝ)) * (P : ℝ) = (P : ℝ) + D * (P : ℝ) ^ (11 / 20 : ℝ) := by
    rw [add_mul, one_mul, div_mul_eq_mul_div, mul_div_assoc,
      show (P : ℝ) / (P : ℝ) ^ (9 / 20 : ℝ) = (P : ℝ) ^ (11 / 20 : ℝ) by
        nth_rw 1 [← Real.rpow_one (P : ℝ)]
        rw [← Real.rpow_sub hP_pos]; norm_num]
  calc ∑ u ∈ R, ‖∏ i ∈ active, aZ.aP (χ_of u) (Finset.Ioc (M i) (2 * M i)) (a i)
          (((2 * Real.pi * tf u : ℝ) : ℂ) * Complex.I)‖
      = ∑ u ∈ R, ∏ j ∈ J, g j u := Finset.sum_congr rfl hprod_g
    _ ≤ ∏ j ∈ J, (∑ u ∈ R, g j u ^ (1 / w j)) ^ w j := hholder
    _ ≤ ∏ j ∈ J, (Bcoef ^ w j * (A_of j * (P : ℝ) ^ y_of j)) :=
        Finset.prod_le_prod₀ (fun j _ => Real.rpow_nonneg
          (Finset.sum_nonneg fun u _ => Real.rpow_nonneg (by cases j <;> exact norm_nonneg _) _) _)
          hfactor
    _ = (∏ j ∈ J, Bcoef ^ w j) * ((∏ j ∈ J, A_of j) * (∏ j ∈ J, (P : ℝ) ^ y_of j)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    _ = Bcoef * (Aprod * (P : ℝ)) := by rw [hprod_B, hprod_A, hprod_Py]
    _ = Cgrp * ((P : ℝ) * D) ^ (185 * δ) * Aprod * ((1 + D / (P : ℝ) ^ (9 / 20 : ℝ)) * (P : ℝ)) := by
        dsimp [Bcoef]; ring
    _ = Cgrp * ((P : ℝ) * D) ^ (185 * δ) * Aprod * ((P : ℝ) + D * (P : ℝ) ^ (11 / 20 : ℝ)) := by
        rw [hP_factor]

/-- Master non-Type-I product moment bound: combines Type II (Cauchy-Schwarz + MVT) and
    Huxley-Hölder (`finset_holder_prod` + `group_dyadic_moment_bound`) into a single unified estimate. -/
theorem product_moment_bound_non_typeI (δ : ℝ) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {κ : Type*} [DecidableEq κ] (active : Finset κ), active.card ≤ 10 →
      ∀ (M : κ → ℕ) (a : κ → ℕ → ℂ) (A : κ → ℝ),
      (∀ i ∈ active, 1 ≤ M i) → (∀ i ∈ active, 0 ≤ A i) →
      (∀ i ∈ active, ∀ n ∈ Finset.Ioc (M i) (2 * M i), ‖a i n‖ ≤ A i) →
      let P : ℕ := ∏ i ∈ active, (2 * M i)
      2 ≤ P →
      (∀ i ∈ active, ((2 * M i : ℕ) : ℝ) ≤ (P : ℝ) ^ (9 / 40 : ℝ)) →
      let x : κ → ℝ := fun i => Real.log ((2 * M i : ℕ) : ℝ) / Real.log (P : ℝ)
      ((∃ t ⊆ active, (9 / 20 : ℝ) ≤ ∑ i ∈ t, x i ∧ ∑ i ∈ t, x i ≤ 11 / 20) ∨
       (∃ t ⊆ active, ∃ k : κ → ℕ,
          0 < ∑ i ∈ t, x i ∧ ∑ i ∈ t, x i < 9 / 20 ∧
          (∀ i ∈ active \ t, 11 / 20 - ∑ j ∈ t, x j < x i ∧ (k i = 2 ∨ k i = 3 ∨ k i = 4)) ∧
          3 ≤ (active \ t).card ∧ (active \ t).card ≤ 5 ∧
          1 ≤ huxCredit 1 (∑ j ∈ t, x j) + ∑ i ∈ active \ t, huxCredit (k i) (x i))) →
      ∀ (r : ℕ) (T : ℝ), 1 ≤ r → 1 ≤ T →
      ∀ {ι : Type} [DecidableEq ι] (R : Finset ι) (χ_of : ι → DirichletCharacter ℂ r) (tf : ι → ℝ),
      (∀ u ∈ R, (χ_of u).IsPrimitive) →
      (∀ u ∈ R, |tf u| ≤ T) →
      (∀ u ∈ R, ∀ v ∈ R, χ_of u = χ_of v → u ≠ v → 1 ≤ |tf u - tf v|) →
      let D : ℝ := (r : ℝ) * (T + 1)
      let Aprod : ℝ := ∏ i ∈ active, A i
      (∑ u ∈ R, ‖∏ i ∈ active, aZ.aP (χ_of u) (Finset.Ioc (M i) (2 * M i)) (a i)
          (((2 * Real.pi * tf u : ℝ) : ℂ) * Complex.I)‖) ≤
        C * ((P : ℝ) * D) ^ (185 * δ) * Aprod * ((P : ℝ) + D * (P : ℝ) ^ (11 / 20 : ℝ)) := by
  obtain ⟨C1, hC1, hT2⟩ := product_moment_bound_typeII δ hδ
  obtain ⟨C2, hC2, hHux⟩ := product_moment_bound_huxley δ hδ hδ4
  refine ⟨max C1 C2, lt_of_lt_of_le hC1 (le_max_left _ _), ?_⟩
  intro κ _ active hact10 M a A hM hA ha P hP2 hsmall x hpart r T hr hT ι _ R χ_of tf hprim htf hsep D Aprod
  have hAprod0 : 0 ≤ Aprod := Finset.prod_nonneg fun i hi => hA i hi
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  rcases hpart with ht2 | hhux
  · exact (hT2 active hact10 M a A hM hA ha hP2 ht2 r T hr hT R χ_of tf hprim htf hsep).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hAprod0)
        (by positivity))
  · exact (hHux active hact10 M a A hM hA ha hP2 hsmall hhux r T hr hT R χ_of tf hprim htf hsep).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hAprod0)
        (by positivity))

end KumchevPart5

namespace KumchevPart6

open Finset Real Complex
open scoped BigOperators

private lemma natCast_prod_cpow {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → ℕ) (z : ℂ) :
    ((∏ i ∈ s, v i : ℕ) : ℂ) ^ z = ∏ i ∈ s, (v i : ℂ) ^ z := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih]

private lemma prod_aP_eq_piFinset_sum {κ : Type*} [DecidableEq κ] (active : Finset κ)
    (M : κ → ℕ) (a : κ → ℕ → ℂ) {r : ℕ} (χ : DirichletCharacter ℂ r) (s : ℂ) :
    (∏ i ∈ active, aZ.aP χ (Finset.Ioc (M i) (2 * M i)) (a i) s) =
      ∑ v ∈ Fintype.piFinset (fun i : active => Finset.Ioc (M i.val) (2 * M i.val)),
        (∏ i : active, a i.val (v i)) * χ ((∏ i : active, v i : ℕ) : ZMod r) *
          ((∏ i : active, v i : ℕ) : ℂ) ^ (-s) := by
  rw [← Finset.prod_coe_sort active (fun i => aZ.aP χ (Finset.Ioc (M i) (2 * M i)) (a i) s)]
  unfold aZ.aP
  rw [Finset.prod_univ_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Nat.cast_prod, map_prod, natCast_prod_cpow]

private lemma scale_ratio_le {X N q : ℕ} {β : ℝ}
    (hX : 1 ≤ X) (hXN : X ≤ N) (hq : 1 ≤ q) :
    let B : ℝ := max (q : ℝ) ((q : ℝ) * (N : ℝ) * |β|)
    let BX : ℝ := max (q : ℝ) ((q : ℝ) * (X : ℝ) * |β|)
    (X : ℝ) / Real.sqrt BX ≤ (N : ℝ) / Real.sqrt B := by
  intro B BX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (hX.trans hXN)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hXN_r : (X : ℝ) ≤ (N : ℝ) := by exact_mod_cast hXN
  have hB_pos : 0 < B := lt_of_lt_of_le hq_pos (le_max_left _ _)
  have hBX_pos : 0 < BX := lt_of_lt_of_le hq_pos (le_max_left _ _)
  have hratio_le1 : (X : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hXN_r
  have hBX_lb : ((X : ℝ) / (N : ℝ)) * B ≤ BX := by
    have h1 : ((X : ℝ) / (N : ℝ)) * (q : ℝ) ≤ BX :=
      (mul_le_of_le_one_left hq_pos.le hratio_le1).trans (le_max_left _ _)
    have h2 : ((X : ℝ) / (N : ℝ)) * ((q : ℝ) * (N : ℝ) * |β|) ≤ BX := by
      have heq : ((X : ℝ) / (N : ℝ)) * ((q : ℝ) * (N : ℝ) * |β|) = (q : ℝ) * (X : ℝ) * |β| := by
        field_simp [hN_pos.ne']
      rw [heq]
      exact le_max_right _ _
    dsimp [B]
    rw [mul_max_of_nonneg _ _ (by positivity)]
    exact max_le h1 h2
  have hsq_lb : Real.sqrt ((X : ℝ) / (N : ℝ)) * Real.sqrt B ≤ Real.sqrt BX := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hBX_lb
  have hX_sq : (X : ℝ) / Real.sqrt ((X : ℝ) / (N : ℝ)) = Real.sqrt ((X : ℝ) * (N : ℝ)) := by
    rw [Real.sqrt_div hX_pos.le, div_div_eq_mul_div, Real.sqrt_mul hX_pos.le]
    have hsqX : Real.sqrt (X : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hX_pos).ne'
    rw [div_eq_iff hsqX]
    have hsq_mul : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hX_pos.le
    calc (X : ℝ) * Real.sqrt (N : ℝ) = (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) * Real.sqrt (N : ℝ) := by rw [hsq_mul]
      _ = Real.sqrt (X : ℝ) * Real.sqrt (N : ℝ) * Real.sqrt (X : ℝ) := by ring
  have hsqXN_le : Real.sqrt ((X : ℝ) * (N : ℝ)) ≤ (N : ℝ) := by
    have h1 : (X : ℝ) * (N : ℝ) ≤ (N : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_right hXN_r hN_pos.le
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_mul_self hN_pos.le)
  calc (X : ℝ) / Real.sqrt BX
      ≤ (X : ℝ) / (Real.sqrt ((X : ℝ) / (N : ℝ)) * Real.sqrt B) :=
        div_le_div_of_nonneg_left hX_pos.le (by positivity) hsq_lb
    _ = ((X : ℝ) / Real.sqrt ((X : ℝ) / (N : ℝ))) / Real.sqrt B := by rw [div_mul_eq_div_div]
    _ = Real.sqrt ((X : ℝ) * (N : ℝ)) / Real.sqrt B := by rw [hX_sq]
    _ ≤ (N : ℝ) / Real.sqrt B := div_le_div_of_nonneg_right hsqXN_le (Real.sqrt_nonneg _)

private lemma scale_cross_le {X N q : ℕ} {β : ℝ}
    (hX : 1 ≤ X) (hXN : X ≤ N) (hq : 1 ≤ q)
    (hB_hi : max (q : ℝ) ((q : ℝ) * (N : ℝ) * |β|) ≤ (N : ℝ) ^ (9 / 20 : ℝ)) :
    let B : ℝ := max (q : ℝ) ((q : ℝ) * (N : ℝ) * |β|)
    let BX : ℝ := max (q : ℝ) ((q : ℝ) * (X : ℝ) * |β|)
    Real.sqrt BX * (X : ℝ) ^ (11 / 20 : ℝ) ≤ (N : ℝ) / Real.sqrt B := by
  intro B BX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (hX.trans hXN)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hXN_r : (X : ℝ) ≤ (N : ℝ) := by exact_mod_cast hXN
  have hB_pos : 0 < B := lt_of_lt_of_le hq_pos (le_max_left _ _)
  have hBX_le_B : BX ≤ B := max_le_max_left _ (by gcongr)
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hB_pos)]
  have hsq : Real.sqrt BX * Real.sqrt B ≤ B := by
    calc Real.sqrt BX * Real.sqrt B ≤ Real.sqrt B * Real.sqrt B :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hBX_le_B) (Real.sqrt_nonneg _)
      _ = B := Real.mul_self_sqrt hB_pos.le
  have hXpow : (X : ℝ) ^ (11 / 20 : ℝ) ≤ (N : ℝ) ^ (11 / 20 : ℝ) :=
    Real.rpow_le_rpow hX_pos.le hXN_r (by norm_num)
  calc Real.sqrt BX * (X : ℝ) ^ (11 / 20 : ℝ) * Real.sqrt B
      = (Real.sqrt BX * Real.sqrt B) * (X : ℝ) ^ (11 / 20 : ℝ) := by ring
    _ ≤ B * (N : ℝ) ^ (11 / 20 : ℝ) := mul_le_mul hsq hXpow (by positivity) hB_pos.le
    _ ≤ (N : ℝ) ^ (9 / 20 : ℝ) * (N : ℝ) ^ (11 / 20 : ℝ) :=
        mul_le_mul_of_nonneg_right hB_hi (by positivity)
    _ = (N : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num

private noncomputable def primAt {q : ℕ} (r : ℕ) (χ : DirichletCharacter ℂ q) :
    DirichletCharacter ℂ r :=
  if h : χ.conductor = r then h ▸ χ.primitiveCharacter else 1

private lemma aP_cast_eq {r1 r2 : ℕ} (h : r1 = r2) (χ : DirichletCharacter ℂ r1)
    (S : Finset ℕ) (a : ℕ → ℂ) (s : ℂ) :
    aZ.aP (h ▸ χ) S a s = aZ.aP χ S a s := by
  subst h; rfl

private lemma isPrimitive_cast {r1 r2 : ℕ} (h : r1 = r2) (χ : DirichletCharacter ℂ r1)
    (hp : χ.IsPrimitive) : (h ▸ χ).IsPrimitive := by
  subst h; exact hp

private lemma changeLevel_cast_prim {q r : ℕ} (χ : DirichletCharacter ℂ q) (h : χ.conductor = r)
    (hdvd : r ∣ q) : DirichletCharacter.changeLevel hdvd (h ▸ χ.primitiveCharacter) = χ := by
  subst h; exact χ.changeLevel_primitiveCharacter

private lemma primAt_inj {q r : ℕ} (hdvd : r ∣ q) {χ1 χ2 : DirichletCharacter ℂ q}
    (h1 : χ1.conductor = r) (h2 : χ2.conductor = r) (heq : primAt r χ1 = primAt r χ2) :
    χ1 = χ2 := by
  have h' : h1 ▸ χ1.primitiveCharacter = h2 ▸ χ2.primitiveCharacter := by
    simpa only [primAt, dif_pos h1, dif_pos h2] using heq
  have hcl := congrArg (DirichletCharacter.changeLevel hdvd) h'
  rwa [changeLevel_cast_prim χ1 h1 hdvd, changeLevel_cast_prim χ2 h2 hdvd] at hcl

/-- Apply `product_moment_bound_non_typeI` to `S_r ×ˢ Kset` by splitting `Kset` into 12 residue classes mod 12. -/
private lemma residue_class_sum_bound (δ : ℝ) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {κ : Type*} [DecidableEq κ] (active : Finset κ), active.card ≤ 10 →
      ∀ (M : κ → ℕ) (a : κ → ℕ → ℂ) (A : κ → ℝ),
      (∀ i ∈ active, 1 ≤ M i) → (∀ i ∈ active, 0 ≤ A i) →
      (∀ i ∈ active, ∀ n ∈ Finset.Ioc (M i) (2 * M i), ‖a i n‖ ≤ A i) →
      let P : ℕ := ∏ i ∈ active, (2 * M i)
      2 ≤ P →
      (∀ i ∈ active, ((2 * M i : ℕ) : ℝ) ≤ (P : ℝ) ^ (9 / 40 : ℝ)) →
      ∀ (q r : ℕ), 1 ≤ q → r ∈ q.divisors →
      ∀ (Kset : Finset ℤ) (T : ℝ), 1 ≤ T →
      (∀ k ∈ Kset, |(k : ℝ)| / 12 ≤ T) →
      let D : ℝ := (r : ℝ) * (T + 1)
      let Aprod : ℝ := ∏ i ∈ active, A i
      (∑ k ∈ Kset,
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = r),
          ‖∏ i ∈ active, aZ.aP χ.primitiveCharacter (Finset.Ioc (M i) (2 * M i)) (a i)
            (((2 * Real.pi * (-(k : ℝ) / 12) : ℝ) : ℂ) * Complex.I)‖) ≤
        C * ((P : ℝ) * D) ^ (185 * δ) * Aprod * ((P : ℝ) + D * (P : ℝ) ^ (11 / 20 : ℝ)) := by
  obtain ⟨Cpm, hCpm, hPM⟩ := KumchevPart5.product_moment_bound_non_typeI δ hδ hδ4
  refine ⟨12 * Cpm, by positivity, ?_⟩
  intro κ _ active hact10 M a A hM hA ha P hP2 hP_small q r hq hr Kset T hT hKT D Aprod
  classical
  have hr_dvd : r ∣ q := Nat.dvd_of_mem_divisors hr
  have hr_pos : 1 ≤ r := Nat.pos_of_dvd_of_pos hr_dvd hq
  -- Verify hypotheses for combinatorial_partition
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast hP2)
  let x : κ → ℝ := fun i => Real.log ((2 * M i : ℕ) : ℝ) / Real.log (P : ℝ)
  have hx0 : ∀ i ∈ active, 0 ≤ x i := fun i hi => by
    have h2m : (1 : ℝ) ≤ ((2 * M i : ℕ) : ℝ) := by
      have := hM i hi; exact_mod_cast (by omega : 1 ≤ 2 * M i)
    exact div_nonneg (Real.log_nonneg h2m) hlogP_pos.le
  have hxhi : ∀ i ∈ active, x i ≤ 9 / 40 := fun i hi => by
    dsimp only [x]
    rw [div_le_iff₀ hlogP_pos]
    have h2m_pos : (0 : ℝ) < ((2 * M i : ℕ) : ℝ) := by
      have := hM i hi; exact_mod_cast (by omega : 0 < 2 * M i)
    have hlog := Real.log_le_log h2m_pos (hP_small i hi)
    rwa [Real.log_rpow hP_pos] at hlog
  have hsum_x : ∑ i ∈ active, x i = 1 := by
    dsimp only [x]
    rw [← Finset.sum_div]
    have hprod_log : ∑ i ∈ active, Real.log ((2 * M i : ℕ) : ℝ) = Real.log (P : ℝ) := by
      rw [← Real.log_prod (fun i hi => by have := hM i hi; positivity)]
      congr 1; dsimp [P]; push_cast; rfl
    rw [hprod_log, div_self hlogP_pos.ne']
  have hpart_raw := KumchevPart3.combinatorial_partition active x hx0 hxhi hsum_x
  have hpart : (∃ t ⊆ active, (9 / 20 : ℝ) ≤ ∑ i ∈ t, x i ∧ ∑ i ∈ t, x i ≤ 11 / 20) ∨
      (∃ t ⊆ active, ∃ k : κ → ℕ,
        0 < ∑ i ∈ t, x i ∧ ∑ i ∈ t, x i < 9 / 20 ∧
        (∀ i ∈ active \ t, 11 / 20 - ∑ j ∈ t, x j < x i ∧ (k i = 2 ∨ k i = 3 ∨ k i = 4)) ∧
        3 ≤ (active \ t).card ∧ (active \ t).card ≤ 5 ∧
        1 ≤ KumchevPart5.huxCredit 1 (∑ j ∈ t, x j) +
          ∑ i ∈ active \ t, KumchevPart5.huxCredit (k i) (x i)) := by
    rcases hpart_raw with h1 | ⟨t, k, ht, hpos, hlt, hstep, h3, h5, hcr⟩
    · exact Or.inl h1
    · exact Or.inr ⟨t, ht, k, hpos, hlt, hstep, h3, h5, hcr⟩
  -- Split Kset into 12 residue classes mod 12
  set Sr : Finset (DirichletCharacter ℂ q) :=
    (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = r)
  let Krem (rem : ℕ) : Finset ℤ := Kset.filter (fun k => (k.emod 12).toNat = rem)
  have hKsplit : Kset = (Finset.range 12).biUnion Krem := by
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_range, Krem, Finset.mem_filter]
    constructor
    · intro hk
      refine ⟨(k.emod 12).toNat, ?_, hk, rfl⟩
      have hnn := Int.emod_nonneg k (by decide : (12 : ℤ) ≠ 0)
      have hlt := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 12)
      have hcast : ((k.emod 12).toNat : ℤ) = k.emod 12 := Int.toNat_of_nonneg hnn
      have hlt' : ((k.emod 12).toNat : ℤ) < 12 := hcast.symm ▸ hlt
      exact_mod_cast hlt'
    · rintro ⟨_, _, hk, _⟩; exact hk
  have hKdisj : Set.PairwiseDisjoint (Finset.range 12 : Set ℕ) Krem := by
    intro r1 _ r2 _ hne
    change Disjoint (Krem r1) (Krem r2)
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 := (Finset.mem_filter.mp hk1).2
    have h2 := (Finset.mem_filter.mp hk2).2
    exact hne (h1.symm.trans h2)
  have hrem_bound : ∀ rem ∈ Finset.range 12,
      (∑ k ∈ Krem rem, ∑ χ ∈ Sr,
        ‖∏ i ∈ active, aZ.aP χ.primitiveCharacter (Finset.Ioc (M i) (2 * M i)) (a i)
          (((2 * Real.pi * (-(k : ℝ) / 12) : ℝ) : ℂ) * Complex.I)‖) ≤
        Cpm * ((P : ℝ) * D) ^ (185 * δ) * Aprod * ((P : ℝ) + D * (P : ℝ) ^ (11 / 20 : ℝ)) := by
    intro rem _
    set R : Finset (DirichletCharacter ℂ q × ℤ) := Sr ×ˢ Krem rem
    let χ_of : DirichletCharacter ℂ q × ℤ → DirichletCharacter ℂ r := fun u => primAt r u.1
    let tf : DirichletCharacter ℂ q × ℤ → ℝ := fun u => -(u.2 : ℝ) / 12
    have hprim : ∀ u ∈ R, (χ_of u).IsPrimitive := by
      intro u hu
      have hcond : u.1.conductor = r := (Finset.mem_filter.mp (Finset.mem_product.mp hu).1).2
      dsimp only [χ_of, primAt]
      rw [dif_pos hcond]
      exact isPrimitive_cast hcond u.1.primitiveCharacter u.1.primitiveCharacter_isPrimitive
    have htf : ∀ u ∈ R, |tf u| ≤ T := by
      intro u hu
      have hk : u.2 ∈ Kset := (Finset.mem_filter.mp (Finset.mem_product.mp hu).2).1
      dsimp only [tf]
      rw [neg_div, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
      exact hKT u.2 hk
    have hsep : ∀ u ∈ R, ∀ v ∈ R, χ_of u = χ_of v → u ≠ v → 1 ≤ |tf u - tf v| := by
      intro u hu v hv hχeq hne
      have hu1 : u.1.conductor = r := (Finset.mem_filter.mp (Finset.mem_product.mp hu).1).2
      have hv1 : v.1.conductor = r := (Finset.mem_filter.mp (Finset.mem_product.mp hv).1).2
      have hχ : u.1 = v.1 := primAt_inj hr_dvd hu1 hv1 hχeq
      have hk_ne : u.2 ≠ v.2 := fun h => hne (Prod.ext hχ h)
      have hu2 := (Finset.mem_filter.mp (Finset.mem_product.mp hu).2).2
      have hv2 := (Finset.mem_filter.mp (Finset.mem_product.mp hv).2).2
      have heq_mod : u.2.emod 12 = v.2.emod 12 := by
        have hnn1 := Int.emod_nonneg u.2 (by decide : (12 : ℤ) ≠ 0)
        have hnn2 := Int.emod_nonneg v.2 (by decide : (12 : ℤ) ≠ 0)
        have hc1 : ((u.2.emod 12).toNat : ℤ) = u.2.emod 12 := Int.toNat_of_nonneg hnn1
        have hc2 : ((v.2.emod 12).toNat : ℤ) = v.2.emod 12 := Int.toNat_of_nonneg hnn2
        have hto : (u.2.emod 12).toNat = (v.2.emod 12).toNat := hu2.trans hv2.symm
        omega
      have hdvd12 : (12 : ℤ) ∣ (u.2 - v.2) :=
        Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp heq_mod)
      have hsub_ne : u.2 - v.2 ≠ 0 := sub_ne_zero.mpr hk_ne
      have hdvd_abs : (12 : ℤ) ∣ |u.2 - v.2| := by
        rcases abs_choice (u.2 - v.2) with h | h <;> rw [h]
        · exact hdvd12
        · exact hdvd12.neg_right
      have habs12 : (12 : ℤ) ≤ |u.2 - v.2| := Int.le_of_dvd (abs_pos.mpr hsub_ne) hdvd_abs
      have habs12_r : (12 : ℝ) ≤ |(u.2 : ℝ) - (v.2 : ℝ)| := by
        have h1 : (12 : ℝ) ≤ ((|u.2 - v.2| : ℤ) : ℝ) := by exact_mod_cast habs12
        simpa only [Int.cast_abs, Int.cast_sub] using h1
      have hdiff : |tf u - tf v| = |(u.2 : ℝ) - (v.2 : ℝ)| / 12 := by
        dsimp only [tf]
        rw [show -(u.2 : ℝ) / 12 - -(v.2 : ℝ) / 12 = -(((u.2 : ℝ) - (v.2 : ℝ)) / 12) by ring,
          abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
      rw [hdiff, one_le_div (by norm_num)]
      exact habs12_r
    have hpm := hPM active hact10 M a A hM hA ha hP2 hP_small hpart r T hr_pos hT R χ_of tf hprim htf hsep
    have hsum_eq : (∑ k ∈ Krem rem, ∑ χ ∈ Sr,
          ‖∏ i ∈ active, aZ.aP χ.primitiveCharacter (Finset.Ioc (M i) (2 * M i)) (a i)
            (((2 * Real.pi * (-(k : ℝ) / 12) : ℝ) : ℂ) * Complex.I)‖) =
        ∑ u ∈ R, ‖∏ i ∈ active, aZ.aP (χ_of u) (Finset.Ioc (M i) (2 * M i)) (a i)
          (((2 * Real.pi * tf u : ℝ) : ℂ) * Complex.I)‖ := by
      rw [Finset.sum_comm]
      dsimp only [R]
      rw [← Finset.sum_product']
      apply Finset.sum_congr rfl
      intro u hu
      have hcond : u.1.conductor = r := (Finset.mem_filter.mp (Finset.mem_product.mp hu).1).2
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      dsimp only [χ_of, primAt, tf]
      rw [dif_pos hcond, aP_cast_eq hcond]
    rw [hsum_eq]
    exact hpm
  calc (∑ k ∈ Kset, ∑ χ ∈ Sr,
          ‖∏ i ∈ active, aZ.aP χ.primitiveCharacter (Finset.Ioc (M i) (2 * M i)) (a i)
            (((2 * Real.pi * (-(k : ℝ) / 12) : ℝ) : ℂ) * Complex.I)‖)
      = ∑ rem ∈ Finset.range 12, ∑ k ∈ Krem rem, ∑ χ ∈ Sr,
          ‖∏ i ∈ active, aZ.aP χ.primitiveCharacter (Finset.Ioc (M i) (2 * M i)) (a i)
            (((2 * Real.pi * (-(k : ℝ) / 12) : ℝ) : ℂ) * Complex.I)‖ := by
          conv_lhs => rw [hKsplit]
          exact Finset.sum_biUnion hKdisj
    _ ≤ ∑ _rem ∈ Finset.range 12,
          (Cpm * ((P : ℝ) * D) ^ (185 * δ) * Aprod * ((P : ℝ) + D * (P : ℝ) ^ (11 / 20 : ℝ))) :=
          Finset.sum_le_sum hrem_bound
    _ = 12 * Cpm * ((P : ℝ) * D) ^ (185 * δ) * Aprod * ((P : ℝ) + D * (P : ℝ) ^ (11 / 20 : ℝ)) := by
          simp; ring

/-- Region 1 (`|k| ≤ H0`) per-conductor Fourier sum bound. -/
private lemma box_non_typeI_conductor_reg1 (δ : ℝ) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {κ : Type*} [DecidableEq κ] (active : Finset κ), active.card ≤ 10 →
      ∀ (M : κ → ℕ) (a : κ → ℕ → ℂ) (A : κ → ℝ),
      (∀ i ∈ active, 1 ≤ M i) → (∀ i ∈ active, 0 ≤ A i) →
      (∀ i ∈ active, ∀ n ∈ Finset.Ioc (M i) (2 * M i), ‖a i n‖ ≤ A i) →
      ∀ (X N q r : ℕ) (β : ℝ) (c : ℤ → ℂ),
      16 ≤ X → X ≤ N → 1 ≤ q → r ∈ q.divisors → |β| ≤ 1 →
      let P : ℕ := ∏ i ∈ active, (2 * M i)
      X < P → P ≤ 2 ^ 11 * X →
      (∀ i ∈ active, ((2 * M i : ℕ) : ℝ) ≤ (P : ℝ) ^ (9 / 40 : ℝ)) →
      let B : ℝ := max (q : ℝ) ((q : ℝ) * (N : ℝ) * |β|)
      B ≤ (N : ℝ) ^ (9 / 20 : ℝ) →
      (∀ k : ℤ, ‖c k‖ ≤ 3 / Real.sqrt (1 + (X : ℝ) * |β|)) →
      let Kcut : ℕ := 100000 * X ^ 3
      let H0 : ℕ := Nat.ceil (96 * ((X : ℝ) * |β| + 1))
      let Aprod : ℝ := ∏ i ∈ active, A i
      (Real.sqrt (r : ℝ) / (q.totient : ℝ)) *
        (∑ k ∈ (Finset.Icc (-(Kcut : ℤ)) (Kcut : ℤ)).filter (fun k : ℤ => k.natAbs ≤ H0), ‖c k‖ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = r),
            ‖∏ i ∈ active, aZ.aP χ.primitiveCharacter (Finset.Ioc (M i) (2 * M i)) (a i)
              (((2 * Real.pi * (-(k : ℝ) / 12) : ℝ) : ℂ) * Complex.I)‖) ≤
        C * (N : ℝ) ^ (928 * δ) * Aprod * ((N : ℝ) / Real.sqrt B) := by
  obtain ⟨Cres, hCres, hRES⟩ := residue_class_sum_bound δ hδ hδ4
  obtain ⟨Cφ, hCφ, hφ⟩ := KumchevPart5.totient_ge_rpow δ hδ
  set Cpow28 : ℝ := (2 : ℝ) ^ (28 * (185 * δ))
  set C1 : ℝ := (Cres * Cpow28 / Cφ) * (3 * 2 ^ 11 + 66 * 2 ^ 11)
  refine ⟨C1, by positivity, ?_⟩
  intro κ _ active hact10 M a A hM hA ha X N q r β c hX hXN hq hr hβ P hXP hP_le hP_small B hB_hi hc1 Kcut H0 Aprod
  have hP2 : 2 ≤ P := by omega
  have hr_dvd : r ∣ q := Nat.dvd_of_mem_divisors hr
  have hr_pos_nat : 1 ≤ r := Nat.pos_of_dvd_of_pos hr_dvd hq
  have hr_le_q : r ≤ q := Nat.le_of_dvd hq hr_dvd
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos_nat
  have hq_le_N : (q : ℝ) ≤ (N : ℝ) := by
    calc (q : ℝ) ≤ B := le_max_left _ _
      _ ≤ (N : ℝ) ^ (9 / 20 : ℝ) := hB_hi
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have hr_le_N : (r : ℝ) ≤ (N : ℝ) := (by exact_mod_cast hr_le_q : (r : ℝ) ≤ (q : ℝ)).trans hq_le_N
  have hP_le_r : (P : ℝ) ≤ 2 ^ 11 * (X : ℝ) := by exact_mod_cast hP_le
  have hP_le_N : (P : ℝ) ≤ 2 ^ 11 * (N : ℝ) := hP_le_r.trans (by gcongr)
  have hP11 : (P : ℝ) ^ (11 / 20 : ℝ) ≤ 2 ^ 11 * (X : ℝ) ^ (11 / 20 : ℝ) := by
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg P) hP_le_r (by norm_num : (0 : ℝ) ≤ 11 / 20)
    rw [Real.mul_rpow (by norm_num) hX_pos.le] at h1
    have h2 : ((2 : ℝ) ^ (11 : ℕ)) ^ (11 / 20 : ℝ) ≤ (2 : ℝ) ^ (11 : ℕ) := by
      calc ((2 : ℝ) ^ (11 : ℕ)) ^ (11 / 20 : ℝ) ≤ ((2 : ℝ) ^ (11 : ℕ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = (2 : ℝ) ^ (11 : ℕ) := Real.rpow_one _
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hAprod0 : 0 ≤ Aprod := Finset.prod_nonneg fun i hi => hA i hi
  set BX : ℝ := max (q : ℝ) ((q : ℝ) * (X : ℝ) * |β|)
  have hBX_pos : 0 < BX := lt_of_lt_of_le hq_pos (le_max_left _ _)
  have hB_pos : 0 < B := lt_of_lt_of_le hq_pos (le_max_left _ _)
  have hscale1 : (X : ℝ) / Real.sqrt BX ≤ (N : ℝ) / Real.sqrt B := scale_ratio_le (by omega) hXN hq
  have hscale2 : Real.sqrt BX * (X : ℝ) ^ (11 / 20 : ℝ) ≤ (N : ℝ) / Real.sqrt B :=
    scale_cross_le (by omega) hXN hq hB_hi
  have hφ_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hinv_φ : 1 / (q.totient : ℝ) ≤ (1 / Cφ) * (N : ℝ) ^ δ / (q : ℝ) := by
    have h1 := hφ q hq
    have hq_split : (q : ℝ) ^ (1 - δ) = (q : ℝ) / (q : ℝ) ^ δ := by
      rw [Real.rpow_sub hq_pos, Real.rpow_one]
    rw [hq_split] at h1
    have h2 : (Cφ * (q : ℝ)) / (N : ℝ) ^ δ ≤ (q.totient : ℝ) := by
      calc (Cφ * (q : ℝ)) / (N : ℝ) ^ δ
          ≤ (Cφ * (q : ℝ)) / (q : ℝ) ^ δ :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (Real.rpow_le_rpow hq_pos.le hq_le_N hδ.le)
        _ = Cφ * ((q : ℝ) / (q : ℝ) ^ δ) := by ring
        _ ≤ (q.totient : ℝ) := h1
    rw [one_div_le hφ_pos (by positivity)]
    have heq : 1 / ((1 / Cφ) * (N : ℝ) ^ δ / (q : ℝ)) = (Cφ * (q : ℝ)) / (N : ℝ) ^ δ := by
      field_simp [hCφ.ne', hq_pos.ne', (Real.rpow_pos_of_pos hN_pos δ).ne']
    rwa [heq]
  have hsqrt_r_div_φ : Real.sqrt (r : ℝ) / (q.totient : ℝ) ≤ (1 / Cφ) * (N : ℝ) ^ δ / Real.sqrt (q : ℝ) := by
    calc Real.sqrt (r : ℝ) / (q.totient : ℝ)
        = Real.sqrt (r : ℝ) * (1 / (q.totient : ℝ)) := by ring
      _ ≤ Real.sqrt (q : ℝ) * ((1 / Cφ) * (N : ℝ) ^ δ / (q : ℝ)) :=
          mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast hr_le_q)) hinv_φ (by positivity) (by positivity)
      _ = (1 / Cφ) * (N : ℝ) ^ δ / Real.sqrt (q : ℝ) := by
          have hsq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) := Real.mul_self_sqrt hq_pos.le
          have hsqne : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
          field_simp [hCφ.ne', hq_pos.ne', hsqne]
          nlinarith [hsq]
  have hqXβ_lb : BX ≤ (q : ℝ) * (1 + (X : ℝ) * |β|) := by
    dsimp [BX]; rw [mul_add, mul_one]
    exact max_le (by linarith [show 0 ≤ (q : ℝ) * ((X : ℝ) * |β|) by positivity]) (by linarith [hq_pos])
  have hqXβ_ub : (q : ℝ) * (1 + (X : ℝ) * |β|) ≤ 2 * BX := by
    rw [mul_add, mul_one]
    have h1 : (q : ℝ) ≤ BX := le_max_left _ _
    have h2 : (q : ℝ) * ((X : ℝ) * |β|) ≤ BX := by
      have heq : (q : ℝ) * ((X : ℝ) * |β|) = (q : ℝ) * (X : ℝ) * |β| := by ring
      rw [heq]; exact le_max_right _ _
    linarith
  have h1Xβ_pos : 0 < 1 + (X : ℝ) * |β| := by positivity
  have hH0_le : (H0 : ℝ) ≤ 96 * ((X : ℝ) * |β| + 1) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  set T1 : ℝ := (H0 : ℝ) / 12 + 1
  have hT1 : 1 ≤ T1 := by dsimp [T1]; linarith [show (0 : ℝ) ≤ (H0 : ℝ) / 12 by positivity]
  have hKT1 : ∀ k ∈ (Finset.Icc (-(Kcut : ℤ)) (Kcut : ℤ)).filter (fun k : ℤ => k.natAbs ≤ H0),
      |(k : ℝ)| / 12 ≤ T1 := by
    intro k hk
    have hle : k.natAbs ≤ H0 := (Finset.mem_filter.mp hk).2
    have habs : |(k : ℝ)| = (k.natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [habs]; dsimp [T1]
    have : (k.natAbs : ℝ) ≤ (H0 : ℝ) := by exact_mod_cast hle
    linarith
  set D1 : ℝ := (r : ℝ) * (T1 + 1)
  have hD1_le : D1 ≤ 11 * (r : ℝ) * (1 + (X : ℝ) * |β|) := by
    dsimp [D1, T1]
    have hXβ0 : 0 ≤ (X : ℝ) * |β| := mul_nonneg hX_pos.le (abs_nonneg β)
    have h1 : (H0 : ℝ) / 12 + 1 + 1 ≤ 11 * (1 + (X : ℝ) * |β|) := by linarith only [hH0_le, hXβ0]
    nlinarith only [h1, hr_pos]
  have hD1_le_N4 : D1 ≤ 100000 * (N : ℝ) ^ 4 := by
    have hXN_r : (X : ℝ) ≤ (N : ℝ) := by exact_mod_cast hXN
    have h1 : 1 + (X : ℝ) * |β| ≤ 2 * (N : ℝ) := by
      have hXβ : (X : ℝ) * |β| ≤ (X : ℝ) := mul_le_of_le_one_right hX_pos.le hβ
      linarith only [hXβ, hXN_r, hN_ge1]
    have h2 : D1 ≤ 22 * (N : ℝ) ^ 2 := by
      have hmul : (r : ℝ) * (1 + (X : ℝ) * |β|) ≤ (N : ℝ) * (2 * (N : ℝ)) :=
        mul_le_mul hr_le_N h1 (by linarith [h1Xβ_pos]) hN_pos.le
      nlinarith only [hD1_le, hmul]
    have hN2 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 4 := pow_le_pow_right₀ hN_ge1 (by decide)
    have hN4_pos : 0 ≤ (N : ℝ) ^ 4 := by positivity
    linarith only [h2, hN2, hN4_pos]
  have hPD1 : ((P : ℝ) * D1) ^ (185 * δ) ≤ Cpow28 * (N : ℝ) ^ (925 * δ) := by
    have hPD : (P : ℝ) * D1 ≤ (2 : ℝ) ^ (28 : ℕ) * (N : ℝ) ^ (5 : ℕ) := by
      calc (P : ℝ) * D1 ≤ (2 ^ 11 * (N : ℝ)) * (100000 * (N : ℝ) ^ 4) :=
            mul_le_mul hP_le_N hD1_le_N4 (by dsimp [D1]; positivity) (by positivity)
        _ = (2 ^ 11 * 100000) * (N : ℝ) ^ 5 := by ring
        _ ≤ (2 : ℝ) ^ (28 : ℕ) * (N : ℝ) ^ (5 : ℕ) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity); norm_num
    calc ((P : ℝ) * D1) ^ (185 * δ)
        ≤ ((2 : ℝ) ^ (28 : ℕ) * (N : ℝ) ^ (5 : ℕ)) ^ (185 * δ) :=
          Real.rpow_le_rpow (by dsimp [D1]; positivity) hPD (by positivity)
      _ = ((2 : ℝ) ^ (28 : ℕ)) ^ (185 * δ) * ((N : ℝ) ^ (5 : ℕ)) ^ (185 * δ) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = Cpow28 * (N : ℝ) ^ (925 * δ) := by
          dsimp [Cpow28]
          rw [← Real.rpow_natCast (2 : ℝ) 28, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast (N : ℝ) 5, ← Real.rpow_mul hN_pos.le]
          push_cast; ring_nf
  have hres1 := hRES active hact10 M a A hM hA ha hP2 hP_small q r hq hr
    ((Finset.Icc (-(Kcut : ℤ)) (Kcut : ℤ)).filter (fun k : ℤ => k.natAbs ≤ H0)) T1 hT1 hKT1
  have hsum_c : (∑ k ∈ (Finset.Icc (-(Kcut : ℤ)) (Kcut : ℤ)).filter (fun k : ℤ => k.natAbs ≤ H0),
        ‖c k‖ * ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = r),
          ‖∏ i ∈ active, aZ.aP χ.primitiveCharacter (Finset.Ioc (M i) (2 * M i)) (a i)
            (((2 * Real.pi * (-(k : ℝ) / 12) : ℝ) : ℂ) * Complex.I)‖) ≤
      (3 / Real.sqrt (1 + (X : ℝ) * |β|)) *
        ∑ k ∈ (Finset.Icc (-(Kcut : ℤ)) (Kcut : ℤ)).filter (fun k : ℤ => k.natAbs ≤ H0),
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = r),
            ‖∏ i ∈ active, aZ.aP χ.primitiveCharacter (Finset.Ioc (M i) (2 * M i)) (a i)
              (((2 * Real.pi * (-(k : ℝ) / 12) : ℝ) : ℂ) * Complex.I)‖ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hc1 k)
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hterm1 : (Real.sqrt (r : ℝ) / (q.totient : ℝ)) * (3 / Real.sqrt (1 + (X : ℝ) * |β|)) * (P : ℝ) ≤
      ((3 * 2 ^ 11) / Cφ) * (N : ℝ) ^ δ * ((N : ℝ) / Real.sqrt B) := by
    have hsq_mul : Real.sqrt (q : ℝ) * Real.sqrt (1 + (X : ℝ) * |β|) =
        Real.sqrt ((q : ℝ) * (1 + (X : ℝ) * |β|)) := (Real.sqrt_mul hq_pos.le _).symm
    calc (Real.sqrt (r : ℝ) / (q.totient : ℝ)) * (3 / Real.sqrt (1 + (X : ℝ) * |β|)) * (P : ℝ)
        ≤ ((1 / Cφ) * (N : ℝ) ^ δ / Real.sqrt (q : ℝ)) * (3 / Real.sqrt (1 + (X : ℝ) * |β|)) * (2 ^ 11 * (X : ℝ)) := by gcongr
      _ = ((3 * 2 ^ 11) / Cφ) * (N : ℝ) ^ δ * ((X : ℝ) / (Real.sqrt (q : ℝ) * Real.sqrt (1 + (X : ℝ) * |β|))) := by ring
      _ = ((3 * 2 ^ 11) / Cφ) * (N : ℝ) ^ δ * ((X : ℝ) / Real.sqrt ((q : ℝ) * (1 + (X : ℝ) * |β|))) := by rw [hsq_mul]
      _ ≤ ((3 * 2 ^ 11) / Cφ) * (N : ℝ) ^ δ * ((X : ℝ) / Real.sqrt BX) := by gcongr
      _ ≤ ((3 * 2 ^ 11) / Cφ) * (N : ℝ) ^ δ * ((N : ℝ) / Real.sqrt B) := by gcongr
  have hterm2 : (Real.sqrt (r : ℝ) / (q.totient : ℝ)) * (3 / Real.sqrt (1 + (X : ℝ) * |β|)) *
        (D1 * (P : ℝ) ^ (11 / 20 : ℝ)) ≤
      ((66 * 2 ^ 11) / Cφ) * (N : ℝ) ^ δ * ((N : ℝ) / Real.sqrt B) := by
    have hr_sq : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hr_le_q
    have hsq_q : (q : ℝ) / Real.sqrt (q : ℝ) = Real.sqrt (q : ℝ) := by
      rw [div_eq_iff (Real.sqrt_pos.mpr hq_pos).ne', Real.mul_self_sqrt hq_pos.le]
    have hsq_1X : (1 + (X : ℝ) * |β|) / Real.sqrt (1 + (X : ℝ) * |β|) = Real.sqrt (1 + (X : ℝ) * |β|) := by
      rw [div_eq_iff (Real.sqrt_pos.mpr h1Xβ_pos).ne', Real.mul_self_sqrt h1Xβ_pos.le]
    have hsq_ub : Real.sqrt (q : ℝ) * Real.sqrt (1 + (X : ℝ) * |β|) ≤ 2 * Real.sqrt BX := by
      rw [← Real.sqrt_mul hq_pos.le]
      calc Real.sqrt ((q : ℝ) * (1 + (X : ℝ) * |β|)) ≤ Real.sqrt (4 * BX) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 * Real.sqrt BX := by rw [Real.sqrt_mul (by norm_num)]; norm_num
    calc (Real.sqrt (r : ℝ) / (q.totient : ℝ)) * (3 / Real.sqrt (1 + (X : ℝ) * |β|)) *
            (D1 * (P : ℝ) ^ (11 / 20 : ℝ))
        ≤ ((1 / Cφ) * (N : ℝ) ^ δ / Real.sqrt (q : ℝ)) * (3 / Real.sqrt (1 + (X : ℝ) * |β|)) *
            ((11 * (q : ℝ) * (1 + (X : ℝ) * |β|)) * (2 ^ 11 * (X : ℝ) ^ (11 / 20 : ℝ))) := by
          have hD1q : D1 ≤ 11 * (q : ℝ) * (1 + (X : ℝ) * |β|) := hD1_le.trans (by gcongr)
          gcongr
      _ = ((33 * 2 ^ 11) / Cφ) * (N : ℝ) ^ δ *
            (((q : ℝ) / Real.sqrt (q : ℝ)) * ((1 + (X : ℝ) * |β|) / Real.sqrt (1 + (X : ℝ) * |β|))) *
            (X : ℝ) ^ (11 / 20 : ℝ) := by ring
      _ = ((33 * 2 ^ 11) / Cφ) * (N : ℝ) ^ δ *
            (Real.sqrt (q : ℝ) * Real.sqrt (1 + (X : ℝ) * |β|)) * (X : ℝ) ^ (11 / 20 : ℝ) := by rw [hsq_q, hsq_1X]
      _ ≤ ((33 * 2 ^ 11) / Cφ) * (N : ℝ) ^ δ * (2 * Real.sqrt BX) * (X : ℝ) ^ (11 / 20 : ℝ) := by gcongr
      _ = ((66 * 2 ^ 11) / Cφ) * (N : ℝ) ^ δ * (Real.sqrt BX * (X : ℝ) ^ (11 / 20 : ℝ)) := by ring
      _ ≤ ((66 * 2 ^ 11) / Cφ) * (N : ℝ) ^ δ * ((N : ℝ) / Real.sqrt B) := by gcongr
  have hN926 : (N : ℝ) ^ (925 * δ) * (N : ℝ) ^ δ ≤ (N : ℝ) ^ (928 * δ) := by
    rw [← Real.rpow_add hN_pos, show 925 * δ + δ = 926 * δ by ring]
    exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
  calc (Real.sqrt (r : ℝ) / (q.totient : ℝ)) *
        (∑ k ∈ (Finset.Icc (-(Kcut : ℤ)) (Kcut : ℤ)).filter (fun k : ℤ => k.natAbs ≤ H0), ‖c k‖ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = r),
            ‖∏ i ∈ active, aZ.aP χ.primitiveCharacter (Finset.Ioc (M i) (2 * M i)) (a i)
              (((2 * Real.pi * (-(k : ℝ) / 12) : ℝ) : ℂ) * Complex.I)‖)
      ≤ (Real.sqrt (r : ℝ) / (q.totient : ℝ)) *
          ((3 / Real.sqrt (1 + (X : ℝ) * |β|)) *
            (Cres * ((P : ℝ) * D1) ^ (185 * δ) * Aprod * ((P : ℝ) + D1 * (P : ℝ) ^ (11 / 20 : ℝ)))) := by
        gcongr; exact hsum_c.trans (mul_le_mul_of_nonneg_left hres1 (by positivity))
    _ ≤ (Real.sqrt (r : ℝ) / (q.totient : ℝ)) *
          ((3 / Real.sqrt (1 + (X : ℝ) * |β|)) *
            (Cres * (Cpow28 * (N : ℝ) ^ (925 * δ)) * Aprod * ((P : ℝ) + D1 * (P : ℝ) ^ (11 / 20 : ℝ)))) := by gcongr
    _ = Cres * Cpow28 * (N : ℝ) ^ (925 * δ) * Aprod *
          ((Real.sqrt (r : ℝ) / (q.totient : ℝ)) * (3 / Real.sqrt (1 + (X : ℝ) * |β|)) * (P : ℝ) +
           (Real.sqrt (r : ℝ) / (q.totient : ℝ)) * (3 / Real.sqrt (1 + (X : ℝ) * |β|)) *
             (D1 * (P : ℝ) ^ (11 / 20 : ℝ))) := by ring
    _ ≤ Cres * Cpow28 * (N : ℝ) ^ (925 * δ) * Aprod *
          (((3 * 2 ^ 11) / Cφ) * (N : ℝ) ^ δ * ((N : ℝ) / Real.sqrt B) +
           ((66 * 2 ^ 11) / Cφ) * (N : ℝ) ^ δ * ((N : ℝ) / Real.sqrt B)) := by gcongr
    _ = C1 * ((N : ℝ) ^ (925 * δ) * (N : ℝ) ^ δ) * Aprod * ((N : ℝ) / Real.sqrt B) := by dsimp [C1]; ring
    _ ≤ C1 * (N : ℝ) ^ (928 * δ) * Aprod * ((N : ℝ) / Real.sqrt B) := by gcongr

/-- Region 2 (`H0 < |k| ≤ Kcut`) per-conductor Fourier sum bound via dyadic frequency bands. -/
private lemma box_non_typeI_conductor_reg2 (δ : ℝ) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {κ : Type*} [DecidableEq κ] (active : Finset κ), active.card ≤ 10 →
      ∀ (M : κ → ℕ) (a : κ → ℕ → ℂ) (A : κ → ℝ),
      (∀ i ∈ active, 1 ≤ M i) → (∀ i ∈ active, 0 ≤ A i) →
      (∀ i ∈ active, ∀ n ∈ Finset.Ioc (M i) (2 * M i), ‖a i n‖ ≤ A i) →
      ∀ (X N q r : ℕ) (β : ℝ) (c : ℤ → ℂ),
      16 ≤ X → X ≤ N → 1 ≤ q → r ∈ q.divisors → |β| ≤ 1 →
      let P : ℕ := ∏ i ∈ active, (2 * M i)
      X < P → P ≤ 2 ^ 11 * X →
      (∀ i ∈ active, ((2 * M i : ℕ) : ℝ) ≤ (P : ℝ) ^ (9 / 40 : ℝ)) →
      let B : ℝ := max (q : ℝ) ((q : ℝ) * (N : ℝ) * |β|)
      B ≤ (N : ℝ) ^ (9 / 20 : ℝ) →
      (∀ k : ℤ, 96 * ((X : ℝ) * |β| + 1) ≤ |(k : ℝ)| → ‖c k‖ ≤ 6 / |(k : ℝ)|) →
      let Kcut : ℕ := 100000 * X ^ 3
      let H0 : ℕ := Nat.ceil (96 * ((X : ℝ) * |β| + 1))
      let Aprod : ℝ := ∏ i ∈ active, A i
      (Real.sqrt (r : ℝ) / (q.totient : ℝ)) *
        (∑ k ∈ (Finset.Icc (-(Kcut : ℤ)) (Kcut : ℤ)).filter (fun k : ℤ => ¬ k.natAbs ≤ H0), ‖c k‖ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = r),
            ‖∏ i ∈ active, aZ.aP χ.primitiveCharacter (Finset.Ioc (M i) (2 * M i)) (a i)
              (((2 * Real.pi * (-(k : ℝ) / 12) : ℝ) : ℂ) * Complex.I)‖) ≤
        C * (N : ℝ) ^ (928 * δ) * Aprod * ((N : ℝ) / Real.sqrt B) := by
  obtain ⟨Cres, hCres, hRES⟩ := residue_class_sum_bound δ hδ hδ4
  obtain ⟨Cφ, hCφ, hφ⟩ := KumchevPart5.totient_ge_rpow δ hδ
  obtain ⟨Clog, hClog, hlog⟩ := KumchevPart5.log_two_mul_le_rpow (δ / 3) (by positivity)
  set Cpow28 : ℝ := (2 : ℝ) ^ (28 * (185 * δ))
  set C2 : ℝ := 4 * Clog * (100000 : ℝ) ^ (δ / 3) * (Cres * Cpow28 / Cφ) * (6 * 2 ^ 11 + 6 * 2 ^ 11)
  refine ⟨C2, by positivity, ?_⟩
  intro κ _ active hact10 M a A hM hA ha X N q r β c hX hXN hq hr hβ P hXP hP_le hP_small B hB_hi hc2 Kcut H0 Aprod
  have hP2 : 2 ≤ P := by omega
  have hr_dvd : r ∣ q := Nat.dvd_of_mem_divisors hr
  have hr_pos_nat : 1 ≤ r := Nat.pos_of_dvd_of_pos hr_dvd hq
  have hr_le_q : r ≤ q := Nat.le_of_dvd hq hr_dvd
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos_nat
  have hq_le_N : (q : ℝ) ≤ (N : ℝ) := by
    calc (q : ℝ) ≤ B := le_max_left _ _
      _ ≤ (N : ℝ) ^ (9 / 20 : ℝ) := hB_hi
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have hr_le_N : (r : ℝ) ≤ (N : ℝ) := (by exact_mod_cast hr_le_q : (r : ℝ) ≤ (q : ℝ)).trans hq_le_N
  have hP_le_r : (P : ℝ) ≤ 2 ^ 11 * (X : ℝ) := by exact_mod_cast hP_le
  have hP_le_N : (P : ℝ) ≤ 2 ^ 11 * (N : ℝ) := hP_le_r.trans (by gcongr)
  have hP11 : (P : ℝ) ^ (11 / 20 : ℝ) ≤ 2 ^ 11 * (X : ℝ) ^ (11 / 20 : ℝ) := by
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg P) hP_le_r (by norm_num : (0 : ℝ) ≤ 11 / 20)
    rw [Real.mul_rpow (by norm_num) hX_pos.le] at h1
    have h2 : ((2 : ℝ) ^ (11 : ℕ)) ^ (11 / 20 : ℝ) ≤ (2 : ℝ) ^ (11 : ℕ) := by
      calc ((2 : ℝ) ^ (11 : ℕ)) ^ (11 / 20 : ℝ) ≤ ((2 : ℝ) ^ (11 : ℕ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = (2 : ℝ) ^ (11 : ℕ) := Real.rpow_one _
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hAprod0 : 0 ≤ Aprod := Finset.prod_nonneg fun i hi => hA i hi
  set BX : ℝ := max (q : ℝ) ((q : ℝ) * (X : ℝ) * |β|)
  have hBX_pos : 0 < BX := lt_of_lt_of_le hq_pos (le_max_left _ _)
  have hB_pos : 0 < B := lt_of_lt_of_le hq_pos (le_max_left _ _)
  have hscale1 : (X : ℝ) / Real.sqrt BX ≤ (N : ℝ) / Real.sqrt B := scale_ratio_le (by omega) hXN hq
  have hscale2 : Real.sqrt BX * (X : ℝ) ^ (11 / 20 : ℝ) ≤ (N : ℝ) / Real.sqrt B :=
    scale_cross_le (by omega) hXN hq hB_hi
  have hφ_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hinv_φ : 1 / (q.totient : ℝ) ≤ (1 / Cφ) * (N : ℝ) ^ δ / (q : ℝ) := by
    have h1 := hφ q hq
    have hq_split : (q : ℝ) ^ (1 - δ) = (q : ℝ) / (q : ℝ) ^ δ := by
      rw [Real.rpow_sub hq_pos, Real.rpow_one]
    rw [hq_split] at h1
    have h2 : (Cφ * (q : ℝ)) / (N : ℝ) ^ δ ≤ (q.totient : ℝ) := by
      calc (Cφ * (q : ℝ)) / (N : ℝ) ^ δ
          ≤ (Cφ * (q : ℝ)) / (q : ℝ) ^ δ :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (Real.rpow_le_rpow hq_pos.le hq_le_N hδ.le)
        _ = Cφ * ((q : ℝ) / (q : ℝ) ^ δ) := by ring
        _ ≤ (q.totient : ℝ) := h1
    rw [one_div_le hφ_pos (by positivity)]
    have heq : 1 / ((1 / Cφ) * (N : ℝ) ^ δ / (q : ℝ)) = (Cφ * (q : ℝ)) / (N : ℝ) ^ δ := by
      field_simp [hCφ.ne', hq_pos.ne', (Real.rpow_pos_of_pos hN_pos δ).ne']
    rwa [heq]
  have hsqrt_r_div_φ : Real.sqrt (r : ℝ) / (q.totient : ℝ) ≤ (1 / Cφ) * (N : ℝ) ^ δ / Real.sqrt (q : ℝ) := by
    calc Real.sqrt (r : ℝ) / (q.totient : ℝ)
        = Real.sqrt (r : ℝ) * (1 / (q.totient : ℝ)) := by ring
      _ ≤ Real.sqrt (q : ℝ) * ((1 / Cφ) * (N : ℝ) ^ δ / (q : ℝ)) :=
          mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast hr_le_q)) hinv_φ (by positivity) (by positivity)
      _ = (1 / Cφ) * (N : ℝ) ^ δ / Real.sqrt (q : ℝ) := by
          have hsq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) := Real.mul_self_sqrt hq_pos.le
          have hsqne : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
          field_simp [hCφ.ne', hq_pos.ne', hsqne]
          nlinarith [hsq]
  have hqXβ_lb : BX ≤ (q : ℝ) * (1 + (X : ℝ) * |β|) := by
    dsimp [BX]; rw [mul_add, mul_one]
    exact max_le (by linarith [show 0 ≤ (q : ℝ) * ((X : ℝ) * |β|) by positivity]) (by linarith [hq_pos])
  have hXβ0 : 0 ≤ (X : ℝ) * |β| := mul_nonneg hX_pos.le (abs_nonneg β)
  have h1Xβ_pos : 0 < 1 + (X : ℝ) * |β| := by linarith only [hXβ0]
  have hH0_ge : 96 * ((X : ℝ) * |β| + 1) ≤ (H0 : ℝ) := Nat.le_ceil _
  have hH0_ge96 : 96 ≤ H0 := by
    have : (96 : ℝ) ≤ (H0 : ℝ) := by linarith only [hH0_ge, hXβ0]
    exact_mod_cast this
  set K2 := (Finset.Icc (-(Kcut : ℤ)) (Kcut : ℤ)).filter (fun k : ℤ => ¬ k.natAbs ≤ H0)
  set Sr : Finset (DirichletCharacter ℂ q) :=
    (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = r)
  let Fk (k : ℤ) : ℝ := ∑ χ ∈ Sr,
    ‖∏ i ∈ active, aZ.aP χ.primitiveCharacter (Finset.Ioc (M i) (2 * M i)) (a i)
      (((2 * Real.pi * (-(k : ℝ) / 12) : ℝ) : ℂ) * Complex.I)‖
  have hFk_nn : ∀ k, 0 ≤ Fk k := fun k => Finset.sum_nonneg fun _ _ => norm_nonneg _
  set Mband : ℕ := Nat.log 2 Kcut + 2
  let band (m : ℕ) : Finset ℤ :=
    K2.filter (fun k => H0 * 2 ^ m < k.natAbs ∧ k.natAbs ≤ H0 * 2 ^ (m + 1))
  have hK2_cover : K2 ⊆ (Finset.range Mband).biUnion band := by
    intro k hk
    have hk_in := (Finset.mem_filter.mp hk).1
    have hk_gt : H0 < k.natAbs := by have := (Finset.mem_filter.mp hk).2; omega
    have hk_le : k.natAbs ≤ Kcut := by have h1 := Finset.mem_Icc.mp hk_in; omega
    set q0 := (k.natAbs - 1) / H0
    have hq0_ge1 : 1 ≤ q0 := Nat.div_pos (by omega) (by omega)
    have hq0_le : q0 ≤ Kcut := (Nat.div_le_self _ _).trans (by omega)
    set m := Nat.log 2 q0
    have hm_lt : m < Mband := by have := Nat.log_mono_right (b := 2) hq0_le; dsimp [m, Mband]; omega
    refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm_lt, Finset.mem_filter.mpr ⟨hk, ?_, ?_⟩⟩
    · have h1 : 2 ^ m ≤ q0 := Nat.pow_log_le_self 2 (by omega)
      have h2 : H0 * q0 ≤ k.natAbs - 1 := Nat.mul_div_le (k.natAbs - 1) H0
      have h3 : H0 * 2 ^ m ≤ H0 * q0 := Nat.mul_le_mul_left H0 h1
      omega
    · have h1 : q0 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) q0
      have h2 : k.natAbs - 1 < H0 * (q0 + 1) := Nat.lt_mul_div_succ (k.natAbs - 1) (by omega)
      have h3 : H0 * (q0 + 1) ≤ H0 * 2 ^ (m + 1) := Nat.mul_le_mul_left H0 (by omega)
      omega
  have hband_disj : Set.PairwiseDisjoint (Finset.range Mband : Set ℕ) band := by
    intro m1 _ m2 _ hne
    change Disjoint (band m1) (band m2)
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 := (Finset.mem_filter.mp hk1).2
    have h2 := (Finset.mem_filter.mp hk2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp : 2 ^ (m1 + 1) ≤ 2 ^ m2 := Nat.pow_le_pow_right (by decide) hlt
      have := Nat.mul_le_mul_left H0 hp; omega
    · have hp : 2 ^ (m2 + 1) ≤ 2 ^ m1 := Nat.pow_le_pow_right (by decide) hgt
      have := Nat.mul_le_mul_left H0 hp; omega
  have hband_bound : ∀ m ∈ Finset.range Mband,
      (Real.sqrt (r : ℝ) / (q.totient : ℝ)) * (∑ k ∈ band m, ‖c k‖ * Fk k) ≤
        (Cres * Cpow28 / Cφ) * (6 * 2 ^ 11 + 6 * 2 ^ 11) * (N : ℝ) ^ (926 * δ) *
          Aprod * ((N : ℝ) / Real.sqrt B) := by
    intro m _
    by_cases hne : (band m).Nonempty
    · obtain ⟨k0, hk0⟩ := hne
      have hk0_in := (Finset.mem_filter.mp (Finset.mem_filter.mp hk0).1).1
      have hk0_le : k0.natAbs ≤ Kcut := by have := Finset.mem_Icc.mp hk0_in; omega
      have hHm_le_nat : H0 * 2 ^ m ≤ Kcut := by have := (Finset.mem_filter.mp hk0).2.1; omega
      set Hm : ℝ := ((H0 * 2 ^ m : ℕ) : ℝ)
      have hHm_ge96 : 96 * ((X : ℝ) * |β| + 1) ≤ Hm := by
        dsimp [Hm]; push_cast
        have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        have hH0_nn : (0 : ℝ) ≤ (H0 : ℝ) := Nat.cast_nonneg H0
        nlinarith only [hH0_ge, h2m, hH0_nn]
      have hHm_ge_sq : Real.sqrt (1 + (X : ℝ) * |β|) ≤ Hm := by
        have h1 : Real.sqrt (1 + (X : ℝ) * |β|) ≤ 1 + (X : ℝ) * |β| := by
          have hge1 : (1 : ℝ) ≤ 1 + (X : ℝ) * |β| := by linarith only [hXβ0]
          have hsq : 1 + (X : ℝ) * |β| ≤ (1 + (X : ℝ) * |β|) ^ 2 := by nlinarith only [hge1]
          exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by linarith only [hge1]))
        linarith only [h1, hHm_ge96, hXβ0]
      have hHm_pos : 0 < Hm := by linarith only [hHm_ge96, hXβ0]
      have hHm_le_Kcut : Hm ≤ (Kcut : ℝ) := by dsimp [Hm]; exact_mod_cast hHm_le_nat
      set Tm : ℝ := Hm / 6 + 1
      have hTm : 1 ≤ Tm := by dsimp [Tm]; linarith only [hHm_pos]
      have hKTm : ∀ k ∈ band m, |(k : ℝ)| / 12 ≤ Tm := by
        intro k hk
        have hle := (Finset.mem_filter.mp hk).2.2
        have habs : |(k : ℝ)| = (k.natAbs : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        rw [habs]
        have hle_r : (k.natAbs : ℝ) ≤ 2 * Hm := by
          dsimp [Hm]; have : H0 * 2 ^ (m + 1) = 2 * (H0 * 2 ^ m) := by rw [pow_succ]; ring
          rw [this] at hle; exact_mod_cast hle
        dsimp [Tm]; linarith only [hle_r]
      set Dm : ℝ := (r : ℝ) * (Tm + 1)
      have hDm_le : Dm ≤ (r : ℝ) * Hm := by
        dsimp [Dm, Tm]
        have h1 : Hm / 6 + 1 + 1 ≤ Hm := by linarith only [hHm_ge96, hXβ0]
        exact mul_le_mul_of_nonneg_left h1 hr_pos.le
      have hDm_le_N4 : Dm ≤ 100000 * (N : ℝ) ^ 4 := by
        have hK_le : (Kcut : ℝ) ≤ 100000 * (N : ℝ) ^ 3 := by
          dsimp [Kcut]; push_cast
          have hXN_r : (X : ℝ) ≤ (N : ℝ) := by exact_mod_cast hXN
          gcongr
        calc Dm ≤ (r : ℝ) * Hm := hDm_le
          _ ≤ (N : ℝ) * (100000 * (N : ℝ) ^ 3) :=
              mul_le_mul hr_le_N (hHm_le_Kcut.trans hK_le) hHm_pos.le hN_pos.le
          _ = 100000 * (N : ℝ) ^ 4 := by ring
      have hPDm : ((P : ℝ) * Dm) ^ (185 * δ) ≤ Cpow28 * (N : ℝ) ^ (925 * δ) := by
        have hPD : (P : ℝ) * Dm ≤ (2 : ℝ) ^ (28 : ℕ) * (N : ℝ) ^ (5 : ℕ) := by
          calc (P : ℝ) * Dm ≤ (2 ^ 11 * (N : ℝ)) * (100000 * (N : ℝ) ^ 4) :=
                mul_le_mul hP_le_N hDm_le_N4 (by dsimp [Dm]; positivity) (by positivity)
            _ = (2 ^ 11 * 100000) * (N : ℝ) ^ 5 := by ring
            _ ≤ (2 : ℝ) ^ (28 : ℕ) * (N : ℝ) ^ (5 : ℕ) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity); norm_num
        calc ((P : ℝ) * Dm) ^ (185 * δ)
            ≤ ((2 : ℝ) ^ (28 : ℕ) * (N : ℝ) ^ (5 : ℕ)) ^ (185 * δ) :=
              Real.rpow_le_rpow (by dsimp [Dm]; positivity) hPD (by positivity)
          _ = ((2 : ℝ) ^ (28 : ℕ)) ^ (185 * δ) * ((N : ℝ) ^ (5 : ℕ)) ^ (185 * δ) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ = Cpow28 * (N : ℝ) ^ (925 * δ) := by
              dsimp [Cpow28]
              rw [← Real.rpow_natCast (2 : ℝ) 28, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast (N : ℝ) 5, ← Real.rpow_mul hN_pos.le]
              push_cast; ring_nf
      have hsum_c : ∑ k ∈ band m, ‖c k‖ * Fk k ≤ (6 / Hm) * ∑ k ∈ band m, Fk k := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro k hk
        have hgt := (Finset.mem_filter.mp hk).2.1
        have habs : |(k : ℝ)| = (k.natAbs : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        have hHm_le_k : Hm ≤ |(k : ℝ)| := by rw [habs]; dsimp [Hm]; exact_mod_cast hgt.le
        have hck : ‖c k‖ ≤ 6 / Hm :=
          (hc2 k (hHm_ge96.trans hHm_le_k)).trans (div_le_div_of_nonneg_left (by norm_num) hHm_pos hHm_le_k)
        exact mul_le_mul_of_nonneg_right hck (hFk_nn k)
      have hresm := hRES active hact10 M a A hM hA ha hP2 hP_small q r hq hr (band m) Tm hTm hKTm
      have hterm1 : (Real.sqrt (r : ℝ) / (q.totient : ℝ)) * (6 / Hm) * (P : ℝ) ≤
          ((6 * 2 ^ 11) / Cφ) * (N : ℝ) ^ δ * ((N : ℝ) / Real.sqrt B) := by
        have h6 : 6 / Hm ≤ 6 / Real.sqrt (1 + (X : ℝ) * |β|) :=
          div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr h1Xβ_pos) hHm_ge_sq
        have hsq_mul : Real.sqrt (q : ℝ) * Real.sqrt (1 + (X : ℝ) * |β|) =
            Real.sqrt ((q : ℝ) * (1 + (X : ℝ) * |β|)) := (Real.sqrt_mul hq_pos.le _).symm
        calc (Real.sqrt (r : ℝ) / (q.totient : ℝ)) * (6 / Hm) * (P : ℝ)
            ≤ ((1 / Cφ) * (N : ℝ) ^ δ / Real.sqrt (q : ℝ)) * (6 / Real.sqrt (1 + (X : ℝ) * |β|)) *
                (2 ^ 11 * (X : ℝ)) := by gcongr
          _ = ((6 * 2 ^ 11) / Cφ) * (N : ℝ) ^ δ * ((X : ℝ) / Real.sqrt ((q : ℝ) * (1 + (X : ℝ) * |β|))) := by
              rw [← hsq_mul]; ring
          _ ≤ ((6 * 2 ^ 11) / Cφ) * (N : ℝ) ^ δ * ((X : ℝ) / Real.sqrt BX) := by gcongr
          _ ≤ ((6 * 2 ^ 11) / Cφ) * (N : ℝ) ^ δ * ((N : ℝ) / Real.sqrt B) := by gcongr
      have hterm2 : (Real.sqrt (r : ℝ) / (q.totient : ℝ)) * (6 / Hm) * (Dm * (P : ℝ) ^ (11 / 20 : ℝ)) ≤
          ((6 * 2 ^ 11) / Cφ) * (N : ℝ) ^ δ * ((N : ℝ) / Real.sqrt B) := by
        have hr_le_qr : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hr_le_q
        have hsq_q : (q : ℝ) / Real.sqrt (q : ℝ) = Real.sqrt (q : ℝ) := by
          rw [div_eq_iff (Real.sqrt_pos.mpr hq_pos).ne', Real.mul_self_sqrt hq_pos.le]
        have hsq_qBX : Real.sqrt (q : ℝ) ≤ Real.sqrt BX := Real.sqrt_le_sqrt (le_max_left _ _)
        calc (Real.sqrt (r : ℝ) / (q.totient : ℝ)) * (6 / Hm) * (Dm * (P : ℝ) ^ (11 / 20 : ℝ))
            ≤ ((1 / Cφ) * (N : ℝ) ^ δ / Real.sqrt (q : ℝ)) * (6 / Hm) *
                (((q : ℝ) * Hm) * (2 ^ 11 * (X : ℝ) ^ (11 / 20 : ℝ))) := by
              have hDmq : Dm ≤ (q : ℝ) * Hm := hDm_le.trans (by gcongr)
              gcongr
          _ = ((6 * 2 ^ 11) / Cφ) * (N : ℝ) ^ δ * ((q : ℝ) / Real.sqrt (q : ℝ)) *
                (X : ℝ) ^ (11 / 20 : ℝ) := by field_simp [hHm_pos.ne', hCφ.ne', (Real.sqrt_pos.mpr hq_pos).ne']
          _ = ((6 * 2 ^ 11) / Cφ) * (N : ℝ) ^ δ * (Real.sqrt (q : ℝ) * (X : ℝ) ^ (11 / 20 : ℝ)) := by
              rw [hsq_q]; ring
          _ ≤ ((6 * 2 ^ 11) / Cφ) * (N : ℝ) ^ δ * (Real.sqrt BX * (X : ℝ) ^ (11 / 20 : ℝ)) := by gcongr
          _ ≤ ((6 * 2 ^ 11) / Cφ) * (N : ℝ) ^ δ * ((N : ℝ) / Real.sqrt B) := by gcongr
      have hN926 : (N : ℝ) ^ (925 * δ) * (N : ℝ) ^ δ = (N : ℝ) ^ (926 * δ) := by
        rw [← Real.rpow_add hN_pos]; ring_nf
      calc (Real.sqrt (r : ℝ) / (q.totient : ℝ)) * (∑ k ∈ band m, ‖c k‖ * Fk k)
          ≤ (Real.sqrt (r : ℝ) / (q.totient : ℝ)) *
              ((6 / Hm) * (Cres * (Cpow28 * (N : ℝ) ^ (925 * δ)) * Aprod *
                ((P : ℝ) + Dm * (P : ℝ) ^ (11 / 20 : ℝ)))) := by
            have h1 := hsum_c.trans (mul_le_mul_of_nonneg_left hresm (by positivity))
            have h2 : (6 / Hm) * (Cres * ((P : ℝ) * Dm) ^ (185 * δ) * Aprod * ((P : ℝ) + Dm * (P : ℝ) ^ (11 / 20 : ℝ))) ≤
                (6 / Hm) * (Cres * (Cpow28 * (N : ℝ) ^ (925 * δ)) * Aprod * ((P : ℝ) + Dm * (P : ℝ) ^ (11 / 20 : ℝ))) := by gcongr
            exact mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
        _ = Cres * Cpow28 * (N : ℝ) ^ (925 * δ) * Aprod *
              ((Real.sqrt (r : ℝ) / (q.totient : ℝ)) * (6 / Hm) * (P : ℝ) +
               (Real.sqrt (r : ℝ) / (q.totient : ℝ)) * (6 / Hm) * (Dm * (P : ℝ) ^ (11 / 20 : ℝ))) := by ring
        _ ≤ Cres * Cpow28 * (N : ℝ) ^ (925 * δ) * Aprod *
              (((6 * 2 ^ 11) / Cφ) * (N : ℝ) ^ δ * ((N : ℝ) / Real.sqrt B) +
               ((6 * 2 ^ 11) / Cφ) * (N : ℝ) ^ δ * ((N : ℝ) / Real.sqrt B)) := by gcongr
        _ = (Cres * Cpow28 / Cφ) * (6 * 2 ^ 11 + 6 * 2 ^ 11) *
              ((N : ℝ) ^ (925 * δ) * (N : ℝ) ^ δ) * Aprod * ((N : ℝ) / Real.sqrt B) := by ring
        _ = (Cres * Cpow28 / Cφ) * (6 * 2 ^ 11 + 6 * 2 ^ 11) * (N : ℝ) ^ (926 * δ) *
              Aprod * ((N : ℝ) / Real.sqrt B) := by rw [hN926]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, mul_zero]; positivity
  have hKcut_ge1 : 1 ≤ Kcut := by
    dsimp [Kcut]; have : 1 ≤ X ^ 3 := Nat.one_le_pow 3 X (by omega); omega
  have hMband_le : (Mband : ℝ) ≤ 4 * Clog * (100000 : ℝ) ^ (δ / 3) * (N : ℝ) ^ δ := by
    have hlog2_lt : Nat.log 2 Kcut < 2 * (Nat.log 3 (2 * Kcut) + 1) := by
      apply Nat.log_lt_of_lt_pow (by omega)
      have h1 : 2 * Kcut < 3 ^ (Nat.log 3 (2 * Kcut) + 1) :=
        Nat.lt_pow_succ_log_self (by decide) (2 * Kcut)
      have h2 : 3 ^ (Nat.log 3 (2 * Kcut) + 1) ≤ 4 ^ (Nat.log 3 (2 * Kcut) + 1) :=
        Nat.pow_le_pow_left (by decide) _
      have h3 : 4 ^ (Nat.log 3 (2 * Kcut) + 1) = 2 ^ (2 * (Nat.log 3 (2 * Kcut) + 1)) := by
        rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
      omega
    have hnat : Mband ≤ 4 * (Nat.log 3 (2 * Kcut) + 1) := by dsimp [Mband]; omega
    have h1 : (Mband : ℝ) ≤ 4 * ((Nat.log 3 (2 * Kcut) : ℝ) + 1) := by exact_mod_cast hnat
    have h2 := hlog Kcut hKcut_ge1
    have hK_pow : (Kcut : ℝ) ^ (δ / 3) ≤ (100000 : ℝ) ^ (δ / 3) * (N : ℝ) ^ δ := by
      have hK_le : (Kcut : ℝ) ≤ 100000 * (N : ℝ) ^ (3 : ℕ) := by
        dsimp [Kcut]; push_cast; have : (X : ℝ) ≤ (N : ℝ) := by exact_mod_cast hXN
        gcongr
      calc (Kcut : ℝ) ^ (δ / 3) ≤ (100000 * (N : ℝ) ^ (3 : ℕ)) ^ (δ / 3) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hK_le (by positivity)
        _ = (100000 : ℝ) ^ (δ / 3) * ((N : ℝ) ^ (3 : ℕ)) ^ (δ / 3) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ = (100000 : ℝ) ^ (δ / 3) * (N : ℝ) ^ δ := by
            rw [← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_mul hN_pos.le]; push_cast; ring_nf
    calc (Mband : ℝ) ≤ 4 * (Clog * (Kcut : ℝ) ^ (δ / 3)) := h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
      _ ≤ 4 * (Clog * ((100000 : ℝ) ^ (δ / 3) * (N : ℝ) ^ δ)) := by gcongr
      _ = 4 * Clog * (100000 : ℝ) ^ (δ / 3) * (N : ℝ) ^ δ := by ring
  have hN927 : (N : ℝ) ^ δ * (N : ℝ) ^ (926 * δ) ≤ (N : ℝ) ^ (928 * δ) := by
    rw [← Real.rpow_add hN_pos, show δ + 926 * δ = 927 * δ by ring]
    exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
  calc (Real.sqrt (r : ℝ) / (q.totient : ℝ)) * (∑ k ∈ K2, ‖c k‖ * Fk k)
      ≤ (Real.sqrt (r : ℝ) / (q.totient : ℝ)) *
          (∑ k ∈ (Finset.range Mband).biUnion band, ‖c k‖ * Fk k) := by
        gcongr
    _ = ∑ m ∈ Finset.range Mband,
          (Real.sqrt (r : ℝ) / (q.totient : ℝ)) * (∑ k ∈ band m, ‖c k‖ * Fk k) := by
        rw [Finset.sum_biUnion hband_disj, Finset.mul_sum]
    _ ≤ ∑ _m ∈ Finset.range Mband,
          ((Cres * Cpow28 / Cφ) * (6 * 2 ^ 11 + 6 * 2 ^ 11) * (N : ℝ) ^ (926 * δ) *
            Aprod * ((N : ℝ) / Real.sqrt B)) := Finset.sum_le_sum hband_bound
    _ = (Mband : ℝ) * ((Cres * Cpow28 / Cφ) * (6 * 2 ^ 11 + 6 * 2 ^ 11) * (N : ℝ) ^ (926 * δ) *
          Aprod * ((N : ℝ) / Real.sqrt B)) := by simp
    _ ≤ (4 * Clog * (100000 : ℝ) ^ (δ / 3) * (N : ℝ) ^ δ) *
          ((Cres * Cpow28 / Cφ) * (6 * 2 ^ 11 + 6 * 2 ^ 11) * (N : ℝ) ^ (926 * δ) *
            Aprod * ((N : ℝ) / Real.sqrt B)) :=
        mul_le_mul_of_nonneg_right hMband_le (by positivity)
    _ = C2 * ((N : ℝ) ^ δ * (N : ℝ) ^ (926 * δ)) * Aprod * ((N : ℝ) / Real.sqrt B) := by dsimp [C2]; ring
    _ ≤ C2 * (N : ℝ) ^ (928 * δ) * Aprod * ((N : ℝ) / Real.sqrt B) := by gcongr

/-- Per-conductor Fourier sum bound combining Region 1 (`|k| ≤ H0`) and Region 2 (`H0 < |k| ≤ Kcut`). -/
private lemma box_non_typeI_conductor_bound (δ : ℝ) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {κ : Type*} [DecidableEq κ] (active : Finset κ), active.card ≤ 10 →
      ∀ (M : κ → ℕ) (a : κ → ℕ → ℂ) (A : κ → ℝ),
      (∀ i ∈ active, 1 ≤ M i) → (∀ i ∈ active, 0 ≤ A i) →
      (∀ i ∈ active, ∀ n ∈ Finset.Ioc (M i) (2 * M i), ‖a i n‖ ≤ A i) →
      ∀ (X N q r : ℕ) (β : ℝ) (c : ℤ → ℂ),
      16 ≤ X → X ≤ N → 1 ≤ q → r ∈ q.divisors → |β| ≤ 1 →
      let P : ℕ := ∏ i ∈ active, (2 * M i)
      X < P → P ≤ 2 ^ 11 * X →
      (∀ i ∈ active, ((2 * M i : ℕ) : ℝ) ≤ (P : ℝ) ^ (9 / 40 : ℝ)) →
      let B : ℝ := max (q : ℝ) ((q : ℝ) * (N : ℝ) * |β|)
      B ≤ (N : ℝ) ^ (9 / 20 : ℝ) →
      (∀ k : ℤ, ‖c k‖ ≤ 3 / Real.sqrt (1 + (X : ℝ) * |β|)) →
      (∀ k : ℤ, 96 * ((X : ℝ) * |β| + 1) ≤ |(k : ℝ)| → ‖c k‖ ≤ 6 / |(k : ℝ)|) →
      let Kcut : ℕ := 100000 * X ^ 3
      let Aprod : ℝ := ∏ i ∈ active, A i
      (Real.sqrt (r : ℝ) / (q.totient : ℝ)) *
        (∑ k ∈ Finset.Icc (-(Kcut : ℤ)) (Kcut : ℤ), ‖c k‖ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = r),
            ‖∏ i ∈ active, aZ.aP χ.primitiveCharacter (Finset.Ioc (M i) (2 * M i)) (a i)
              (((2 * Real.pi * (-(k : ℝ) / 12) : ℝ) : ℂ) * Complex.I)‖) ≤
        C * (N : ℝ) ^ (928 * δ) * Aprod * ((N : ℝ) / Real.sqrt B) := by
  obtain ⟨C1, hC1, hR1⟩ := box_non_typeI_conductor_reg1 δ hδ hδ4
  obtain ⟨C2, hC2, hR2⟩ := box_non_typeI_conductor_reg2 δ hδ hδ4
  refine ⟨C1 + C2, by positivity, ?_⟩
  intro κ _ active hact10 M a A hM hA ha X N q r β c hX hXN hq hr hβ P hXP hP_le hP_small B hB_hi hc1 hc2 Kcut Aprod
  set H0 : ℕ := Nat.ceil (96 * ((X : ℝ) * |β| + 1))
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (-(Kcut : ℤ)) (Kcut : ℤ)) (fun k : ℤ => k.natAbs ≤ H0),
    mul_add]
  have h1 := hR1 active hact10 M a A hM hA ha X N q r β c hX hXN hq hr hβ hXP hP_le hP_small hB_hi hc1
  have h2 := hR2 active hact10 M a A hM hA ha X N q r β c hX hXN hq hr hβ hXP hP_le hP_small hB_hi hc2
  have hsum := add_le_add h1 h2
  linarith

/-- Character expansion of the Fourier-decoupled multi-factor sum over `Vbox`. -/
private lemma box_main_char_expand {κ : Type*} [DecidableEq κ] (active : Finset κ)
    (M : κ → ℕ) (a : κ → ℕ → ℂ) (Kcut q : ℕ) [NeZero q] (a_num : ℤ) (c : ℤ → ℂ)
    (hcop : a_num.natAbs.Coprime q)
    (ha_cop : ∀ i ∈ active, ∀ n ∈ Finset.Ioc (M i) (2 * M i), ¬ n.Coprime q → a i n = 0) :
    let Vbox := Fintype.piFinset (fun i : active => Finset.Ioc (M i.val) (2 * M i.val))
    let nv (v : active → ℕ) : ℕ := ∏ i : active, v i
    let mainTerm (v : active → ℕ) : ℂ :=
      ∑ k ∈ Finset.Icc (-(Kcut : ℤ)) (Kcut : ℤ),
        c k * ((nv v : ℂ) ^ (-(((2 * Real.pi * (-(k : ℝ) / 12) : ℝ) : ℂ) * Complex.I)))
    (∑ v ∈ Vbox, (∏ i : active, a i.val (v i)) *
      KumchevPart2.eChar ((nv v : ℝ) * ((a_num : ℝ) / (q : ℝ))) * mainTerm v) =
    (1 / (q.totient : ℂ)) *
      ∑ χ : DirichletCharacter ℂ q,
        (gaussSum χ⁻¹ ZMod.stdAddChar * χ (a_num : ZMod q)) *
          ∑ k ∈ Finset.Icc (-(Kcut : ℤ)) (Kcut : ℤ), c k *
            (∏ i ∈ active, aZ.aP χ.primitiveCharacter (Finset.Ioc (M i) (2 * M i)) (a i)
              (((2 * Real.pi * (-(k : ℝ) / 12) : ℝ) : ℂ) * Complex.I)) := by
  intro Vbox nv mainTerm
  have h1 : (∑ v ∈ Vbox, (∏ i : active, a i.val (v i)) *
        KumchevPart2.eChar ((nv v : ℝ) * ((a_num : ℝ) / (q : ℝ))) * mainTerm v) =
      ∑ k ∈ Finset.Icc (-(Kcut : ℤ)) (Kcut : ℤ), c k *
        ∑ v ∈ Vbox, (∏ i : active, a i.val (v i)) *
          KumchevPart2.eChar ((nv v : ℝ) * ((a_num : ℝ) / (q : ℝ))) *
          ((nv v : ℂ) ^ (-(((2 * Real.pi * (-(k : ℝ) / 12) : ℝ) : ℂ) * Complex.I))) := by
    dsimp only [mainTerm]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro v _; ring
  rw [h1]
  have hinner : ∀ k ∈ Finset.Icc (-(Kcut : ℤ)) (Kcut : ℤ),
      (∑ v ∈ Vbox, (∏ i : active, a i.val (v i)) *
        KumchevPart2.eChar ((nv v : ℝ) * ((a_num : ℝ) / (q : ℝ))) *
        ((nv v : ℂ) ^ (-(((2 * Real.pi * (-(k : ℝ) / 12) : ℝ) : ℂ) * Complex.I)))) =
      (1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q,
        (gaussSum χ⁻¹ ZMod.stdAddChar * χ (a_num : ZMod q)) *
          (∏ i ∈ active, aZ.aP χ.primitiveCharacter (Finset.Ioc (M i) (2 * M i)) (a i)
            (((2 * Real.pi * (-(k : ℝ) / 12) : ℝ) : ℂ) * Complex.I)) := by
    intro k _
    set sk : ℂ := ((2 * Real.pi * (-(k : ℝ) / 12) : ℝ) : ℂ) * Complex.I
    have hv_eq : ∀ v ∈ Vbox,
        (∏ i : active, a i.val (v i)) * KumchevPart2.eChar ((nv v : ℝ) * ((a_num : ℝ) / (q : ℝ))) *
          ((nv v : ℂ) ^ (-sk)) =
        (1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q,
          (gaussSum χ⁻¹ ZMod.stdAddChar * χ (a_num : ZMod q)) *
            ((∏ i : active, a i.val (v i)) * χ.primitiveCharacter ((nv v : ℕ) : ZMod χ.conductor) *
              ((nv v : ℂ) ^ (-sk))) := by
      intro v hv
      have hv' := Fintype.mem_piFinset.mp hv
      by_cases hvcop : (nv v).Coprime q
      · have he : KumchevPart2.eChar ((nv v : ℝ) * ((a_num : ℝ) / (q : ℝ))) =
            KumchevPart5.eChar (((a_num * (nv v : ℤ) : ℤ) : ℝ) / (q : ℝ)) := by
          unfold KumchevPart2.eChar KumchevPart5.eChar; congr 2; push_cast; ring
        rw [he, KumchevPart5.eChar_div_eq_char_sum a_num (nv v) hcop hvcop]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro χ _
        rw [KumchevPart5.char_eval_eq_primitive χ hvcop]
        ring
      · have hzero : (∏ i : active, a i.val (v i)) = 0 := by
          have hex : ∃ i : active, ¬ (v i).Coprime q := by
            by_contra hall; push_neg at hall
            exact hvcop (Nat.Coprime.prod_left fun i _ => hall i)
          obtain ⟨i0, hi0⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ i0) (ha_cop i0.val i0.prop (v i0) (hv' i0) hi0)
        rw [hzero]; simp
    rw [Finset.sum_congr rfl hv_eq, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl; intro χ _
    rw [← Finset.mul_sum, prod_aP_eq_piFinset_sum]
  have hinner' : ∀ k ∈ Finset.Icc (-(Kcut : ℤ)) (Kcut : ℤ),
      c k * (∑ v ∈ Vbox, (∏ i : active, a i.val (v i)) *
        KumchevPart2.eChar ((nv v : ℝ) * ((a_num : ℝ) / (q : ℝ))) *
        ((nv v : ℂ) ^ (-(((2 * Real.pi * (-(k : ℝ) / 12) : ℝ) : ℂ) * Complex.I)))) =
      c k * ((1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q,
        (gaussSum χ⁻¹ ZMod.stdAddChar * χ (a_num : ZMod q)) *
          (∏ i ∈ active, aZ.aP χ.primitiveCharacter (Finset.Ioc (M i) (2 * M i)) (a i)
            (((2 * Real.pi * (-(k : ℝ) / 12) : ℝ) : ℂ) * Complex.I))) :=
    fun k hk => congrArg (c k * ·) (hinner k hk)
  rw [Finset.sum_congr rfl hinner']
  simp_rw [← mul_assoc, mul_comm (c _) (1 / (q.totient : ℂ)), mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro χ _
  apply Finset.sum_congr rfl; intro k _; ring

/-- Master Non-Type-I Box Bound: decouples a dyadic multi-factor box intersected with `Ioc X X'`
    using Fourier decoupling (Part 4), Dirichlet character expansion + Huxley-Holder / Type II (Part 5),
    and the combinatorial partition (Part 3). -/
theorem box_non_typeI_bound (δ : ℝ) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {κ : Type*} [DecidableEq κ] (active : Finset κ), active.card ≤ 10 →
      ∀ (M : κ → ℕ) (a : κ → ℕ → ℂ) (A : κ → ℝ),
      (∀ i ∈ active, 1 ≤ M i) → (∀ i ∈ active, 0 ≤ A i) →
      (∀ i ∈ active, ∀ n ∈ Finset.Ioc (M i) (2 * M i), ‖a i n‖ ≤ A i) →
      ∀ (X X' N q : ℕ) (a_num : ℤ) (β : ℝ),
      16 ≤ X → X < X' → X' ≤ 2 * X → X' ≤ N →
      1 ≤ q → a_num.natAbs.Coprime q → |β| ≤ 1 →
      (∀ i ∈ active, ∀ n ∈ Finset.Ioc (M i) (2 * M i), ¬ n.Coprime q → a i n = 0) →
      let Lprod : ℕ := ∏ i ∈ active, M i
      let P : ℕ := ∏ i ∈ active, (2 * M i)
      max Lprod X < min (2 ^ 10 * Lprod) X' → X < P →
      (∀ i ∈ active, ((2 * M i : ℕ) : ℝ) ≤ (P : ℝ) ^ (9 / 40 : ℝ)) →
      let B : ℝ := max (q : ℝ) ((q : ℝ) * (N : ℝ) * |β|)
      B ≤ (N : ℝ) ^ (9 / 20 : ℝ) →
      let Aprod : ℝ := ∏ i ∈ active, A i
      ‖∑ v ∈ (Fintype.piFinset (fun i : active => Finset.Ioc (M i.val) (2 * M i.val))).filter
          (fun v => X < ∏ i : active, v i ∧ ∏ i : active, v i ≤ X'),
        (∏ i : active, a i.val (v i)) *
          KumchevPart2.eChar (((∏ i : active, v i : ℕ) : ℝ) * ((a_num : ℝ) / (q : ℝ) + β))‖ ≤
        C * (N : ℝ) ^ (930 * δ) * Aprod * ((N : ℝ) / Real.sqrt B) := by
  obtain ⟨Ccond, hCcond, hCOND⟩ := box_non_typeI_conductor_bound δ hδ hδ4
  obtain ⟨Cd, hCd, hdiv⟩ := KumchevPart5.divisor_card_le_rpow δ hδ
  refine ⟨8 + Cd * Ccond, by positivity, ?_⟩
  intro κ _ active hact10 M a A hM hA ha X X' N q a_num β hX hXX' hX'2 hX'N hq hcop hβ ha_cop
    Lprod P hnonempty hXP hP_small B hB_hi Aprod
  have hLprod_ge1 : 1 ≤ Lprod := Finset.one_le_prod fun i hi => hM i hi
  have hLprod_lt_X' : Lprod < X' := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hnonempty (min_le_right _ _))
  have hLprod_le_2X : Lprod ≤ 2 * X := by omega
  have hP_eq : P = 2 ^ active.card * Lprod := by
    dsimp [P, Lprod]; rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hP_le_2L : P ≤ 2 ^ 10 * Lprod := by
    rw [hP_eq]; exact Nat.mul_le_mul_right Lprod (Nat.pow_le_pow_right (by decide) hact10)
  have hP_le_211X : P ≤ 2 ^ 11 * X := by
    calc P ≤ 2 ^ 10 * Lprod := hP_le_2L
      _ ≤ 2 ^ 10 * (2 * X) := Nat.mul_le_mul_left _ hLprod_le_2X
      _ = 2 ^ 11 * X := by ring
  have hXN : X ≤ N := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hB_pos : 0 < B := lt_of_lt_of_le hq_pos (le_max_left _ _)
  have hAprod0 : 0 ≤ Aprod := Finset.prod_nonneg fun i hi => hA i hi
  have hact_ne : active.Nonempty := by
    by_contra hemp
    dsimp [P] at hXP
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hXP
    simp at hXP; omega
  -- Apply Part 4 Fourier decoupling
  obtain ⟨c, hc_approx, hc1, hc2⟩ := KumchevPart4.fourier_decouple_box hX hXX' hX'2 hLprod_ge1 hnonempty hβ
  set Kcut : ℕ := 100000 * X ^ 3
  set Vbox := Fintype.piFinset (fun i : active => Finset.Ioc (M i.val) (2 * M i.val))
  let nv (v : active → ℕ) : ℕ := ∏ i : active, v i
  have hnv_in : ∀ v ∈ Vbox, nv v ∈ Finset.Ioc Lprod (2 ^ 10 * Lprod) := by
    intro v hv
    have hv' := Fintype.mem_piFinset.mp hv
    refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
    · have hlt : ∏ i : active, M i.val < ∏ i : active, v i := by
        obtain ⟨i0, hi0⟩ := hact_ne
        let a0 : active := ⟨i0, hi0⟩
        rw [← Finset.mul_prod_erase Finset.univ (fun i : active => M i.val) (Finset.mem_univ a0),
          ← Finset.mul_prod_erase Finset.univ (fun i : active => v i) (Finset.mem_univ a0)]
        have h0 : M a0.val < v a0 := (Finset.mem_Ioc.mp (hv' a0)).1
        have hrest_le : ∏ i ∈ Finset.univ.erase a0, M i.val ≤ ∏ i ∈ Finset.univ.erase a0, v i :=
          Finset.prod_le_prod' fun i _ => (Finset.mem_Ioc.mp (hv' i)).1.le
        have hrest_pos : 0 < ∏ i ∈ Finset.univ.erase a0, M i.val :=
          Finset.prod_pos fun i _ => hM i.val i.prop
        exact Nat.mul_lt_mul_of_lt_of_le' h0 hrest_le hrest_pos
      have hL_att : Lprod = ∏ i : active, M i.val := (Finset.prod_coe_sort active M).symm
      rw [hL_att]; exact hlt
    · have hle : ∏ i : active, v i ≤ ∏ i : active, (2 * M i.val) :=
        Finset.prod_le_prod' fun i _ => (Finset.mem_Ioc.mp (hv' i)).2
      have hP_att : ∏ i : active, (2 * M i.val) = P := by
        dsimp [P]; exact Finset.prod_coe_sort active (fun i => 2 * M i)
      exact (hle.trans_eq hP_att).trans hP_le_2L
  -- Rewrite filtered sum as sum over Vbox with indicator * eChar(n*β)
  have hrewrite : (∑ v ∈ Vbox.filter (fun v => X < nv v ∧ nv v ≤ X'),
        (∏ i : active, a i.val (v i)) * KumchevPart2.eChar ((nv v : ℝ) * ((a_num : ℝ) / (q : ℝ) + β))) =
      ∑ v ∈ Vbox, (∏ i : active, a i.val (v i)) *
        KumchevPart2.eChar ((nv v : ℝ) * ((a_num : ℝ) / (q : ℝ))) *
        (if X < nv v ∧ nv v ≤ X' then KumchevPart2.eChar ((nv v : ℝ) * β) else 0) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro v _
    split_ifs
    · rw [mul_add, KumchevPart2.eChar_add]; ring
    · simp
  rw [hrewrite]
  -- Split into Fourier main sum + approximation error
  let mainTerm (v : active → ℕ) : ℂ :=
    ∑ k ∈ Finset.Icc (-(Kcut : ℤ)) (Kcut : ℤ),
      c k * ((nv v : ℂ) ^ (-(((2 * Real.pi * (-(k : ℝ) / 12) : ℝ) : ℂ) * Complex.I)))
  let errTerm (v : active → ℕ) : ℂ :=
    (if X < nv v ∧ nv v ≤ X' then KumchevPart2.eChar ((nv v : ℝ) * β) else 0) - mainTerm v
  have hsplit_err : (∑ v ∈ Vbox, (∏ i : active, a i.val (v i)) *
        KumchevPart2.eChar ((nv v : ℝ) * ((a_num : ℝ) / (q : ℝ))) *
        (if X < nv v ∧ nv v ≤ X' then KumchevPart2.eChar ((nv v : ℝ) * β) else 0)) =
      (∑ v ∈ Vbox, (∏ i : active, a i.val (v i)) *
        KumchevPart2.eChar ((nv v : ℝ) * ((a_num : ℝ) / (q : ℝ))) * mainTerm v) +
      (∑ v ∈ Vbox, (∏ i : active, a i.val (v i)) *
        KumchevPart2.eChar ((nv v : ℝ) * ((a_num : ℝ) / (q : ℝ))) * errTerm v) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v _; dsimp only [errTerm]; ring
  rw [hsplit_err]
  -- Bound error sum ≤ 8 * N^(930*δ) * Aprod * (N / √B)
  have herr_bound : ‖∑ v ∈ Vbox, (∏ i : active, a i.val (v i)) *
        KumchevPart2.eChar ((nv v : ℝ) * ((a_num : ℝ) / (q : ℝ))) * errTerm v‖ ≤
      8 * (N : ℝ) ^ (930 * δ) * Aprod * ((N : ℝ) / Real.sqrt B) := by
    have hVbox_card : (Vbox.card : ℝ) = (Lprod : ℝ) := by
      dsimp only [Vbox, Lprod]
      rw [Fintype.card_piFinset]
      have hcard : ∀ i : active, (Finset.Ioc (M i.val) (2 * M i.val)).card = M i.val := fun i => by
        rw [Nat.card_Ioc]; omega
      simp_rw [hcard]
      rw [Finset.prod_coe_sort active M]
    have h1 : ‖∑ v ∈ Vbox, (∏ i : active, a i.val (v i)) *
          KumchevPart2.eChar ((nv v : ℝ) * ((a_num : ℝ) / (q : ℝ))) * errTerm v‖ ≤
        (Lprod : ℝ) * (Aprod * (4 / (X : ℝ))) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ v ∈ Vbox, ‖(∏ i : active, a i.val (v i)) *
              KumchevPart2.eChar ((nv v : ℝ) * ((a_num : ℝ) / (q : ℝ))) * errTerm v‖
          ≤ ∑ _v ∈ Vbox, (Aprod * (4 / (X : ℝ))) := by
            apply Finset.sum_le_sum; intro v hv
            have hv' := Fintype.mem_piFinset.mp hv
            rw [norm_mul, norm_mul, KumchevPart2.eChar_norm, mul_one, norm_prod]
            have hprod_le : ∏ i : active, ‖a i.val (v i)‖ ≤ Aprod := by
              have hA_att : ∏ i : active, A i.val = Aprod := Finset.prod_coe_sort active A
              rw [← hA_att]
              exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => ha i.val i.prop (v i) (hv' i))
            exact mul_le_mul hprod_le (hc_approx (nv v) (hnv_in v hv)) (norm_nonneg _) hAprod0
        _ = (Vbox.card : ℝ) * (Aprod * (4 / (X : ℝ))) := by simp
        _ = (Lprod : ℝ) * (Aprod * (4 / (X : ℝ))) := by rw [hVbox_card]
    have hL4X : (Lprod : ℝ) * (4 / (X : ℝ)) ≤ 8 := by
      have hL2X : (Lprod : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hLprod_le_2X
      calc (Lprod : ℝ) * (4 / (X : ℝ)) ≤ (2 * (X : ℝ)) * (4 / (X : ℝ)) :=
            mul_le_mul_of_nonneg_right hL2X (by positivity)
        _ = 8 := by field_simp [hX_pos.ne']; ring
    have h1_le_NB : 1 ≤ (N : ℝ) / Real.sqrt B := by
      rw [one_le_div (Real.sqrt_pos.mpr hB_pos)]
      have hB_le_N2 : B ≤ (N : ℝ) ^ 2 := by
        calc B ≤ (N : ℝ) ^ (9 / 20 : ℝ) := hB_hi
          _ ≤ (N : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
          _ = (N : ℝ) ^ 2 := Real.rpow_two (N : ℝ)
      exact (Real.sqrt_le_sqrt hB_le_N2).trans_eq (Real.sqrt_sq hN_pos.le)
    have hN930 : 1 ≤ (N : ℝ) ^ (930 * δ) := Real.one_le_rpow hN_ge1 (by positivity)
    calc ‖∑ v ∈ Vbox, (∏ i : active, a i.val (v i)) *
            KumchevPart2.eChar ((nv v : ℝ) * ((a_num : ℝ) / (q : ℝ))) * errTerm v‖
        ≤ (Lprod : ℝ) * (Aprod * (4 / (X : ℝ))) := h1
      _ = ((Lprod : ℝ) * (4 / (X : ℝ))) * Aprod := by ring
      _ ≤ 8 * Aprod := mul_le_mul_of_nonneg_right hL4X hAprod0
      _ = 8 * 1 * Aprod * 1 := by ring
      _ ≤ 8 * (N : ℝ) ^ (930 * δ) * Aprod * ((N : ℝ) / Real.sqrt B) := by gcongr
  -- Bound main Fourier sum via character expansion + conductor grouping
  haveI : NeZero q := ⟨by omega⟩
  have hmain_eq := box_main_char_expand active M a Kcut q a_num c hcop ha_cop
  have hmain_bound : ‖∑ v ∈ Vbox, (∏ i : active, a i.val (v i)) *
        KumchevPart2.eChar ((nv v : ℝ) * ((a_num : ℝ) / (q : ℝ))) * mainTerm v‖ ≤
      (Cd * Ccond) * (N : ℝ) ^ (930 * δ) * Aprod * ((N : ℝ) / Real.sqrt B) := by
    rw [hmain_eq, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hnorm_sum : ‖∑ χ : DirichletCharacter ℂ q,
          (gaussSum χ⁻¹ ZMod.stdAddChar * χ (a_num : ZMod q)) *
            ∑ k ∈ Finset.Icc (-(Kcut : ℤ)) (Kcut : ℤ), c k *
              (∏ i ∈ active, aZ.aP χ.primitiveCharacter (Finset.Ioc (M i) (2 * M i)) (a i)
                (((2 * Real.pi * (-(k : ℝ) / 12) : ℝ) : ℂ) * Complex.I))‖ ≤
        ∑ r ∈ q.divisors, Real.sqrt (r : ℝ) *
          ∑ k ∈ Finset.Icc (-(Kcut : ℤ)) (Kcut : ℤ), ‖c k‖ *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = r),
              ‖∏ i ∈ active, aZ.aP χ.primitiveCharacter (Finset.Ioc (M i) (2 * M i)) (a i)
                (((2 * Real.pi * (-(k : ℝ) / 12) : ℝ) : ℂ) * Complex.I)‖ := by
      calc ‖∑ χ : DirichletCharacter ℂ q, _‖
          ≤ ∑ χ : DirichletCharacter ℂ q,
              ‖gaussSum χ⁻¹ ZMod.stdAddChar * χ (a_num : ZMod q)‖ *
                ‖∑ k ∈ Finset.Icc (-(Kcut : ℤ)) (Kcut : ℤ), c k *
                  (∏ i ∈ active, aZ.aP χ.primitiveCharacter (Finset.Ioc (M i) (2 * M i)) (a i)
                    (((2 * Real.pi * (-(k : ℝ) / 12) : ℝ) : ℂ) * Complex.I))‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => by rw [norm_mul])
        _ ≤ ∑ χ : DirichletCharacter ℂ q,
              Real.sqrt (χ.conductor : ℝ) *
                ∑ k ∈ Finset.Icc (-(Kcut : ℤ)) (Kcut : ℤ), ‖c k‖ *
                  ‖∏ i ∈ active, aZ.aP χ.primitiveCharacter (Finset.Ioc (M i) (2 * M i)) (a i)
                    (((2 * Real.pi * (-(k : ℝ) / 12) : ℝ) : ℂ) * Complex.I)‖ := by
            apply Finset.sum_le_sum; intro χ _
            have hgc : ‖gaussSum χ⁻¹ ZMod.stdAddChar * χ (a_num : ZMod q)‖ ≤ Real.sqrt (χ.conductor : ℝ) := by
              rw [norm_mul]
              calc ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ * ‖χ (a_num : ZMod q)‖
                  ≤ Real.sqrt (χ.conductor : ℝ) * 1 :=
                    mul_le_mul (KumchevPart5.norm_gaussSum_inv_le_sqrt_conductor χ)
                      (χ.norm_le_one _) (norm_nonneg _) (Real.sqrt_nonneg _)
                _ = Real.sqrt (χ.conductor : ℝ) := mul_one _
            have hksum : ‖∑ k ∈ Finset.Icc (-(Kcut : ℤ)) (Kcut : ℤ), c k *
                  (∏ i ∈ active, aZ.aP χ.primitiveCharacter (Finset.Ioc (M i) (2 * M i)) (a i)
                    (((2 * Real.pi * (-(k : ℝ) / 12) : ℝ) : ℂ) * Complex.I))‖ ≤
                ∑ k ∈ Finset.Icc (-(Kcut : ℤ)) (Kcut : ℤ), ‖c k‖ *
                  ‖∏ i ∈ active, aZ.aP χ.primitiveCharacter (Finset.Ioc (M i) (2 * M i)) (a i)
                    (((2 * Real.pi * (-(k : ℝ) / 12) : ℝ) : ℂ) * Complex.I)‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by rw [norm_mul])
            exact mul_le_mul hgc hksum (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = ∑ r ∈ q.divisors, Real.sqrt (r : ℝ) *
              ∑ k ∈ Finset.Icc (-(Kcut : ℤ)) (Kcut : ℤ), ‖c k‖ *
                ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = r),
                  ‖∏ i ∈ active, aZ.aP χ.primitiveCharacter (Finset.Ioc (M i) (2 * M i)) (a i)
                    (((2 * Real.pi * (-(k : ℝ) / 12) : ℝ) : ℂ) * Complex.I)‖ := by
            rw [← Finset.sum_fiberwise_of_maps_to
              (g := fun χ : DirichletCharacter ℂ q => χ.conductor)
              (t := q.divisors) (fun χ _ => Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, by omega⟩)]
            apply Finset.sum_congr rfl; intro r _
            have hcongr : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = r),
                  Real.sqrt (χ.conductor : ℝ) *
                    ∑ k ∈ Finset.Icc (-(Kcut : ℤ)) (Kcut : ℤ), ‖c k‖ *
                      ‖∏ i ∈ active, aZ.aP χ.primitiveCharacter (Finset.Ioc (M i) (2 * M i)) (a i)
                        (((2 * Real.pi * (-(k : ℝ) / 12) : ℝ) : ℂ) * Complex.I)‖ =
                Real.sqrt (r : ℝ) *
                  ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = r),
                    ∑ k ∈ Finset.Icc (-(Kcut : ℤ)) (Kcut : ℤ), ‖c k‖ *
                      ‖∏ i ∈ active, aZ.aP χ.primitiveCharacter (Finset.Ioc (M i) (2 * M i)) (a i)
                        (((2 * Real.pi * (-(k : ℝ) / 12) : ℝ) : ℂ) * Complex.I)‖ := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro χ hχ
              have hcond : χ.conductor = r := (Finset.mem_filter.mp hχ).2
              rw [show Real.sqrt (χ.conductor : ℝ) = Real.sqrt (r : ℝ) by rw [hcond]]
            rw [hcongr]; congr 1
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro k _
            rw [← Finset.mul_sum]
    have hq_le_N : (q : ℝ) ≤ (N : ℝ) := by
      calc (q : ℝ) ≤ B := le_max_left _ _
        _ ≤ (N : ℝ) ^ (9 / 20 : ℝ) := hB_hi
        _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    have hdiv_N : (q.divisors.card : ℝ) ≤ Cd * (N : ℝ) ^ δ :=
      (hdiv q hq).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hq_pos.le hq_le_N hδ.le) hCd.le)
    have hN929 : (N : ℝ) ^ δ * (N : ℝ) ^ (928 * δ) ≤ (N : ℝ) ^ (930 * δ) := by
      rw [← Real.rpow_add hN_pos, show δ + 928 * δ = 929 * δ by ring]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    calc (1 / (q.totient : ℝ)) * ‖∑ χ : DirichletCharacter ℂ q, _‖
        ≤ (1 / (q.totient : ℝ)) * ∑ r ∈ q.divisors, Real.sqrt (r : ℝ) *
            ∑ k ∈ Finset.Icc (-(Kcut : ℤ)) (Kcut : ℤ), ‖c k‖ *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = r),
                ‖∏ i ∈ active, aZ.aP χ.primitiveCharacter (Finset.Ioc (M i) (2 * M i)) (a i)
                  (((2 * Real.pi * (-(k : ℝ) / 12) : ℝ) : ℂ) * Complex.I)‖ :=
          mul_le_mul_of_nonneg_left hnorm_sum (by positivity)
      _ = ∑ r ∈ q.divisors, (Real.sqrt (r : ℝ) / (q.totient : ℝ)) *
            ∑ k ∈ Finset.Icc (-(Kcut : ℤ)) (Kcut : ℤ), ‖c k‖ *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = r),
                ‖∏ i ∈ active, aZ.aP χ.primitiveCharacter (Finset.Ioc (M i) (2 * M i)) (a i)
                  (((2 * Real.pi * (-(k : ℝ) / 12) : ℝ) : ℂ) * Complex.I)‖ := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
      _ ≤ ∑ _r ∈ q.divisors, (Ccond * (N : ℝ) ^ (928 * δ) * Aprod * ((N : ℝ) / Real.sqrt B)) :=
          Finset.sum_le_sum fun r hr =>
            hCOND active hact10 M a A hM hA ha X N q r β c hX hXN hq hr hβ hXP hP_le_211X hP_small hB_hi hc1 hc2
      _ = (q.divisors.card : ℝ) * (Ccond * (N : ℝ) ^ (928 * δ) * Aprod * ((N : ℝ) / Real.sqrt B)) := by simp
      _ ≤ (Cd * (N : ℝ) ^ δ) * (Ccond * (N : ℝ) ^ (928 * δ) * Aprod * ((N : ℝ) / Real.sqrt B)) :=
          mul_le_mul_of_nonneg_right hdiv_N (by positivity)
      _ = (Cd * Ccond) * ((N : ℝ) ^ δ * (N : ℝ) ^ (928 * δ)) * Aprod * ((N : ℝ) / Real.sqrt B) := by ring
      _ ≤ (Cd * Ccond) * (N : ℝ) ^ (930 * δ) * Aprod * ((N : ℝ) / Real.sqrt B) := by gcongr
  refine (norm_add_le _ _).trans ?_
  have hsum := add_le_add hmain_bound herr_bound
  linarith

end KumchevPart6

namespace KumchevPart7

open Finset Real Complex ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta

private lemma prod_fiber_card_fin_le (r : ℕ) (S : Fin r → Finset ℕ) (m : ℕ) (hm : 1 ≤ m) :
    ((Fintype.piFinset S).filter (fun w => ∏ i : Fin r, w i = m)).card ≤ m.divisors.card ^ r := by
  induction r generalizing m with
  | zero =>
    calc ((Fintype.piFinset S).filter (fun w => ∏ i : Fin 0, w i = m)).card
        ≤ (Fintype.piFinset S).card := Finset.card_filter_le _ _
      _ = 1 := by simp [Fintype.card_piFinset]
      _ = m.divisors.card ^ 0 := by simp
  | succ r ih =>
    set T := (Fintype.piFinset S).filter (fun w => ∏ i : Fin (r + 1), w i = m)
    have hmap : ∀ w ∈ T, w 0 ∈ m.divisors := by
      intro w hw
      have hprod := (Finset.mem_filter.mp hw).2
      rw [Fin.prod_univ_succ] at hprod
      exact Nat.mem_divisors.mpr ⟨⟨∏ i : Fin r, w i.succ, hprod.symm⟩, by omega⟩
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    have hfib : ∀ d ∈ m.divisors,
        (T.filter (fun w => w 0 = d)).card ≤ m.divisors.card ^ r := by
      intro d hd
      have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hm
      have hq_pos : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd hm hd_dvd) hd_pos
      have hinj : (T.filter (fun w => w 0 = d)).card ≤
          ((Fintype.piFinset (fun i : Fin r => S i.succ)).filter
            (fun w' => ∏ i : Fin r, w' i = m / d)).card := by
        refine Finset.card_le_card_of_injOn (fun w i => w i.succ) ?_ ?_
        · intro w hw
          have hwT := (Finset.mem_filter.mp hw).1
          have hw0 := (Finset.mem_filter.mp hw).2
          have hw_pi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hwT).1
          have hprod := (Finset.mem_filter.mp hwT).2
          rw [Fin.prod_univ_succ, hw0] at hprod
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => hw_pi i.succ, ?_⟩)
          exact Nat.eq_div_of_mul_eq_right (by omega) hprod
        · intro w1 hw1 w2 hw2 htail
          have h0_1 := (Finset.mem_filter.mp hw1).2
          have h0_2 := (Finset.mem_filter.mp hw2).2
          funext i
          refine Fin.cases (by rw [h0_1, h0_2]) (fun j => congrFun htail j) i
      have hdiv_sub : (m / d).divisors ⊆ m.divisors := by
        intro k hk
        exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hk).trans (Nat.div_dvd_of_dvd hd_dvd), by omega⟩
      calc (T.filter (fun w => w 0 = d)).card
          ≤ ((Fintype.piFinset (fun i : Fin r => S i.succ)).filter
              (fun w' => ∏ i : Fin r, w' i = m / d)).card := hinj
        _ ≤ (m / d).divisors.card ^ r := ih (fun i => S i.succ) (m / d) hq_pos
        _ ≤ m.divisors.card ^ r := Nat.pow_le_pow_left (Finset.card_le_card hdiv_sub) r
    calc ∑ d ∈ m.divisors, (T.filter (fun w => w 0 = d)).card
        ≤ ∑ _d ∈ m.divisors, m.divisors.card ^ r := Finset.sum_le_sum hfib
      _ = m.divisors.card * m.divisors.card ^ r := by simp
      _ = m.divisors.card ^ (r + 1) := by rw [pow_succ, mul_comm]

private lemma prod_fiber_card_le_divisors_pow {κ : Type*} [DecidableEq κ] (s : Finset κ)
    (S : κ → Finset ℕ) (m : ℕ) (hm : 1 ≤ m) :
    ((Fintype.piFinset (fun i : s => S i.val)).filter (fun w => ∏ i : s, w i = m)).card ≤
      m.divisors.card ^ s.card := by
  let e : s ≃ Fin s.card := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  have hbij : ((Fintype.piFinset (fun i : s => S i.val)).filter (fun w => ∏ i : s, w i = m)).card ≤
      ((Fintype.piFinset (fun j : Fin s.card => S (e.symm j).val)).filter
        (fun w' => ∏ j : Fin s.card, w' j = m)).card := by
    refine Finset.card_le_card_of_injOn (fun w j => w (e.symm j)) ?_ ?_
    · intro w hw
      have hw_pi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hw).1
      have hprod := (Finset.mem_filter.mp hw).2
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => hw_pi (e.symm j), ?_⟩)
      rw [← hprod]
      exact Fintype.prod_equiv e.symm _ _ (fun _ => rfl)
    · intro w1 _ w2 _ heq
      funext i
      have := congrFun heq (e i)
      simpa using this
  exact hbij.trans (prod_fiber_card_fin_le s.card (fun j => S (e.symm j).val) m hm)

private lemma hbFactors_one_abs_le (q H j : ℕ) (i : Fin (2 * j)) :
    |KumchevPart1.hbFactors q H j i 1| ≤ 1 := by
  unfold KumchevPart1.hbFactors
  split_ifs with h1 h2
  · simp only [KumchevPart1.coprimeRestrict_apply, KumchevPart1.truncate_apply,
      ArithmeticFunction.moebius_apply_one, Int.cast_one]
    split_ifs <;> norm_num
  · simp only [KumchevPart1.coprimeRestrict_apply, ArithmeticFunction.log_apply, Nat.cast_one, Real.log_one]
    split_ifs <;> norm_num
  · simp only [KumchevPart1.coprimeRestrict_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply_ne (by decide : (1 : ℕ) ≠ 0), Nat.cast_one]
    split_ifs <;> norm_num

private lemma hbFactors_abs_le_one_of_ne (q H j : ℕ) (i : Fin (2 * j)) (hne : i.val ≠ j) (n : ℕ) :
    |KumchevPart1.hbFactors q H j i n| ≤ 1 := by
  unfold KumchevPart1.hbFactors
  split_ifs with h1
  · simp only [KumchevPart1.coprimeRestrict_apply, KumchevPart1.truncate_apply]
    split_ifs
    · have hμ : |ArithmeticFunction.moebius n| ≤ 1 := by
        by_cases hsf : Squarefree n
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf, abs_pow]; norm_num
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; norm_num
      have hcast : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
        rw [← Int.cast_abs]; exact_mod_cast hμ
      exact hcast
    · simp
    · simp
  · simp only [KumchevPart1.coprimeRestrict_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply]
    split_ifs <;> norm_num

private lemma hbFactors_abs_le_log_of_eq (q H j N : ℕ) (hN : 1 ≤ N)
    (i : Fin (2 * j)) (heq : i.val = j) (n : ℕ) (hn1 : 1 ≤ n) (hn2 : n ≤ 2 * N) :
    |KumchevPart1.hbFactors q H j i n| ≤ 1 + Real.log (2 * (N : ℝ)) := by
  unfold KumchevPart1.hbFactors
  have hnotlt : ¬ i.val < j := by omega
  rw [if_neg hnotlt, if_pos heq]
  simp only [KumchevPart1.coprimeRestrict_apply, ArithmeticFunction.log_apply]
  have hlogN : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N))
  split_ifs
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    rw [abs_of_nonneg hlog0]
    have hle : Real.log (n : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log hn_pos (by exact_mod_cast hn2)
    linarith
  · rw [abs_zero]; linarith

private lemma hbFactors_eq_zero_of_not_coprime (q H j : ℕ) (i : Fin (2 * j)) (n : ℕ)
    (hnc : ¬ n.Coprime q) : KumchevPart1.hbFactors q H j i n = 0 := by
  unfold KumchevPart1.hbFactors
  split_ifs <;> simp [KumchevPart1.coprimeRestrict_apply, hnc]

private lemma hbFactors_mu_eq_zero_of_gt (q H j : ℕ) (i : Fin (2 * j)) (hlt : i.val < j)
    (n : ℕ) (hgt : H < n) : KumchevPart1.hbFactors q H j i n = 0 := by
  unfold KumchevPart1.hbFactors
  rw [if_pos hlt]
  simp [KumchevPart1.coprimeRestrict_apply, KumchevPart1.truncate_apply, Nat.not_le.mpr hgt]

/-- Type I case for a single Heath-Brown dyadic box when some coordinate `i0 ∈ active` satisfies
    `(P : ℝ) ^ (9 / 40) < (2 * M i0 : ℝ)`. -/
private lemma hb_box_typeI_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X X' N q H j : ℕ) (a_num : ℤ) (β : ℝ),
      2 ^ 100 ≤ N → 2 ^ 48 ≤ X → X < X' → X' ≤ 2 * X → X' ≤ N →
      1 ≤ q → a_num.natAbs.Coprime q → |β| ≤ 1 →
      H = Nat.floor ((2 * (X : ℝ)) ^ (1 / 5 : ℝ)) →
      1 ≤ j → j ≤ 5 →
      let B : ℝ := max (q : ℝ) ((q : ℝ) * (N : ℝ) * |β|)
      B ≤ (N : ℝ) ^ (9 / 20 : ℝ) →
      ∀ (active : Finset (Fin (2 * j))) (M : Fin (2 * j) → ℕ),
      (∀ i ∈ active, 1 ≤ M i ∧ 2 * M i ≤ 2 * N) →
      (∀ i ∈ active, i.val < j → M i ≤ H) →
      let Vbox := Fintype.piFinset (fun i : active => Finset.Ioc (M i.val) (2 * M i.val))
      let P : ℕ := ∏ i ∈ active, (2 * M i)
      (Vbox.filter (fun v => X < ∏ i : active, v i ∧ ∏ i : active, v i ≤ X')).Nonempty →
      (∃ i0 ∈ active, (P : ℝ) ^ (9 / 40 : ℝ) < ((2 * M i0 : ℕ) : ℝ)) →
      ‖∑ v ∈ Vbox.filter (fun v => X < ∏ i : active, v i ∧ ∏ i : active, v i ≤ X'),
        (∏ i : active, (KumchevPart1.hbFactors q H j i.val (v i) : ℂ)) *
          KumchevPart2.eChar (((∏ i : active, v i : ℕ) : ℝ) * ((a_num : ℝ) / (q : ℝ) + β))‖ ≤
        C * (N : ℝ) ^ (10 * δ) * (1 + Real.log (2 * (N : ℝ))) ^ 3 * ((N : ℝ) / Real.sqrt B) := by
  obtain ⟨Cd, hCd, hdiv⟩ := KumchevPart5.divisor_card_le_rpow δ hδ
  set C0 : ℝ := max 1 Cd
  have hC0 : 1 ≤ C0 := le_max_left _ _
  refine ⟨240 * C0 ^ 10 * (2 ^ 11 + 2), by positivity, ?_⟩
  intro X X' N q H j a_num β hN100 hX48 hXX' hX'2 hX'N hq hcop hβ hH hj1 hj5 B hB_hi
    active M hM hM_mu Vbox P hne ⟨i0, hi0, hi0_big⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hB_pos : 0 < B := lt_of_lt_of_le hq_pos (le_max_left _ _)
  have hXN : X ≤ N := by omega
  obtain ⟨v0, hv0⟩ := hne
  have hv0_pi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv0).1
  have hv0_rng := (Finset.mem_filter.mp hv0).2
  have hXP : X < P := by
    have hle : ∏ i : active, v0 i ≤ P := by
      have h1 : ∏ i : active, v0 i ≤ ∏ i : active, (2 * M i.val) :=
        Finset.prod_le_prod' fun i _ => (Finset.mem_Ioc.mp (hv0_pi i)).2
      exact h1.trans_eq (Finset.prod_attach active (fun i => 2 * M i))
    omega
  -- Show j ≤ i0.val because any μ-factor satisfies 2 * M i ≤ 2 * (2*X)^(1/5) ≤ X^(9/40) < P^(9/40)
  have hi0_ge_j : j ≤ i0.val := by
    by_contra hlt
    push Not at hlt
    have hM_le_H : M i0 ≤ H := hM_mu i0 hi0 hlt
    have hH_le : (H : ℝ) ≤ (2 * (X : ℝ)) ^ (1 / 5 : ℝ) := by
      rw [hH]; exact Nat.floor_le (by positivity)
    have h2M_le : ((2 * M i0 : ℕ) : ℝ) ≤ 2 * (2 * (X : ℝ)) ^ (1 / 5 : ℝ) := by
      push_cast; have : (M i0 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hM_le_H
      linarith
    have h2X_le_X940 : 2 * (2 * (X : ℝ)) ^ (1 / 5 : ℝ) ≤ (X : ℝ) ^ (9 / 40 : ℝ) := by
      have hpow40 : (2 * (2 * (X : ℝ)) ^ (1 / 5 : ℝ)) ^ (40 : ℕ) ≤ ((X : ℝ) ^ (9 / 40 : ℝ)) ^ (40 : ℕ) := by
        rw [mul_pow, ← Real.rpow_natCast ((2 * (X : ℝ)) ^ (1 / 5 : ℝ)) 40,
          ← Real.rpow_mul (by positivity), show (1 / 5 : ℝ) * (40 : ℕ) = (8 : ℕ) by norm_num,
          Real.rpow_natCast, mul_pow,
          ← Real.rpow_natCast ((X : ℝ) ^ (9 / 40 : ℝ)) 40, ← Real.rpow_mul hX_pos.le,
          show (9 / 40 : ℝ) * (40 : ℕ) = (9 : ℕ) by norm_num, Real.rpow_natCast]
        have hX48_r : (2 : ℝ) ^ (48 : ℕ) ≤ (X : ℝ) := by exact_mod_cast hX48
        calc (2 : ℝ) ^ 40 * ((2 : ℝ) ^ 8 * (X : ℝ) ^ 8)
            = (2 : ℝ) ^ 48 * (X : ℝ) ^ 8 := by ring
          _ ≤ (X : ℝ) * (X : ℝ) ^ 8 := mul_le_mul_of_nonneg_right hX48_r (by positivity)
          _ = (X : ℝ) ^ 9 := by ring
      exact le_of_pow_le_pow_left₀ (by decide : 40 ≠ 0) (by positivity) hpow40
    have hX_le_P : (X : ℝ) ^ (9 / 40 : ℝ) ≤ (P : ℝ) ^ (9 / 40 : ℝ) :=
      Real.rpow_le_rpow hX_pos.le (by exact_mod_cast hXP.le) (by norm_num)
    linarith
  -- Set up Type I factorization separating coordinate i0 from rest := active.erase i0
  set rest : Finset (Fin (2 * j)) := active.erase i0
  set Mrest : ℕ := ∏ i ∈ rest, (2 * M i)
  set Mti : ℕ := min Mrest (X' / M i0)
  set Lti : ℕ := M i0
  set α : ℝ := (a_num : ℝ) / (q : ℝ) + β
  have hLti_pos : 1 ≤ Lti := (hM i0 hi0).1
  have hMrest_mul : Mrest * (2 * M i0) = P := by
    dsimp [Mrest, P, rest]; exact Finset.prod_erase_mul active (fun i => 2 * M i) hi0
  have hMti_ge1 : 1 ≤ Mti := by
    set m0 : ℕ := ∏ i : rest, v0 ⟨i.val, Finset.mem_of_mem_erase i.prop⟩
    have hm0_ge1 : 1 ≤ m0 := Finset.one_le_prod fun i _ => by
      have := (Finset.mem_Ioc.mp (hv0_pi ⟨i.val, Finset.mem_of_mem_erase i.prop⟩)).1; omega
    have hm0_le_Mrest : m0 ≤ Mrest := by
      have h1 : ∏ i : rest, v0 ⟨i.val, Finset.mem_of_mem_erase i.prop⟩ ≤ ∏ i : rest, (2 * M i.val) :=
        Finset.prod_le_prod' fun i _ => (Finset.mem_Ioc.mp (hv0_pi ⟨i.val, Finset.mem_of_mem_erase i.prop⟩)).2
      exact h1.trans_eq (Finset.prod_attach rest (fun i => 2 * M i))
    have hprod_v0 : ∏ i : active, v0 i = m0 * v0 ⟨i0, hi0⟩ := by
      let g : Fin (2 * j) → ℕ := fun i => if h : i ∈ active then v0 ⟨i, h⟩ else 1
      have h1 : ∏ i : active, v0 i = ∏ i ∈ active, g i := by
        rw [← Finset.prod_attach active g]
        apply Finset.prod_congr rfl; intro i _; dsimp only [g]; rw [dif_pos i.prop]
      have h2 : m0 = ∏ i ∈ rest, g i := by
        rw [← Finset.prod_attach rest g]
        apply Finset.prod_congr rfl; intro i _; dsimp only [g]; rw [dif_pos (Finset.mem_of_mem_erase i.prop)]
      rw [h1, h2, ← Finset.prod_erase_mul active g hi0]
      dsimp only [g]; rw [dif_pos hi0]
    have hm0_div : m0 ≤ X' / M i0 := by
      rw [Nat.le_div_iff_mul_le hLti_pos]
      have hn0_gt : M i0 < v0 ⟨i0, hi0⟩ := (Finset.mem_Ioc.mp (hv0_pi ⟨i0, hi0⟩)).1
      have h1 : m0 * M i0 ≤ m0 * v0 ⟨i0, hi0⟩ := Nat.mul_le_mul_left m0 hn0_gt.le
      have h2 : m0 * v0 ⟨i0, hi0⟩ ≤ X' := by rw [← hprod_v0]; exact hv0_rng.2
      exact h1.trans h2
    exact le_min (hm0_ge1.trans hm0_le_Mrest) (hm0_ge1.trans hm0_div)
  have hML : Mti * Lti ≤ 2 * X := by
    calc Mti * Lti ≤ (X' / M i0) * M i0 := Nat.mul_le_mul_right _ (min_le_right _ _)
      _ ≤ X' := Nat.div_mul_le_self X' (M i0)
      _ ≤ 2 * X := hX'2
  set W : ℝ := 1 + Real.log (2 * (N : ℝ))
  have hW_ge1 : 1 ≤ W := by
    dsimp [W]; linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N) : (1 : ℝ) ≤ 2 * (N : ℝ))]
  let w : ℕ → ℝ := fun n => if i0.val = j then Real.log (n : ℝ) else 1
  let u : ℕ → ℕ := fun m => max (M i0) (X / m)
  let v_hi : ℕ → ℕ := fun m => min (2 * M i0) (X' / m)
  let Vrest := Fintype.piFinset (fun i : rest => Finset.Ioc (M i.val) (2 * M i.val))
  let c : ℕ → ℂ := fun m =>
    ∑ wt ∈ Vrest.filter (fun wt => ∏ i : rest, wt i = m),
      ∏ i : rest, (KumchevPart1.hbFactors q H j i.val (wt i) : ℂ)
  -- Reindex the box sum into the Type I bilinear sum
  have hreindex : (∑ vt ∈ Vbox.filter (fun vt => X < ∏ i : active, vt i ∧ ∏ i : active, vt i ≤ X'),
        (∏ i : active, (KumchevPart1.hbFactors q H j i.val (vt i) : ℂ)) *
          KumchevPart2.eChar (((∏ i : active, vt i : ℕ) : ℝ) * α)) =
      ∑ m ∈ Finset.Icc 1 Mti, c m *
        ∑ n ∈ (Finset.Ioc (u m) (v_hi m)).filter (fun n => Nat.Coprime n q),
          (w n : ℂ) * KumchevPart2.eChar (((m * n : ℕ) : ℝ) * α) := by
    -- Expand RHS into a sum over (m, wt, n) and match by bijection with Vbox.filter
    have hrhs_exp : (∑ m ∈ Finset.Icc 1 Mti, c m *
          ∑ n ∈ (Finset.Ioc (u m) (v_hi m)).filter (fun n => Nat.Coprime n q),
            (w n : ℂ) * KumchevPart2.eChar (((m * n : ℕ) : ℝ) * α)) =
        ∑ m ∈ Finset.Icc 1 Mti,
          ∑ wt ∈ Vrest.filter (fun wt => ∏ i : rest, wt i = m),
            ∑ n ∈ Finset.Ioc (u m) (v_hi m),
              ((∏ i : rest, (KumchevPart1.hbFactors q H j i.val (wt i) : ℂ)) *
                (KumchevPart1.hbFactors q H j i0 n : ℂ)) *
                KumchevPart2.eChar (((m * n : ℕ) : ℝ) * α) := by
      apply Finset.sum_congr rfl; intro m _
      dsimp only [c]; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro wt _
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro n hn
      have hn1 : 1 ≤ n := by
        have := (Finset.mem_Ioc.mp hn).1
        have : M i0 ≤ u m := le_max_left _ _
        omega
      have hfb : KumchevPart1.hbFactors q H j i0 n = if n.Coprime q then w n else 0 := by
        unfold KumchevPart1.hbFactors
        have hnotlt : ¬ i0.val < j := by omega
        rw [if_neg hnotlt]
        by_cases heq : i0.val = j
        · rw [if_pos heq]; dsimp only [w]; rw [if_pos heq]
          simp [KumchevPart1.coprimeRestrict_apply, ArithmeticFunction.log_apply]
        · rw [if_neg heq]; dsimp only [w]; rw [if_neg heq]
          simp [KumchevPart1.coprimeRestrict_apply, ArithmeticFunction.zeta_apply_ne (by omega : n ≠ 0)]
      rw [hfb]
      split_ifs <;> simp [mul_assoc]
    rw [hrhs_exp]
    -- Collapse outer m sum with Vrest.filter via fiberwise sum, then sigma with n
    have hstep2 : (∑ m ∈ Finset.Icc 1 Mti,
          ∑ wt ∈ Vrest.filter (fun wt => ∏ i : rest, wt i = m),
            ∑ n ∈ Finset.Ioc (u m) (v_hi m),
              ((∏ i : rest, (KumchevPart1.hbFactors q H j i.val (wt i) : ℂ)) *
                (KumchevPart1.hbFactors q H j i0 n : ℂ)) *
                KumchevPart2.eChar (((m * n : ℕ) : ℝ) * α)) =
        ∑ p ∈ (Vrest ×ˢ Finset.Ioc (M i0) (2 * M i0)).filter
            (fun p => X < (∏ i : rest, p.1 i) * p.2 ∧ (∏ i : rest, p.1 i) * p.2 ≤ X'),
          ((∏ i : rest, (KumchevPart1.hbFactors q H j i.val (p.1 i) : ℂ)) *
            (KumchevPart1.hbFactors q H j i0 p.2 : ℂ)) *
            KumchevPart2.eChar ((((∏ i : rest, p.1 i) * p.2 : ℕ) : ℝ) * α) := by
      have hcongr_m : ∀ m ∈ Finset.Icc 1 Mti,
          (∑ wt ∈ Vrest.filter (fun wt => ∏ i : rest, wt i = m),
            ∑ n ∈ Finset.Ioc (u m) (v_hi m),
              ((∏ i : rest, (KumchevPart1.hbFactors q H j i.val (wt i) : ℂ)) *
                (KumchevPart1.hbFactors q H j i0 n : ℂ)) *
                KumchevPart2.eChar (((m * n : ℕ) : ℝ) * α)) =
          ∑ wt ∈ Vrest.filter (fun wt => ∏ i : rest, wt i = m),
            ∑ n ∈ (Finset.Ioc (M i0) (2 * M i0)).filter
                (fun n => X < (∏ i : rest, wt i) * n ∧ (∏ i : rest, wt i) * n ≤ X'),
              ((∏ i : rest, (KumchevPart1.hbFactors q H j i.val (wt i) : ℂ)) *
                (KumchevPart1.hbFactors q H j i0 n : ℂ)) *
                KumchevPart2.eChar ((((∏ i : rest, wt i) * n : ℕ) : ℝ) * α) := by
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        apply Finset.sum_congr rfl; intro wt hwt
        have hwm := (Finset.mem_filter.mp hwt).2
        refine Finset.sum_congr ?_ (fun n _ => by rw [hwm])
        ext n
        simp only [Finset.mem_Ioc, Finset.mem_filter, hwm, u, v_hi, max_lt_iff, le_min_iff]
        rw [Nat.div_lt_iff_lt_mul hm1, Nat.le_div_iff_mul_le hm1, mul_comm n m]
        tauto
      rw [Finset.sum_congr rfl hcongr_m]
      have hzero_out : ∀ wt ∈ Vrest, ∏ i : rest, wt i ∉ Finset.Icc 1 Mti →
          ((Finset.Ioc (M i0) (2 * M i0)).filter
            (fun n => X < (∏ i : rest, wt i) * n ∧ (∏ i : rest, wt i) * n ≤ X')) = ∅ := by
        intro wt hwt hnot
        rw [Finset.eq_empty_iff_forall_notMem]
        intro n hn
        have hwt_pi := Fintype.mem_piFinset.mp hwt
        have hm1 : 1 ≤ ∏ i : rest, wt i := Finset.one_le_prod fun i _ => by
          have := (Finset.mem_Ioc.mp (hwt_pi i)).1; omega
        have hm_le_Mrest : ∏ i : rest, wt i ≤ Mrest :=
          (Finset.prod_le_prod' fun i _ => (Finset.mem_Ioc.mp (hwt_pi i)).2).trans_eq
            (Finset.prod_attach rest (fun i => 2 * M i))
        have hn_gt : M i0 < n := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
        have hleX' := (Finset.mem_filter.mp hn).2.2
        have hm_div : ∏ i : rest, wt i ≤ X' / M i0 := by
          rw [Nat.le_div_iff_mul_le hLti_pos]
          have h1 : (∏ i : rest, wt i) * M i0 ≤ (∏ i : rest, wt i) * n := Nat.mul_le_mul_left _ hn_gt.le
          exact h1.trans hleX'
        exact hnot (Finset.mem_Icc.mpr ⟨hm1, le_min hm_le_Mrest hm_div⟩)
      have hfib_sum : (∑ m ∈ Finset.Icc 1 Mti,
            ∑ wt ∈ Vrest.filter (fun wt => ∏ i : rest, wt i = m),
              ∑ n ∈ (Finset.Ioc (M i0) (2 * M i0)).filter
                  (fun n => X < (∏ i : rest, wt i) * n ∧ (∏ i : rest, wt i) * n ≤ X'),
                ((∏ i : rest, (KumchevPart1.hbFactors q H j i.val (wt i) : ℂ)) *
                  (KumchevPart1.hbFactors q H j i0 n : ℂ)) *
                  KumchevPart2.eChar ((((∏ i : rest, wt i) * n : ℕ) : ℝ) * α)) =
          ∑ wt ∈ Vrest,
            ∑ n ∈ (Finset.Ioc (M i0) (2 * M i0)).filter
                (fun n => X < (∏ i : rest, wt i) * n ∧ (∏ i : rest, wt i) * n ≤ X'),
              ((∏ i : rest, (KumchevPart1.hbFactors q H j i.val (wt i) : ℂ)) *
                (KumchevPart1.hbFactors q H j i0 n : ℂ)) *
                KumchevPart2.eChar ((((∏ i : rest, wt i) * n : ℕ) : ℝ) * α) := by
        rw [← Finset.sum_filter_add_sum_filter_not Vrest (fun wt => ∏ i : rest, wt i ∈ Finset.Icc 1 Mti)]
        have h2 : ∑ wt ∈ Vrest.filter (fun wt => ∏ i : rest, wt i ∉ Finset.Icc 1 Mti),
              ∑ n ∈ (Finset.Ioc (M i0) (2 * M i0)).filter
                  (fun n => X < (∏ i : rest, wt i) * n ∧ (∏ i : rest, wt i) * n ≤ X'),
                ((∏ i : rest, (KumchevPart1.hbFactors q H j i.val (wt i) : ℂ)) *
                  (KumchevPart1.hbFactors q H j i0 n : ℂ)) *
                  KumchevPart2.eChar ((((∏ i : rest, wt i) * n : ℕ) : ℝ) * α) = 0 := by
          apply Finset.sum_eq_zero; intro wt hwt
          rw [hzero_out wt (Finset.mem_filter.mp hwt).1 (Finset.mem_filter.mp hwt).2, Finset.sum_empty]
        rw [h2, add_zero]
        symm
        rw [← Finset.sum_fiberwise_of_maps_to
          (s := Vrest.filter (fun wt => ∏ i : rest, wt i ∈ Finset.Icc 1 Mti))
          (t := Finset.Icc 1 Mti) (g := fun wt : rest → ℕ => ∏ i : rest, wt i)
          (fun wt hwt => (Finset.mem_filter.mp hwt).2)]
        apply Finset.sum_congr rfl; intro m hm
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext wt; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hm⟩, h2⟩
      rw [hfib_sum, Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl; intro wt _
      rw [Finset.sum_filter]
    rw [hstep2]
    -- Bijection between Vbox.filter and (Vrest ×ˢ Ioc (M i0) (2*M i0)).filter
    refine Finset.sum_bij
      (fun vt _ => ((fun i : rest => vt ⟨i.val, Finset.mem_of_mem_erase i.prop⟩), vt ⟨i0, hi0⟩)) ?_ ?_ ?_ ?_
    · intro vt hvt
      have hvt_pi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hvt).1
      have hvt_rng := (Finset.mem_filter.mp hvt).2
      have hprod_eq : (∏ i : rest, vt ⟨i.val, Finset.mem_of_mem_erase i.prop⟩) * vt ⟨i0, hi0⟩ =
          ∏ i : active, vt i := by
        let g : Fin (2 * j) → ℕ := fun i => if h : i ∈ active then vt ⟨i, h⟩ else 1
        have h1 : ∏ i : active, vt i = ∏ i ∈ active, g i := by
          rw [← Finset.prod_attach active g]
          apply Finset.prod_congr rfl; intro i _; dsimp only [g]; rw [dif_pos i.prop]
        have h2 : ∏ i : rest, vt ⟨i.val, Finset.mem_of_mem_erase i.prop⟩ = ∏ i ∈ rest, g i := by
          rw [← Finset.prod_attach rest g]
          apply Finset.prod_congr rfl; intro i _; dsimp only [g]; rw [dif_pos (Finset.mem_of_mem_erase i.prop)]
        rw [h1, h2, ← Finset.prod_erase_mul active g hi0]
        dsimp only [g]; rw [dif_pos hi0]
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => hvt_pi _, hvt_pi _⟩, ?_⟩
      dsimp only; rwa [hprod_eq]
    · intro vt1 _ vt2 _ heq
      have h1 : (fun i : rest => vt1 ⟨i.val, Finset.mem_of_mem_erase i.prop⟩) =
          (fun i : rest => vt2 ⟨i.val, Finset.mem_of_mem_erase i.prop⟩) := congrArg Prod.fst heq
      have h2 : vt1 ⟨i0, hi0⟩ = vt2 ⟨i0, hi0⟩ := congrArg Prod.snd heq
      funext i
      by_cases hi_eq : i.val = i0
      · have : i = ⟨i0, hi0⟩ := Subtype.ext hi_eq
        rw [this, h2]
      · have hi_rest : i.val ∈ rest := Finset.mem_erase.mpr ⟨hi_eq, i.prop⟩
        exact congrFun h1 ⟨i.val, hi_rest⟩
    · intro p hp
      have hp_prod := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have hp_rng := (Finset.mem_filter.mp hp).2
      have hp1_pi := Fintype.mem_piFinset.mp hp_prod.1
      let vt : active → ℕ := fun i =>
        if h : i.val = i0 then p.2 else p.1 ⟨i.val, Finset.mem_erase.mpr ⟨h, i.prop⟩⟩
      have hvt_prod : ∏ i : active, vt i = (∏ i : rest, p.1 i) * p.2 := by
        let g : Fin (2 * j) → ℕ := fun i => if h : i ∈ active then vt ⟨i, h⟩ else 1
        have h1 : ∏ i : active, vt i = ∏ i ∈ active, g i := by
          rw [← Finset.prod_attach active g]
          apply Finset.prod_congr rfl; intro i _; dsimp only [g]; rw [dif_pos i.prop]
        have h2 : ∏ i : rest, p.1 i = ∏ i ∈ rest, g i := by
          rw [← Finset.prod_attach rest g]
          apply Finset.prod_congr rfl; intro i _
          have hne : i.val ≠ i0 := (Finset.mem_erase.mp i.prop).1
          dsimp only [g, vt]; rw [dif_pos (Finset.mem_of_mem_erase i.prop), dif_neg hne]
        rw [h1, h2, ← Finset.prod_erase_mul active g hi0]
        dsimp only [g, vt]; rw [dif_pos hi0, dif_pos rfl]
      refine ⟨vt, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, by rw [hvt_prod]; exact hp_rng⟩, ?_⟩
      · dsimp only [vt]
        split_ifs with h
        · subst h; exact hp_prod.2
        · exact hp1_pi ⟨i.val, Finset.mem_erase.mpr ⟨h, i.prop⟩⟩
      · refine Prod.ext ?_ ?_
        · funext i; dsimp only [vt]; rw [dif_neg (Finset.mem_erase.mp i.prop).1]
        · dsimp only [vt]; rw [dif_pos rfl]
    · intro vt _
      dsimp only
      have hprod_nat : ∏ i : active, vt i = (∏ i : rest, vt ⟨i.val, Finset.mem_of_mem_erase i.prop⟩) * vt ⟨i0, hi0⟩ := by
        let g : Fin (2 * j) → ℕ := fun i => if h : i ∈ active then vt ⟨i, h⟩ else 1
        have h1 : ∏ i : active, vt i = ∏ i ∈ active, g i := by
          rw [← Finset.prod_attach active g]
          apply Finset.prod_congr rfl; intro i _; dsimp only [g]; rw [dif_pos i.prop]
        have h2 : ∏ i : rest, vt ⟨i.val, Finset.mem_of_mem_erase i.prop⟩ = ∏ i ∈ rest, g i := by
          rw [← Finset.prod_attach rest g]
          apply Finset.prod_congr rfl; intro i _; dsimp only [g]; rw [dif_pos (Finset.mem_of_mem_erase i.prop)]
        rw [h1, h2, ← Finset.prod_erase_mul active g hi0]
        dsimp only [g]; rw [dif_pos hi0]
      have hprod_c : (∏ i : active, (KumchevPart1.hbFactors q H j i.val (vt i) : ℂ)) =
          (∏ i : rest, (KumchevPart1.hbFactors q H j i.val (vt ⟨i.val, Finset.mem_of_mem_erase i.prop⟩) : ℂ)) *
            (KumchevPart1.hbFactors q H j i0 (vt ⟨i0, hi0⟩) : ℂ) := by
        let g : Fin (2 * j) → ℂ := fun i =>
          if h : i ∈ active then (KumchevPart1.hbFactors q H j i (vt ⟨i, h⟩) : ℂ) else 1
        have h1 : ∏ i : active, (KumchevPart1.hbFactors q H j i.val (vt i) : ℂ) = ∏ i ∈ active, g i := by
          rw [← Finset.prod_attach active g]
          apply Finset.prod_congr rfl; intro i _; dsimp only [g]; rw [dif_pos i.prop]
        have h2 : ∏ i : rest, (KumchevPart1.hbFactors q H j i.val (vt ⟨i.val, Finset.mem_of_mem_erase i.prop⟩) : ℂ) =
            ∏ i ∈ rest, g i := by
          rw [← Finset.prod_attach rest g]
          apply Finset.prod_congr rfl; intro i _; dsimp only [g]; rw [dif_pos (Finset.mem_of_mem_erase i.prop)]
        rw [h1, h2, ← Finset.prod_erase_mul active g hi0]
        dsimp only [g]; rw [dif_pos hi0]
      rw [hprod_nat, hprod_c]
  rw [hreindex]
  -- Bound ‖c m‖ ≤ Cmax := W * C0 ^ 9 * N ^ (9 * δ)
  set Cmax : ℝ := W * C0 ^ 9 * (N : ℝ) ^ (9 * δ)
  have hc_bound : ∀ m ∈ Finset.Icc 1 Mti, ‖c m‖ ≤ Cmax := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_le_N : m ≤ N := by
      have hm_le_X' : m ≤ X' :=
        (Finset.mem_Icc.mp hm).2.trans ((min_le_right _ _).trans (Nat.div_le_self X' (M i0)))
      omega
    have hrest_le9 : rest.card ≤ 9 := by
      have hact_le10 : active.card ≤ 10 := by
        have h1 : active.card ≤ (Finset.univ : Finset (Fin (2 * j))).card := Finset.card_le_univ _
        rw [Finset.card_fin] at h1; omega
      rw [Finset.card_erase_of_mem hi0]; omega
    have hterm_le : ∀ wt ∈ Vrest.filter (fun wt => ∏ i : rest, wt i = m),
        ‖∏ i : rest, (KumchevPart1.hbFactors q H j i.val (wt i) : ℂ)‖ ≤ W := by
      intro wt hwt
      have hwt_pi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hwt).1
      rw [norm_prod]
      have h1 : ∏ i : rest, ‖(KumchevPart1.hbFactors q H j i.val (wt i) : ℂ)‖ ≤
          ∏ i : rest, (if i.val.val = j then W else 1) := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro i _
        rw [Complex.norm_real, Real.norm_eq_abs]
        split_ifs with heq
        · have hwi := Finset.mem_Ioc.mp (hwt_pi i)
          have h2M := (hM i.val (Finset.mem_of_mem_erase i.prop)).2
          exact hbFactors_abs_le_log_of_eq q H j N (by omega) i.val heq (wt i) (by omega) (by omega)
        · exact hbFactors_abs_le_one_of_ne q H j i.val heq (wt i)
      refine h1.trans ?_
      have hprod_ite : ∏ i : rest, (if i.val.val = j then W else 1) ≤ W := by
        by_cases hex : ∃ i : rest, i.val.val = j
        · obtain ⟨ij, hij⟩ := hex
          rw [← Finset.mul_prod_erase Finset.univ (fun i : rest => if i.val.val = j then W else 1) (Finset.mem_univ ij)]
          rw [if_pos hij]
          have hrest1 : ∏ i ∈ Finset.univ.erase ij, (if i.val.val = j then W else 1) = 1 := by
            apply Finset.prod_eq_one; intro i hi
            have hne : i ≠ ij := (Finset.mem_erase.mp hi).1
            have hval_ne : i.val.val ≠ j := fun h => hne (Subtype.ext (Fin.ext (by omega)))
            rw [if_neg hval_ne]
          rw [hrest1, mul_one]
        · push_neg at hex
          have h1' : ∏ i : rest, (if i.val.val = j then W else 1) = 1 :=
            Finset.prod_eq_one fun i _ => if_neg (hex i)
          rw [h1']; exact hW_ge1
      exact hprod_ite
    have hcard_le : ((Vrest.filter (fun wt => ∏ i : rest, wt i = m)).card : ℝ) ≤ C0 ^ 9 * (N : ℝ) ^ (9 * δ) := by
      have h1 : (Vrest.filter (fun wt => ∏ i : rest, wt i = m)).card ≤ m.divisors.card ^ rest.card :=
        prod_fiber_card_le_divisors_pow rest (fun i => Finset.Ioc (M i) (2 * M i)) m hm1
      have h2 : (m.divisors.card : ℝ) ≤ C0 * (N : ℝ) ^ δ := by
        have hd := hdiv m hm1
        have hmN : (m : ℝ) ^ δ ≤ (N : ℝ) ^ δ := Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast hm_le_N) hδ.le
        exact hd.trans (mul_le_mul (le_max_right _ _) hmN (by positivity) (by positivity))
      have hbase_ge1 : 1 ≤ C0 * (N : ℝ) ^ δ := one_le_mul_of_one_le_of_one_le hC0 (Real.one_le_rpow hN_ge1 hδ.le)
      calc ((Vrest.filter (fun wt => ∏ i : rest, wt i = m)).card : ℝ)
          ≤ (m.divisors.card : ℝ) ^ rest.card := by exact_mod_cast h1
        _ ≤ (C0 * (N : ℝ) ^ δ) ^ rest.card := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 _
        _ ≤ (C0 * (N : ℝ) ^ δ) ^ 9 := pow_le_pow_right₀ hbase_ge1 hrest_le9
        _ = C0 ^ 9 * ((N : ℝ) ^ δ) ^ (9 : ℕ) := mul_pow _ _ _
        _ = C0 ^ 9 * (N : ℝ) ^ (9 * δ) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ δ) 9, ← Real.rpow_mul hN_pos.le]; push_cast; ring_nf
    calc ‖c m‖
        ≤ ∑ wt ∈ Vrest.filter (fun wt => ∏ i : rest, wt i = m),
            ‖∏ i : rest, (KumchevPart1.hbFactors q H j i.val (wt i) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _wt ∈ Vrest.filter (fun wt => ∏ i : rest, wt i = m), W := Finset.sum_le_sum hterm_le
      _ = ((Vrest.filter (fun wt => ∏ i : rest, wt i = m)).card : ℝ) * W := by simp
      _ ≤ (C0 ^ 9 * (N : ℝ) ^ (9 * δ)) * W := mul_le_mul_of_nonneg_right hcard_le (by linarith)
      _ = Cmax := by dsimp [Cmax]; ring
  -- Check remaining hypotheses of KumchevPart2.typeI_coprime_bound
  have hsmall : (q : ℝ) * ((q : ℝ) * |α - (a_num : ℝ) / (q : ℝ)|) ≤ 1 / 4 := by
    have hα_sub : α - (a_num : ℝ) / (q : ℝ) = β := by dsimp [α]; ring
    rw [hα_sub]
    have hqB : (q : ℝ) ≤ (N : ℝ) ^ (9 / 20 : ℝ) := (le_max_left _ _).trans hB_hi
    have hqNβ : (q : ℝ) * (N : ℝ) * |β| ≤ (N : ℝ) ^ (9 / 20 : ℝ) := (le_max_right _ _).trans hB_hi
    have h1 : (q : ℝ) * ((q : ℝ) * |β|) = ((q : ℝ) * ((q : ℝ) * (N : ℝ) * |β|)) / (N : ℝ) := by
      field_simp [hN_pos.ne']
    rw [h1]
    have h2 : (q : ℝ) * ((q : ℝ) * (N : ℝ) * |β|) ≤ (N : ℝ) ^ (9 / 10 : ℝ) := by
      calc (q : ℝ) * ((q : ℝ) * (N : ℝ) * |β|)
          ≤ (N : ℝ) ^ (9 / 20 : ℝ) * (N : ℝ) ^ (9 / 20 : ℝ) :=
            mul_le_mul hqB hqNβ (by positivity) (by positivity)
        _ = (N : ℝ) ^ (9 / 10 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
    have hN20 : (4 : ℝ) ^ (10 : ℕ) ≤ (N : ℝ) := by
      have h100 : 4 ^ 10 ≤ 2 ^ 100 := by norm_num
      exact_mod_cast h100.trans hN100
    have hN110 : 4 ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
      have := Real.rpow_le_rpow (by positivity) hN20 (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [← Real.rpow_natCast (4 : ℝ) 10, ← Real.rpow_mul (by norm_num)] at this
      norm_num at this; exact this
    calc ((q : ℝ) * ((q : ℝ) * (N : ℝ) * |β|)) / (N : ℝ)
        ≤ (N : ℝ) ^ (9 / 10 : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right h2 hN_pos.le
      _ = 1 / (N : ℝ) ^ (1 / 10 : ℝ) := by
          rw [div_eq_div_iff hN_pos.ne' (Real.rpow_pos_of_pos hN_pos _).ne', one_mul,
            ← Real.rpow_add hN_pos]; norm_num
      _ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hN110
  have huv_len : ∀ m ∈ Finset.Icc 1 Mti, v_hi m - u m ≤ 2 * Lti := fun m _ => by
    have h1 : v_hi m ≤ 2 * M i0 := min_le_left _ _
    have h2 : M i0 ≤ u m := le_max_left _ _
    dsimp [Lti]; omega
  have hw0 : ∀ m ∈ Finset.Icc 1 Mti, ∀ n ∈ Finset.Ioc (u m) (v_hi m), 0 ≤ w n := fun m _ n hn => by
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; have : M i0 ≤ u m := le_max_left _ _; omega
    dsimp only [w]; split_ifs
    · exact Real.log_nonneg (by exact_mod_cast hn1)
    · norm_num
  have hwW : ∀ m ∈ Finset.Icc 1 Mti, ∀ n ∈ Finset.Ioc (u m) (v_hi m), w n ≤ W := fun m _ n hn => by
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; have : M i0 ≤ u m := le_max_left _ _; omega
    have hn2 : n ≤ 2 * N := by
      have := (Finset.mem_Ioc.mp hn).2; have : v_hi m ≤ 2 * M i0 := min_le_left _ _
      have := (hM i0 hi0).2; omega
    dsimp only [w]; split_ifs
    · have hle : Real.log (n : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
        Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hn2)
      dsimp [W]; linarith
    · exact hW_ge1
  have hw_mono : ∀ m ∈ Finset.Icc 1 Mti, ∀ n1 n2,
      n1 ∈ Finset.Ioc (u m) (v_hi m) → n2 ∈ Finset.Ioc (u m) (v_hi m) → n1 ≤ n2 → w n1 ≤ w n2 := by
    intro m _ n1 n2 hn1 _ hle
    have h1 : 1 ≤ n1 := by have := (Finset.mem_Ioc.mp hn1).1; have : M i0 ≤ u m := le_max_left _ _; omega
    dsimp only [w]; split_ifs
    · exact Real.log_le_log (by exact_mod_cast h1) (by exact_mod_cast hle)
    · exact le_rfl
  have hTI := KumchevPart2.typeI_coprime_bound (X := X) (M := Mti) (L := Lti) (q := q)
    (a := a_num) (α := α) (Cmax := Cmax) (W := W) (c := c) (u := u) (v := v_hi) (w := w)
    (by omega) hMti_ge1 hLti_pos hq hcop hML (by positivity) hc_bound (by linarith)
    huv_len hw0 hwW hw_mono hsmall
  dsimp only at hTI
  have hα_sub : α - (a_num : ℝ) / (q : ℝ) = β := by dsimp [α]; ring
  rw [hα_sub] at hTI
  -- Bound each factor in hTI
  set BX : ℝ := max (q : ℝ) ((q : ℝ) * (X : ℝ) * |β|)
  have hBX_ge1 : 1 ≤ BX := le_trans (by exact_mod_cast hq) (le_max_left _ _)
  have hq_le_N : (q : ℝ) ≤ (N : ℝ) := by
    calc (q : ℝ) ≤ B := le_max_left _ _
      _ ≤ (N : ℝ) ^ (9 / 20 : ℝ) := hB_hi
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have hMti_le_N : (Mti : ℝ) ≤ (N : ℝ) := by
    have : Mti ≤ X' := (min_le_right _ _).trans (Nat.div_le_self X' (M i0))
    exact_mod_cast (this.trans hX'N)
  have hlog_max : 1 + Real.log ((max q Mti : ℕ) : ℝ) ≤ W := by
    dsimp [W]
    have hmax_le : ((max q Mti : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      push_cast; exact max_le (by linarith) (by linarith)
    have h1 : Real.log ((max q Mti : ℕ) : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (hq.trans (le_max_left q Mti))) hmax_le
    linarith
  have hdiv_q : (q.divisors.card : ℝ) ≤ C0 * (N : ℝ) ^ δ :=
    (hdiv q hq).trans (mul_le_mul (le_max_right _ _)
      (Real.rpow_le_rpow hq_pos.le hq_le_N hδ.le) (by positivity) (by positivity))
  -- Compare X / BX + Mti + BX ≤ (2^11 + 2) * (N / √B)
  have hN31_le : (N : ℝ) ^ (31 / 40 : ℝ) ≤ (N : ℝ) / Real.sqrt B := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hB_pos)]
    have hsqB : Real.sqrt B ≤ (N : ℝ) ^ (9 / 40 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      calc B ^ (1 / 2 : ℝ) ≤ ((N : ℝ) ^ (9 / 20 : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hB_pos.le hB_hi (by norm_num)
        _ = (N : ℝ) ^ (9 / 40 : ℝ) := by rw [← Real.rpow_mul hN_pos.le]; norm_num
    calc (N : ℝ) ^ (31 / 40 : ℝ) * Real.sqrt B
        ≤ (N : ℝ) ^ (31 / 40 : ℝ) * (N : ℝ) ^ (9 / 40 : ℝ) :=
          mul_le_mul_of_nonneg_left hsqB (by positivity)
      _ = (N : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
  have hX_BX : (X : ℝ) / BX ≤ (N : ℝ) / Real.sqrt B := by
    have hsq_le : Real.sqrt BX ≤ BX := by
      have : BX ≤ BX ^ 2 := by nlinarith
      exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq (by linarith))
    have h1 : (X : ℝ) / BX ≤ (X : ℝ) / Real.sqrt BX :=
      div_le_div_of_nonneg_left hX_pos.le (Real.sqrt_pos.mpr (by linarith)) hsq_le
    exact h1.trans (KumchevPart6.scale_ratio_le (by omega) hXN hq)
  have hBX_le : BX ≤ (N : ℝ) / Real.sqrt B := by
    have hBX_B : BX ≤ B := max_le_max_left _ (by gcongr)
    calc BX ≤ B := hBX_B
      _ ≤ (N : ℝ) ^ (9 / 20 : ℝ) := hB_hi
      _ ≤ (N : ℝ) ^ (31 / 40 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
      _ ≤ (N : ℝ) / Real.sqrt B := hN31_le
  have hMti_le : (Mti : ℝ) ≤ 2 ^ 11 * ((N : ℝ) / Real.sqrt B) := by
    have hP_le_211N : (P : ℝ) ≤ 2 ^ 11 * (N : ℝ) := by
      have hact_le10 : active.card ≤ 10 := by
        have h1 : active.card ≤ (Finset.univ : Finset (Fin (2 * j))).card := Finset.card_le_univ _
        rw [Finset.card_fin] at h1; omega
      have hL_le : (∏ i ∈ active, M i) ≤ X' := by
        have h1 : ∏ i ∈ active, M i ≤ ∏ i : active, v0 i := by
          rw [← Finset.prod_attach active M]
          exact Finset.prod_le_prod' fun i _ => (Finset.mem_Ioc.mp (hv0_pi i)).1.le
        exact h1.trans hv0_rng.2
      have hP_eq : P = 2 ^ active.card * (∏ i ∈ active, M i) := by
        dsimp [P]; rw [Finset.prod_mul_distrib, Finset.prod_const]
      have hP_nat : P ≤ 2 ^ 10 * N := by
        rw [hP_eq]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hact_le10) (hL_le.trans hX'N)
      have : (P : ℝ) ≤ 2 ^ 10 * (N : ℝ) := by exact_mod_cast hP_nat
      linarith
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
    have hMrest_le : (Mrest : ℝ) ≤ (P : ℝ) ^ (31 / 40 : ℝ) := by
      have heq : (Mrest : ℝ) * ((2 * M i0 : ℕ) : ℝ) = (P : ℝ) := by exact_mod_cast hMrest_mul
      have hpos2M : (0 : ℝ) < ((2 * M i0 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * M i0)
      rw [show (Mrest : ℝ) = (P : ℝ) / ((2 * M i0 : ℕ) : ℝ) by rw [eq_div_iff hpos2M.ne']; exact heq]
      calc (P : ℝ) / ((2 * M i0 : ℕ) : ℝ)
          ≤ (P : ℝ) / (P : ℝ) ^ (9 / 40 : ℝ) :=
            div_le_div_of_nonneg_left hP_pos.le (by positivity) hi0_big.le
        _ = (P : ℝ) ^ (31 / 40 : ℝ) := by
            nth_rw 1 [← Real.rpow_one (P : ℝ)]; rw [← Real.rpow_sub hP_pos]; norm_num
    have hP31 : (P : ℝ) ^ (31 / 40 : ℝ) ≤ 2 ^ 11 * (N : ℝ) ^ (31 / 40 : ℝ) := by
      have h1 := Real.rpow_le_rpow hP_pos.le hP_le_211N (by norm_num : (0 : ℝ) ≤ 31 / 40)
      rw [Real.mul_rpow (by norm_num) hN_pos.le] at h1
      have h2 : ((2 : ℝ) ^ (11 : ℕ)) ^ (31 / 40 : ℝ) ≤ (2 : ℝ) ^ (11 : ℕ) := by
        calc ((2 : ℝ) ^ (11 : ℕ)) ^ (31 / 40 : ℝ) ≤ ((2 : ℝ) ^ (11 : ℕ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = (2 : ℝ) ^ (11 : ℕ) := Real.rpow_one _
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    calc (Mti : ℝ) ≤ (Mrest : ℝ) := by exact_mod_cast min_le_left Mrest (X' / M i0)
      _ ≤ (P : ℝ) ^ (31 / 40 : ℝ) := hMrest_le
      _ ≤ 2 ^ 11 * (N : ℝ) ^ (31 / 40 : ℝ) := hP31
      _ ≤ 2 ^ 11 * ((N : ℝ) / Real.sqrt B) := mul_le_mul_of_nonneg_left hN31_le (by norm_num)
  have hsum3 : (X : ℝ) / BX + (Mti : ℝ) + BX ≤ (2 ^ 11 + 2) * ((N : ℝ) / Real.sqrt B) := by linarith
  have hN10 : (N : ℝ) ^ (9 * δ) * (N : ℝ) ^ δ = (N : ℝ) ^ (10 * δ) := by
    rw [← Real.rpow_add hN_pos]; ring_nf
  refine hTI.trans ?_
  calc 240 * Cmax * W * (q.divisors.card : ℝ) * (1 + Real.log ((max q Mti : ℕ) : ℝ)) *
          ((X : ℝ) / BX + (Mti : ℝ) + BX)
      ≤ 240 * Cmax * W * (C0 * (N : ℝ) ^ δ) * W * ((2 ^ 11 + 2) * ((N : ℝ) / Real.sqrt B)) := by
        gcongr
    _ = 240 * C0 ^ 10 * (2 ^ 11 + 2) * ((N : ℝ) ^ (9 * δ) * (N : ℝ) ^ δ) * W ^ 3 * ((N : ℝ) / Real.sqrt B) := by
        dsimp [Cmax]; ring
    _ = 240 * C0 ^ 10 * (2 ^ 11 + 2) * (N : ℝ) ^ (10 * δ) * (1 + Real.log (2 * (N : ℝ))) ^ 3 *
          ((N : ℝ) / Real.sqrt B) := by rw [hN10]

/-- Unified bound for ONE Heath-Brown dyadic box `b : Fin (2 * j) → Option (Fin E)` on `Ioc X X'`. -/
private lemma hb_box_bound (δ : ℝ) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X X' N q H j E : ℕ) (a_num : ℤ) (β : ℝ) (b : Fin (2 * j) → Option (Fin E)),
      2 ^ 100 ≤ N → 2 ^ 48 ≤ X → X < X' → X' ≤ 2 * X → X' ≤ N →
      E = Nat.log 2 N + 1 →
      1 ≤ q → a_num.natAbs.Coprime q → |β| ≤ 1 →
      H = Nat.floor ((2 * (X : ℝ)) ^ (1 / 5 : ℝ)) →
      1 ≤ j → j ≤ 5 →
      let B : ℝ := max (q : ℝ) ((q : ℝ) * (N : ℝ) * |β|)
      B ≤ (N : ℝ) ^ (9 / 20 : ℝ) →
      ‖∑ v ∈ (Fintype.piFinset (fun i => KumchevPart1.dyadBox (b i))).filter
          (fun v => X < ∏ i, v i ∧ ∏ i, v i ≤ X'),
        ((∏ i, KumchevPart1.hbFactors q H j i (v i) : ℝ) : ℂ) *
          KumchevPart2.eChar (((∏ i, v i : ℕ) : ℝ) * ((a_num : ℝ) / (q : ℝ) + β))‖ ≤
        C * (N : ℝ) ^ (930 * δ) * (1 + Real.log (2 * (N : ℝ))) ^ 3 * ((N : ℝ) / Real.sqrt B) := by
  obtain ⟨CTI, hCTI, hTI⟩ := hb_box_typeI_bound δ hδ
  obtain ⟨CNTI, hCNTI, hNTI⟩ := KumchevPart6.box_non_typeI_bound δ hδ hδ4
  refine ⟨max CTI CNTI, lt_of_lt_of_le hCTI (le_max_left _ _), ?_⟩
  intro X X' N q H j E a_num β b hN100 hX48 hXX' hX'2 hX'N hE hq hcop hβ hH hj1 hj5 B hB_hi
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hB_pos : 0 < B := lt_of_lt_of_le hq_pos (le_max_left _ _)
  set W : ℝ := 1 + Real.log (2 * (N : ℝ))
  have hW_ge1 : 1 ≤ W := by
    dsimp [W]; linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N) : (1 : ℝ) ≤ 2 * (N : ℝ))]
  set active : Finset (Fin (2 * j)) := Finset.univ.filter (fun i => (b i).isSome)
  let M (i : Fin (2 * j)) : ℕ := match b i with | none => 1 | some e => 2 ^ e.val
  have hM_props : ∀ i ∈ active, 1 ≤ M i ∧ 2 * M i ≤ 2 * N := by
    intro i hi
    have hsome := (Finset.mem_filter.mp hi).2
    cases hbi : b i with
    | none => simp [hbi] at hsome
    | some e =>
      simp only [M, hbi]
      have h1 : 1 ≤ 2 ^ e.val := Nat.one_le_two_pow
      have h2 : e.val ≤ Nat.log 2 N := by have hlt : e.val < E := e.isLt; omega
      have h3 : 2 ^ e.val ≤ N := (Nat.pow_le_pow_right (by decide) h2).trans (Nat.pow_log_le_self 2 (by omega))
      exact ⟨h1, by omega⟩
  have hdyad_act : ∀ i : active, KumchevPart1.dyadBox (b i.val) = Finset.Ioc (M i.val) (2 * M i.val) := by
    intro i
    have hsome := (Finset.mem_filter.mp i.prop).2
    cases hbi : b i.val with
    | none => simp [hbi] at hsome
    | some e => simp [KumchevPart1.dyadBox, M, hbi]
  have hdyad_inact : ∀ i : Fin (2 * j), i ∉ active → KumchevPart1.dyadBox (b i) = {1} := by
    intro i hi
    have hnone : ¬ (b i).isSome := by simpa [active] using hi
    cases hbi : b i with
    | none => simp [KumchevPart1.dyadBox, hbi]
    | some e => simp [hbi] at hnone
  -- Factor out inactive coordinates (all fixed to 1)
  set Vbox := Fintype.piFinset (fun i : active => Finset.Ioc (M i.val) (2 * M i.val))
  set α : ℝ := (a_num : ℝ) / (q : ℝ) + β
  have hfactor_inact : (∑ v ∈ (Fintype.piFinset (fun i => KumchevPart1.dyadBox (b i))).filter
        (fun v => X < ∏ i, v i ∧ ∏ i, v i ≤ X'),
      ((∏ i, KumchevPart1.hbFactors q H j i (v i) : ℝ) : ℂ) *
        KumchevPart2.eChar (((∏ i, v i : ℕ) : ℝ) * α)) =
      (∏ i ∈ Finset.univ \ active, (KumchevPart1.hbFactors q H j i 1 : ℂ)) *
        ∑ vt ∈ Vbox.filter (fun vt => X < ∏ i : active, vt i ∧ ∏ i : active, vt i ≤ X'),
          (∏ i : active, (KumchevPart1.hbFactors q H j i.val (vt i) : ℂ)) *
            KumchevPart2.eChar (((∏ i : active, vt i : ℕ) : ℝ) * α) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun v _ i => v i.val) ?_ ?_ ?_ ?_
    · intro v hv
      have hv_pi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv).1
      have hv_rng := (Finset.mem_filter.mp hv).2
      have hv1 : ∀ i ∉ active, v i = 1 := fun i hi =>
        Finset.mem_singleton.mp (by rw [← hdyad_inact i hi]; exact hv_pi i)
      have hprod_eq : ∏ i : active, v i.val = ∏ i : Fin (2 * j), v i := by
        rw [Finset.prod_coe_sort active v]
        symm
        rw [← Finset.prod_sdiff (Finset.subset_univ active)]
        have h1 : ∏ i ∈ Finset.univ \ active, v i = 1 :=
          Finset.prod_eq_one fun i hi => hv1 i (Finset.mem_sdiff.mp hi).2
        rw [h1, one_mul]
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, by rw [hprod_eq]; exact hv_rng⟩
      rw [← hdyad_act i]; exact hv_pi i.val
    · intro v1 hv1 v2 hv2 heq
      have hv1_pi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv1).1
      have hv2_pi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv2).1
      funext i
      by_cases hi : i ∈ active
      · exact congrFun heq ⟨i, hi⟩
      · have h1 := Finset.mem_singleton.mp (by rw [← hdyad_inact i hi]; exact hv1_pi i)
        have h2 := Finset.mem_singleton.mp (by rw [← hdyad_inact i hi]; exact hv2_pi i)
        rw [h1, h2]
    · intro vt hvt
      have hvt_pi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hvt).1
      have hvt_rng := (Finset.mem_filter.mp hvt).2
      let v : Fin (2 * j) → ℕ := fun i => if h : i ∈ active then vt ⟨i, h⟩ else 1
      have hprod_eq : ∏ i : Fin (2 * j), v i = ∏ i : active, vt i := by
        rw [← Finset.prod_sdiff (Finset.subset_univ active)]
        have h1 : ∏ i ∈ Finset.univ \ active, v i = 1 :=
          Finset.prod_eq_one fun i hi => by dsimp only [v]; rw [dif_neg (Finset.mem_sdiff.mp hi).2]
        rw [h1, one_mul, ← Finset.prod_attach active v]
        apply Finset.prod_congr rfl; intro i _; dsimp only [v]; rw [dif_pos i.prop]
      refine ⟨v, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, by rw [hprod_eq]; exact hvt_rng⟩, ?_⟩
      · dsimp only [v]
        split_ifs with hi
        · rw [hdyad_act ⟨i, hi⟩]; exact hvt_pi ⟨i, hi⟩
        · rw [hdyad_inact i hi]; exact Finset.mem_singleton_self 1
      · funext i; dsimp only [v]; rw [dif_pos i.prop]
    · intro v hv
      have hv_pi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv).1
      have hv1 : ∀ i ∉ active, v i = 1 := fun i hi =>
        Finset.mem_singleton.mp (by rw [← hdyad_inact i hi]; exact hv_pi i)
      have hprod_eq : ∏ i : active, v i.val = ∏ i : Fin (2 * j), v i := by
        rw [Finset.prod_coe_sort active v]
        symm; rw [← Finset.prod_sdiff (Finset.subset_univ active)]
        rw [Finset.prod_eq_one fun i hi => hv1 i (Finset.mem_sdiff.mp hi).2, one_mul]
      have hhb_eq : ((∏ i : Fin (2 * j), KumchevPart1.hbFactors q H j i (v i) : ℝ) : ℂ) =
          (∏ i ∈ Finset.univ \ active, (KumchevPart1.hbFactors q H j i 1 : ℂ)) *
            ∏ i : active, (KumchevPart1.hbFactors q H j i.val (v i.val) : ℂ) := by
        rw [Complex.ofReal_prod, ← Finset.prod_sdiff (Finset.subset_univ active),
          ← Finset.prod_coe_sort active (fun i => (KumchevPart1.hbFactors q H j i (v i) : ℂ))]
        congr 1
        apply Finset.prod_congr rfl; intro i hi
        rw [hv1 i (Finset.mem_sdiff.mp hi).2]
      rw [hprod_eq, hhb_eq, mul_assoc]
  rw [hfactor_inact, norm_mul]
  have hinact_le1 : ‖∏ i ∈ Finset.univ \ active, (KumchevPart1.hbFactors q H j i 1 : ℂ)‖ ≤ 1 := by
    rw [norm_prod]
    calc ∏ i ∈ Finset.univ \ active, ‖(KumchevPart1.hbFactors q H j i 1 : ℂ)‖
        ≤ ∏ _i ∈ Finset.univ \ active, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => by
            rw [Complex.norm_real, Real.norm_eq_abs]; exact hbFactors_one_abs_le q H j i)
      _ = 1 := Finset.prod_const_one
  refine (mul_le_of_le_one_left (norm_nonneg _) hinact_le1).trans ?_
  -- Case 0a: empty filtered box
  by_cases hne : (Vbox.filter (fun vt => X < ∏ i : active, vt i ∧ ∏ i : active, vt i ≤ X')).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]; positivity
  -- Case 0b: some μ-factor has M i > H (sum vanishes identically)
  by_cases hmu : ∀ i ∈ active, i.val < j → M i ≤ H
  swap
  · push_neg at hmu
    obtain ⟨i_bad, hi_bad, hlt_j, hH_lt⟩ := hmu
    have hzero : ∑ vt ∈ Vbox.filter (fun vt => X < ∏ i : active, vt i ∧ ∏ i : active, vt i ≤ X'),
          (∏ i : active, (KumchevPart1.hbFactors q H j i.val (vt i) : ℂ)) *
            KumchevPart2.eChar (((∏ i : active, vt i : ℕ) : ℝ) * α) = 0 := by
      apply Finset.sum_eq_zero; intro vt hvt
      have hvt_pi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hvt).1
      have hgt_H : H < vt ⟨i_bad, hi_bad⟩ := lt_trans hH_lt (Finset.mem_Ioc.mp (hvt_pi ⟨i_bad, hi_bad⟩)).1
      have hz := hbFactors_mu_eq_zero_of_gt q H j i_bad hlt_j (vt ⟨i_bad, hi_bad⟩) hgt_H
      have hprod0 : ∏ i : active, (KumchevPart1.hbFactors q H j i.val (vt i) : ℂ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ⟨i_bad, hi_bad⟩) (by simp [hz])
      rw [hprod0, zero_mul]
    rw [hzero, norm_zero]; positivity
  -- Dispatch Type I vs Non-Type-I
  set P : ℕ := ∏ i ∈ active, (2 * M i)
  by_cases htype1 : ∃ i0 ∈ active, (P : ℝ) ^ (9 / 40 : ℝ) < ((2 * M i0 : ℕ) : ℝ)
  · have h1 := hTI X X' N q H j a_num β hN100 hX48 hXX' hX'2 hX'N hq hcop hβ hH hj1 hj5 hB_hi
      active M hM_props hmu hne htype1
    refine h1.trans ?_
    have hNpow : (N : ℝ) ^ (10 * δ) ≤ (N : ℝ) ^ (930 * δ) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    have hC_le : CTI ≤ max CTI CNTI := le_max_left _ _
    gcongr
  · push_neg at htype1
    have hact10 : active.card ≤ 10 := by
      have h1 : active.card ≤ (Finset.univ : Finset (Fin (2 * j))).card := Finset.card_le_univ _
      rw [Finset.card_fin] at h1; omega
    obtain ⟨v0, hv0⟩ := hne
    have hv0_pi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv0).1
    have hv0_rng := (Finset.mem_filter.mp hv0).2
    set Lprod : ℕ := ∏ i ∈ active, M i
    have hXP : X < P := by
      have hle : ∏ i : active, v0 i ≤ P :=
        (Finset.prod_le_prod' fun i _ => (Finset.mem_Ioc.mp (hv0_pi i)).2).trans_eq
          (Finset.prod_attach active (fun i => 2 * M i))
      omega
    have hact_ne : active.Nonempty := by
      by_contra hemp
      dsimp [P] at hXP
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hXP
      simp at hXP; omega
    have hnonempty : max Lprod X < min (2 ^ 10 * Lprod) X' := by
      have hL_lt : Lprod < ∏ i : active, v0 i := by
        have hlt : ∏ i : active, M i.val < ∏ i : active, v0 i := by
          obtain ⟨i1, hi1⟩ := hact_ne
          let a1 : active := ⟨i1, hi1⟩
          rw [← Finset.mul_prod_erase Finset.univ (fun i : active => M i.val) (Finset.mem_univ a1),
            ← Finset.mul_prod_erase Finset.univ (fun i : active => v0 i) (Finset.mem_univ a1)]
          have h0 : M a1.val < v0 a1 := (Finset.mem_Ioc.mp (hv0_pi a1)).1
          have hrest_le : ∏ i ∈ Finset.univ.erase a1, M i.val ≤ ∏ i ∈ Finset.univ.erase a1, v0 i :=
            Finset.prod_le_prod' fun i _ => (Finset.mem_Ioc.mp (hv0_pi i)).1.le
          have hrest_pos : 0 < ∏ i ∈ Finset.univ.erase a1, M i.val :=
            Finset.prod_pos fun i _ => (hM_props i.val i.prop).1
          exact Nat.mul_lt_mul_of_lt_of_le' h0 hrest_le hrest_pos
        have hL_att : Lprod = ∏ i : active, M i.val := (Finset.prod_coe_sort active M).symm
        rw [hL_att]; exact hlt
      have hP_le : ∏ i : active, v0 i ≤ 2 ^ 10 * Lprod := by
        have hle : ∏ i : active, v0 i ≤ P :=
          (Finset.prod_le_prod' fun i _ => (Finset.mem_Ioc.mp (hv0_pi i)).2).trans_eq
            (Finset.prod_coe_sort active (fun i => 2 * M i))
        have hP_eq : P = 2 ^ active.card * Lprod := by
          dsimp [P, Lprod]; rw [Finset.prod_mul_distrib, Finset.prod_const]
        exact hle.trans (by rw [hP_eq]; exact Nat.mul_le_mul_right Lprod (Nat.pow_le_pow_right (by decide) hact10))
      exact lt_of_lt_of_le (max_lt hL_lt hv0_rng.1) (le_min hP_le hv0_rng.2)
    let Afun : Fin (2 * j) → ℝ := fun i => if i.val = j then W else 1
    have hA_nn : ∀ i ∈ active, 0 ≤ Afun i := fun i _ => by dsimp only [Afun]; split_ifs <;> linarith
    have ha_le : ∀ i ∈ active, ∀ n ∈ Finset.Ioc (M i) (2 * M i),
        ‖(KumchevPart1.hbFactors q H j i n : ℂ)‖ ≤ Afun i := by
      intro i hi n hn
      rw [Complex.norm_real, Real.norm_eq_abs]
      dsimp only [Afun]; split_ifs with heq
      · have hn' := Finset.mem_Ioc.mp hn
        exact hbFactors_abs_le_log_of_eq q H j N (by omega) i heq n (by have := (hM_props i hi).1; omega)
          (hn'.2.trans (hM_props i hi).2)
      · exact hbFactors_abs_le_one_of_ne q H j i heq n
    have ha_cop : ∀ i ∈ active, ∀ n ∈ Finset.Ioc (M i) (2 * M i), ¬ n.Coprime q →
        (KumchevPart1.hbFactors q H j i n : ℂ) = 0 := fun i _ n _ hnc => by
      simp [hbFactors_eq_zero_of_not_coprime q H j i n hnc]
    have h2 := hNTI active hact10 M (fun i n => (KumchevPart1.hbFactors q H j i n : ℂ)) Afun
      (fun i hi => (hM_props i hi).1) hA_nn ha_le X X' N q a_num β
      (by omega) hXX' hX'2 hX'N hq hcop hβ ha_cop hnonempty hXP htype1 hB_hi
    have hAprod_le : (∏ i ∈ active, Afun i) ≤ W ^ 3 := by
      have hA_le_W : (∏ i ∈ active, Afun i) ≤ W := by
        by_cases hj_mem : (⟨j, by omega⟩ : Fin (2 * j)) ∈ active
        · rw [← Finset.mul_prod_erase active Afun hj_mem]
          have h1 : Afun ⟨j, by omega⟩ = W := by simp [Afun]
          have h2 : ∏ i ∈ active.erase ⟨j, by omega⟩, Afun i = 1 := by
            apply Finset.prod_eq_one; intro i hi
            have hne' : i ≠ ⟨j, by omega⟩ := (Finset.mem_erase.mp hi).1
            have hval : i.val ≠ j := fun h => hne' (Fin.ext h)
            simp [Afun, hval]
          rw [h1, h2, mul_one]
        · have h1 : ∏ i ∈ active, Afun i = 1 := by
            apply Finset.prod_eq_one; intro i hi
            have hval : i.val ≠ j := fun h => by
              have heq : (⟨j, by omega⟩ : Fin (2 * j)) = i := Fin.ext h.symm
              exact hj_mem (heq ▸ hi)
            simp [Afun, hval]
          rw [h1]; exact hW_ge1
      have hW_le_W3 : W ≤ W ^ 3 := by
        calc W = W ^ 1 := (pow_one W).symm
          _ ≤ W ^ 3 := pow_le_pow_right₀ hW_ge1 (by decide)
      exact hA_le_W.trans hW_le_W3
    refine h2.trans ?_
    have hC_le : CNTI ≤ max CTI CNTI := le_max_right _ _
    gcongr

/-- Dyadic interval bound for the coprime von Mangoldt exponential sum on `Ioc X X'`. -/
private lemma dyadic_interval_vonMangoldt_bound (δ : ℝ) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X X' N q : ℕ) (a_num : ℤ) (β : ℝ),
      2 ^ 100 ≤ N → 2 ^ 48 ≤ X → X < X' → X' ≤ 2 * X → X' ≤ N →
      1 ≤ q → a_num.natAbs.Coprime q → |β| ≤ 1 →
      let B : ℝ := max (q : ℝ) ((q : ℝ) * (N : ℝ) * |β|)
      B ≤ (N : ℝ) ^ (9 / 20 : ℝ) →
      ‖∑ n ∈ (Finset.Ioc X X').filter (fun n => n.Coprime q),
        ((Λ : ArithmeticFunction ℝ) n : ℂ) *
          KumchevPart2.eChar ((n : ℝ) * ((a_num : ℝ) / (q : ℝ) + β))‖ ≤
        C * (N : ℝ) ^ (930 * δ) * (1 + Real.log (2 * (N : ℝ))) ^ 13 * ((N : ℝ) / Real.sqrt B) := by
  obtain ⟨Chb, hChb, hHB⟩ := hb_box_bound δ hδ hδ4
  refine ⟨50 * 3 ^ 10 * Chb, by positivity, ?_⟩
  intro X X' N q a_num β hN100 hX48 hXX' hX'2 hX'N hq hcop hβ B hB_hi
  set H : ℕ := Nat.floor ((2 * (X : ℝ)) ^ (1 / 5 : ℝ))
  set E : ℕ := Nat.log 2 N + 1
  set α : ℝ := (a_num : ℝ) / (q : ℝ) + β
  have hX'E : X' ≤ 2 ^ E := hX'N.trans (Nat.lt_pow_succ_log_self (by decide) N).le
  have hH5 : ∀ n ∈ Finset.Ioc X X', n < (H + 1) ^ 5 := by
    intro n hn
    have hn2 : n ≤ 2 * X := (Finset.mem_Ioc.mp hn).2.trans hX'2
    have hlt : (2 * (X : ℝ)) ^ (1 / 5 : ℝ) < (H : ℝ) + 1 := Nat.lt_floor_add_one _
    have hpow : 2 * (X : ℝ) < ((H + 1 : ℕ) : ℝ) ^ (5 : ℕ) := by
      have h1 := pow_lt_pow_left₀ hlt (by positivity) (by decide : 5 ≠ 0)
      rw [← Real.rpow_natCast ((2 * (X : ℝ)) ^ (1 / 5 : ℝ)) 5, ← Real.rpow_mul (by positivity)] at h1
      norm_num at h1; push_cast; exact h1
    have hnat : 2 * X < (H + 1) ^ 5 := by exact_mod_cast hpow
    omega
  -- Apply Heath-Brown (K = 5) and pull the finite sum over j ∈ Icc 1 5 outside
  have hdecomp : (∑ n ∈ (Finset.Ioc X X').filter (fun n => n.Coprime q),
        ((Λ : ArithmeticFunction ℝ) n : ℂ) * KumchevPart2.eChar ((n : ℝ) * α)) =
      ∑ j ∈ Finset.Icc 1 5, (((-1 : ℝ) ^ (j - 1) * (Nat.choose 5 j : ℝ) : ℝ) : ℂ) *
        ∑ n ∈ Finset.Ioc X X',
          ((KumchevPart1.multiConv (KumchevPart1.hbFactors q H j) n : ℝ) : ℂ) *
            KumchevPart2.eChar ((n : ℝ) * α) := by
    rw [Finset.sum_filter]
    have hterm : ∀ n ∈ Finset.Ioc X X',
        (if n.Coprime q then ((Λ : ArithmeticFunction ℝ) n : ℂ) * KumchevPart2.eChar ((n : ℝ) * α) else 0) =
        ∑ j ∈ Finset.Icc 1 5, (((-1 : ℝ) ^ (j - 1) * (Nat.choose 5 j : ℝ) : ℝ) : ℂ) *
          (((KumchevPart1.multiConv (KumchevPart1.hbFactors q H j) n : ℝ) : ℂ) *
            KumchevPart2.eChar ((n : ℝ) * α)) := by
      intro n hn
      by_cases hnc : n.Coprime q
      · rw [if_pos hnc, KumchevPart1.heathBrown_identity H 5 n (hH5 n hn),
          Complex.ofReal_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        rw [KumchevPart1.multiConv_hbFactors q H j hj1, KumchevPart1.coprimeRestrict_apply,
          if_pos hnc, Complex.ofReal_mul, mul_assoc]
      · rw [if_neg hnc]; symm
        apply Finset.sum_eq_zero; intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        rw [KumchevPart1.multiConv_hbFactors q H j hj1, KumchevPart1.coprimeRestrict_apply, if_neg hnc]
        simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _; rw [← Finset.mul_sum]
  rw [hdecomp]
  -- Bound (E + 1) ≤ 3 * (1 + log (2*N))
  set W : ℝ := 1 + Real.log (2 * (N : ℝ))
  have hW_ge1 : 1 ≤ W := by
    dsimp [W]; linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N) : (1 : ℝ) ≤ 2 * (N : ℝ))]
  have hE1_le : ((E + 1 : ℕ) : ℝ) ≤ 3 * W := by
    have hpow2 : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog2 : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      have := Real.log_le_log (by positivity) hpow2
      rwa [Real.log_pow] at this
    have hlog2_lb : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogN_le : Real.log (N : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) (by linarith [show (0 : ℝ) < (N : ℝ) by exact_mod_cast (by omega : 0 < N)])
    have hnat_log : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (2 * (N : ℝ)) := by nlinarith
    dsimp [E, W]; push_cast; linarith
  have hj_bound : ∀ j ∈ Finset.Icc 1 5,
      ‖(((-1 : ℝ) ^ (j - 1) * (Nat.choose 5 j : ℝ) : ℝ) : ℂ) *
        ∑ n ∈ Finset.Ioc X X',
          ((KumchevPart1.multiConv (KumchevPart1.hbFactors q H j) n : ℝ) : ℂ) *
            KumchevPart2.eChar ((n : ℝ) * α)‖ ≤
        10 * 3 ^ 10 * Chb * (N : ℝ) ^ (930 * δ) * W ^ 13 * ((N : ℝ) / Real.sqrt B) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj5 : j ≤ 5 := (Finset.mem_Icc.mp hj).2
    have hcoef_le : ‖(((-1 : ℝ) ^ (j - 1) * (Nat.choose 5 j : ℝ) : ℝ) : ℂ)‖ ≤ 10 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hc : Nat.choose 5 j ≤ 10 := by interval_cases j <;> decide
      exact_mod_cast hc
    rw [norm_mul, KumchevPart1.sum_multiConv_dyadic (by omega) hX'E]
    have hcard_b : (Fintype.card (Fin (2 * j) → Option (Fin E)) : ℝ) ≤ (3 * W) ^ 10 := by
      rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin]
      push_cast
      have hbase_ge1 : (1 : ℝ) ≤ 3 * W := by linarith
      calc ((E : ℝ) + 1) ^ (2 * j)
          ≤ (3 * W) ^ (2 * j) := pow_le_pow_left₀ (by positivity) (by push_cast at hE1_le; exact hE1_le) _
        _ ≤ (3 * W) ^ 10 := pow_le_pow_right₀ hbase_ge1 (by omega)
    have hbox_sum : ‖∑ b : Fin (2 * j) → Option (Fin E),
          ∑ v ∈ (Fintype.piFinset (fun i => KumchevPart1.dyadBox (b i))).filter
              (fun v => X < ∏ i, v i ∧ ∏ i, v i ≤ X'),
            ((∏ i, KumchevPart1.hbFactors q H j i (v i) : ℝ) : ℂ) *
              KumchevPart2.eChar (((∏ i, v i : ℕ) : ℝ) * α)‖ ≤
        (3 * W) ^ 10 * (Chb * (N : ℝ) ^ (930 * δ) * W ^ 3 * ((N : ℝ) / Real.sqrt B)) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ b : Fin (2 * j) → Option (Fin E),
              ‖∑ v ∈ (Fintype.piFinset (fun i => KumchevPart1.dyadBox (b i))).filter
                  (fun v => X < ∏ i, v i ∧ ∏ i, v i ≤ X'),
                ((∏ i, KumchevPart1.hbFactors q H j i (v i) : ℝ) : ℂ) *
                  KumchevPart2.eChar (((∏ i, v i : ℕ) : ℝ) * α)‖
          ≤ ∑ _b : Fin (2 * j) → Option (Fin E),
              (Chb * (N : ℝ) ^ (930 * δ) * W ^ 3 * ((N : ℝ) / Real.sqrt B)) :=
            Finset.sum_le_sum fun b _ =>
              hHB X X' N q H j E a_num β b hN100 hX48 hXX' hX'2 hX'N rfl hq hcop hβ rfl hj1 hj5 hB_hi
        _ = (Fintype.card (Fin (2 * j) → Option (Fin E)) : ℝ) *
              (Chb * (N : ℝ) ^ (930 * δ) * W ^ 3 * ((N : ℝ) / Real.sqrt B)) := by simp
        _ ≤ (3 * W) ^ 10 * (Chb * (N : ℝ) ^ (930 * δ) * W ^ 3 * ((N : ℝ) / Real.sqrt B)) :=
            mul_le_mul_of_nonneg_right hcard_b (by positivity)
    calc ‖(((-1 : ℝ) ^ (j - 1) * (Nat.choose 5 j : ℝ) : ℝ) : ℂ)‖ *
            ‖∑ b : Fin (2 * j) → Option (Fin E), _‖
        ≤ 10 * ((3 * W) ^ 10 * (Chb * (N : ℝ) ^ (930 * δ) * W ^ 3 * ((N : ℝ) / Real.sqrt B))) :=
          mul_le_mul hcoef_le hbox_sum (norm_nonneg _) (by norm_num)
      _ = 10 * 3 ^ 10 * Chb * (N : ℝ) ^ (930 * δ) * W ^ 13 * ((N : ℝ) / Real.sqrt B) := by ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hj_bound).trans ?_)
  have hcard5 : (Finset.Icc 1 5).card = 5 := by decide
  rw [Finset.sum_const, hcard5, nsmul_eq_mul]
  push_cast; ring_nf; exact le_rfl

/-- Bridge from prime sum over `range N` to coprime von Mangoldt sum over `Icc 1 (N - 1)`. -/
private lemma prime_sum_to_coprime_vonMangoldt (N q : ℕ) (α : ℝ) (hN : 2 ≤ N) (hq : 1 ≤ q)
    (hqN : q ≤ N) :
    ‖(∑ p ∈ (Finset.range N).filter Nat.Prime,
        ((Λ : ArithmeticFunction ℝ) p : ℂ) * KumchevPart2.eChar ((p : ℝ) * α)) -
      (∑ n ∈ (Finset.Icc 1 (N - 1)).filter (fun n => n.Coprime q),
        ((Λ : ArithmeticFunction ℝ) n : ℂ) * KumchevPart2.eChar ((n : ℝ) * α))‖ ≤
      Real.log (N : ℝ) + 4 * Real.sqrt (N : ℝ) * (1 + Real.log (2 * (N : ℝ))) ^ 2 := by
  let f : ℕ → ℂ := fun n => ((Λ : ArithmeticFunction ℝ) n : ℂ) * KumchevPart2.eChar ((n : ℝ) * α)
  set Pset := (Finset.range N).filter Nat.Prime
  set Pcop := Pset.filter (fun p => p.Coprime q)
  set Pdiv := Pset.filter (fun p => ¬ p.Coprime q)
  set Cset := (Finset.Icc 1 (N - 1)).filter (fun n => n.Coprime q)
  have hPsub : Pcop ⊆ Cset := by
    intro p hp
    have hp1 := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
    have hp2 := (Finset.mem_filter.mp hp).2
    have hp_ge2 : 2 ≤ p := hp1.2.two_le
    have hp_lt : p < N := Finset.mem_range.mp hp1.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hp2⟩
  have hdiff : (∑ p ∈ Pset, f p) - (∑ n ∈ Cset, f n) =
      (∑ p ∈ Pdiv, f p) - (∑ n ∈ Cset \ Pcop, f n) := by
    have h1 : ∑ p ∈ Pset, f p = (∑ p ∈ Pcop, f p) + (∑ p ∈ Pdiv, f p) :=
      (Finset.sum_filter_add_sum_filter_not Pset (fun p => p.Coprime q) f).symm
    have h2 : ∑ n ∈ Cset, f n = (∑ n ∈ Cset \ Pcop, f n) + (∑ n ∈ Pcop, f n) :=
      (Finset.sum_sdiff hPsub).symm
    rw [h1, h2]; ring
  rw [hdiff]
  -- Bound 1: primes dividing q
  have hdiv_bound : ‖∑ p ∈ Pdiv, f p‖ ≤ Real.log (N : ℝ) := by
    have hsub_pf : Pdiv ⊆ q.primeFactors := by
      intro p hp
      have hp_pr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hnc := (Finset.mem_filter.mp hp).2
      have hdvd : p ∣ q := by
        by_contra hnd; exact hnc ((hp_pr.coprime_iff_not_dvd).mpr hnd)
      exact Nat.mem_primeFactors.mpr ⟨hp_pr, hdvd, by omega⟩
    have hterm : ∀ p ∈ Pdiv, ‖f p‖ ≤ Real.log (p : ℝ) := fun p hp => by
      dsimp only [f]
      rw [norm_mul, KumchevPart2.eChar_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ArithmeticFunction.vonMangoldt_le_log
    have hprod_le : (∏ p ∈ q.primeFactors, (p : ℝ)) ≤ (q : ℝ) := by
      have hdvd : (∏ p ∈ q.primeFactors, p) ∣ q := Nat.prod_primeFactors_dvd q
      have hnat : (∏ p ∈ q.primeFactors, p) ≤ q := Nat.le_of_dvd hq hdvd
      have hcast : (((∏ p ∈ q.primeFactors, p : ℕ) : ℝ)) ≤ (q : ℝ) := by exact_mod_cast hnat
      simpa only [Nat.cast_prod] using hcast
    calc ‖∑ p ∈ Pdiv, f p‖
        ≤ ∑ p ∈ Pdiv, ‖f p‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ Pdiv, Real.log (p : ℝ) := Finset.sum_le_sum hterm
      _ ≤ ∑ p ∈ q.primeFactors, Real.log (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_pf fun p hp _ =>
            Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)
      _ = Real.log (∏ p ∈ q.primeFactors, (p : ℝ)) :=
          (Real.log_prod fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero).symm
      _ ≤ Real.log (q : ℝ) :=
          Real.log_le_log (Finset.prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos) hprod_le
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (by exact_mod_cast hq) (by exact_mod_cast hqN)
  -- Bound 2: proper prime powers p^k < N (k ≥ 2)
  have hpp_bound : ‖∑ n ∈ Cset \ Pcop, f n‖ ≤ 4 * Real.sqrt (N : ℝ) * (1 + Real.log (2 * (N : ℝ))) ^ 2 := by
    set Q := (Cset \ Pcop).filter (fun n => (Λ : ArithmeticFunction ℝ) n ≠ 0)
    have hsum_Q : ∑ n ∈ Cset \ Pcop, f n = ∑ n ∈ Q, f n := by
      symm
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro n _
      split_ifs with h
      · rfl
      · push_neg at h; simp [f, h]
    rw [hsum_Q]
    set Box := (Finset.range (Nat.sqrt N + 1)) ×ˢ (Finset.range (Nat.log 2 N + 1))
    have hQ_sub : Q ⊆ Box.image (fun pk => pk.1 ^ pk.2) := by
      intro n hn
      have hn_diff := (Finset.mem_filter.mp hn).1
      have hne0 := (Finset.mem_filter.mp hn).2
      have hn_C := (Finset.mem_sdiff.mp hn_diff).1
      have hn_notP := (Finset.mem_sdiff.mp hn_diff).2
      have hn_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn_C).1
      have hn_cop := (Finset.mem_filter.mp hn_C).2
      have hn_lt : n < N := by omega
      have hnot_pr : ¬ n.Prime := fun hpr =>
        hn_notP (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn_lt, hpr⟩, hn_cop⟩)
      have hpp : IsPrimePow n := by
        by_contra hnp
        exact hne0 (by simp [ArithmeticFunction.vonMangoldt_apply, hnp])
      rw [isPrimePow_nat_iff] at hpp
      obtain ⟨p, k, hp, hk_pos, hpk⟩ := hpp
      have hk_ge2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        rw [hk1, pow_one] at hpk
        exact hnot_pr (hpk ▸ hp)
      have hp_le : p ≤ Nat.sqrt N := by
        rw [Nat.le_sqrt]
        have h1 : p * p = p ^ 2 := (sq p).symm
        have h2 : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk_ge2
        omega
      have hk_le : k ≤ Nat.log 2 N := by
        have h2k : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        exact Nat.le_log_of_pow_le (by decide) (by omega)
      exact Finset.mem_image.mpr ⟨(p, k),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hpk⟩
    have hQ_card : (Q.card : ℝ) ≤ ((Nat.sqrt N + 1 : ℕ) : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ) := by
      have h1 : Q.card ≤ (Box.image (fun pk => pk.1 ^ pk.2)).card := Finset.card_le_card hQ_sub
      have h2 : (Box.image (fun pk => pk.1 ^ pk.2)).card ≤ Box.card := Finset.card_image_le
      have h3 : Box.card = (Nat.sqrt N + 1) * (Nat.log 2 N + 1) := by
        dsimp [Box]; rw [Finset.card_product, Finset.card_range, Finset.card_range]
      exact_mod_cast (h1.trans (h2.trans_eq h3))
    have hsqrt_le : ((Nat.sqrt N + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      have h1 : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
        have hsq : (Nat.sqrt N : ℝ) ^ 2 ≤ (N : ℝ) := by
          have := Nat.sqrt_le N; rw [sq]; exact_mod_cast this
        exact (Real.sqrt_le_sqrt hsq).trans_eq' (Real.sqrt_sq (Nat.cast_nonneg _)) |>.symm |> fun _ => by
          have := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at this
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        exact (Real.sqrt_one ▸ Real.sqrt_le_sqrt this)
      push_cast; linarith
    have hlog_le : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 2 * (1 + Real.log (2 * (N : ℝ))) := by
      have hpow2 : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlog2 : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
        have := Real.log_le_log (by positivity) hpow2
        rwa [Real.log_pow] at this
      have hlog2_lb : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlogN_le : Real.log (N : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) (by linarith [show (0 : ℝ) < (N : ℝ) by exact_mod_cast (by omega : 0 < N)])
      push_cast; nlinarith
    have hW0 : 0 ≤ 1 + Real.log (2 * (N : ℝ)) := by
      have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N) : (1 : ℝ) ≤ 2 * (N : ℝ))
      linarith
    have hlogN_le_W : Real.log (N : ℝ) ≤ 1 + Real.log (2 * (N : ℝ)) := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have := Real.log_le_log hN_pos (by linarith : (N : ℝ) ≤ 2 * (N : ℝ))
      linarith
    have hterm_Q : ∀ n ∈ Q, ‖f n‖ ≤ 1 + Real.log (2 * (N : ℝ)) := fun n hn => by
      dsimp only [f]
      rw [norm_mul, KumchevPart2.eChar_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hn_C := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hn).1).1
      have hn_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn_C).1
      have h1 : (Λ : ArithmeticFunction ℝ) n ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
      have h2 : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by exact_mod_cast hn_icc.1) (by exact_mod_cast (by omega : n ≤ N))
      linarith
    calc ‖∑ n ∈ Q, f n‖
        ≤ ∑ n ∈ Q, ‖f n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Q, (1 + Real.log (2 * (N : ℝ))) := Finset.sum_le_sum hterm_Q
      _ = (Q.card : ℝ) * (1 + Real.log (2 * (N : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((Nat.sqrt N + 1 : ℕ) : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) * (1 + Real.log (2 * (N : ℝ))) :=
          mul_le_mul_of_nonneg_right hQ_card hW0
      _ ≤ ((2 * Real.sqrt (N : ℝ)) * (2 * (1 + Real.log (2 * (N : ℝ))))) * (1 + Real.log (2 * (N : ℝ))) := by
          gcongr
      _ = 4 * Real.sqrt (N : ℝ) * (1 + Real.log (2 * (N : ℝ))) ^ 2 := by ring
  exact (norm_sub_le _ _).trans (add_le_add hdiv_bound hpp_bound)

/-- Absorb `C * (1 + log (2 * N)) ^ 14` into `N ^ (x1 / 2)` for sufficiently large `N`. -/
private lemma exists_nat_absorb_log14 (C x1 : ℝ) (hC : 0 < C) (hx1 : 0 < x1) :
    ∃ N0 : ℕ, 2 ^ 100 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N →
      C * (1 + Real.log (2 * (N : ℝ))) ^ 14 ≤ (N : ℝ) ^ (x1 / 2) := by
  set ε : ℝ := x1 / 56
  have hε : 0 < ε := by dsimp [ε]; linarith
  set K1 : ℝ := 1 + (2 : ℝ) ^ ε / ε
  have hK1_pos : 0 < K1 := by positivity
  set M0 : ℝ := max 1 (C * K1 ^ 14)
  have hM0_ge1 : 1 ≤ M0 := le_max_left _ _
  set N0 : ℕ := max (2 ^ 100) (Nat.ceil (M0 ^ (4 / x1)))
  refine ⟨N0, le_max_left _ _, ?_⟩
  intro N hN
  have hN100 : 2 ^ 100 ≤ N := (le_max_left _ _).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog_le : 1 + Real.log (2 * (N : ℝ)) ≤ K1 * (N : ℝ) ^ ε := by
    have h1 := Real.log_le_rpow_div (by positivity : 0 ≤ 2 * (N : ℝ)) hε
    rw [Real.mul_rpow (by norm_num) hN_pos.le] at h1
    have h2 : (1 : ℝ) ≤ (N : ℝ) ^ ε := Real.one_le_rpow hN_ge1 hε.le
    calc 1 + Real.log (2 * (N : ℝ))
        ≤ (N : ℝ) ^ ε + ((2 : ℝ) ^ ε * (N : ℝ) ^ ε) / ε := by linarith
      _ = K1 * (N : ℝ) ^ ε := by dsimp [K1]; ring
  have hlog14 : (1 + Real.log (2 * (N : ℝ))) ^ 14 ≤ K1 ^ 14 * (N : ℝ) ^ (x1 / 4) := by
    have h0 : 0 ≤ 1 + Real.log (2 * (N : ℝ)) := by
      linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N) : (1 : ℝ) ≤ 2 * (N : ℝ))]
    calc (1 + Real.log (2 * (N : ℝ))) ^ 14
        ≤ (K1 * (N : ℝ) ^ ε) ^ 14 := pow_le_pow_left₀ h0 hlog_le 14
      _ = K1 ^ 14 * ((N : ℝ) ^ ε) ^ (14 : ℕ) := mul_pow _ _ _
      _ = K1 ^ 14 * (N : ℝ) ^ (x1 / 4) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ ε) 14, ← Real.rpow_mul hN_pos.le]
          dsimp [ε]; push_cast; ring_nf
  have hCK_le : C * K1 ^ 14 ≤ (N : ℝ) ^ (x1 / 4) := by
    have hceil : M0 ^ (4 / x1) ≤ (N : ℝ) := by
      have h1 : Nat.ceil (M0 ^ (4 / x1)) ≤ N := (le_max_right _ _).trans hN
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hpow := Real.rpow_le_rpow (by positivity) hceil (by positivity : 0 ≤ x1 / 4)
    rw [← Real.rpow_mul (by positivity : 0 ≤ M0), show (4 / x1) * (x1 / 4) = 1 by field_simp [hx1.ne'],
      Real.rpow_one] at hpow
    exact (le_max_right 1 (C * K1 ^ 14)).trans hpow
  calc C * (1 + Real.log (2 * (N : ℝ))) ^ 14
      ≤ C * (K1 ^ 14 * (N : ℝ) ^ (x1 / 4)) := mul_le_mul_of_nonneg_left hlog14 hC.le
    _ = (C * K1 ^ 14) * (N : ℝ) ^ (x1 / 4) := by ring
    _ ≤ (N : ℝ) ^ (x1 / 4) * (N : ℝ) ^ (x1 / 4) := mul_le_mul_of_nonneg_right hCK_le (by positivity)
    _ = (N : ℝ) ^ (x1 / 2) := by rw [← Real.rpow_add hN_pos]; ring_nf

end KumchevPart7

theorem Conjectures.Cuts.Taskb3c45caf3d5595f97402902a :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (2 : ℕ) ≤ x4 → ∀ (x8 : ℤ) (x9 : ℝ), (0 : ℕ) < x5 → x5 ^ (2 : ℕ) ≤ x4 → x8.natAbs.Coprime x5 → |x9 - ↑x8 / ↑x5| ≤ (1 : ℝ) / (↑x5 * √↑x4) → ↑x4 ^ (5 / 12 : ℝ) < Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|) → Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|) ≤ ↑x4 ^ (9 / 20 : ℝ) → (2 : ℝ) * ‖∑ x16 ∈ Finset.range x4 with Nat.Prime x16, ↑(ArithmeticFunction.vonMangoldt x16) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x16 * x9) * Complex.I)‖ ≤ ↑x4 ^ x1 * ↑x4 / √(Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|))) := by
  intro x1 hx1
  set δ : ℝ := min (1 / 4 : ℝ) (x1 / 2000)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
  have h930δ : 930 * δ ≤ x1 / 2 := by
    have : δ ≤ x1 / 2000 := min_le_right _ _
    linarith
  obtain ⟨Cdyad, hCdyad, hDYAD⟩ := KumchevPart7.dyadic_interval_vonMangoldt_bound δ hδ hδ4
  set Ctot : ℝ := 2 * (6 + 2 * Cdyad)
  obtain ⟨x3, hx3_100, hx3_absorb⟩ := KumchevPart7.exists_nat_absorb_log14 Ctot x1 (by positivity) hx1
  refine ⟨x3, ?_⟩
  intro N q hNx3 hN2 a_num α hq hq2 hcop happrox _hB_lo hB_hi
  have hN100 : 2 ^ 100 ≤ N := hx3_100.trans hNx3
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hq_ge1 : 1 ≤ q := hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_ge1
  set β : ℝ := α - (a_num : ℝ) / (q : ℝ)
  set B : ℝ := Max.max (q : ℝ) ((q : ℝ) * (N : ℝ) * |β|)
  have hB_pos : 0 < B := lt_of_lt_of_le hq_pos (le_max_left _ _)
  have hβ_le1 : |β| ≤ 1 := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge1
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      have := Real.sqrt_le_sqrt hN_ge1; rwa [Real.sqrt_one] at this
    have hden : (1 : ℝ) ≤ (q : ℝ) * Real.sqrt (N : ℝ) := by nlinarith
    exact happrox.trans (div_le_one_of_le₀ hden (by positivity))
  have hq_le_N : q ≤ N := by
    have h1 : q ≤ q ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right q hq_ge1
    exact h1.trans hq2
  have hN31_le : (N : ℝ) ^ (31 / 40 : ℝ) ≤ (N : ℝ) / Real.sqrt B := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hB_pos)]
    have hsqB : Real.sqrt B ≤ (N : ℝ) ^ (9 / 40 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      calc B ^ (1 / 2 : ℝ) ≤ ((N : ℝ) ^ (9 / 20 : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hB_pos.le hB_hi (by norm_num)
        _ = (N : ℝ) ^ (9 / 40 : ℝ) := by rw [← Real.rpow_mul hN_pos.le]; norm_num
    calc (N : ℝ) ^ (31 / 40 : ℝ) * Real.sqrt B
        ≤ (N : ℝ) ^ (31 / 40 : ℝ) * (N : ℝ) ^ (9 / 40 : ℝ) :=
          mul_le_mul_of_nonneg_left hsqB (by positivity)
      _ = (N : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
  set W : ℝ := 1 + Real.log (2 * (N : ℝ))
  have hW_ge1 : 1 ≤ W := by
    dsimp [W]; linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N) : (1 : ℝ) ≤ 2 * (N : ℝ))]
  -- Match exact complex exponential form with KumchevPart2.eChar
  have hexp_eq : (∑ p ∈ (Finset.range N).filter Nat.Prime,
        ((ArithmeticFunction.vonMangoldt p : ℝ) : ℂ) *
          Complex.exp (((2 : ℝ) * Real.pi * (p : ℝ) * α : ℝ) * Complex.I)) =
      ∑ p ∈ (Finset.range N).filter Nat.Prime,
        ((ArithmeticFunction.vonMangoldt p : ℝ) : ℂ) * KumchevPart2.eChar ((p : ℝ) * α) := by
    apply Finset.sum_congr rfl; intro p _
    unfold KumchevPart2.eChar; congr 3; ring
  rw [hexp_eq]
  -- Step 1: Bridge prime sum to coprime von Mangoldt sum on Icc 1 (N - 1)
  have hbridge := KumchevPart7.prime_sum_to_coprime_vonMangoldt N q α hN2 hq_ge1 hq_le_N
  have hbridge_simp : Real.log (N : ℝ) + 4 * Real.sqrt (N : ℝ) * W ^ 2 ≤
      5 * (N : ℝ) ^ (930 * δ) * W ^ 14 * ((N : ℝ) / Real.sqrt B) := by
    have hsq_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) / Real.sqrt B := by
      rw [Real.sqrt_eq_rpow]
      exact (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num : (1 / 2 : ℝ) ≤ 31 / 40)).trans hN31_le
    have h1_le_NB : 1 ≤ (N : ℝ) / Real.sqrt B :=
      (Real.one_le_rpow hN_ge1 (by norm_num : (0 : ℝ) ≤ 31 / 40)).trans hN31_le
    have hlog_le_W : Real.log (N : ℝ) ≤ W := by
      dsimp [W]; have := Real.log_le_log hN_pos (by linarith : (N : ℝ) ≤ 2 * (N : ℝ)); linarith
    have hW1 : W ≤ W ^ 14 := by calc W = W ^ 1 := (pow_one W).symm
      _ ≤ W ^ 14 := pow_le_pow_right₀ hW_ge1 (by decide)
    have hW2 : W ^ 2 ≤ W ^ 14 := pow_le_pow_right₀ hW_ge1 (by decide)
    have hN930 : 1 ≤ (N : ℝ) ^ (930 * δ) := Real.one_le_rpow hN_ge1 (by positivity)
    have h1 : Real.log (N : ℝ) ≤ 1 * (N : ℝ) ^ (930 * δ) * W ^ 14 * ((N : ℝ) / Real.sqrt B) := by
      calc Real.log (N : ℝ) ≤ W := hlog_le_W
        _ = 1 * 1 * W * 1 := by ring
        _ ≤ 1 * (N : ℝ) ^ (930 * δ) * W ^ 14 * ((N : ℝ) / Real.sqrt B) := by gcongr
    have h2 : 4 * Real.sqrt (N : ℝ) * W ^ 2 ≤ 4 * (N : ℝ) ^ (930 * δ) * W ^ 14 * ((N : ℝ) / Real.sqrt B) := by
      calc 4 * Real.sqrt (N : ℝ) * W ^ 2 = 4 * 1 * W ^ 2 * Real.sqrt (N : ℝ) := by ring
        _ ≤ 4 * (N : ℝ) ^ (930 * δ) * W ^ 14 * ((N : ℝ) / Real.sqrt B) := by gcongr
    linarith
  -- Step 2: Split coprime von Mangoldt sum on Icc 1 (N - 1) at X0 = floor(N^(31/40))
  set X0 : ℕ := Nat.floor ((N : ℝ) ^ (31 / 40 : ℝ))
  have hX0_ge48 : 2 ^ 48 ≤ X0 := by
    apply Nat.le_floor
    have hN100_r : (2 : ℝ) ^ (100 : ℕ) ≤ (N : ℝ) := by exact_mod_cast hN100
    have h1 := Real.rpow_le_rpow (by positivity) hN100_r (by norm_num : (0 : ℝ) ≤ 31 / 40)
    rw [← Real.rpow_natCast (2 : ℝ) 100, ← Real.rpow_mul (by norm_num)] at h1
    have h2 : (2 : ℝ) ^ (48 : ℕ) ≤ (2 : ℝ) ^ ((100 : ℕ) * (31 / 40 : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) 48]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact_mod_cast h2.trans h1
  have hX0_lt_N : X0 < N := by
    have h1 : (X0 : ℝ) ≤ (N : ℝ) ^ (31 / 40 : ℝ) := Nat.floor_le (by positivity)
    have h2 : (N : ℝ) ^ (31 / 40 : ℝ) < (N : ℝ) := by
      nth_rw 2 [← Real.rpow_one (N : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < N)) (by norm_num)
    exact_mod_cast lt_of_le_of_lt h1 h2
  let g : ℕ → ℂ := fun n =>
    ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * KumchevPart2.eChar ((n : ℝ) * α)
  have hsplit_X0 : Finset.Icc 1 (N - 1) = Finset.Icc 1 X0 ∪ Finset.Ioc X0 (N - 1) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj_X0 : Disjoint (Finset.Icc 1 X0) (Finset.Ioc X0 (N - 1)) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
  have hsum_split : (∑ n ∈ (Finset.Icc 1 (N - 1)).filter (fun n => n.Coprime q), g n) =
      (∑ n ∈ (Finset.Icc 1 X0).filter (fun n => n.Coprime q), g n) +
      (∑ n ∈ (Finset.Ioc X0 (N - 1)).filter (fun n => n.Coprime q), g n) := by
    rw [hsplit_X0, Finset.filter_union, Finset.sum_union (hdisj_X0.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  -- Step 2a: Small n ≤ X0 trivial bound
  have hsmall_bound : ‖∑ n ∈ (Finset.Icc 1 X0).filter (fun n => n.Coprime q), g n‖ ≤
      1 * (N : ℝ) ^ (930 * δ) * W ^ 14 * ((N : ℝ) / Real.sqrt B) := by
    have h1 : ‖∑ n ∈ (Finset.Icc 1 X0).filter (fun n => n.Coprime q), g n‖ ≤ (X0 : ℝ) * W := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ (Finset.Icc 1 X0).filter (fun n => n.Coprime q), ‖g n‖
          ≤ ∑ _n ∈ (Finset.Icc 1 X0).filter (fun n => n.Coprime q), W := by
            apply Finset.sum_le_sum; intro n hn
            have hn' := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
            dsimp only [g]
            rw [norm_mul, KumchevPart2.eChar_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            have hle1 : (ArithmeticFunction.vonMangoldt n : ℝ) ≤ Real.log (n : ℝ) :=
              ArithmeticFunction.vonMangoldt_le_log
            have hle2 : Real.log (n : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
              Real.log_le_log (by exact_mod_cast hn'.1) (by exact_mod_cast (by omega : n ≤ 2 * N))
            dsimp [W]; linarith
        _ = (((Finset.Icc 1 X0).filter (fun n => n.Coprime q)).card : ℝ) * W := by simp
        _ ≤ (X0 : ℝ) * W := by
            apply mul_le_mul_of_nonneg_right _ (by linarith)
            have hc : ((Finset.Icc 1 X0).filter (fun n => n.Coprime q)).card ≤ X0 := by
              calc ((Finset.Icc 1 X0).filter (fun n => n.Coprime q)).card
                  ≤ (Finset.Icc 1 X0).card := Finset.card_filter_le _ _
                _ = X0 := by rw [Nat.card_Icc]; omega
            exact_mod_cast hc
    have hX0_NB : (X0 : ℝ) ≤ (N : ℝ) / Real.sqrt B := (Nat.floor_le (by positivity)).trans hN31_le
    have hN930 : 1 ≤ (N : ℝ) ^ (930 * δ) := Real.one_le_rpow hN_ge1 (by positivity)
    have hW14 : W ≤ W ^ 14 := by calc W = W ^ 1 := (pow_one W).symm
      _ ≤ W ^ 14 := pow_le_pow_right₀ hW_ge1 (by decide)
    calc ‖∑ n ∈ (Finset.Icc 1 X0).filter (fun n => n.Coprime q), g n‖
        ≤ (X0 : ℝ) * W := h1
      _ = 1 * 1 * W * (X0 : ℝ) := by ring
      _ ≤ 1 * (N : ℝ) ^ (930 * δ) * W ^ 14 * ((N : ℝ) / Real.sqrt B) := by gcongr
  -- Step 2b: Dyadic decomposition of Ioc X0 (N - 1)
  have hlarge_bound : ‖∑ n ∈ (Finset.Ioc X0 (N - 1)).filter (fun n => n.Coprime q), g n‖ ≤
      (2 * Cdyad) * (N : ℝ) ^ (930 * δ) * W ^ 14 * ((N : ℝ) / Real.sqrt B) := by
    set Mdyad : ℕ := Nat.log 2 N + 1
    let dyadI (m : ℕ) : Finset ℕ :=
      (Finset.Ioc (X0 * 2 ^ m) (min (2 * (X0 * 2 ^ m)) (N - 1))).filter (fun n => n.Coprime q)
    have hdyad_eq : (Finset.Ioc X0 (N - 1)).filter (fun n => n.Coprime q) =
        (Finset.range Mdyad).biUnion dyadI := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_range, dyadI]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, hnc⟩
        set q0 := (n - 1) / X0
        have hq0_ge1 : 1 ≤ q0 := Nat.div_pos (by omega) (by omega)
        have hq0_le : q0 ≤ N := (Nat.div_le_self _ _).trans (by omega)
        set m := Nat.log 2 q0
        have hm_lt : m < Mdyad := Nat.lt_succ_of_le (Nat.log_mono_right hq0_le)
        refine ⟨m, hm_lt, ⟨?_, le_min ?_ hhi⟩, hnc⟩
        · have h1 : 2 ^ m ≤ q0 := Nat.pow_log_le_self 2 (by omega)
          have h2 : X0 * q0 ≤ n - 1 := Nat.mul_div_le (n - 1) X0
          have h3 : X0 * 2 ^ m ≤ X0 * q0 := Nat.mul_le_mul_left X0 h1
          omega
        · have h1 : q0 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) q0
          have h2 : n - 1 < X0 * (q0 + 1) := Nat.lt_mul_div_succ (n - 1) (by omega)
          have h3 : X0 * (q0 + 1) ≤ X0 * 2 ^ (m + 1) := Nat.mul_le_mul_left X0 (by omega)
          have h4 : X0 * 2 ^ (m + 1) = 2 * (X0 * 2 ^ m) := by rw [pow_succ]; ring
          omega
      · rintro ⟨m, _, ⟨hlo, hhi⟩, hnc⟩
        have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have : X0 ≤ X0 * 2 ^ m := Nat.le_mul_of_pos_right X0 h2m
        exact ⟨⟨by omega, (le_trans hhi (min_le_right _ _))⟩, hnc⟩
    have hdyad_disj : Set.PairwiseDisjoint (Finset.range Mdyad : Set ℕ) dyadI := by
      intro m1 _ m2 _ hne
      change Disjoint (dyadI m1) (dyadI m2)
      rw [Finset.disjoint_left]; intro n hn1 hn2
      have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn1).1
      have h2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn2).1
      have h1u : n ≤ 2 * (X0 * 2 ^ m1) := h1.2.trans (min_le_left _ _)
      have h2u : n ≤ 2 * (X0 * 2 ^ m2) := h2.2.trans (min_le_left _ _)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hp : 2 ^ (m1 + 1) ≤ 2 ^ m2 := Nat.pow_le_pow_right (by decide) hlt
        have : 2 * (X0 * 2 ^ m1) ≤ X0 * 2 ^ m2 := by
          calc 2 * (X0 * 2 ^ m1) = X0 * 2 ^ (m1 + 1) := by rw [pow_succ]; ring
            _ ≤ X0 * 2 ^ m2 := Nat.mul_le_mul_left X0 hp
        omega
      · have hp : 2 ^ (m2 + 1) ≤ 2 ^ m1 := Nat.pow_le_pow_right (by decide) hgt
        have : 2 * (X0 * 2 ^ m2) ≤ X0 * 2 ^ m1 := by
          calc 2 * (X0 * 2 ^ m2) = X0 * 2 ^ (m2 + 1) := by rw [pow_succ]; ring
            _ ≤ X0 * 2 ^ m1 := Nat.mul_le_mul_left X0 hp
        omega
    rw [hdyad_eq, Finset.sum_biUnion hdyad_disj]
    have hm_bound : ∀ m ∈ Finset.range Mdyad,
        ‖∑ n ∈ dyadI m, g n‖ ≤ Cdyad * (N : ℝ) ^ (930 * δ) * W ^ 13 * ((N : ℝ) / Real.sqrt B) := by
      intro m _
      set Xm := X0 * 2 ^ m
      set Xm' := min (2 * Xm) (N - 1)
      by_cases hlt : Xm < Xm'
      · have hXm48 : 2 ^ 48 ≤ Xm := hX0_ge48.trans (Nat.le_mul_of_pos_right X0 Nat.one_le_two_pow)
        have hα_eq : α = (a_num : ℝ) / (q : ℝ) + β := by dsimp [β]; ring
        have hstep := hDYAD Xm Xm' N q a_num β hN100 hXm48 hlt (min_le_left _ _)
          ((min_le_right _ _).trans (Nat.sub_le N 1)) hq_ge1 hcop hβ_le1 hB_hi
        simpa only [dyadI, g, hα_eq] using hstep
      · have hempty : Finset.Ioc Xm Xm' = ∅ := Finset.Ioc_eq_empty_of_le (by omega)
        have : dyadI m = ∅ := by dsimp [dyadI]; rw [hempty]; simp
        rw [this, Finset.sum_empty, norm_zero]; positivity
    have hMdyad_le : (Mdyad : ℝ) ≤ 2 * W := by
      have hpow2 : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlog2 : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
        have := Real.log_le_log (by positivity) hpow2
        rwa [Real.log_pow] at this
      have hlog2_lb : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlogN_le : Real.log (N : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
        Real.log_le_log hN_pos (by linarith)
      dsimp [Mdyad, W]; push_cast; nlinarith
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hm_bound).trans ?_)
    calc ∑ _m ∈ Finset.range Mdyad, (Cdyad * (N : ℝ) ^ (930 * δ) * W ^ 13 * ((N : ℝ) / Real.sqrt B))
        = (Mdyad : ℝ) * (Cdyad * (N : ℝ) ^ (930 * δ) * W ^ 13 * ((N : ℝ) / Real.sqrt B)) := by simp
      _ ≤ (2 * W) * (Cdyad * (N : ℝ) ^ (930 * δ) * W ^ 13 * ((N : ℝ) / Real.sqrt B)) :=
          mul_le_mul_of_nonneg_right hMdyad_le (by positivity)
      _ = (2 * Cdyad) * (N : ℝ) ^ (930 * δ) * W ^ 14 * ((N : ℝ) / Real.sqrt B) := by ring
  -- Combine all bounds and absorb into N^x1
  have hprime_norm : ‖∑ p ∈ (Finset.range N).filter Nat.Prime,
        ((ArithmeticFunction.vonMangoldt p : ℝ) : ℂ) * KumchevPart2.eChar ((p : ℝ) * α)‖ ≤
      (6 + 2 * Cdyad) * (N : ℝ) ^ (930 * δ) * W ^ 14 * ((N : ℝ) / Real.sqrt B) := by
    have htri : ‖∑ p ∈ (Finset.range N).filter Nat.Prime,
          ((ArithmeticFunction.vonMangoldt p : ℝ) : ℂ) * KumchevPart2.eChar ((p : ℝ) * α)‖ ≤
        ‖(∑ p ∈ (Finset.range N).filter Nat.Prime,
            ((ArithmeticFunction.vonMangoldt p : ℝ) : ℂ) * KumchevPart2.eChar ((p : ℝ) * α)) -
          (∑ n ∈ (Finset.Icc 1 (N - 1)).filter (fun n => n.Coprime q), g n)‖ +
        ‖∑ n ∈ (Finset.Icc 1 (N - 1)).filter (fun n => n.Coprime q), g n‖ := by
      have := norm_add_le ((∑ p ∈ (Finset.range N).filter Nat.Prime,
            ((ArithmeticFunction.vonMangoldt p : ℝ) : ℂ) * KumchevPart2.eChar ((p : ℝ) * α)) -
          (∑ n ∈ (Finset.Icc 1 (N - 1)).filter (fun n => n.Coprime q), g n))
        (∑ n ∈ (Finset.Icc 1 (N - 1)).filter (fun n => n.Coprime q), g n)
      rwa [sub_add_cancel] at this
    have hcop_norm : ‖∑ n ∈ (Finset.Icc 1 (N - 1)).filter (fun n => n.Coprime q), g n‖ ≤
        (1 + 2 * Cdyad) * (N : ℝ) ^ (930 * δ) * W ^ 14 * ((N : ℝ) / Real.sqrt B) := by
      rw [hsum_split]
      have := (norm_add_le _ _).trans (add_le_add hsmall_bound hlarge_bound)
      linarith
    have h1 := hbridge.trans hbridge_simp
    linarith
  have habs := hx3_absorb N hNx3
  have hN930_le : (N : ℝ) ^ (930 * δ) ≤ (N : ℝ) ^ (x1 / 2) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 h930δ
  calc (2 : ℝ) * ‖∑ p ∈ (Finset.range N).filter Nat.Prime,
          ((ArithmeticFunction.vonMangoldt p : ℝ) : ℂ) * KumchevPart2.eChar ((p : ℝ) * α)‖
      ≤ (2 : ℝ) * ((6 + 2 * Cdyad) * (N : ℝ) ^ (930 * δ) * W ^ 14 * ((N : ℝ) / Real.sqrt B)) :=
        mul_le_mul_of_nonneg_left hprime_norm (by norm_num)
    _ = (Ctot * W ^ 14) * (N : ℝ) ^ (930 * δ) * ((N : ℝ) / Real.sqrt B) := by dsimp [Ctot]; ring
    _ ≤ (N : ℝ) ^ (x1 / 2) * (N : ℝ) ^ (x1 / 2) * ((N : ℝ) / Real.sqrt B) := by
        gcongr
    _ = (N : ℝ) ^ x1 * (N : ℝ) / Real.sqrt B := by
        rw [← Real.rpow_add hN_pos, show x1 / 2 + x1 / 2 = x1 by ring, mul_div_assoc]
