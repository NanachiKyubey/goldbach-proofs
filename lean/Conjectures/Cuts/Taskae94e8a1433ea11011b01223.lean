import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

private def levels (b : ℕ) (D : Finset ℕ) (j : ℕ) : Finset ℕ :=
  (range (b^j)).filter (fun n => (b.digits n).all (fun d => decide (d ∈ D)) = true)

private theorem growth {b : ℕ} (hb : 2 ≤ b) {D : Finset ℕ} (hDb : D ⊆ range b)
    (hD : 2 ≤ D.card) (j : ℕ) :
    2*(levels b D j).card ≤ (levels b D (j+1)).card ∧
    (levels b D (j+1)).card ≤ b*(levels b D j).card := by
  have bpos : 0 < b := by omega
  let S := levels b D j
  let T := levels b D (j+1)
  have low : (D ×ˢ S).card ≤ T.card := by
    apply card_le_card_of_injOn (fun z : ℕ × ℕ => z.1+b*z.2)
    · rintro ⟨d,q⟩ hz
      obtain ⟨hd,hq⟩ := mem_product.mp hz
      have hd' := mem_range.mp (hDb hd)
      obtain ⟨hq',hqok⟩ := mem_filter.mp hq
      have hlt : q < b^j := mem_range.mp hq'
      have hmul := Nat.mul_le_mul_left b (show q+1 ≤ b^j from hlt)
      rw [Nat.mul_succ] at hmul
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (by change d+b*q < b^(j+1); rw [pow_succ']; omega),?_⟩
      change (b.digits (d+b*q)).all _ = true
      by_cases zero : d=0 ∧ q=0
      · simp [zero.1,zero.2]
      · rw [Nat.digits_add b (by omega) d q hd' (by tauto)]
        simpa [hd] using hqok
    · rintro ⟨d,q⟩ hm ⟨e,v⟩ hn heq
      have hd := mem_range.mp (hDb (mem_product.mp hm).1)
      have he := mem_range.mp (hDb (mem_product.mp hn).1)
      change d+b*q = e+b*v at heq
      have hdEq : d=e := by
        simpa [Nat.mod_eq_of_lt hd,Nat.mod_eq_of_lt he] using congrArg (fun x => x % b) heq
      subst e
      have hv := Nat.eq_of_mul_eq_mul_left bpos (Nat.add_left_cancel heq)
      simp [hv]
  have high : T.card ≤ (range b ×ˢ S).card := by
    apply card_le_card_of_injOn (fun n : ℕ => (n % b,n/b))
    · intro n hn
      obtain ⟨hn',hok⟩ := mem_filter.mp hn
      have hlt : n < b^(j+1) := mem_range.mp hn'
      refine mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ bpos),mem_filter.mpr ⟨?_,?_⟩⟩
      · exact mem_range.mpr ((Nat.div_lt_iff_lt_mul bpos).mpr (by simpa [pow_succ] using hlt))
      · by_cases hz : n = 0
        · simp [hz]
        · rw [Nat.digits_eq_cons_digits_div (by omega : 1 < b) hz] at hok
          simpa only [List.all_cons,Bool.and_eq_true] using ((Bool.and_eq_true _ _).mp hok).2
    · intro n _ m _ h
      have he := congrArg (fun z : ℕ × ℕ => z.1+b*z.2) h
      simpa only [Nat.mod_add_div] using he
  rw [card_product] at low
  rw [card_product,card_range] at high
  exact ⟨(Nat.mul_le_mul_right _ hD).trans low,high⟩

theorem Conjectures.Cuts.Taskae94e8a1433ea11011b01223 : (∀ (x1 : ℕ),   (2 : ℕ) ≤ x1 →     ∀ x3 ⊆ Finset.range x1,       (2 : ℕ) ≤ x3.card →         ∃ (x6 : ℝ),           (0 : ℝ) < x6 ∧             ∃ (x7 : ℕ),               ∀ x8 ≥ x7,                 have x10 : ℕ := Nat.log x1 x8 / (2 : ℕ);                 have x11 : ℕ := x1 ^ x10;                 have x12 : ℕ → Bool := fun (x12 : ℕ) => (x1.digits x12).all fun (x13 : ℕ) => Decidable.decide (x13 ∈ x3);                 have x13 : ℕ → ℕ := fun (x13 : ℕ) => if x12 x13 = Bool.true then (if (0 : ℕ) < x13 ∧ x13 ≤ x8 then (1 : ℕ) else (0 : ℕ)) + if (x1.digits x13).length = x10 ∨ (0 : ℕ) ∈ x3 then {x14 ∈ Finset.Icc (1 : ℕ) ((x8 - x13) / x11) | x12 x14 = Bool.true}.card else (0 : ℕ) else (0 : ℕ);                 ∀ x14 ∈ Finset.range x11, ↑(x13 x14) ≤ x6 * √↑(∑ x16 ∈ Finset.range x11, x13 x16)) := by
  intro b hb D hDb hD
  refine ⟨2*((b:ℝ)^2+1),by positivity,b^2,?_⟩
  intro X hX k P ok W r hr
  let A := levels b D
  let R := A k \ A (k-1)
  let total := ∑ s ∈ range P, W s
  have hx : 0 < X := (pow_pos (by omega : 0 < b) 2).trans_le hX
  have hlog := (Nat.le_log_iff_pow_le (by omega : 1 < b) hx.ne').mpr hX
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hp : 0 < P := by dsimp [P]; positivity
  have pp : P^2 ≤ X := by
    dsimp only [P]
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by omega) (by dsimp [k]; omega)).trans (Nat.pow_log_le_self b hx.ne')
  have xUpper : X < b^(k+2)*P := by
    dsimp only [P]
    rw [← pow_add]
    apply Nat.lt_pow_of_log_lt (by omega)
    dsimp [k]
    omega
  have zeroA (j : ℕ) : 0 ∈ A j := mem_filter.mpr ⟨mem_range.mpr (pow_pos (by omega) _),by simp⟩
  have ha : 1 ≤ (A k).card := card_pos.mpr ⟨0,zeroA k⟩
  have prev : A (k-1) ⊆ A k := by
    intro n hn
    obtain ⟨hbnd,hd⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hbnd).trans_le
      (Nat.pow_le_pow_right (by omega) (by omega))),hd⟩
  have hdouble : 2*(A (k-1)).card ≤ (A k).card := by
    simpa only [show k-1+1=k by omega] using (growth hb hDb hD (k-1)).1
  have hlen : (A k).card ≤ 2*R.card := by
    have h := card_sdiff_of_subset prev
    change R.card = (A k).card - (A (k-1)).card at h
    omega
  let Q := fun s : ℕ => (Icc 1 ((X-s)/P)).filter (fun q => ok q = true)
  have wLower (s : ℕ) (hs : s ∈ R) : (A k).card ≤ W s := by
    obtain ⟨hsK,hsPrev⟩ := mem_sdiff.mp hs
    obtain ⟨hlt,hOk⟩ := mem_filter.mp hsK
    have hltP : s < P := mem_range.mp hlt
    have hnot : b^(k-1) ≤ s := by
      by_contra! h
      exact hsPrev (mem_filter.mpr ⟨mem_range.mpr h,hOk⟩)
    have hspos : 0 < s := (pow_pos (by omega : 0 < b) _).trans_le hnot
    have hPX : P ≤ X := calc
      P = P^1 := (pow_one P).symm
      _ ≤ P^2 := Nat.pow_le_pow_right hp (by decide)
      _ ≤ X := pp
    have hsLen : (b.digits s).length = k := by
      have hle := (Nat.digits_length_le_iff (by omega : 1 < b) s).mpr hltP
      have hge := (Nat.lt_digits_length_iff (by omega : 1 < b) s).mpr hnot
      omega
    have hcut : P-1 ≤ (X-s)/P := by
      apply (Nat.le_div_iff_mul_le hp).mpr
      have hid : (P-1)*P+P=P^2 := by
        rw [← Nat.succ_mul, show (P-1).succ=P by omega, sq]
      omega
    have hsub : (A k).erase 0 ⊆ Q s := by
      intro q hq
      obtain ⟨hq0,hqA⟩ := mem_erase.mp hq
      obtain ⟨hqR,hqD⟩ := mem_filter.mp hqA
      have hqp : q < P := mem_range.mp hqR
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hqD⟩
    have hcard := card_le_card hsub
    rw [card_erase_of_mem (zeroA k)] at hcard
    change (A k).card ≤ (if ok s = true then (if 0 < s ∧ s ≤ X then 1 else 0) +
      (if (b.digits s).length = k ∨ 0 ∈ D then (Q s).card else 0) else 0)
    have hok : ok s = true := hOk
    rw [ite_eq_left hok,ite_eq_left ⟨hspos, hltP.le.trans hPX⟩,ite_eq_left (Or.inl hsLen)]
    omega
  have subR : R ⊆ range P := fun s hs => (mem_filter.mp (mem_sdiff.mp hs).1).1
  have htot : R.card*(A k).card ≤ total := by
    calc
      _ = ∑ _s ∈ R, (A k).card := by simp
      _ ≤ ∑ s ∈ R, W s := sum_le_sum wLower
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg subR (fun _ _ _ => Nat.zero_le _)
  have hsquare : (A k).card^2 ≤ 2*total := by
    calc
      _ ≤ (2*R.card)*(A k).card := by simpa [sq] using Nat.mul_le_mul_right (A k).card hlen
      _ ≤ _ := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 htot
  have sqrtCap : ((A k).card:ℝ) ≤ 2*Real.sqrt (total:ℝ) := by
    have hcast : ((A k).card:ℝ)^2 ≤ 2*(total:ℝ) := by exact_mod_cast hsquare
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg total), Real.sqrt_nonneg (total:ℝ), (Nat.cast_nonneg total : (0:ℝ) ≤ total)]
  have hsub : Q r ⊆ A (k+2) := by
    intro x hxQ
    obtain ⟨hxI,hxD⟩ := mem_filter.mp hxQ
    have hxcut := (mem_Icc.mp hxI).2
    have upper := (Nat.div_lt_iff_lt_mul hp).mpr ((Nat.sub_le X r).trans_lt xUpper)
    exact mem_filter.mpr ⟨mem_range.mpr (hxcut.trans_lt upper),hxD⟩
  have boundQ := card_le_card hsub
  have hstep : (A (k+2)).card ≤ b^2*(A k).card := by
    calc
      _ ≤ b*(A (k+1)).card := (growth hb hDb hD (k+1)).2
      _ ≤ b*(b*(A k).card) := Nat.mul_le_mul_left b (growth hb hDb hD k).2
      _ = _ := by ring
  have boundW : W r ≤ (1+b^2)*(A k).card := by
    have hu : W r ≤ 1+(Q r).card := by
      change (if ok r = true then (if 0 < r ∧ r ≤ X then 1 else 0) +
        (if (b.digits r).length = k ∨ 0 ∈ D then (Q r).card else 0) else 0) ≤ _
      split_ifs <;> omega
    rw [Nat.add_mul, Nat.one_mul]
    omega
  calc
    (W r:ℝ) ≤ (1+(b:ℝ)^2)*((A k).card:ℝ) := by exact_mod_cast boundW
    _ ≤ (1+(b:ℝ)^2)*(2*Real.sqrt (total:ℝ)) := mul_le_mul_of_nonneg_left sqrtCap (by positivity)
    _ = _ := by ring
