import Mathlib

-- child 1 en: Bound the number of distinct column types by an exponent controlled by the density of distinct rows in the rank-dimensional Boolean cube.
-- child 1 zh: 用秩维布尔立方体中不同行型的密度，控制不同列型数上界的指数。
-- child 2 en: Prove the rectangle bound when both distinct row and column counts lie strictly between the small-type and high-density thresholds.
-- child 2 zh: 当行型数与列型数均严格介于少型阈值与高密度阈值之间时，证明矩形面积和误差界。

set_option maxHeartbeats 3500000 in
theorem Conjectures.Cuts.Cut87763078ae5c82856b70b943
    (h₁ : ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), 0 < n →
      (∀ i j, M i j = 0 ∨ M i j = 1) →
      ∃ k : ℕ, (k+1) * (Finset.univ.image M.row).card^2 ≤ 4 * (2^M.rank)^2 ∧
        (Finset.univ.image M.col).card ≤ (2 * (M.rank+1))^k)
    (h₂ : ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
    0 < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) → 1 ≤ M.rank →
    M.rank^2 < m → m ≤ 2^M.rank →
    (2 : ℝ)^((M.rank : ℝ)^(49999/100000 : ℝ)) < ((Finset.univ.image M.row).card : ℝ) →
    ((Finset.univ.image M.row).card : ℝ) * (M.rank : ℝ)^(1/5 : ℝ) < ((2^M.rank : ℕ) : ℝ) →
    (2 : ℝ)^((M.rank : ℝ)^(49999/100000 : ℝ)) < ((Finset.univ.image M.col).card : ℝ) →
    ((Finset.univ.image M.col).card : ℝ) * (M.rank : ℝ)^(1/5 : ℝ) < ((2^M.rank : ℕ) : ℝ) →
    ∃ (I : Finset (Fin m)) (J : Finset (Fin n)) (v : ℝ), (v = 0 ∨ v = 1) ∧
    4 * (M.rank + 1) * ((I.product J).filter (fun p => M p.1 p.2 ≠ v)).card ≤ I.card * J.card ∧
    (m : ℝ) * n ≤ (I.card : ℝ) * J.card *
      (2 : ℝ) ^ (C * (M.rank : ℝ) ^ (49999 / 100000 : ℝ))) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x7 : Fin x2) (x8 : Fin x3), x4 x7 x8 = (0 : ℝ) ∨ x4 x7 x8 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → x4.rank ^ (2 : ℕ) < x2 → x2 ≤ (2 : ℕ) ^ x4.rank → ∃ (x11 : Finset (Fin x2)) (x12 : Finset (Fin x3)) (x13 : ℝ), (x13 = (0 : ℝ) ∨ x13 = (1 : ℝ)) ∧ (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x14 ∈ x11.product x12 | x4 x14.1 x14.2 ≠ x13}.card ≤ x11.card * x12.card ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  classical
  have rectangle_of_column_types {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
      (hn : 0 < n) (hbool : ∀ i j, M i j = 0 ∨ M i j = 1) :
      ∃ (I : Finset (Fin m)) (J : Finset (Fin n)) (v : ℝ),
        (v = 0 ∨ v = 1) ∧ (∀ i ∈ I, ∀ j ∈ J, M i j = v) ∧
        m * n ≤ I.card * J.card * (2 * (Finset.univ.image M.col).card) := by
    classical
    let types := Finset.univ.image M.col
    let copies (c : Fin m → ℝ) := Finset.univ.filter (fun j => M.col j = c)
    have types_ne : types.Nonempty :=
      ⟨M.col ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    obtain ⟨c, hc, hmax⟩ := types.exists_max_image (fun t => (copies t).card) types_ne
    have hsize : n ≤ types.card * (copies c).card := by
      calc
        n = ∑ t ∈ types, (copies t).card := by
          simpa [types, copies] using Finset.card_eq_sum_card_image M.col Finset.univ
        _ ≤ ∑ _t ∈ types, (copies c).card := Finset.sum_le_sum hmax
        _ = _ := by simp
    obtain ⟨j₀, _, heq⟩ := Finset.mem_image.mp hc
    have hbinary (i : Fin m) : c i = 0 ∨ c i = 1 := by
      simpa [← heq] using hbool i j₀
    let Z := Finset.univ.filter (fun i => c i = 0)
    let O := (Finset.univ : Finset (Fin m)) \ Z
    have hpart : O.card + Z.card = m := by
      simpa [O, Z] using
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun i => c i = 0) Finset.univ)
    have majority : ∃ (I : Finset (Fin m)) (v : ℝ),
        (v = 0 ∨ v = 1) ∧ (∀ i ∈ I, c i = v) ∧ m ≤ 2 * I.card := by
      by_cases hZ : m ≤ 2 * Z.card
      · exact ⟨Z, 0, Or.inl rfl, fun _ hi => (Finset.mem_filter.mp hi).2, hZ⟩
      · refine ⟨O, 1, Or.inr rfl, ?_, by omega⟩
        intro i hi
        exact (hbinary i).resolve_left fun h => (Finset.mem_sdiff.mp hi).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    obtain ⟨I, v, hv, hI, hbig⟩ := majority
    refine ⟨I, copies c, v, hv, ?_, ?_⟩
    · intro i hi j hj
      exact (congrFun (Finset.mem_filter.mp hj).2 i).trans (hI i hi)
    · convert Nat.mul_le_mul hbig hsize using 1
      unfold types
      ring
  have no_errors {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
      {I : Finset (Fin m)} {J : Finset (Fin n)} {v : ℝ}
      (hmono : ∀ i ∈ I, ∀ j ∈ J, M i j = v) :
      ((I.product J).filter (fun p => M p.1 p.2 ≠ v)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
    exact not_not_intro (hmono _ hi _ hj)
  have rectangle_of_column_entropy {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
      (hn : 0 < n) (hbool : ∀ i j, M i j = 0 ∨ M i j = 1) (hr : 1 ≤ M.rank)
      (k : ℕ) (htypes : (Finset.univ.image M.col).card ≤ (2 * (M.rank + 1)) ^ k)
      (D : ℝ) (hD : 0 ≤ D)
      (hentropy : (k : ℝ) * Real.log (2 * ((M.rank : ℝ) + 1)) ≤
        D * (M.rank : ℝ) ^ (49999 / 100000 : ℝ)) :
      ∃ (I : Finset (Fin m)) (J : Finset (Fin n)) (v : ℝ),
        (v = 0 ∨ v = 1) ∧ (∀ i ∈ I, ∀ j ∈ J, M i j = v) ∧
        m * n ≤ I.card * J.card * (2 * (Finset.univ.image M.col).card) ∧
        ((I.product J).filter (fun p => M p.1 p.2 ≠ v)).card = 0 ∧
        4 * (M.rank + 1) * ((I.product J).filter (fun p => M p.1 p.2 ≠ v)).card ≤
          I.card * J.card ∧
        (m : ℝ) * n ≤ (I.card : ℝ) * J.card *
          (2 : ℝ) ^ ((4 * (D + 1)) * (M.rank : ℝ) ^ (49999 / 100000 : ℝ)) := by
    classical
    obtain ⟨I, J, v, hv, hmono, ha⟩ := rectangle_of_column_types M hn hbool
    have hzero := no_errors hmono
    refine ⟨I, J, v, hv, hmono, ha, hzero, by rw [hzero, Nat.mul_zero]; exact Nat.zero_le _, ?_⟩
    let t := (M.rank : ℝ) ^ (49999 / 100000 : ℝ)
    let base := 2 * ((M.rank : ℝ) + 1)
    have hr1 : 1 ≤ (M.rank : ℝ) := by exact_mod_cast hr
    have ht : 1 ≤ t := Real.one_le_rpow hr1 (by norm_num)
    have ht0 : 0 ≤ t := by linarith
    have hb : 0 < base := by dsimp [base]; positivity
    have htypes' : (((Finset.univ.image M.col).card : ℕ) : ℝ) ≤ base^k := by
      dsimp [base]
      exact_mod_cast htypes
    have hfactor : 2 * base^k ≤ (2 : ℝ) ^ ((4 * (D + 1)) * t) := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_mul two_ne_zero (pow_pos hb k).ne', Real.log_pow, Real.log_rpow (by norm_num)]
      calc
        Real.log 2 + (k : ℝ) * Real.log base ≤ 1 + D * t :=
          by exact add_le_add (by linarith [Real.log_two_lt_d9]) hentropy
        _ ≤ (4 * (D + 1) * t) * (1/2 : ℝ) := by nlinarith [mul_nonneg hD ht0]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (by positivity)
    have ha' : (m : ℝ) * n ≤ (I.card : ℝ) * J.card *
        (2 * (((Finset.univ.image M.col).card : ℕ) : ℝ)) := by exact_mod_cast ha
    exact ha'.trans (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left htypes' (by norm_num : (0 : ℝ) ≤ 2)).trans hfactor)
      (by positivity))
  have support_upper {r k d : ℕ} (hr : 1 ≤ r)
      (hs : (k+1)*d^2 ≤ 4*(2^r)^2)
      (hdens : (↑(2^r : ℕ) : ℝ) ≤ (d : ℝ)*(r : ℝ)^(1/5 : ℝ)) :
      (k : ℝ) ≤ 4*(r : ℝ)^(2/5 : ℝ) := by
    push_cast at hdens
    have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have dpos : (0 : ℝ) < d := by
      by_contra! hn
      have hz : (d : ℝ) = 0 := le_antisymm hn (by positivity)
      rw [hz, zero_mul] at hdens
      exact (not_le_of_gt (by positivity)) hdens
    have hs' : ((k:ℝ)+1)*(d:ℝ)^2 ≤ 4*((2:ℝ)^r)^2 := by exact_mod_cast hs
    have eqpow : ((r:ℝ)^(1/5:ℝ))^2 = (r:ℝ)^(2/5:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hrpos.le]
      norm_num
    apply le_of_mul_le_mul_right (a := (d:ℝ)^2) _ (by positivity)
    calc
      (k:ℝ)*(d:ℝ)^2 ≤ ((k:ℝ)+1)*(d:ℝ)^2 := by gcongr; linarith
      _ ≤ 4*((2:ℝ)^r)^2 := hs'
      _ ≤ 4*((d:ℝ)*(r:ℝ)^(1/5:ℝ))^2 := by gcongr
      _ = 4*(r:ℝ)^(2/5:ℝ)*(d:ℝ)^2 := by rw [mul_pow, eqpow]; ring
  have entropy_upper {r k : ℕ} (hr : 1 ≤ r)
      (hk : (k : ℝ) ≤ 4*(r : ℝ)^(2/5 : ℝ)) :
      (k : ℝ)*Real.log (2*((r : ℝ)+1)) ≤ 64*(r : ℝ)^(49999/100000 : ℝ) := by
    have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
    have hp : (0:ℝ) < r := by linarith
    have power1 : (1:ℝ) ≤ (r:ℝ)^(1/12:ℝ) := Real.one_le_rpow hr' (by norm_num)
    have lr := Real.log_le_rpow_div hp.le (show (0:ℝ)<1/12 by norm_num)
    have l4 := Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)
    have logbound : Real.log (2*((r:ℝ)+1)) ≤ 16*(r:ℝ)^(1/12:ℝ) := by
      calc
        _ ≤ Real.log (4*(r:ℝ)) := Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 4 + Real.log (r:ℝ) := Real.log_mul (by norm_num) hp.ne'
        _ ≤ _ := by linarith
    have logpos : 0 ≤ Real.log (2*((r:ℝ)+1)) := Real.log_nonneg (by linarith)
    calc
      _ ≤ (4*(r:ℝ)^(2/5:ℝ))*(16*(r:ℝ)^(1/12:ℝ)) := by gcongr
      _ = 64*((r:ℝ)^(2/5:ℝ)*(r:ℝ)^(1/12:ℝ)) := by ring
      _ = 64*(r:ℝ)^((2/5:ℝ)+1/12) := by rw [Real.rpow_add hp]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.rpow_le_rpow_of_exponent_le hr'
        norm_num
  let rowTypes {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
    (Finset.univ.image M.row).card
  let rectangle {m n : ℕ} (C : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) : Prop :=
    ∃ (I : Finset (Fin m)) (J : Finset (Fin n)) (v : ℝ), (v = 0 ∨ v = 1) ∧
      4 * (M.rank + 1) * ((I.product J).filter (fun p => M p.1 p.2 ≠ v)).card ≤ I.card * J.card ∧
      (m : ℝ) * n ≤ (I.card : ℝ) * J.card *
        (2 : ℝ) ^ (C * (M.rank : ℝ) ^ (49999 / 100000 : ℝ))
  have low_rows {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m)
      (hb : ∀ i j, M i j = 0 ∨ M i j = 1) (hr : 1 ≤ M.rank)
      (hsmall : (rowTypes M : ℝ) ≤ (2 : ℝ)^((M.rank : ℝ)^(49999/100000 : ℝ))) :
      ∃ (I : Finset (Fin m)) (J : Finset (Fin n)) (v : ℝ), (v = 0 ∨ v = 1) ∧
        (∀ i ∈ I, ∀ j ∈ J, M i j = v) ∧
        ((I.product J).filter (fun p => M p.1 p.2 ≠ v)).card = 0 ∧
        4 * (M.rank + 1) * ((I.product J).filter (fun p => M p.1 p.2 ≠ v)).card ≤ I.card * J.card ∧
        (m : ℝ) * n ≤ (I.card : ℝ) * J.card *
          (2 : ℝ) ^ (2 * (M.rank : ℝ) ^ (49999 / 100000 : ℝ)) := by
    obtain ⟨J, I, v, hv, hmono, ha⟩ := rectangle_of_column_types M.transpose hm
      (fun j i => hb i j)
    have mono : ∀ i ∈ I, ∀ j ∈ J, M i j = v := fun i hi j hj => hmono j hj i hi
    have hz : ((I.product J).filter (fun p => M p.1 p.2 ≠ v)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp
      obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
      exact not_not_intro (mono _ hi _ hj)
    have area : m * n ≤ I.card * J.card * (2 * rowTypes M) := by
      change n * m ≤ J.card * I.card * (2 * rowTypes M) at ha
      simpa only [Nat.mul_comm n m, Nat.mul_comm J.card I.card] using ha
    have area' : (m : ℝ) * n ≤ (I.card : ℝ)*J.card*(2*(rowTypes M : ℝ)) := by exact_mod_cast area
    let t := (M.rank : ℝ)^(49999/100000 : ℝ)
    have hr' : 1 ≤ (M.rank : ℝ) := by exact_mod_cast hr
    have ht : 1 ≤ t := Real.one_le_rpow hr' (by norm_num)
    have hfactor : 2 * (rowTypes M : ℝ) ≤ (2 : ℝ) ^ (2 * t) := by
      calc
        _ ≤ 2 ^ (1 : ℝ) * (2 : ℝ) ^ t := by
          simpa using mul_le_mul_of_nonneg_left hsmall (by norm_num : (0 : ℝ) ≤ 2)
        _ = (2 : ℝ) ^ (1+t) := (Real.rpow_add (by norm_num) _ _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    exact ⟨I,J,v,hv,mono,hz,by rw [hz]; simp,area'.trans
      (mul_le_mul_of_nonneg_left hfactor (by positivity))⟩
  have rectangle_mono {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {C D : ℝ}
      (h : rectangle C M) (hCD : C ≤ D) : rectangle D M := by
    obtain ⟨I,J,v,hv,herr,harea⟩ := h
    refine ⟨I,J,v,hv,herr,harea.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  let denseEndpoint : Prop :=
    ∀ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ), 0 < m → 0 < n →
      (∀ i j, M i j = 0 ∨ M i j = 1) → 1 ≤ M.rank →
      ((2^M.rank : ℕ) : ℝ) ≤ (rowTypes M : ℝ) * (M.rank : ℝ)^(1/5 : ℝ) → rectangle 260 M
  have endpoint_or_interval (high : denseEndpoint) {m n : ℕ}
      (M : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m) (hn : 0 < n)
      (hb : ∀ i j, M i j = 0 ∨ M i j = 1) (hr : 1 ≤ M.rank) :
      rectangle 260 M ∨
        ((2 : ℝ)^((M.rank : ℝ)^(49999/100000 : ℝ)) < (rowTypes M : ℝ) ∧
         (rowTypes M : ℝ) * (M.rank : ℝ)^(1/5 : ℝ) < ((2^M.rank : ℕ) : ℝ)) := by
    by_cases hlow : (rowTypes M : ℝ) ≤ (2 : ℝ)^((M.rank : ℝ)^(49999/100000 : ℝ))
    · obtain ⟨I,J,v,hv,_,_,herr,harea⟩ := low_rows M hm hb hr hlow
      exact Or.inl (rectangle_mono (C := 2) ⟨I,J,v,hv,herr,harea⟩ (by norm_num))
    by_cases hhigh : ((2^M.rank : ℕ) : ℝ) ≤ (rowTypes M : ℝ) * (M.rank : ℝ)^(1/5 : ℝ)
    · exact Or.inl (high M hm hn hb hr hhigh)
    exact Or.inr ⟨lt_of_not_ge hlow, lt_of_not_ge hhigh⟩
  have rectangle_of_transpose {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {C : ℝ}
      (h : rectangle C M.transpose) : rectangle C M := by
    obtain ⟨J,I,v,hv,herr,harea⟩ := h
    have heq : ((I.product J).filter (fun p => M p.1 p.2 ≠ v)).card =
        ((J.product I).filter (fun p => M.transpose p.1 p.2 ≠ v)).card := by
      apply Finset.card_bij (fun p _ => p.swap)
      · intro p hp
        obtain ⟨hp, hvp⟩ := Finset.mem_filter.mp hp
        obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj, hi⟩, hvp⟩
      · intro p _ q _ h
        exact Prod.swap_injective h
      · intro q hq
        refine ⟨q.swap, ?_, Prod.swap_swap q⟩
        obtain ⟨hq, hvq⟩ := Finset.mem_filter.mp hq
        obtain ⟨hj, hi⟩ := Finset.mem_product.mp hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hvq⟩
    refine ⟨I,J,v,hv,?_,?_⟩
    · rw [heq]
      simpa only [Matrix.rank_transpose, Nat.mul_comm J.card I.card] using herr
    · simpa only [Matrix.rank_transpose, mul_comm (n : ℝ) (m : ℝ),
        mul_comm (J.card : ℝ) (I.card : ℝ)] using harea
  have high : denseEndpoint := by
    intro m n M _hm hn hb hr hd
    obtain ⟨k, hs, hc⟩ := h₁ m n M hn hb
    have he := entropy_upper hr (support_upper hr hs hd)
    obtain ⟨I, J, v, hv, _, _, _, herr, ha⟩ :=
      rectangle_of_column_entropy M hn hb hr k hc 64 (by norm_num) he
    exact ⟨I, J, v, hv, herr, by convert ha using 1; norm_num⟩
  obtain ⟨C, _, hmid⟩ := h₂
  refine ⟨max 260 C, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 260) (le_max_left _ _), ?_⟩
  intro m n M hm hn hb hr hrm hmr
  obtain hrow | ⟨hrlow, hrhigh⟩ := endpoint_or_interval high M hm hn hb hr
  · exact rectangle_mono hrow (le_max_left _ _)
  have hrt : 1 ≤ M.transpose.rank := by simpa only [Matrix.rank_transpose] using hr
  obtain hcol | ⟨hclow, hchigh⟩ := endpoint_or_interval high M.transpose hn hm (fun j i => hb i j) hrt
  · exact rectangle_mono (rectangle_of_transpose hcol) (le_max_left _ _)
  rw [Matrix.rank_transpose] at hclow hchigh
  exact rectangle_mono (hmid m n M hm hn hb hr hrm hmr hrlow hrhigh hclow hchigh) (le_max_right _ _)
