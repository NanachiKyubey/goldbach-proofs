import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Positivity

open Finset

-- child 1 zh: 可比较的类型重数层保留总质量的固定秩依赖比例。
-- child 1 en: A layer of comparable type multiplicities retains a rank-dependent share of the total.
-- child 2 zh: 两个维数都不大于二的 R 次方的无权布尔矩阵核心。
-- child 2 en: The unweighted Boolean matrix core with both dimensions at most two to the R.
set_option maxHeartbeats 1800000 in
theorem Conjectures.Cuts.Cut765c05a2c4e9e804a8aaaf5f
    (hLayer : ∀ R t : ℕ, 1 ≤ R → 0 < t → t ≤ 2^R → ∀ w : Fin t → ℕ,
      (∀ i, 0 < w i) → ∃ S : Finset (Fin t), S.Nonempty ∧ ∃ h : ℝ, 0 < h ∧
        (∀ i ∈ S, h < (w i : ℝ) ∧ (w i : ℝ) ≤ 2*h) ∧
        (∑ i : Fin t, (w i : ℝ)) ≤ (2*((R : ℝ)+1)) * ∑ i ∈ S, (w i : ℝ))
    (hCore : ∃ C : ℝ, 0 < C ∧ ∀ R k l : ℕ, 1000 ≤ R → 0 < k → 0 < l →
      k ≤ 2^R → l ≤ 2^R → ∀ B : Matrix (Fin k) (Fin l) ℝ,
      (∀ i j, B i j = 0 ∨ B i j = 1) → B.rank ≤ R →
      ∃ S : Finset (Fin k), ∃ T : Finset (Fin l), ∃ d : ℝ,
        (∀ i ∈ S, ∀ j ∈ T, B i j = d) ∧
        (k : ℝ)*(l : ℝ) ≤ (S.card : ℝ)*(T.card : ℝ) *
          Real.rpow 2 (C * Real.rpow (R : ℝ) (49999/100000 : ℝ))) :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x7 : Fin x2) (x8 : Fin x3), x4 x7 x8 = (0 : ℝ) ∨ x4 x7 x8 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → (1000 : ℕ) ≤ x4.rank → ∃ (x10 : Finset (Fin x2)) (x11 : Finset (Fin x3)) (x12 : ℝ), (∀ x13 ∈ x10, ∀ x15 ∈ x11, x4 x13 x15 = x12) ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x10.card : ℝ) * (↑x11.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
  classical
  have rowBound (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
      (hb : ∀ i j, A i j = 0 ∨ A i j = 1) :
      ((Finset.univ : Finset (Fin m)).image (fun i => A i)).card ≤ 2 ^ A.rank := by
    classical
    obtain ⟨b, hbcol, hbspan, _⟩ :=
      Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range A.col)
    let c : Fin (Module.finrank ℝ (Submodule.span ℝ (Set.range A.col))) → Fin n :=
      fun k => Classical.choose (hbcol k)
    have hc : ∀ k, A.col (c k) = b k :=
      fun k => Classical.choose_spec (hbcol k)
    let S : Finset (Fin n → ℝ) :=
      (Finset.univ : Finset (Fin m)).image (fun i => A i)
    let encode (x : S) :
        Fin (Module.finrank ℝ (Submodule.span ℝ (Set.range A.col))) → Bool :=
      fun k => decide (x.1 (c k) = 1)
    have hencode : Function.Injective encode := by
      intro x y hxy
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.property
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp y.property
      apply Subtype.ext
      rw [← hi, ← hj]
      funext q
      have hcoords : ∀ k, b k i = b k j := by
        intro k
        rw [← hc k]
        change A i (c k) = A j (c k)
        have hk := congrFun hxy k
        change decide (x.1 (c k) = 1) = decide (y.1 (c k) = 1) at hk
        rw [← hi, ← hj] at hk
        have hiff : A i (c k) = 1 ↔ A j (c k) = 1 := decide_eq_decide.mp hk
        by_cases hi1 : A i (c k) = 1
        · exact hi1.trans (hiff.mp hi1).symm
        · exact ((hb i (c k)).resolve_right hi1).trans
            ((hb j (c k)).resolve_right (fun hj1 => hi1 (hiff.mpr hj1))).symm
      have hq : A.col q ∈ Submodule.span ℝ (Set.range b) := by
        rw [hbspan]
        exact Submodule.subset_span (Set.mem_range_self q)
      change A.col q i = A.col q j
      refine Submodule.span_induction (p := fun v _ => v i = v j) ?_ ?_ ?_ ?_ hq
      · rintro v ⟨k, rfl⟩
        exact hcoords k
      · rfl
      · intro v w hv hw hv' hw'
        change v i + w i = v j + w j
        rw [hv', hw']
      · intro a v hv hv'
        change a * v i = a * v j
        rw [hv']
    have hcard := Fintype.card_le_of_injective encode hencode
    change S.card ≤ 2 ^ A.rank
    rw [Matrix.rank_eq_finrank_span_cols]
    simpa only [Fintype.card_coe, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin] using hcard
  have fitTypes (R N k : ℕ) (hR : 1 ≤ R) (hN : 0 < N)
      (hk : k ≤ 2 ^ R) (code : Fin N → Fin k)
      (onto : Function.Surjective code) :
      ∃ q : ℕ, 0 < q ∧ q ≤ 2 ^ R ∧ ∃ e : Fin q → Fin k,
        ∀ S : Finset (Fin q), ∃ U : Finset (Fin N),
          (∀ i ∈ U, ∃ j ∈ S, code i = e j) ∧
          (N : ℝ) * (S.card : ℝ) ≤
            4 * ((R : ℝ) + 1) * (q : ℝ) * (U.card : ℝ) := by
    let w : Fin k → ℕ := fun a =>
      ((univ : Finset (Fin N)).filter (fun i => code i = a)).card
    have hkpos : 0 < k :=
      lt_of_le_of_lt (Nat.zero_le (code ⟨0, hN⟩).val) (code ⟨0, hN⟩).isLt
    have hwpos : ∀ a : Fin k, 0 < w a := by
      intro a
      obtain ⟨i, hi⟩ := onto a
      change 0 < ((univ : Finset (Fin N)).filter (fun i => code i = a)).card
      exact Finset.card_pos.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have htotal_nat : (∑ a : Fin k, w a) = N := by
      simpa [w] using
        (Finset.sum_card_fiberwise_eq_card_filter
          (univ : Finset (Fin N)) (univ : Finset (Fin k)) code)
    have htotal : (∑ a : Fin k, (w a : ℝ)) = (N : ℝ) := by
      rw [← Nat.cast_sum, htotal_nat]
    obtain ⟨T, hT, h, _hh, hband, hmass⟩ :=
      hLayer R k hR hkpos hk w hwpos
    have hTbound : T.card ≤ 2 ^ R := by
      calc
        T.card ≤ Fintype.card (Fin k) := Finset.card_le_univ T
        _ = k := Fintype.card_fin k
        _ ≤ 2 ^ R := hk
    have hupper : (∑ a ∈ T, (w a : ℝ)) ≤ (T.card : ℝ) * (2 * h) := by
      calc
        (∑ a ∈ T, (w a : ℝ)) ≤ ∑ _a ∈ T, (2 * h) :=
          Finset.sum_le_sum (fun a ha => (hband a ha).2)
        _ = (T.card : ℝ) * (2 * h) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    have hNupper : (N : ℝ) ≤ 4 * ((R : ℝ) + 1) * (T.card : ℝ) * h := by
      calc
        (N : ℝ) = ∑ a : Fin k, (w a : ℝ) := htotal.symm
        _ ≤ (2 * ((R : ℝ) + 1)) * ∑ a ∈ T, (w a : ℝ) := hmass
        _ ≤ (2 * ((R : ℝ) + 1)) * ((T.card : ℝ) * (2 * h)) :=
          mul_le_mul_of_nonneg_left hupper (by positivity)
        _ = 4 * ((R : ℝ) + 1) * (T.card : ℝ) * h := by ring
    let e : Fin T.card → Fin k := fun j => (T.equivFin.symm j).val
    have he_mem : ∀ j : Fin T.card, e j ∈ T :=
      fun j => (T.equivFin.symm j).property
    have he_inj : Function.Injective e := by
      intro a b hab
      apply T.equivFin.symm.injective
      exact Subtype.ext hab
    refine ⟨T.card, Finset.card_pos.mpr hT, hTbound, e, ?_⟩
    intro S
    let U : Finset (Fin N) := univ.filter (fun i => code i ∈ S.image e)
    refine ⟨U, ?_, ?_⟩
    · intro i hi
      have himage : code i ∈ S.image e := (Finset.mem_filter.mp hi).2
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp himage
      exact ⟨j, hj, hji.symm⟩
    · have hUnat : U.card = ∑ j ∈ S, w (e j) := by
        calc
          U.card = ∑ a ∈ S.image e, w a := by
            simpa only [U, w] using
              (Finset.sum_card_fiberwise_eq_card_filter
                (univ : Finset (Fin N)) (S.image e) code).symm
          _ = ∑ j ∈ S, w (e j) := Finset.sum_image he_inj.injOn
      have hUreal : (∑ j ∈ S, (w (e j) : ℝ)) = (U.card : ℝ) := by
        rw [← Nat.cast_sum, hUnat]
      have hUlower : (S.card : ℝ) * h ≤ (U.card : ℝ) := by
        calc
          (S.card : ℝ) * h = ∑ _j ∈ S, h := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ j ∈ S, (w (e j) : ℝ) :=
            Finset.sum_le_sum (fun j _hj => (hband (e j) (he_mem j)).1.le)
          _ = (U.card : ℝ) := hUreal
      calc
        (N : ℝ) * (S.card : ℝ) ≤
            (4 * ((R : ℝ) + 1) * (T.card : ℝ) * h) * (S.card : ℝ) :=
          mul_le_mul_of_nonneg_right hNupper (Nat.cast_nonneg _)
        _ = (4 * ((R : ℝ) + 1) * (T.card : ℝ)) * ((S.card : ℝ) * h) := by
          ring
        _ ≤ 4 * ((R : ℝ) + 1) * (T.card : ℝ) * (U.card : ℝ) :=
          mul_le_mul_of_nonneg_left hUlower (by positivity)
  have absorb (R : ℕ) (hR : 1000 ≤ R) (C : ℝ) :
      (4 * ((R : ℝ) + 1)) ^ 2 *
          (2 : ℝ) ^ (C * (R : ℝ) ^ (49999 / 100000 : ℝ)) ≤
        (2 : ℝ) ^ ((C + 6 + 8 / Real.log 2) *
          (R : ℝ) ^ (49999 / 100000 : ℝ)) := by
    have hRone : (1 : ℝ) ≤ (R : ℝ) :=
      Nat.one_le_cast.mpr (le_trans (by decide : 1 ≤ 1000) hR)
    have hRpos : 0 < (R : ℝ) :=
      lt_of_lt_of_le (by norm_num) hRone
    have hpoly : (4 * ((R : ℝ) + 1)) ^ 2 ≤ 64 * (R : ℝ) ^ 2 := by
      nlinarith only [hRone, sq_nonneg ((R : ℝ) - 1)]
    have hlogtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpower : 1 ≤ (R : ℝ) ^ (49999 / 100000 : ℝ) :=
      Real.one_le_rpow hRone (by norm_num)
    have hquarter : (R : ℝ) ^ (1 / 4 : ℝ) ≤
        (R : ℝ) ^ (49999 / 100000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hRone (by norm_num)
    have hlogR : Real.log (R : ℝ) ≤
        4 * (R : ℝ) ^ (49999 / 100000 : ℝ) := by
      calc
        Real.log (R : ℝ) ≤ (R : ℝ) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) :=
          Real.log_le_rpow_div hRpos.le (by norm_num)
        _ = 4 * (R : ℝ) ^ (1 / 4 : ℝ) := by ring
        _ ≤ 4 * (R : ℝ) ^ (49999 / 100000 : ℝ) :=
          mul_le_mul_of_nonneg_left hquarter (by norm_num)
    have hconstant : 6 * Real.log 2 ≤
        6 * Real.log 2 * (R : ℝ) ^ (49999 / 100000 : ℝ) := by
      simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left hpower
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hlogtwo.le))
    have hlog64 : Real.log (64 : ℝ) = 6 * Real.log 2 := by
      calc
        Real.log (64 : ℝ) = Real.log ((2 : ℝ) ^ 6) := by norm_num
        _ = 6 * Real.log 2 := by simp
    have hcost : 64 * (R : ℝ) ^ 2 ≤
        (2 : ℝ) ^ ((6 + 8 / Real.log 2) *
          (R : ℝ) ^ (49999 / 100000 : ℝ)) := by
      apply Real.rpow_le_of_le_log (by norm_num : (0 : ℝ) < 2)
      rw [Real.log_mul (by norm_num : (64 : ℝ) ≠ 0)
        (pow_ne_zero 2 (ne_of_gt hRpos)), Real.log_pow, hlog64]
      calc
        6 * Real.log 2 + 2 * Real.log (R : ℝ) ≤
            6 * Real.log 2 * (R : ℝ) ^ (49999 / 100000 : ℝ) +
              8 * (R : ℝ) ^ (49999 / 100000 : ℝ) := by
          linarith only [hlogR, hconstant]
        _ = 6 * Real.log 2 * (R : ℝ) ^ (49999 / 100000 : ℝ) +
            (8 / Real.log 2 * Real.log 2) *
              (R : ℝ) ^ (49999 / 100000 : ℝ) := by
          rw [div_mul_cancel₀ _ (ne_of_gt hlogtwo)]
        _ = ((6 + 8 / Real.log 2) *
            (R : ℝ) ^ (49999 / 100000 : ℝ)) * Real.log 2 := by ring
    calc
      (4 * ((R : ℝ) + 1)) ^ 2 *
          (2 : ℝ) ^ (C * (R : ℝ) ^ (49999 / 100000 : ℝ)) ≤
        (2 : ℝ) ^ ((6 + 8 / Real.log 2) *
            (R : ℝ) ^ (49999 / 100000 : ℝ)) *
          (2 : ℝ) ^ (C * (R : ℝ) ^ (49999 / 100000 : ℝ)) :=
        mul_le_mul_of_nonneg_right (hpoly.trans hcost)
          (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
      _ = (2 : ℝ) ^ ((C + 6 + 8 / Real.log 2) *
          (R : ℝ) ^ (49999 / 100000 : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
  have axis {α : Type} [DecidableEq α] (N R : ℕ) (f : Fin N → α) (hR : 1 ≤ R) (hN : 0 < N)
      (hcard : ((Finset.univ : Finset (Fin N)).image f).card ≤ 2^R) :
      ∃ q : ℕ, 0 < q ∧ q ≤ 2^R ∧ ∃ rep : Fin q → Fin N, ∀ S : Finset (Fin q),
        ∃ U : Finset (Fin N), (∀ i ∈ U, ∃ j ∈ S, f i = f (rep j)) ∧
          (N : ℝ)*(S.card : ℝ) ≤ 4*((R : ℝ)+1)*(q : ℝ)*(U.card : ℝ) := by
    let T := (Finset.univ : Finset (Fin N)).image f
    let E := T.equivFin
    let point (i : Fin N) : ↥T := ⟨f i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
    let code (i : Fin N) : Fin T.card := E (point i)
    have onto : Function.Surjective code := by
      intro j
      have hm := (E.symm j).property
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      refine ⟨i, ?_⟩
      calc
        code i = E (E.symm j) := congrArg E (Subtype.ext hi : point i = E.symm j)
        _ = j := E.apply_symm_apply j
    obtain ⟨q,hq,hqR,e,hlift⟩ := fitTypes R N T.card hR hN hcard code onto
    choose repr hrepr using onto
    refine ⟨q,hq,hqR,fun j => repr (e j),?_⟩
    intro S
    obtain ⟨U,hU,hmass⟩ := hlift S
    refine ⟨U,?_,hmass⟩
    intro i hi
    obtain ⟨j,hj,hij⟩ := hU i hi
    have eqv : E (point i) = E (point (repr (e j))) := hij.trans (hrepr (e j)).symm
    exact ⟨j,hj,congrArg Subtype.val (E.injective eqv)⟩
  have liftArea (m n k l s t u v : ℕ) (F E : ℝ) (hk : 0 < k) (hl : 0 < l)
      (hF : 0 ≤ F) (hE : 0 ≤ E) (hr : (m : ℝ)*s ≤ F*k*u) (hc : (n : ℝ)*t ≤ F*l*v)
      (hcore : (k : ℝ)*l ≤ (s : ℝ)*t*E) :
      (m : ℝ)*n ≤ (u : ℝ)*v*(F^2*E) := by
    have hkl : 0 < (k : ℝ)*l := mul_pos (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hl)
    apply (mul_le_mul_iff_left₀ hkl).mp
    calc
      ((m : ℝ)*n)*((k : ℝ)*l) ≤ ((m : ℝ)*n)*((s : ℝ)*t*E) :=
        mul_le_mul_of_nonneg_left hcore (by positivity)
      _ = ((m : ℝ)*s)*((n : ℝ)*t)*E := by ring
      _ ≤ (F*k*u)*(F*l*v)*E := mul_le_mul_of_nonneg_right
        (mul_le_mul hr hc (by positivity) (by positivity)) hE
      _ = _ := by ring
  obtain ⟨C,hC,core⟩ := hCore
  have logPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C+6+8/Real.log 2, by positivity, ?_⟩
  intro m n M hm hn hM hr₁ hr₀
  let R := M.rank
  let F (i : Fin m) : Fin n → ℝ := M i
  let G (j : Fin n) : Fin m → ℝ := M.transpose j
  have hrow : ((Finset.univ : Finset (Fin m)).image F).card ≤ 2^R := rowBound m n M hM
  have hcol : ((Finset.univ : Finset (Fin n)).image G).card ≤ 2^R := calc
    _ ≤ 2^M.transpose.rank := rowBound n m M.transpose (fun j i => hM i j)
    _ = _ := congrArg (fun z : ℕ => 2^z) M.rank_transpose
  obtain ⟨k,hk,hkR,rows,rlift⟩ := axis m R F hr₁ hm hrow
  obtain ⟨l,hl,hlR,cols,clift⟩ := axis n R G hr₁ hn hcol
  let B := M.submatrix rows cols
  have hbool (i : Fin k) (j : Fin l) : B i j = 0 ∨ B i j = 1 := hM (rows i) (cols j)
  have hrank : B.rank ≤ R := M.rank_submatrix_le rows cols
  obtain ⟨S,T,d,hmono,harea⟩ := core R k l hr₀ hk hl hkR hlR B hbool hrank
  obtain ⟨U,hU,huMass⟩ := rlift S
  obtain ⟨V,hV,hvMass⟩ := clift T
  refine ⟨U,V,d,?_,?_⟩
  · intro i hi j hj
    obtain ⟨p,hp,hr⟩ := hU i hi
    obtain ⟨q,hq,hc⟩ := hV j hj
    calc
      M i j = M (rows p) j := congrFun hr j
      _ = M (rows p) (cols q) := congrFun hc (rows p)
      _ = d := hmono p hp q hq
  · let E := Real.rpow 2 (C * Real.rpow (R : ℝ) (49999/100000 : ℝ))
    have h := liftArea m n k l S.card T.card U.card V.card (4*((R:ℝ)+1)) E hk hl
      (by positivity) (Real.rpow_nonneg (by norm_num) _) huMass hvMass harea
    exact h.trans (mul_le_mul_of_nonneg_left (absorb R hr₀ C) (by positivity))
