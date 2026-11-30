import Mathlib
import Conjectures.Cuts.Taskdda5bdac590d63962e81a07e

namespace Task0340Aux

open Finset

/-- The additive character with integer frequency `k`. -/
noncomputable def e (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp ((k : ℂ) * ((2 : ℂ) * (Real.pi : ℂ) * Complex.I) * (t : ℂ))

lemma e_cont (k : ℤ) : Continuous (e k) := by
  unfold e
  fun_prop

lemma e_zero (t : ℝ) : e 0 t = 1 := by simp [e]

lemma e_add (k l : ℤ) (t : ℝ) : e (k + l) t = e k t * e l t := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma e_sum {r : ℕ} (f : Fin r → ℤ) (t : ℝ) : ∏ i, e (f i) t = e (∑ i, f i) t := by
  unfold e
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]

lemma e_conj (k : ℤ) (t : ℝ) : (starRingEnd ℂ) (e k t) = e (-k) t := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, map_intCast]
  push_cast
  ring

lemma e_int (k : ℤ) : ∫ t in (0 : ℝ)..1, e k t = if k = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    simp [e_zero]
  · have hc : (k : ℂ) * ((2 : ℂ) * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast h) Complex.two_pi_I_ne_zero
    unfold e
    rw [integral_exp_mul_complex hc]
    simp [Complex.exp_int_mul_two_pi_mul_I]

/-- Every even moment is a number of equal frequency sums. -/
lemma moment (r : ℕ) (f : ℕ → ℤ) (A : Finset ℕ) :
    ∫ t in (0 : ℝ)..1, ‖∑ n ∈ A, e (f n) t‖ ^ (r * 2) =
      ((((Fintype.piFinset fun _ : Fin r => A) ×ˢ (Fintype.piFinset fun _ : Fin r => A)).filter
        (fun p => ∑ i, f (p.1 i) = ∑ i, f (p.2 i))).card : ℝ) := by
  classical
  set U := Fintype.piFinset fun _ : Fin r => A with hU
  have h4 : ∀ t, (∑ n ∈ A, e (f n) t) ^ r = ∑ u ∈ U, e (∑ i, f (u i)) t := by
    intro t
    have h := Finset.prod_univ_sum (fun _ : Fin r => A) (fun _ n => e (f n) t)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    rw [h]
    exact Finset.sum_congr rfl fun u _ => e_sum (fun i => f (u i)) t
  have hpt : ∀ t : ℝ, ((‖∑ n ∈ A, e (f n) t‖ ^ (r * 2) : ℝ) : ℂ) =
      ∑ p ∈ U ×ˢ U, e (∑ i, f (p.1 i) - ∑ i, f (p.2 i)) t := by
    intro t
    have e8 : ‖∑ n ∈ A, e (f n) t‖ ^ (r * 2) = ‖(∑ n ∈ A, e (f n) t) ^ r‖ ^ 2 := by
      rw [norm_pow, ← pow_mul]
    rw [e8, h4]
    push_cast
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [e_conj, ← e_add, sub_eq_add_neg]
  have hC : ((∫ t in (0 : ℝ)..1, ‖∑ n ∈ A, e (f n) t‖ ^ (r * 2) : ℝ) : ℂ) =
      ((((U ×ˢ U).filter (fun p => ∑ i, f (p.1 i) = ∑ i, f (p.2 i))).card : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum
      (fun p _ => (e_cont _).intervalIntegrable 0 1)]
    simp_rw [e_int, sub_eq_zero]
    rw [Finset.sum_boole]
    push_cast
    rfl
  exact_mod_cast hC

/-- Number of equal `r`-fold sums of polynomial values. -/
def cnt (P : Polynomial ℤ) (A : Finset ℕ) (r : ℕ) : ℕ :=
  (((Fintype.piFinset fun _ : Fin r => A) ×ˢ (Fintype.piFinset fun _ : Fin r => A)).filter
    (fun p => ∑ i, P.eval ((p.1 i : ℕ) : ℤ) = ∑ i, P.eval ((p.2 i : ℕ) : ℤ))).card

/-- Interpolation of the sixth moment between the fourth and the eighth. -/
lemma interp (P : Polynomial ℤ) (A : Finset ℕ) (l : ℝ) (hl : 0 < l) :
    (cnt P A 3 : ℝ) ≤ l / 2 * cnt P A 2 + 1 / (2 * l) * cnt P A 4 := by
  set f : ℕ → ℤ := fun n => P.eval (n : ℤ) with hf
  set S : ℝ → ℂ := fun t => ∑ n ∈ A, e (f n) t with hS
  have hc : Continuous S := by
    rw [hS]
    exact continuous_finsetSum _ fun n _ => e_cont (f n)
  have m2 : ∫ t in (0 : ℝ)..1, ‖S t‖ ^ 4 = (cnt P A 2 : ℝ) := moment 2 f A
  have m3 : ∫ t in (0 : ℝ)..1, ‖S t‖ ^ 6 = (cnt P A 3 : ℝ) := moment 3 f A
  have m4 : ∫ t in (0 : ℝ)..1, ‖S t‖ ^ 8 = (cnt P A 4 : ℝ) := moment 4 f A
  rw [← m2, ← m3, ← m4, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
  · refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun t _ => ?_
    · exact (hc.norm.pow 6).intervalIntegrable 0 1
    · exact (((hc.norm.pow 4).const_mul _).add ((hc.norm.pow 8).const_mul _)).intervalIntegrable 0 1
    · have key : l / 2 * ‖S t‖ ^ 4 + 1 / (2 * l) * ‖S t‖ ^ 8 - ‖S t‖ ^ 6 =
          1 / (2 * l) * (‖S t‖ ^ 2 * (l - ‖S t‖ ^ 2)) ^ 2 := by
        field_simp
        ring
      have : 0 ≤ 1 / (2 * l) * (‖S t‖ ^ 2 * (l - ‖S t‖ ^ 2)) ^ 2 := by positivity
      linarith
  · exact ((hc.norm.pow 4).const_mul _).intervalIntegrable 0 1
  · exact ((hc.norm.pow 8).const_mul _).intervalIntegrable 0 1

open Taskdda5bdAux in
/-- Fourth moment bound with an arbitrarily small power loss. -/
lemma fourth (P : Polynomial ℤ) (hP : 3 ≤ P.natDegree) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      (cnt P A 2 : ℝ) ≤ C * (M : ℝ) ^ η * (A.card : ℝ) ^ 2 := by
  classical
  obtain ⟨C, hC, hU⟩ := uniform (2 * (lsum P).natAbs) P.natDegree η hη
  refine ⟨(P.natDegree : ℝ) ^ 2 + P.natDegree * C, by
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
  set R : ℝ := C * (M : ℝ) ^ η with hR
  have hMη : (1 : ℝ) ≤ (M : ℝ) ^ η := Real.one_le_rpow hb hη.le
  have hR0 : 0 ≤ R := by positivity
  have key := four_le P B ⌊R⌋₊ hP (by
    intro b hb' d hd _
    apply Nat.le_floor
    apply hU M hM1
    have e1 := abs_eval_le P M hM1 b (hB b hb')
    have e2 := abs_eval_le P M hM1 d (hB d hd)
    have : |P.eval d - P.eval b| ≤ 2 * (lsum P * (M : ℤ) ^ P.natDegree) := by
      rw [abs_le] at *
      constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
    zify
    rw [abs_of_nonneg hl]
    linarith)
  have hinj : cnt P A 2 ≤ (four P B).card := by
    unfold cnt
    apply card_le_card_of_injOn (fun p : (Fin 2 → ℕ) × (Fin 2 → ℕ) =>
      (((p.1 0 : ℕ) : ℤ), ((p.1 1 : ℕ) : ℤ), ((p.2 0 : ℕ) : ℤ), ((p.2 1 : ℕ) : ℤ)))
    · rintro ⟨y, z⟩ hp
      simp only [coe_filter, mem_product, Fintype.mem_piFinset, Set.mem_ofPred_eq,
        Fin.sum_univ_two] at hp
      have mB : ∀ n ∈ A, ((n : ℕ) : ℤ) ∈ B := fun n hn => mem_image_of_mem _ hn
      exact mem_coe.mpr (mem_filter.mpr ⟨(mem_quads B).mpr
        ⟨mB _ (hp.1.1 0), mB _ (hp.1.1 1), mB _ (hp.1.2 0), mB _ (hp.1.2 1)⟩, hp.2⟩)
    · rintro ⟨y, z⟩ _ ⟨y', z'⟩ _ h
      simp only [Prod.mk.injEq, Nat.cast_inj] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      simp only [Prod.mk.injEq]
      constructor
      · funext i; fin_cases i <;> assumption
      · funext i; fin_cases i <;> assumption
  have hfl : ((⌊R⌋₊ : ℕ) : ℝ) ≤ R := Nat.floor_le hR0
  calc (cnt P A 2 : ℝ) ≤ (((P.natDegree ^ 2 + P.natDegree * ⌊R⌋₊) * B.card ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hinj.trans key
    _ = ((P.natDegree : ℝ) ^ 2 * 1 + P.natDegree * ((⌊R⌋₊ : ℕ) : ℝ)) * (A.card : ℝ) ^ 2 := by
        rw [hBc]; push_cast; ring
    _ ≤ ((P.natDegree : ℝ) ^ 2 * (M : ℝ) ^ η + P.natDegree * R) * (A.card : ℝ) ^ 2 := by gcongr
    _ = _ := by rw [hR]; ring

/-- Sixth moment bound for exponents above one half. -/
theorem sixth (P : Polynomial ℤ) (hP : 3 ≤ P.natDegree) (ε : ℝ) (hε : 1 / 2 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      (cnt P A 3 : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
  obtain ⟨C4, hC4, h4⟩ := fourth P hP (ε - 1 / 2) (by linarith)
  obtain ⟨C8, hC8, h8⟩ := Taskdda5bdAux.main P hP (1 + (ε - 1 / 2)) (by linarith)
  refine ⟨C4 / 2 + C8 / 2, by positivity, fun M hM A hA => ?_⟩
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  rcases Finset.eq_empty_or_nonempty A with rfl | hne
  · have : cnt P ∅ 3 = 0 := by
      unfold cnt
      rw [Finset.card_eq_zero]
      ext p
      simp [Fintype.mem_piFinset]
    rw [this]
    simp
  have hk : (0 : ℝ) < A.card := by exact_mod_cast hne.card_pos
  set k : ℝ := (A.card : ℝ) with hkdef
  set m : ℝ := (M : ℝ) ^ ((1 : ℝ) / 2) with hm
  set w : ℝ := (M : ℝ) ^ (ε - 1 / 2) with hw
  have hm0 : 0 < m := Real.rpow_pos_of_pos hM0 _
  have hw0 : 0 < w := Real.rpow_pos_of_pos hM0 _
  have e1 : (M : ℝ) ^ ε = m * w := by
    rw [hm, hw, ← Real.rpow_add hM0]; congr 1; ring
  have e2 : (M : ℝ) ^ (1 + (ε - 1 / 2)) = m * m * w := by
    rw [hm, hw, ← Real.rpow_add hM0, ← Real.rpow_add hM0]; congr 1; ring
  have i := interp P A (m * k) (by positivity)
  have b4 : (cnt P A 2 : ℝ) ≤ C4 * w * k ^ 2 := h4 M hM A hA
  have b8 : (cnt P A 4 : ℝ) ≤ C8 * (m * m * w) * k ^ 4 := by
    rw [← e2]; exact h8 M hM A hA
  rw [e1]
  calc (cnt P A 3 : ℝ) ≤ m * k / 2 * cnt P A 2 + 1 / (2 * (m * k)) * cnt P A 4 := i
    _ ≤ m * k / 2 * (C4 * w * k ^ 2) + 1 / (2 * (m * k)) * (C8 * (m * m * w) * k ^ 4) := by
        gcongr
    _ = (C4 / 2 + C8 / 2) * (m * w) * k ^ 3 := by
        field_simp

end Task0340Aux

theorem Conjectures.Cuts.Task03400ed3c3aedc6b6eaf1e6b : (∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         x3 ≤ (1 : ℝ) →           ¬x3 ≤ (1 / 2 : ℝ) →             ∃ (x7 : ℝ),               (0 : ℝ) < x7 ∧                 ∀ (x8 : ℕ),                   (2 : ℕ) ≤ x8 →                     ∀ x10 ⊆ Finset.Icc (1 : ℕ) x8,                       have x12 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x12 : Fin (3 : ℕ)) => x10;                       have x13 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x13 : Fin (3 : ℕ) → ℕ) => ∑ x14 : Fin (3 : ℕ), Polynomial.eval (↑(x13 x14)) x1;                       ↑{x14 ∈ x12.product x12 | x13 x14.1 = x13 x14.2 ∧ ∀ (x15 : Equiv.Perm (Fin (3 : ℕ))), x14.2 ≠ x14.1 ∘ ⇑x15}.card ≤ x7 * ↑x8 ^ x3 * ↑x10.card ^ if x1.natDegree = (3 : ℕ) then (4 : ℕ) else (3 : ℕ)) := by
  intro P hP ε _ _ hε
  obtain ⟨C, hC, h⟩ := Task0340Aux.sixth P hP ε (not_le.mp hε)
  refine ⟨C, hC, fun M hM A hA => ?_⟩
  have hpow : (A.card : ℝ) ^ 3 ≤ (A.card : ℝ) ^ (if P.natDegree = (3 : ℕ) then (4 : ℕ) else (3 : ℕ)) := by
    split_ifs
    · rcases Nat.eq_zero_or_pos A.card with h0 | h0
      · rw [h0]; norm_num
      · exact pow_le_pow_right₀ (by exact_mod_cast h0) (by norm_num)
    · exact le_rfl
  refine le_trans ?_ ((h M hM A hA).trans (mul_le_mul_of_nonneg_left hpow (by positivity)))
  refine Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro q hq
  obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_filter.mpr ⟨hq1, hq2.1⟩
