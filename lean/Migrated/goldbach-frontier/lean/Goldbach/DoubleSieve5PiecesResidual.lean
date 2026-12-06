import Goldbach.DoubleSieve5PiecesDilation
import Goldbach.DoubleSieve5Perron
import Goldbach.DoubleSieveBoxPrime
import Goldbach.DoubleSieveTwist
import Goldbach.SieveRangePiecesAuxBasic

/-! Marked-prime residuals satisfy the masked-twist hypothesis of the grid estimate. -/

namespace Goldbach
open Finset DS5Plan
open scoped Classical
noncomputable section

namespace DS5Pieces

open SieveRangePieces (one_lt_x one_le_L)

private theorem sqrt_two_le (U : ℝ) : Real.sqrt (2 * U) ≤ 2 * Real.sqrt U := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
    (Real.sqrt_nonneg _)

private theorem one_le_two_sqrt {U : ℝ} (hU : 1 / 2 ≤ U) : 1 ≤ 2 * Real.sqrt U := by
  have hh := Real.sq_sqrt (show 0 ≤ U by linarith)
  have hs := Real.sqrt_nonneg U
  nlinarith

private theorem log_prime_argument {X q : ℕ} [NeZero q] (hX : 3 ≤ X)
    (hq : (q : ℝ) ≤ (2 * x X) ^ 2) {a t : ℝ} (ha : 2 ≤ a) (haY : a ≤ 2 * x X)
    (ht : |t| ≤ x X ^ (4 : ℕ)) :
    Real.log (4 * q * a * (|t| + 2)) ^ 2 ≤ 64 * L X ^ 2 := by
  have hx := one_lt_x hX
  have hXr : 3 ≤ x X := by unfold x; exact_mod_cast hX
  have hx4 : 1 ≤ x X ^ (4 : ℕ) := one_le_pow₀ hx.le
  have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have harg : 4 * (q : ℝ) * a * (|t| + 2) ≤ (2 * x X) ^ (8 : ℕ) := calc
    _ ≤ (2 * x X) * (2 * x X) ^ 2 * (2 * x X) * (2 * x X) ^ 4 := by
      gcongr
      · linarith
      · rw [mul_pow]
        norm_num
        linarith
    _ = _ := by ring
  have harg1 : 1 ≤ 4 * (q : ℝ) * a * (|t| + 2) := by
    calc
      (1 : ℝ) ≤ 4 * 1 * 2 * 2 := by norm_num
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (abs_nonneg t)
  have hlog := Real.log_le_log (zero_lt_one.trans_le harg1) harg
  rw [Real.log_pow] at hlog
  have hlog0 := Real.log_nonneg harg1
  have hL : Real.log (4 * (q : ℝ) * a * (|t| + 2)) ≤ 8 * L X := by
    unfold L
    norm_num at hlog
    linarith
  exact (pow_le_pow_left₀ hlog0 hL 2).trans_eq (by ring)

/-- Apply the dyadic prime estimate after isolating the first prime, so any convention
at either endpoint of the original interval is allowed. -/
private theorem prime_interval_twist {K : ℝ} (hK : 0 < K) (hT : DSBox.TwistBound K)
    {X q : ℕ} [NeZero q] (hX : 3 ≤ X) (hq : (q : ℝ) ≤ (2 * x X) ^ 2)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {t U : ℝ} (ht : |t| ≤ x X ^ (4 : ℕ))
    (S : Finset ℕ) (hU : 0 < U)
    (hS : ∀ p ∈ S, p.Prime ∧ U ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * U ∧ (p : ℝ) ≤ 2 * x X)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, ∀ p : ℕ, a < p → p ≤ b → p.Prime → p ∈ S) :
    ‖∑ p ∈ S, χ (p : ZMod q) * DSBox.osc (-t) (Real.log p)‖ ≤
      (2 + 128 * (9 * K + 5)) * Real.sqrt U * L X ^ 2 := by
  by_cases h : S.Nonempty
  · let a := S.min' h
    let b := S.max' h
    have ha := min'_mem S h
    have hb := max'_mem S h
    have ha2 : (2 : ℝ) ≤ a := Nat.cast_le.mpr (hS _ ha).1.two_le
    have hab : (a : ℝ) ≤ b := Nat.cast_le.mpr (min'_le S b hb)
    have hb2 : (b : ℝ) ≤ 2 * (a : ℝ) := (hS b hb).2.2.1.trans (by linarith [(hS a ha).2.1])
    have hI : S = insert a (DSBox.primesIn a b) := by
      ext p
      simp only [mem_insert, DSBox.mem_primesIn]
      constructor
      · intro hp
        have hap := min'_le S p hp
        have hpb := le_max' S p hp
        by_cases hpa : p = a
        · exact Or.inl hpa
        · exact Or.inr ⟨(hS p hp).1, Nat.cast_lt.mpr (lt_of_le_of_ne hap (Ne.symm hpa)),
            Nat.cast_le.mpr hpb⟩
      · rintro (rfl | ⟨hp, hl, hu⟩)
        · exact ha
        · exact hconv a ha b hb p (Nat.cast_lt.mp hl) (Nat.cast_le.mp hu) hp
    have haNot : a ∉ DSBox.primesIn a b := by simp [DSBox.primesIn]
    have hprime := DSBox.primePoly_bound hK hT χ ha2 hab hb2 (-t)
    rw [if_neg hχ, zero_mul, sub_zero, abs_neg] at hprime
    have hlog := log_prime_argument hX hq ha2 (hS a ha).2.2.2 ht
    have hsa : Real.sqrt a ≤ 2 * Real.sqrt U :=
      (Real.sqrt_le_sqrt (hS a ha).2.2.1).trans (sqrt_two_le U)
    have hL := one_le_L hX
    have hunit : 1 ≤ 2 * Real.sqrt U * L X ^ 2 := by
      have hU1 : 1 / 2 ≤ U := by linarith [(hS a ha).2.2.1]
      nlinarith [one_le_two_sqrt hU1, mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hL (n := 2)))
        (Real.sqrt_nonneg U)]
    rw [hI, sum_insert haNot]
    change ‖χ (a : ZMod q) * DSBox.osc (-t) (Real.log a) + DSBox.primePoly χ a b (-t)‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, DSBox.norm_osc, mul_one]
    calc
      _ ≤ 1 + (9 * K + 5) * Real.sqrt a * Real.log (4 * q * a * (|t| + 2)) ^ 2 :=
        add_le_add (χ.norm_le_one _) hprime
      _ ≤ 2 * Real.sqrt U * L X ^ 2 + (9 * K + 5) * (2 * Real.sqrt U) * (64 * L X ^ 2) := by
        refine add_le_add hunit ?_
        gcongr
      _ = _ := by ring
  · simp [not_nonempty_iff_eq_empty.mp h]
    positivity

def primeCoefficient (l : ℕ) (lo hi : ℝ) (c : ℂ) (n : ℕ) : ℂ :=
  if l ∣ n ∧ Nat.Prime (n / l) ∧ lo < (n / l : ℕ) ∧ ((n / l : ℕ) : ℝ) ≤ hi then c else 0

private def primeSupport (X l : ℕ) (D lo hi L' H' : ℝ) : Finset ℕ :=
  (undilatedDyad X l D).filter fun p : ℕ =>
    p.Prime ∧ lo < (p : ℝ) ∧ (p : ℝ) ≤ hi ∧ L' < ((l * p : ℕ) : ℝ) ∧ ((l * p : ℕ) : ℝ) ≤ H'

private theorem norm_atom_le {q : ℕ} (χ : DirichletCharacter ℂ q) (c : ℂ) (j n : ℕ)
    (D t : ℝ) :
    ‖c * χ ((n / j : ℕ) : ZMod q) * DS5Plan.mellin ((n : ℝ) / D) t‖ ≤ ‖c‖ := by
  rw [norm_mul, norm_mul, DS5Plan.mellin, Exc.norm_e, mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)

private theorem twist_log_budget {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → L X ^ 3 ≤ C * x X ^ ε := by
  let e₀ := ε / 3
  have he₀ : 0 < e₀ := by dsimp [e₀]; positivity
  let C₀ : ℝ := 1 + (2 : ℝ) ^ e₀ / e₀
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨C₀ ^ 3, by positivity, fun X hX => ?_⟩
  have hx := one_lt_x hX
  have hx0 : 0 < x X := zero_lt_one.trans hx
  have hl := Real.log_le_rpow_div (x := 2 * x X) (ε := e₀) (by positivity) he₀
  have hle : L X ≤ C₀ * x X ^ e₀ := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx0.le] at hl
    dsimp [C₀]
    have hn := Real.one_le_rpow hx.le he₀.le
    calc
      L X ≤ x X ^ e₀ + ((2 : ℝ) ^ e₀ * x X ^ e₀) / e₀ := by
        unfold L
        exact add_le_add hn hl
      _ = _ := by ring
  refine (pow_le_pow_left₀ (zero_le_one.trans (one_le_L hX)) hle 3).trans_eq ?_
  rw [mul_pow, ← Real.rpow_mul_natCast hx0.le]
  congr 2
  dsimp only [e₀]
  push_cast
  ring

/-- A uniform masked bound before absorbing the logarithms. -/
private theorem dilated_prime_bound {K : ℝ} (hK : 0 < K) (hT : DSBox.TwistBound K)
    {X q l j v : ℕ} [NeZero q] (hX : 3 ≤ X) (hl : 0 < l) (hj : 0 < j) (hv : 0 < v)
    (hvY : v ≤ Y X) (hq : q ≤ Q X) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {D lo hi L' H' t : ℝ} (hD : 1 ≤ D) (ht : |t| ≤ x X ^ (4 : ℕ)) (c : ℂ) :
    ‖∑ n ∈ (dyad X D).filter (fun n =>
        j ∣ n ∧ (n / j).Coprime v ∧ L' < (n : ℝ) ∧ (n : ℝ) ≤ H'),
        primeCoefficient l lo hi c n * χ ((n / j : ℕ) : ZMod q) *
          DS5Plan.mellin ((n : ℝ) / D) t‖ ≤
      ‖c‖ * ((2 + 128 * (9 * K + 5)) * Real.sqrt (D / j) * L X ^ 2) := by
  let S := ((dyad X D).filter (fun n =>
    j ∣ n ∧ (n / j).Coprime v ∧ L' < (n : ℝ) ∧ (n : ℝ) ≤ H')).filter fun n =>
    l ∣ n ∧ Nat.Prime (n / l) ∧ lo < (n / l : ℕ) ∧ ((n / l : ℕ) : ℝ) ≤ hi
  have hsum : (∑ n ∈ (dyad X D).filter (fun n =>
        j ∣ n ∧ (n / j).Coprime v ∧ L' < (n : ℝ) ∧ (n : ℝ) ≤ H'),
        primeCoefficient l lo hi c n * χ ((n / j : ℕ) : ZMod q) *
          DS5Plan.mellin ((n : ℝ) / D) t) =
      ∑ n ∈ S, c * χ ((n / j : ℕ) : ZMod q) * DS5Plan.mellin ((n : ℝ) / D) t := by
    conv_rhs => rw [show S = _ by rfl, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    unfold primeCoefficient
    split_ifs <;> simp
  rw [hsum]
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hj0 : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hL := one_le_L hX
  have hK' : 2 ≤ 2 + 128 * (9 * K + 5) := by linarith
  by_cases hS : S.Nonempty
  · obtain ⟨n₀, hn₀⟩ := hS
    have hDyad := mem_filter.mp (mem_filter.mp (mem_filter.mp hn₀).1).1
    have hjn := Nat.le_of_dvd (mem_Icc.mp hDyad.1).1 (mem_filter.mp (mem_filter.mp hn₀).1).2.1
    have hD2 : 1 / 2 ≤ D / j := by
      have hcast : (j : ℝ) ≤ n₀ := Nat.cast_le.mpr hjn
      apply (le_div_iff₀ hj0).mpr
      linarith only [hDyad.2.2, hcast]
    by_cases hlj : j ∣ l
    · let B := primeSupport X l D lo hi L' H'
      have hgcd : j.gcd l = j := Nat.gcd_eq_left hlj
      have hjDiv (p : ℕ) : j ∣ l * p := dvd_mul_of_dvd_left hlj p
      have hquot (p : ℕ) : l * p / j = (l / j) * p := by
        rw [mask_quotient_dilation hj (hjDiv p), hgcd, Nat.div_self hj, Nat.div_one]
      have hcv : (l / j).Coprime v := by
        have hnL := (mem_filter.mp hn₀).2.1
        have hnCv := (mem_filter.mp (mem_filter.mp hn₀).1).2.2.1
        rw [← Nat.mul_div_cancel' hnL, hquot] at hnCv
        exact (Nat.coprime_mul_iff_left.mp hnCv).1
      have hmem (p : ℕ) : l * p ∈ S ↔ p ∈ B.filter (fun p => p.Coprime v) := by
        simp only [S, B, primeSupport, mem_filter, mem_undilatedDyad hl, dvd_mul_right l p,
          Nat.mul_div_cancel_left _ hl, hjDiv, hquot, Nat.coprime_mul_iff_left, true_and]
        tauto
      have hre : (∑ n ∈ S, c * χ ((n / j : ℕ) : ZMod q) * DS5Plan.mellin ((n : ℝ) / D) t) =
          ∑ p ∈ B.filter (fun p => p.Coprime v),
            c * χ (((l / j) * p : ℕ) : ZMod q) * DS5Plan.mellin (((l * p : ℕ) : ℝ) / D) t := by
        apply sum_nbij' (fun n => n / l) (fun p => l * p)
        · intro n hn
          exact (hmem _).mp (by rwa [Nat.mul_div_cancel' (mem_filter.mp hn).2.1])
        · intro p hp
          exact (hmem p).mpr hp
        · intro n hn
          exact Nat.mul_div_cancel' (mem_filter.mp hn).2.1
        · intro p _
          exact Nat.mul_div_cancel_left p hl
        · intro n hn
          rw [← hquot, Nat.mul_div_cancel' (mem_filter.mp hn).2.1]
      let : NeZero (q.lcm v) := ⟨(Nat.lcm_pos (Nat.pos_of_ne_zero (NeZero.ne q)) hv).ne'⟩
      let ψ := DirichletCharacter.changeLevel (Nat.dvd_lcm_left q v) χ
      have hψ : ψ ≠ 1 := fun h => hχ ((DirichletCharacter.changeLevel_eq_one_iff
        (Nat.dvd_lcm_left q v)).mp h)
      have hqY : q ≤ Y X := by
        have hqx : Q X ≤ X := by
          unfold Q
          apply Nat.floor_le_of_le
          exact Real.sqrt_le_self_iff.mpr (Or.inr (one_lt_x hX).le)
        unfold Y
        omega
      have hQ : (q.lcm v : ℝ) ≤ (2 * x X) ^ 2 := by
        have h := Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne q)) hv) (Nat.lcm_dvd_mul q v)
        have he := Nat.mul_le_mul hqY hvY
        have hcast : (q.lcm v : ℝ) ≤ (Y X : ℝ) ^ 2 := by
          exact_mod_cast (h.trans (by simpa [pow_two] using he))
        simpa [Y, x, Nat.cast_mul] using hcast
      let U := D / (l : ℝ)
      have hU : 0 < U := div_pos hD0 (Nat.cast_pos.mpr hl)
      have hUB p (hp : p ∈ B) : p.Prime ∧ U ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * U ∧ (p : ℝ) ≤ 2 * x X := by
        obtain ⟨hpD, hpP, _⟩ := mem_filter.mp hp
        obtain ⟨hpY, hlow, hhigh⟩ := mem_filter.mp ((mem_undilatedDyad hl).mp hpD)
        simp only [Nat.cast_mul] at hlow hhigh
        have hp_le : p ≤ l * p := by nlinarith
        have hpY' : ((l * p : ℕ) : ℝ) ≤ (Y X : ℝ) := Nat.cast_le.mpr (mem_Icc.mp hpY).2
        refine ⟨hpP, (div_le_iff₀ (Nat.cast_pos.mpr hl)).mpr (by simpa [mul_comm] using hlow),
          ?_, ?_⟩
        · dsimp [U]
          rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr hl), mul_comm]
          exact hhigh.le
        · simpa only [Y, Nat.cast_mul, Nat.cast_ofNat, x] using
            (Nat.cast_le.mpr hp_le : (p : ℝ) ≤ (l * p : ℕ)).trans hpY'
      have hconv a (ha : a ∈ B) b (hb : b ∈ B) p (hap : a < p) (hpb : p ≤ b) (hp : p.Prime) :
          p ∈ B := by
        simp only [B, primeSupport, mem_filter, mem_undilatedDyad hl, dyad, mem_Icc] at ha hb ⊢
        have hlap : l * a ≤ l * p := Nat.mul_le_mul_left _ hap.le
        have hlpb : l * p ≤ l * b := Nat.mul_le_mul_left _ hpb
        have hlap' : ((l * a : ℕ) : ℝ) ≤ (l * p : ℕ) := Nat.cast_le.mpr hlap
        have hlpb' : ((l * p : ℕ) : ℝ) ≤ (l * b : ℕ) := Nat.cast_le.mpr hlpb
        exact ⟨⟨⟨ha.1.1.1.trans hlap, hlpb.trans hb.1.1.2⟩, ha.1.2.1.trans hlap',
          hlpb'.trans_lt hb.1.2.2⟩, hp, ha.2.2.1.trans_le (Nat.cast_le.mpr hap.le),
          (Nat.cast_le.mpr hpb).trans hb.2.2.2.1, ha.2.2.2.2.1.trans_le hlap',
          hlpb'.trans hb.2.2.2.2.2⟩
      let ω := (DS5Perron.powerTwist t U)⁻¹
      have hω : ‖ω‖ = 1 := by
        rw [show ω = (DS5Perron.powerTwist t U)⁻¹ by rfl, norm_inv, DS5Perron.norm_powerTwist hU, inv_one]
      have hphase (p : ℕ) (hp : p ∈ B) :
          DS5Plan.mellin (((l * p : ℕ) : ℝ) / D) t = ω * DSBox.osc (-t) (Real.log p) := by
        have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr (hUB p hp).1.pos
        rw [Nat.cast_mul, show (l : ℝ) * p / D = p / U by simp [U, div_div_eq_mul_div, mul_comm]]
        change DS5Perron.mellin ((p : ℝ) / U) t = _
        rw [DS5Perron.mellin_eq_normalized_power hp0 hU, DSBox.osc_log_eq_cpow (-t) hp0]
        simp [ω, DS5Perron.powerTwist]
      have hfactor :
          (∑ p ∈ B.filter (fun p => p.Coprime v),
            c * χ (((l / j) * p : ℕ) : ZMod q) * DS5Plan.mellin (((l * p : ℕ) : ℝ) / D) t) =
          (c * χ ((l / j : ℕ) : ZMod q) * ω) *
            ∑ p ∈ B, ψ (p : ZMod (q.lcm v)) * DSBox.osc (-t) (Real.log p) := by
        rw [sum_filter, mul_sum]
        refine sum_congr rfl fun p hp => ?_
        change _ = (c * χ ((l / j : ℕ) : ZMod q) * ω) *
          (DirichletCharacter.changeLevel (Nat.dvd_lcm_left q v) χ (p : ZMod (q.lcm v)) *
            DSBox.osc (-t) (Real.log p))
        rw [DS5Perron.changeLevel_lcm_apply, hphase p hp, Nat.cast_mul, map_mul]
        by_cases hv' : p.Coprime v
        · simp only [if_pos hv']
          ring
        · simp [hv']
      have hUj : U ≤ D / j :=
        div_le_div_of_nonneg_left hD0.le hj0 (Nat.cast_le.mpr (Nat.le_of_dvd hl hlj))
      rw [hre, hfactor, norm_mul, norm_mul, norm_mul, hω, mul_one]
      refine mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)) ?_
        (norm_nonneg _) (norm_nonneg _)
      exact (prime_interval_twist hK hT hX hQ ψ hψ ht B hU hUB hconv).trans (by gcongr)
    · have hj' : j / j.gcd l ≠ 1 := by
        intro he
        exact hlj (by simpa using (mask_divisor_dilation (l := l) (d := 1) hj).mpr (by simp [he]))
      have hsingle : S ⊆ {l * (j / j.gcd l)} := by
        intro n hn
        have hdiv := (mem_filter.mp hn).2.1
        have hp := (mem_filter.mp hn).2.2.1
        have hjd := (mem_filter.mp (mem_filter.mp hn).1).2.1
        rw [← Nat.mul_div_cancel' hdiv] at hjd
        rw [mem_singleton, ← mask_prime_eq hj hp hjd hj', Nat.mul_div_cancel' hdiv]
      calc
        _ ≤ ∑ _n ∈ S, ‖c‖ := norm_sum_le_of_le _ fun n _ => norm_atom_le χ c j n D t
        _ = (S.card : ℝ) * ‖c‖ := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ‖c‖ * 1 := by
          rw [mul_comm ‖c‖ 1]
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact_mod_cast (card_le_card hsingle).trans_eq (card_singleton _)
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          calc
            (1 : ℝ) ≤ 2 * Real.sqrt (D / j) := one_le_two_sqrt hD2
            _ ≤ (2 + 128 * (9 * K + 5)) * Real.sqrt (D / j) :=
              mul_le_mul_of_nonneg_right hK' (Real.sqrt_nonneg _)
            _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL (n := 2))
  · simp [not_nonempty_iff_eq_empty.mp hS]
    positivity

end DS5Pieces

open DS5Pieces

theorem ds5_prime_residual_twists : DS5Plan.primeResidualTwists := by
  intro H K family hK hf ε hε
  obtain ⟨A, hA, hT⟩ := ds_twisted_prefix_of H
  obtain ⟨C, hC, hlog⟩ := twist_log_budget hε
  let B : ℝ := 2 + 128 * (9 * A + 5)
  have hB : 1 ≤ B := by dsimp [B]; linarith
  refine ⟨K * B * C, by positivity, ?_⟩
  intro X b hX hb
  obtain ⟨hD, l, lo, hi, c, hl, hc, hcb⟩ := hf X b hX hb
  have hEq : b.c = primeCoefficient l lo hi c := funext hcb
  have hL := SieveRangePieces.one_le_L hX
  have hL3 : L X ≤ L X ^ 3 := calc
    _ ≤ L X * L X ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hL (n := 2))
    _ = _ := by ring
  constructor
  · intro n _
    rw [hEq]
    have hnorm : ‖primeCoefficient l lo hi c n‖ ≤ ‖c‖ := by
      unfold primeCoefficient
      split_ifs <;> simp
    calc
      _ ≤ K * L X := hnorm.trans hc
      _ ≤ K * (C * x X ^ ε) :=
        mul_le_mul_of_nonneg_left (hL3.trans (hlog X hX)) hK.le
      _ ≤ _ := by
        have := Real.rpow_nonneg (show 0 ≤ x X by unfold x; positivity) ε
        nlinarith only [mul_nonneg (sub_nonneg.mpr hB) (mul_nonneg (mul_nonneg hK.le hC.le) this)]
  · intro q _ χ j v L' H' t hq hχ hj hv hvY ht
    rw [hEq]
    calc
      _ ≤ ‖c‖ * (B * Real.sqrt (b.short / j) * L X ^ 2) :=
        dilated_prime_bound hA hT hX hl hj hv hvY hq χ hχ hD ht c
      _ ≤ (K * L X) * (B * Real.sqrt (b.short / j) * L X ^ 2) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (K * B * Real.sqrt (b.short / j)) * L X ^ 3 := by ring
      _ ≤ (K * B * Real.sqrt (b.short / j)) * (C * x X ^ ε) :=
        mul_le_mul_of_nonneg_left (hlog X hX) (by positivity)
      _ = _ := by ring

end
end Goldbach
