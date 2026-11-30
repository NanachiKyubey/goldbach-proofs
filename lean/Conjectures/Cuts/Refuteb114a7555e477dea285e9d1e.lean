import Mathlib
import Conjectures.Goldbach.EstermannAlmostAllPolylog

namespace Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux

open Filter Finset
open scoped Topology
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc

noncomputable section

private def x1 (n : ℕ) : ℕ :=
  {p ∈ Finset.Icc (2 : ℕ) n | Nat.Prime p ∧ Nat.Prime (n - p)}.card

private def Xof (k : ℕ) : ℕ := 1200 * k + 1

private def S (k : ℕ) : Finset ℕ :=
  (Finset.Ico (600 * k) (612 * k)).filter (fun n => Nat.mod n 6 = 2)

private noncomputable def Yof (k : ℕ) : ℕ :=
  ⌊(Xof k : ℝ) / (Real.log (Xof k : ℝ)) ^ 3⌋₊

private def PSet (k a b : ℕ) : Finset ℕ :=
  (Finset.Icc (a * k) (b * k)).filter (fun p => Nat.Prime p ∧ Nat.mod p 3 = 1 ∧ Yof k < p)

private lemma mod_split (n m : ℕ) (hm : 0 < m) :
    m * (n / m) + Nat.mod n m = n ∧ Nat.mod n m < m :=
  ⟨Nat.div_add_mod n m, Nat.mod_lt n hm⟩

private lemma S_card (k : ℕ) : (S k).card = 2 * k := by
  have hEq : S k = (Finset.Ico (100 * k) (102 * k)).image (fun i => 6 * i + 2) := by
    ext n
    simp only [S, Finset.mem_filter, Finset.mem_Ico, Finset.mem_image]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hmod⟩
      obtain ⟨hdiv, _⟩ := mod_split n 6 (by decide)
      refine ⟨n / 6, ⟨by omega, by omega⟩, ?_⟩
      omega
    · rintro ⟨i, ⟨hlo, hhi⟩, rfl⟩
      obtain ⟨hdiv, hlt⟩ := mod_split (6 * i + 2) 6 (by decide)
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      omega
  rw [hEq, Finset.card_image_of_injective _ (fun i j h => by omega), Nat.card_Ico]
  omega

private lemma S_mem_props {k n : ℕ} (_hk : 1 ≤ k) (hn : n ∈ S k) :
    Xof k / 2 ≤ n ∧ n < 2 * Xof k ∧ Even n ∧ 4 ≤ n ∧ Nat.mod n 3 = 2 ∧
      600 * k ≤ n ∧ n < 612 * k := by
  simp only [S, Finset.mem_filter, Finset.mem_Ico] at hn
  rcases hn with ⟨⟨hlo, hhi⟩, hmod⟩
  obtain ⟨hdiv6, _⟩ := mod_split n 6 (by decide)
  obtain ⟨hdiv3, hlt3⟩ := mod_split n 3 (by decide)
  refine ⟨by unfold Xof; omega, by unfold Xof; omega, ⟨n / 2, by omega⟩, by omega, ?_, hlo, hhi⟩
  omega

private lemma x1_eq_reps_card {n : ℕ} (_hn : 4 ≤ n) :
    x1 n = ((Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))).card := by
  unfold x1
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hpn⟩, hp1, hp2⟩
    exact ⟨by omega, hp1, hp2⟩
  · rintro ⟨hpn, hp1, hp2⟩
    exact ⟨⟨hp1.two_le, by omega⟩, hp1, hp2⟩

private lemma tendsto_Xof : Tendsto (fun k : ℕ => (Xof k : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
  unfold Xof
  exact_mod_cast (by omega : k ≤ 1200 * k + 1)

private lemma Yof_lower_log :
    ∀ᶠ k : ℕ in atTop, (99 / 100 : ℝ) * Real.log (Xof k : ℝ) ≤ Real.log (Yof k : ℝ) ∧
      2 ≤ Yof k := by
  have hlog : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (3 : ℝ) ≤ x ^ (1 / 200 : ℝ) :=
    Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.OAI.LargePrimeGaps.eventually_log_rpow_le_rpow
      3 (by norm_num)
  have hpow : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ x ^ (99 / 100 : ℝ) := by
    filter_upwards [eventually_ge_atTop ((2 : ℝ) ^ (100 / 99 : ℝ))] with x hx
    calc
      (2 : ℝ) = ((2 : ℝ) ^ (100 / 99 : ℝ)) ^ (99 / 100 : ℝ) := by
        rw [← Real.rpow_mul (by positivity)]
        norm_num
      _ ≤ x ^ (99 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) hx (by norm_num)
  have hcmp : ∀ᶠ x : ℝ in atTop,
      (2 : ℝ) ≤ x ^ (99 / 100 : ℝ) ∧ x ^ (99 / 100 : ℝ) + 1 ≤ x / (Real.log x) ^ 3 := by
    filter_upwards [eventually_ge_atTop ((2 : ℝ) ^ (200 : ℕ)), hlog, hpow] with x hx hl hp
    have hx4 : (4 : ℝ) ≤ x := by
      have h200 : (4 : ℝ) ≤ (2 : ℝ) ^ (200 : ℕ) := by norm_num
      linarith
    have hxpos : 0 < x := by linarith
    have hlpos : 0 < Real.log x := Real.log_pos (by linarith)
    have hlpow_pos : 0 < Real.log x ^ (3 : ℕ) := pow_pos hlpos 3
    have hlog3 : Real.log x ^ (3 : ℕ) = Real.log x ^ (3 : ℝ) := (Real.rpow_natCast _ 3).symm
    have hsub : (2 : ℝ) ≤ x ^ (1 / 200 : ℝ) := by
      calc
        (2 : ℝ) = ((2 : ℝ) ^ ((200 : ℕ) : ℝ)) ^ (1 / 200 : ℝ) := by
          rw [← Real.rpow_mul (by positivity)]
          norm_num
        _ = ((2 : ℝ) ^ (200 : ℕ)) ^ (1 / 200 : ℝ) := by rw [Real.rpow_natCast]
        _ ≤ x ^ (1 / 200 : ℝ) := Real.rpow_le_rpow (by positivity) hx (by norm_num)
    have h1 : x ^ (99 / 100 : ℝ) + 1 ≤ 2 * x ^ (99 / 100 : ℝ) := by linarith
    have h2 : 2 * x ^ (99 / 100 : ℝ) ≤ x ^ (199 / 200 : ℝ) := by
      calc
        2 * x ^ (99 / 100 : ℝ) ≤ x ^ (1 / 200 : ℝ) * x ^ (99 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_right hsub (Real.rpow_nonneg hxpos.le _)
        _ = x ^ (199 / 200 : ℝ) := by
          rw [← Real.rpow_add hxpos]
          norm_num
    have h3 : x ^ (199 / 200 : ℝ) * Real.log x ^ (3 : ℕ) ≤ x := by
      rw [hlog3]
      calc
        x ^ (199 / 200 : ℝ) * Real.log x ^ (3 : ℝ)
            ≤ x ^ (199 / 200 : ℝ) * x ^ (1 / 200 : ℝ) :=
              mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg hxpos.le _)
        _ = x ^ (1 : ℝ) := by
          rw [← Real.rpow_add hxpos]
          norm_num
        _ = x := Real.rpow_one x
    have h4 : (x ^ (99 / 100 : ℝ) + 1) * Real.log x ^ (3 : ℕ) ≤ x := by
      calc
        (x ^ (99 / 100 : ℝ) + 1) * Real.log x ^ (3 : ℕ)
            ≤ x ^ (199 / 200 : ℝ) * Real.log x ^ (3 : ℕ) :=
              mul_le_mul_of_nonneg_right (h1.trans h2) hlpow_pos.le
        _ ≤ x := h3
    exact ⟨hp, (le_div_iff₀ hlpow_pos).mpr h4⟩
  filter_upwards [tendsto_Xof.eventually hcmp, tendsto_Xof.eventually_ge_atTop (4 : ℝ)] with k hk hX4
  rcases hk with ⟨hp, hdiv⟩
  have hXpos : 0 < (Xof k : ℝ) := by linarith
  have hYlt : (Xof k : ℝ) / Real.log (Xof k : ℝ) ^ 3 < (Yof k : ℝ) + 1 := by
    unfold Yof
    exact Nat.lt_floor_add_one _
  have hp_lt_Y : (Xof k : ℝ) ^ (99 / 100 : ℝ) < (Yof k : ℝ) := by linarith
  have h2ltY : (2 : ℝ) < (Yof k : ℝ) := by linarith
  have hY2 : 2 ≤ Yof k := by
    have : (2 : ℝ) ≤ (Yof k : ℝ) := h2ltY.le
    exact_mod_cast this
  refine ⟨?_, hY2⟩
  calc
    (99 / 100 : ℝ) * Real.log (Xof k : ℝ)
        = Real.log ((Xof k : ℝ) ^ (99 / 100 : ℝ)) := (Real.log_rpow hXpos _).symm
    _ ≤ Real.log (Yof k : ℝ) := Real.log_le_log (by linarith) hp_lt_Y.le

private lemma primeWeight_nonneg (k : ℕ) : 0 ≤ primeWeight k := by
  unfold primeWeight
  split_ifs with hk
  · exact Real.log_nonneg (by exact_mod_cast hk.one_le)
  · exact le_rfl

private lemma classMass_diff_ge (m n : ℕ) (hmn : m ≤ n) :
    ∑ p ∈ (Finset.Icc m n).filter (fun p => Nat.Prime p ∧ Nat.mod p 3 = 1), primeWeight p ≤
      classMass (n + 1) 3 1 - classMass m 3 1 := by
  let F : ℕ → Finset ℕ := fun t => (Finset.range t).filter (fun p => Nat.mod p 3 = 1)
  have hEq : ∀ t : ℕ, classMass t 3 1 = ∑ p ∈ F t, primeWeight p := by
    intro t
    unfold classMass
    rfl
  rw [hEq (n + 1), hEq m]
  have hsubF : F m ⊆ F (n + 1) := by
    intro p hp
    simp only [F, Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  have hdiff : ∑ p ∈ F (n + 1), primeWeight p - ∑ p ∈ F m, primeWeight p =
      ∑ p ∈ F (n + 1) \ F m, primeWeight p := by
    rw [← Finset.sum_sdiff hsubF]
    ring
  rw [hdiff]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => primeWeight_nonneg p)
  intro p hp
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, F] at hp ⊢
  rcases hp with ⟨⟨hpm, hpn⟩, _, hmod⟩
  exact ⟨⟨by omega, hmod⟩, fun h => by omega⟩

private lemma PSet_card_le :
    ∀ᶠ k : ℕ in atTop, ∀ a b : ℕ, a ≤ b → b ≤ 612 →
      ((PSet k a b).card : ℝ) ≤ (((b - a : ℕ) : ℝ) / 2 + 1 / 100) * (k : ℝ) / Real.log (Yof k : ℝ) := by
  obtain ⟨M, hM, x0, hx0, hErr⟩ := prime_progression_error 2 1 (by norm_num) (by norm_num)
  have hTerm1 : ∀ᶠ k : ℕ in atTop,
      M * 612 * (Real.log ((k : ℝ) / 2)) ^ (-2 : ℝ) ≤ (1 / 900 : ℝ) := by
    let B := Real.exp (Real.sqrt (900 * M * 612 + 1))
    have hexp : ∀ᶠ k : ℕ in atTop, B ≤ (k : ℝ) / 2 := by
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * B)] with k hk
      linarith
    filter_upwards [hexp] with k hk
    have hBpos : 0 < B := Real.exp_pos _
    have hlog : Real.sqrt (900 * M * 612 + 1) ≤ Real.log ((k : ℝ) / 2) := by
      calc
        Real.sqrt (900 * M * 612 + 1) = Real.log B := (Real.log_exp _).symm
        _ ≤ Real.log ((k : ℝ) / 2) := Real.log_le_log hBpos hk
    have hspos : 0 < Real.sqrt (900 * M * 612 + 1) := Real.sqrt_pos.mpr (by positivity)
    have hlog_sq : 900 * M * 612 + 1 ≤ (Real.log ((k : ℝ) / 2)) ^ (2 : ℕ) := by
      calc
        900 * M * 612 + 1 = (Real.sqrt (900 * M * 612 + 1)) ^ (2 : ℕ) :=
          (Real.sq_sqrt (by positivity)).symm
        _ ≤ (Real.log ((k : ℝ) / 2)) ^ (2 : ℕ) := by gcongr
    have hlog_pos : 0 < Real.log ((k : ℝ) / 2) := lt_of_lt_of_le hspos hlog
    rw [Real.rpow_neg hlog_pos.le, Real.rpow_two]
    have hinv : (Real.log ((k : ℝ) / 2) ^ (2 : ℕ))⁻¹ ≤ (900 * M * 612 + 1)⁻¹ :=
      inv_anti₀ (by positivity) hlog_sq
    calc
      M * 612 * (Real.log ((k : ℝ) / 2) ^ (2 : ℕ))⁻¹
          ≤ M * 612 * (900 * M * 612 + 1)⁻¹ :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
      _ ≤ 1 / 900 := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
  have hTerm2 : ∀ᶠ k : ℕ in atTop,
      (Real.log (612 * (k : ℝ)) / Real.log 2) * Real.log 3 ≤ (1 / 900 : ℝ) * (k : ℝ) := by
    have hrpow := Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.OAI.LargePrimeGaps.eventually_log_rpow_le_rpow
      1 (by norm_num : (0 : ℝ) < 1 / 2)
    have ht : Tendsto (fun k : ℕ => (612 : ℝ) * k) atTop atTop :=
      tendsto_const_nhds.pos_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
    have hC : ∀ᶠ k : ℕ in atTop,
        ((612 : ℝ) * k) ^ (1 / 2 : ℝ) * (Real.log 3 / Real.log 2) ≤ (1 / 900 : ℝ) * (k : ℝ) := by
      let C := (900 * Real.sqrt 612 * (Real.log 3 / Real.log 2) + 1) ^ (2 : ℕ)
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop C,
        eventually_ge_atTop 1] with k hk h1k
      have hkpos : (0 : ℝ) < k := by exact_mod_cast h1k
      have hsq : Real.sqrt (612 * (k : ℝ)) = Real.sqrt 612 * Real.sqrt k :=
        Real.sqrt_mul (by norm_num) k
      have hsr : (612 * (k : ℝ)) ^ (1 / 2 : ℝ) = Real.sqrt (612 * (k : ℝ)) :=
        (Real.sqrt_eq_rpow _).symm
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have hCnonneg : 0 ≤ 900 * Real.sqrt 612 * (Real.log 3 / Real.log 2) + 1 := by positivity
      have hK : 900 * Real.sqrt 612 * (Real.log 3 / Real.log 2) ≤ Real.sqrt k := by
        calc
          900 * Real.sqrt 612 * (Real.log 3 / Real.log 2)
              ≤ 900 * Real.sqrt 612 * (Real.log 3 / Real.log 2) + 1 := by linarith
          _ = Real.sqrt C := (Real.sqrt_sq hCnonneg).symm
          _ ≤ Real.sqrt k := Real.sqrt_le_sqrt hk
      rw [hsr, hsq]
      calc
        Real.sqrt 612 * Real.sqrt k * (Real.log 3 / Real.log 2)
            = (1 / 900 : ℝ) * (900 * Real.sqrt 612 * (Real.log 3 / Real.log 2) * Real.sqrt k) := by
              ring
        _ ≤ (1 / 900 : ℝ) * (Real.sqrt k * Real.sqrt k) := by gcongr
        _ = (1 / 900 : ℝ) * k := by rw [Real.mul_self_sqrt hkpos.le]
    filter_upwards [ht.eventually hrpow, hC] with k hlog hC_k
    have hlog1 : Real.log (612 * (k : ℝ)) ≤ (612 * (k : ℝ)) ^ (1 / 2 : ℝ) := by
      simpa only [Real.rpow_one] using hlog
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    calc
      (Real.log (612 * (k : ℝ)) / Real.log 2) * Real.log 3
          = Real.log (612 * (k : ℝ)) * (Real.log 3 / Real.log 2) := by ring
      _ ≤ (612 * (k : ℝ)) ^ (1 / 2 : ℝ) * (Real.log 3 / Real.log 2) :=
          mul_le_mul_of_nonneg_right hlog1 (div_nonneg hl3 hl2.le)
      _ ≤ (1 / 900 : ℝ) * (k : ℝ) := hC_k
  have hTerm3 : ∀ᶠ k : ℕ in atTop,
      2 * Real.sqrt (612 * (k : ℝ)) * Real.log (612 * (k : ℝ)) ≤ (1 / 900 : ℝ) * (k : ℝ) := by
    have hrpow := Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.OAI.LargePrimeGaps.eventually_log_rpow_le_rpow
      1 (by norm_num : (0 : ℝ) < 1 / 4)
    have ht : Tendsto (fun k : ℕ => (612 : ℝ) * k) atTop atTop :=
      tendsto_const_nhds.pos_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
    let C := (3600 * (612 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ)
    filter_upwards [ht.eventually hrpow,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop C,
      eventually_ge_atTop 1] with k hlog hCk h1k
    have hkpos : (0 : ℝ) < k := by exact_mod_cast h1k
    have hlog1 : Real.log (612 * (k : ℝ)) ≤ (612 * (k : ℝ)) ^ (1 / 4 : ℝ) := by
      simpa only [Real.rpow_one] using hlog
    have h612pos : 0 < (612 : ℝ) * k := by positivity
    have hroot : Real.sqrt (612 * (k : ℝ)) = (612 * (k : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.sqrt_eq_rpow _
    have hpow4 : (3600 * (612 : ℝ) ^ (3 / 4 : ℝ)) ≤ (k : ℝ) ^ (1 / 4 : ℝ) := by
      have h12 : 0 ≤ (3600 : ℝ) * (612 : ℝ) ^ (3 / 4 : ℝ) := by positivity
      calc
        3600 * (612 : ℝ) ^ (3 / 4 : ℝ)
            = ((3600 * (612 : ℝ) ^ (3 / 4 : ℝ)) ^ ((4 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_mul h12]
              norm_num
        _ = C ^ (1 / 4 : ℝ) := by
          dsimp [C]
          congr 1
          exact Real.rpow_natCast _ 4
        _ ≤ (k : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hCk (by norm_num)
    have hmul : 2 * ((612 * (k : ℝ)) ^ (1 / 2 : ℝ) * (612 * (k : ℝ)) ^ (1 / 4 : ℝ)) ≤
        (1 / 900 : ℝ) * (k : ℝ) := by
      have heq : (612 * (k : ℝ)) ^ (1 / 2 : ℝ) * (612 * (k : ℝ)) ^ (1 / 4 : ℝ) =
          (612 : ℝ) ^ (3 / 4 : ℝ) * (k : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add h612pos, Real.mul_rpow (by norm_num) hkpos.le]
        ring_nf
      rw [heq]
      have hsplit : (k : ℝ) = (k : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hkpos]
        norm_num
      calc
        2 * ((612 : ℝ) ^ (3 / 4 : ℝ) * (k : ℝ) ^ (3 / 4 : ℝ))
            = (1 / 900 : ℝ) * (1800 * (612 : ℝ) ^ (3 / 4 : ℝ) * (k : ℝ) ^ (3 / 4 : ℝ)) := by ring
        _ ≤ (1 / 900 : ℝ) * ((3600 * (612 : ℝ) ^ (3 / 4 : ℝ)) * (k : ℝ) ^ (3 / 4 : ℝ)) := by
          gcongr
          norm_num
        _ ≤ (1 / 900 : ℝ) * ((k : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (3 / 4 : ℝ)) := by gcongr
        _ = (1 / 900 : ℝ) * (k : ℝ) := by rw [← hsplit]
    calc
      2 * Real.sqrt (612 * (k : ℝ)) * Real.log (612 * (k : ℝ))
          ≤ 2 * (612 * (k : ℝ)) ^ (1 / 2 : ℝ) * (612 * (k : ℝ)) ^ (1 / 4 : ℝ) := by
            rw [hroot]
            exact mul_le_mul_of_nonneg_left hlog1 (by positivity)
      _ = 2 * ((612 * (k : ℝ)) ^ (1 / 2 : ℝ) * (612 * (k : ℝ)) ^ (1 / 4 : ℝ)) := by ring
      _ ≤ (1 / 900 : ℝ) * (k : ℝ) := hmul
  filter_upwards [Yof_lower_log, hTerm1, hTerm2, hTerm3,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (max x0 (Real.exp 3) + 2),
    eventually_ge_atTop 200] with k hY hT1 hT2 hT3 hkbig hk200
  have hYlog_pos : 0 < Real.log (Yof k : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Yof k))
  have hRangeErr : ∀ N : ℕ, k - 1 ≤ N → N ≤ 612 * k →
      |classMass (N + 1) 3 1 - (N : ℝ) / 2| ≤ (1 / 300 : ℝ) * (k : ℝ) := by
    intro N hNlo hNhi
    have hNk : (k : ℝ) - 1 ≤ (N : ℝ) := by
      have : (k - 1 : ℕ) ≤ N := hNlo
      have hkN : k ≤ N + 1 := by omega
      have hkNr : (k : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hkN
      linarith
    have hx0N : x0 ≤ (N : ℝ) := by
      have := le_max_left x0 (Real.exp 3)
      linarith
    have hexpN : Real.exp 3 ≤ (N : ℝ) := by
      have := le_max_right x0 (Real.exp 3)
      linarith
    have hlog3 : (3 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      calc
        (3 : ℝ) = Real.log (Real.exp 3) := (Real.log_exp 3).symm
        _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 3) hexpN
    have hraw := hErr N 3 1 hx0N (by decide) hlog3 (by decide) (by decide)
    have htot : (3 : ℕ).totient = 2 := by decide
    rw [htot, Nat.cast_ofNat] at hraw
    have hk2le : (k : ℝ) / 2 ≤ (N : ℝ) := by
      have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 4 ≤ k)
      linarith
    have hN612 : (N : ℝ) ≤ 612 * (k : ℝ) := by exact_mod_cast hNhi
    have hNpos : (0 : ℝ) < N := by
      have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 4 ≤ k)
      linarith
    have hk2_gt1 : 1 < (k : ℝ) / 2 := by
      have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 4 ≤ k)
      linarith
    have hl_k2_pos : 0 < Real.log ((k : ℝ) / 2) := Real.log_pos hk2_gt1
    have hl_N_le : Real.log ((k : ℝ) / 2) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by linarith) hk2le
    have hpow_neg : (Real.log (N : ℝ)) ^ (-2 : ℝ) ≤ (Real.log ((k : ℝ) / 2)) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hl_k2_pos hl_N_le (by norm_num)
    have hP1 : M * (N : ℝ) * (Real.log (N : ℝ)) ^ (-2 : ℝ) ≤ (1 / 900 : ℝ) * (k : ℝ) := by
      calc
        M * (N : ℝ) * (Real.log (N : ℝ)) ^ (-2 : ℝ)
            ≤ M * (612 * (k : ℝ)) * (Real.log ((k : ℝ) / 2)) ^ (-2 : ℝ) := by gcongr
        _ = (M * 612 * (Real.log ((k : ℝ) / 2)) ^ (-2 : ℝ)) * (k : ℝ) := by ring
        _ ≤ (1 / 900 : ℝ) * (k : ℝ) :=
            mul_le_mul_of_nonneg_right hT1 (Nat.cast_nonneg k)
    have hNatlog : (Nat.log 2 N : ℝ) ≤ Real.log (612 * (k : ℝ)) / Real.log 2 := by
      have hNne : N ≠ 0 := by omega
      have hpow2 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 hNne
      have hpow2r : (2 : ℝ) ^ (Nat.log 2 N : ℕ) ≤ (N : ℝ) := by exact_mod_cast hpow2
      have hlelog : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) hpow2r
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hNlog_le : Real.log (N : ℝ) ≤ Real.log (612 * (k : ℝ)) :=
        Real.log_le_log hNpos hN612
      exact (le_div_iff₀ hl2).mpr (hlelog.trans hNlog_le)
    have hP2 : (Nat.log 2 N : ℝ) * Real.log 3 ≤ (1 / 900 : ℝ) * (k : ℝ) := by
      have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      calc
        (Nat.log 2 N : ℝ) * Real.log 3
            ≤ (Real.log (612 * (k : ℝ)) / Real.log 2) * Real.log 3 :=
              mul_le_mul_of_nonneg_right hNatlog hl3
        _ ≤ (1 / 900 : ℝ) * (k : ℝ) := hT2
    have hP3 : 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ (1 / 900 : ℝ) * (k : ℝ) := by
      have hsq : Real.sqrt (N : ℝ) ≤ Real.sqrt (612 * (k : ℝ)) := Real.sqrt_le_sqrt hN612
      have hln : Real.log (N : ℝ) ≤ Real.log (612 * (k : ℝ)) := Real.log_le_log hNpos hN612
      have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
      have hln0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNge1
      calc
        2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)
            ≤ 2 * Real.sqrt (612 * (k : ℝ)) * Real.log (612 * (k : ℝ)) := by gcongr
        _ ≤ (1 / 900 : ℝ) * (k : ℝ) := hT3
    have hsum : M * (N : ℝ) * (Real.log (N : ℝ)) ^ (-2 : ℝ) +
        (Nat.log 2 N : ℝ) * Real.log 3 + 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤
        (1 / 300 : ℝ) * (k : ℝ) := by linarith
    exact hraw.trans hsum
  intro a b hab hb612
  have hYcard : ((PSet k a b).card : ℝ) * Real.log (Yof k : ℝ) ≤
      classMass (b * k + 1) 3 1 - classMass (a * k) 3 1 := by
    have h1 : ((PSet k a b).card : ℝ) * Real.log (Yof k : ℝ) ≤
        ∑ p ∈ PSet k a b, primeWeight p := by
      have hLHS : ((PSet k a b).card : ℝ) * Real.log (Yof k : ℝ) =
          ∑ _p ∈ PSet k a b, Real.log (Yof k : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [hLHS]
      refine Finset.sum_le_sum fun p hp => ?_
      simp only [PSet, Finset.mem_filter] at hp
      rcases hp with ⟨_, hpPr, _, hYp⟩
      simp only [primeWeight, hpPr, ↓reduceIte]
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < Yof k)) (by exact_mod_cast hYp.le)
    have h2 : ∑ p ∈ PSet k a b, primeWeight p ≤
        ∑ p ∈ (Finset.Icc (a * k) (b * k)).filter (fun p => Nat.Prime p ∧ Nat.mod p 3 = 1),
          primeWeight p := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => primeWeight_nonneg p)
      intro p hp
      simp only [PSet, Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
    have hakbk : a * k ≤ b * k := Nat.mul_le_mul_right k hab
    exact h1.trans (h2.trans (classMass_diff_ge (a * k) (b * k) hakbk))
  have hDiff : classMass (b * k + 1) 3 1 - classMass (a * k) 3 1 ≤
      (((b - a : ℕ) : ℝ) / 2 + 1 / 100) * (k : ℝ) := by
    by_cases hb0 : b = 0
    · subst hb0
      have ha0 : a = 0 := by omega
      subst ha0
      have h0 : classMass 0 3 1 = 0 := by unfold classMass; simp
      have h1 : classMass 1 3 1 = 0 := by
        have hcm1 : classMass 1 3 1 =
            ∑ k ∈ (Finset.range 1).filter (fun k => Nat.mod k 3 = 1), primeWeight k := rfl
        have hEmpty : (Finset.range 1).filter (fun k => Nat.mod k 3 = 1) = ∅ := by decide
        rw [hcm1, hEmpty, Finset.sum_empty]
      rw [zero_mul, h0, h1]
      norm_num
    · have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
      have hbk_lo : k - 1 ≤ b * k := by
        have : k ≤ b * k := Nat.le_mul_of_pos_left k hb1
        omega
      have hbk_err := hRangeErr (b * k) hbk_lo (Nat.mul_le_mul_right k hb612)
      have hbk_le : classMass (b * k + 1) 3 1 ≤ (b * k : ℝ) / 2 + (1 / 300 : ℝ) * (k : ℝ) := by
        have := (abs_sub_le_iff.mp hbk_err).1
        push_cast at this ⊢
        linarith
      by_cases ha0 : a = 0
      · subst ha0
        have hcm0 : classMass 0 3 1 = 0 := by unfold classMass; simp
        rw [zero_mul, hcm0, sub_zero, Nat.sub_zero]
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
        have hak_ge1 : 1 ≤ a * k := by nlinarith
        have hN : (a * k - 1) + 1 = a * k := Nat.sub_add_cancel hak_ge1
        have hak_lo : k - 1 ≤ a * k - 1 := by
          have : k ≤ a * k := Nat.le_mul_of_pos_left k ha1
          omega
        have hak_hi : a * k - 1 ≤ 612 * k := by
          have : a * k ≤ 612 * k := Nat.mul_le_mul_right k (hab.trans hb612)
          omega
        have hak_err := hRangeErr (a * k - 1) hak_lo hak_hi
        rw [hN] at hak_err
        have hak_ge : ((a * k - 1 : ℕ) : ℝ) / 2 - (1 / 300 : ℝ) * (k : ℝ) ≤
            classMass (a * k) 3 1 := by
          have := (abs_sub_le_iff.mp hak_err).2
          linarith
        have hak_cast : ((a * k - 1 : ℕ) : ℝ) = (a : ℝ) * (k : ℝ) - 1 := by
          rw [Nat.cast_sub hak_ge1, Nat.cast_mul, Nat.cast_one]
        rw [hak_cast] at hak_ge
        have hba : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hab
        have hk200r : (200 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk200
        rw [hba]
        linarith
  exact (le_div_iff₀ hYlog_pos).mpr (hYcard.trans hDiff)

private lemma mod3_pair_of_primes {n p : ℕ} (hn3 : Nat.mod n 3 = 2) (hpn : p ≤ n)
    (hpPr : Nat.Prime p) (hqPr : Nat.Prime (n - p)) (hp3 : p ≠ 3) (hq3 : n - p ≠ 3) :
    Nat.mod p 3 = 1 ∧ Nat.mod (n - p) 3 = 1 := by
  obtain ⟨hdp, hltp⟩ := mod_split p 3 (by decide)
  obtain ⟨hdq, hltq⟩ := mod_split (n - p) 3 (by decide)
  obtain ⟨hdn, _⟩ := mod_split n 3 (by decide)
  have hp0 : Nat.mod p 3 ≠ 0 := by
    intro h0
    have hdvd : 3 ∣ p := ⟨p / 3, by omega⟩
    rcases (Nat.dvd_prime hpPr).mp hdvd with h | h <;> omega
  have hq0 : Nat.mod (n - p) 3 ≠ 0 := by
    intro h0
    have hdvd : 3 ∣ n - p := ⟨(n - p) / 3, by omega⟩
    rcases (Nat.dvd_prime hqPr).mp hdvd with h | h <;> omega
  omega

private def badSet (k n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 n).filter
    (fun p => Nat.Prime p ∧ Nat.Prime (n - p) ∧ (p ≤ Yof k ∨ n - p ≤ Yof k ∨ p = 3 ∨ n - p = 3))

private def goodSet (k n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 n).filter
    (fun p => Nat.Prime p ∧ Nat.Prime (n - p) ∧ ¬ (p ≤ Yof k ∨ n - p ≤ Yof k ∨ p = 3 ∨ n - p = 3))

private lemma badSet_card_le (k n : ℕ) : (badSet k n).card ≤ 2 * Yof k + 4 := by
  have hsub : badSet k n ⊆
      Finset.Icc 0 (Yof k) ∪ (Finset.Icc 0 (Yof k)).image (fun q => n - q) ∪ ({3} ∪ {n - 3}) := by
    intro p hp
    simp only [badSet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union,
      Finset.mem_image, Finset.mem_singleton] at hp ⊢
    rcases hp with ⟨⟨_, hpn⟩, _, _, hpY | hqY | rfl | hq3⟩
    · left; left; exact ⟨Nat.zero_le p, hpY⟩
    · left; right; exact ⟨n - p, ⟨Nat.zero_le _, hqY⟩, by omega⟩
    · right; left; rfl
    · right; right; omega
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le
    (Finset.Icc 0 (Yof k) ∪ (Finset.Icc 0 (Yof k)).image (fun q => n - q)) ({3} ∪ {n - 3})
  have h3 := Finset.card_union_le (Finset.Icc 0 (Yof k))
    ((Finset.Icc 0 (Yof k)).image (fun q => n - q))
  have h4 := Finset.card_union_le ({3} : Finset ℕ) ({n - 3} : Finset ℕ)
  have h5 : ((Finset.Icc 0 (Yof k)).image (fun q => n - q)).card ≤ (Finset.Icc 0 (Yof k)).card :=
    Finset.card_image_le
  have h6 : (Finset.Icc 0 (Yof k)).card = Yof k + 1 := by
    rw [Nat.card_Icc]
    omega
  simp only [Finset.card_singleton] at h4
  omega

private lemma goodSet_sum_le {k : ℕ} (hk : 1 ≤ k) :
    ∑ n ∈ S k, (goodSet k n).card ≤
      ∑ j ∈ Finset.range 612, (PSet k j (j + 1)).card * (PSet k (599 - j) (612 - j)).card := by
  have hStep1 : ∀ n ∈ S k,
      (goodSet k n).card = ∑ p ∈ Finset.range (612 * k), if p ∈ goodSet k n then 1 else 0 := by
    intro n hnS
    have hsub : goodSet k n ⊆ Finset.range (612 * k) := by
      intro p hp
      simp only [goodSet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hp ⊢
      obtain ⟨_, _, _, _, _, _, hhi⟩ := S_mem_props hk hnS
      omega
    have heq : (Finset.range (612 * k)).filter (fun p => p ∈ goodSet k n) = goodSet k n := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_range.mp (hsub h), h⟩⟩
    conv_lhs => rw [← heq, Finset.card_filter]
  have hStep2 : ∑ n ∈ S k, (goodSet k n).card =
      ∑ p ∈ Finset.range (612 * k), ∑ n ∈ S k, if p ∈ goodSet k n then 1 else 0 := by
    rw [Finset.sum_congr rfl hStep1, Finset.sum_comm]
  have hStep3 : ∀ p ∈ Finset.range (612 * k),
      (∑ n ∈ S k, if p ∈ goodSet k n then 1 else 0) ≤
        if p ∈ PSet k (p / k) (p / k + 1) then (PSet k (599 - p / k) (612 - p / k)).card else 0 := by
    intro p _hpR
    rw [← Finset.card_filter]
    let Fn := (S k).filter (fun n => p ∈ goodSet k n)
    change Fn.card ≤ _
    by_cases hne : Fn.Nonempty
    · obtain ⟨n0, hn0⟩ := hne
      simp only [Fn, Finset.mem_filter] at hn0
      rcases hn0 with ⟨hn0S, hp0⟩
      simp only [goodSet, Finset.mem_filter, Finset.mem_Icc] at hp0
      rcases hp0 with ⟨⟨_, hpn0⟩, hpPr, hq0Pr, hnot0⟩
      push Not at hnot0
      rcases hnot0 with ⟨hpY, _, hp3, hq03⟩
      obtain ⟨_, _, _, _, hn03, _, _⟩ := S_mem_props hk hn0S
      obtain ⟨hp1mod, _⟩ := mod3_pair_of_primes hn03 hpn0 hpPr hq0Pr hp3 hq03
      let j := p / k
      obtain ⟨hd, hlt⟩ := mod_split p k hk
      have hjk_le : j * k ≤ p := by dsimp [j]; nlinarith
      have hp_lt : p < (j + 1) * k := by dsimp [j]; nlinarith
      have hpP : p ∈ PSet k j (j + 1) := by
        simp only [PSet, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hjk_le, hp_lt.le⟩, hpPr, hp1mod, hpY⟩
      split_ifs with hp_if
      swap
      exact absurd hpP hp_if
      have hFnSub : Fn ⊆ (PSet k (599 - j) (612 - j)).image (fun q => p + q) := by
        intro n hn
        simp only [Fn, Finset.mem_filter] at hn
        rcases hn with ⟨hnS, hpgood⟩
        simp only [goodSet, Finset.mem_filter, Finset.mem_Icc] at hpgood
        rcases hpgood with ⟨⟨_, hpn⟩, _, hqPr, hnot⟩
        push Not at hnot
        rcases hnot with ⟨_, hqY, _, hq3⟩
        obtain ⟨_, _, _, _, hn3, hlo, hhi⟩ := S_mem_props hk hnS
        obtain ⟨_, hq1mod⟩ := mod3_pair_of_primes hn3 hpn hpPr hqPr hp3 hq3
        have hq_lo : (599 - j) * k ≤ n - p := by
          by_cases hj : j ≤ 599
          · rw [Nat.sub_mul]
            have h1 : j * k + k = (j + 1) * k := by ring
            omega
          · have hsub0 : 599 - j = 0 := by omega
            rw [hsub0, zero_mul]
            exact Nat.zero_le _
        have hq_hi : n - p ≤ (612 - j) * k := by
          rw [Nat.sub_mul]
          omega
        rw [Finset.mem_image]
        refine ⟨n - p, ?_, by omega⟩
        simp only [PSet, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hq_lo, hq_hi⟩, hqPr, hq1mod, hqY⟩
      exact (Finset.card_le_card hFnSub).trans Finset.card_image_le
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty]
      exact Nat.zero_le _
  have hStep4 :
      (∑ p ∈ Finset.range (612 * k),
        if p ∈ PSet k (p / k) (p / k + 1) then (PSet k (599 - p / k) (612 - p / k)).card else 0) ≤
      ∑ j ∈ Finset.range 612, (PSet k j (j + 1)).card * (PSet k (599 - j) (612 - j)).card := by
    have hpt : ∀ p ∈ Finset.range (612 * k),
        (if p ∈ PSet k (p / k) (p / k + 1) then (PSet k (599 - p / k) (612 - p / k)).card else 0) ≤
        ∑ j ∈ Finset.range 612,
          if p ∈ PSet k j (j + 1) then (PSet k (599 - j) (612 - j)).card else 0 := by
      intro p hpR
      have hp612k : p < 612 * k := Finset.mem_range.mp hpR
      have hj612 : p / k < 612 := by
        obtain ⟨hd, _⟩ := mod_split p k hk
        by_contra h
        have hmul : 612 * k ≤ (p / k) * k := Nat.mul_le_mul_right k (by omega)
        nlinarith
      have hsplit := Finset.add_sum_erase (Finset.range 612)
        (fun j => if p ∈ PSet k j (j + 1) then (PSet k (599 - j) (612 - j)).card else 0)
        (Finset.mem_range.mpr hj612)
      rw [← hsplit]
      exact Nat.le_add_right _ _
    have hsum1 := Finset.sum_le_sum hpt
    rw [Finset.sum_comm] at hsum1
    refine hsum1.trans (Finset.sum_le_sum fun j _ => ?_)
    have hrewrite :
        (∑ p ∈ Finset.range (612 * k),
          if p ∈ PSet k j (j + 1) then (PSet k (599 - j) (612 - j)).card else 0) =
        ((Finset.range (612 * k)).filter (fun p => p ∈ PSet k j (j + 1))).card *
          (PSet k (599 - j) (612 - j)).card := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    rw [hrewrite]
    exact Nat.mul_le_mul_right _ (Finset.card_le_card fun _ hp => (Finset.mem_filter.mp hp).2)
  rw [hStep2]
  exact (Finset.sum_le_sum hStep3).trans hStep4

private lemma sum_x1_le :
    ∀ᶠ k : ℕ in atTop,
      ∑ n ∈ S k, (x1 n : ℝ) ≤ (90 / 100 : ℝ) * (2 * (k : ℝ)) * ((Xof k : ℝ) / Real.log (Xof k : ℝ) ^ 2) := by
  have hrpow := Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.OAI.LargePrimeGaps.eventually_log_rpow_le_rpow
    2 (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [PSet_card_le, Yof_lower_log, eventually_ge_atTop 1,
    tendsto_Xof.eventually hrpow,
    tendsto_Xof.eventually_ge_atTop (Real.exp 400),
    tendsto_Xof.eventually_ge_atTop (640000 : ℝ)] with k hPSet hY hk1 hlogX hXexp hX64
  rcases hY with ⟨hYlog, hY2⟩
  have hXpos : 0 < (Xof k : ℝ) := by linarith
  have hlogX_ge : 400 ≤ Real.log (Xof k : ℝ) := by
    calc
      (400 : ℝ) = Real.log (Real.exp 400) := (Real.log_exp 400).symm
      _ ≤ Real.log (Xof k : ℝ) := Real.log_le_log (Real.exp_pos 400) hXexp
  have hlogX_pos : 0 < Real.log (Xof k : ℝ) := by linarith
  have hlogY_pos : 0 < Real.log (Yof k : ℝ) := by
    have hY2r : (2 : ℝ) ≤ (Yof k : ℝ) := by exact_mod_cast hY2
    exact Real.log_pos (by linarith)
  have hSplit : ∑ n ∈ S k, (x1 n : ℝ) ≤
      ∑ n ∈ S k, ((badSet k n).card : ℝ) + ∑ n ∈ S k, ((goodSet k n).card : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ => ?_
    have hsub : {p ∈ Finset.Icc (2 : ℕ) n | Nat.Prime p ∧ Nat.Prime (n - p)} ⊆
        badSet k n ∪ goodSet k n := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_union, badSet, goodSet] at hp ⊢
      by_cases hcond : p ≤ Yof k ∨ n - p ≤ Yof k ∨ p = 3 ∨ n - p = 3
      · left; exact ⟨hp.1, hp.2.1, hp.2.2, hcond⟩
      · right; exact ⟨hp.1, hp.2.1, hp.2.2, hcond⟩
    have hcard : x1 n ≤ (badSet k n).card + (goodSet k n).card := by
      unfold x1
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    exact_mod_cast hcard
  have hBadSum : ∑ n ∈ S k, ((badSet k n).card : ℝ) ≤
      (1 / 100 : ℝ) * (2 * (k : ℝ)) * ((Xof k : ℝ) / Real.log (Xof k : ℝ) ^ 2) := by
    have hYle : (Yof k : ℝ) ≤ (Xof k : ℝ) / Real.log (Xof k : ℝ) ^ 3 := by
      unfold Yof
      exact Nat.floor_le (by positivity)
    have h4le : (4 : ℝ) ≤ (1 / 200 : ℝ) * ((Xof k : ℝ) / Real.log (Xof k : ℝ) ^ 2) := by
      have hlog1 : Real.log (Xof k : ℝ) ^ (2 : ℕ) ≤ (Xof k : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast]
        simpa using hlogX
      have hXrt : (800 : ℝ) ≤ (Xof k : ℝ) ^ (1 / 2 : ℝ) := by
        calc
          (800 : ℝ) = ((640000 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow]
            norm_num
          _ ≤ (Xof k : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hX64 (by norm_num)
      have h800 : 800 * Real.log (Xof k : ℝ) ^ (2 : ℕ) ≤ (Xof k : ℝ) := by
        have hxpos' : (Xof k : ℝ) = (Xof k : ℝ) ^ (1 / 2 : ℝ) * (Xof k : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hXpos]
          norm_num
        calc
          800 * Real.log (Xof k : ℝ) ^ (2 : ℕ)
              ≤ (Xof k : ℝ) ^ (1 / 2 : ℝ) * (Xof k : ℝ) ^ (1 / 2 : ℝ) :=
                mul_le_mul hXrt hlog1 (by positivity) (by positivity)
          _ = (Xof k : ℝ) := hxpos'.symm
      rw [← mul_div_assoc]
      exact (le_div_iff₀ (pow_pos hlogX_pos 2)).mpr (by linarith)
    have h2Yle : 2 * (Yof k : ℝ) ≤ (1 / 200 : ℝ) * ((Xof k : ℝ) / Real.log (Xof k : ℝ) ^ 2) := by
      have hstep : 2 * ((Xof k : ℝ) / Real.log (Xof k : ℝ) ^ 3) ≤
          (1 / 200 : ℝ) * ((Xof k : ℝ) / Real.log (Xof k : ℝ) ^ 2) := by
        have hl3 : Real.log (Xof k : ℝ) ^ 3 = Real.log (Xof k : ℝ) ^ 2 * Real.log (Xof k : ℝ) := by ring
        rw [hl3, ← div_div]
        have hd : 2 * ((Xof k : ℝ) / Real.log (Xof k : ℝ) ^ 2 / Real.log (Xof k : ℝ)) =
            (2 / Real.log (Xof k : ℝ)) * ((Xof k : ℝ) / Real.log (Xof k : ℝ) ^ 2) := by ring
        rw [hd]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_iff₀ hlogX_pos]
        linarith
      linarith
    have hEach : ∀ n ∈ S k, ((badSet k n).card : ℝ) ≤
        (1 / 100 : ℝ) * ((Xof k : ℝ) / Real.log (Xof k : ℝ) ^ 2) := by
      intro n _
      have hcn : ((badSet k n).card : ℝ) ≤ 2 * (Yof k : ℝ) + 4 := by
        exact_mod_cast badSet_card_le k n
      linarith
    calc
      ∑ n ∈ S k, ((badSet k n).card : ℝ)
          ≤ ∑ _n ∈ S k, ((1 / 100 : ℝ) * ((Xof k : ℝ) / Real.log (Xof k : ℝ) ^ 2)) :=
            Finset.sum_le_sum hEach
      _ = ((S k).card : ℝ) * ((1 / 100 : ℝ) * ((Xof k : ℝ) / Real.log (Xof k : ℝ) ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ = (1 / 100 : ℝ) * (2 * (k : ℝ)) * ((Xof k : ℝ) / Real.log (Xof k : ℝ) ^ 2) := by
        rw [S_card, Nat.cast_mul, Nat.cast_ofNat]
        ring
  have hGoodSum : ∑ n ∈ S k, ((goodSet k n).card : ℝ) ≤
      (89 / 100 : ℝ) * (2 * (k : ℝ)) * ((Xof k : ℝ) / Real.log (Xof k : ℝ) ^ 2) := by
    have hNat : (∑ n ∈ S k, ((goodSet k n).card : ℝ)) ≤
        ∑ j ∈ Finset.range 612,
          ((PSet k j (j + 1)).card : ℝ) * ((PSet k (599 - j) (612 - j)).card : ℝ) := by
      exact_mod_cast goodSet_sum_le hk1
    have hTerms : ∑ j ∈ Finset.range 612,
        ((PSet k j (j + 1)).card : ℝ) * ((PSet k (599 - j) (612 - j)).card : ℝ) ≤
        612 * ((51 / 100 : ℝ) * (k : ℝ) / Real.log (Yof k : ℝ)) *
          ((651 / 100 : ℝ) * (k : ℝ) / Real.log (Yof k : ℝ)) := by
      have hterm : ∀ j ∈ Finset.range 612,
          ((PSet k j (j + 1)).card : ℝ) * ((PSet k (599 - j) (612 - j)).card : ℝ) ≤
          ((51 / 100 : ℝ) * (k : ℝ) / Real.log (Yof k : ℝ)) *
            ((651 / 100 : ℝ) * (k : ℝ) / Real.log (Yof k : ℝ)) := by
        intro j hj
        have hj612 : j < 612 := Finset.mem_range.mp hj
        have h1 := hPSet j (j + 1) (by omega) (by omega)
        have h1' : ((PSet k j (j + 1)).card : ℝ) ≤
            (51 / 100 : ℝ) * (k : ℝ) / Real.log (Yof k : ℝ) := by
          have hs : (j + 1) - j = 1 := by omega
          rw [hs, Nat.cast_one] at h1
          have hc : ((1 : ℝ) / 2 + 1 / 100) = (51 / 100 : ℝ) := by norm_num
          rwa [hc] at h1
        have h2 := hPSet (599 - j) (612 - j) (by omega) (by omega)
        have h2' : ((PSet k (599 - j) (612 - j)).card : ℝ) ≤
            (651 / 100 : ℝ) * (k : ℝ) / Real.log (Yof k : ℝ) := by
          have hs : ((612 - j) - (599 - j) : ℕ) ≤ 13 := by omega
          have hsr : (((612 - j) - (599 - j) : ℕ) : ℝ) ≤ 13 := by exact_mod_cast hs
          have hmid : ((((612 - j) - (599 - j) : ℕ) : ℝ) / 2 + 1 / 100) * (k : ℝ) /
              Real.log (Yof k : ℝ) ≤ (651 / 100 : ℝ) * (k : ℝ) / Real.log (Yof k : ℝ) := by
            gcongr
            linarith
          exact h2.trans hmid
        exact mul_le_mul h1' h2' (by positivity) (by positivity)
      calc
        ∑ j ∈ Finset.range 612,
            ((PSet k j (j + 1)).card : ℝ) * ((PSet k (599 - j) (612 - j)).card : ℝ)
            ≤ ∑ _j ∈ Finset.range 612,
              ((51 / 100 : ℝ) * (k : ℝ) / Real.log (Yof k : ℝ)) *
                ((651 / 100 : ℝ) * (k : ℝ) / Real.log (Yof k : ℝ)) := Finset.sum_le_sum hterm
        _ = 612 * ((51 / 100 : ℝ) * (k : ℝ) / Real.log (Yof k : ℝ)) *
              ((651 / 100 : ℝ) * (k : ℝ) / Real.log (Yof k : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]
          ring
    have hInvSq : (Real.log (Yof k : ℝ))⁻¹ ^ 2 ≤
        (100 / 99 : ℝ) ^ 2 * (Real.log (Xof k : ℝ))⁻¹ ^ 2 := by
      have hinv : (Real.log (Yof k : ℝ))⁻¹ ≤ ((99 / 100 : ℝ) * Real.log (Xof k : ℝ))⁻¹ :=
        inv_anti₀ (by positivity) hYlog
      have hinv2 : (Real.log (Yof k : ℝ))⁻¹ ^ 2 ≤ (((99 / 100 : ℝ) * Real.log (Xof k : ℝ))⁻¹) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hinv 2
      calc
        (Real.log (Yof k : ℝ))⁻¹ ^ 2
            ≤ (((99 / 100 : ℝ) * Real.log (Xof k : ℝ))⁻¹) ^ 2 := hinv2
        _ = (100 / 99 : ℝ) ^ 2 * (Real.log (Xof k : ℝ))⁻¹ ^ 2 := by
          rw [mul_inv, mul_pow]
          norm_num
    have hkX : (k : ℝ) ≤ (Xof k : ℝ) / 1200 := by
      have h : 1200 * k ≤ Xof k := by unfold Xof; omega
      have hr : 1200 * (k : ℝ) ≤ (Xof k : ℝ) := by exact_mod_cast h
      linarith
    have hBig : 612 * ((51 / 100 : ℝ) * (k : ℝ) / Real.log (Yof k : ℝ)) *
        ((651 / 100 : ℝ) * (k : ℝ) / Real.log (Yof k : ℝ)) ≤
        (89 / 100 : ℝ) * (2 * (k : ℝ)) * ((Xof k : ℝ) / Real.log (Xof k : ℝ) ^ 2) := by
      have heq : 612 * ((51 / 100 : ℝ) * (k : ℝ) / Real.log (Yof k : ℝ)) *
          ((651 / 100 : ℝ) * (k : ℝ) / Real.log (Yof k : ℝ)) =
          (612 * (51 / 100) * (651 / 100)) * (k : ℝ) * (k : ℝ) * (Real.log (Yof k : ℝ))⁻¹ ^ 2 := by
        ring
      rw [heq]
      have hstep1 : (612 * (51 / 100 : ℝ) * (651 / 100)) * (k : ℝ) * (k : ℝ) *
          (Real.log (Yof k : ℝ))⁻¹ ^ 2 ≤
          (612 * (51 / 100) * (651 / 100)) * (k : ℝ) * ((Xof k : ℝ) / 1200) *
            ((100 / 99 : ℝ) ^ 2 * (Real.log (Xof k : ℝ))⁻¹ ^ 2) := by
        gcongr
      have heq2 : (612 * (51 / 100 : ℝ) * (651 / 100)) * (k : ℝ) * ((Xof k : ℝ) / 1200) *
          ((100 / 99 : ℝ) ^ 2 * (Real.log (Xof k : ℝ))⁻¹ ^ 2) =
          (20319012 / 23522400 : ℝ) * (2 * (k : ℝ)) * ((Xof k : ℝ) / Real.log (Xof k : ℝ) ^ 2) := by
        ring
      have hnum : (20319012 / 23522400 : ℝ) ≤ (89 / 100 : ℝ) := by norm_num
      have hnonneg : 0 ≤ (2 * (k : ℝ)) * ((Xof k : ℝ) / Real.log (Xof k : ℝ) ^ 2) := by positivity
      calc
        (612 * (51 / 100 : ℝ) * (651 / 100)) * (k : ℝ) * (k : ℝ) * (Real.log (Yof k : ℝ))⁻¹ ^ 2
            ≤ (20319012 / 23522400 : ℝ) * (2 * (k : ℝ)) *
              ((Xof k : ℝ) / Real.log (Xof k : ℝ) ^ 2) := hstep1.trans_eq heq2
        _ ≤ (89 / 100 : ℝ) * (2 * (k : ℝ)) * ((Xof k : ℝ) / Real.log (Xof k : ℝ) ^ 2) := by
          gcongr
    exact hNat.trans (hTerms.trans hBig)
  linarith

private lemma S_zero_le :
    ∀ᶠ k : ℕ in atTop, (((S k).filter (fun n => x1 n = 0)).card : ℝ) ≤
      (1 / 100 : ℝ) * (2 * (k : ℝ)) := by
  obtain ⟨X0, hEst⟩ := Conjectures.Goldbach.EstermannAlmostAllPolylog.1 2 (by norm_num)
  filter_upwards [eventually_ge_atTop (X0 + 1),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (Real.exp 180)] with k hkX0 hkexp
  have hk1 : 1 ≤ k := by omega
  have hEstK := hEst (612 * k) (by omega)
  have hsub : (S k).filter (fun n => x1 n = 0) ⊆
      (Finset.range (612 * k + 1)).filter
        (fun n => 4 ≤ n ∧ Even n ∧
          ((Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))).card = 0) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
    rcases hn with ⟨hnS, hx0⟩
    obtain ⟨_, _, hEven, h4, _, _, h612⟩ := S_mem_props hk1 hnS
    refine ⟨by omega, h4, hEven, ?_⟩
    rwa [← x1_eq_reps_card h4]
  have hcard : (((S k).filter (fun n => x1 n = 0)).card : ℝ) ≤
      ((612 * k : ℕ) : ℝ) * (Real.log ((612 * k : ℕ) : ℝ)) ^ (-2 : ℝ) := by
    have hc : ((S k).filter (fun n => x1 n = 0)).card ≤
        ((Finset.range (612 * k + 1)).filter
          (fun n => 4 ≤ n ∧ Even n ∧
            ((Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))).card = 0)).card :=
      Finset.card_le_card hsub
    exact (Nat.cast_le.mpr hc).trans hEstK
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hlog_ge : (180 : ℝ) ≤ Real.log ((612 * k : ℕ) : ℝ) := by
    have hle : Real.exp 180 ≤ ((612 * k : ℕ) : ℝ) := by
      push_cast
      nlinarith [Real.exp_pos 180]
    calc
      (180 : ℝ) = Real.log (Real.exp 180) := (Real.log_exp 180).symm
      _ ≤ Real.log ((612 * k : ℕ) : ℝ) := Real.log_le_log (Real.exp_pos 180) hle
  have hlog_pos : 0 < Real.log ((612 * k : ℕ) : ℝ) := by linarith
  have hpow_neg : (Real.log ((612 * k : ℕ) : ℝ)) ^ (-2 : ℝ) ≤ (1 / 32400 : ℝ) := by
    rw [Real.rpow_neg hlog_pos.le, Real.rpow_two]
    have hsq : (32400 : ℝ) ≤ (Real.log ((612 * k : ℕ) : ℝ)) ^ (2 : ℕ) := by nlinarith
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 32400) hsq
    simpa only [one_div] using hinv
  calc
    (((S k).filter (fun n => x1 n = 0)).card : ℝ)
        ≤ (612 * (k : ℝ)) * (Real.log ((612 * k : ℕ) : ℝ)) ^ (-2 : ℝ) := by
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcard
    _ ≤ (612 * (k : ℝ)) * (1 / 32400 : ℝ) :=
        mul_le_mul_of_nonneg_left hpow_neg (by positivity)
    _ ≤ (1 / 100 : ℝ) * (2 * (k : ℝ)) := by nlinarith

private lemma S_good_ge :
    ∀ᶠ k : ℕ in atTop,
      (Xof k : ℝ) / 7000 ≤
        (((S k).filter (fun n => 0 < x1 n ∧ (x1 n : ℝ) < (Xof k : ℝ) / Real.log (Xof k : ℝ) ^ (2 : ℕ))).card : ℝ) := by
  filter_upwards [sum_x1_le, S_zero_le, eventually_ge_atTop 1,
    tendsto_Xof.eventually_ge_atTop (4 : ℝ)] with k hSum hZero hk1 hX4
  let T := (Xof k : ℝ) / Real.log (Xof k : ℝ) ^ (2 : ℕ)
  have hXpos : 0 < (Xof k : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (Xof k : ℝ) := Real.log_pos (by linarith)
  have hTpos : 0 < T := by dsimp [T]; positivity
  let Szero := (S k).filter (fun n => x1 n = 0)
  let Sgood := (S k).filter (fun n => 0 < x1 n ∧ (x1 n : ℝ) < T)
  let Slarge := (S k).filter (fun n => T ≤ (x1 n : ℝ))
  have hcover : S k ⊆ Szero ∪ Sgood ∪ Slarge := by
    intro n hn
    simp only [Szero, Sgood, Slarge, Finset.mem_union, Finset.mem_filter]
    by_cases h0 : x1 n = 0
    · left; left; exact ⟨hn, h0⟩
    · by_cases hlt : (x1 n : ℝ) < T
      · left; right; exact ⟨hn, Nat.pos_of_ne_zero h0, hlt⟩
      · right; exact ⟨hn, not_lt.mp hlt⟩
  have hcard_le : (S k).card ≤ Szero.card + Sgood.card + Slarge.card :=
    (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hSlarge : (Slarge.card : ℝ) ≤ (90 / 100 : ℝ) * (2 * (k : ℝ)) := by
    have h1 : (Slarge.card : ℝ) * T ≤ ∑ n ∈ Slarge, (x1 n : ℝ) := by
      have hLHS : (Slarge.card : ℝ) * T = ∑ _n ∈ Slarge, T := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [hLHS]
      refine Finset.sum_le_sum fun n hn => ?_
      simp only [Slarge, Finset.mem_filter] at hn
      exact hn.2
    have h2 : ∑ n ∈ Slarge, (x1 n : ℝ) ≤ ∑ n ∈ S k, (x1 n : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
    have h3 : (Slarge.card : ℝ) * T ≤ ((90 / 100 : ℝ) * (2 * (k : ℝ))) * T := by
      calc
        (Slarge.card : ℝ) * T ≤ ∑ n ∈ S k, (x1 n : ℝ) := h1.trans h2
        _ ≤ (90 / 100 : ℝ) * (2 * (k : ℝ)) * T := hSum
    exact le_of_mul_le_mul_right h3 hTpos
  have hSgood : (9 / 50 : ℝ) * (k : ℝ) ≤ (Sgood.card : ℝ) := by
    have hcard_r : (2 * (k : ℝ)) ≤ (Szero.card : ℝ) + (Sgood.card : ℝ) + (Slarge.card : ℝ) := by
      have hSc : ((S k).card : ℝ) = 2 * (k : ℝ) := by
        rw [S_card, Nat.cast_mul, Nat.cast_ofNat]
      rw [← hSc]
      exact_mod_cast hcard_le
    linarith
  have hXle : (Xof k : ℝ) ≤ 1201 * (k : ℝ) := by
    have h : Xof k ≤ 1201 * k := by unfold Xof; omega
    exact_mod_cast h
  have hXdiv : (Xof k : ℝ) / 7000 ≤ (9 / 50 : ℝ) * (k : ℝ) := by linarith
  exact hXdiv.trans hSgood

end

end Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux

theorem Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e : ¬ (have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (2 : ℕ) x1 | Nat.Prime x2 ∧ Nat.Prime (x1 - x2)}.card; ∃ (x2 : ℝ) (x3 : ℕ), (0 : ℝ) < x2 ∧ ∀ x4 ≥ x3, Odd x4 → ↑{x7 ∈ Finset.Ico (x4 / (2 : ℕ)) ((2 : ℕ) * x4) | Even x7 ∧ (0 : ℕ) < x1 x7 ∧ ↑(x1 x7) < (1 : ℝ) * ↑x4 / Real.log ↑x4 ^ (2 : ℕ)}.card ≤ x2 * ↑x4 ^ (37 / 50 : ℝ)) := by
  intro ⟨x2, x3, hx2, hBound⟩
  have hEv := Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.S_good_ge
  let B : ℝ := 7000 * x2 + 1
  have hB1 : 1 ≤ B := by dsimp [B]; linarith
  have hEvAll : Filter.Eventually (fun k : ℕ =>
      (Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof k : ℝ) / 7000 ≤
        (((Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.S k).filter
          (fun n => 0 < Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.x1 n ∧
            (Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.x1 n : ℝ) <
              (Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof k : ℝ) /
                Real.log (Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof k : ℝ) ^ (2 : ℕ))).card : ℝ) ∧
      1 ≤ k ∧ x3 ≤ Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof k ∧
      B ^ (4 : ℕ) ≤ (Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof k : ℝ))
      Filter.atTop := by
    filter_upwards [hEv, Filter.eventually_ge_atTop 1,
      Filter.eventually_ge_atTop (x3 + 1),
      Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.tendsto_Xof.eventually_ge_atTop (B ^ (4 : ℕ))]
      with k hk hk1 hkx3 hkB
    refine ⟨hk, hk1, ?_, hkB⟩
    unfold Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof
    omega
  obtain ⟨k, hLower, hk1, hkx3, hkB⟩ := hEvAll.exists
  have hOdd : Odd (Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof k) := by
    refine ⟨600 * k, ?_⟩
    unfold Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof
    ring
  have hUpper := hBound (Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof k) hkx3 hOdd
  have hSub : (Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.S k).filter
      (fun n => 0 < Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.x1 n ∧
        (Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.x1 n : ℝ) <
          (Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof k : ℝ) /
            Real.log (Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof k : ℝ) ^ (2 : ℕ)) ⊆
      {x7 ∈ Finset.Ico (Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof k / (2 : ℕ))
          ((2 : ℕ) * Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof k) |
        Even x7 ∧ (0 : ℕ) < {x2 ∈ Finset.Icc (2 : ℕ) x7 | Nat.Prime x2 ∧ Nat.Prime (x7 - x2)}.card ∧
          ({x2 ∈ Finset.Icc (2 : ℕ) x7 | Nat.Prime x2 ∧ Nat.Prime (x7 - x2)}.card : ℝ) <
            (1 : ℝ) * (Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof k : ℝ) /
              Real.log (Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof k : ℝ) ^ (2 : ℕ)} := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
    rcases hn with ⟨hnS, hpos, hlt⟩
    obtain ⟨hlo, hhi, hEven, _, _, _, _⟩ :=
      Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.S_mem_props hk1 hnS
    refine ⟨⟨hlo, hhi⟩, hEven, hpos, ?_⟩
    rw [one_mul]
    exact hlt
  have hCardLe : (((Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.S k).filter
      (fun n => 0 < Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.x1 n ∧
        (Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.x1 n : ℝ) <
          (Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof k : ℝ) /
            Real.log (Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof k : ℝ) ^ (2 : ℕ))).card : ℝ) ≤
      x2 * (Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof k : ℝ) ^ (37 / 50 : ℝ) := by
    have hc : ((Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.S k).filter _).card ≤
        {x7 ∈ Finset.Ico (Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof k / (2 : ℕ))
            ((2 : ℕ) * Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof k) |
          Even x7 ∧ (0 : ℕ) < {x2 ∈ Finset.Icc (2 : ℕ) x7 | Nat.Prime x2 ∧ Nat.Prime (x7 - x2)}.card ∧
            ({x2 ∈ Finset.Icc (2 : ℕ) x7 | Nat.Prime x2 ∧ Nat.Prime (x7 - x2)}.card : ℝ) <
              (1 : ℝ) * (Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof k : ℝ) /
                Real.log (Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof k : ℝ) ^ (2 : ℕ)}.card :=
      Finset.card_le_card hSub
    exact (Nat.cast_le.mpr hc).trans hUpper
  have hXge1 : (1 : ℝ) ≤ (Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof k : ℝ) := by
    have : 1 ≤ Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof k := by
      unfold Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof
      omega
    exact_mod_cast this
  have hXpos : 0 < (Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof k : ℝ) := by linarith
  have hBpow : B ≤ (Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof k : ℝ) ^ (13 / 50 : ℝ) := by
    have h14 : B ≤ (Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof k : ℝ) ^ (1 / 4 : ℝ) := by
      calc
        B = (B ^ ((4 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_mul (by linarith)]
          norm_num
        _ = (B ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by rw [Real.rpow_natCast]
        _ ≤ (Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof k : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hkB (by norm_num)
    exact h14.trans (Real.rpow_le_rpow_of_exponent_le hXge1 (by norm_num))
  have hProd : B * (Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof k : ℝ) ^ (37 / 50 : ℝ) ≤
      (Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof k : ℝ) := by
    calc
      B * (Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof k : ℝ) ^ (37 / 50 : ℝ)
          ≤ (Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof k : ℝ) ^ (13 / 50 : ℝ) *
              (Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof k : ℝ) ^ (37 / 50 : ℝ) :=
            mul_le_mul_of_nonneg_right hBpow (Real.rpow_nonneg hXpos.le _)
      _ = (Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof k : ℝ) ^ (1 : ℝ) := by
        rw [← Real.rpow_add hXpos]
        norm_num
      _ = (Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof k : ℝ) := Real.rpow_one _
  have h37pos : 0 < (Conjectures.Cuts.Refuteb114a7555e477dea285e9d1e_aux.Xof k : ℝ) ^ (37 / 50 : ℝ) :=
    Real.rpow_pos_of_pos hXpos _
  dsimp [B] at hProd
  linarith [hLower.trans hCardLe]
