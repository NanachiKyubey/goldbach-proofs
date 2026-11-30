import Conjectures.Goldbach.DyadicCellShortPrimeFloor

-- Adapted from Task0b0706e7f141ead08767f3ce in the Goldbach project, Apache License 2.0.
-- The smoothed explicit formula is used with length exponent 23/32.
-- Its high packet costs X to the power 17/24 times a fixed logarithmic power.

open Filter Finset
open scoped BigOperators Classical Topology

namespace FinePrimeMass

open GoldbachOC103
open Vx V7e V86 V1e V6i

structure TightBudgets (D L H X : ℝ) : Prop where
  scale_ge_four : 4 ≤ X
  log_ge_one : 1 ≤ Real.log X
  smoothing_ge_one : 1 ≤ X^(2/3 : ℝ)
  smoothing_le_half : X^(2/3 : ℝ) ≤ X/2
  split_ge_two : 2 ≤ X^(5/16 : ℝ)
  split_le_scale : X^(5/16 : ℝ) ≤ X
  low_budget : 2*L/(Real.log X)^4 ≤ 1/400
  high_budget :
    576*H*X^2*(Real.log X)^14/
      (X^(2/3 : ℝ)*(X^(5/16 : ℝ))^2) ≤ X^(23/32 : ℝ)/400
  residual_budget :
    D*(X^(2/3 : ℝ)*Real.log X +
      Real.sqrt X*Real.log X/X^(2/3 : ℝ) +
      X^2*Real.log X/(X^(2/3 : ℝ)*X)) ≤ X^(23/32 : ℝ)/400

theorem eventual_tight_budgets (D L H : ℝ) (hD : 0 ≤ D) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → TightBudgets D L H X := by
  have hd := eventually_power_log_bound (2/3) 1 2 1 0 (by norm_num) (by norm_num)
  have hr := eventually_power_log_bound (2/3) (23/32) (3*D) (1/400) 1
    (by norm_num) (by norm_num)
  have hh := eventually_power_log_bound (17/24) (23/32) (576*H) (1/400) 14
    (by norm_num) (by norm_num)
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5/16)).eventually_ge_atTop 2
  have he : ∀ᶠ X : ℝ in atTop, TightBudgets D L H X := by
    filter_upwards [hd, hr, hh, ht, eventually_ge_atTop (4 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (800*L))]
      with X hδ hres hhi hV hX hlog
    have hX1 : 1 ≤ X := by linarith
    have hXp : 0 < X := by linarith
    have hL1 : 1 ≤ Real.log X := (le_max_left _ _).trans hlog
    have hL800 : 800*L ≤ Real.log X := (le_max_right _ _).trans hlog
    have hLp : 0 < Real.log X := by linarith
    refine ⟨hX, hL1, Real.one_le_rpow hX1 (by norm_num), ?_, hV, ?_, ?_, ?_, ?_⟩
    · have h := hδ.2
      norm_num only [pow_zero, mul_one, Real.rpow_one, one_mul] at h
      exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (by
        simpa only [mul_comm] using h)
    · exact (Real.rpow_le_rpow_of_exponent_le hX1
        (by norm_num : (5/16 : ℝ) ≤ 1)).trans_eq (Real.rpow_one X)
    · apply (div_le_iff₀ (pow_pos hLp 4)).mpr
      have hp : Real.log X ≤ (Real.log X)^4 := by
        simpa using pow_le_pow_right₀ hL1 (by norm_num : 1 ≤ 4)
      have h2 : 2 * L ≤ (1/400 : ℝ) * Real.log X := by linarith
      calc
        2 * L ≤ (1/400 : ℝ) * Real.log X := h2
        _ ≤ (1/400 : ℝ) * (Real.log X)^4 :=
          mul_le_mul_of_nonneg_left hp (by norm_num)
    · have hid := high_packet_power_identity X hXp
      have heq : 576*H*X^2*(Real.log X)^14/
          (X^(2/3 : ℝ)*(X^(5/16 : ℝ))^2)=
            576*H*X^(17/24 : ℝ)*(Real.log X)^14 := by
        calc
          _ = (576*H)*(X^2/(X^(2/3 : ℝ)*(X^(5/16 : ℝ))^2))*(Real.log X)^14 := by ring
          _ = _ := by rw [hid]
      rw [heq]
      simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, one_mul] using hhi.2
    · calc
        _ ≤ D*(3*X^(2/3 : ℝ)*Real.log X) :=
          mul_le_mul_of_nonneg_left (smoothing_residual_le X hX1) hD
        _ ≤ X^(23/32 : ℝ)/400 := by
          simpa only [pow_one, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, one_mul]
            using hres.2
  exact eventually_atTop.mp he

theorem tight_principal_window (hzero : ActualZeroWeightBounds) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ h : ℕ,
      X^(23/32 : ℝ) ≤ (h : ℝ) → (h : ℝ) ≤ X →
      ‖V42 h X‖ ≤ (h : ℝ)/100 := by
  obtain ⟨C, hC, Xz, hz⟩ := hzero
  obtain ⟨D, hD, hpoint⟩ := V10s
  obtain ⟨Xb, hb⟩ := eventual_tight_budgets D C C hD.le
  refine ⟨max Xz Xb, ?_⟩
  intro X hX h hlower hupper
  have hbud := hb X ((le_max_right _ _).trans hX)
  have hX4 := hbud.scale_ge_four
  have hXpos : 0 < X := by linarith
  have hδ : 0 < X^(2/3 : ℝ) := Real.rpow_pos_of_pos hXpos _
  have hV : 0 < X^(5/16 : ℝ) := Real.rpow_pos_of_pos hXpos _
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  obtain ⟨hlo, hcount⟩ := hz X ((le_max_left _ _).trans hX) hX4
    hbud.log_ge_one hbud.split_ge_two hbud.split_le_scale
  let S := V3b X
  let A := S.filter (fun c => |c.val.1.im| ≤ X^(5/16 : ℝ))
  let R := S.filter (fun c => ¬ |c.val.1.im| ≤ X^(5/16 : ℝ))
  let K := C*(Real.log X)^14/(X^(5/16 : ℝ)*Real.sqrt (X^(5/16 : ℝ)))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hS : ∀ c ∈ S, |c.val.1.im| ≤ X := by
    intro c hc
    exact (V5l X c).mp hc
  have hlow : (∑ c ∈ A, X^(c.val.1.re-1)) ≤ C/(Real.log X)^4 :=
    hlo A (fun c hc => (mem_filter.mp hc).2)
  have hhigh : ∀ v : ℝ, X^(5/16 : ℝ) ≤ v →
      (∑ c ∈ R.filter (fun c => |c.val.1.im| ≤ v), X^(c.val.1.re-1)) ≤
        K*v*Real.sqrt v := by
    intro v hv
    exact weight_count_clamp R X (X^(5/16 : ℝ)) K v hV hbud.split_le_scale hK hv
      (fun c hc => hS c (mem_filter.mp hc).1) hcount
  have hpacket := smoothed_packet_of_weight_bounds S (fun c => c.val.1)
    X X h (X^(2/3 : ℝ)) (X^(5/16 : ℝ)) (C/(Real.log X)^4) K
    (by linarith) le_rfl (by linarith) hh hupper hδ hbud.smoothing_le_half hV hK
    (fun c _ => c.property.1.1) (fun c _ => c.property.1.2.1.le) hlow hhigh
  have hLowBudget : 2*(h : ℝ)*(C/(Real.log X)^4) ≤ (h : ℝ)/400 := by
    calc
      _ = (h : ℝ)*(2*C/(Real.log X)^4) := by ring
      _ ≤ (h : ℝ)*(1/400) := mul_le_mul_of_nonneg_left hbud.low_budget hh
      _ = _ := by ring
  have hHighBudget : 576*X^2*K/(X^(2/3 : ℝ)*Real.sqrt (X^(5/16 : ℝ))) ≤
      (h : ℝ)/400 := by
    dsimp only [K]
    rw [high_coefficient_normalization C X (X^(5/16 : ℝ)) (X^(2/3 : ℝ)) hV hδ]
    exact hbud.high_budget.trans (div_le_div_of_nonneg_right hlower (by norm_num))
  have hPacketBudget :
      ‖V3q (fun u => ∑ c ∈ S, Ve u (h : ℝ) c.val.1)
        (X^(2/3 : ℝ)) X‖ ≤ (h : ℝ)/200 := by
    linarith
  have hres := hpoint X X (X^(2/3 : ℝ)) X h hX4
    ⟨le_rfl, by linarith⟩ hupper hbud.smoothing_ge_one hbud.smoothing_le_half
    (by linarith)
  have hResidualBudget :
      ‖V42 h X +
        V3q (fun u => ∑ c ∈ S, Ve u (h : ℝ) c.val.1)
          (X^(2/3 : ℝ)) X‖ ≤ (h : ℝ)/400 := by
    exact hres.trans (hbud.residual_budget.trans
      (div_le_div_of_nonneg_right hlower (by norm_num)))
  have hnorm : ‖V42 h X‖ ≤
      ‖V42 h X +
        V3q (fun u => ∑ c ∈ S, Ve u (h : ℝ) c.val.1)
          (X^(2/3 : ℝ)) X‖ +
      ‖V3q (fun u => ∑ c ∈ S, Ve u (h : ℝ) c.val.1)
          (X^(2/3 : ℝ)) X‖ := by
    simpa only [add_sub_cancel_right] using
      norm_sub_le (V42 h X +
        V3q (fun u => ∑ c ∈ S, Ve u (h : ℝ) c.val.1)
          (X^(2/3 : ℝ)) X)
        (V3q (fun u => ∑ c ∈ S, Ve u (h : ℝ) c.val.1)
          (X^(2/3 : ℝ)) X)
  linarith

theorem uniform_nat_window_tight :
    ∃ M : ℕ, ∀ x h : ℕ, M ≤ x →
      (x : ℝ)^(23/32 : ℝ) ≤ (h : ℝ) → h ≤ x →
      ‖V42 h (x : ℝ)‖ ≤ (h : ℝ)/100 := by
  obtain ⟨X₀, hX₀⟩ := tight_principal_window actual_zero_weight_bounds
  obtain ⟨M, hM⟩ := exists_nat_ge X₀
  refine ⟨M, ?_⟩
  intro x h hx hlower hupper
  exact hX₀ x (hM.trans (by exact_mod_cast hx)) h hlower (by exact_mod_cast hupper)



theorem tight_psi_window :
    ∃ M : ℕ, ∀ x h : ℕ, M ≤ x →
      (x : ℝ)^(23/32 : ℝ) ≤ (h : ℝ) → h ≤ x →
      |(Chebyshev.psi ((x : ℝ) + (h : ℝ)) - Chebyshev.psi (x : ℝ)) - (h : ℝ)| ≤
        (h : ℝ)/100 := by
  obtain ⟨M, hM⟩ := uniform_nat_window_tight
  refine ⟨M, fun x h hx hl hu => ?_⟩
  rw [← GoldbachR11WindowBridge.norm_actual_principal_window_eq_abs_psi]
  exact hM x h hx hl hu

theorem theta_window : ∃ T : ℕ, ∀ x h : ℕ, T ≤ x →
    (x:ℝ)^(23/32:ℝ) ≤ (h:ℝ) → h ≤ x →
    |(Chebyshev.theta ((x:ℝ)+(h:ℝ))-Chebyshev.theta (x:ℝ))-(h:ℝ)| ≤ (h:ℝ)/16 := by
  obtain ⟨M,hpsi⟩ := tight_psi_window
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hg := eventually_power_log_bound (1/2) (23/32) (2*|C|) (1/100) 0 (by norm_num) (by norm_num)
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hg)
  refine ⟨max M T,?_⟩
  intro x h hx hlow hhigh
  have hx0 : 0 ≤ (x:ℝ) := Nat.cast_nonneg _
  have hp := hpsi x h (by omega) hlow hhigh
  have hh := hT x (by omega)
  have hsmall : 2*|C| * Real.sqrt (x:ℝ) ≤ (h:ℝ)/100 := by
    rw [Real.sqrt_eq_rpow]
    have he := hh.2
    simp only [pow_zero, mul_one] at he
    linarith only [he,hlow]
  have err (y : ℝ) (hy : y ≤ 4*x) :
      0 ≤ Chebyshev.psi y - Chebyshev.theta y ∧
      Chebyshev.psi y - Chebyshev.theta y ≤ (h:ℝ)/100 := by
    constructor
    · exact sub_nonneg.mpr (Chebyshev.theta_le_psi _)
    have hs : Real.sqrt y ≤ 2 * Real.sqrt (x:ℝ) := by
      have hu := Real.sqrt_le_sqrt hy
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)] at hu
      rw [show Real.sqrt 4 = 2 from (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)] at hu
      exact hu
    calc
      _ ≤ C*Real.sqrt y := hC y
      _ ≤ abs C * (2*Real.sqrt (x:ℝ)) :=
        mul_le_mul (le_abs_self C) hs (Real.sqrt_nonneg _) (abs_nonneg _)
      _ ≤ _ := by linarith only [hsmall]
  have hhx : (h:ℝ) ≤ (x:ℝ) := by exact_mod_cast hhigh
  have he := err ((x:ℝ)+(h:ℝ)) (by linarith)
  have hs := err (x:ℝ) (by linarith)
  have hh0 : 0 ≤ (h:ℝ) := Nat.cast_nonneg _
  rw [abs_le] at hp ⊢
  constructor <;> linarith only [hp.1,hp.2,he.1,he.2,hs.1,hs.2,hh0]

theorem scale_le {x L : ℕ} (h : x^23 ≤ L^32) : (x:ℝ)^(23/32:ℝ) ≤ (L:ℝ) := by
  have hc : (x:ℝ)^23 ≤ (L:ℝ)^32 := by exact_mod_cast h
  calc
    _ = ((x:ℝ)^23)^(1/32:ℝ) := by rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _)]; norm_num
    _ ≤ ((L:ℝ)^32)^(1/32:ℝ) := Real.rpow_le_rpow (by positivity) hc (by norm_num)
    _ = _ := by rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _)]; norm_num

end FinePrimeMass

theorem Conjectures.Cuts.Task4e9fb41eb4f71e740adf8b73 : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); ∃ (x2 : ℕ),   ∀ x3 ≥ x2,     have x5 : ℕ := (2 : ℕ) ^ x3;     have x6 : ℕ := (2 : ℕ) ^ (x3 - x3 / (4 : ℕ));     have x7 : ℕ := (2 : ℕ) ^ (x3 / (4 : ℕ) - (3 : ℕ));     have x8 : ℕ := (2 : ℕ) ^ (x3 / (32 : ℕ));     have x9 : ℕ := (2 : ℕ) ^ (x3 - x3 / (4 : ℕ) - x3 / (32 : ℕ));     have x10 : ℕ → ℕ → ℝ := fun (x10 x11 : ℕ) => x1 (x5 / (2 : ℕ) + x10 * x6 + x11);     have x11 : ℕ → ℕ → ℝ := fun (x11 x12 : ℕ) => x1 (x5 - (x5 / (2 : ℕ) + x11 * x6 + x12));     ∀ x12 ∈ Finset.range x7, ∀ x14 ∈ Finset.range x8, |∑ x16 ∈ Finset.range x9, x10 x12 (x14 * x9 + x16) - ↑x9| ≤ ↑x9 / (16 : ℝ) ∧ |∑ x16 ∈ Finset.range x9, x11 x12 (x14 * x9 + x16) - ↑x9| ≤ ↑x9 / (16 : ℝ)) := by
  intro w
  obtain ⟨M,hwin⟩ := FinePrimeMass.theta_window
  refine ⟨8*M+32,?_⟩
  intro k hk X H B J L a b j hj i hi
  have hJL : J*L = H := by
    dsimp only [J,L,H]
    rw [← pow_add]
    congr 1
    omega
  have hB : 8*(B*H) = X := by
    dsimp only [B,H,X]
    rw [← pow_add, show (8:ℕ) = 2^3 by decide, ← pow_add]
    congr 1
    omega
  have hposJ : 1 ≤ J := by dsimp [J]; exact Nat.one_le_pow _ _ (by decide)
  have hposB : 1 ≤ B := by dsimp [B]; exact Nat.one_le_pow _ _ (by decide)
  have hposL : 0 < L := by dsimp [L]; positivity
  have hLH : L ≤ H := by simpa [hJL] using Nat.mul_le_mul_right L hposJ
  have hHn : H ≤ B*H := by simpa using Nat.mul_le_mul_right H hposB
  have hiL : i*L+L ≤ H := by
    simpa [Nat.succ_mul,hJL] using Nat.mul_le_mul_right L (Finset.mem_range.mp hi)
  have hjH : j*H+H ≤ B*H := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right H (Finset.mem_range.mp hj)
  have hXk : k < X := Nat.lt_two_pow_self
  have hexp : X^23 ≤ L^32 := by
    dsimp only [X,L]
    rw [← pow_mul, ← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    omega
  have interval (x : ℕ) (hMx : M ≤ x) (hxX : x ≤ X) (hLx : L ≤ x) :
      |(∑ t ∈ range L, w (x+1+t))-(L:ℝ)| ≤ (L:ℝ)/16 := by
    have he := FinePrimeMass.scale_le ((Nat.pow_le_pow_left hxX 23).trans hexp)
    have hh := hwin x L hMx he hLx
    rw [GoldbachDyadicBridge.theta_nat_add_sub] at hh
    have hr := GoldbachDyadicBridge.sum_Ioc_pred_eq_range GoldbachDyadicBridge.primeLog
      (x+1) L (by omega)
    simp only [Nat.add_sub_cancel] at hr
    rw [hr] at hh
    exact hh
  let base := X/2 + j*H + i*L
  have hbase : X/2 ≤ base := by dsimp [base]; omega
  have hend : base+L ≤ X/2+B*H := by dsimp [base]; omega
  constructor
  · have hp := interval (base-1) (by omega) (by omega) (by omega)
    have hstart : base-1+1 = base := by omega
    rw [hstart] at hp
    simpa only [base,a,Nat.add_assoc] using hp
  · have hp := interval (X-base-L) (by omega) (by omega) (by omega)
    rw [← sum_range_reflect (fun t => w (X-base-L+1+t)) L] at hp
    have he : (∑ t ∈ range L,w (X-base-L+1+(L-1-t))) =
        ∑ t ∈ range L,b j (i*L+t) := by
      apply sum_congr rfl
      intro t ht
      have htl := mem_range.mp ht
      dsimp only [b,base]
      congr 1
      dsimp [base] at hbase hend
      omega
    rw [he] at hp
    exact hp
