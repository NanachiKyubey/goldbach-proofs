import Mathlib
import Conjectures.Goldbach.PacketLagEnergyIdentity
import Conjectures.Goldbach.PacketWheelMinorLeakage
import Conjectures.Goldbach.PacketMaskLogDecay
import Conjectures.Goldbach.PacketShortLagEnvelope

/-!
# `Conjectures.Cuts.Task17a78f24710ba10f4c21a84c`

Budget for the mod-30 periodic mean term on the long lags.

Writing `V n h` for the cosine coefficient of the frozen resonant minor arcs, `A n h a` for the
autocorrelation of `a` at lag `h` and `rho` for the mod-30 periodic mean, the target sum is

`2 * sum h in Icc (L n ^ 2 + 1) n, (n + 1 - h) * rho h * V n h`.

The exact lag expansion of the masked energy (`PacketLagEnergyIdentity`) rewrites the model part
`2 * sum A n h model * V n h` over the long lags as the masked energy of the wheel exponential sum
minus its short-lag part and the lag-zero term.  The masked energy of the wheel is `o(n)`
(`PacketWheelMinorLeakage`), the short-lag part is bounded by `L^2 * n * |B n|`, and `|B n|` decays
faster than any power of `log n` (`PacketMaskLogDecay`).  Finally the wheel autocorrelation differs
from `(n + 1 - h) * rho h` by at most `450` (mod-30 periodicity, checked by `decide`), and
`sum h in Icc (L n ^ 2 + 1) n, |V n h| = o(n)` follows from the same mask decay.

Adapted from `Conjectures.Cuts.Task97f2f73c3f4d394af1f5c84a` (the mod-30 period bound) and
`Conjectures.Cuts.Task05a24032f4d0a2aeab14a66c` (the long-lag Fourier budget).
-/

namespace Conjectures.Cuts.Task17a78f24710ba10f4c21a84c_aux
noncomputable section

def Q (n : ℕ) := (Nat.log 2 (n+2))^2

def arcs (n : ℕ) : Set ℝ :=
  {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}

def len (n : ℕ) := max 1 (Nat.log 2 n / 2)

def kern (n : ℕ) (t : ℝ) :=
  (∑ j ∈ Finset.range (len n), Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t))/(len n:ℝ)

def res (n : ℕ) : Set ℝ := {t | t ∉ arcs n ∧ (1:ℝ)/2 < kern n t}

def V (n h : ℕ) :=
  intervalIntegral ((res n).indicator (fun t => Real.cos (2*Real.pi*(h:ℝ)*t)))
    (0:ℝ) 1 MeasureTheory.volume

def A (n h : ℕ) (a : ℕ → ℝ) := ∑ k ∈ Finset.range (n+1-h), a k * a (k+h)

def model (k : ℕ) : ℝ := if Nat.Coprime k 30 then (30:ℝ)/8 else 0

def rho (h : ℕ) : ℝ :=
  if 2 ∣ h then (15:ℝ)/32 * (if 3 ∣ h then 2 else 1) * (if 5 ∣ h then 4 else 3) else 0

def E (x : ℝ) := Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)

def spec (n : ℕ) (a : ℕ → ℝ) (t : ℝ) :=
  ∑ k ∈ Finset.range (n+1), (a k : ℂ) * E ((k:ℝ)*t)

def area (n : ℕ) :=
  intervalIntegral ((res n).indicator (fun _ => (1:ℝ))) (0:ℝ) 1 MeasureTheory.volume

def Um (n : ℕ) :=
  intervalIntegral ((res n).indicator (fun t => ‖spec n model t‖^2))
    (0:ℝ) 1 MeasureTheory.volume

/-! ### Measurability and the mask area -/

theorem measurableArcs (n : ℕ) : MeasurableSet (arcs n) := by
  simp only [arcs, Set.ofPred_exists, Set.ofPred_and]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
  iterate 4 refine MeasurableSet.inter (MeasurableSet.const _) ?_
  exact measurableSet_le
    ((continuous_abs.comp (continuous_id.sub continuous_const)).measurable) measurable_const

theorem continuousKern (n : ℕ) : Continuous (kern n) := by
  unfold kern
  exact (continuous_finsetSum _ fun j _ =>
    Real.continuous_cos.comp (continuous_const.mul continuous_id)).div_const _

theorem measurableRes (n : ℕ) : MeasurableSet (res n) := by
  simp only [res, Set.ofPred_and]
  exact (measurableArcs n).compl.inter
    (measurableSet_lt measurable_const (continuousKern n).measurable)

theorem area_decay (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (1+Real.log (n:ℝ))^d * area n ≤ ε := by
  obtain ⟨N,hN⟩ := Conjectures.Goldbach.PacketMaskLogDecay d ε hε
  exact ⟨N, fun n hn => hN n hn⟩

/-- Every cosine coefficient of the mask is bounded by the mask area. -/
theorem V_le_area (n h : ℕ) : |V n h| ≤ area n := by
  unfold V area
  refine Conjectures.Goldbach.PacketShortLagEnvelope_aux.mask_le_mask (measurableRes n)
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)) continuous_const ?_
  intro t
  exact Real.abs_cos_le_one _

theorem area_nonneg (n : ℕ) : 0 ≤ area n := by
  unfold area
  refine intervalIntegral.integral_nonneg_of_forall (by norm_num) fun t => ?_
  by_cases ht : t ∈ res n
  · rw [Set.indicator_of_mem ht]
    exact zero_le_one
  · simp [Set.indicator, ht]

/-- The long-lag Fourier coefficients have small total size. -/
theorem long_fourier (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      (∑ h ∈ Finset.Icc (len n ^ 2 + 1) n, |V n h|) ≤ ε * (n:ℝ) := by
  obtain ⟨N,hN⟩ := area_decay 0 ε hε
  refine ⟨N, ?_⟩
  intro n hn
  have mass : area n ≤ ε := by simpa only [pow_zero, one_mul] using hN n hn
  have coeff (h : ℕ) : |V n h| ≤ ε := (V_le_area n h).trans mass
  let D := Finset.Icc (len n ^ 2 + 1) n
  have card : D.card ≤ n := by
    dsimp only [D]
    rw [Nat.card_Icc]
    omega
  calc
    _ ≤ ∑ _h ∈ D, ε := Finset.sum_le_sum (fun h _ => coeff h)
    _ = ε * (D.card:ℝ) := by simp [mul_comm]
    _ ≤ ε * (n:ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast card) hε.le

/-! ### The masked wheel energy is small -/

theorem continuousSpec (n : ℕ) (a : ℕ → ℝ) : Continuous (fun t => ‖spec n a t‖^2) := by
  unfold spec E
  fun_prop

theorem Um_le_arcs (n : ℕ) :
    Um n ≤ intervalIntegral ((arcs n)ᶜ.indicator (fun t => ‖spec n model t‖^2))
      (0:ℝ) 1 MeasureTheory.volume := by
  have hc := continuousSpec n model
  have hi {s : Set ℝ} (hs : MeasurableSet s) :
      IntervalIntegrable (s.indicator (fun t => ‖spec n model t‖^2))
        MeasureTheory.volume (0:ℝ) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1)).mp
      (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 1)).indicator hs
  unfold Um
  apply intervalIntegral.integral_mono_on (by norm_num) (hi (measurableRes n))
    (hi (measurableArcs n).compl)
  intro t _
  by_cases ht : t ∈ res n
  · have ha : t ∈ (arcs n)ᶜ := ht.1
    simp [ht, ha]
  · by_cases ha : t ∈ (arcs n)ᶜ <;> simp [ht, ha]

theorem Um_nonneg (n : ℕ) : 0 ≤ Um n := by
  unfold Um
  refine intervalIntegral.integral_nonneg_of_forall (by norm_num) fun t => ?_
  by_cases ht : t ∈ res n
  · rw [Set.indicator_of_mem ht]
    positivity
  · simp [Set.indicator, ht]

theorem Um_small (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, Um n ≤ ε * (n:ℝ) := by
  obtain ⟨N,hN⟩ := Conjectures.Goldbach.PacketWheelMinorLeakage ε hε
  refine ⟨N, fun n hn => (Um_le_arcs n).trans (hN n hn)⟩

theorem lag_identity (n : ℕ) :
    Um n = A n 0 model * V n 0
      + 2*(∑ h ∈ Finset.Icc 1 (min n (len n ^ 2)), A n h model * V n h)
      + 2*(∑ h ∈ Finset.Icc (len n ^ 2 + 1) n, A n h model * V n h) :=
  Conjectures.Goldbach.PacketLagEnergyIdentity n model

/-! ### The mod-30 period bound, adapted from `Task97f2f73c3f4d394af1f5c84a` -/

def wheelTerm (i h : ℕ) : ℕ :=
  if (i % 30).Coprime 30 ∧ ((i + h) % 30).Coprime 30 then 450 else 0

def wheelMean (h : ℕ) : ℕ :=
  if 2 ∣ h then (15 * (if 3 ∣ h then 2 else 1)) * (if 5 ∣ h then 4 else 3) else 0

theorem wheelPeriod : ∀ h : Fin 30,
    ∑ i ∈ Finset.range 30, wheelTerm i h = 30 * wheelMean h := by
  decide +kernel

theorem wheelPrefix (n h : ℕ) (hh : h < 30) :
    let s := ∑ i ∈ Finset.range n, wheelTerm i h
    s ≤ n * wheelMean h + 14400 ∧ n * wheelMean h ≤ s + 14400 := by
  dsimp only
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 30
    · have hs : ∑ i ∈ Finset.range n, wheelTerm i h ≤ n * 450 := by
        calc
          _ ≤ ∑ _i ∈ Finset.range n, 450 := Finset.sum_le_sum fun i _ => by
            unfold wheelTerm
            split <;> omega
          _ = _ := by simp
      have hm : wheelMean h ≤ 450 := by
        unfold wheelMean
        split_ifs <;> decide
      have hb := Nat.mul_le_mul_left n hm
      constructor <;> omega
    · let k := n - 30
      have he : n = 30 + k := by dsimp [k]; omega
      have hk := ih k (by dsimp [k]; omega)
      rw [he, Finset.sum_range_add, Nat.add_mul]
      have hs (i : ℕ) : wheelTerm (30 + i) h = wheelTerm i h := by
        unfold wheelTerm
        rw [show (30+i) % 30 = i % 30 by omega,
            show (30+i+h) % 30 = (i+h) % 30 by omega]
      simp only [hs]
      rw [show (∑ i ∈ Finset.range 30, wheelTerm i h) = 30 * wheelMean h from wheelPeriod ⟨h, hh⟩]
      omega

theorem wheelCoprime (i : ℕ) : i.Coprime 30 ↔ (i % 30).Coprime 30 := by
  change Nat.gcd i 30 = 1 ↔ Nat.gcd (i % 30) 30 = 1
  rw [Nat.gcd_comm i 30, Nat.gcd_rec 30 i]

theorem wheelCorr (M h : ℕ) :
    |(∑ k ∈ Finset.range M, model k * model (k + h)) - (M:ℝ) * rho h| ≤ (450:ℝ) := by
  let r := h % 30
  have hr : r < 30 := Nat.mod_lt _ (by decide)
  have hmod (i : ℕ) : (i + r) % 30 = (i + h) % 30 := by dsimp [r]; omega
  have ht (i : ℕ) : model i * model (i + h) = (wheelTerm i r : ℝ) / 32 := by
    unfold model
    unfold wheelTerm
    simp only [hmod, ← wheelCoprime]
    split_ifs <;> norm_num <;> tauto
  have hm : rho h = (wheelMean r : ℝ) / 32 := by
    have h2 : 2 ∣ r ↔ 2 ∣ h := by dsimp [r]; omega
    have h3 : 3 ∣ r ↔ 3 ∣ h := by dsimp [r]; omega
    have h5 : 5 ∣ r ↔ 5 ∣ h := by dsimp [r]; omega
    unfold rho wheelMean
    simp only [h2, h3, h5]
    split_ifs <;> norm_num
  have hsum : (∑ k ∈ Finset.range M, model k * model (k + h))
      = ((∑ i ∈ Finset.range M, wheelTerm i r : ℕ) : ℝ) / 32 := by
    simp_rw [ht]
    rw [← Finset.sum_div, ← Nat.cast_sum]
  obtain ⟨h₁, h₂⟩ := wheelPrefix M r hr
  have ha : ((∑ i ∈ Finset.range M, wheelTerm i r : ℕ) : ℝ) ≤
      (M : ℝ) * (wheelMean r : ℝ) + 14400 := by exact_mod_cast h₁
  have hb : (M : ℝ) * (wheelMean r : ℝ) ≤
      ((∑ i ∈ Finset.range M, wheelTerm i r : ℕ) : ℝ) + 14400 := by exact_mod_cast h₂
  rw [hsum, hm]
  have hcast : (M : ℝ) * ((wheelMean r : ℝ) / 32) = ((M * wheelMean r : ℕ) : ℝ) / 32 := by
    push_cast; ring
  rw [hcast, ← sub_div, abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 32)]
  have key : |((∑ i ∈ Finset.range M, wheelTerm i r : ℕ) : ℝ) - ((M * wheelMean r : ℕ) : ℝ)|
      ≤ 14400 := by
    have hc : ((M * wheelMean r : ℕ) : ℝ) = (M : ℝ) * (wheelMean r : ℝ) := by push_cast; ring
    rw [hc, abs_le]
    constructor <;> linarith
  have hk : |((∑ i ∈ Finset.range M, wheelTerm i r : ℕ) : ℝ) - ((M * wheelMean r : ℕ) : ℝ)| / 32
      ≤ 450 := by
    have := div_le_div_of_nonneg_right key (by norm_num : (0:ℝ) ≤ 32)
    have hnum : (14400:ℝ)/32 = 450 := by norm_num
    linarith
  linarith

/-! ### Elementary bounds -/

theorem len_upper (n : ℕ) (hn : 1 ≤ n) : (len n:ℝ) ≤ 2*(1+Real.log (n:ℝ)) := by
  have he : (2:ℝ)^(Nat.log 2 n) ≤ (n:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hl := Real.log_le_log (by positivity : 0 < (2:ℝ)^(Nat.log 2 n)) he
  rw [Real.log_pow] at hl
  have half : (1/2:ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  have hnat : len n ≤ Nat.log 2 n + 1 := by unfold len; omega
  have hr : (len n:ℝ) ≤ (Nat.log 2 n:ℝ) + 1 := by exact_mod_cast hnat
  linarith [mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (α := ℝ) (Nat.log 2 n))]

theorem model_abs (k : ℕ) : |model k| ≤ (30:ℝ)/8 := by
  unfold model
  split <;> norm_num

theorem model_nonneg (k : ℕ) : 0 ≤ model k := by
  unfold model
  split <;> norm_num

theorem A_model_bound (n h : ℕ) :
    |A n h model| ≤ ((n+1-h:ℕ):ℝ) * ((30:ℝ)/8)^2 := by
  unfold A
  have h1 (k : ℕ) : |model k * model (k+h)| ≤ ((30:ℝ)/8)^2 := by
    rw [abs_mul]
    calc |model k| * |model (k+h)|
        ≤ (30:ℝ)/8 * |model (k+h)| :=
          mul_le_mul_of_nonneg_right (model_abs k) (abs_nonneg _)
      _ ≤ (30:ℝ)/8 * ((30:ℝ)/8) :=
          mul_le_mul_of_nonneg_left (model_abs (k+h)) (by positivity)
      _ = ((30:ℝ)/8)^2 := by ring
  calc
    _ ≤ ∑ k ∈ Finset.range (n+1-h), |model k * model (k+h)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range (n+1-h), ((30:ℝ)/8)^2 := Finset.sum_le_sum fun k _ => h1 k
    _ = ((n+1-h:ℕ):ℝ) * ((30:ℝ)/8)^2 := by simp

theorem card_short (n : ℕ) :
    ((Finset.Icc 1 (min n (len n ^ 2))).card : ℝ) ≤ (len n:ℝ)^2 := by
  have h1 : (Finset.Icc 1 (min n (len n ^ 2))).card = min n (len n ^ 2) := by
    rw [Nat.card_Icc]
    omega
  have h2 : ((min n (len n ^ 2) : ℕ) : ℝ) ≤ (((len n)^2 : ℕ) : ℝ) := by
    exact_mod_cast min_le_right n (len n ^ 2)
  calc ((Finset.Icc 1 (min n (len n ^ 2))).card : ℝ)
      = ((min n (len n ^ 2) : ℕ) : ℝ) := by rw [h1]
    _ ≤ (((len n)^2 : ℕ) : ℝ) := h2
    _ = (len n:ℝ)^2 := by push_cast; ring

/-! ### The main budget -/

theorem main_budget :
    ∃ N : ℕ, ∀ n ≥ N, Even n →
      |(2:ℝ) * ∑ h ∈ Finset.Icc (len n ^ 2 + 1) n,
        ((n+1-h:ℕ):ℝ) * rho h * V n h| ≤ (n:ℝ) / 4608 := by
  obtain ⟨N₁, hN₁⟩ := Um_small (1/18432) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := long_fourier (1/16588800) (by norm_num)
  obtain ⟨N₃, hN₃⟩ := area_decay 2 (1/2332800) (by norm_num)
  refine ⟨max (max N₁ N₂) (max N₃ 1), ?_⟩
  intro n hn _
  have hn1 : 1 ≤ n := by
    have : max N₃ 1 ≤ n := le_trans (le_max_right (max N₁ N₂) (max N₃ 1)) hn
    omega
  have hn₁ : N₁ ≤ n := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ _)) hn
  have hn₂ : N₂ ≤ n := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ _)) hn
  have hn₃ : N₃ ≤ n := le_trans (le_trans (le_max_left N₃ 1) (le_max_right _ _)) hn
  have hn1r : (1:ℝ) ≤ n := by exact_mod_cast hn1
  let D := Finset.Icc (len n ^ 2 + 1) n
  let S1 := Finset.Icc 1 (min n (len n ^ 2))
  have hsplit : (∑ h ∈ D, ((n+1-h:ℕ):ℝ) * rho h * V n h) =
      (∑ h ∈ D, A n h model * V n h) +
      (∑ h ∈ D, (((n+1-h:ℕ):ℝ) * rho h - A n h model) * V n h) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro h _
    ring
  have hlag := lag_identity n
  have hD : 2 * (∑ h ∈ D, A n h model * V n h) =
      Um n - A n 0 model * V n 0 - 2 * (∑ h ∈ S1, A n h model * V n h) := by
    dsimp only [D, S1] at hlag ⊢
    linarith
  have hmain : (2:ℝ) * (∑ h ∈ D, ((n+1-h:ℕ):ℝ) * rho h * V n h) =
      (Um n - A n 0 model * V n 0 - 2 * (∑ h ∈ S1, A n h model * V n h)) +
      2 * (∑ h ∈ D, (((n+1-h:ℕ):ℝ) * rho h - A n h model) * V n h) := by
    rw [hsplit, mul_add, hD]
  have hU : Um n ≤ (1/18432) * (n:ℝ) := hN₁ n hn₁
  have hF : (∑ h ∈ D, |V n h|) ≤ (1/16588800) * (n:ℝ) := hN₂ n hn₂
  have hA : (1+Real.log (n:ℝ))^2 * area n ≤ 1/2332800 := hN₃ n hn₃
  have harea0 : 0 ≤ area n := area_nonneg n
  have hU0 : 0 ≤ Um n := Um_nonneg n
  have hA0 : |A n 0 model * V n 0| ≤ ((n+1:ℕ):ℝ) * ((30:ℝ)/8)^2 * area n := by
    rw [abs_mul]
    have h1 : |A n 0 model| ≤ ((n+1:ℕ):ℝ) * ((30:ℝ)/8)^2 := by
      simpa using A_model_bound n 0
    have h2 : |V n 0| ≤ area n := V_le_area n 0
    calc |A n 0 model| * |V n 0|
        ≤ (((n+1:ℕ):ℝ) * ((30:ℝ)/8)^2) * |V n 0| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ ≤ (((n+1:ℕ):ℝ) * ((30:ℝ)/8)^2) * area n :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  have hS1 : |2 * (∑ h ∈ S1, A n h model * V n h)| ≤
      2 * (S1.card:ℝ) * (((n+1:ℕ):ℝ) * ((30:ℝ)/8)^2) * area n := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have hsum : |∑ h ∈ S1, A n h model * V n h| ≤
        (S1.card:ℝ) * (((n+1:ℕ):ℝ) * ((30:ℝ)/8)^2 * area n) := by
      calc |∑ h ∈ S1, A n h model * V n h|
          ≤ ∑ h ∈ S1, |A n h model * V n h| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _h ∈ S1, ((n+1:ℕ):ℝ) * ((30:ℝ)/8)^2 * area n := by
          refine Finset.sum_le_sum fun h _ => ?_
          rw [abs_mul]
          have h1 : |A n h model| ≤ ((n+1:ℕ):ℝ) * ((30:ℝ)/8)^2 := by
            refine (A_model_bound n h).trans ?_
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (n+1) h) (by positivity)
          have h2 : |V n h| ≤ area n := V_le_area n h
          calc |A n h model| * |V n h|
              ≤ (((n+1:ℕ):ℝ) * ((30:ℝ)/8)^2) * |V n h| :=
                mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
            _ ≤ (((n+1:ℕ):ℝ) * ((30:ℝ)/8)^2) * area n :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (S1.card:ℝ) * (((n+1:ℕ):ℝ) * ((30:ℝ)/8)^2 * area n) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    calc 2 * |∑ h ∈ S1, A n h model * V n h|
        ≤ 2 * ((S1.card:ℝ) * (((n+1:ℕ):ℝ) * ((30:ℝ)/8)^2 * area n)) :=
          mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = 2 * (S1.card:ℝ) * (((n+1:ℕ):ℝ) * ((30:ℝ)/8)^2) * area n := by ring
  have hE : |2 * (∑ h ∈ D, (((n+1-h:ℕ):ℝ) * rho h - A n h model) * V n h)| ≤
      900 * ((1/16588800) * (n:ℝ)) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have hsum : |∑ h ∈ D, (((n+1-h:ℕ):ℝ) * rho h - A n h model) * V n h| ≤
        450 * (∑ h ∈ D, |V n h|) := by
      calc |∑ h ∈ D, (((n+1-h:ℕ):ℝ) * rho h - A n h model) * V n h|
          ≤ ∑ h ∈ D, |(((n+1-h:ℕ):ℝ) * rho h - A n h model) * V n h| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ h ∈ D, 450 * |V n h| := by
          refine Finset.sum_le_sum fun h _ => ?_
          rw [abs_mul]
          have herr : |((n+1-h:ℕ):ℝ) * rho h - A n h model| ≤ 450 := by
            rw [abs_sub_comm]
            exact wheelCorr (n+1-h) h
          exact mul_le_mul herr (le_refl _) (abs_nonneg _) (by norm_num)
        _ = 450 * (∑ h ∈ D, |V n h|) := (Finset.mul_sum ..).symm
    have h2 : 2 * |∑ h ∈ D, (((n+1-h:ℕ):ℝ) * rho h - A n h model) * V n h| ≤
        2 * (450 * ((1/16588800) * (n:ℝ))) := by
      have := mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left hF (by norm_num)))
        (by norm_num : (0:ℝ) ≤ 2)
      linarith
    linarith
  have htot : |(2:ℝ) * (∑ h ∈ D, ((n+1-h:ℕ):ℝ) * rho h * V n h)| ≤
      (1/18432) * (n:ℝ) +
      ((n+1:ℕ):ℝ) * ((30:ℝ)/8)^2 * area n +
      2 * (S1.card:ℝ) * (((n+1:ℕ):ℝ) * ((30:ℝ)/8)^2) * area n +
      900 * ((1/16588800) * (n:ℝ)) := by
    rw [hmain]
    have h1 : |Um n - A n 0 model * V n 0 - 2 * (∑ h ∈ S1, A n h model * V n h)| ≤
        Um n + |A n 0 model * V n 0| + |2 * (∑ h ∈ S1, A n h model * V n h)| := by
      have ha : |Um n - A n 0 model * V n 0 - 2 * (∑ h ∈ S1, A n h model * V n h)| ≤
          |Um n - A n 0 model * V n 0| + |2 * (∑ h ∈ S1, A n h model * V n h)| := by
        simpa using abs_sub_le (Um n - A n 0 model * V n 0)
          0 (2 * (∑ h ∈ S1, A n h model * V n h))
      have hb : |Um n - A n 0 model * V n 0| ≤ |Um n| + |A n 0 model * V n 0| := by
        simpa using abs_sub_le (Um n) 0 (A n 0 model * V n 0)
      have hc : |Um n| = Um n := abs_of_nonneg hU0
      linarith
    have h2 := abs_add_le (Um n - A n 0 model * V n 0 - 2 * (∑ h ∈ S1, A n h model * V n h))
      (2 * (∑ h ∈ D, (((n+1-h:ℕ):ℝ) * rho h - A n h model) * V n h))
    linarith
  have hcard : (S1.card:ℝ) ≤ (len n:ℝ)^2 := card_short n
  have hlen : (len n:ℝ) ≤ 2*(1+Real.log (n:ℝ)) := len_upper n hn1
  have hx0 : 0 ≤ 1 + Real.log (n:ℝ) := by linarith [Real.log_nonneg hn1r]
  have hx1 : (1:ℝ) ≤ 1 + Real.log (n:ℝ) := by linarith [Real.log_nonneg hn1r]
  have hnn : ((n+1:ℕ):ℝ) ≤ 2*(n:ℝ) := by push_cast; linarith
  have hcoeff : 1 + 2*(len n:ℝ)^2 ≤ 9*(1+Real.log (n:ℝ))^2 := by
    have hsq : (len n:ℝ)^2 ≤ 4*(1+Real.log (n:ℝ))^2 := by nlinarith
    nlinarith [show (1:ℝ) ≤ (1+Real.log (n:ℝ))^2 by nlinarith]
  have hbig : ((n+1:ℕ):ℝ) * ((30:ℝ)/8)^2 * area n +
      2 * (S1.card:ℝ) * (((n+1:ℕ):ℝ) * ((30:ℝ)/8)^2) * area n ≤ (n:ℝ)/9216 := by
    let C : ℝ := ((n+1:ℕ):ℝ) * ((30:ℝ)/8)^2 * area n
    have hC : 0 ≤ C := by positivity
    have hmul : 2 * (S1.card:ℝ) * (((n+1:ℕ):ℝ) * ((30:ℝ)/8)^2) * area n ≤
        (2*(len n:ℝ)^2) * C := by
      have heq : 2 * (S1.card:ℝ) * (((n+1:ℕ):ℝ) * ((30:ℝ)/8)^2) * area n =
          (2*(S1.card:ℝ)) * C := by dsimp [C]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (by linarith) hC
    have hstep : ((n+1:ℕ):ℝ) * ((30:ℝ)/8)^2 * area n +
        2 * (S1.card:ℝ) * (((n+1:ℕ):ℝ) * ((30:ℝ)/8)^2) * area n ≤
        (1 + 2*(len n:ℝ)^2) * C := by
      calc ((n+1:ℕ):ℝ) * ((30:ℝ)/8)^2 * area n +
          2 * (S1.card:ℝ) * (((n+1:ℕ):ℝ) * ((30:ℝ)/8)^2) * area n
          = C + 2 * (S1.card:ℝ) * (((n+1:ℕ):ℝ) * ((30:ℝ)/8)^2) * area n := by dsimp [C]
        _ ≤ C + (2*(len n:ℝ)^2) * C := add_le_add (le_refl _) hmul
        _ = (1 + 2*(len n:ℝ)^2) * C := by ring
    have hpre : (1 + 2*(len n:ℝ)^2) * ((n+1:ℕ):ℝ) ≤ 9*(1+Real.log (n:ℝ))^2 * (2*(n:ℝ)) :=
      mul_le_mul hcoeff hnn (by positivity) (by positivity)
    have hD2 : 0 ≤ ((30:ℝ)/8)^2 * area n := by positivity
    have hstep2 : (1 + 2*(len n:ℝ)^2) * C ≤
        9*(1+Real.log (n:ℝ))^2 * ((2*(n:ℝ)) * (((30:ℝ)/8)^2 * area n)) := by
      have heq : (1 + 2*(len n:ℝ)^2) * C =
          ((1 + 2*(len n:ℝ)^2) * ((n+1:ℕ):ℝ)) * (((30:ℝ)/8)^2 * area n) := by
        dsimp [C]; ring
      rw [heq]
      calc ((1 + 2*(len n:ℝ)^2) * ((n+1:ℕ):ℝ)) * (((30:ℝ)/8)^2 * area n)
          ≤ (9*(1+Real.log (n:ℝ))^2 * (2*(n:ℝ))) * (((30:ℝ)/8)^2 * area n) :=
            mul_le_mul_of_nonneg_right hpre hD2
        _ = 9*(1+Real.log (n:ℝ))^2 * ((2*(n:ℝ)) * (((30:ℝ)/8)^2 * area n)) := by ring
    have hstep3 : 9*(1+Real.log (n:ℝ))^2 * ((2*(n:ℝ)) * (((30:ℝ)/8)^2 * area n)) =
        (2025/8) * (n:ℝ) * ((1+Real.log (n:ℝ))^2 * area n) := by ring
    have hfin : (2025/8) * (n:ℝ) * ((1+Real.log (n:ℝ))^2 * area n) ≤
        (2025/8) * (n:ℝ) * (1/2332800) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have hnum : (2025/8 : ℝ) * (n:ℝ) * (1/2332800) = (n:ℝ)/9216 := by ring
    linarith
  have hfinal : (1/18432) * (n:ℝ) + 900 * ((1/16588800) * (n:ℝ)) = (n:ℝ)/9216 := by
    norm_num; ring
  linarith

end
end Conjectures.Cuts.Task17a78f24710ba10f4c21a84c_aux

theorem Conjectures.Cuts.Task17a78f24710ba10f4c21a84c :
    have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - ↑x6 / ↑x5| ≤ ↑(x2 x3) / (↑x5 * ↑x3)}; have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => if x5 ^ (3 : ℕ) ≤ x4 then x1 x5 else (0 : ℝ); have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => x1 x6 - x4 x5 x6; have x6 : ℕ → ℕ := fun (x6 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x6 / (2 : ℕ)); have x7 : ℕ → ℝ → ℝ := fun (x7 : ℕ) (x8 : ℝ) => (∑ x9 ∈ Finset.range (x6 x7), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑(x6 x7); have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | x9 ∉ x3 x8 ∧ (1 / 2 : ℝ) < x7 x8 x9}; have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => intervalIntegral ((x8 x9).indicator fun (x11 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x10 * x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x10 : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun (x10 x11 : ℕ) (x12 : ℕ → ℝ) => ∑ x13 ∈ Finset.range (x10 + (1 : ℕ) - x11), x12 x13 * x12 (x13 + x11); have x11 : ℕ → ℝ := fun (x11 : ℕ) => if (2 : ℕ) ∣ x11 then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ x11 then (2 : ℝ) else (1 : ℝ)) * if (5 : ℕ) ∣ x11 then (4 : ℝ) else (3 : ℝ) else (0 : ℝ); ∃ (x12 : ℕ), ∀ (x13 : ℕ), x12 ≤ x13 → Even x13 → |(2 : ℝ) * ∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13, ↑(x13 + (1 : ℕ) - x16) * x11 x16 * x9 x13 x16| ≤ ↑x13 / (4608 : ℝ) := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
  exact Conjectures.Cuts.Task17a78f24710ba10f4c21a84c_aux.main_budget
