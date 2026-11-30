import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Conjectures.Goldbach.MertensSmallRangeCert

open Finset
open SmallRangeInputs.GoldbachGridLog

namespace MertensMiddleMesh

-- Each composite under the cap has a prime divisor no larger than 1000.
-- Using the factorial gives a compact divisibility certificate for this test.
private def primeProduct : ℕ := 402387260077093773543702433923003985719374864210714632543799910429938512398629020592044208486969404800479988610197196058631666872994808558901323829669944590997424504087073759918823627727188732519779505950995276120874975462497043601418278094646496291056393887437886487337119181045825783647849977012476632889835955735432513185323958463075557409114262417474349347553428646576611667797396668820291207379143853719588249808126867838374559731746136085379534524221586593201928090878297308431392844403281231558611036976801357304216168747609675871348312025478589320767169132448426236131412508780208000261683151027341827977704784635868170164365024153691398281264810213092761244896359928705114964975419909342221566832572080821333186116811553615836546984046708975602900950537616475847728421889679646244945160765353408198901385442487984959953319101723355556602139450399736280750137837615307127761926849034352625200015888535147331611702103968175921510907788019393178114194545257223865541461062892187960223838971476088506276862967146674697562911234082439208160153780889893964518263243671616762179168909779911903754031274622289988005195444414282012187361745992642956581746628302955570299024324153181617210465832036786906117260158783520751516284225540265170483304226143974286933061690897968482590125458327168226458066526769958652682272807075781391858178889652208164348344825993266043367660176999612831860788386150279465955131156552036093988180612138558600301435694527224206344631797460594682573103790084024432438465657245014402821885252470935190620929023136493273497565513958720559654228749774011413346962715422845862377387538230483865688976461927383814900140767310446640259899490222221765904339901886018566526485061799702356193897017860040811889729918311021171229845901641921068884387121855646124960798722908519296819372388642614839657382291123125024186649353143970137428531926649875337218940694281434118520158014123344828015051399694290153483077644569099073152433278288269864602789864321139083506217095002597389863554277196742822248757586765752344220207573630569498825087968928162753848863396909959826280956121450994871701244516461260379029309120889086942028510640182154399457156805941872748998094254742173582401063677404595741785160829230135358081840096996372524230560855903700624271243416909004153690105933983835777939410970027753472000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev sumScale : ℕ := 10 ^ 15

set_option maxRecDepth 2500 in
private theorem primeProduct_eq :
    primeProduct = Nat.factorial 1000 := by
  decide +kernel

private def smallProduct : ℕ := 8222838654177922817725562880000000

private theorem smallProduct_eq : smallProduct = Nat.factorial 31 := by
  decide +kernel

private theorem prime_iff_coprime_factorial {n f : ℕ} (hf : f < n) (hn : n < (f + 1) ^ 2) :
    n.Coprime (Nat.factorial f) ↔ n.Prime := by
  by_cases hn1 : n = 1
  · subst n
    have hf0 : f = 0 := by omega
    subst f
    norm_num at hn
  · constructor
    · intro hc
      by_contra hp
      have hpF := Nat.minFac_prime hn1
      have hSq := Nat.minFac_sq_le_self (show 0 < n by omega) hp
      have hSmall : n.minFac ≤ f := by
        by_contra! hb
        exact (not_lt_of_ge ((Nat.pow_le_pow_left (show f + 1 ≤ n.minFac by omega) 2).trans hSq)) hn
      have hd : n.minFac ∣ Nat.factorial f := Nat.dvd_factorial hpF.pos hSmall
      have hg := Nat.dvd_gcd (Nat.minFac_dvd n) hd
      rw [Nat.coprime_iff_gcd_eq_one.mp hc] at hg
      exact hpF.not_dvd_one hg
    · intro hp
      exact hp.coprime_iff_not_dvd.mpr fun hd => (not_le_of_gt hf) (hp.dvd_factorial.mp hd)

private def isPrime (n : ℕ) : Bool :=
  if n ≤ 31 then decide n.Prime
  else if n ≤ 1000 then decide (n.Coprime smallProduct) else decide (n.Coprime primeProduct)

private theorem isPrime_correct {n : ℕ} (hn : n ≤ 1000000) : isPrime n = true ↔ n.Prime := by
  by_cases h : n ≤ 31
  · simp [isPrime, h]
  · by_cases hM : n ≤ 1000
    · rw [isPrime, ite_eq_right h, ite_eq_left hM, decide_eq_true_eq, smallProduct_eq]
      exact prime_iff_coprime_factorial (by omega) (by norm_num; omega)
    · rw [isPrime, ite_eq_right h, ite_eq_right hM, decide_eq_true_eq, primeProduct_eq]
      exact prime_iff_coprime_factorial (by omega) (by norm_num; omega)

private def charge (n : ℕ) : ℕ := if isPrime n then sumScale / n else 0

private def segment (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => segment a k + charge (a + k)

private def roundedSum (n : ℕ) : ℕ := ∑ p ∈ range n, charge p

private theorem roundedSum_add (a k : ℕ) : roundedSum (a + k) = roundedSum a + segment a k := by
  induction k with
  | zero => simp [segment]
  | succ k ih =>
    simp only [roundedSum, Nat.add_succ, sum_range_succ, segment] at ih ⊢
    rw [ih, Nat.add_assoc]

private noncomputable def primePrefix (n : ℕ) : ℝ :=
  ∑ p ∈ (range n).filter Nat.Prime, 1 / (p : ℝ)

private theorem primePrefix_mono : Monotone primePrefix := by
  intro a b h
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (range_mono h)
  · intro i _ _
    positivity

private theorem charge_bounds {p : ℕ} (hp : p ≤ 1000000) :
    (charge p : ℝ) / sumScale ≤ (if p.Prime then 1 / (p : ℝ) else 0) ∧
    (if p.Prime then 1 / (p : ℝ) else 0) ≤ ((charge p : ℝ) + 1) / sumScale := by
  by_cases h : p.Prime
  · have hp0 : 0 < (p : ℝ) := by exact_mod_cast h.pos
    have hS : (0 : ℝ) < sumScale := by norm_num
    rw [ite_eq_left h, charge, ite_eq_left ((isPrime_correct hp).2 h)]
    constructor
    · apply (div_le_div_iff₀ hS hp0).2
      simpa only [one_mul] using (show (((sumScale / p : ℕ) : ℝ) * (p : ℝ)) ≤ sumScale by
        exact_mod_cast Nat.div_mul_le_self sumScale p)
    · apply (div_le_div_iff₀ hp0 hS).2
      have ht := (Nat.lt_mul_of_div_lt (Nat.lt_succ_self (sumScale / p)) h.pos).le
      simpa only [one_mul] using (show (sumScale : ℝ) ≤
          (((sumScale / p : ℕ) : ℝ) + 1) * (p : ℝ) by exact_mod_cast ht)
  · have hf : ¬isPrime p = true := fun he => h ((isPrime_correct hp).1 he)
    rw [ite_eq_right h, charge, ite_eq_right hf, Nat.cast_zero, zero_div, zero_add]
    exact ⟨le_rfl, by positivity⟩

private theorem roundedSum_bounds {n : ℕ} (hn : n ≤ 1000000) :
    (roundedSum n : ℝ) / sumScale ≤ primePrefix n ∧
    primePrefix n ≤ ((roundedSum n : ℝ) + n) / sumScale := by
  have hs (p : ℕ) (hp : p ∈ range n) :=
    charge_bounds ((Nat.le_of_lt (mem_range.mp hp)).trans hn)
  constructor
  · simp only [roundedSum, primePrefix, Nat.cast_sum, sum_div, sum_filter]
    exact sum_le_sum fun p hp => (hs p hp).1
  · rw [primePrefix, sum_filter]
    apply (sum_le_sum fun p hp => (hs p hp).2).trans
    simp only [roundedSum, Nat.cast_sum, ← sum_div, sum_add_distrib, sum_const,
      card_range, nsmul_eq_mul, mul_one, le_refl]

private def logTwoLower : ℕ := 693147180

private theorem logTwoLower_le :
    (logTwoLower : ℝ) / scale ≤ Real.log 2 := by
  norm_num [logTwoLower, scale]
  linarith only [Real.log_two_gt_d9]

private def coreLower (u v : ℕ) : ℕ :=
  logTwoLower - coreUpper (2 * v) u

private theorem coreLower_le_log (u v : ℕ) (hv : 0 < v) (hvu : v ≤ u) (huv : u ≤ 2 * v) :
    (coreLower u v : ℝ) / scale ≤ Real.log ((u : ℝ) / (v : ℝ)) := by
  have hu : 0 < u := hv.trans_le hvu
  have hvR : 0 < (v : ℝ) := by exact_mod_cast hv
  have huR : 0 < (u : ℝ) := by exact_mod_cast hu
  have hr : 1 ≤ (u : ℝ) / (v : ℝ) := (le_div_iff₀ hvR).2 (by simpa only [one_mul] using (show (v : ℝ) ≤ (u : ℝ) by exact_mod_cast hvu))
  have hNonneg := Real.log_nonneg hr
  by_cases h : coreUpper (2 * v) u ≤ logTwoLower
  · have complement := log_le_coreUpper (2 * v) u hu huv (by omega)
    have hexpr : Real.log (((2 * v : ℕ) : ℝ) / u) =
        Real.log 2 - Real.log ((u : ℝ) / v) := by
      push_cast
      rw [Real.log_div (by positivity) huR.ne', Real.log_mul (by norm_num) hvR.ne',
        Real.log_div huR.ne' hvR.ne']
      ring
    rw [hexpr] at complement
    rw [coreLower, Nat.cast_sub h, sub_div]
    linarith only [complement, logTwoLower_le]
  · rw [coreLower, Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero, zero_div]
    exact hNonneg

private def logLower (u v : ℕ) : ℕ :=
  let k := Nat.log 2 (u / v)
  k * logTwoLower + coreLower u (v * 2 ^ k)

private theorem logLower_le_log (u v : ℕ) (hv : 0 < v) (hvu : v ≤ u) :
    (logLower u v : ℝ) / scale ≤ Real.log ((u : ℝ) / (v : ℝ)) := by
  let k := Nat.log 2 (u / v)
  have hquot : 0 < u / v := (Nat.le_div_iff_mul_le hv).2 (by simpa using hvu)
  have hlow : v * 2 ^ k ≤ u := by
    simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hv).1
      (Nat.pow_log_le_self 2 hquot.ne')
  have hhigh : u ≤ 2 * (v * 2 ^ k) := by
    have h := (Nat.div_lt_iff_lt_mul hv).1 (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (u / v))
    simpa [k, pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h.le
  have hvR : 0 < (v : ℝ) := by exact_mod_cast hv
  have hfactor : (u : ℝ) / (v : ℝ) = (2 : ℝ) ^ k * ((u : ℝ) / ((v * 2 ^ k : ℕ) : ℝ)) := by
    push_cast
    field_simp [hvR.ne']
  have huR : 0 < (u : ℝ) := by exact_mod_cast hv.trans_le hvu
  have hw : 0 < v * 2 ^ k := Nat.mul_pos hv (by positivity)
  have hwR : (0 : ℝ) < ((v * 2 ^ k : ℕ) : ℝ) := by exact_mod_cast hw
  rw [hfactor, Real.log_mul (pow_ne_zero _ (by norm_num)) (div_pos huR hwR).ne', Real.log_pow]
  change (((k * logTwoLower + coreLower u (v * 2 ^ k) : ℕ) : ℝ) / scale) ≤ _
  push_cast
  rw [add_div, mul_div_assoc]
  have hCore := coreLower_le_log u (v * 2 ^ k) hw hlow hhigh
  push_cast at hCore
  exact add_le_add (mul_le_mul_of_nonneg_left logTwoLower_le (Nat.cast_nonneg k)) hCore

private def logLogLower (n : ℕ) : ℕ := logLower (logLower n 1) scale

private theorem logLogLower_le {n : ℕ} (h : scale ≤ logLower n 1) (hn : 1 ≤ n) :
    (logLogLower n : ℝ) / scale ≤ Real.log (Real.log (n : ℝ)) := by
  have hOuter := logLower_le_log (logLower n 1) scale (by decide) h
  have hInner := logLower_le_log n 1 (by decide) hn
  simp only [Nat.cast_one, div_one] at hInner
  have hP : (0 : ℝ) < (logLower n 1 : ℝ) / scale := by
    have hh : (0 : ℕ) < logLower n 1 := (by decide : 0 < scale).trans_le h
    exact div_pos (by exact_mod_cast hh) (by norm_num [scale])
  exact hOuter.trans (Real.log_le_log hP hInner)

private def upperDen (n : ℕ) : ℕ := (n.sqrt + 1) * logUpper n 1

private theorem sqrt_mul_log_le {b : ℕ} {x : ℝ} (h : x ≤ b) (hx : 1 < x) :
    Real.sqrt x * Real.log x ≤ (upperDen b : ℝ) / scale := by
  have hLog := log_le_logUpper b 1 (by decide) (by exact_mod_cast (show (1 : ℝ) ≤ (b : ℝ) from hx.le.trans h))
  simp only [Nat.cast_one, div_one] at hLog
  have hxP : 0 < x := by linarith
  have hSq : ((b : ℝ)) ≤ ((b.sqrt + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast (Nat.lt_succ_sqrt' b).le
  have hSqrt : Real.sqrt x ≤ ((b.sqrt + 1 : ℕ) : ℝ) := by
    exact Real.sqrt_le_iff.mpr ⟨by positivity, h.trans hSq⟩
  have hxlog : Real.log x ≤ (logUpper b 1 : ℝ) / scale :=
    (Real.log_le_log hxP h).trans hLog
  unfold upperDen
  push_cast at hSqrt ⊢
  rw [mul_div_assoc]
  exact mul_le_mul hSqrt hxlog (Real.log_pos hx).le (by positivity)

private def next (a : ℕ) : ℕ := min 1000000 (a + max 1 (a / 2560))

-- Use the left reciprocal sum and the right logarithm for the lower bound.
-- For the upper bound, reverse the endpoints and round the denominator up.
private def edgePass (a s b t : ℕ) : Bool := decide
  (scale ≤ logLower a 1 ∧
    (logLogUpper b + 261498000) * sumScale ≤ s * scale ∧
    (t + b) * scale * upperDen b ≤
      sumScale * ((logLogLower a + 261497000) * upperDen b + 2 * scale ^ 2))

private def walk (a s : ℕ) : ℕ → ℕ × ℕ × Bool
  | 0 => (a, s, true)
  | k + 1 =>
    let b := next a
    let t := s + segment a (b - a)
    if edgePass a s b t then walk b t k else (b, t, false)

private def estimate (x : ℝ) : Prop :=
  Real.log (Real.log x) + 0.261498 ≤ primePrefix ⌈x⌉₊ ∧
  primePrefix ⌈x⌉₊ ≤ Real.log (Real.log x) + 0.261497 + 2 / (Real.sqrt x * Real.log x)

set_option maxRecDepth 2500 in
private theorem estimate_on_edge {a s b t : ℕ}
    (ha : 22000 ≤ a) (hab : a ≤ b) (hb : b ≤ 1000000)
    (hs : roundedSum a = s) (ht : roundedSum b = t) (he : edgePass a s b t = true)
    (x : ℝ) (hxa : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ)) : estimate x := by
  have hData : scale ≤ logLower a 1 ∧
      (logLogUpper b + 261498000) * sumScale ≤ s * scale ∧
      (t + b) * scale * upperDen b ≤
      sumScale * ((logLogLower a + 261497000) * upperDen b + 2 * scale ^ 2) := by
    exact of_decide_eq_true he
  obtain ⟨hApprox, hLower, hUpper⟩ := hData
  have haR : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (show 1 < a by omega)
  have hx : (1 : ℝ) < x := haR.trans_le hxa
  have loga := Real.log_pos haR
  have logx := Real.log_pos hx
  have hLogMono (z y : ℝ) (hz : 1 < z) (hzy : z ≤ y) :
      Real.log (Real.log z) ≤ Real.log (Real.log y) :=
    Real.log_le_log (Real.log_pos hz) (Real.log_le_log (by linarith) hzy)
  have hS : (0 : ℝ) < sumScale := by norm_num
  have hL : (0 : ℝ) < scale := by norm_num [scale]
  have hloCeil : a ≤ ⌈x⌉₊ := by
    exact_mod_cast hxa.trans (Nat.le_ceil x)
  have hhiCeil : ⌈x⌉₊ ≤ b := Nat.ceil_le.mpr hxb
  constructor
  · have hc : (logLogUpper b : ℝ) / scale + 0.261498 ≤ (s : ℝ) / sumScale := by
      have hg : ((logLogUpper b : ℝ) + 261498000) * sumScale ≤ (s : ℝ) * scale := by
        exact_mod_cast hLower
      rw [show (0.261498 : ℝ) = (261498000 : ℝ) / scale by norm_num [scale], ← add_div]
      exact (div_le_div_iff₀ hL hS).2 hg
    calc
      _ ≤ Real.log (Real.log (b : ℝ)) + 0.261498 :=
        by exact add_le_add (hLogMono x b hx hxb) le_rfl
      _ ≤ (logLogUpper b : ℝ) / scale + 0.261498 :=
        by exact add_le_add (log_log_le_logLogUpper b (by omega)) le_rfl
      _ ≤ (s : ℝ) / sumScale := hc
      _ ≤ primePrefix a := by rw [← hs]; exact (roundedSum_bounds (hab.trans hb)).1
      _ ≤ _ := primePrefix_mono hloCeil
  · have hDen : Real.sqrt x * Real.log x ≤ (upperDen b : ℝ) / scale :=
      sqrt_mul_log_le hxb hx
    have hMul : 0 < Real.sqrt x * Real.log x := mul_pos (Real.sqrt_pos.2 (by linarith)) logx
    have hD : (0 : ℝ) < (upperDen b : ℝ) := by
      have h := (lt_of_lt_of_le hMul hDen)
      simpa using (lt_div_iff₀ hL).mp h
    have hLog := logLogLower_le hApprox (by omega : 1 ≤ a)
    have hArith : (↑t + (b : ℝ)) * scale * (upperDen b : ℝ) ≤
        (sumScale : ℝ) * (((logLogLower a : ℝ) + 261497000) * (upperDen b : ℝ) +
          2 * (scale : ℝ) ^ 2) := by exact_mod_cast hUpper
    have hUp : ((t : ℝ) + b) / sumScale ≤ ((logLogLower a : ℝ) / scale + 0.261497) +
        2 / ((upperDen b : ℝ) / scale) := by
      rw [show (0.261497 : ℝ) = (261497000 : ℝ) / scale by norm_num [scale]]
      field_simp
      nlinarith only [hArith]
    calc
      _ ≤ primePrefix b := primePrefix_mono hhiCeil
      _ ≤ ((t : ℝ) + b) / sumScale := by rw [← ht]; exact (roundedSum_bounds hb).2
      _ ≤ ((logLogLower a : ℝ) / scale + 0.261497) + 2 / ((upperDen b : ℝ) / scale) := hUp
      _ ≤ _ := add_le_add (add_le_add (hLog.trans (hLogMono a x haR hxa)) le_rfl)
        (div_le_div_of_nonneg_left (by norm_num) hMul hDen)

private def verified (a s : ℕ) : Prop :=
  22000 ≤ a ∧ a ≤ 1000000 ∧ roundedSum a = s ∧
  ∀ x : ℝ, 22000 < x → x ≤ (a : ℝ) → estimate x

private theorem verified_step {a s : ℕ} (h : verified a s)
    (he : edgePass a s (next a) (s + segment a (next a - a)) = true) :
    verified (next a) (s + segment a (next a - a)) := by
  obtain ⟨ha, hcap, hs, hInterval⟩ := h
  have hab : a ≤ next a := le_min hcap (Nat.le_add_right _ _)
  have hb : next a ≤ 1000000 := min_le_left _ _
  have hp : roundedSum (next a) = s + segment a (next a - a) := by
    have hm := roundedSum_add a (next a - a)
    rw [Nat.add_sub_of_le hab, hs] at hm
    exact hm
  refine ⟨ha.trans hab, hb, hp, ?_⟩
  intro x h0 hx
  by_cases hxa : x ≤ (a : ℝ)
  · exact hInterval x h0 hxa
  · exact estimate_on_edge ha hab hb hs hp he x (le_of_not_ge hxa) hx

set_option maxRecDepth 2500 in
private theorem verified_extend (k : ℕ) {a s b t : ℕ} (h : verified a s)
    (hw : walk a s k = (b, t, true)) : verified b t := by
  induction k generalizing a s b t with
  | zero =>
    simp [walk] at hw
    obtain ⟨ha, hs⟩ := hw
    simpa only [ha, hs] using h
  | succ k ih =>
    change (if edgePass a s (next a) (s + segment a (next a - a))
      then walk (next a) (s + segment a (next a - a)) k
      else (next a, s + segment a (next a - a), false)) = (b, t, true) at hw
    split at hw
    · rename_i he
      exact ih (verified_step h he) hw
    · simp at hw

set_option maxRecDepth 2500 in
private theorem start_below_exp : (22000 : ℝ) < Real.exp 10 := by
  have h := log_le_logUpper 22000 1 (by decide) (by decide)
  have hh : logUpper 22000 1 = 9998797860 := by decide +kernel
  rw [hh] at h
  norm_num [scale] at h
  apply (Real.log_lt_log_iff (by norm_num) (Real.exp_pos _)).1
  rw [Real.log_exp]
  exact h.trans_lt (by norm_num)


-- Rounded reciprocal sum at the initial grid point.
private theorem initial0 : roundedSum 0 = 0 := by simp [roundedSum]

set_option maxRecDepth 10000 in
private theorem initial4096 : roundedSum 4096 = 2382047110411316 := by
  calc
    roundedSum 4096 = roundedSum 0 + segment 0 4096 := roundedSum_add 0 4096
    _ = 2382047110411316 := by rw [initial0]; decide +kernel

set_option maxRecDepth 10000 in
private theorem initial8192 : roundedSum 8192 = 2460884831132957 := by
  calc
    roundedSum 8192 = roundedSum 4096 + segment 4096 4096 := roundedSum_add 4096 4096
    _ = 2460884831132957 := by rw [initial4096]; decide +kernel

set_option maxRecDepth 10000 in
private theorem initial12288 : roundedSum 12288 = 2504673900706103 := by
  calc
    roundedSum 12288 = roundedSum 8192 + segment 8192 4096 := roundedSum_add 8192 4096
    _ = 2504673900706103 := by rw [initial8192]; decide +kernel

set_option maxRecDepth 10000 in
private theorem initial16384 : roundedSum 16384 = 2534972570492427 := by
  calc
    roundedSum 16384 = roundedSum 12288 + segment 12288 4096 := roundedSum_add 12288 4096
    _ = 2534972570492427 := by rw [initial12288]; decide +kernel

set_option maxRecDepth 10000 in
private theorem initial20480 : roundedSum 20480 = 2557405058692776 := by
  calc
    roundedSum 20480 = roundedSum 16384 + segment 16384 4096 := roundedSum_add 16384 4096
    _ = 2557405058692776 := by rw [initial16384]; decide +kernel

set_option maxRecDepth 10000 in
private theorem initial22000 : roundedSum 22000 = 2564559750876304 := by
  calc
    roundedSum 22000 = roundedSum 20480 + segment 20480 1520 := roundedSum_add 20480 1520
    _ = 2564559750876304 := by rw [initial20480]; decide +kernel

private theorem cert22000 : verified 22000 2564559750876304 := by
  refine ⟨by decide, by decide, initial22000, ?_⟩
  intro x hx hx'
  exact (not_lt_of_ge hx' hx).elim

-- Each block recomputes the rounded sum and checks both endpoint inequalities.
set_option maxRecDepth 10000 in
private theorem cert26095 : verified 26095 2581388080558162 :=
  verified_extend 464 cert22000 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert30189 : verified 30189 2595569328874355 :=
  verified_extend 391 cert26095 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert34285 : verified 34285 2607924118046035 :=
  verified_extend 339 cert30189 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert38379 : verified 38379 2618616351608515 :=
  verified_extend 301 cert34285 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert42460 : verified 42460 2628235877617876 :=
  verified_extend 266 cert38379 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert46550 : verified 46550 2636559075304867 :=
  verified_extend 243 cert42460 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert50632 : verified 50632 2644423143919192 :=
  verified_extend 221 cert46550 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert54728 : verified 54728 2651579550123593 :=
  verified_extend 204 cert50632 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert58810 : verified 58810 2658255860350790 :=
  verified_extend 189 cert54728 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert62891 : verified 62891 2664177702491135 :=
  verified_extend 175 cert58810 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert66985 : verified 66985 2669832046376907 :=
  verified_extend 165 cert62891 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert71060 : verified 71060 2675078314681847 :=
  verified_extend 154 cert66985 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert75156 : verified 75156 2680102300585292 :=
  verified_extend 146 cert71060 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert79239 : verified 79239 2684781948371013 :=
  verified_extend 138 cert75156 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert83307 : verified 83307 2689312126730937 :=
  verified_extend 130 cert79239 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert87371 : verified 87371 2693402507586934 :=
  verified_extend 124 cert83307 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert91435 : verified 91435 2697429214121425 :=
  verified_extend 118 cert87371 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert95503 : verified 95503 2701323200955603 :=
  verified_extend 113 cert91435 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert99596 : verified 99596 2704911437072953 :=
  verified_extend 109 cert95503 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert103676 : verified 103676 2708356389874572 :=
  verified_extend 104 cert99596 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert107748 : verified 107748 2711640229258428 :=
  verified_extend 100 cert103676 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert111820 : verified 111820 2714820405700471 :=
  verified_extend 96 cert107748 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert115907 : verified 115907 2717946493725790 :=
  verified_extend 93 cert111820 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert119959 : verified 119959 2720812076638473 :=
  verified_extend 89 cert115907 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert124016 : verified 124016 2723730860736315 :=
  verified_extend 86 cert119959 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert128104 : verified 128104 2726428560301291 :=
  verified_extend 84 cert124016 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert132185 : verified 132185 2729111628706333 :=
  verified_extend 81 cert128104 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert136232 : verified 136232 2731667815864746 :=
  verified_extend 78 cert132185 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert140298 : verified 140298 2734193098603200 :=
  verified_extend 76 cert136232 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert144376 : verified 144376 2736562055326647 :=
  verified_extend 74 cert140298 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert148452 : verified 148452 2738877931778689 :=
  verified_extend 72 cert144376 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert152536 : verified 152536 2741270436111302 :=
  verified_extend 70 cert148452 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert156604 : verified 156604 2743418891906579 :=
  verified_extend 68 cert152536 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert160661 : verified 160661 2745543606955204 :=
  verified_extend 66 cert156604 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert164696 : verified 164696 2747609059803233 :=
  verified_extend 64 cert160661 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert168764 : verified 168764 2749534261710358 :=
  verified_extend 63 cert164696 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert172805 : verified 172805 2751542387005762 :=
  verified_extend 61 cert168764 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert176868 : verified 176868 2753469231602292 :=
  verified_extend 60 cert172805 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert180964 : verified 180964 2755358277085461 :=
  verified_extend 59 cert176868 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert185008 : verified 185008 2757172551609749 :=
  verified_extend 57 cert180964 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert189070 : verified 189070 2759012190448935 :=
  verified_extend 56 cert185008 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert193149 : verified 193149 2760780578322973 :=
  verified_extend 55 cert189070 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert197235 : verified 197235 2762455944981211 :=
  verified_extend 54 cert193149 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert201259 : verified 201259 2764102601014312 :=
  verified_extend 52 cert197235 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert205281 : verified 205281 2765691808630701 :=
  verified_extend 51 cert201259 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert209305 : verified 209305 2767322472331144 :=
  verified_extend 50 cert205281 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert213325 : verified 213325 2768894178266861 :=
  verified_extend 49 cert209305 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert217420 : verified 217420 2770407788367493 :=
  verified_extend 49 cert213325 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert221512 : verified 221512 2771938627139464 :=
  verified_extend 48 cert217420 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert225589 : verified 225589 2773428211409778 :=
  verified_extend 47 cert221512 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert229657 : verified 229657 2774899648436191 :=
  verified_extend 46 cert225589 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert233706 : verified 233706 2776289964723190 :=
  verified_extend 45 cert229657 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert237734 : verified 237734 2777592601619672 :=
  verified_extend 44 cert233706 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert241740 : verified 241740 2778977482334625 :=
  verified_extend 43 cert237734 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert245809 : verified 245809 2780339368907277 :=
  verified_extend 43 cert241740 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert249856 : verified 249856 2781682991500097 :=
  verified_extend 42 cert245809 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert253867 : verified 253867 2782941567381651 :=
  verified_extend 41 cert249856 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert257945 : verified 257945 2784196186751666 :=
  verified_extend 41 cert253867 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert261986 : verified 261986 2785419723337921 :=
  verified_extend 40 cert257945 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert265986 : verified 265986 2786631974902173 :=
  verified_extend 39 cert261986 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert270050 : verified 270050 2787897083230080 :=
  verified_extend 39 cert265986 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert274066 : verified 274066 2789058918197997 :=
  verified_extend 38 cert270050 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert278147 : verified 278147 2790243433818552 :=
  verified_extend 38 cert274066 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert282176 : verified 282176 2791421121385634 :=
  verified_extend 37 cert278147 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert286264 : verified 286264 2792532964555750 :=
  verified_extend 37 cert282176 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert290300 : verified 290300 2793618587908817 :=
  verified_extend 36 cert286264 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert294390 : verified 294390 2794713310919739 :=
  verified_extend 36 cert290300 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert298426 : verified 298426 2795765877881745 :=
  verified_extend 35 cert294390 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert302514 : verified 302514 2796814229201609 :=
  verified_extend 35 cert298426 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert306541 : verified 306541 2797930784523885 :=
  verified_extend 34 cert302514 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert310622 : verified 310622 2798945119046674 :=
  verified_extend 34 cert306541 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert314633 : verified 314633 2799978132396347 :=
  verified_extend 33 cert310622 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert318699 : verified 318699 2801010598020886 :=
  verified_extend 33 cert314633 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert322689 : verified 322689 2802030352949849 :=
  verified_extend 32 cert318699 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert326733 : verified 326733 2803015740559802 :=
  verified_extend 32 cert322689 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert330825 : verified 330825 2804010307732011 :=
  verified_extend 32 cert326733 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert334839 : verified 334839 2804947721837930 :=
  verified_extend 31 cert330825 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert338902 : verified 338902 2805912461613713 :=
  verified_extend 31 cert334839 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert342880 : verified 342880 2806807006199409 :=
  verified_extend 30 cert338902 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert346907 : verified 346907 2807726057869704 :=
  verified_extend 30 cert342880 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert350978 : verified 350978 2808634558438599 :=
  verified_extend 30 cert346907 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert354963 : verified 354963 2809552528939352 :=
  verified_extend 29 cert350978 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert358991 : verified 358991 2810426459782241 :=
  verified_extend 29 cert354963 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert363065 : verified 363065 2811265645981530 :=
  verified_extend 29 cert358991 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert367043 : verified 367043 2812147651265383 :=
  verified_extend 28 cert363065 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert371063 : verified 371063 2812922757048446 :=
  verified_extend 28 cert367043 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert375131 : verified 375131 2813791093864223 :=
  verified_extend 28 cert371063 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert379092 : verified 379092 2814602579210936 :=
  verified_extend 27 cert375131 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert383099 : verified 383099 2815405565908167 :=
  verified_extend 27 cert379092 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert387145 : verified 387145 2816231347492589 :=
  verified_extend 27 cert383099 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert391235 : verified 391235 2817050855381452 :=
  verified_extend 27 cert387145 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert395216 : verified 395216 2817879912400577 :=
  verified_extend 26 cert391235 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert399235 : verified 399235 2818647636864283 :=
  verified_extend 26 cert395216 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert403298 : verified 403298 2819397787678204 :=
  verified_extend 26 cert399235 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert407241 : verified 407241 2820108479254661 :=
  verified_extend 25 cert403298 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert411226 : verified 411226 2820888047681312 :=
  verified_extend 25 cert407241 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert415248 : verified 415248 2821650266567266 :=
  verified_extend 25 cert411226 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert419310 : verified 419310 2822402682658832 :=
  verified_extend 25 cert415248 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert423247 : verified 423247 2823117176239254 :=
  verified_extend 24 cert419310 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert427220 : verified 427220 2823827491239225 :=
  verified_extend 24 cert423247 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert431232 : verified 431232 2824565996645098 :=
  verified_extend 24 cert427220 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert435279 : verified 435279 2825329988697466 :=
  verified_extend 24 cert431232 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert439368 : verified 439368 2826018369543858 :=
  verified_extend 24 cert435279 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert443320 : verified 443320 2826743381690855 :=
  verified_extend 23 cert439368 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert447309 : verified 447309 2827412707662204 :=
  verified_extend 23 cert443320 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert451334 : verified 451334 2828113650179729 :=
  verified_extend 23 cert447309 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert455394 : verified 455394 2828759895443566 :=
  verified_extend 23 cert451334 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert459314 : verified 459314 2829413700420944 :=
  verified_extend 22 cert455394 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert463265 : verified 463265 2830022872310580 :=
  verified_extend 22 cert459314 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert467253 : verified 467253 2830685007130006 :=
  verified_extend 22 cert463265 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert471273 : verified 471273 2831381881981895 :=
  verified_extend 22 cert467253 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert475330 : verified 475330 2832045307606163 :=
  verified_extend 22 cert471273 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert479420 : verified 479420 2832715691944590 :=
  verified_extend 22 cert475330 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert483358 : verified 483358 2833345127750432 :=
  verified_extend 21 cert479420 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert487328 : verified 487328 2833932330220239 :=
  verified_extend 21 cert483358 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert491330 : verified 491330 2834578166124643 :=
  verified_extend 21 cert487328 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert495367 : verified 495367 2835210541188350 :=
  verified_extend 21 cert491330 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert499435 : verified 499435 2835839837166179 :=
  verified_extend 21 cert495367 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert503343 : verified 503343 2836416347996143 :=
  verified_extend 20 cert499435 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert507280 : verified 507280 2837019979647081 :=
  verified_extend 20 cert503343 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert511249 : verified 511249 2837611012648045 :=
  verified_extend 20 cert507280 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert515248 : verified 515248 2838193585624918 :=
  verified_extend 20 cert511249 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert519278 : verified 519278 2838808356059003 :=
  verified_extend 20 cert515248 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert523341 : verified 523341 2839401144239412 :=
  verified_extend 20 cert519278 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert527433 : verified 527433 2840019708079393 :=
  verified_extend 20 cert523341 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert531353 : verified 531353 2840573118084986 :=
  verified_extend 19 cert527433 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert535300 : verified 535300 2841111259410301 :=
  verified_extend 19 cert531353 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert539278 : verified 539278 2841680798127737 :=
  verified_extend 19 cert535300 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert543284 : verified 543284 2842233136067360 :=
  verified_extend 19 cert539278 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert547321 : verified 547321 2842763157196825 :=
  verified_extend 19 cert543284 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert551388 : verified 551388 2843342036950635 :=
  verified_extend 19 cert547321 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert555484 : verified 555484 2843894951590738 :=
  verified_extend 19 cert551388 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert559395 : verified 559395 2844409801195325 :=
  verified_extend 18 cert555484 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert563331 : verified 563331 2844947824047474 :=
  verified_extend 18 cert559395 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert567297 : verified 567297 2845459059228813 :=
  verified_extend 18 cert563331 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert571289 : verified 571289 2846007065719330 :=
  verified_extend 18 cert567297 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert575311 : verified 575311 2846533848612318 :=
  verified_extend 18 cert571289 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert579360 : verified 579360 2847065626469911 :=
  verified_extend 18 cert575311 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert583438 : verified 583438 2847603989963499 :=
  verified_extend 18 cert579360 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert587316 : verified 587316 2848121549131569 :=
  verified_extend 17 cert583438 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert591219 : verified 591219 2848606961278096 :=
  verified_extend 17 cert587316 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert595150 : verified 595150 2849117713528744 :=
  verified_extend 17 cert591219 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert599105 : verified 599105 2849605060028364 :=
  verified_extend 17 cert595150 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert603089 : verified 603089 2850110785230181 :=
  verified_extend 17 cert599105 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert607097 : verified 607097 2850608216611295 :=
  verified_extend 17 cert603089 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert611133 : verified 611133 2851115495009236 :=
  verified_extend 17 cert607097 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert615196 : verified 615196 2851601500218769 :=
  verified_extend 17 cert611133 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert619285 : verified 619285 2852119981932651 :=
  verified_extend 17 cert615196 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert623160 : verified 623160 2852569105504316 :=
  verified_extend 16 cert619285 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert627057 : verified 627057 2853025072695114 :=
  verified_extend 16 cert623160 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert630980 : verified 630980 2853470218182964 :=
  verified_extend 16 cert627057 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert634926 : verified 634926 2853952084218767 :=
  verified_extend 16 cert630980 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert638899 : verified 638899 2854396485647513 :=
  verified_extend 16 cert634926 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert642895 : verified 642895 2854842758271716 :=
  verified_extend 16 cert638899 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert646918 : verified 646918 2855318805190933 :=
  verified_extend 16 cert642895 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert650964 : verified 650964 2855784230397442 :=
  verified_extend 16 cert646918 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert655036 : verified 655036 2856263536787130 :=
  verified_extend 16 cert650964 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert658877 : verified 658877 2856683646838392 :=
  verified_extend 15 cert655036 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert662740 : verified 662740 2857125555796252 :=
  verified_extend 15 cert658877 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert666626 : verified 666626 2857567897098791 :=
  verified_extend 15 cert662740 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert670535 : verified 670535 2857994165897238 :=
  verified_extend 15 cert666626 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert674468 : verified 674468 2858432839801992 :=
  verified_extend 15 cert670535 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert678422 : verified 678422 2858854190511549 :=
  verified_extend 15 cert674468 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert682402 : verified 682402 2859317180618260 :=
  verified_extend 15 cert678422 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert686403 : verified 686403 2859745269111168 :=
  verified_extend 15 cert682402 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert690429 : verified 690429 2860183980018362 :=
  verified_extend 15 cert686403 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert694478 : verified 694478 2860618641554640 :=
  verified_extend 15 cert690429 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert698551 : verified 698551 2861060845745566 :=
  verified_extend 15 cert694478 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert702374 : verified 702374 2861447694392045 :=
  verified_extend 14 cert698551 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert706218 : verified 706218 2861870813669134 :=
  verified_extend 14 cert702374 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert710083 : verified 710083 2862285966037544 :=
  verified_extend 14 cert706218 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert713969 : verified 713969 2862694664108759 :=
  verified_extend 14 cert710083 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert717877 : verified 717877 2863081574570088 :=
  verified_extend 14 cert713969 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert721805 : verified 721805 2863487180692228 :=
  verified_extend 14 cert717877 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert725756 : verified 725756 2863898917419553 :=
  verified_extend 14 cert721805 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert729727 : verified 729727 2864309761034010 :=
  verified_extend 14 cert725756 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert733722 : verified 733722 2864700615673547 :=
  verified_extend 14 cert729727 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert737737 : verified 737737 2865115190234200 :=
  verified_extend 14 cert733722 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert741775 : verified 741775 2865512639497763 :=
  verified_extend 14 cert737737 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert745835 : verified 745835 2865885081778582 :=
  verified_extend 14 cert741775 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert749917 : verified 749917 2866287553525478 :=
  verified_extend 14 cert745835 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert753728 : verified 753728 2866665300891881 :=
  verified_extend 13 cert749917 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert757557 : verified 757557 2867031913409422 :=
  verified_extend 13 cert753728 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert761407 : verified 761407 2867420317639366 :=
  verified_extend 13 cert757557 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert765276 : verified 765276 2867802831854902 :=
  verified_extend 13 cert761407 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert769165 : verified 769165 2868184736490014 :=
  verified_extend 13 cert765276 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert773073 : verified 773073 2868559520445608 :=
  verified_extend 13 cert769165 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert777002 : verified 777002 2868919516067430 :=
  verified_extend 13 cert773073 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert780949 : verified 780949 2869294390218755 :=
  verified_extend 13 cert777002 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert784919 : verified 784919 2869677588065297 :=
  verified_extend 13 cert780949 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert788907 : verified 788907 2870055006678114 :=
  verified_extend 13 cert784919 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert792917 : verified 792917 2870433035050963 :=
  verified_extend 13 cert788907 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert796946 : verified 796946 2870815440846454 :=
  verified_extend 13 cert792917 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert800996 : verified 800996 2871193402482896 :=
  verified_extend 13 cert796946 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert805067 : verified 805067 2871554507057888 :=
  verified_extend 13 cert800996 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert809157 : verified 809157 2871913844659036 :=
  verified_extend 13 cert805067 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert812953 : verified 812953 2872265268471971 :=
  verified_extend 12 cert809157 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert816765 : verified 816765 2872601537775557 :=
  verified_extend 12 cert812953 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert820597 : verified 820597 2872949665225762 :=
  verified_extend 12 cert816765 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert824445 : verified 824445 2873308324928841 :=
  verified_extend 12 cert820597 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert828313 : verified 828313 2873659277294470 :=
  verified_extend 12 cert824445 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert832197 : verified 832197 2874003724539276 :=
  verified_extend 12 cert828313 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert836101 : verified 836101 2874338218143836 :=
  verified_extend 12 cert832197 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert840022 : verified 840022 2874673519136426 :=
  verified_extend 12 cert836101 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert843963 : verified 843963 2875017938306068 :=
  verified_extend 12 cert840022 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert847921 : verified 847921 2875356025915854 :=
  verified_extend 12 cert843963 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert851898 : verified 851898 2875701939922103 :=
  verified_extend 12 cert847921 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert855894 : verified 855894 2876029836358423 :=
  verified_extend 12 cert851898 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert859908 : verified 859908 2876372554019252 :=
  verified_extend 12 cert855894 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert863942 : verified 863942 2876720635207467 :=
  verified_extend 12 cert859908 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert867994 : verified 867994 2877076320046789 :=
  verified_extend 12 cert863942 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert872066 : verified 872066 2877415423705399 :=
  verified_extend 12 cert867994 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert876156 : verified 876156 2877766619398185 :=
  verified_extend 12 cert872066 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert879923 : verified 879923 2878078664445421 :=
  verified_extend 11 cert876156 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert883705 : verified 883705 2878397332932615 :=
  verified_extend 11 cert879923 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert887505 : verified 887505 2878705586776728 :=
  verified_extend 11 cert883705 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert891320 : verified 891320 2879010303927072 :=
  verified_extend 11 cert887505 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert895152 : verified 895152 2879330512737929 :=
  verified_extend 11 cert891320 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert899000 : verified 899000 2879647105142861 :=
  verified_extend 11 cert895152 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert902865 : verified 902865 2879945668179895 :=
  verified_extend 11 cert899000 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert906746 : verified 906746 2880257315531611 :=
  verified_extend 11 cert902865 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert910645 : verified 910645 2880592977832099 :=
  verified_extend 11 cert906746 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert914559 : verified 914559 2880880093585119 :=
  verified_extend 11 cert910645 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert918491 : verified 918491 2881203048168684 :=
  verified_extend 11 cert914559 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert922440 : verified 922440 2881512668136145 :=
  verified_extend 11 cert918491 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert926406 : verified 926406 2881842601589584 :=
  verified_extend 11 cert922440 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert930390 : verified 930390 2882150645797817 :=
  verified_extend 11 cert926406 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert934390 : verified 934390 2882452011310628 :=
  verified_extend 11 cert930390 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert938407 : verified 938407 2882769188429225 :=
  verified_extend 11 cert934390 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert942440 : verified 942440 2883080722801183 :=
  verified_extend 11 cert938407 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert946493 : verified 946493 2883384605262808 :=
  verified_extend 11 cert942440 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert950563 : verified 950563 2883689270840580 :=
  verified_extend 11 cert946493 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert954650 : verified 954650 2883996857803953 :=
  verified_extend 11 cert950563 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert958381 : verified 958381 2884267634008830 :=
  verified_extend 10 cert954650 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert962126 : verified 962126 2884560245565699 :=
  verified_extend 10 cert958381 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert965886 : verified 965886 2884843436713739 :=
  verified_extend 10 cert962126 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert969661 : verified 969661 2885119325326346 :=
  verified_extend 10 cert965886 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert973450 : verified 973450 2885415766550772 :=
  verified_extend 10 cert969661 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert977254 : verified 977254 2885690543759784 :=
  verified_extend 10 cert973450 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert981073 : verified 981073 2885958122070889 :=
  verified_extend 10 cert977254 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert984907 : verified 984907 2886233819896299 :=
  verified_extend 10 cert981073 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert988756 : verified 988756 2886514527663054 :=
  verified_extend 10 cert984907 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert992620 : verified 992620 2886795134358553 :=
  verified_extend 10 cert988756 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert996499 : verified 996499 2887071633836244 :=
  verified_extend 10 cert992620 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem cert1000000 : verified 1000000 2887328099528470 :=
  verified_extend 9 cert996499 (by decide +kernel)

end MertensMiddleMesh

open MertensMiddleMesh in
theorem Conjectures.Cuts.Task405ad22f3ddbf08b772029c0 : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), Real.exp (10 : ℝ) < x2 → x2 ≤ (10 : ℝ) ^ (6 : ℕ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ∧ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ≤ Real.log (Real.log x2) + x1 + (2 : ℝ) / (√x2 * Real.log x2)) := by
  dsimp only
  intro x hx htop
  have hcap : x ≤ (1000000 : ℝ) := by norm_num at htop ⊢; exact htop
  have hlo := start_below_exp.trans hx
  have h := cert1000000.2.2.2 x hlo hcap
  obtain ⟨hl, hu⟩ := h
  obtain ⟨hMlo, hMhi⟩ := Conjectures.Goldbach.MertensSmallRangeCert.1
  have hx1 : 1 < x := by linarith
  have hslack : (0 : ℝ) ≤ 2964e-9 / Real.log x :=
    div_nonneg (by norm_num) (Real.log_pos hx1).le
  change _ ≤ primePrefix ⌈x⌉₊ ∧ primePrefix ⌈x⌉₊ ≤ _
  constructor
  · linarith only [hl, hMhi, hslack]
  · linarith only [hu, hMlo]
