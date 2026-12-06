import GoldbachBridge.ShortCofactorFold
import Mathlib.NumberTheory.Bertrand

namespace GoldbachBridge.RoughReflection

private noncomputable def fourSection (a b c d t : ℝ) : ℝ :=
  threeSection a b c t - threeSection a b c (t-d)

private theorem four_mirror (a b c d t : ℝ) :
    fourSection a b c d (a+b+c+d-t) = -fourSection a b c d t := by
  unfold fourSection
  rw [show a+b+c+d-t = a+b+c-(t-d) by ring, three_section_mirror,
    show a+b+c-(t-d)-d = a+b+c-t by ring, three_section_mirror]
  ring

private theorem four_first {a b c d t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) (ht : t ≤ a) :
    fourSection a b c d t = (max t 0)^2 := by
  rw [fourSection, three_section_first_interval ha hab hbc ht,
    three_section_first_interval ha hab hbc (by linarith),
    max_eq_right (show t-d ≤ 0 by linarith)]
  ring

private theorem four_above {a b c d t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) (ht : a+b+c+d ≤ t) :
    fourSection a b c d t = 0 := by
  have h := four_mirror a b c d t
  rw [four_first ha hab hbc hcd (by linarith), max_eq_right (by linarith)] at h
  linarith

/-- An entire region of seven logarithmic prime-factor profiles has an exact
positive quadratic fold. The cutoff is half the sum of all seven steps. -/
theorem rank_seven_cell {a b c d u v w T : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) (hu : 0 ≤ u)
    (hcenter : 2*T = a+b+c+d+u+v+w)
    (huSide : a+b+c+d ≤ T-u) (hvSide : a+b+c+d ≤ T-v)
    (hcut : 0 ≤ T-u-v) (hfirst : T-u-v ≤ a) :
    iterDiff [a,b,c,d,u,v,w] (fun x => (max (T-x) 0)^2) 0 = 2*(T-u-v)^2 := by
  let F := fourSection a b c d
  have hfour (x : ℝ) :
      iterDiff [a,b,c,d] (fun y => (max (T-y) 0)^2) x = F (T-x) := by
    change iterDiff [a,b,c] _ x - iterDiff [a,b,c] _ (x+d) = _
    rw [three_section_at_translate, three_section_at_translate]
    dsimp [F, fourSection]
    rw [show T-(x+d) = T-x-d by ring]
  have mirror (s t : ℝ) (heq : s+t = a+b+c+d) : F s = -F t := by
    change fourSection a b c d s = _
    rw [show s = a+b+c+d-t by linarith]
    exact four_mirror a b c d t
  have ht : F T = 0 := four_above ha hab hbc hcd (by linarith)
  have htu : F (T-u) = 0 := four_above ha hab hbc hcd huSide
  have htv : F (T-v) = 0 := four_above ha hab hbc hcd hvSide
  have htuv : F (T-(v+u)) = (T-u-v)^2 := by
    rw [show T-(v+u) = T-u-v by ring]
    exact (four_first ha hab hbc hcd hfirst).trans (by rw [max_eq_left hcut])
  change stepDiff w (stepDiff v (stepDiff u (iterDiff [a,b,c,d] _))) 0 = _
  simp only [stepDiff, zero_add, hfour, sub_zero]
  rw [mirror (T-w) (T-(v+u)) (by linarith),
    mirror (T-(w+u)) (T-v) (by linarith), mirror (T-(w+v)) (T-u) (by linarith),
    mirror (T-(w+v+u)) T (by linarith), ht, htu, htv, htuv]
  ring

private theorem prime_log_interval {s : ℝ} (hs : 0 ≤ s) :
    ∃ p : ℕ, p.Prime ∧ s < Real.log p ∧ Real.log p ≤ s+Real.log 2 := by
  have hfloor : 1 ≤ ⌊Real.exp s⌋₊ :=
    (Nat.one_le_floor_iff _).mpr (Real.one_le_exp hs)
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul _ (by omega : ⌊Real.exp s⌋₊ ≠ 0)
  refine ⟨p, hp, (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hp.pos)).mpr (Nat.lt_of_floor_lt hlo), ?_⟩
  have htwo : (p:ℝ) ≤ 2 * Real.exp s := calc
    (p:ℝ) ≤ 2*(⌊Real.exp s⌋₊:ℝ) := by exact_mod_cast hhi
    _ ≤ _ := by gcongr; exact Nat.floor_le (Real.exp_pos _).le
  have h := Real.log_le_log (Nat.cast_pos.mpr hp.pos) htwo
  rwa [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, add_comm] at h

private theorem physical_square_scale {m : ℕ} (hl : 0 < Real.log m) :
    divisorFunctional m (fun x => rootWeight 2 (x / Real.log m)) =
      (2 / Real.log m)^2 *
        divisorFunctional m (fun x => (max (Real.log m/2-x) 0)^2) := by
  have scale (x : ℝ) : rootWeight 2 (x / Real.log m) =
      (2 / Real.log m)^2 * (max (Real.log m/2-x) 0)^2 := by
    have h : 1-2*(x/Real.log m) = (2 / Real.log m)*(Real.log m/2-x) := by
      field_simp
    unfold rootWeight
    rw [h, ← mul_pow, mul_max_of_nonneg _ _ (by positivity : 0 ≤ 2 / Real.log m), mul_zero]
  unfold divisorFunctional
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp only [scale]
  ring

private theorem lt_of_prime_log_lt {a b : ℕ} (ha : Nat.Prime a) (hb : Nat.Prime b)
    (h : Real.log a < Real.log b) : a < b := by
  exact_mod_cast (Real.log_lt_log_iff (Nat.cast_pos.mpr ha.pos) (Nat.cast_pos.mpr hb.pos)).mp h

/-- A central prime and a squarefree seven-prime partner giving a uniformly
positive value of the compact test for all primorial cutoffs up to log Y. -/
def AdverseSeventhPair (p m : ℕ) : Prop :=
  Nat.Prime p ∧ Even (p+m) ∧ p ∈ central (p+m) ∧ m ∈ central (p+m) ∧
    Squarefree m ∧ m.primeFactors.card = 7 ∧
    ∀ z : ℕ, (z:ℝ) ≤ Real.log (p+m:ℕ) →
      (1:ℝ)/1250 < squareRootCompositeTest (p+m) (primorial z) m

/-- Primality and the logarithmic band used for one factor of the squarefree product. -/
structure PrimeInBand (n k : ℕ) (t : ℝ) : Prop where
  prime : Nat.Prime n
  lower : (k:ℝ)*t < Real.log n
  upper : Real.log n ≤ ((k:ℝ)+1)*t

/-- The fixed-box sign estimate applies to every central opposite prime, with
the least factor, target and compact test all evaluated on the same integers. -/
theorem seven_prime_profile {a b c d u v w p : ℕ} {t : ℝ} (ht : 24 ≤ t)
    (haBand : PrimeInBand a 27 t) (hbBand : PrimeInBand b 29 t)
    (hcBand : PrimeInBand c 31 t) (hdBand : PrimeInBand d 33 t)
    (huBand : PrimeInBand u 400 t) (hvBand : PrimeInBand v 500 t)
    (hwBand : PrimeInBand w 820 t) (hp : Nat.Prime p)
    (hp2 : p ≤ 2*[a,b,c,d,u,v,w].prod) (hm2 : [a,b,c,d,u,v,w].prod ≤ 2*p) :
    [a,b,c,d,u,v,w].prod.minFac = a ∧ AdverseSeventhPair p [a,b,c,d,u,v,w].prod := by
  obtain ⟨ha, ha₁, ha₂⟩ := haBand
  obtain ⟨hb, hb₁, hb₂⟩ := hbBand
  obtain ⟨hc, hc₁, hc₂⟩ := hcBand
  obtain ⟨hd, hd₁, hd₂⟩ := hdBand
  obtain ⟨hu, hu₁, hu₂⟩ := huBand
  obtain ⟨hv, hv₁, hv₂⟩ := hvBand
  obtain ⟨hw, hw₁, hw₂⟩ := hwBand
  norm_num at ha₁ ha₂ hb₁ hb₂ hc₁ hc₂ hd₁ hd₂ hu₁ hu₂ hv₁ hv₂ hw₁ hw₂
  have hl2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hab := lt_of_prime_log_lt ha hb (by linarith)
  have hbc := lt_of_prime_log_lt hb hc (by linarith)
  have hcd := lt_of_prime_log_lt hc hd (by linarith)
  have hdu := lt_of_prime_log_lt hd hu (by linarith)
  have huv := lt_of_prime_log_lt hu hv (by linarith)
  have hvw := lt_of_prime_log_lt hv hw (by linarith)
  let ps := [a,b,c,d,u,v,w]
  let m := ps.prod
  change p ≤ 2*m at hp2
  change m ≤ 2*p at hm2
  have hprimes (i : ℕ) (hi : i ∈ ps) : Nat.Prime i := by
    simp [ps] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have horder : ps.Pairwise (· < ·) := by
    simp [ps, List.pairwise_cons]
    omega
  have hdist : ps.Nodup := horder.imp (fun h => ne_of_lt h)
  have hm0 : m ≠ 0 := List.prod_ne_zero fun h => (hprimes 0 h).ne_zero rfl
  have hperm := Nat.primeFactorsList_unique (show ps.prod = m from rfl) hprimes
  have hsf := (Nat.squarefree_iff_nodup_primeFactorsList hm0).mpr (hperm.nodup_iff.mp hdist)
  have hfactors : m.primeFactors = ps.toFinset :=
    (List.toFinset_eq_of_perm _ _ hperm).symm
  have hrank : m.primeFactors.card = 7 := by
    rw [hfactors, List.toFinset_card_of_nodup hdist]; rfl
  have htotal : Real.log m = Real.log a + Real.log b + Real.log c + Real.log d +
      Real.log u + Real.log v + Real.log w := by
    rw [show m = ps.prod from rfl, log_prime_list_prod _ hprimes]
    simp [ps, add_assoc]
  have hmLog : 0 < Real.log m := by linarith
  let T := Real.log m / 2
  let e := T-Real.log u-Real.log v
  have he : Real.log m < 100*e := by dsimp [e,T]; linarith
  have hcell := rank_seven_cell (T := T)
    (a := Real.log a) (b := Real.log b) (c := Real.log c) (d := Real.log d)
    (u := Real.log u) (v := Real.log v) (w := Real.log w)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by dsimp [T]; linarith) (by dsimp [T]; linarith) (by dsimp [T]; linarith)
    (by dsimp [T]; linarith) (by dsimp [T]; linarith)
  have hraw : divisorFunctional m (fun x => (max (Real.log m/2-x) 0)^2) = 2*e^2 := by
    have H := divisorFunctional_prime_list ps (n := 1) one_ne_zero hprimes hdist
      (fun i _ => Nat.coprime_one_right i) (fun x => (max (T-x) 0)^2)
    simp only [mul_one] at H
    rw [show m = ps.prod from rfl, H]
    simpa [ps, e, divisorFunctional, Nat.divisors_one, Finset.sum_singleton, muReal,
      ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.cast_one, Real.log_one, one_mul]
      using hcell
  have hweight : (1:ℝ)/1250 < divisorFunctional m (fun x => rootWeight 2 (x / Real.log m)) := by
    rw [physical_square_scale hmLog, hraw]
    have hratio : (1:ℝ)/100 < e / Real.log m := (lt_div_iff₀ hmLog).mpr (by linarith)
    have hs := pow_lt_pow_left₀ hratio (by norm_num) (by decide : (2:ℕ) ≠ 0)
    calc
      (1:ℝ)/1250 = 8*((1:ℝ)/100)^2 := by norm_num
      _ < 8*(e / Real.log m)^2 := by linarith
      _ = _ := by ring
  let Y := p+m
  have ha2 : 2 < a := (lt_of_prime_log_lt Nat.prime_two ha (by norm_num; linarith))
  have hwM : 2*w < m := by
    apply (Nat.cast_lt (α := ℝ)).mp
    apply (Real.log_lt_log_iff (Nat.cast_pos.mpr (Nat.mul_pos (by decide : 0 < 2) hw.pos))
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0))).mp
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr hw.ne_zero)]
    linarith
  have hpbig : w < p := by omega
  have least (i : ℕ) (hi : i ∈ ps) : a ≤ i := by
    simp [ps] at hi; omega
  have hadiv : a ∣ m := List.dvd_prod (show a ∈ ps by simp [ps])
  have hmin : m.minFac = a := by
    apply le_antisymm (Nat.minFac_le_of_dvd ha.two_le hadiv)
    have hm1 : m ≠ 1 := by omega
    have hin := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hm1, Nat.minFac_dvd m, hm0⟩
    exact least _ (List.mem_toFinset.mp (hfactors ▸ hin))
  have hodd (i : ℕ) (hi : i ∈ ps) : Odd i :=
    (hprimes i hi).odd_of_ne_two (by have := least i hi; omega)
  have hmodd : Odd m := by
    simpa [m, ps] using (hodd a (by simp [ps])).mul ((hodd b (by simp [ps])).mul
      ((hodd c (by simp [ps])).mul ((hodd d (by simp [ps])).mul
        ((hodd u (by simp [ps])).mul ((hodd v (by simp [ps])).mul (hodd w (by simp [ps])))))))
  have heven : Even Y := (hp.odd_of_ne_two (by omega)).add_odd hmodd
  have hY : Y ≤ 3*m := by dsimp [Y]; omega
  have hcap : Real.log Y < (a:ℝ) := by
    have hpos : 0 < Y := by dsimp [Y]; omega
    have hlogY := Real.log_le_log (Nat.cast_pos.mpr hpos) (by exact_mod_cast hY : (Y:ℝ) ≤ 3*(m:ℝ))
    rw [Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr hm0)] at hlogY
    have hlog3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
    have hlin := Real.add_one_le_exp (13*t)
    have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ 13*t+1) hlin 2
    have hBig : (13*t+1)^2 < (a:ℝ) := calc
      _ ≤ (Real.exp (13*t))^2 := hsq
      _ = Real.exp (26*t) := by rw [sq, ← Real.exp_add]; congr 1; ring
      _ < a := (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr ha.pos)).mp (by linarith)
    nlinarith only [hlogY, hlog3, hl2, htotal, ha₂, hb₂, hc₂, hd₂, hu₂, hv₂,
      hw₂, ht, hBig, mul_nonneg (by linarith : 0 ≤ t) (sub_nonneg.mpr ht)]
  refine ⟨hmin, hp, heven,
    (by change p ∈ central (p+m); simp only [central, Finset.mem_filter, Finset.mem_range]; omega),
    (by change m ∈ central (p+m); simp only [central, Finset.mem_filter, Finset.mem_range]; omega),
    hsf, hrank, ?_⟩
  intro z hz
  have hcopY : m.Coprime Y := Nat.coprime_add_self_right.mpr
    (hp.coprime_iff_not_dvd.mpr (by
      intro h
      have hin := Nat.mem_primeFactors.mpr ⟨hp,h,hm0⟩
      have hps : p ∈ ps := List.mem_toFinset.mp (hfactors ▸ hin)
      simp [ps] at hps; omega)).symm
  have hcopW : m.Coprime (primorial z) := by
    change ps.prod.Coprime (primorial z)
    rw [Nat.coprime_comm, Nat.coprime_list_prod_right_iff]
    intro i hi
    apply Nat.Coprime.symm
    apply (hprimes i hi).coprime_iff_not_dvd.mpr
    rw [(hprimes i hi).dvd_primorial_iff]
    have hza : z < a := by exact_mod_cast hz.trans_lt hcap
    have := least i hi
    omega
  have hcompact (i : ℕ) (hi : i ∈ m.primeFactors) :
      (2:ℝ)/10^8*Real.log m ≤ Real.log i ∧ Real.log i ≤ (495:ℝ)/1000*Real.log m := by
    have hi' : i ∈ ps := List.mem_toFinset.mp (hfactors ▸ hi)
    have himax : i ≤ w := by simp [ps] at hi'; omega
    have hl := Real.log_le_log (Nat.cast_pos.mpr ha.pos) (Nat.cast_le.mpr (least i hi') : (a:ℝ) ≤ i)
    have hh := Real.log_le_log (Nat.cast_pos.mpr (hprimes i hi').pos) (Nat.cast_le.mpr himax : (i:ℝ) ≤ w)
    constructor <;> linarith
  unfold squareRootCompositeTest
  dsimp only
  rw [if_pos ⟨hsf, hcopY.mul_right hcopW, Or.inr ⟨Or.inr (Or.inl hrank), hcompact⟩⟩]
  exact hweight

/-- Fix the opposite prime AND the least prime divisor within a positive-width
logarithmic interval. Bertrand's theorem supplies five intermediate primes and
then a final prime that puts their product strictly between p and 2p inclusive. -/
theorem prescribed_prime_and_least_factor {p a : ℕ} (hp : Nat.Prime p) (ha : Nat.Prime a)
    {t : ℝ} (ht : 24 ≤ t) (hscale : 2*Real.log p = 3681*t)
    (ha₁ : 27*t < Real.log a) (ha₂ : Real.log a ≤ 109/4*t) :
    ∃ m : ℕ, p < m ∧ m ≤ 2*p ∧ m.minFac = a ∧ AdverseSeventhPair p m := by
  have hl2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  obtain ⟨b, hb, hb₁, hb₂⟩ := prime_log_interval (by linarith : 0 ≤ 29*t)
  obtain ⟨c, hc, hc₁, hc₂⟩ := prime_log_interval (by linarith : 0 ≤ 31*t)
  obtain ⟨d, hd, hd₁, hd₂⟩ := prime_log_interval (by linarith : 0 ≤ 33*t)
  obtain ⟨u, hu, hu₁, hu₂⟩ := prime_log_interval (by linarith : 0 ≤ 400*t)
  obtain ⟨v, hv, hv₁, hv₂⟩ := prime_log_interval (by linarith : 0 ≤ 500*t)
  let S := Real.log a + Real.log b + Real.log c + Real.log d + Real.log u + Real.log v
  obtain ⟨w, hw, hw₁', hw₂'⟩ := prime_log_interval (s := Real.log p - S) (by dsimp [S]; linarith)
  have hw₁ : 820*t < Real.log w := by dsimp [S] at hw₁'; linarith
  have hw₂ : Real.log w ≤ 821*t := by dsimp [S] at hw₂'; linarith
  let m := [a,b,c,d,u,v,w].prod
  have hprimes (i : ℕ) (hi : i ∈ [a,b,c,d,u,v,w]) : Nat.Prime i := by
    simp at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hm0 : m ≠ 0 := List.prod_ne_zero fun h => (hprimes 0 h).ne_zero rfl
  have htotal : Real.log m = S + Real.log w := by
    rw [show m = [a,b,c,d,u,v,w].prod from rfl, log_prime_list_prod _ hprimes]
    simp [S,add_assoc]
  have hpm : p < m := by
    apply (Nat.cast_lt (α := ℝ)).mp
    apply (Real.log_lt_log_iff (Nat.cast_pos.mpr hp.pos) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0))).mp
    dsimp [S] at hw₁'; linarith
  have hm2 : m ≤ 2*p := by
    apply (Nat.cast_le (α := ℝ)).mp
    apply (Real.log_le_log_iff (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0))
      (Nat.cast_pos.mpr (Nat.mul_pos (by decide : 0 < 2) hp.pos))).mp
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr hp.ne_zero)]
    dsimp [S] at hw₂'; linarith
  refine ⟨m, hpm, hm2, seven_prime_profile ht ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp (by omega) hm2⟩
  all_goals constructor <;> first | assumption | push_cast; linarith

/-- Every sufficiently large prescribed prime has logarithmically many distinct
partners in its next dyadic interval satisfying the full arithmetic sign test. -/
theorem every_large_prime_has_adverse_partners {p : ℕ} (hp : Nat.Prime p)
    (hsize : 44172 ≤ Real.log p) :
    ∃ f : Fin ⌊Real.log p / 7362⌋₊ → ℕ, Function.Injective f ∧
      ∀ i, p < f i ∧ f i ≤ 2*p ∧ AdverseSeventhPair p (f i) := by
  let t := 2*Real.log p/3681
  let k := ⌊Real.log p/7362⌋₊
  have ht : 24 ≤ t := by dsimp [t]; linarith
  have hscale : 2*Real.log p = 3681*t := by dsimp [t]; ring
  have hk : (k:ℝ) ≤ t/4 := by
    have h := Nat.floor_le (by linarith : 0 ≤ Real.log p/7362)
    dsimp [k,t]; linarith
  have bands (i : Fin k) :
      ∃ a : ℕ, Nat.Prime a ∧ 27*t+(i.val:ℝ) < Real.log a ∧
        Real.log a ≤ 27*t+(i.val:ℝ)+1 := by
    obtain ⟨a, ha, hlo, hhi⟩ := prime_log_interval (s := 27*t+(i.val:ℝ)) (by positivity)
    exact ⟨a,ha,hlo,by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]⟩
  choose a ha hlo hhi using bands
  have partners (i : Fin k) :
      ∃ m : ℕ, p < m ∧ m ≤ 2*p ∧ m.minFac = a i ∧ AdverseSeventhPair p m := by
    have hi : (i.val:ℝ) + 1 ≤ (k:ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    exact prescribed_prime_and_least_factor hp (ha i) ht hscale
      (by linarith [hlo i, Nat.cast_nonneg (α := ℝ) i.val]) (by linarith [hhi i])
  choose f hpf hfp hmin hpair using partners
  have ordered {i j : Fin k} (hij : i < j) : Real.log (a i) < Real.log (a j) := by
    have h : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hij)
    linarith [hhi i, hlo j]
  refine ⟨f, ?_, fun i => ⟨hpf i, hfp i, hpair i⟩⟩
  intro i j heq
  have hsame : a i = a j := (hmin i).symm.trans ((congrArg Nat.minFac heq).trans (hmin j))
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((ordered h).ne (congrArg (fun x : ℕ => Real.log x) hsame))
  · exact h
  · exact False.elim ((ordered h).ne (congrArg (fun x : ℕ => Real.log x) hsame.symm))

/-- The project wheel cuts at log Y / (log log Y)^2. -/
theorem adverse_pair_project_wheel {p m : ℕ} (h : AdverseSeventhPair p m)
    (hsize : 4 ≤ Real.log (p+m:ℕ)) :
    let L := Real.log (p+m:ℕ)
    (1:ℝ)/1250 < squareRootCompositeTest (p+m) (primorial ⌊L / (Real.log L)^2⌋₊) m := by
  intro L
  have hlog4 : (1:ℝ) ≤ Real.log 4 := by
    have h₄ := Real.le_log_one_add_of_nonneg (by norm_num : (0:ℝ) ≤ 3)
    norm_num at h₄
    linarith
  have hlog : 1 ≤ Real.log L := hlog4.trans (Real.log_le_log (by norm_num) hsize)
  apply h.2.2.2.2.2.2
  exact (Nat.floor_le (div_nonneg (by dsimp [L]; linarith) (sq_nonneg _))).trans
    (div_le_self (by dsimp [L]; linarith) (by nlinarith [sq_nonneg (Real.log L-1)]))

/-- No finite threshold removes all positive seventh-rank terms on central
prime reflections. All cutoffs up to the log of the actual target are allowed. -/
theorem unbounded_adverse_rank_seven (N : ℕ) :
    ∃ Y p m : ℕ, N < Y ∧ Even Y ∧ p+m = Y ∧ p ∈ central Y ∧ m ∈ central Y ∧
      Nat.Prime p ∧ Squarefree m ∧ m.primeFactors.card = 7 ∧
      ∀ z : ℕ, (z:ℝ) ≤ Real.log Y →
        (1:ℝ)/1250 < squareRootCompositeTest Y (primorial z) m := by
  obtain ⟨p, hb, hp⟩ := Nat.exists_infinite_primes (max (N+1) ⌈Real.exp 44172⌉₊)
  have hN := (le_max_left (N+1) ⌈Real.exp 44172⌉₊).trans hb
  have hsize : 44172 ≤ Real.log p := by
    apply (Real.le_log_iff_exp_le (Nat.cast_pos.mpr hp.pos)).mpr
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hb))
  obtain ⟨f, _, hf⟩ := every_large_prime_has_adverse_partners hp hsize
  have hk : 1 ≤ ⌊Real.log p / 7362⌋₊ := (Nat.one_le_floor_iff _).mpr (by linarith)
  let i : Fin ⌊Real.log p/7362⌋₊ := ⟨0, by omega⟩
  obtain ⟨_, _, _, heven, hpc, hmc, hsq, hr, hall⟩ := hf i
  exact ⟨p+f i,p,f i,by omega,heven,rfl,hpc,hmc,hp,hsq,hr,hall⟩

end GoldbachBridge.RoughReflection
