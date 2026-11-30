import Mathlib

namespace MertensPeriodic75

def pp (i : ℕ) : ℕ := (2 ^ 128) ^ (i / 128) * 2 ^ Nat.mod i 128

theorem pp_eq (i : ℕ) : pp i = 2 ^ i := by
  rw [pp, ← pow_mul, ← pow_add]
  exact congrArg (fun j : ℕ => (2 : ℕ) ^ j) (Nat.div_add_mod i 128)

def prepMask (w d : ℕ) : ℕ :=
  (pp (d * (2 + w / d)) - 1) / (pp d - 1) * (pp d - 2)

private def digits (d n : ℕ) : ℕ :=
  (∑ k ∈ Finset.range n, (2 ^ d : ℕ) ^ k) * (2 ^ d - 2)

private theorem prepMask_eq (w d : ℕ) (hd : 2 ≤ d) :
    prepMask w d = digits d (2 + w / d) := by
  have hb : 1 < (2 : ℕ) ^ d := one_lt_pow₀ (by decide) (by omega)
  simp only [prepMask, pp_eq, pow_mul, digits]
  rw [← geom_sum_mul_of_one_le hb.le, Nat.mul_div_cancel _ (by omega)]

private theorem digits_succ (d n : ℕ) :
    digits d (n + 1) = 2 ^ d * digits d n + (2 ^ d - 2) := by
  simp only [digits, geom_sum_succ]
  ring

private theorem digits_bit (d n j : ℕ) (hd : 2 ≤ d) (hj : j < d * n)
    (hn : ¬ d ∣ j) : (digits d n).testBit j = true := by
  have hb : 1 < (2 : ℕ) ^ d := one_lt_pow₀ (by decide) (by omega)
  induction n generalizing j with
  | zero => simp at hj
  | succ n ih =>
    rw [digits_succ, Nat.testBit_two_pow_mul_add _ (by omega)]
    split_ifs with h
    · have hpos : j ≠ 0 := fun he => hn (he ▸ dvd_zero d)
      have hbit : (1 : ℕ).testBit j = false :=
        Nat.testBit_lt_two_pow (one_lt_pow₀ (by decide) hpos)
      rw [show (2 : ℕ) = 1 + 1 by decide, Nat.testBit_two_pow_sub_succ hb, hbit]
      simp [h]
    · apply ih (j - d)
      · rw [Nat.mul_succ] at hj
        omega
      · intro hm
        exact hn (Nat.sub_add_cancel (by omega : d ≤ j) ▸ dvd_add hm (dvd_refl d))

theorem prepMask_prime_bit (w l i d : ℕ) (hi : i < w) (hp : (l+i).Prime)
    (hd : 2 ≤ d) (hlt : d < l+i) :
    (prepMask w d >>> Nat.mod l d).testBit i = true := by
  rw [Nat.testBit_shiftRight, prepMask_eq w d hd]
  apply digits_bit d _ _ hd
  · have h₁ : Nat.mod l d < d := Nat.mod_lt l (by omega : 0 < d)
    have h₂ := Nat.mod_lt w (by omega : 0 < d)
    have h₃ := Nat.div_add_mod w d
    rw [Nat.mul_add, Nat.mul_two]
    omega
  · intro h
    have hm := Nat.mod_eq_zero_of_dvd h
    have he : Nat.mod (l + i) d = 0 := (Nat.mod_add_mod l d i).symm.trans hm
    have hdiv := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero he)
    omega

theorem fold_land_bit (masks : List ℕ) (acc i : ℕ) (ha : acc.testBit i = true)
    (hs : ∀ m ∈ masks, m.testBit i = true) :
    (masks.foldl Nat.land acc).testBit i = true := by
  induction masks generalizing acc with
  | nil => exact ha
  | cons m ms ih =>
    apply ih
    · change ((acc &&& m).testBit i) = true
      simp [Nat.testBit_and, ha, hs m (by simp)]
    · exact fun x hx => hs x (by simp [hx])

theorem fold_masks_prime_bit (w l i : ℕ) (ds : List ℕ) (hi : i < w)
    (hp : (l+i).Prime) (hs : ∀ d ∈ ds, 2 ≤ d ∧ d < l+i) :
    ((ds.map (fun d => prepMask w d >>> Nat.mod l d)).foldl Nat.land (pp w - 1)).testBit i =
      true := by
  apply fold_land_bit
  · simp [pp_eq, hi]
  · intro m h
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
    exact prepMask_prime_bit w l i d hi hp (hs d hd).1 (hs d hd).2

end MertensPeriodic75

open Finset

namespace MertensPacked

def mask (w h : ℕ) : ℕ := ((2^w)^h-1)/(2^w-1)

def bit (v i : ℕ) : ℕ := (v.testBit i).toNat

def countSpec (v w h : ℕ) := ∑ j ∈ range h, bit v (w*j)

def momentSpec (v w h : ℕ) := ∑ j ∈ range h, j * bit v (w*j)

private def unpack (v lanes u u2 : ℕ) : ℕ × ℕ :=
  let z := Nat.mod (v &&& lanes) u2
  (Nat.mod z u, z / u)

def decode (v w h : ℕ) : ℕ × ℕ :=
  let u := 2^w-1
  unpack v (mask w h) u (u^2)

private theorem mask_sum {w : ℕ} (hw : 0 < w) (h : ℕ) :
    mask w h = ∑ j ∈ range h, (2^w)^j := by
  exact (Nat.geomSum_eq (by exact Nat.one_lt_two_pow hw.ne' : 1 < 2^w) h).symm

private theorem mask_lt {w : ℕ} (hw : 0 < w) (h : ℕ) : mask w h < 2^(w*h) := by
  rw [mask_sum hw, pow_mul]
  exact Nat.geomSum_lt (Nat.one_lt_two_pow hw.ne') (fun _ hj => mem_range.mp hj)

private theorem packed_add {w : ℕ} (hw : 0 < w) (h v : ℕ) :
    (v &&& mask w (h+1)) = (v &&& mask w h) + 2^(w*h) * bit v (w*h) := by
  let d := 2^(w*h)
  have hd : 0 < d := by dsimp [d]; positivity
  have sm : mask w (h+1) = mask w h + d := by
    rw [mask_sum hw, mask_sum hw, sum_range_succ, ←pow_mul]
  have hm : mask w h < d := mask_lt hw h
  have hlow : HMod.hMod (v &&& mask w (h+1)) d = v &&& mask w h := by
    dsimp [d]
    rw [Nat.and_mod_two_pow, sm]
    change (HMod.hMod v d &&& HMod.hMod (mask w h+d) d) = _
    rw [Nat.add_mod_right,Nat.mod_eq_of_lt hm]
    have re := Nat.and_mod_two_pow (a:=v) (b:=mask w h) (n:=w*h)
    have lt : v &&& mask w h < d := Nat.and_le_right.trans_lt hm
    change HMod.hMod (v &&& mask w h) d = (HMod.hMod v d &&& HMod.hMod (mask w h) d) at re
    rw [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt lt] at re
    exact re.symm
  have hhigh : (v &&& mask w (h+1)) / d = bit v (w*h) := by
    dsimp [d]
    rw [Nat.and_div_two_pow, sm]
    change (v / d &&& ((mask w h + d)/d)) = _
    rw [Nat.add_div_right _ hd,Nat.div_eq_of_lt hm]
    simp [bit, Nat.toNat_testBit, d]
  calc
    _ = HMod.hMod (v &&& mask w (h+1)) d + d*((v &&& mask w (h+1))/d) := (Nat.mod_add_div _ _).symm
    _ = _ := by rw [hlow,hhigh]

private theorem pow_lift (u j : ℕ) : ∃ t : ℕ, (1+u)^j = 1 + u*j + u^2*t := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨j+t*(1+u), ?_⟩
    rw [pow_succ,ht]
    ring

private theorem packed_lift {w : ℕ} (hw : 0 < w) (h v : ℕ) :
    ∃ t : ℕ, (v &&& mask w h) = countSpec v w h + (2^w-1)*momentSpec v w h + (2^w-1)^2*t := by
  induction h with
  | zero => exact ⟨0, by simp [mask,countSpec,momentSpec]⟩
  | succ h ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨s,hs⟩ := pow_lift (2^w-1) h
    have hb : 1+(2^w-1) = 2^w := by have := Nat.one_lt_two_pow hw.ne'; omega
    rw [hb,←pow_mul] at hs
    refine ⟨t+s*bit v (w*h), ?_⟩
    rw [packed_add hw, ht, hs]
    simp only [countSpec,momentSpec,sum_range_succ]
    ring

theorem decode_eq {w h v : ℕ} (hw : 0 < w) (hc : countSpec v w h < 2^w-1)
    (hm : momentSpec v w h < 2^w-1) :
    decode v w h = (countSpec v w h, momentSpec v w h) := by
  obtain ⟨t,ht⟩ := packed_lift hw h v
  let u := 2^w-1
  let c := countSpec v w h
  let m := momentSpec v w h
  change c < u at hc
  change m < u at hm
  change (v &&& mask w h) = c + u*m + u^2*t at ht
  have hu : 0 < u := by omega
  have hs : c + u*m < u^2 := by
    calc
      c + u*m < u + u*m := Nat.add_lt_add_right hc _
      _ = u*(m+1) := by ring
      _ ≤ u*u := Nat.mul_le_mul_left _ hm
      _ = u^2 := by ring
  change (HMod.hMod (HMod.hMod (v &&& mask w h) (u^2)) u, HMod.hMod (v &&& mask w h) (u^2)/u) = _
  rw [ht,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hs,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hc,Nat.add_mul_div_left _ _ hu,Nat.div_eq_of_lt hc,zero_add]

private theorem bit_le (v i : ℕ) : bit v i ≤ 1 := by
  unfold bit
  cases v.testBit i <;> decide

private theorem count_le (v w h : ℕ) : countSpec v w h ≤ h := by
  calc
    _ ≤ ∑ _j ∈ range h, 1 := sum_le_sum (fun j _ => bit_le v (w*j))
    _ = _ := by simp

private theorem moment_le (v w h : ℕ) : momentSpec v w h ≤ h*h := by
  calc
    _ ≤ ∑ _j ∈ range h, h := by
      apply sum_le_sum
      intro j hj
      exact (Nat.mul_le_mul_left j (bit_le v (w*j))).trans (by simpa using (mem_range.mp hj).le)
    _ = _ := by simp

private theorem range_grid (f : ℕ → ℕ) (w h : ℕ) :
    ∑ i ∈ range (w*h), f i = ∑ r ∈ range w, ∑ j ∈ range h, f (w*j+r) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib]

-- 每列使用相同的掩码和模数。
def block (v w h : ℕ) : ℕ × ℕ :=
  let lanes := mask w h
  let u := 2^w-1
  let u2 := u^2
  (List.range w).foldl (fun acc r =>
    let cm := unpack (v >>> r) lanes u u2
    (acc.1+cm.1, acc.2+r*cm.1+w*cm.2)) (0,0)

private theorem fold_pair (f g : ℕ → ℕ) (w : ℕ) (c m : ℕ) :
    (List.range w).foldl (fun (acc : ℕ × ℕ) r => (acc.1+f r, acc.2+g r)) (c,m) =
    (c + ∑ r ∈ range w, f r, m + ∑ r ∈ range w, g r) := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [List.range_succ,List.foldl_append]
    simp [ih,sum_range_succ,Nat.add_assoc]

theorem block_eq (v w h : ℕ) (hw : 0 < w) (hc : h < 2^w-1) (hm : h*h < 2^w-1) :
    block v w h = (∑ i ∈ range (w*h), bit v i, ∑ i ∈ range (w*h), i * bit v i) := by
  have spec (r : ℕ) := decode_eq (v := v >>> r) hw ((count_le _ _ _).trans_lt hc) ((moment_le _ _ _).trans_lt hm)
  change (List.range w).foldl (fun acc r => (acc.1+(decode (v >>> r) w h).1,
    acc.2+r*(decode (v >>> r) w h).1+w*(decode (v >>> r) w h).2)) (0,0) = _
  simp_rw [spec]
  simp only [Nat.add_assoc]
  rw [fold_pair,range_grid (fun i => bit v i),range_grid (fun i => i*bit v i)]
  simp only [Nat.zero_add,Prod.mk.injEq]
  constructor
  · simp [countSpec,bit,Nat.testBit_shiftRight,Nat.add_comm]
  · apply sum_congr rfl
    intro r _
    simp only [countSpec,momentSpec,Finset.mul_sum,← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro j _
    simp only [bit,Nat.testBit_shiftRight,Nat.add_comm r (w*j)]
    ring

-- 任意起点的区块；下标和相对于区块左端点。
theorem block_shift_eq (v s w h : ℕ) (hw : 0 < w) (hc : h < 2^w-1)
    (hm : h*h < 2^w-1) :
    block (v >>> s) w h = (∑ i ∈ range (w*h), bit v (s+i),
      ∑ i ∈ range (w*h), i*bit v (s+i)) := by
  simpa only [bit,Nat.testBit_shiftRight] using block_eq (v >>> s) w h hw hc hm

end MertensPacked

namespace MertensLog75

abbrev scale : ℕ := 10^15

private def up (a b : ℕ) := a / b + 1

theorem log_step_upper {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    Real.log b-Real.log a ≤ (b-a)*(a+b)/(2*a*b) := by
  have hb := ha.trans_le hab
  have hratio := (one_le_div ha).mpr hab
  have h := Real.self_le_sinh_iff.mpr (Real.log_nonneg hratio)
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (div_pos hb ha), Real.log_div hb.ne' ha.ne'] at h
  apply h.trans_eq
  field_simp
  ring

def nextU (a b U : ℕ) : ℕ := U + up (scale*(b-a)*(a+b)) (2*a*b)

end MertensLog75

namespace PsiPowers22

open Finset

def scale : ℕ := 32000000

def logWeight (p : ℕ) : ℕ := 693148 * ((p ^ 32).log2 + 1)

theorem log_le_weight {p : ℕ} (hp : 0 < p) :
    Real.log (p : ℝ) ≤ (logWeight p : ℝ) / scale := by
  let k := (p ^ 32).log2 + 1
  have hnat : p^32 ≤ 2^k := Nat.lt_log2_self.le
  have hr : (p : ℝ)^32 ≤ (2 : ℝ)^k := by exact_mod_cast hnat
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (p : ℝ)^32) hr
  rw [Real.log_pow, Real.log_pow] at hlog
  have hc : Real.log 2 ≤ 693148 / 1000000 := by linarith only [Real.log_two_lt_d9]
  have hscale := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) k)
  change Real.log (p : ℝ) ≤ ((693148 * k : ℕ) : ℝ) / 32000000
  push_cast
  norm_num only [Nat.cast_ofNat] at hlog
  linarith only [hlog,hscale]

def envelope (b : ℕ) : ℕ :=
  ∑ p ∈ b.sqrt.primesLE, (Nat.log p b - 1) * logWeight p

theorem difference_eq (b : ℕ) :
    Chebyshev.psi b - Chebyshev.theta b =
      ∑ p ∈ b.sqrt.primesLE, (↑(Nat.log p b - 1) : ℝ) * Real.log p := by
  rw [Chebyshev.psi_eq_sum_mul_log_prime, Chebyshev.theta_eq_sum_primesLE_log,
    ← sum_sub_distrib]
  calc
    _ = ∑ p ∈ b.primesLE, (↑(Nat.log p b - 1) : ℝ) * Real.log p := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨hpb, hpr⟩ := Nat.mem_primesLE.mp hp
      have hlog : 1 ≤ Nat.log p b := Nat.le_log_of_pow_le hpr.one_lt (by simpa using hpb)
      rw [Nat.cast_sub hlog, Nat.cast_one]
      ring
    _ = _ := by
      symm
      apply sum_subset (Nat.primesLE_mono (Nat.sqrt_le_self b))
      intro p hpb hps
      obtain ⟨hpb, hpr⟩ := Nat.mem_primesLE.mp hpb
      have hsq : b < p^2 := by
        by_contra! hh
        exact hps (Nat.mem_primesLE.mpr ⟨Nat.le_sqrt'.mpr hh, hpr⟩)
      have hlog := Nat.log_lt_of_lt_pow (Nat.ne_of_gt (hpr.pos.trans_le hpb)) hsq
      simp [Nat.sub_eq_zero_of_le (by omega : Nat.log p b ≤ 1)]

theorem difference_mono : Monotone (fun x : ℝ => Chebyshev.psi x - Chebyshev.theta x) := by
  intro x y hxy
  simp only [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  apply sum_le_sum_of_subset_of_nonneg
  · apply filter_subset_filter
    exact Ioc_subset_Ioc_right (Nat.floor_mono hxy)
  · exact fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg

theorem le_envelope {x : ℝ} {b : ℕ} (h : ⌊x⌋₊ ≤ b) :
    Chebyshev.psi x - Chebyshev.theta x ≤ (envelope b : ℝ) / scale := by
  rw [Chebyshev.psi_eq_psi_coe_floor x, Chebyshev.theta_eq_theta_coe_floor x]
  apply (difference_mono (by exact_mod_cast h : (⌊x⌋₊ : ℝ) ≤ b)).trans
  change Chebyshev.psi b - Chebyshev.theta b ≤ _
  rw [difference_eq]
  simp only [envelope, Nat.cast_sum, Nat.cast_mul, sum_div]
  apply sum_le_sum
  intro p hp
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (log_le_weight (Nat.prime_of_mem_primesLE hp).pos)
    (Nat.cast_nonneg _)

def prepare (ds : List ℕ) : List (ℕ × ℕ) := ds.map (fun p => (p, logWeight p))

def listBound (b : ℕ) (table : List (ℕ × ℕ)) : ℕ :=
  table.foldl (fun s pw => s + (Nat.log pw.1 b - 1) * pw.2) 0

private theorem fold_sum (f : ℕ × ℕ → ℕ) (ds : List (ℕ × ℕ)) (s : ℕ) :
    ds.foldl (fun a x => a + f x) s = s + (ds.map f).sum := by
  induction ds generalizing s with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

private theorem sum_le_list (f : ℕ → ℕ) (ds : List ℕ) :
    ∑ p ∈ ds.toFinset, f p ≤ (ds.map f).sum := by
  induction ds with
  | nil => simp
  | cons p ps ih =>
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases h : p ∈ ps.toFinset
    · rw [insert_eq_of_mem h]
      omega
    · rw [sum_insert h]
      omega

theorem envelope_le_list (b : ℕ) (ds : List ℕ) (h : b.sqrt.primesLE ⊆ ds.toFinset) :
    envelope b ≤ listBound b (prepare ds) := by
  rw [listBound, fold_sum, Nat.zero_add]
  simp only [prepare, List.map_map, Function.comp_def]
  exact (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)).trans
    (sum_le_list (fun p => (Nat.log p b - 1) * logWeight p) ds)

theorem le_list_bound {x : ℝ} {b : ℕ} (h : ⌊x⌋₊ ≤ b) (ds : List ℕ)
    (hds : b.sqrt.primesLE ⊆ ds.toFinset) :
    Chebyshev.psi x - Chebyshev.theta x ≤ (listBound b (prepare ds) : ℝ) / scale := by
  apply (le_envelope h).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast envelope_le_list b ds hds

private def wheel : ℕ := 2305567963945518424753102147331756070

private theorem wheel_eq : wheel = ∏ p ∈ (range 101).filter Nat.Prime, p := by decide +kernel

private def keep (p : ℕ) : Bool :=
  if p < 101 then decide p.Prime else decide (p.Coprime wheel)

private theorem keep_prime {p : ℕ} (hp : p.Prime) : keep p = true := by
  by_cases h : p < 101
  · simp [keep, h, hp]
  · simp only [keep, h, ite_false, decide_eq_true_eq]
    rw [wheel_eq, Nat.coprime_prod_right_iff]
    intro q hq
    obtain ⟨hq₁, hq₂⟩ := mem_filter.mp hq
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq₂.pos
      ((mem_range.mp hq₁).trans_le (by omega)))

def bases : List ℕ := (List.range 10001).filter keep

def shared : List (ℕ × ℕ) := prepare bases

theorem le_shared {x : ℝ} {b : ℕ} (h : ⌊x⌋₊ ≤ b) (hb : b ≤ 100000000) :
    Chebyshev.psi x - Chebyshev.theta x ≤ (listBound b shared : ℝ) / scale := by
  apply le_list_bound h bases
  intro p hp
  obtain ⟨hpb, hpr⟩ := Nat.mem_primesLE.mp hp
  have he : Nat.sqrt 100000000 = 10000 := Nat.sqrt_eq 10000
  have hb' : b.sqrt ≤ 10000 := (Nat.sqrt_le_sqrt hb).trans he.le
  exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), keep_prime hpr⟩)

end PsiPowers22

namespace PsiFastPowers22

abbrev Entry := ℕ × ℕ

def mass (b : ℕ) : List Entry → ℕ
  | [] => 0
  | x :: xs => (if x.1 ≤ b then x.2 else 0) + mass b xs

private theorem mass_append (b : ℕ) (xs ys : List Entry) :
    mass b (xs ++ ys) = mass b xs + mass b ys := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => simp [mass, ih, Nat.add_assoc]

def row (p w : ℕ) : ℕ → List Entry
  | 0 => []
  | m+1 => (p^(m+2),w) :: row p w m

private theorem mass_row {p b : ℕ} (hp : 1 < p) (w m : ℕ) :
    mass b (row p w m) = min m (Nat.log p b - 1) * w := by
  induction m with
  | zero => simp [mass,row]
  | succ m ih =>
    simp only [row, mass, ih]
    by_cases h : p^(m+2) ≤ b
    · have hlog := Nat.le_log_of_pow_le hp h
      rw [ite_eq_left h, min_eq_left (by omega), min_eq_left (by omega), Nat.succ_mul]
      omega
    · have hlog : Nat.log p b < m+2 := by
        rcases eq_or_ne b 0 with hzero | hb
        · simp [hzero]
        · exact Nat.log_lt_of_lt_pow hb (lt_of_not_ge h)
      rw [ite_eq_right h, min_eq_right (by omega), min_eq_right (by omega), Nat.zero_add]

def events (limit : ℕ) : List Entry → List Entry
  | [] => []
  | (p,w) :: xs => row p w (Nat.log p limit-1) ++ events limit xs

private theorem fold_eq_mass (b limit : ℕ) (h : b ≤ limit) (xs : List Entry) (v : ℕ) :
    xs.foldl (fun s pw => s + (Nat.log pw.1 b-1)*pw.2) v = v + mass b (events limit xs) := by
  induction xs generalizing v with
  | nil => simp [events,mass]
  | cons x xs ih =>
    obtain ⟨p,w⟩ := x
    simp only [List.foldl_cons, events, mass_append]
    have hv : (Nat.log p b-1)*w = mass b (row p w (Nat.log p limit-1)) := by
      by_cases hp : 1 < p
      · rw [mass_row hp, min_eq_right (Nat.sub_le_sub_right (Nat.log_mono_right h) _)]
      · interval_cases p <;> simp [row,mass]
    rw [ih, hv, Nat.add_assoc]

inductive Tree where
  | leaf (k w : ℕ)
  | fork (pivot total : ℕ) (left right : Tree)

def Tree.weight : Tree → ℕ
  | .leaf _ w => w
  | .fork _ w _ _ => w

def Tree.items : Tree → List Entry
  | .leaf k w => [(k,w)]
  | .fork _ _ l r => l.items ++ r.items

def Tree.get (b : ℕ) : Tree → ℕ
  | .leaf k w => if k ≤ b then w else 0
  | .fork k _ l r => if b ≤ k then l.get b else l.weight + r.get b

def Tree.valid (lo hi : ℕ) : Tree → Bool
  | .leaf k _ => decide (lo ≤ k ∧ k ≤ hi)
  | .fork k w l r => l.valid lo k && r.valid (k+1) hi && decide (lo ≤ k ∧ k ≤ hi ∧ w = l.weight + r.weight)

private theorem sound (t : Tree) {lo hi : ℕ} (h : t.valid lo hi = true) (b : ℕ) :
    (hi ≤ b → mass b t.items = t.weight) ∧ (b < lo → mass b t.items = 0) ∧
      t.get b = mass b t.items := by
  induction t generalizing lo hi with
  | leaf k w =>
    simp only [Tree.valid,decide_eq_true_eq] at h
    simp only [Tree.weight,Tree.items, mass, Nat.add_zero, Tree.get]
    exact ⟨fun hb => ite_eq_left (by omega), fun hb => ite_eq_right (by omega), trivial⟩
  | fork k w l r il ir =>
    simp only [Tree.valid, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hl,hr⟩,hlo,hhi,hw⟩ := h
    obtain ⟨lhi,llo,lg⟩ := il hl
    obtain ⟨rhi,rlo,rg⟩ := ir hr
    simp only [Tree.items,Tree.weight, Tree.get,mass_append]
    refine ⟨fun hb => ?_, fun hb => ?_, ?_⟩
    · rw [lhi (by omega), rhi hb, hw]
    · rw [llo hb, rlo (by omega), Nat.add_zero]
    · split_ifs with hb
      · rw [rlo (by omega), Nat.add_zero, lg]
      · rw [lhi (by omega), rg]
        rfl

private def insertEntry (e : Entry) : List Entry → List Entry
  | [] => [e]
  | a::s => if e.1 ≤ a.1 then e::a::s else a::insertEntry e s

private def sortEntries : List Entry → List Entry
  | [] => []
  | e::s => insertEntry e (sortEntries s)

private theorem mass_insert (b : ℕ) (e : Entry) (s : List Entry) :
    mass b (insertEntry e s) = mass b (e::s) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [insertEntry]
    split
    · rfl
    · simp only [mass] at ih ⊢
      omega

private theorem mass_sort (b : ℕ) (s : List Entry) :
    mass b (sortEntries s) = mass b s := by
  induction s with
  | nil => rfl
  | cons a s ih => simp only [sortEntries, mass_insert, mass, ih]


private def data0 : Tree :=
  (.fork 529 2913301044 (.fork 81 998133120 (.fork 25 334790484 (.fork 8 155958300 (.fork 4 45747768 (.leaf 4 22873884) (.leaf 8 22873884)) (.fork 9 110210532 (.leaf 9 35350548) (.fork 16 74859984 (.leaf 16 22873884) (.leaf 25 51986100)))) (.fork 32 178832184 (.fork 27 58224432 (.leaf 27 35350548) (.leaf 32 22873884)) (.fork 49 120607752 (.leaf 49 62383320) (.fork 64 58224432 (.leaf 64 22873884) (.leaf 81 35350548))))) (.fork 243 663342636 (.fork 125 269634572 (.fork 121 128925528 (.leaf 121 76939428) (.leaf 125 51986100)) (.fork 128 140709044 (.leaf 128 22873884) (.fork 169 117835160 (.leaf 169 82484612) (.leaf 243 35350548)))) (.fork 343 393708064 (.fork 256 176059592 (.leaf 256 22873884) (.fork 289 153185708 (.leaf 289 90802388) (.leaf 343 62383320))) (.fork 361 217648472 (.leaf 361 94268128) (.fork 512 123380344 (.leaf 512 22873884) (.leaf 529 100506460)))))) (.fork 2187 1915167924 (.fork 1024 819300936 (.fork 729 328552152 (.fork 625 87336648 (.leaf 625 51986100) (.leaf 729 35350548)) (.fork 841 241215504 (.leaf 841 108131088) (.fork 961 133084416 (.leaf 961 110210532) (.leaf 1024 22873884)))) (.fork 1681 490748784 (.fork 1331 311916600 (.leaf 1331 76939428) (.fork 1369 234977172 (.leaf 1369 115755716) (.leaf 1681 119221456))) (.fork 1849 178832184 (.leaf 1849 120607752) (.fork 2048 58224432 (.leaf 2048 22873884) (.leaf 2187 35350548))))) (.fork 3125 1095866988 (.fork 2209 447773608 (.fork 2197 205864956 (.leaf 2197 82484612) (.leaf 2209 123380344)) (.fork 2401 241908652 (.leaf 2401 62383320) (.fork 2809 179525332 (.leaf 2809 127539232) (.leaf 3125 51986100)))) (.fork 4096 648093380 (.fork 3481 285576976 (.leaf 3481 131004972) (.fork 3721 154572004 (.leaf 3721 131698120) (.leaf 4096 22873884))) (.fork 4489 362516404 (.leaf 4489 135163860) (.fork 4913 227352544 (.leaf 4913 90802388) (.leaf 5041 136550156)))))))

private def data1 : Tree :=
  (.fork 19321 5708073780 (.fork 11449 2554943528 (.fork 6889 1310049720 (.fork 6241 549666364 (.fork 5329 277952348 (.leaf 5329 137936452) (.leaf 6241 140015896)) (.fork 6561 271714016 (.leaf 6561 35350548) (.fork 6859 236363468 (.leaf 6859 94268128) (.leaf 6889 142095340)))) (.fork 9409 760383356 (.fork 7921 313996044 (.leaf 7921 144174784) (.fork 8192 169821260 (.leaf 8192 22873884) (.leaf 9409 146947376))) (.fork 10201 446387312 (.leaf 10201 148333672) (.fork 10609 298053640 (.leaf 10609 148333672) (.leaf 11449 149719968))))) (.fork 15625 1244893808 (.fork 12167 531644516 (.fork 11881 250919576 (.leaf 11881 150413116) (.leaf 12167 100506460)) (.fork 12769 280724940 (.leaf 12769 151799412) (.fork 14641 128925528 (.leaf 14641 76939428) (.leaf 15625 51986100)))) (.fork 16807 713249292 (.fork 16129 240522356 (.leaf 16129 155265152) (.fork 16384 85257204 (.leaf 16384 22873884) (.leaf 16807 62383320))) (.fork 17161 472726936 (.leaf 17161 156651448) (.fork 18769 316075488 (.leaf 18769 158037744) (.leaf 19321 158037744)))))) (.fork 32041 3153130252 (.fork 24649 1479177832 (.fork 22201 627298940 (.fork 19683 196160884 (.leaf 19683 35350548) (.leaf 22201 160810336)) (.fork 22801 431138056 (.leaf 22801 160810336) (.fork 24389 270327720 (.leaf 24389 108131088) (.leaf 24649 162196632)))) (.fork 28561 851878892 (.fork 26569 410343616 (.leaf 26569 163582928) (.fork 27889 246760688 (.leaf 27889 164276076) (.leaf 28561 82484612))) (.fork 29791 441535276 (.leaf 29791 110210532) (.fork 29929 331324744 (.leaf 29929 164969224) (.leaf 32041 166355520))))) (.fork 38809 1673952420 (.fork 32768 695227444 (.fork 32761 189229404 (.leaf 32761 166355520) (.leaf 32768 22873884)) (.fork 36481 505998040 (.leaf 36481 168434964) (.fork 37249 337563076 (.leaf 37249 168434964) (.leaf 38809 169128112)))) (.fork 49729 978724976 (.fork 39601 515008964 (.leaf 39601 169821260) (.fork 44521 345187704 (.leaf 44521 171900704) (.leaf 49729 173287000))) (.fork 50653 463716012 (.leaf 50653 115755716) (.fork 51529 347960296 (.leaf 51529 173980148) (.leaf 52441 173980148)))))))

private def data2 : Tree :=
  (.fork 5041 8621374824 data0 data1)

private def data3 : Tree :=
  (.fork 100489 6709672640 (.fork 73441 3320872068 (.fork 63001 1597012992 (.fork 57121 738895768 (.fork 54289 350039740 (.leaf 54289 174673296) (.leaf 57121 175366444)) (.fork 58081 388856028 (.leaf 58081 176059592) (.fork 59049 212796436 (.leaf 59049 35350548) (.leaf 63001 177445888)))) (.fork 68921 858117224 (.fork 65536 320234376 (.leaf 65536 22873884) (.fork 66049 297360492 (.leaf 66049 178139036) (.leaf 68921 119221456))) (.fork 69169 537882848 (.leaf 69169 178832184) (.fork 72361 359050664 (.leaf 72361 179525332) (.leaf 73441 179525332))))) (.fork 80089 1723859076 (.fork 78125 714635588 (.fork 76729 232204580 (.leaf 76729 180218480) (.leaf 78125 51986100)) (.fork 78961 482431008 (.leaf 78961 180911628) (.fork 79507 301519380 (.leaf 79507 120607752) (.leaf 80089 180911628)))) (.fork 94249 1009223488 (.fork 83521 456784532 (.leaf 83521 90802388) (.fork 85849 365982144 (.leaf 85849 182297924) (.leaf 94249 183684220))) (.fork 96721 552438956 (.leaf 96721 183684220) (.fork 97969 368754736 (.leaf 97969 184377368) (.leaf 100489 184377368)))))) (.fork 134689 3388800572 (.fork 120409 1616421136 (.fork 109561 745827248 (.fork 103823 309144008 (.leaf 103823 123380344) (.leaf 109561 185763664)) (.fork 113569 436683240 (.leaf 113569 186456812) (.fork 117649 250226428 (.leaf 117649 62383320) (.leaf 120409 187843108)))) (.fork 128881 870593888 (.fork 121801 564222472 (.leaf 121801 187843108) (.fork 124609 376379364 (.leaf 124609 187843108) (.leaf 128881 188536256))) (.fork 130321 306371416 (.leaf 130321 94268128) (.fork 131072 212103288 (.leaf 131072 22873884) (.leaf 134689 189229404))))) (.fork 151321 1772379436 (.fork 143641 890002032 (.fork 139129 380538252 (.leaf 139129 189922552) (.leaf 143641 190615700)) (.fork 146689 509463780 (.leaf 146689 190615700) (.fork 148877 318848080 (.leaf 148877 127539232) (.leaf 151321 191308848)))) (.fork 161051 882377404 (.fork 157609 460943420 (.leaf 157609 192001996) (.fork 160801 268941424 (.leaf 160801 192001996) (.leaf 161051 76939428))) (.fork 167281 421433984 (.leaf 167281 192695144) (.fork 175561 228738840 (.leaf 175561 193388292) (.leaf 177147 35350548)))))))

private def data4 : Tree :=
  (.fork 279841 7955259596 (.fork 218089 3935001196 (.fork 196249 2086375480 (.fork 185761 973179792 (.fork 177241 388162880 (.leaf 177241 193388292) (.leaf 185761 194774588)) (.fork 187489 585016912 (.leaf 187489 194774588) (.fork 192721 390242324 (.leaf 192721 194774588) (.leaf 196249 195467736)))) (.fork 208849 1113195688 (.fork 201601 522633592 (.leaf 201601 195467736) (.fork 205379 327165856 (.leaf 205379 131004972) (.leaf 208849 196160884))) (.fork 212521 590562096 (.leaf 212521 196854032) (.fork 214369 393708064 (.leaf 214369 196854032) (.leaf 218089 196854032))))) (.fork 249001 1848625716 (.fork 229441 925352580 (.fork 226981 329245300 (.leaf 226981 131698120) (.leaf 229441 197547180)) (.fork 237169 596107280 (.leaf 237169 198240328) (.fork 241081 397866952 (.leaf 241081 198933476) (.leaf 249001 198933476)))) (.fork 262144 923273136 (.fork 253009 422127132 (.leaf 253009 199626624) (.fork 259081 222500508 (.leaf 259081 199626624) (.leaf 262144 22873884))) (.fork 271441 501146004 (.leaf 271441 200319772) (.fork 273529 300826232 (.leaf 273529 200319772) (.leaf 279841 100506460)))))) (.fork 357911 4020258400 (.fork 316969 2100931588 (.fork 299209 944760724 (.fork 292681 404105284 (.leaf 292681 201706068) (.leaf 299209 202399216)) (.fork 300763 540655440 (.leaf 300763 135163860) (.fork 310249 405491580 (.leaf 310249 202399216) (.leaf 316969 203092364)))) (.fork 332929 1156170864 (.fork 323761 610663388 (.leaf 323761 203092364) (.fork 326041 407571024 (.leaf 326041 203785512) (.leaf 332929 203785512))) (.fork 344569 545507476 (.leaf 344569 204478660) (.fork 351649 341028816 (.leaf 351649 204478660) (.leaf 357911 136550156))))) (.fork 375769 1919326812 (.fork 361201 903864992 (.fork 358801 410343616 (.leaf 358801 205171808) (.leaf 361201 205171808)) (.fork 368449 493521376 (.leaf 368449 205171808) (.fork 371293 288349568 (.leaf 371293 82484612) (.leaf 375769 205864956)))) (.fork 389017 1015461820 (.fork 380689 549666364 (.leaf 380689 205864956) (.fork 383161 343801408 (.leaf 383161 205864956) (.leaf 389017 137936452))) (.fork 390625 465795456 (.leaf 390625 51986100) (.fork 398161 413809356 (.leaf 398161 206558104) (.leaf 410881 207251252)))))))

private def data5 : Tree :=
  (.fork 177147 14664932236 data3 data4)

private def data6 : Tree :=
  (.fork 52441 23286307060 data2 data5)

private def data7 : Tree :=
  (.fork 573049 8678212960 (.fork 493039 4117299120 (.fork 436921 2224311932 (.fork 418609 1038335704 (.fork 413449 414502504 (.leaf 413449 207251252) (.leaf 418609 207251252)) (.fork 426409 623833200 (.leaf 426409 207944400) (.fork 434281 415888800 (.leaf 434281 207944400) (.leaf 436921 207944400)))) (.fork 466489 1185976228 (.fork 452929 626605792 (.leaf 452929 208637548) (.fork 458329 417968244 (.leaf 458329 208637548) (.leaf 466489 209330696))) (.fork 477481 559370436 (.leaf 477481 209330696) (.fork 491401 350039740 (.leaf 491401 210023844) (.leaf 493039 140015896))))) (.fork 531441 1892987188 (.fork 516961 691068556 (.fork 502681 421433984 (.leaf 502681 210716992) (.leaf 516961 210716992)) (.fork 524288 269634572 (.leaf 524288 22873884) (.fork 528529 246760688 (.leaf 528529 211410140) (.leaf 531441 35350548)))) (.fork 552049 1201918632 (.fork 537289 634923568 (.leaf 537289 211410140) (.fork 546121 423513428 (.leaf 546121 211410140) (.leaf 552049 212103288))) (.fork 564001 566995064 (.leaf 564001 212103288) (.fork 571787 354891776 (.leaf 571787 142095340) (.leaf 573049 212796436)))))) (.fork 687241 4560913840 (.fork 635209 2357396348 (.fork 591361 1066754772 (.fork 579121 425592872 (.leaf 579121 212796436) (.leaf 591361 212796436)) (.fork 597529 641161900 (.leaf 597529 213489584) (.fork 619369 427672316 (.leaf 619369 213489584) (.leaf 635209 214182732)))) (.fork 674041 1290641576 (.fork 654481 644627640 (.leaf 654481 214875880) (.fork 657721 429751760 (.leaf 657721 214875880) (.leaf 674041 214875880))) (.fork 677329 646013936 (.leaf 677329 214875880) (.fork 683929 431138056 (.leaf 683929 215569028) (.leaf 687241 215569028))))) (.fork 734449 2203517492 (.fork 704969 900399252 (.fork 703921 359743812 (.leaf 703921 215569028) (.leaf 704969 144174784)) (.fork 707281 540655440 (.leaf 707281 108131088) (.fork 727609 432524352 (.leaf 727609 216262176) (.leaf 734449 216262176)))) (.fork 769129 1303118240 (.fork 737881 650172824 (.leaf 737881 216262176) (.fork 744769 433910648 (.leaf 744769 216955324) (.leaf 769129 216955324))) (.fork 776161 652945416 (.leaf 776161 217648472) (.fork 779689 435296944 (.leaf 779689 217648472) (.leaf 786769 217648472)))))))

private def data8 : Tree :=
  (.fork 1042441 8935370868 (.fork 923521 4432681460 (.fork 863041 2072512520 (.fork 823543 937136096 (.fork 822649 280724940 (.leaf 822649 218341620) (.leaf 823543 62383320)) (.fork 829921 656411156 (.leaf 829921 218341620) (.fork 844561 438069536 (.leaf 844561 219034768) (.leaf 863041 219034768)))) (.fork 896809 1135376424 (.fork 877969 658490600 (.leaf 877969 219034768) (.fork 885481 439455832 (.leaf 885481 219727916) (.leaf 896809 219727916))) (.fork 908209 476885824 (.leaf 908209 219727916) (.fork 912673 257157908 (.leaf 912673 146947376) (.leaf 923521 110210532))))) (.fork 982081 2360168940 (.fork 942841 1103491616 (.fork 935089 440842128 (.leaf 935089 220421064) (.leaf 942841 220421064)) (.fork 954529 662649488 (.leaf 954529 220421064) (.fork 966289 442228424 (.leaf 966289 221114212) (.leaf 982081 221114212)))) (.fork 1026169 1256677324 (.fork 994009 664728932 (.leaf 994009 221114212) (.fork 1018081 443614720 (.leaf 1018081 221807360) (.leaf 1026169 221807360))) (.fork 1030301 591948392 (.leaf 1030301 148333672) (.fork 1038361 443614720 (.leaf 1038361 221807360) (.leaf 1042441 221807360)))))) (.fork 1181569 4502689408 (.fork 1092727 2178564164 (.fork 1062961 838709080 (.fork 1048576 245374392 (.leaf 1048576 22873884) (.leaf 1062961 222500508)) (.fork 1067089 593334688 (.leaf 1067089 222500508) (.fork 1079521 370834180 (.leaf 1079521 222500508) (.leaf 1092727 148333672)))) (.fork 1125721 1339855084 (.fork 1100401 669580968 (.leaf 1100401 223193656) (.fork 1104601 446387312 (.leaf 1104601 223193656) (.leaf 1125721 223193656))) (.fork 1129969 670274116 (.leaf 1129969 223193656) (.fork 1142761 447080460 (.leaf 1142761 223193656) (.leaf 1181569 223886804))))) (.fork 1225043 2324125244 (.fork 1194649 1047346628 (.fork 1190281 448466756 (.leaf 1190281 223886804) (.leaf 1194649 224579952)) (.fork 1203409 598879872 (.leaf 1203409 224579952) (.fork 1216609 374299920 (.leaf 1216609 224579952) (.leaf 1225043 149719968)))) (.fork 1261129 1276778616 (.fork 1229881 675126152 (.leaf 1229881 224579952) (.fork 1247689 450546200 (.leaf 1247689 225273100) (.leaf 1261129 225273100))) (.fork 1274641 601652464 (.leaf 1274641 225273100) (.fork 1295029 376379364 (.leaf 1295029 150413116) (.leaf 1324801 225966248)))))))

private def data9 : Tree :=
  (.fork 786769 17613583828 data7 data8)

private def data10 : Tree :=
  (.fork 1661521 9168268596 (.fork 1481089 4606661608 (.fork 1408969 2283922660 (.fork 1352569 1131910684 (.fork 1329409 451932496 (.leaf 1329409 225966248) (.leaf 1352569 225966248)) (.fork 1371241 679978188 (.leaf 1371241 226659396) (.fork 1394761 453318792 (.leaf 1394761 226659396) (.leaf 1408969 226659396)))) (.fork 1442401 1152011976 (.fork 1419857 545507476 (.leaf 1419857 90802388) (.fork 1423249 454705088 (.leaf 1423249 227352544) (.leaf 1442401 227352544))) (.fork 1442897 606504500 (.leaf 1442897 151799412) (.fork 1471369 454705088 (.leaf 1471369 227352544) (.leaf 1481089 227352544))))) (.fork 1560001 2322738948 (.fork 1510441 1140921608 (.fork 1495729 456091384 (.leaf 1495729 228045692) (.leaf 1510441 228045692)) (.fork 1515361 684830224 (.leaf 1515361 228045692) (.fork 1530169 456784532 (.leaf 1530169 228045692) (.leaf 1560001 228738840)))) (.fork 1630729 1181817340 (.fork 1585081 493521376 (.leaf 1585081 228738840) (.fork 1594323 264782536 (.leaf 1594323 35350548) (.leaf 1630729 229431988))) (.fork 1635841 688295964 (.leaf 1635841 229431988) (.fork 1646089 458863976 (.leaf 1646089 229431988) (.leaf 1661521 229431988)))))) (.fork 1868689 4561606988 (.fork 1708249 2379577084 (.fork 1682209 1149239384 (.fork 1666681 458863976 (.leaf 1666681 229431988) (.leaf 1682209 229431988)) (.fork 1692601 690375408 (.leaf 1692601 230125136) (.fork 1697809 460250272 (.leaf 1697809 230125136) (.leaf 1708249 230125136)))) (.fork 1760929 1230337700 (.fork 1739761 690375408 (.leaf 1739761 230125136) (.fork 1745041 460250272 (.leaf 1745041 230125136) (.leaf 1760929 230125136))) (.fork 1771561 539962292 (.leaf 1771561 76939428) (.fork 1852321 463022864 (.leaf 1852321 231511432) (.leaf 1868689 231511432))))) (.fork 1957201 2182029904 (.fork 1885129 862969260 (.fork 1874161 347267148 (.leaf 1874161 115755716) (.leaf 1885129 231511432)) (.fork 1907161 515702112 (.leaf 1907161 231511432) (.fork 1953125 284190680 (.leaf 1953125 51986100) (.leaf 1957201 232204580)))) (.fork 2036329 1319060644 (.fork 1985281 698000036 (.leaf 1985281 232204580) (.fork 2024929 465795456 (.leaf 2024929 232897728) (.leaf 2036329 232897728))) (.fork 2042041 621060608 (.leaf 2042041 232897728) (.fork 2048383 388162880 (.leaf 2048383 155265152) (.leaf 2053489 232897728)))))))

private def data11 : Tree :=
  (.fork 2455489 9662483120 (.fork 2217121 4867285256 (.fork 2111209 2360168940 (.fork 2093809 955851092 (.fork 2070721 465795456 (.leaf 2070721 232897728) (.leaf 2093809 232897728)) (.fork 2097152 490055636 (.leaf 2097152 22873884) (.fork 2105401 467181752 (.leaf 2105401 233590876) (.leaf 2111209 233590876)))) (.fork 2193361 1404317848 (.fork 2128681 701465776 (.leaf 2128681 233590876) (.fork 2163841 467874900 (.leaf 2163841 233590876) (.leaf 2193361 234284024))) (.fork 2199289 702852072 (.leaf 2199289 234284024) (.fork 2211169 468568048 (.leaf 2211169 234284024) (.leaf 2217121 234284024))))) (.fork 2319529 2507116316 (.fork 2247001 1094480692 (.fork 2229049 468568048 (.leaf 2229049 234284024) (.leaf 2247001 234284024)) (.fork 2248091 625912644 (.leaf 2248091 156651448) (.fork 2283121 469261196 (.leaf 2283121 234284024) (.leaf 2319529 234977172)))) (.fork 2399401 1412635624 (.fork 2343961 705624664 (.leaf 2343961 234977172) (.fork 2380849 470647492 (.leaf 2380849 234977172) (.leaf 2399401 235670320))) (.fork 2411809 707010960 (.leaf 2411809 235670320) (.fork 2430481 471340640 (.leaf 2430481 235670320) (.leaf 2455489 235670320)))))) (.fork 2621161 4795197864 (.fork 2550409 2378883936 (.fork 2476099 1038335704 (.fork 2468041 329938448 (.leaf 2468041 235670320) (.leaf 2476099 94268128)) (.fork 2493241 708397256 (.leaf 2493241 235670320) (.fork 2505889 472726936 (.leaf 2505889 236363468) (.leaf 2550409 236363468)))) (.fork 2582449 1340548232 (.fork 2563201 630764680 (.leaf 2563201 236363468) (.fork 2571353 394401212 (.leaf 2571353 158037744) (.leaf 2582449 236363468))) (.fork 2588881 709783552 (.leaf 2588881 236363468) (.fork 2601769 473420084 (.leaf 2601769 236363468) (.leaf 2621161 237056616))))) (.fork 2745649 2416313928 (.fork 2647129 1106957356 (.fork 2627641 474113232 (.leaf 2627641 237056616) (.leaf 2647129 237056616)) (.fork 2679769 632844124 (.leaf 2679769 237056616) (.fork 2685619 395787508 (.leaf 2685619 158037744) (.leaf 2745649 237749764)))) (.fork 2785561 1309356572 (.fork 2765569 713249292 (.leaf 2765569 237749764) (.fork 2778889 475499528 (.leaf 2778889 237749764) (.leaf 2785561 237749764))) (.fork 2825761 596107280 (.leaf 2825761 119221456) (.fork 2866249 476885824 (.leaf 2866249 238442912) (.leaf 2879809 238442912)))))))

private def data12 : Tree :=
  (.fork 2053489 18830751716 data10 data11)

private def data13 : Tree :=
  (.fork 1324801 36444335544 data9 data12)

private def data14 : Tree :=
  (.fork 410881 59730642604 data6 data13)

private def data15 : Tree :=
  (.fork 3442951 10006284528 (.fork 3157729 4754995280 (.fork 3003289 2389974304 (.fork 2920681 1193600856 (.fork 2886601 476885824 (.leaf 2886601 238442912) (.leaf 2920681 238442912)) (.fork 2961841 716715032 (.leaf 2961841 238442912) (.fork 2968729 478272120 (.leaf 2968729 239136060) (.leaf 3003289 239136060)))) (.fork 3052009 1196373448 (.fork 3031081 478272120 (.leaf 3031081 239136060) (.leaf 3052009 239136060)) (.fork 3073009 718101328 (.leaf 3073009 239136060) (.fork 3094081 478965268 (.leaf 3094081 239136060) (.leaf 3157729 239829208))))) (.fork 3279721 2365020976 (.fork 3193369 1200532336 (.fork 3179089 479658416 (.leaf 3179089 239829208) (.leaf 3193369 239829208)) (.fork 3200521 720873920 (.leaf 3200521 239829208) (.fork 3243601 481044712 (.leaf 3243601 240522356) (.leaf 3279721 240522356)))) (.fork 3352561 1164488640 (.fork 3307949 641855048 (.leaf 3307949 160810336) (.fork 3323329 481044712 (.leaf 3323329 240522356) (.leaf 3352561 240522356))) (.fork 3411409 522633592 (.leaf 3411409 241215504) (.fork 3418801 281418088 (.leaf 3418801 120607752) (.leaf 3442951 160810336)))))) (.fork 3728761 5251289248 (.fork 3523129 2658222580 (.fork 3485689 1206077520 (.fork 3463321 482431008 (.leaf 3463321 241215504) (.leaf 3485689 241215504)) (.fork 3500641 723646512 (.leaf 3500641 241215504) (.fork 3508129 482431008 (.leaf 3508129 241215504) (.leaf 3523129 241215504)))) (.fork 3613801 1452145060 (.fork 3530641 725725956 (.leaf 3530641 241908652) (.fork 3568321 483817304 (.leaf 3568321 241908652) (.leaf 3613801 241908652))) (.fork 3636649 726419104 (.leaf 3636649 241908652) (.fork 3659569 484510452 (.leaf 3659569 241908652) (.leaf 3728761 242601800))))) (.fork 3892729 2593066668 (.fork 3798601 1133296980 (.fork 3736489 485203600 (.leaf 3736489 242601800) (.leaf 3798601 242601800)) (.fork 3806401 648093380 (.leaf 3806401 242601800) (.fork 3869893 405491580 (.leaf 3869893 162196632) (.leaf 3892729 243294948)))) (.fork 3972049 1459769688 (.fork 3916441 729884844 (.leaf 3916441 243294948) (.fork 3948169 486589896 (.leaf 3948169 243294948) (.leaf 3972049 243294948))) (.fork 3988009 729884844 (.leaf 3988009 243294948) (.fork 3996001 486589896 (.leaf 3996001 243294948) (.leaf 4012009 243294948)))))))

private def data16 : Tree :=
  (.fork 4592449 9855178264 (.fork 4330747 5083547432 (.fork 4157521 2385122268 (.fork 4068289 1219940480 (.fork 4044121 487976192 (.leaf 4044121 243988096) (.leaf 4068289 243988096)) (.fork 4108729 731964288 (.leaf 4108729 243988096) (.fork 4116841 487976192 (.leaf 4116841 243988096) (.leaf 4157521 243988096)))) (.fork 4255969 1165181788 (.fork 4194304 512236372 (.leaf 4194304 22873884) (.fork 4214809 489362488 (.leaf 4214809 244681244) (.leaf 4255969 244681244))) (.fork 4280761 652945416 (.leaf 4280761 244681244) (.fork 4330561 408264172 (.leaf 4330561 244681244) (.leaf 4330747 163582928))))) (.fork 4456321 2698425164 (.fork 4355569 1224792516 (.fork 4338889 489362488 (.leaf 4338889 244681244) (.leaf 4355569 244681244)) (.fork 4363921 735430028 (.leaf 4363921 244681244) (.fork 4405801 490748784 (.leaf 4405801 245374392) (.leaf 4456321 245374392)))) (.fork 4541161 1473632648 (.fork 4464769 736123176 (.leaf 4464769 245374392) (.fork 4532641 490748784 (.leaf 4532641 245374392) (.leaf 4541161 245374392))) (.fork 4566769 737509472 (.leaf 4566769 245374392) (.fork 4583881 492135080 (.leaf 4583881 246067540) (.leaf 4592449 246067540)))))) (.fork 4932841 4771630832 (.fork 4782969 2130736952 (.fork 4657463 937829244 (.fork 4635409 410343616 (.leaf 4635409 246067540) (.leaf 4657463 164276076)) (.fork 4669921 527485628 (.leaf 4669921 246067540) (.fork 4748041 281418088 (.leaf 4748041 246067540) (.leaf 4782969 35350548)))) (.fork 4870849 1192907708 (.fork 4826809 576005988 (.leaf 4826809 82484612) (.fork 4853209 493521376 (.leaf 4853209 246760688) (.leaf 4870849 246760688))) (.fork 4879681 616901720 (.leaf 4879681 123380344) (.fork 4897369 493521376 (.leaf 4897369 246760688) (.leaf 4932841 246760688))))) (.fork 5139289 2640893880 (.fork 5013121 1237269180 (.fork 5004169 494907672 (.leaf 5004169 247453836) (.leaf 5013121 247453836)) (.fork 5031049 742361508 (.leaf 5031049 247453836) (.fork 5067001 494907672 (.leaf 5067001 247453836) (.leaf 5139289 247453836)))) (.fork 5177717 1403624700 (.fork 5148361 659876896 (.leaf 5148361 247453836) (.fork 5166529 412423060 (.leaf 5166529 247453836) (.leaf 5177717 164969224))) (.fork 5202961 743747804 (.leaf 5202961 247453836) (.fork 5230369 496293968 (.leaf 5230369 248146984) (.leaf 5257849 248146984)))))))

private def data17 : Tree :=
  (.fork 4012009 19861462792 data15 data16)

private def data18 : Tree :=
  (.fork 5929741 10498419608 (.fork 5650129 5125136312 (.fork 5470921 2735162008 (.fork 5331481 1242121216 (.fork 5276209 496293968 (.leaf 5276209 248146984) (.leaf 5331481 248146984)) (.fork 5340721 745827248 (.leaf 5340721 248146984) (.fork 5442889 497680264 (.leaf 5442889 248840132) (.leaf 5470921 248840132)))) (.fork 5527201 1493040792 (.fork 5480281 746520396 (.leaf 5480281 248840132) (.fork 5508409 497680264 (.leaf 5508409 248840132) (.leaf 5527201 248840132))) (.fork 5555449 746520396 (.leaf 5555449 248840132) (.fork 5621641 497680264 (.leaf 5621641 248840132) (.leaf 5650129 248840132))))) (.fork 5735339 2389974304 (.fork 5678689 1163102344 (.fork 5669161 497680264 (.leaf 5669161 248840132) (.leaf 5678689 248840132)) (.fork 5707321 665422080 (.leaf 5707321 249533280) (.fork 5726449 415888800 (.leaf 5726449 249533280) (.leaf 5735339 166355520)))) (.fork 5812921 1226871960 (.fork 5755201 561449880 (.leaf 5755201 249533280) (.fork 5764801 311916600 (.leaf 5764801 62383320) (.leaf 5812921 249533280))) (.fork 5841889 665422080 (.leaf 5841889 249533280) (.fork 5870929 415888800 (.leaf 5870929 249533280) (.leaf 5929741 166355520)))))) (.fork 6436343 5373283296 (.fork 6086089 2604850184 (.fork 5958481 1251132140 (.fork 5938969 500452856 (.leaf 5938969 250226428) (.leaf 5958481 250226428)) (.fork 5987809 750679284 (.leaf 5987809 250226428) (.fork 6046681 500452856 (.leaf 6046681 250226428) (.leaf 6086089 250226428)))) (.fork 6265009 1353718044 (.fork 6115729 751372432 (.leaf 6115729 250226428) (.fork 6135529 501146004 (.leaf 6135529 250226428) (.leaf 6265009 250919576))) (.fork 6355441 602345612 (.leaf 6355441 250919576) (.fork 6405961 351426036 (.leaf 6405961 250919576) (.leaf 6436343 100506460))))) (.fork 6538249 2768433112 (.fork 6466849 1256677324 (.fork 6446521 501839152 (.leaf 6446521 250919576) (.leaf 6466849 250919576)) (.fork 6497401 754838172 (.leaf 6497401 251612724) (.fork 6507601 503225448 (.leaf 6507601 251612724) (.leaf 6538249 251612724)))) (.fork 6723649 1511755788 (.fork 6651241 754838172 (.leaf 6651241 251612724) (.fork 6713281 503225448 (.leaf 6713281 251612724) (.leaf 6723649 251612724))) (.fork 6806881 756917616 (.leaf 6806881 252305872) (.fork 6848689 504611744 (.leaf 6848689 252305872) (.leaf 6869641 252305872)))))))

private def data19 : Tree :=
  (.fork 7557001 10472079984 (.fork 7219969 5398929772 (.fork 7070281 2612474812 (.fork 6967871 1179044748 (.fork 6932689 420740836 (.leaf 6932689 252305872) (.leaf 6967871 168434964)) (.fork 7006609 758303912 (.leaf 7006609 252305872) (.fork 7059649 505998040 (.leaf 7059649 252999020) (.leaf 7070281 252999020)))) (.fork 7166329 1433430064 (.fork 7091569 758997060 (.leaf 7091569 252999020) (.fork 7134241 505998040 (.leaf 7134241 252999020) (.leaf 7166329 252999020))) (.fork 7189057 674433004 (.leaf 7189057 168434964) (.fork 7198489 505998040 (.leaf 7198489 252999020) (.leaf 7219969 252999020))))) (.fork 7349521 2786454960 (.fork 7252249 1264995100 (.fork 7230721 505998040 (.leaf 7230721 252999020) (.leaf 7252249 252999020)) (.fork 7284601 758997060 (.leaf 7284601 252999020) (.fork 7327849 505998040 (.leaf 7327849 252999020) (.leaf 7349521 252999020)))) (.fork 7447441 1521459860 (.fork 7360369 760383356 (.leaf 7360369 252999020) (.fork 7392961 507384336 (.leaf 7392961 253692168) (.leaf 7447441 253692168))) (.fork 7458361 761076504 (.leaf 7458361 253692168) (.fork 7513081 507384336 (.leaf 7513081 253692168) (.leaf 7557001 253692168)))))) (.fork 7890481 5073150212 (.fork 7778521 2500184836 (.fork 7645373 1185283080 (.fork 7579009 422820280 (.leaf 7579009 253692168) (.leaf 7645373 169128112)) (.fork 7656289 762462800 (.leaf 7656289 253692168) (.fork 7711729 508770632 (.leaf 7711729 254385316) (.leaf 7778521 254385316)))) (.fork 7845601 1314901756 (.fork 7789681 763155948 (.leaf 7789681 254385316) (.fork 7823209 508770632 (.leaf 7823209 254385316) (.leaf 7845601 254385316))) (.fork 7856809 551745808 (.leaf 7856809 254385316) (.fork 7880599 297360492 (.leaf 7880599 169821260) (.leaf 7890481 127539232))))) (.fork 8128201 2572965376 (.fork 8025889 1274006024 (.fork 7946761 508770632 (.leaf 7946761 254385316) (.leaf 8025889 254385316)) (.fork 8048569 765235392 (.leaf 8048569 255078464) (.fork 8082649 510156928 (.leaf 8082649 255078464) (.leaf 8128201 255078464)))) (.fork 8288641 1298959352 (.fork 8162449 765235392 (.leaf 8162449 255078464) (.fork 8185321 510156928 (.leaf 8185321 255078464) (.leaf 8288641 255078464))) (.fork 8334769 533723960 (.leaf 8334769 255078464) (.fork 8388608 278645496 (.leaf 8388608 22873884) (.leaf 8392609 255771612)))))))

private def data20 : Tree :=
  (.fork 6869641 20970499592 data18 data19)

private def data21 : Tree :=
  (.fork 5257849 40831962384 data17 data20)

private def data22 : Tree :=
  (.fork 9480241 11036302456 (.fork 8994001 5556967516 (.fork 8637721 2816260324 (.fork 8462281 1278858060 (.fork 8427409 511543224 (.leaf 8427409 255771612) (.leaf 8462281 255771612)) (.fork 8508889 767314836 (.leaf 8508889 255771612) (.fork 8567329 511543224 (.leaf 8567329 255771612) (.leaf 8637721 255771612)))) (.fork 8779369 1537402264 (.fork 8720209 768007984 (.leaf 8720209 255771612) (.fork 8743849 512236372 (.leaf 8743849 255771612) (.leaf 8779369 256464760))) (.fork 8814961 769394280 (.leaf 8814961 256464760) (.fork 8826841 512929520 (.leaf 8826841 256464760) (.leaf 8994001 256464760))))) (.fork 9223369 2740707192 (.fork 9066121 1283016948 (.fork 9006001 512929520 (.leaf 9006001 256464760) (.leaf 9066121 256464760)) (.fork 9114361 770087428 (.leaf 9114361 256464760) (.fork 9138529 513622668 (.leaf 9138529 256464760) (.leaf 9223369 257157908)))) (.fork 9369721 1457690244 (.fork 9247681 771473724 (.leaf 9247681 257157908) (.fork 9296401 514315816 (.leaf 9296401 257157908) (.leaf 9369721 257157908))) (.fork 9393931 686216520 (.leaf 9393931 171900704) (.fork 9406489 514315816 (.leaf 9406489 257157908) (.leaf 9480241 257157908)))))) (.fork 10118761 5479334940 (.fork 9740641 2631882956 (.fork 9541921 1287868984 (.fork 9504889 514315816 (.leaf 9504889 257157908) (.leaf 9541921 257157908)) (.fork 9665881 773553168 (.leaf 9665881 257851056) (.fork 9728161 515702112 (.leaf 9728161 257851056) (.leaf 9740641 257851056)))) (.fork 10004569 1344013972 (.fork 9765625 568381360 (.leaf 9765625 51986100) (.fork 9840769 516395260 (.leaf 9840769 257851056) (.leaf 10004569 258544204))) (.fork 10029889 775632612 (.leaf 10029889 258544204) (.fork 10042561 517088408 (.leaf 10042561 258544204) (.leaf 10118761 258544204))))) (.fork 10349089 2847451984 (.fork 10182481 1292721020 (.fork 10156969 517088408 (.leaf 10156969 258544204) (.leaf 10182481 258544204)) (.fork 10259209 775632612 (.leaf 10259209 258544204) (.fork 10297681 517088408 (.leaf 10297681 258544204) (.leaf 10349089 258544204)))) (.fork 10569001 1554730964 (.fork 10374841 777018908 (.leaf 10374841 258544204) (.fork 10426441 518474704 (.leaf 10426441 259237352) (.leaf 10569001 259237352))) (.fork 10582009 777712056 (.leaf 10582009 259237352) (.fork 10608049 518474704 (.leaf 10608049 259237352) (.leaf 10621081 259237352)))))))

private def data23 : Tree :=
  (.fork 11785489 11000951908 (.fork 11175649 5550036036 (.fork 10975969 2771898852 (.fork 10883401 1298959352 (.fork 10699441 519167852 (.leaf 10699441 259237352) (.leaf 10883401 259930500)) (.fork 10896601 779791500 (.leaf 10896601 259930500) (.fork 10936249 519861000 (.leaf 10936249 259930500) (.leaf 10975969 259930500)))) (.fork 11082241 1472939500 (.fork 11015761 779791500 (.leaf 11015761 259930500) (.fork 11042329 519861000 (.leaf 11042329 259930500) (.leaf 11082241 259930500))) (.fork 11089567 693148000 (.leaf 11089567 173287000) (.fork 11095561 519861000 (.leaf 11095561 259930500) (.leaf 11175649 259930500))))) (.fork 11377129 2778137184 (.fork 11282881 1301038796 (.fork 11202409 519861000 (.leaf 11202409 259930500) (.leaf 11282881 259930500)) (.fork 11296321 781177796 (.leaf 11296321 259930500) (.fork 11363641 521247296 (.leaf 11363641 260623648) (.leaf 11377129 260623648)))) (.fork 11607649 1477098388 (.fork 11485321 781870944 (.leaf 11485321 260623648) (.fork 11498881 521247296 (.leaf 11498881 260623648) (.leaf 11607649 260623648))) (.fork 11648569 695227444 (.leaf 11648569 260623648) (.fork 11697083 434603796 (.leaf 11697083 173980148) (.leaf 11785489 260623648)))))) (.fork 12327121 5450915872 (.fork 12008989 2656836284 (.fork 11950849 1219247332 (.fork 11895601 522633592 (.leaf 11895601 261316796) (.leaf 11950849 261316796)) (.fork 11978521 696613740 (.leaf 11978521 261316796) (.fork 11992369 435296944 (.leaf 11992369 261316796) (.leaf 12008989 173980148)))) (.fork 12117361 1437588952 (.fork 12020089 653638564 (.leaf 12020089 261316796) (.fork 12033961 392321768 (.leaf 12033961 261316796) (.leaf 12117361 131004972))) (.fork 12187081 783950388 (.leaf 12187081 261316796) (.fork 12243001 522633592 (.leaf 12243001 261316796) (.leaf 12327121 261316796))))) (.fork 12524521 2794079588 (.fork 12439729 1309356572 (.fork 12369289 523326740 (.leaf 12369289 261316796) (.leaf 12439729 262009944)) (.fork 12453841 786029832 (.leaf 12453841 262009944) (.fork 12482089 524019888 (.leaf 12482089 262009944) (.leaf 12524521 262009944)))) (.fork 12649337 1484723016 (.fork 12538681 698693184 (.leaf 12538681 262009944) (.fork 12581209 436683240 (.leaf 12581209 262009944) (.leaf 12649337 174673296))) (.fork 12652249 786029832 (.leaf 12652249 262009944) (.fork 12666481 524019888 (.leaf 12666481 262009944) (.leaf 12752041 262009944)))))))

private def data24 : Tree :=
  (.fork 10621081 22037254364 data22 data23)

private def data25 : Tree :=
  (.fork 13890529 11061255784 (.fork 13388281 5563898996 (.fork 13053769 2887654568 (.fork 12837889 1311436016 (.fork 12823561 524019888 (.leaf 12823561 262009944) (.leaf 12837889 262009944)) (.fork 12909649 787416128 (.leaf 12909649 262009944) (.fork 13010449 525406184 (.leaf 13010449 262703092) (.leaf 13053769 262703092)))) (.fork 13184161 1576218552 (.fork 13082689 788109276 (.leaf 13082689 262703092) (.fork 13126129 525406184 (.leaf 13126129 262703092) (.leaf 13184161 262703092))) (.fork 13227769 788109276 (.leaf 13227769 262703092) (.fork 13271449 525406184 (.leaf 13271449 262703092) (.leaf 13388281 262703092))))) (.fork 13651919 2676244428 (.fork 13490929 1227565108 (.fork 13476241 525406184 (.leaf 13476241 262703092) (.leaf 13490929 262703092)) (.fork 13520329 702158924 (.leaf 13520329 263396240) (.fork 13623481 438762684 (.leaf 13623481 263396240) (.leaf 13651919 175366444)))) (.fork 13756681 1448679320 (.fork 13667809 790188720 (.leaf 13667809 263396240) (.fork 13697401 526792480 (.leaf 13697401 263396240) (.leaf 13756681 263396240))) (.fork 13830961 658490600 (.leaf 13830961 263396240) (.fork 13845841 395094360 (.leaf 13845841 131698120) (.leaf 13890529 263396240)))))) (.fork 14462809 5497356788 (.fork 14190289 2586828336 (.fork 13980121 1231030848 (.fork 13935289 526792480 (.leaf 13935289 263396240) (.leaf 13980121 263396240)) (.fork 13997521 704238368 (.leaf 13997521 176059592) (.fork 14145121 528178776 (.leaf 14145121 264089388) (.leaf 14190289 264089388)))) (.fork 14348907 1355797488 (.fork 14205361 563529324 (.leaf 14205361 264089388) (.fork 14280841 299439936 (.leaf 14280841 264089388) (.leaf 14348907 35350548))) (.fork 14386849 792268164 (.leaf 14386849 264089388) (.fork 14417209 528178776 (.leaf 14417209 264089388) (.leaf 14462809 264089388))))) (.fork 14830201 2910528452 (.fork 14615329 1321833236 (.fork 14600041 528178776 (.leaf 14600041 264089388) (.leaf 14615329 264089388)) (.fork 14691889 793654460 (.leaf 14691889 264089388) (.fork 14799409 529565072 (.leaf 14799409 264782536) (.leaf 14830201 264782536)))) (.fork 15031129 1588695216 (.fork 14845609 794347608 (.leaf 14845609 264782536) (.fork 14922769 529565072 (.leaf 14922769 264782536) (.leaf 15031129 264782536))) (.fork 15062161 794347608 (.leaf 15062161 264782536) (.fork 15124321 529565072 (.leaf 15124321 264782536) (.leaf 15264649 264782536)))))))

private def data26 : Tree :=
  (.fork 16589329 11296926104 (.fork 15912121 5755900992 (.fork 15437041 2830123284 (.fork 15342889 1325298976 (.fork 15295921 529565072 (.leaf 15295921 264782536) (.leaf 15342889 264782536)) (.fork 15358561 795733904 (.leaf 15358561 264782536) (.fork 15389929 530951368 (.leaf 15389929 265475684) (.leaf 15437041 265475684)))) (.fork 15578809 1504824308 (.fork 15452761 796427052 (.leaf 15452761 265475684) (.fork 15547249 530951368 (.leaf 15547249 265475684) (.leaf 15578809 265475684))) (.fork 15737089 708397256 (.leaf 15737089 265475684) (.fork 15813251 442921572 (.leaf 15813251 177445888) (.leaf 15912121 265475684))))) (.fork 16152361 2925777708 (.fork 16024009 1328764716 (.fork 16008001 530951368 (.leaf 16008001 265475684) (.leaf 16024009 265475684)) (.fork 16056049 797813348 (.leaf 16056049 265475684) (.fork 16104169 532337664 (.leaf 16104169 266168832) (.leaf 16152361 266168832)))) (.fork 16394401 1597012992 (.fork 16168441 798506496 (.leaf 16168441 266168832) (.fork 16216729 532337664 (.leaf 16216729 266168832) (.leaf 16394401 266168832))) (.fork 16410601 798506496 (.leaf 16410601 266168832) (.fork 16459249 532337664 (.leaf 16459249 266168832) (.leaf 16589329 266168832)))))) (.fork 17131321 5541025112 (.fork 16801801 2600691296 (.fork 16736281 1088242360 (.fork 16638241 532337664 (.leaf 16638241 266168832) (.leaf 16736281 266168832)) (.fork 16752649 555904696 (.leaf 16752649 266168832) (.fork 16777216 289735864 (.leaf 16777216 22873884) (.leaf 16801801 266861980)))) (.fork 17032129 1512448936 (.fork 16900321 711862996 (.leaf 16900321 266861980) (.fork 16974593 445001016 (.leaf 16974593 178139036) (.leaf 17032129 266861980))) (.fork 17048641 800585940 (.leaf 17048641 266861980) (.fork 17081689 533723960 (.leaf 17081689 266861980) (.leaf 17131321 266861980))))) (.fork 17648401 2940333816 (.fork 17280649 1335003048 (.fork 17247409 533723960 (.leaf 17247409 266861980) (.leaf 17280649 266861980)) (.fork 17297281 801279088 (.leaf 17297281 266861980) (.fork 17447329 534417108 (.leaf 17447329 266861980) (.leaf 17648401 267555128)))) (.fork 17799961 1605330768 (.fork 17732521 802665384 (.leaf 17732521 267555128) (.fork 17783089 535110256 (.leaf 17783089 267555128) (.leaf 17799961 267555128))) (.fork 17884441 802665384 (.leaf 17884441 267555128) (.fork 17901361 535110256 (.leaf 17901361 267555128) (.leaf 17986081 267555128)))))))

private def data27 : Tree :=
  (.fork 15264649 22358181888 data25 data26)

private def data28 : Tree :=
  (.fork 12752041 44395436252 data24 data27)

private def data29 : Tree :=
  (.fork 8392609 85227398636 data21 data28)

private def data30 : Tree :=
  (.fork 2879809 144958041240 data14 data29)

private def data31 : Tree :=
  (.fork 19465109 10802018432 (.fork 18464209 5453688464 (.fork 18191447 2588907780 (.fork 18088009 1249052696 (.fork 18003049 535110256 (.leaf 18003049 267555128) (.leaf 18088009 267555128)) (.fork 18139081 713942440 (.leaf 18139081 267555128) (.fork 18156121 446387312 (.leaf 18156121 267555128) (.leaf 18191447 178832184)))) (.fork 18258529 1339855084 (.fork 18241441 535110256 (.leaf 18241441 267555128) (.leaf 18258529 267555128)) (.fork 18344089 804744828 (.leaf 18344089 268248276) (.fork 18395521 536496552 (.leaf 18395521 268248276) (.leaf 18464209 268248276))))) (.fork 18983449 2864780684 (.fork 18809569 1341241380 (.fork 18722929 536496552 (.leaf 18722929 268248276) (.leaf 18809569 268248276)) (.fork 18826921 804744828 (.leaf 18826921 268248276) (.fork 18913801 536496552 (.leaf 18913801 268248276) (.leaf 18983449 268248276)))) (.fork 19280881 1523539304 (.fork 19035769 806131124 (.leaf 19035769 268248276) (.fork 19123129 537882848 (.leaf 19123129 268941424) (.leaf 19280881 268941424))) (.fork 19333609 717408180 (.leaf 19333609 268941424) (.fork 19439281 448466756 (.leaf 19439281 268941424) (.leaf 19465109 179525332)))))) (.fork 20097289 5348329968 (.fork 19775809 2678323872 (.fork 19545241 1152705124 (.fork 19487171 345880852 (.leaf 19487171 76939428) (.leaf 19545241 268941424)) (.fork 19562929 806824272 (.leaf 19562929 268941424) (.fork 19722481 537882848 (.leaf 19722481 268941424) (.leaf 19775809 268941424)))) (.fork 19902511 1525618748 (.fork 19811401 717408180 (.leaf 19811401 268941424) (.fork 19864849 448466756 (.leaf 19864849 268941424) (.leaf 19902511 179525332))) (.fork 19918369 808210568 (.leaf 19918369 268941424) (.fork 20079361 539269144 (.leaf 20079361 269634572) (.leaf 20097289 269634572))))) (.fork 20403289 2670006096 (.fork 20187049 1213702148 (.fork 20151121 404798432 (.leaf 20151121 135163860) (.leaf 20187049 269634572)) (.fork 20313049 808903716 (.leaf 20313049 269634572) (.fork 20367169 539269144 (.leaf 20367169 269634572) (.leaf 20403289 269634572)))) (.fork 20511149 1456303948 (.fork 20421361 647400232 (.leaf 20421361 269634572) (.fork 20457529 377765660 (.leaf 20457529 269634572) (.leaf 20511149 108131088))) (.fork 20675209 808903716 (.leaf 20675209 269634572) (.fork 20693401 539269144 (.leaf 20693401 269634572) (.leaf 20802721 269634572)))))))

private def data32 : Tree :=
  (.fork 22363441 11481303472 (.fork 21613201 5772536544 (.fork 21187609 2883495680 (.fork 21003889 1351638600 (.fork 20857489 540655440 (.leaf 20857489 270327720) (.leaf 21003889 270327720)) (.fork 21077281 810983160 (.leaf 21077281 270327720) (.fork 21132409 540655440 (.leaf 21132409 270327720) (.leaf 21187609 270327720)))) (.fork 21501769 1531857080 (.fork 21253933 720873920 (.leaf 21253933 180218480) (.fork 21353641 540655440 (.leaf 21353641 270327720) (.leaf 21501769 270327720))) (.fork 21520321 810983160 (.leaf 21520321 270327720) (.fork 21557449 540655440 (.leaf 21557449 270327720) (.leaf 21613201 270327720))))) (.fork 21893041 2889040864 (.fork 21687649 1353024896 (.fork 21631801 540655440 (.leaf 21631801 270327720) (.leaf 21687649 270327720)) (.fork 21743569 812369456 (.leaf 21743569 270327720) (.fork 21836929 542041736 (.leaf 21836929 271020868) (.leaf 21893041 271020868)))) (.fork 22188041 1536015968 (.fork 22005481 722953364 (.leaf 22005481 271020868) (.fork 22118209 451932496 (.leaf 22118209 271020868) (.leaf 22188041 180911628))) (.fork 22287841 813062604 (.leaf 22287841 271020868) (.fork 22306729 542041736 (.leaf 22306729 271020868) (.leaf 22363441 271020868)))))) (.fork 23164969 5708766928 (.fork 22877089 2895972344 (.fork 22572001 1265688248 (.fork 22401289 542041736 (.leaf 22401289 271020868) (.leaf 22572001 271020868)) (.fork 22648081 723646512 (.leaf 22648081 271020868) (.fork 22665187 452625644 (.leaf 22665187 180911628) (.leaf 22877089 271714016)))) (.fork 22972849 1630284096 (.fork 22915369 815142048 (.leaf 22915369 271714016) (.fork 22934521 543428032 (.leaf 22934521 271714016) (.leaf 22972849 271714016))) (.fork 23030401 815142048 (.leaf 23030401 271714016) (.fork 23049601 543428032 (.leaf 23049601 271714016) (.leaf 23164969 271714016))))) (.fork 23785129 2812794584 (.fork 23338561 1359956376 (.fork 23203489 543428032 (.leaf 23203489 271714016) (.leaf 23338561 271714016)) (.fork 23629321 816528344 (.leaf 23629321 271714016) (.fork 23726641 544814328 (.leaf 23726641 272407164) (.leaf 23785129 272407164)))) (.fork 24098281 1452838208 (.fork 23902321 817221492 (.leaf 23902321 272407164) (.fork 24039409 544814328 (.leaf 24039409 272407164) (.leaf 24098281 272407164))) (.fork 24137569 635616716 (.leaf 24137569 90802388) (.fork 24196561 544814328 (.leaf 24196561 272407164) (.leaf 24314761 272407164)))))))

private def data33 : Tree :=
  (.fork 20802721 22283321904 data31 data32)

private def data34 : Tree :=
  (.fork 25775929 11803617292 (.fork 24990001 5775309136 (.fork 24571849 2998558248 (.fork 24373969 1362035820 (.fork 24334489 544814328 (.leaf 24334489 272407164) (.leaf 24373969 272407164)) (.fork 24433249 817221492 (.leaf 24433249 272407164) (.fork 24512401 544814328 (.leaf 24512401 272407164) (.leaf 24571849 272407164)))) (.fork 24730729 1636522428 (.fork 24671089 817221492 (.leaf 24671089 272407164) (.fork 24690961 544814328 (.leaf 24690961 272407164) (.leaf 24730729 272407164))) (.fork 24870169 819300936 (.leaf 24870169 273100312) (.fork 24930049 546200624 (.leaf 24930049 273100312) (.leaf 24990001 273100312))))) (.fork 25210441 2776750888 (.fork 25090081 1274699172 (.fork 25030009 546200624 (.leaf 25030009 273100312) (.leaf 25090081 273100312)) (.fork 25110121 728498548 (.leaf 25110121 273100312) (.fork 25153757 455398236 (.leaf 25153757 182297924) (.leaf 25210441 273100312)))) (.fork 25411681 1502051716 (.fork 25230529 682750780 (.leaf 25230529 273100312) (.fork 25391521 409650468 (.leaf 25391521 273100312) (.leaf 25411681 136550156))) (.fork 25512601 819300936 (.leaf 25512601 273100312) (.fork 25593481 546200624 (.leaf 25593481 273100312) (.leaf 25775929 273100312)))))) (.fork 26739241 6028308156 (.fork 26081449 3011034912 (.fork 25877569 1368274152 (.fork 25816561 546893772 (.leaf 25816561 273100312) (.leaf 25877569 273793460)) (.fork 25999801 821380380 (.leaf 25999801 273793460) (.fork 26020201 547586920 (.leaf 26020201 273793460) (.leaf 26081449 273793460)))) (.fork 26491609 1642760760 (.fork 26142769 821380380 (.leaf 26142769 273793460) (.fork 26204161 547586920 (.leaf 26204161 273793460) (.leaf 26491609 273793460))) (.fork 26553409 821380380 (.leaf 26553409 273793460) (.fork 26697889 547586920 (.leaf 26697889 273793460) (.leaf 26739241 273793460))))) (.fork 27321529 3017273244 (.fork 26925721 1370353596 (.fork 26822041 547586920 (.leaf 26822041 273793460) (.leaf 26925721 273793460)) (.fork 27008809 822766676 (.leaf 27008809 273793460) (.fork 27133681 548973216 (.leaf 27133681 274486608) (.leaf 27321529 274486608)))) (.fork 27426169 1646919648 (.fork 27363361 823459824 (.leaf 27363361 274486608) (.fork 27384289 548973216 (.leaf 27384289 274486608) (.leaf 27426169 274486608))) (.fork 27678121 823459824 (.leaf 27678121 274486608) (.fork 27804529 548973216 (.leaf 27804529 274486608) (.leaf 27867841 274486608)))))))

private def data35 : Tree :=
  (.fork 29604481 11549925124 (.fork 28934443 5659553420 (.fork 28334329 2630496660 (.fork 28058209 1373126188 (.fork 27888961 548973216 (.leaf 27888961 274486608) (.leaf 28058209 274486608)) (.fork 28121809 824152972 (.leaf 28121809 274486608) (.fork 28185481 549666364 (.leaf 28185481 274486608) (.leaf 28334329 275179756)))) (.fork 28590409 1257370472 (.fork 28398241 688295964 (.leaf 28398241 137936452) (.fork 28440889 550359512 (.leaf 28440889 275179756) (.leaf 28590409 275179756))) (.fork 28629151 569074508 (.leaf 28629151 110210532) (.fork 28633201 458863976 (.leaf 28633201 275179756) (.leaf 28934443 183684220))))) (.fork 29235649 3029056760 (.fork 29019769 1375898780 (.fork 28955161 550359512 (.leaf 28955161 275179756) (.leaf 29019769 275179756)) (.fork 29084449 825539268 (.leaf 29084449 275179756) (.fork 29149201 550359512 (.leaf 29149201 275179756) (.leaf 29235649 275179756)))) (.fork 29365561 1653157980 (.fork 29300569 825539268 (.leaf 29300569 275179756) (.fork 29343889 550359512 (.leaf 29343889 275179756) (.leaf 29365561 275179756))) (.fork 29495761 827618712 (.leaf 29495761 275872904) (.fork 29560969 551745808 (.leaf 29560969 275872904) (.leaf 29604481 275872904)))))) (.fork 30459361 5890371704 (.fork 30019441 2942413260 (.fork 29691601 1379364520 (.fork 29626249 551745808 (.leaf 29626249 275872904) (.leaf 29691601 275872904)) (.fork 29931841 827618712 (.leaf 29931841 275872904) (.fork 29997529 551745808 (.leaf 29997529 275872904) (.leaf 30019441 275872904)))) (.fork 30261001 1563048740 (.fork 30063289 735430028 (.leaf 30063289 275872904) (.fork 30080231 459557124 (.leaf 30080231 183684220) (.leaf 30261001 275872904))) (.fork 30283009 827618712 (.leaf 30283009 275872904) (.fork 30327049 551745808 (.leaf 30327049 275872904) (.leaf 30459361 275872904))))) (.fork 30880249 2947958444 (.fork 30547729 1288562132 (.fork 30481441 551745808 (.leaf 30481441 275872904) (.leaf 30547729 275872904)) (.fork 30591961 736816324 (.leaf 30591961 275872904) (.fork 30664297 460943420 (.leaf 30664297 184377368) (.leaf 30880249 276566052)))) (.fork 31058329 1659396312 (.fork 30946969 829698156 (.leaf 30946969 276566052) (.fork 31013761 553132104 (.leaf 31013761 276566052) (.leaf 31058329 276566052))) (.fork 31147561 829698156 (.leaf 31147561 276566052) (.fork 31259281 553132104 (.leaf 31259281 276566052) (.leaf 31618129 276566052)))))))

private def data36 : Tree :=
  (.fork 27867841 23353542416 data34 data35)

private def data37 : Tree :=
  (.fork 24314761 45636864320 data33 data36)

private def data38 : Tree :=
  (.fork 33535681 11864614316 (.fork 32364721 6001968532 (.fork 31933801 2952117332 (.fork 31820881 1290641576 (.fork 31798321 553132104 (.leaf 31798321 276566052) (.leaf 31820881 276566052)) (.fork 31855013 737509472 (.leaf 31855013 184377368) (.fork 31888609 553132104 (.leaf 31888609 276566052) (.leaf 31933801 276566052)))) (.fork 32024281 1661475756 (.fork 31956409 829698156 (.leaf 31956409 276566052) (.fork 32001649 553132104 (.leaf 32001649 276566052) (.leaf 32024281 276566052))) (.fork 32137561 831777600 (.leaf 32137561 277259200) (.fork 32296489 554518400 (.leaf 32296489 277259200) (.leaf 32364721 277259200))))) (.fork 32913169 3049851200 (.fork 32501401 1386296000 (.fork 32410249 554518400 (.leaf 32410249 277259200) (.leaf 32501401 277259200)) (.fork 32615521 831777600 (.leaf 32615521 277259200) (.fork 32684089 554518400 (.leaf 32684089 277259200) (.leaf 32913169 277259200)))) (.fork 33051001 1663555200 (.fork 32959081 831777600 (.leaf 32959081 277259200) (.fork 32982049 554518400 (.leaf 32982049 277259200) (.leaf 33051001 277259200))) (.fork 33396841 831777600 (.leaf 33396841 277259200) (.fork 33443089 554518400 (.leaf 33443089 277259200) (.leaf 33535681 277259200)))))) (.fork 34304449 5862645784 (.fork 33884041 2802397364 (.fork 33651601 1134683276 (.fork 33554432 300826232 (.leaf 33554432 22873884) (.leaf 33651601 277952348)) (.fork 33721249 833857044 (.leaf 33721249 277952348) (.fork 33790969 555904696 (.leaf 33790969 277952348) (.leaf 33884041 277952348)))) (.fork 34140649 1667714088 (.fork 33953929 833857044 (.leaf 33953929 277952348) (.fork 34093921 555904696 (.leaf 34093921 277952348) (.leaf 34140649 277952348))) (.fork 34210801 833857044 (.leaf 34210801 277952348) (.fork 34234201 555904696 (.leaf 34234201 277952348) (.leaf 34304449 277952348))))) (.fork 34586161 3060248420 (.fork 34421689 1389761740 (.fork 34351321 555904696 (.leaf 34351321 277952348) (.leaf 34421689 277952348)) (.fork 34445161 833857044 (.leaf 34445161 277952348) (.fork 34562641 555904696 (.leaf 34562641 277952348) (.leaf 34586161 277952348)))) (.fork 35081929 1670486680 (.fork 34774609 834550192 (.leaf 34774609 277952348) (.fork 34845409 556597844 (.leaf 34845409 277952348) (.leaf 35081929 278645496))) (.fork 35129329 835936488 (.leaf 35129329 278645496) (.fork 35271721 557290992 (.leaf 35271721 278645496) (.leaf 35438209 278645496)))))))

private def data39 : Tree :=
  (.fork 37834801 11972745404 (.fork 36808489 6046330004 (.fork 36264691 2973604920 (.fork 35844169 1300345648 (.fork 35772361 557290992 (.leaf 35772361 278645496) (.leaf 35844169 278645496)) (.fork 36084049 743054656 (.leaf 36084049 278645496) (.fork 36132121 464409160 (.leaf 36132121 278645496) (.leaf 36264691 185763664)))) (.fork 36517849 1673259272 (.fork 36348841 835936488 (.leaf 36348841 278645496) (.fork 36445369 557290992 (.leaf 36445369 278645496) (.leaf 36517849 278645496))) (.fork 36566209 837322784 (.leaf 36566209 278645496) (.fork 36638809 558677288 (.leaf 36638809 279338644) (.leaf 36808489 279338644))))) (.fork 37222201 3072725084 (.fork 36954241 1396693220 (.fork 36881329 558677288 (.leaf 36881329 279338644) (.leaf 36954241 279338644)) (.fork 37075921 838015932 (.leaf 37075921 279338644) (.fork 37100281 558677288 (.leaf 37100281 279338644) (.leaf 37222201 279338644)))) (.fork 37589161 1676031864 (.fork 37368769 838015932 (.leaf 37368769 279338644) (.fork 37466641 558677288 (.leaf 37466641 279338644) (.leaf 37589161 279338644))) (.fork 37613689 838015932 (.leaf 37613689 279338644) (.fork 37736449 558677288 (.leaf 37736449 279338644) (.leaf 37834801 279338644)))))) (.fork 38950081 5926415400 (.fork 38427601 2845372540 (.fork 38105929 1305197684 (.fork 37982569 558677288 (.leaf 37982569 279338644) (.leaf 38105929 279338644)) (.fork 38272753 746520396 (.leaf 38272753 186456812) (.fork 38402809 560063584 (.leaf 38402809 280031792) (.leaf 38427601 280031792)))) (.fork 38651089 1540174856 (.fork 38477209 840095376 (.leaf 38477209 280031792) (.fork 38576521 560063584 (.leaf 38576521 280031792) (.leaf 38651089 280031792))) (.fork 38700841 700079480 (.leaf 38700841 280031792) (.fork 38800441 420047688 (.leaf 38800441 280031792) (.leaf 38950081 140015896))))) (.fork 39325441 3081042860 (.fork 39150049 1400158960 (.fork 39025009 560063584 (.leaf 39025009 280031792) (.leaf 39150049 280031792)) (.fork 39225169 840095376 (.leaf 39225169 280031792) (.fork 39300361 560063584 (.leaf 39300361 280031792) (.leaf 39325441 280031792)))) (.fork 39677401 1680883900 (.fork 39400729 840095376 (.leaf 39400729 280031792) (.fork 39526369 560063584 (.leaf 39526369 280031792) (.leaf 39677401 280031792))) (.fork 39702601 840788524 (.leaf 39702601 280031792) (.fork 39828721 560756732 (.leaf 39828721 280031792) (.leaf 39904489 280724940)))))))

private def data40 : Tree :=
  (.fork 35438209 23837359720 data38 data39)

private def data41 : Tree :=
  (.fork 42133081 11631716588 (.fork 40691641 5867497820 (.fork 40353607 2869632720 (.fork 40056241 1185283080 (.fork 39980329 561449880 (.leaf 39980329 280724940) (.leaf 40056241 280724940)) (.fork 40157569 623833200 (.leaf 40157569 280724940) (.fork 40233649 343108260 (.leaf 40233649 280724940) (.leaf 40353607 62383320)))) (.fork 40462321 1684349640 (.fork 40360609 842174820 (.leaf 40360609 280724940) (.fork 40436881 561449880 (.leaf 40436881 280724940) (.leaf 40462321 280724940))) (.fork 40538689 842174820 (.leaf 40538689 280724940) (.fork 40615129 561449880 (.leaf 40615129 280724940) (.leaf 40691641 280724940))))) (.fork 41589601 2997865100 (.fork 40921609 1403624700 (.fork 40819321 561449880 (.leaf 40819321 280724940) (.leaf 40921609 280724940)) (.fork 41229241 842174820 (.leaf 41229241 280724940) (.fork 41306329 561449880 (.leaf 41306329 280724940) (.leaf 41589601 280724940)))) (.fork 41847961 1594240400 (.fork 41615401 749986136 (.leaf 41615401 280724940) (.fork 41781923 469261196 (.leaf 41781923 187843108) (.leaf 41847961 281418088))) (.fork 41899729 844254264 (.leaf 41899729 281418088) (.fork 42003361 562836176 (.leaf 42003361 281418088) (.leaf 42133081 281418088)))))) (.fork 43256929 5764218768 (.fork 42915601 2755956448 (.fork 42523441 1313515460 (.fork 42508549 469261196 (.leaf 42508549 187843108) (.leaf 42523441 281418088)) (.fork 42627841 844254264 (.leaf 42627841 281418088) (.fork 42863209 562836176 (.leaf 42863209 281418088) (.leaf 42915601 281418088)))) (.fork 43072969 1442440988 (.fork 42941809 598186724 (.leaf 42941809 281418088) (.fork 43046721 316768636 (.leaf 43046721 35350548) (.leaf 43072969 281418088))) (.fork 43151761 844254264 (.leaf 43151761 281418088) (.fork 43178041 562836176 (.leaf 43178041 281418088) (.leaf 43256929 281418088))))) (.fork 43986977 3008262320 (.fork 43546801 1315594904 (.fork 43309561 563529324 (.leaf 43309561 281418088) (.leaf 43546801 282111236)) (.fork 43652449 752065580 (.leaf 43652449 282111236) (.fork 43811161 469954344 (.leaf 43811161 282111236) (.leaf 43986977 187843108)))) (.fork 44342281 1692667416 (.fork 44049769 846333708 (.leaf 44049769 282111236) (.fork 44262409 564222472 (.leaf 44262409 282111236) (.leaf 44342281 282111236))) (.fork 44368921 846333708 (.leaf 44368921 282111236) (.fork 44528929 564222472 (.leaf 44528929 282111236) (.leaf 44609041 282111236)))))))

private def data42 : Tree :=
  (.fork 47018449 11793913220 (.fork 45954841 6121883136 (.fork 45010681 3105303040 (.fork 44769481 1410556180 (.fork 44742721 564222472 (.leaf 44742721 282111236) (.leaf 44769481 282111236)) (.fork 44903401 846333708 (.leaf 44903401 282111236) (.fork 44930209 564222472 (.leaf 44930209 282111236) (.leaf 45010681 282111236)))) (.fork 45387169 1694746860 (.fork 45144961 846333708 (.leaf 45144961 282111236) (.fork 45333289 564222472 (.leaf 45333289 282111236) (.leaf 45387169 282111236))) (.fork 45711121 848413152 (.leaf 45711121 282804384) (.fork 45738169 565608768 (.leaf 45738169 282804384) (.leaf 45954841 282804384))))) (.fork 46280809 3016580096 (.fork 46117681 1319753792 (.fork 45981961 565608768 (.leaf 45981961 282804384) (.leaf 46117681 282804384)) (.fork 46144849 754145024 (.leaf 46144849 282804384) (.fork 46268279 471340640 (.leaf 46268279 188536256) (.leaf 46280809 282804384)))) (.fork 46635241 1696826304 (.fork 46553329 848413152 (.leaf 46553329 282804384) (.fork 46607929 565608768 (.leaf 46607929 282804384) (.leaf 46635241 282804384))) (.fork 46689889 848413152 (.leaf 46689889 282804384) (.fork 46799281 565608768 (.leaf 46799281 282804384) (.leaf 47018449 282804384)))))) (.fork 48260809 5672030084 (.fork 47375689 2785068664 (.fork 47100769 1225485664 (.fork 47045881 377072512 (.leaf 47045881 94268128) (.leaf 47100769 282804384)) (.fork 47183161 848413152 (.leaf 47183161 282804384) (.fork 47210641 565608768 (.leaf 47210641 282804384) (.leaf 47375689 282804384)))) (.fork 47706649 1559583000 (.fork 47458321 709090404 (.leaf 47458321 142095340) (.fork 47596201 566995064 (.leaf 47596201 283497532) (.leaf 47706649 283497532))) (.fork 47761921 850492596 (.leaf 47761921 283497532) (.fork 47844889 566995064 (.leaf 47844889 283497532) (.leaf 48260809 283497532))))) (.fork 48594841 2886961420 (.fork 48427681 1417487660 (.fork 48288601 566995064 (.leaf 48288601 283497532) (.leaf 48427681 283497532)) (.fork 48455521 850492596 (.leaf 48455521 283497532) (.fork 48539089 566995064 (.leaf 48539089 283497532) (.leaf 48594841 283497532)))) (.fork 48828125 1469473760 (.fork 48678529 618981164 (.leaf 48678529 283497532) (.fork 48762289 335483632 (.leaf 48762289 283497532) (.leaf 48828125 51986100))) (.fork 48874081 850492596 (.leaf 48874081 283497532) (.fork 48958009 566995064 (.leaf 48958009 283497532) (.leaf 49014001 283497532)))))))

private def data43 : Tree :=
  (.fork 44609041 23425629808 data41 data42)

private def data44 : Tree :=
  (.fork 39904489 47262989528 data40 data43)

private def data45 : Tree :=
  (.fork 31618129 92899853848 data37 data44)

private def data46 : Tree :=
  (.fork 51940849 11952644112 (.fork 50452609 5776695432 (.fork 49547521 2744172932 (.fork 49266361 1323219532 (.fork 49182169 566995064 (.leaf 49182169 283497532) (.leaf 49266361 283497532)) (.fork 49378729 756224468 (.leaf 49378729 283497532) (.fork 49430863 472726936 (.leaf 49430863 189229404) (.leaf 49547521 283497532)))) (.fork 49801249 1420953400 (.fork 49603849 568381360 (.leaf 49603849 284190680) (.leaf 49801249 284190680)) (.fork 49970761 852572040 (.leaf 49970761 284190680) (.fork 50112241 568381360 (.leaf 50112241 284190680) (.leaf 50452609 284190680))))) (.fork 51136801 3032522500 (.fork 50708641 1420953400 (.fork 50537881 568381360 (.leaf 50537881 284190680) (.leaf 50708641 284190680)) (.fork 50794129 852572040 (.leaf 50794129 284190680) (.fork 50822641 568381360 (.leaf 50822641 284190680) (.leaf 51136801 284190680)))) (.fork 51652969 1611569100 (.fork 51251281 852572040 (.leaf 51251281 284190680) (.fork 51509329 568381360 (.leaf 51509329 284190680) (.leaf 51652969 284190680))) (.fork 51739249 758997060 (.leaf 51739249 284190680) (.fork 51895117 474806380 (.leaf 51895117 189922552) (.leaf 51940849 284883828)))))) (.fork 53392249 6175948680 (.fork 52374169 3133722108 (.fork 52027369 1424419140 (.fork 51998521 569767656 (.leaf 51998521 284883828) (.leaf 52027369 284883828)) (.fork 52113961 854651484 (.leaf 52113961 284883828) (.fork 52258441 569767656 (.leaf 52258441 284883828) (.leaf 52374169 284883828)))) (.fork 52606009 1709302968 (.fork 52461049 854651484 (.leaf 52461049 284883828) (.fork 52519009 569767656 (.leaf 52519009 284883828) (.leaf 52606009 284883828))) (.fork 53042089 854651484 (.leaf 53042089 284883828) (.fork 53246209 569767656 (.leaf 53246209 284883828) (.leaf 53392249 284883828))))) (.fork 54007801 3042226572 (.fork 53597041 1424419140 (.fork 53421481 569767656 (.leaf 53421481 284883828) (.leaf 53597041 284883828)) (.fork 53743561 854651484 (.leaf 53743561 284883828) (.fork 53772889 569767656 (.leaf 53772889 284883828) (.leaf 54007801 284883828)))) (.fork 54439939 1617807432 (.fork 54037201 761076504 (.leaf 54037201 284883828) (.fork 54302161 476192676 (.leaf 54302161 285576976) (.leaf 54439939 190615700))) (.fork 54656449 856730928 (.leaf 54656449 285576976) (.fork 54922921 571153952 (.leaf 54922921 285576976) (.leaf 55011889 285576976)))))))

private def data47 : Tree :=
  (.fork 57410929 12405269756 (.fork 56355049 6195356824 (.fork 55905529 3046385460 (.fork 55517401 1427884880 (.fork 55249489 571153952 (.leaf 55249489 285576976) (.leaf 55517401 285576976)) (.fork 55606849 856730928 (.leaf 55606849 285576976) (.fork 55636681 571153952 (.leaf 55636681 285576976) (.leaf 55905529 285576976)))) (.fork 56085121 1618500580 (.fork 55965361 856730928 (.leaf 55965361 285576976) (.fork 56055169 571153952 (.leaf 56055169 285576976) (.leaf 56085121 285576976))) (.fork 56181887 761769652 (.leaf 56181887 190615700) (.fork 56235001 571153952 (.leaf 56235001 285576976) (.leaf 56355049 285576976))))) (.fork 56866681 3148971364 (.fork 56595529 1431350620 (.fork 56505289 572540248 (.leaf 56505289 286270124) (.leaf 56595529 286270124)) (.fork 56685841 858810372 (.leaf 56685841 286270124) (.fork 56806369 572540248 (.leaf 56806369 286270124) (.leaf 56866681 286270124)))) (.fork 57138481 1717620744 (.fork 56957209 858810372 (.leaf 56957209 286270124) (.fork 56987401 572540248 (.leaf 56987401 286270124) (.leaf 57138481 286270124))) (.fork 57168721 858810372 (.leaf 57168721 286270124) (.fork 57350329 572540248 (.leaf 57350329 286270124) (.leaf 57410929 286270124)))))) (.fork 58863869 6209912932 (.fork 57866449 3054010088 (.fork 57592921 1431350620 (.fork 57501889 572540248 (.leaf 57501889 286270124) (.leaf 57592921 286270124)) (.fork 57623281 858810372 (.leaf 57623281 286270124) (.fork 57805609 572540248 (.leaf 57805609 286270124) (.leaf 57866449 286270124)))) (.fork 58415449 1622659468 (.fork 58079641 858810372 (.leaf 58079641 286270124) (.fork 58354321 572540248 (.leaf 58354321 286270124) (.leaf 58415449 286270124))) (.fork 58507201 763849096 (.leaf 58507201 286270124) (.fork 58813561 477578972 (.leaf 58813561 286270124) (.leaf 58863869 191308848))))) (.fork 59274601 3155902844 (.fork 58997761 1434123212 (.fork 58874929 573233396 (.leaf 58874929 286270124) (.leaf 58997761 286963272)) (.fork 59089969 860889816 (.leaf 59089969 286963272) (.fork 59151481 573926544 (.leaf 59151481 286963272) (.leaf 59274601 286963272)))) (.fork 59644729 1721779632 (.fork 59336209 860889816 (.leaf 59336209 286963272) (.fork 59552089 573926544 (.leaf 59552089 286963272) (.leaf 59644729 286963272))) (.fork 59706529 860889816 (.leaf 59706529 286963272) (.fork 59923081 573926544 (.leaf 59923081 286963272) (.leaf 60109009 286963272)))))))

private def data48 : Tree :=
  (.fork 55011889 24357913868 data46 data47)

private def data49 : Tree :=
  (.fork 62932489 12121079076 (.fork 61984129 5878588188 (.fork 61105489 3158675436 (.fork 60202081 1434816360 (.fork 60171049 573926544 (.leaf 60171049 286963272) (.leaf 60202081 286963272)) (.fork 60668521 860889816 (.leaf 60668521 286963272) (.fork 60730849 573926544 (.leaf 60730849 286963272) (.leaf 61105489 286963272)))) (.fork 61481281 1723859076 (.fork 61199329 860889816 (.leaf 61199329 286963272) (.fork 61293241 573926544 (.leaf 61293241 286963272) (.leaf 61481281 286963272))) (.fork 61669609 862969260 (.leaf 61669609 287656420) (.fork 61889689 575312840 (.leaf 61889689 287656420) (.leaf 61984129 287656420))))) (.fork 62520649 2719912752 (.fork 62078641 1438282100 (.fork 62047129 575312840 (.leaf 62047129 287656420) (.leaf 62078641 287656420)) (.fork 62141689 862969260 (.leaf 62141689 287656420) (.fork 62425801 575312840 (.leaf 62425801 287656420) (.leaf 62520649 287656420)))) (.fork 62742241 1281630652 (.fork 62570773 623833200 (.leaf 62570773 192001996) (.fork 62710561 431831204 (.leaf 62710561 287656420) (.leaf 62742241 144174784))) (.fork 62748517 657797452 (.leaf 62748517 82484612) (.fork 62837329 575312840 (.leaf 62837329 287656420) (.leaf 62932489 287656420)))))) (.fork 64850809 6242490888 (.fork 63888049 3070645640 (.fork 63186601 1438282100 (.fork 62995969 575312840 (.leaf 62995969 287656420) (.leaf 63186601 287656420)) (.fork 63218401 862969260 (.leaf 63218401 287656420) (.fork 63409369 575312840 (.leaf 63409369 287656420) (.leaf 63888049 287656420)))) (.fork 64272289 1632363540 (.fork 64144081 863662408 (.leaf 64144081 287656420) (.fork 64176121 576005988 (.leaf 64176121 287656420) (.leaf 64272289 288349568))) (.fork 64481201 768701132 (.leaf 64481201 192001996) (.fork 64625521 576699136 (.leaf 64625521 288349568) (.leaf 64850809 288349568))))) (.fork 65431921 3171845248 (.fork 65108761 1441747840 (.fork 64947481 576699136 (.leaf 64947481 288349568) (.leaf 65108761 288349568)) (.fork 65302561 865048704 (.leaf 65302561 288349568) (.fork 65399569 576699136 (.leaf 65399569 288349568) (.leaf 65431921 288349568)))) (.fork 65788321 1730097408 (.fork 65496649 865048704 (.leaf 65496649 288349568) (.fork 65626201 576699136 (.leaf 65626201 288349568) (.leaf 65788321 288349568))) (.fork 65885689 865048704 (.leaf 65885689 288349568) (.fork 65983129 576699136 (.leaf 65983129 288349568) (.leaf 66373609 288349568)))))))

private def data50 : Tree :=
  (.fork 69072721 12189700728 (.fork 67782289 5992957608 (.fork 67092481 2909835304 (.fork 66699889 1441747840 (.fork 66601921 576699136 (.leaf 66601921 288349568) (.leaf 66699889 288349568)) (.fork 66765241 865048704 (.leaf 66765241 288349568) (.fork 66896041 576699136 (.leaf 66896041 288349568) (.leaf 67092481 288349568)))) (.fork 67551961 1468087464 (.fork 67108864 600959316 (.leaf 67108864 22873884) (.fork 67387681 578085432 (.leaf 67387681 289042716) (.leaf 67551961 289042716))) (.fork 67584841 867128148 (.leaf 67584841 289042716) (.fork 67749361 578085432 (.leaf 67749361 289042716) (.leaf 67782289 289042716))))) (.fork 68417929 3083122304 (.fork 67947049 1348866008 (.fork 67848169 578085432 (.leaf 67848169 289042716) (.leaf 67947049 289042716)) (.fork 68277169 770780576 (.leaf 68277169 289042716) (.fork 68376361 481737860 (.leaf 68376361 289042716) (.leaf 68417929 192695144)))) (.fork 68740681 1734256296 (.fork 68442529 867128148 (.leaf 68442529 289042716) (.fork 68674369 578085432 (.leaf 68674369 289042716) (.leaf 68740681 289042716))) (.fork 68773849 867128148 (.leaf 68773849 289042716) (.fork 68840209 578085432 (.leaf 68840209 289042716) (.leaf 69072721 289042716)))))) (.fork 70946929 6196743120 (.fork 69939769 3009648616 (.fork 69343957 1271926580 (.fork 69172489 404798432 (.leaf 69172489 289042716) (.leaf 69343957 115755716)) (.fork 69372241 867128148 (.leaf 69372241 289042716) (.fork 69772609 578085432 (.leaf 69772609 289042716) (.leaf 69939769 289042716)))) (.fork 70341769 1737722036 (.fork 70040161 868514444 (.leaf 70040161 289042716) (.fork 70174129 579471728 (.leaf 70174129 289735864) (.leaf 70341769 289735864))) (.fork 70375321 869207592 (.leaf 70375321 289735864) (.fork 70879561 579471728 (.leaf 70879561 289735864) (.leaf 70946929 289735864))))) (.fork 71588521 3187094504 (.fork 71081761 1448679320 (.fork 71048041 579471728 (.leaf 71048041 289735864) (.leaf 71081761 289735864)) (.fork 71284249 869207592 (.leaf 71284249 289735864) (.fork 71351809 579471728 (.leaf 71351809 289735864) (.leaf 71588521 289735864)))) (.fork 72471169 1738415184 (.fork 71690089 869207592 (.leaf 71690089 289735864) (.fork 72267001 579471728 (.leaf 72267001 289735864) (.leaf 72471169 289735864))) (.fork 72607441 869207592 (.leaf 72607441 289735864) (.fork 72709729 579471728 (.leaf 72709729 289735864) (.leaf 72880369 289735864)))))))

private def data51 : Tree :=
  (.fork 66373609 24310779804 data49 data50)

private def data52 : Tree :=
  (.fork 60109009 48668693672 data48 data51)

private def data53 : Tree :=
  (.fork 75672601 12594499160 (.fork 74425129 6193970528 (.fork 73560059 3096292116 (.fork 72982849 1353718044 (.fork 72914521 579471728 (.leaf 72914521 289735864) (.leaf 72982849 289735864)) (.fork 73324969 774246316 (.leaf 73324969 290429012) (.fork 73496329 483817304 (.leaf 73496329 290429012) (.leaf 73560059 193388292)))) (.fork 73942801 1742574072 (.fork 73633561 871287036 (.leaf 73633561 290429012) (.fork 73908409 580858024 (.leaf 73908409 290429012) (.leaf 73942801 290429012))) (.fork 74114881 871287036 (.leaf 74114881 290429012) (.fork 74356129 580858024 (.leaf 74356129 290429012) (.leaf 74425129 290429012))))) (.fork 75047569 3097678412 (.fork 74618461 1355104340 (.fork 74459641 483817304 (.leaf 74459641 290429012) (.leaf 74618461 193388292)) (.fork 74666881 871287036 (.leaf 74666881 290429012) (.fork 74770609 580858024 (.leaf 74770609 290429012) (.leaf 75047569 290429012)))) (.fork 75359761 1742574072 (.fork 75151561 871287036 (.leaf 75151561 290429012) (.fork 75290329 580858024 (.leaf 75290329 290429012) (.leaf 75359761 290429012))) (.fork 75498721 871287036 (.leaf 75498721 290429012) (.fork 75568249 580858024 (.leaf 75568249 290429012) (.leaf 75672601 290429012)))))) (.fork 77141089 6400528632 (.fork 76335169 3198184872 (.fork 75916369 1452145060 (.fork 75811849 580858024 (.leaf 75811849 290429012) (.leaf 75916369 290429012)) (.fork 76020961 871287036 (.leaf 76020961 290429012) (.fork 76230361 580858024 (.leaf 76230361 290429012) (.leaf 76335169 290429012)))) (.fork 76615009 1746039812 (.fork 76405081 872673332 (.leaf 76405081 290429012) (.fork 76510009 582244320 (.leaf 76510009 291122160) (.leaf 76615009 291122160))) (.fork 76755121 873366480 (.leaf 76755121 291122160) (.fork 77070841 582244320 (.leaf 77070841 291122160) (.leaf 77141089 291122160))))) (.fork 77986561 3202343760 (.fork 77563249 1455610800 (.fork 77492809 582244320 (.leaf 77492809 291122160) (.leaf 77563249 291122160)) (.fork 77774761 873366480 (.leaf 77774761 291122160) (.fork 77810041 582244320 (.leaf 77810041 291122160) (.leaf 77986561 291122160)))) (.fork 78304801 1746732960 (.fork 78092569 873366480 (.leaf 78092569 291122160) (.fork 78127921 582244320 (.leaf 78127921 291122160) (.leaf 78304801 291122160))) (.fork 78517321 873366480 (.leaf 78517321 291122160) (.fork 78552769 582244320 (.leaf 78552769 291122160) (.leaf 78623689 291122160)))))))

private def data54 : Tree :=
  (.fork 82065481 12556376020 (.fork 80478841 6222389596 (.fork 79798489 3109461928 (.fork 79085449 1455610800 (.fork 78978769 582244320 (.leaf 78978769 291122160) (.leaf 79085449 291122160)) (.fork 79619929 873366480 (.leaf 79619929 291122160) (.fork 79727041 582244320 (.leaf 79727041 291122160) (.leaf 79798489 291122160)))) (.fork 80120401 1653851128 (.fork 79941481 778405204 (.leaf 79941481 291815308) (.fork 80062991 486589896 (.leaf 80062991 194774588) (.leaf 80120401 291815308))) (.fork 80335369 875445924 (.leaf 80335369 291815308) (.fork 80442961 583630616 (.leaf 80442961 291815308) (.leaf 80478841 291815308))))) (.fork 81198121 3112927668 (.fork 81018001 1362035820 (.fork 80982001 583630616 (.leaf 80982001 291815308) (.leaf 81018001 291815308)) (.fork 81126049 778405204 (.leaf 81126049 291815308) (.fork 81182737 486589896 (.leaf 81182737 194774588) (.leaf 81198121 291815308)))) (.fork 81739681 1750891848 (.fork 81234169 875445924 (.leaf 81234169 291815308) (.fork 81522841 583630616 (.leaf 81522841 291815308) (.leaf 81739681 291815308))) (.fork 81775849 875445924 (.leaf 81775849 291815308) (.fork 81884401 583630616 (.leaf 81884401 291815308) (.leaf 82065481 291815308)))))) (.fork 84143929 6333986424 (.fork 83302129 3214127276 (.fork 82646281 1459076540 (.fork 82210489 583630616 (.leaf 82210489 291815308) (.leaf 82646281 291815308)) (.fork 82864609 875445924 (.leaf 82864609 291815308) (.fork 82973881 583630616 (.leaf 82973881 291815308) (.leaf 83302129 291815308)))) (.fork 83740801 1755050736 (.fork 83411689 877525368 (.leaf 83411689 292508456) (.fork 83484769 585016912 (.leaf 83484769 292508456) (.leaf 83740801 292508456))) (.fork 83850649 877525368 (.leaf 83850649 292508456) (.fork 83923921 585016912 (.leaf 83923921 292508456) (.leaf 84143929 292508456))))) (.fork 84695209 3119859148 (.fork 84400969 1364808412 (.fork 84290761 585016912 (.leaf 84290761 292508456) (.leaf 84400969 292508456)) (.fork 84604519 779791500 (.leaf 84604519 194774588) (.fork 84621601 585016912 (.leaf 84621601 292508456) (.leaf 84695209 292508456)))) (.fork 85137529 1755050736 (.fork 84805681 877525368 (.leaf 84805681 292508456) (.fork 85026841 585016912 (.leaf 85026841 292508456) (.leaf 85137529 292508456))) (.fork 85359121 877525368 (.leaf 85359121 292508456) (.fork 85396081 585016912 (.leaf 85396081 292508456) (.leaf 85692049 292508456)))))))

private def data55 : Tree :=
  (.fork 78623689 25150875180 data53 data54)

private def data56 : Tree :=
  (.fork 88943761 12559841760 (.fork 87291649 6201595156 (.fork 86694721 3122631740 (.fork 86136961 1462542280 (.fork 86062729 585016912 (.leaf 86062729 292508456) (.leaf 86136961 292508456)) (.fork 86174089 877525368 (.leaf 86174089 292508456) (.fork 86359849 585016912 (.leaf 86359849 292508456) (.leaf 86694721 292508456)))) (.fork 86938307 1660089460 (.fork 86843761 780484648 (.leaf 86843761 292508456) (.fork 86918329 487976192 (.leaf 86918329 292508456) (.leaf 86938307 195467736))) (.fork 87179569 879604812 (.leaf 87179569 293201604) (.fork 87254281 586403208 (.leaf 87254281 293201604) (.leaf 87291649 293201604))))) (.fork 88303609 3078963416 (.fork 87815641 1466008020 (.fork 87403801 586403208 (.leaf 87403801 293201604) (.leaf 87815641 293201604)) (.fork 87928129 879604812 (.leaf 87928129 293201604) (.fork 88190881 586403208 (.leaf 88190881 293201604) (.leaf 88303609 293201604)))) (.fork 88604569 1612955396 (.fork 88416409 733350584 (.leaf 88416409 293201604) (.fork 88529281 440148980 (.leaf 88529281 146947376) (.leaf 88604569 293201604))) (.fork 88717561 879604812 (.leaf 88717561 293201604) (.fork 88755241 586403208 (.leaf 88755241 293201604) (.leaf 88943761 293201604)))))) (.fork 90459121 6358246604 (.fork 89548369 3225217644 (.fork 89056969 1466008020 (.fork 88981489 586403208 (.leaf 88981489 293201604) (.leaf 89056969 293201604)) (.fork 89094721 879604812 (.leaf 89094721 293201604) (.fork 89510521 586403208 (.leaf 89510521 293201604) (.leaf 89548369 293201604)))) (.fork 89851441 1759209624 (.fork 89624089 879604812 (.leaf 89624089 293201604) (.fork 89737729 586403208 (.leaf 89737729 293201604) (.leaf 89851441 293201604))) (.fork 90079081 879604812 (.leaf 90079081 293201604) (.fork 90193009 586403208 (.leaf 90193009 293201604) (.leaf 90459121 293201604))))) (.fork 91145209 3133028960 (.fork 90649441 1369660448 (.fork 90518849 488669340 (.leaf 90518849 195467736) (.leaf 90649441 293201604)) (.fork 90878089 880991108 (.leaf 90878089 293201604) (.fork 90992521 587789504 (.leaf 90992521 293894752) (.leaf 91145209 293894752)))) (.fork 92179201 1763368512 (.fork 91221601 881684256 (.leaf 91221601 293894752) (.fork 91910569 587789504 (.leaf 91910569 293894752) (.leaf 92179201 293894752))) (.fork 92409769 881684256 (.leaf 92409769 293894752) (.fork 92525161 587789504 (.leaf 92525161 293894752) (.leaf 92602129 293894752)))))))

private def data57 : Tree :=
  (.fork 96098809 12660348220 (.fork 94497841 6373495860 (.fork 93334921 3232842272 (.fork 92756161 1469473760 (.fork 92717641 587789504 (.leaf 92717641 293894752) (.leaf 92756161 293894752)) (.fork 92987449 881684256 (.leaf 92987449 293894752) (.fork 93103201 587789504 (.leaf 93103201 293894752) (.leaf 93334921 293894752)))) (.fork 93876721 1763368512 (.fork 93644329 881684256 (.leaf 93644329 293894752) (.fork 93683041 587789504 (.leaf 93683041 293894752) (.leaf 93876721 293894752))) (.fork 94031809 881684256 (.leaf 94031809 293894752) (.fork 94458961 587789504 (.leaf 94458961 293894752) (.leaf 94497841 293894752))))) (.fork 95394289 3140653588 (.fork 94848121 1471553204 (.fork 94731289 587789504 (.leaf 94731289 293894752) (.leaf 94848121 293894752)) (.fork 94926049 883763700 (.leaf 94926049 294587900) (.fork 95043001 589175800 (.leaf 95043001 294587900) (.leaf 95394289 294587900)))) (.fork 95667961 1669100384 (.fork 95433361 785336684 (.leaf 95433361 294587900) (.fork 95443993 490748784 (.leaf 95443993 196160884) (.leaf 95667961 294587900))) (.fork 95785369 883763700 (.leaf 95785369 294587900) (.fork 95863681 589175800 (.leaf 95863681 294587900) (.leaf 96098809 294587900)))))) (.fork 97752769 6286852360 (.fork 96805921 3240466900 (.fork 96373489 1472939500 (.fork 96255721 589175800 (.leaf 96255721 294587900) (.leaf 96373489 294587900)) (.fork 96609241 883763700 (.leaf 96609241 294587900) (.fork 96687889 589175800 (.leaf 96687889 294587900) (.leaf 96805921 294587900)))) (.fork 97199881 1767527400 (.fork 97042201 883763700 (.leaf 97042201 294587900) (.fork 97160449 589175800 (.leaf 97160449 294587900) (.leaf 97199881 294587900))) (.fork 97436641 883763700 (.leaf 97436641 294587900) (.fork 97673689 589175800 (.leaf 97673689 294587900) (.leaf 97752769 294587900))))) (.fork 98585041 3046385460 (.fork 98029801 1375205632 (.fork 97972181 491441932 (.leaf 97972181 196854032) (.leaf 98029801 294587900)) (.fork 98148649 883763700 (.leaf 98148649 294587900) (.fork 98465929 589175800 (.leaf 98465929 294587900) (.leaf 98585041 294587900)))) (.fork 98982601 1671179828 (.fork 98624761 883763700 (.leaf 98624761 294587900) (.fork 98823481 589175800 (.leaf 98823481 294587900) (.leaf 98982601 294587900))) (.fork 99252847 787416128 (.leaf 99252847 196854032) (.fork 99341089 590562096 (.leaf 99341089 295281048) (.leaf 99460729 295281048)))))))

private def data58 : Tree :=
  (.fork 92602129 25220189980 data56 data57)

private def data59 : Tree :=
  (.fork 85692049 50371065160 data55 data58)

private def data60 : Tree :=
  (.fork 72880369 99039758832 data52 data59)

private def data61 : Tree :=
  (.fork 49014001 191939612680 data45 data60)

private def data62 : Tree :=
  (.fork 17986081 336897653920 data30 data61)

def fast (b : ℕ) : ℕ := data62.get b

set_option maxRecDepth 32768 in
private theorem tree_ok : data62.valid 0 100000000 = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem items_sorted :
    data62.items = sortEntries (events 100000000 PsiPowers22.shared) := by
  decide +kernel

theorem bound_eq_fast (b : ℕ) (hb : b ≤ 100000000) :
    PsiPowers22.listBound b PsiPowers22.shared = fast b := by
  have hm := (sound data62 tree_ok b).2.2
  rw [items_sorted, mass_sort] at hm
  exact (fold_eq_mass b 100000000 hb PsiPowers22.shared 0).trans (by simpa [fast] using hm.symm)

theorem bound_fast (b : ℕ) (hb : b ≤ 100000000) :
    PsiPowers22.listBound b PsiPowers22.shared ≤ fast b := (bound_eq_fast b hb).le

theorem le_fast {x : ℝ} {b : ℕ} (h : ⌊x⌋₊ ≤ b) (hb : b ≤ 100000000) :
    Chebyshev.psi x - Chebyshev.theta x ≤ (fast b : ℝ) / PsiPowers22.scale := by
  apply (PsiPowers22.le_shared h hb).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast bound_fast b hb

end PsiFastPowers22



open Finset

namespace PsiCell22

noncomputable def T (n : ℕ) : ℝ :=
  ∑ p ∈ (range n).filter Nat.Prime, Real.log p

theorem theta_eq_T (x : ℝ) : Chebyshev.theta x = T (⌊x⌋₊ + 1) := by
  rw [Chebyshev.theta_eq_sum_Icc, T]
  congr 2
  ext p
  simp

theorem T_mono : Monotone T := by
  intro a b hab
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ (Finset.range_mono hab))
  intro p hp _
  exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)

private theorem tangent {y b : ℝ} (hy : 0 < y) (hb : 0 < b) :
    Real.log y ≤ Real.log b - (b-y)/b := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hb)
  rw [Real.log_div hy.ne' hb.ne'] at h
  rw [sub_div, div_self hb.ne']
  linarith

theorem T_le_tangent (a b s v c j : ℕ) (ha : 0 < a) (hab : a ≤ b)
    (hkeep : ∀ i < b-a, Nat.Prime (a+i) → v.testBit (s+i) = true)
    (hc : c = ∑ i ∈ range (b-a), (v.testBit (s+i)).toNat)
    (hj : j = ∑ i ∈ range (b-a), i*(v.testBit (s+i)).toNat) :
    T b ≤ T a + (c:ℝ)*Real.log b - (((b:ℝ)-a)*c-j)/b := by
  let g := fun i : ℕ => ((v.testBit (s+i)).toNat : ℝ)
  have hc' : (c:ℝ) = ∑ i ∈ range (b-a), g i := by rw [hc]; simp [g]
  have hj' : (j:ℝ) = ∑ i ∈ range (b-a), (i:ℝ)*g i := by rw [hj]; simp [g]
  have hs : T b = T a + ∑ i ∈ range (b-a),
      (if Nat.Prime (a+i) then Real.log ((a+i:ℕ):ℝ) else 0) := by
    unfold T
    simp only [sum_filter]
    have H := sum_range_add (fun k : ℕ => if k.Prime then Real.log (k:ℝ) else 0) a (b-a)
    rw [Nat.add_sub_of_le hab] at H
    exact H
  let f := fun i : ℕ => Real.log (b:ℝ) - ((b:ℝ) - (a+i:ℕ))/b
  have cell : (∑ i ∈ range (b-a), if (a+i).Prime then Real.log ((a+i:ℕ):ℝ) else 0) ≤
      ∑ i ∈ range (b-a), f i * g i := by
    apply sum_le_sum
    intro i hi
    have ya : 1 ≤ a+i := by omega
    have lt := tangent (by exact_mod_cast ya : (0:ℝ) < (a+i:ℕ))
      (by exact_mod_cast (ha.trans_le hab) : (0:ℝ) < b)
    by_cases hp : Nat.Prime (a+i)
    · simpa only [ite_eq_left hp, g, hkeep i (mem_range.mp hi) hp, Bool.toNat_true, Nat.cast_one, mul_one] using lt
    · rw [ite_eq_right hp]
      exact mul_nonneg ((Real.log_nonneg (by exact_mod_cast ya)).trans lt) (Nat.cast_nonneg _)
  have eqterm (i : ℕ) : f i * g i =
      (Real.log (b:ℝ) - ((b:ℝ)-a)/b)*g i + ((i:ℝ)*g i)/b := by
    dsimp [f]; push_cast; ring
  simp_rw [eqterm] at cell
  rw [sum_add_distrib, ← mul_sum, ← sum_div, ← hc', ← hj'] at cell
  rw [hs]
  calc
    _ ≤ T a + ((Real.log (b:ℝ) - ((b:ℝ)-a)/b)*c + (j:ℝ)/b) := by gcongr
    _ = _ := by ring

theorem T_le_block (a b s v w h : ℕ) (ha : 0 < a) (hab : a ≤ b) (hw : 0 < w)
    (hh : h < 2^w-1) (hm : h*h < 2^w-1) (hlen : b-a = w*h)
    (hkeep : ∀ i < b-a, Nat.Prime (a+i) → v.testBit (s+i) = true) :
    let cm := MertensPacked.block (v >>> s) w h
    T b ≤ T a + (cm.1:ℝ)*Real.log b - (((b:ℝ)-a)*cm.1-cm.2)/b := by
  dsimp only
  apply T_le_tangent a b s v _ _ ha hab hkeep
  · rw [MertensPacked.block_shift_eq v s w h hw hh hm, hlen]
    rfl
  · rw [MertensPacked.block_shift_eq v s w h hw hh hm, hlen]
    rfl

theorem T_le_count (a b s v c : ℕ) (ha : 0 < a) (hab : a ≤ b)
    (hkeep : ∀ i < b-a, Nat.Prime (a+i) → v.testBit (s+i) = true)
    (hc : c = ∑ i ∈ range (b-a), (v.testBit (s+i)).toNat) :
    T b ≤ T a + (c:ℝ)*Real.log b := by
  let j := ∑ i ∈ range (b-a), i*(v.testBit (s+i)).toNat
  have hcut : j ≤ (b-a)*c := by
    rw [hc,Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    exact Nat.mul_le_mul_right _ (mem_range.mp hi).le
  have hr : (j:ℝ) ≤ ((b:ℝ)-a)*c := by
    have hh : (j:ℝ) ≤ ((b-a:ℕ):ℝ)*c := by exact_mod_cast hcut
    simpa only [Nat.cast_sub hab] using hh
  exact (T_le_tangent a b s v c j ha hab hkeep hc rfl).trans
    (sub_le_self _ (div_nonneg (sub_nonneg.mpr hr) (Nat.cast_nonneg _)))

theorem theta_le_T {x : ℝ} {b : ℕ} (hb : 0 < b) (h : x < (b:ℝ)) :
    Chebyshev.theta x ≤ T b := by
  rw [theta_eq_T]
  exact T_mono (Nat.succ_le_iff.mpr ((Nat.floor_lt' hb.ne').mpr h))

theorem theta_le_T_of_lt {x : ℝ} {b : ℕ} (h : x < (b:ℝ)) :
    Chebyshev.theta x ≤ T b := by
  rcases Nat.eq_zero_or_pos b with he | hb
  · subst b
    rw [Chebyshev.theta_eq_zero_of_lt_two (by simpa using (lt_trans h (by norm_num : ((0:ℕ):ℝ) < 2)))]
    simp [T]
  · exact theta_le_T hb h
end PsiCell22

namespace PsiState22

open PsiCell22

abbrev D : ℕ := 10^15
abbrev unit : ℕ := 32000000

structure St where
  a : ℕ
  s : ℕ
  u : ℕ

def step (q : St) (h c : ℕ) : St :=
  let b := q.a+h
  let u := MertensLog75.nextU q.a b q.u
  ⟨b, q.s+c*u, u⟩

def good (q : St) (h c K : ℕ) : Bool :=
  let t := step q h c
  decide (t.a ≤ 10^6 ∨ unit*t.s + D*K ≤ unit*D*q.a + (unit*D*94*q.a.sqrt)/100)

structure Valid (q : St) : Prop where
  start : 1 < q.a
  mass : T q.a ≤ (q.s:ℝ)/D
  logUpper : Real.log q.a ≤ (q.u:ℝ)/D

def Cover (q : St) : Prop :=
  ∀ x : ℝ, 10^6 ≤ x → x ≤ 10^8 → x < (q.a:ℝ) →
    Chebyshev.psi x - x ≤ (94/100:ℝ)*Real.sqrt x

private theorem nextU_ge {a b u : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hu : Real.log a ≤ (u:ℝ)/D) :
    Real.log b ≤ (MertensLog75.nextU a b u:ℝ)/D := by
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hba : (a:ℝ)≤b := by exact_mod_cast hab
  have hb := ha.trans_le hab
  let num := D*(b-a)*(a+b)
  let den := 2*a*b
  have hp : 0 < den := by dsimp [den]; positivity
  have hu' : (num:ℝ)/den ≤ ((num/den+1:ℕ):ℝ) := by
    apply (div_le_iff₀ (by exact_mod_cast hp)).mpr
    exact_mod_cast (Nat.lt_mul_of_div_lt (Nat.lt_succ_self (num/den)) hp).le
  have hstep : ((b:ℝ)-a)*((a:ℝ)+b)/(2*(a:ℝ)*b) ≤ ((num/den+1:ℕ):ℝ)/D := by
    apply (le_div_iff₀ (by norm_num [D] : (0:ℝ)<D)).mpr
    convert hu' using 1; dsimp [num,den,D]; push_cast [Nat.cast_sub hab]; ring
  have hlog := MertensLog75.log_step_upper ha' hba
  change Real.log b ≤ ((u+(num/den+1):ℕ):ℝ)/D
  rw [Nat.cast_add,add_div]
  linarith only [hu,hstep,hlog]

theorem step_of_count (q : St) (h c K : ℕ) (hv : Valid q) (hc : Cover q)
    (hg : good q h c K = true)
    (hm : T (q.a+h) ≤ T q.a + (c:ℝ)*Real.log (q.a+h:ℕ))
    (herr : ∀ x : ℝ, x ≤ 10^8 → x < (q.a+h:ℕ) →
      Chebyshev.psi x-Chebyshev.theta x ≤ (K:ℝ)/unit) :
    Valid (step q h c) ∧ Cover (step q h c) := by
  let b := q.a+h
  let t := step q h c
  have hab : q.a ≤ b := Nat.le_add_right _ _
  have hU : Real.log (b:ℝ) ≤ (t.u:ℝ)/D := nextU_ge (Nat.zero_lt_of_lt hv.start) hab hv.logUpper
  have hs : T b ≤ (t.s:ℝ)/D := by
    have hm' : T b ≤ T q.a + (c:ℝ)*Real.log b := hm
    calc
      _ ≤ _ := hm'
      _ ≤ (q.s:ℝ)/D + (c:ℝ)*((t.u:ℝ)/D) := add_le_add hv.mass (mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg _))
      _ = _ := by change _ = ((q.s+c*t.u:ℕ):ℝ)/D; push_cast; ring
  refine ⟨⟨lt_of_lt_of_le hv.start hab,hs,hU⟩,?_⟩
  intro x hx hxhi hxb
  by_cases hxa : x < (q.a:ℝ)
  · exact hc x hx hxhi hxa
  have hax : (q.a:ℝ) ≤ x := le_of_not_gt hxa
  have hxb' : x < (b:ℝ) := hxb
  have hnot : ¬ t.a ≤ 10^6 := by
    change ¬ b ≤ 10^6
    intro hbad
    have bad : (b:ℝ) ≤ 10^6 := by exact_mod_cast hbad
    linarith only [bad,hxb',hx]
  have hgood : unit*t.s + D*K ≤ unit*D*q.a + (unit*D*94*q.a.sqrt)/100 :=
    (of_decide_eq_true hg).resolve_left hnot
  have hcast : (unit:ℝ)*t.s + (D:ℝ)*K ≤ (unit:ℝ)*D*q.a + (((unit*D*94*q.a.sqrt)/100:ℕ):ℝ) := by
    exact_mod_cast hgood
  have hdiv : (((unit*D*94*q.a.sqrt)/100:ℕ):ℝ) ≤ (unit:ℝ)*D*94*q.a.sqrt/100 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<100)).mpr
    exact_mod_cast Nat.div_mul_le_self (unit*D*94*q.a.sqrt) 100
  have haRoot : ((q.a.sqrt:ℕ):ℝ) ≤ Real.sqrt x :=
    Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt hax)
  have he := herr x hxhi hxb'
  have ht := (PsiCell22.theta_le_T_of_lt hxb').trans hs
  norm_num [D,unit] at hcast hdiv he ht ⊢
  linarith only [hcast,hdiv,haRoot,he,ht,hax]

theorem step_of_bits (q : St) (h c K s v : ℕ) (hv : Valid q) (hc : Cover q)
    (hg : good q h c K = true)
    (hkeep : ∀ i < h, Nat.Prime (q.a+i) → v.testBit (s+i) = true)
    (hcount : c = ∑ i ∈ Finset.range h, (v.testBit (s+i)).toNat)
    (herr : ∀ x : ℝ, x ≤ 10^8 → x < (q.a+h:ℕ) →
      Chebyshev.psi x-Chebyshev.theta x ≤ (K:ℝ)/unit) :
    Valid (step q h c) ∧ Cover (step q h c) := by
  apply step_of_count q h c K hv hc hg _ herr
  apply T_le_count _ _ s v c (Nat.zero_lt_of_lt hv.start) (Nat.le_add_right _ _)
  · simpa using hkeep
  · simpa using hcount

end PsiState22

namespace PsiSeed22

open Finset

private def wheel : ℕ := 4014476939333036189094441199026045136645885247730

private theorem wheel_eq : wheel = ∏ p ∈ (range 128).filter Nat.Prime, p := by decide +kernel

private def keep (p : ℕ) : Bool :=
  if p < 128 then decide p.Prime else decide (p.Coprime wheel)

private theorem keep_prime (p : ℕ) (hp : p.Prime) : keep p = true := by
  by_cases h : p < 128
  · simp [keep, h, hp]
  · simp only [keep, h, ite_false, decide_eq_true_eq]
    rw [wheel_eq, Nat.coprime_prod_right_iff]
    intro q hq
    obtain ⟨hq₁,hq₂⟩ := mem_filter.mp hq
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq₂.pos
      ((mem_range.mp hq₁).trans_le (by omega)))

private def factor (p : ℕ) := if keep p then max 1 p else 1

private def mult : ℕ → ℕ → ℕ
  | 0,a => factor a
  | k+1,a => mult k a * mult k (a+2^k)

private theorem mult_spec (k a : ℕ) :
    mult k a = ∏ i ∈ range (2^k), factor (a+i) := by
  induction k generalizing a with
  | zero => simp [mult]
  | succ k ih =>
    simp only [mult,ih,pow_succ,Nat.mul_two,prod_range_add,Nat.add_assoc]

private theorem prod_bound (n k : ℕ) (h : (∏ i ∈ range n, factor i) ≤ 2^k) :
    (∑ p ∈ (range n).filter Nat.Prime, Real.log p) ≤ (k:ℝ)*Real.log 2 := by
  let P := (range n).filter Nat.Prime
  have hz : ∀ p ∈ P, (0:ℝ)<p := fun p hp => Nat.cast_pos.mpr (mem_filter.mp hp).2.pos
  have hh : (∏ p ∈ P,p) ≤ 2^k := by
    refine le_trans ?_ h
    rw [show P = (range n).filter Nat.Prime from rfl, Finset.prod_filter]
    apply Finset.prod_le_prod
    intro i hi
    by_cases hp : i.Prime
    · simp [hp,factor,keep_prime i hp]
    · simp [hp,factor]
      split <;> simp
  have hh' : (∏ p ∈ P,(p:ℝ)) ≤ 2^k := by
    have hnat := (Nat.cast_le (α := ℝ)).mpr hh
    simpa only [Nat.cast_prod, Nat.cast_pow, Nat.cast_ofNat] using hnat
  have hl := Real.log_le_log (Finset.prod_pos hz) hh'
  rw [Real.log_prod (fun p hp => (hz p hp).ne'),Real.log_pow] at hl
  exact hl

private theorem cap : mult 14 0 ≤ (2^128:ℕ)^183*2^28 := by decide +kernel

private theorem cap_spec (k n : ℕ) (h : 2^k=n) :
    mult k 0 = ∏ i ∈ range n, factor i := by simpa only [zero_add,h] using mult_spec k 0

private theorem initialBound (n k : ℕ) (hn : 2^k=n)
    (h : mult k 0 ≤ (2^128:ℕ)^183*2^28) :
    (∑ p ∈ (range n).filter Nat.Prime, Real.log p) ≤ (23452:ℝ)*Real.log 2 := by
  apply prod_bound n 23452
  rw [←cap_spec k n hn]
  calc
    _ ≤ (2^128:ℕ)^183*2^28 := h
    _ = 2^(128*183+28) := by rw [pow_add, pow_mul]
    _ = _ := congrArg (fun i : ℕ => 2^i) (by decide : 128*183+28 = 23452)

theorem initial_mass :
    (∑ p ∈ (range 16384).filter Nat.Prime, Real.log p) ≤
      (16255687688812000000:ℝ) / 10^15 := by
  have bound := initialBound 16384 14 (by decide) cap
  refine bound.trans ?_
  linarith only [Real.log_two_lt_d9]

theorem initial_log : Real.log (16384:ℝ) ≤ (9704060534000000:ℝ)/10^15 := by
  rw [show (16384:ℝ) = 2^14 by norm_num, Real.log_pow]
  linarith only [Real.log_two_lt_d9]

open PsiState22

def q0 : St := ⟨16384, 16255687688812000000, 9704060534000000⟩

private theorem validOfProduct (q : St) (k : ℕ) (hq : 1 < q.a) (hn : 2^k = q.a)
    (hc : mult k 0 ≤ (2^128:ℕ)^183*2^28)
    (hs : (23452 : ℝ) * Real.log 2 ≤ (q.s : ℝ)/D)
    (hu : Real.log q.a ≤ (q.u : ℝ)/D) : Valid q := by
  exact ⟨hq, (initialBound q.a k hn hc).trans hs, hu⟩

theorem seed : Valid q0 ∧ Cover q0 := by
  refine ⟨validOfProduct q0 14 (by decide) (by decide) cap ?_ ?_, ?_⟩
  · norm_num only [q0, D, Nat.cast_pow, Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  · simpa only [q0, D, Nat.cast_pow, Nat.cast_ofNat] using initial_log
  · intro x hx _ hy
    change x < (16384 : ℝ) at hy
    norm_num at hx
    linarith only [hx, hy]

end PsiSeed22

namespace PsiWalk22

open MertensPeriodic75 MertensPacked PsiState22

abbrev width : ℕ := 262144

-- 分三段计算二次幂，每段指数小，内核可以共享已算出的幂。
private def power (i : ℕ) : ℕ :=
  ((2^128:ℕ)^128)^(i/16384) * (2^128)^((HMod.hMod i 16384)/128) *
    2^(HMod.hMod (HMod.hMod i 16384) 128)

private theorem power_eq (i : ℕ) : power i = 2^i := by
  simp only [power, ← pow_mul, ← pow_add]
  apply congrArg (fun j : ℕ => 2^j)
  have h := Nat.div_add_mod i 16384
  have g := Nat.div_add_mod (HMod.hMod i 16384) 128
  omega

private def prep (d : ℕ) : ℕ × ℕ :=
  (d,(power (d*(2+width/d))-1)/(power d-1)*(power d-2))

private theorem prep_eq (d : ℕ) : (prep d).2 = prepMask width d := by
  simp [prep, prepMask, power_eq, pp_eq]

set_option maxRecDepth 8192 in
private def ds : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973]

private def masks := ds.map prep

private def seg (l : ℕ) :=
  let selected := masks.takeWhile (fun p => decide (p.1*p.1 ≤ l+width))
  selected.foldl (fun acc p => Nat.land acc (p.2 >>> Nat.mod l p.1)) (power width-1)

set_option maxRecDepth 8192 in
private theorem seg_prime {l i : ℕ} (hl : 16384 ≤ l) (hi : i < width)
    (hp : Nat.Prime (l+i)) : (seg l).testBit i = true := by
  have hd : ∀ d ∈ ds, 2 ≤ d ∧ d < 16384 := by
    have h : ds.all (fun n => decide (2 ≤ n ∧ n < 16384)) = true := by decide +kernel
    simpa using h
  let used := ds.takeWhile (fun d => decide (d*d ≤ l+width))
  have hsub : used ⊆ ds := List.takeWhile_subset _
  have h := fold_masks_prime_bit width l i used hi hp
    (fun d h => ⟨(hd d (hsub h)).1, by have := (hd d (hsub h)).2; omega⟩)
  simpa only [seg,masks,used,List.takeWhile_map,List.foldl_map, Function.comp_def,
    prep,prepMask,power_eq,pp_eq] using h

private def window (v s h : ℕ) : ℕ :=
  (v >>> s) &&& (power h-1)

private theorem window_bit {v s i h : ℕ} (hi : i<h) :
    (window v s h).testBit i = v.testBit (s+i) := by
  simp [window,power_eq,Nat.testBit_shiftRight,hi]

private def walk (v rows K : ℕ) : ℕ → ℕ → St → Option St
  | 0, _, q => some q
  | n+1, s, q =>
    let h := 16*rows
    let c := (block (window v s h) 16 rows).1
    if good q h c K then walk v rows K n (s+h) (step q h c) else none

def Inv (q : St) : Prop := 16384 ≤ q.a ∧ Valid q ∧ Cover q

private theorem walk_sound {l rows K top : ℕ} (hl : 16384 ≤ l) (hc : rows < 2^16-1)
    (hm : rows*rows < 2^16-1) (n s : ℕ) (q t : St) (he : q.a=l+s)
    (hq : Inv q) (hw : s+16*rows*n ≤ width) (hb : q.a+16*rows*n ≤ top)
    (herr : ∀ x : ℝ, x ≤ 10^8 → x < (top:ℝ) →
      Chebyshev.psi x - Chebyshev.theta x ≤ (K:ℝ)/PsiState22.unit)
    (hr : walk (seg l) rows K n s q = some t) : Inv t := by
  induction n generalizing s q with
  | zero =>
    simp [walk] at hr
    exact hr ▸ hq
  | succ n ih =>
    let h := 16*rows
    let v := window (seg l) s h
    let z := block v 16 rows
    change (if good q h z.1 K then _ else none) = some t at hr
    split at hr
    next hg =>
      have hkeep (i : ℕ) (hi : i<h) (hp : Nat.Prime (q.a+i)) :
          v.testBit (0+i) = true := by
        rw [zero_add, show v = window (seg l) s h from rfl, window_bit hi]
        simp only [Nat.mul_succ] at hw
        apply seg_prime hl (by dsimp [h] at hi; omega)
        rwa [←Nat.add_assoc, ←he]
      have hz := block_eq v 16 rows (by decide) hc hm
      have hvc := step_of_bits q h z.1 K 0 v hq.2.1 hq.2.2 hg hkeep
        (by simpa [z,h,bit] using congrArg Prod.fst hz)
        (by
          intro x hx hxb
          apply herr x hx
          have e : q.a+h ≤ top := by dsimp [h]; rw [Nat.mul_succ] at hb; omega
          exact hxb.trans_le (by exact_mod_cast e))
      apply ih (s+h) (step q h z.1) (by simp [step,he,Nat.add_assoc])
        ⟨by simpa [step] using (hq.1.trans (Nat.le_add_right q.a h)), hvc⟩ _ _ hr
      · dsimp [h]; rw [Nat.mul_succ] at hw; omega
      · change q.a+h+16*rows*n ≤ top
        dsimp [h]; rw [Nat.mul_succ] at hb; omega
    next => contradiction

end PsiWalk22

namespace PsiWalk22

open PsiState22

private def groupedTile (top K rows cells : ℕ) (q : St) : Option St :=
  let len := 16*rows*cells
  if rows < 2^16-1 ∧ rows*rows < 2^16-1 ∧ len ≤ width ∧ q.a+len ≤ top then
    walk (seg q.a) rows K cells 0 q
  else none

private theorem groupedTile_sound {top K rows cells : ℕ} {q t : St} (hq : Inv q)
    (herr : ∀ x : ℝ, x ≤ 10^8 → x < (top:ℝ) →
      Chebyshev.psi x - Chebyshev.theta x ≤ (K:ℝ)/PsiState22.unit)
    (hr : groupedTile top K rows cells q = some t) : Inv t := by
  simp only [groupedTile] at hr
  split at hr
  next hg =>
    exact walk_sound (top := top) hq.1 hg.1 hg.2.1 cells 0 q t (by simp) hq
      (by simpa using hg.2.2.1) hg.2.2.2 herr hr
  next => cases hr

private def group (top K : ℕ) : List (ℕ × ℕ) → St → Option St
  | [], q => some q
  | (rows,cells)::xs, q => (groupedTile top K rows cells q).bind (group top K xs)

private theorem group_sound {top K : ℕ} (xs : List (ℕ × ℕ)) (q t : St) (hq : Inv q)
    (herr : ∀ x : ℝ, x ≤ 10^8 → x < (top:ℝ) →
      Chebyshev.psi x - Chebyshev.theta x ≤ (K:ℝ)/PsiState22.unit)
    (hr : group top K xs q = some t) : Inv t := by
  induction xs generalizing q with
  | nil =>
    simp [group] at hr
    exact hr ▸ hq
  | cons x xs ih =>
    obtain ⟨rows,cells⟩ := x
    simp only [group] at hr
    cases hs : groupedTile top K rows cells q with
    | none => simp [hs] at hr
    | some z =>
      exact ih z (groupedTile_sound hq herr hs) (by simpa [hs] using hr)

-- 每组只计算一次素数幂贡献的上界；组内各块单独检查没有越过该组的右端点。
def superBatch : List (ℕ × ℕ × List (ℕ × ℕ)) → St → Option St
  | [], q => some q
  | (top,K,xs)::gs, q =>
    if PsiFastPowers22.fast (min 100000000 top) ≤ K then
      (group top K xs q).bind (superBatch gs)
    else none

theorem superBatch_sound (q : St) (plan : List (ℕ × ℕ × List (ℕ × ℕ))) (t : St)
    (ha : 16384 ≤ q.a) (hv : Valid q) (hc : Cover q)
    (hr : superBatch plan q = some t) : Inv t := by
  induction plan generalizing q with
  | nil =>
    simp [superBatch] at hr
    exact hr ▸ ⟨ha,hv,hc⟩
  | cons x gs ih =>
    obtain ⟨top,K,xs⟩ := x
    simp only [superBatch] at hr
    split at hr
    next hg =>
      have herr (x : ℝ) (hx : x ≤ 10^8) (hxt : x < (top:ℝ)) :
          Chebyshev.psi x - Chebyshev.theta x ≤ (K:ℝ)/PsiState22.unit := by
        have hs : ⌊x⌋₊ ≤ min 100000000 top := by
          apply le_min
          · apply Nat.floor_le_of_le
            norm_num at hx ⊢
            exact hx
          · exact Nat.floor_le_of_le hxt.le
        have hh := PsiFastPowers22.le_fast hs (min_le_left _ _)
        exact hh.trans (div_le_div_of_nonneg_right (by exact_mod_cast hg) (Nat.cast_nonneg _))
      cases hs : group top K xs q with
      | none => simp [hs] at hr
      | some z =>
        obtain ⟨hza,hzv,hzc⟩ := group_sound xs q z ⟨ha,hv,hc⟩ herr hs
        exact ih z hza hzv hzc (by simpa [hs] using hr)
    next => cases hr

end PsiWalk22

namespace PsiWalk22

open PsiState22

deriving instance DecidableEq for St

set_option maxRecDepth 24576 in
private theorem cert0 : superBatch [(1262080,40298238424,[(8,1920)])] ⟨16384,16255687688812000000,9704060534000000⟩ = some ⟨262144,261466967279724340829,12476654322604517⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert1 : superBatch [(1262080,40298238424,[(32,512)])] ⟨262144,261466967279724340829,12476654322604517⟩ = some ⟨524288,523695989867085295983,13169801741583188⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert2 : superBatch [(1262080,40298238424,[(64,256)])] ⟨524288,523695989867085295983,13169801741583188⟩ = some ⟨786432,785475627501479512607,13575267026297740⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert3 : superBatch [(1262080,40298238424,[(64,208)])] ⟨786432,785475627501479512607,13575267026297740⟩ = some ⟨999424,998014583681808166365,13814939933366253⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert4 : superBatch [(1262080,40298238424,[(36,1)])] ⟨999424,998014583681808166365,13814939933366253⟩ = some ⟨1000000,998539573293583461045,13815516099349860⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert5 : superBatch [(1262080,40298238424,[(14,1170)])] ⟨1000000,998539573293583461045,13815516099349860⟩ = some ⟨1262080,1260913542491305390693,14048277254458736⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert6 : superBatch [(1524160,43867950624,[(20,819)])] ⟨1262080,1260913542491305390693,14048277254458736⟩ = some ⟨1524160,1523314608378671219506,14236959541221460⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert7 : superBatch [(2047808,49679996604,[(24,682)])] ⟨1524160,1523314608378671219506,14236959541221460⟩ = some ⟨1786048,1784167092940238265709,14395521461821978⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert8 : superBatch [(2047808,49679996604,[(40,409)])] ⟨1786048,1784167092940238265709,14395521461821978⟩ = some ⟨2047808,2046671847726882454886,14532286059372256⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert9 : superBatch [(2309952,53287831944,[(32,512)])] ⟨2047808,2046671847726882454886,14532286059372256⟩ = some ⟨2309952,2308762299938410992379,14652742852802364⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert10 : superBatch [(2833728,59253756780,[(48,341)])] ⟨2309952,2308762299938410992379,14652742852802364⟩ = some ⟨2571840,2569675249954019367003,14760137705528224⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert11 : superBatch [(2833728,59253756780,[(48,341)])] ⟨2571840,2569675249954019367003,14760137705528224⟩ = some ⟨2833728,2832410843493371615521,14857109270041537⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert12 : superBatch [(3620032,66417441360,[(32,512)])] ⟨2833728,2832410843493371615521,14857109270041537⟩ = some ⟨3095872,3093927992315452758024,14945585722441264⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert13 : superBatch [(3620032,66417441360,[(28,585)])] ⟨3095872,3093927992315452758024,14945585722441264⟩ = some ⟨3357952,3356285454109414080609,15026847375830204⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert14 : superBatch [(3620032,66417441360,[(20,819)])] ⟨3357952,3356285454109414080609,15026847375830204⟩ = some ⟨3620032,3617736991361500271233,15101998977183406⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert15 : superBatch [(4143680,70712879516,[(72,227)])] ⟨3620032,3617736991361500271233,15101998977183406⟩ = some ⟨3881536,3879401729625700420121,15171747064290209⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert16 : superBatch [(4143680,70712879516,[(64,256)])] ⟨3881536,3879401729625700420121,15171747064290209⟩ = some ⟨4143680,4141198398851012634587,15237100395313800⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert17 : superBatch [(4927424,76704450828,[(80,204)])] ⟨4143680,4141198398851012634587,15237100395313800⟩ = some ⟨4404800,4401578950603804452514,15298210969736606⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert18 : superBatch [(4927424,76704450828,[(80,204)])] ⟨4404800,4401578950603804452514,15298210969736606⟩ = some ⟨4665920,4663154215019811604488,15355801143241870⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert19 : superBatch [(4927424,76704450828,[(72,227)])] ⟨4665920,4663154215019811604488,15355801143241870⟩ = some ⟨4927424,4925518596671081295669,15410332451904049⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert20 : superBatch [(5450816,80585386480,[(40,409)])] ⟨4927424,4925518596671081295669,15410332451904049⟩ = some ⟨5189184,5186980663043749775293,15462092575142594⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert21 : superBatch [(5450816,80585386480,[(56,292)])] ⟨5189184,5186980663043749775293,15462092575142594⟩ = some ⟨5450816,5449236400283579016793,15511281438230621⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert22 : superBatch [(5974080,85217694564,[(56,292)])] ⟨5450816,5449236400283579016793,15511281438230621⟩ = some ⟨5712448,5709572036870291082482,15558163769528395⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert23 : superBatch [(5974080,85217694564,[(112,146)])] ⟨5712448,5709572036870291082482,15558163769528395⟩ = some ⟨5974080,5971331070837685620173,15602946227963604⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert24 : superBatch [(6496832,87823931044,[(112,146)])] ⟨5974080,5971331070837685620173,15602946227963604⟩ = some ⟨6235712,6232559805994413900730,15645808884190963⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert25 : superBatch [(6496832,87823931044,[(96,170)])] ⟨6235712,6232559805994413900730,15645808884190963⟩ = some ⟨6496832,6493140833450748772826,15686830791386924⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert26 : superBatch [(7282752,93208997856,[(128,128)])] ⟨6496832,6493140833450748772826,15686830791386924⟩ = some ⟨6758976,6756137025143607411066,15726387517831934⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert27 : superBatch [(7282752,93208997856,[(88,186)])] ⟨6758976,6756137025143607411066,15726387517831934⟩ = some ⟨7020864,7018711179723255752399,15764402406193445⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert28 : superBatch [(7282752,93208997856,[(48,341)])] ⟨7020864,7018711179723255752399,15764402406193445⟩ = some ⟨7282752,7280611764322308988623,15801024931630908⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert29 : superBatch [(8067136,98753488708,[(80,204)])] ⟨7282752,7280611764322308988623,15801024931630908⟩ = some ⟨7543872,7540957713812934840144,15836251697112844⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert30 : superBatch [(8067136,98753488708,[(112,146)])] ⟨7543872,7540957713812934840144,15836251697112844⟩ = some ⟨7805504,7802318093083899755687,15870345245235458⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert31 : superBatch [(8067136,98753488708,[(112,146)])] ⟨7805504,7802318093083899755687,15870345245235458⟩ = some ⟨8067136,8064262964006194926569,15903314644262415⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert32 : superBatch [(9114048,103891794832,[(128,128)])] ⟨8067136,8064262964006194926569,15903314644262415⟩ = some ⟨8329280,8326171295048502979807,15935293137844251⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert33 : superBatch [(9114048,103891794832,[(128,128)])] ⟨8329280,8326171295048502979807,15935293137844251⟩ = some ⟨8591424,8588661448441375932872,15966280616690975⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert34 : superBatch [(9114048,103891794832,[(72,227)])] ⟨8591424,8588661448441375932872,15966280616690975⟩ = some ⟨8852928,8850516461091130659590,15996264372124666⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert35 : superBatch [(9114048,103891794832,[(96,170)])] ⟨8852928,8850516461091130659590,15996264372124666⟩ = some ⟨9114048,9110662279803628073379,16025333079957517⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert36 : superBatch [(10161088,109009999664,[(112,146)])] ⟨9114048,9110662279803628073379,16025333079957517⟩ = some ⟨9375680,9373119021485845301015,16053635223243675⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert37 : superBatch [(10161088,109009999664,[(128,128)])] ⟨9375680,9373119021485845301015,16053635223243675⟩ = some ⟨9637824,9634796480025587339438,16081211477899102⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert38 : superBatch [(10161088,109009999664,[(128,128)])] ⟨9637824,9634796480025587339438,16081211477899102⟩ = some ⟨9899968,9896416927260074739650,16108047645906503⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert39 : superBatch [(10161088,109009999664,[(192,85)])] ⟨9899968,9896416927260074739650,16108047645906503⟩ = some ⟨10161088,10157163033734848457942,16134081644532716⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert40 : superBatch [(10946752,112637936296,[(224,73)])] ⟨10161088,10157163033734848457942,16134081644532716⟩ = some ⟨10422720,10418454910898344317148,16159504160745027⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert41 : superBatch [(10946752,112637936296,[(176,93)])] ⟨10422720,10418454910898344317148,16159504160745027⟩ = some ⟨10684608,10681300128690901335953,16184320323463977⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert42 : superBatch [(10946752,112637936296,[(128,128)])] ⟨10684608,10681300128690901335953,16184320323463977⟩ = some ⟨10946752,10943652615144671491547,16208558913712343⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert43 : superBatch [(11992000,117932893868,[(128,128)])] ⟨10946752,10943652615144671491547,16208558913712343⟩ = some ⟨11208896,11205938879153025084782,16232223871327385⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert44 : superBatch [(11992000,117932893868,[(144,113)])] ⟨11208896,11205938879153025084782,16232223871327385⟩ = some ⟨11469248,11465580913896802551063,16255185489403552⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert45 : superBatch [(11992000,117932893868,[(96,170)])] ⟨11469248,11465580913896802551063,16255185489403552⟩ = some ⟨11730368,11727162998650927899049,16277697157536289⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert46 : superBatch [(11992000,117932893868,[(112,146)])] ⟨11730368,11727162998650927899049,16277697157536289⟩ = some ⟨11992000,11989380935425444948453,16299755883698297⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert47 : superBatch [(12254144,119544462968,[(128,128)])] ⟨11992000,11989380935425444948453,16299755883698297⟩ = some ⟨12254144,12250645672932526510083,16321380288500251⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert48 : superBatch [(13038784,123648592276,[(80,204)])] ⟨12254144,12250645672932526510083,16321380288500251⟩ = some ⟨12515264,12512316403563260923549,16342465142386216⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert49 : superBatch [(13038784,123648592276,[(88,186)])] ⟨12515264,12512316403563260923549,16342465142386216⟩ = some ⟨12777152,12775222451517431649979,16363174698996203⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert50 : superBatch [(13038784,123648592276,[(56,292)])] ⟨12777152,12775222451517431649979,16363174698996203⟩ = some ⟨13038784,13035804617552358071325,16383444423714474⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert51 : superBatch [(14603968,131014676072,[(144,113)])] ⟨13038784,13035804617552358071325,16383444423714474⟩ = some ⟨13299136,13295018236532338972845,16403215193910386⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert52 : superBatch [(14603968,131014676072,[(176,93)])] ⟨13299136,13295018236532338972845,16403215193910386⟩ = some ⟨13561024,13556084671998757685096,16422715919227035⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert53 : superBatch [(14603968,131014676072,[(192,85)])] ⟨13561024,13556084671998757685096,16422715919227035⟩ = some ⟨13822144,13818148358260453826354,16441788067290748⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert54 : superBatch [(14603968,131014676072,[(144,113)])] ⟨13822144,13818148358260453826354,16441788067290748⟩ = some ⟨14082496,14078126788266090063486,16460448731332979⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert55 : superBatch [(14603968,131014676072,[(192,85)])] ⟨14082496,14078126788266090063486,16460448731332979⟩ = some ⟨14343616,14339386852256542764628,16478821088899126⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert56 : superBatch [(14603968,131014676072,[(144,113)])] ⟨14343616,14339386852256542764628,16478821088899126⟩ = some ⟨14603968,14600588258815765455011,16496809396416406⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert57 : superBatch [(15126976,133396332600,[(160,102)])] ⟨14603968,14600588258815765455011,16496809396416406⟩ = some ⟨14865088,14861660684224386045251,16514531500273856⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert58 : superBatch [(15126976,133396332600,[(176,93)])] ⟨14865088,14861660684224386045251,16514531500273856⟩ = some ⟨15126976,15122350389014244597674,16531995764009572⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert59 : superBatch [(15388608,134455462744,[(224,73)])] ⟨15126976,15122350389014244597674,16531995764009572⟩ = some ⟨15388608,15383594253692540572323,16549143619572588⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert60 : superBatch [(16169408,138086171968,[(224,73)])] ⟨15388608,15383594253692540572323,16549143619572588⟩ = some ⟨15650240,15645521005056572351506,16566002376637321⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert61 : superBatch [(16169408,138086171968,[(208,78)])] ⟨15650240,15645521005056572351506,16566002376637321⟩ = some ⟨15909824,15905655607015644848564,16582452904490981⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert62 : superBatch [(16169408,138086171968,[(208,78)])] ⟨15909824,15905655607015644848564,16582452904490981⟩ = some ⟨16169408,16164221057644626671520,16598637186454438⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert63 : superBatch [(16691648,139683184960,[(240,68)])] ⟨16169408,16164221057644626671520,16598637186454438⟩ = some ⟨16430528,16425346043640938104036,16614657192560681⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert64 : superBatch [(16691648,139683184960,[(255,64)])] ⟨16430528,16425346043640938104036,16614657192560681⟩ = some ⟨16691648,16686638208528276092894,16630424599412072⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert65 : superBatch [(17214400,142017707424,[(224,73)])] ⟨16691648,16686638208528276092894,16630424599412072⟩ = some ⟨16953280,16948825082705089965347,16645977450399379⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert66 : superBatch [(17214400,142017707424,[(160,102)])] ⟨16953280,16948825082705089965347,16645977450399379⟩ = some ⟨17214400,17209155047869720210227,16661262367883915⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert67 : superBatch [(17997760,144958041240,[(160,102)])] ⟨17214400,17209155047869720210227,16661262367883915⟩ = some ⟨17475520,17472039790444381536420,16676317169553693⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert68 : superBatch [(17997760,144958041240,[(96,170)])] ⟨17475520,17472039790444381536420,16676317169553693⟩ = some ⟨17736640,17733541107703628882074,16691148681562266⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert69 : superBatch [(17997760,144958041240,[(96,170)])] ⟨17736640,17733541107703628882074,16691148681562266⟩ = some ⟨17997760,17995508052986590564672,16705763430825980⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert70 : superBatch [(18520512,147546949020,[(96,170)])] ⟨17997760,17995508052986590564672,16705763430825980⟩ = some ⟨18258880,18255178882973780754573,16720167662167010⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert71 : superBatch [(18520512,147546949020,[(112,146)])] ⟨18258880,18255178882973780754573,16720167662167010⟩ = some ⟨18520512,18516041342075603317991,16734394999782265⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert72 : superBatch [(19042752,149156438676,[(160,102)])] ⟨18520512,18516041342075603317991,16734394999782265⟩ = some ⟨18781632,18778095647416311389620,16748395496164961⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert73 : superBatch [(19042752,149156438676,[(160,102)])] ⟨18781632,18778095647416311389620,16748395496164961⟩ = some ⟨19042752,19038859784341556379173,16762202681978027⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert74 : superBatch [(20346816,153764486580,[(192,85)])] ⟨19042752,19038859784341556379173,16762202681978027⟩ = some ⟨19303872,19299351221193713533419,16775821822853224⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert75 : superBatch [(20346816,153764486580,[(144,113)])] ⟨19303872,19299351221193713533419,16775821822853224⟩ = some ⟨19564224,19559413822128663506891,16789218717546896⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert76 : superBatch [(20346816,153764486580,[(208,78)])] ⟨19564224,19559413822128663506891,16789218717546896⟩ = some ⟨19823808,19819599577642755595700,16802399765006656⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert77 : superBatch [(20346816,153764486580,[(176,93)])] ⟨19823808,19819599577642755595700,16802399765006656⟩ = some ⟨20085696,20082157028052084681538,16815524045377171⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert78 : superBatch [(20346816,153764486580,[(160,102)])] ⟨20085696,20082157028052084681538,16815524045377171⟩ = some ⟨20346816,20342125084725898427443,16828440563205676⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert79 : superBatch [(21647808,158913883072,[(208,78)])] ⟨20346816,20342125084725898427443,16828440563205676⟩ = some ⟨20606400,20601298016979006422092,16841117832687101⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert80 : superBatch [(21647808,158913883072,[(192,85)])] ⟨20606400,20601298016979006422092,16841117832687101⟩ = some ⟨20867520,20862956353379152651012,16853710008747410⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert81 : superBatch [(21647808,158913883072,[(208,78)])] ⟨20867520,20862956353379152651012,16853710008747410⟩ = some ⟨21127104,21122448366570521934039,16866072891545598⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert82 : superBatch [(21647808,158913883072,[(240,68)])] ⟨21127104,21122448366570521934039,16866072891545598⟩ = some ⟨21388224,21383227143879887788183,16878356615889749⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert83 : superBatch [(21647808,158913883072,[(208,78)])] ⟨21388224,21383227143879887788183,16878356615889749⟩ = some ⟨21647808,21642758338297147394115,16890420327953223⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert84 : superBatch [(22169024,160538621984,[(208,78)])] ⟨21647808,21642758338297147394115,16890420327953223⟩ = some ⟨21907392,21903166613857265899020,16902340239907323⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert85 : superBatch [(22169024,160538621984,[(112,146)])] ⟨21907392,21903166613857265899020,16902340239907323⟩ = some ⟨22169024,22164771826089147892676,16914212125007356⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert86 : superBatch [(24255936,166968955980,[(208,78)])] ⟨22169024,22164771826089147892676,16914212125007356⟩ = some ⟨22428608,22422482312414436717344,16925853412711488⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert87 : superBatch [(24255936,166968955980,[(255,64)])] ⟨22428608,22422482312414436717344,16925853412711488⟩ = some ⟨22689728,22684060852677347614212,16937428436969849⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert88 : superBatch [(24255936,166968955980,[(255,64)])] ⟨22689728,22684060852677347614212,16937428436969849⟩ = some ⟨22950848,22945647611911988690961,16948871011685704⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert89 : superBatch [(24255936,166968955980,[(224,73)])] ⟨22950848,22945647611911988690961,16948871011685704⟩ = some ⟨23212480,23206918130016688388116,16960206191090017⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert90 : superBatch [(24255936,166968955980,[(208,78)])] ⟨23212480,23206918130016688388116,16960206191090017⟩ = some ⟨23472064,23467360788584217307153,16971327074103963⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert91 : superBatch [(24255936,166968955980,[(224,73)])] ⟨23472064,23467360788584217307153,16971327074103963⟩ = some ⟨23733696,23728041865494237320612,16982411936628602⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert92 : superBatch [(24255936,166968955980,[(255,64)])] ⟨23733696,23728041865494237320612,16982411936628602⟩ = some ⟨23994816,23989198152308233674065,16993353933166580⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert93 : superBatch [(24255936,166968955980,[(255,64)])] ⟨23994816,23989198152308233674065,16993353933166580⟩ = some ⟨24255936,24250895740389340546597,17004177497135676⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert94 : superBatch [(24515520,168330991800,[(208,78)])] ⟨24255936,24250895740389340546597,17004177497135676⟩ = some ⟨24515520,24510767893570481553533,17014822512616103⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert95 : superBatch [(24777408,169420620456,[(176,93)])] ⟨24515520,24510767893570481553533,17014822512616103⟩ = some ⟨24777408,24773730209566128702999,17025448396503595⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert96 : superBatch [(25821120,173289772592,[(176,93)])] ⟨24777408,24773730209566128702999,17025448396503595⟩ = some ⟨25039296,25034028610668627707020,17035962557101006⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert97 : superBatch [(25821120,173289772592,[(208,78)])] ⟨25039296,25034028610668627707020,17035962557101006⟩ = some ⟨25298880,25292083054371315835858,17046276252289290⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert98 : superBatch [(25821120,173289772592,[(255,64)])] ⟨25298880,25292083054371315835858,17046276252289290⟩ = some ⟨25560000,25553431375209140167191,17056544755863835⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert99 : superBatch [(25821120,173289772592,[(255,64)])] ⟨25560000,25553431375209140167191,17056544755863835⟩ = some ⟨25821120,25815038809773799509734,17066708888101946⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert100 : superBatch [(27127232,176849087572,[(255,64)])] ⟨25821120,25815038809773799509734,17066708888101946⟩ = some ⟨26082240,26075998591624151357288,17076770749379447⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert101 : superBatch [(27127232,176849087572,[(255,64)])] ⟨26082240,26075998591624151357288,17076770749379447⟩ = some ⟨26343360,26336701471692023931348,17086732377301078⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert102 : superBatch [(27127232,176849087572,[(255,64)])] ⟨26343360,26336701471692023931348,17086732377301078⟩ = some ⟨26604480,26599230651643691961035,17096595749177130⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert103 : superBatch [(27127232,176849087572,[(255,64)])] ⟨26604480,26599230651643691961035,17096595749177130⟩ = some ⟨26865600,26859499308601463820816,17106362784379093⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert104 : superBatch [(27127232,176849087572,[(224,73)])] ⟨26865600,26859499308601463820816,17106362784379093⟩ = some ⟨27127232,27122294297925112752041,17116054220774160⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert105 : superBatch [(27910080,179319467044,[(208,78)])] ⟨27127232,27122294297925112752041,17116054220774160⟩ = some ⟨27386816,27380716802590774431567,17125577856320644⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert106 : superBatch [(27910080,179319467044,[(224,73)])] ⟨27386816,27380716802590774431567,17125577856320644⟩ = some ⟨27648448,27643342999542370259635,17135085722829231⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert107 : superBatch [(27910080,179319467044,[(224,73)])] ⟨27648448,27643342999542370259635,17135085722829231⟩ = some ⟨27910080,27904691781690683225085,17144504040561593⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert108 : superBatch [(29215168,182776196120,[(224,73)])] ⟨27910080,27904691781690683225085,17144504040561593⟩ = some ⟨28171712,28166509151996434893830,17153834480601307⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert109 : superBatch [(29215168,182776196120,[(208,78)])] ⟨28171712,28166509151996434893830,17153834480601307⟩ = some ⟨28431296,28426031167103271463744,17163006636980825⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert110 : superBatch [(29215168,182776196120,[(224,73)])] ⟨28431296,28426031167103271463744,17163006636980825⟩ = some ⟨28692928,28688421579296139745478,17172166807983561⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert111 : superBatch [(29215168,182776196120,[(240,68)])] ⟨28692928,28688421579296139745478,17172166807983561⟩ = some ⟨28954048,28948546753221421159318,17181226148291368⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert112 : superBatch [(29215168,182776196120,[(255,64)])] ⟨28954048,28948546753221421159318,17181226148291368⟩ = some ⟨29215168,29209014707231772881163,17190204153248854⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert113 : superBatch [(30782400,188658943196,[(255,64)])] ⟨29215168,29209014707231772881163,17190204153248854⟩ = some ⟨29476288,29469497564226206219973,17199102270334937⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert114 : superBatch [(30782400,188658943196,[(255,64)])] ⟨29476288,29469497564226206219973,17199102270334937⟩ = some ⟨29737408,29732144960532218733663,17207921908732419⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert115 : superBatch [(30782400,188658943196,[(255,64)])] ⟨29737408,29732144960532218733663,17207921908732419⟩ = some ⟨29998528,29993687407177373168763,17216664440663890⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert116 : superBatch [(30782400,188658943196,[(160,102)])] ⟨29998528,29993687407177373168763,17216664440663890⟩ = some ⟨30259648,30256015520170128668633,17225331202657063⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert117 : superBatch [(30782400,188658943196,[(112,146)])] ⟨30259648,30256015520170128668633,17225331202657063⟩ = some ⟨30521280,30517148244708479192829,17233940272136226⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert118 : superBatch [(30782400,188658943196,[(80,204)])] ⟨30521280,30517148244708479192829,17233940272136226⟩ = some ⟨30782400,30779548302137864908746,17242459224970897⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert119 : superBatch [(31044032,189488641352,[(56,292)])] ⟨30782400,30779548302137864908746,17242459224970897⟩ = some ⟨31044032,31041008300658479263831,17250922710678023⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert120 : superBatch [(32088256,192715245292,[(144,113)])] ⟨31044032,31041008300658479263831,17250922710678023⟩ = some ⟨31304384,31300077320429678307007,17259274278535154⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert121 : superBatch [(32088256,192715245292,[(192,85)])] ⟨31304384,31300077320429678307007,17259274278535154⟩ = some ⟨31565504,31560203462438469564329,17267581005656812⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert122 : superBatch [(32088256,192715245292,[(240,68)])] ⟨31565504,31560203462438469564329,17267581005656812⟩ = some ⟨31826624,31821369827898206763780,17275819299139501⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert123 : superBatch [(32088256,192715245292,[(224,73)])] ⟨31826624,31821369827898206763780,17275819299139501⟩ = some ⟨32088256,32083074929714622271323,17284006233446227⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert124 : superBatch [(32870848,194656059692,[(208,78)])] ⟨32088256,32083074929714622271323,17284006233446227⟩ = some ⟨32347840,32342845768029027626705,17292063375975713⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert125 : superBatch [(32870848,194656059692,[(176,93)])] ⟨32347840,32342845768029027626705,17292063375975713⟩ = some ⟨32609728,32605643394594345524516,17300126775741231⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert126 : superBatch [(32870848,194656059692,[(192,85)])] ⟨32609728,32605643394594345524516,17300126775741231⟩ = some ⟨32870848,32865811421852990723794,17308102312930125⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert127 : superBatch [(33654464,196897700324,[(192,85)])] ⟨32870848,32865811421852990723794,17308102312930125⟩ = some ⟨33131968,33127535807982591998627,17316014743899610⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert128 : superBatch [(33654464,196897700324,[(144,113)])] ⟨33131968,33127535807982591998627,17316014743899610⟩ = some ⟨33392320,33389032837471676334546,17323842060426619⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert129 : superBatch [(33654464,196897700324,[(128,128)])] ⟨33392320,33389032837471676334546,17323842060426619⟩ = some ⟨33654464,33650301136262364094256,17331661834033690⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert130 : superBatch [(34178240,198565414412,[(112,146)])] ⟨33654464,33650301136262364094256,17331661834033690⟩ = some ⟨33916096,33913004257783316377170,17339405836972857⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert131 : superBatch [(34178240,198565414412,[(128,128)])] ⟨33916096,33913004257783316377170,17339405836972857⟩ = some ⟨34178240,34172511945005833809919,17347105311278378⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert132 : superBatch [(37311680,206829818016,[(255,64)])] ⟨34178240,34172511945005833809919,17347105311278378⟩ = some ⟨34439360,34431509984761606231838,17354716223379204⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert133 : superBatch [(37311680,206829818016,[(255,64)])] ⟨34439360,34431509984761606231838,17354716223379204⟩ = some ⟨34700480,34692131062037844783477,17362269646763048⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert134 : superBatch [(37311680,206829818016,[(255,64)])] ⟨34700480,34692131062037844783477,17362269646763048⟩ = some ⟨34961600,34954029102474821723283,17369766443400522⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert135 : superBatch [(37311680,206829818016,[(255,64)])] ⟨34961600,34954029102474821723283,17369766443400522⟩ = some ⟨35222720,35214163416738351355372,17377207456020166⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert136 : superBatch [(37311680,206829818016,[(255,64)])] ⟨35222720,35214163416738351355372,17377207456020166⟩ = some ⟨35483840,35475312234012302253636,17384593508676941⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert137 : superBatch [(37311680,206829818016,[(255,64)])] ⟨35483840,35475312234012302253636,17384593508676941⟩ = some ⟨35744960,35736954284822004461365,17391925407299916⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert138 : superBatch [(37311680,206829818016,[(255,64)])] ⟨35744960,35736954284822004461365,17391925407299916⟩ = some ⟨36006080,35997488597640400154445,17399203940219957⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert139 : superBatch [(37311680,206829818016,[(255,64)])] ⟨36006080,35997488597640400154445,17399203940219957⟩ = some ⟨36267200,36258966846764456313331,17406429878678421⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert140 : superBatch [(37311680,206829818016,[(255,64)])] ⟨36267200,36258966846764456313331,17406429878678421⟩ = some ⟨36528320,36520379028668427437075,17413603977317570⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert141 : superBatch [(37311680,206829818016,[(255,64)])] ⟨36528320,36520379028668427437075,17413603977317570⟩ = some ⟨36789440,36781097490399463382837,17420726974653510⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert142 : superBatch [(37311680,206829818016,[(255,64)])] ⟨36789440,36781097490399463382837,17420726974653510⟩ = some ⟨37050560,37041347380744891345644,17427799593532415⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert143 : superBatch [(37311680,206829818016,[(255,64)])] ⟨37050560,37041347380744891345644,17427799593532415⟩ = some ⟨37311680,37302660791342602530067,17434822541570743⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert144 : superBatch [(40184768,215274440100,[(255,64)])] ⟨37311680,37302660791342602530067,17434822541570743⟩ = some ⟨37572800,37564480472679480010813,17441796511580074⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert145 : superBatch [(40184768,215274440100,[(255,64)])] ⟨37572800,37564480472679480010813,17441796511580074⟩ = some ⟨37833920,37825165847442112220511,17448722181977260⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert146 : superBatch [(40184768,215274440100,[(255,64)])] ⟨37833920,37825165847442112220511,17448722181977260⟩ = some ⟨38095040,38086041736075459259927,17455600217180466⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert147 : superBatch [(40184768,215274440100,[(255,64)])] ⟨38095040,38086041736075459259927,17455600217180466⟩ = some ⟨38356160,38348975313607185875947,17462431267991668⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert148 : superBatch [(40184768,215274440100,[(255,64)])] ⟨38356160,38348975313607185875947,17462431267991668⟩ = some ⟨38617280,38609356593124271755713,17469215971966193⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert149 : superBatch [(40184768,215274440100,[(255,64)])] ⟨38617280,38609356593124271755713,17469215971966193⟩ = some ⟨38878400,38872337451490237882254,17475954953769799⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert150 : superBatch [(40184768,215274440100,[(255,64)])] ⟨38878400,38872337451490237882254,17475954953769799⟩ = some ⟨39139520,39133234386879126398724,17482648825523801⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert151 : superBatch [(40184768,215274440100,[(224,73)])] ⟨39139520,39133234386879126398724,17482648825523801⟩ = some ⟨39401152,39396171819726334359969,17489311181764368⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert152 : superBatch [(40184768,215274440100,[(144,113)])] ⟨39401152,39396171819726334359969,17489311181764368⟩ = some ⟨39661504,39657984116798664873120,17495897172025526⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert153 : superBatch [(40184768,215274440100,[(128,128)])] ⟨39661504,39657984116798664873120,17495897172025526⟩ = some ⟨39923648,39919492424650488081367,17502484957349639⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert154 : superBatch [(40184768,215274440100,[(192,85)])] ⟨39923648,39919492424650488081367,17502484957349639⟩ = some ⟨40184768,40179803615714502305290,17509004145671953⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert155 : superBatch [(40445120,216178998240,[(144,113)])] ⟨40184768,40179803615714502305290,17509004145671953⟩ = some ⟨40445120,40440823883005243936141,17515462120783735⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert156 : superBatch [(41749184,218986247640,[(176,93)])] ⟨40445120,40440823883005243936141,17515462120783735⟩ = some ⟨40707008,40701677729117620076263,17521916391689534⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert157 : superBatch [(41749184,218986247640,[(144,113)])] ⟨40707008,40701677729117620076263,17521916391689534⟩ = some ⟨40967360,40962363758685994458994,17528291779424058⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert158 : superBatch [(41749184,218986247640,[(192,85)])] ⟨40967360,40962363758685994458994,17528291779424058⟩ = some ⟨41228480,41224494912457403743788,17534645407020414⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert159 : superBatch [(41749184,218986247640,[(208,78)])] ⟨41228480,41224494912457403743788,17534645407020414⟩ = some ⟨41488064,41482792154059833615958,17540921898757295⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert160 : superBatch [(41749184,218986247640,[(240,68)])] ⟨41488064,41482792154059833615958,17540921898757295⟩ = some ⟨41749184,41742883654958478248497,17547196033552061⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert161 : superBatch [(43577024,223619248872,[(255,64)])] ⟨41749184,41742883654958478248497,17547196033552061⟩ = some ⟨42010304,42002821861829093087207,17553431048893677⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert162 : superBatch [(43577024,223619248872,[(255,64)])] ⟨42010304,42002821861829093087207,17553431048893677⟩ = some ⟨42271424,42265117279690562225820,17559627429582190⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert163 : superBatch [(43577024,223619248872,[(255,64)])] ⟨42271424,42265117279690562225820,17559627429582190⟩ = some ⟨42532544,42527013059876803644612,17565785651462169⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert164 : superBatch [(43577024,223619248872,[(255,64)])] ⟨42532544,42527013059876803644612,17565785651462169⟩ = some ⟨42793664,42787419320738239094277,17571906181640838⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert165 : superBatch [(43577024,223619248872,[(255,64)])] ⟨42793664,42787419320738239094277,17571906181640838⟩ = some ⟨43054784,43046492281908943952726,17577989478700687⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert166 : superBatch [(43577024,223619248872,[(255,64)])] ⟨43054784,43046492281908943952726,17577989478700687⟩ = some ⟨43315904,43307887366341911193008,17584035992905649⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert167 : superBatch [(43577024,223619248872,[(255,64)])] ⟨43315904,43307887366341911193008,17584035992905649⟩ = some ⟨43577024,43570849639458287434196,17590046166401091⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert168 : superBatch [(46187456,230017698060,[(255,64)])] ⟨43577024,43570849639458287434196,17590046166401091⟩ = some ⟨43838144,43829855206929557109208,17596020433407823⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert169 : superBatch [(46187456,230017698060,[(255,64)])] ⟨43838144,43829855206929557109208,17596020433407823⟩ = some ⟨44099264,44091148120138539737649,17601959220410348⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert170 : superBatch [(46187456,230017698060,[(255,64)])] ⟨44099264,44091148120138539737649,17601959220410348⟩ = some ⟨44360384,44352194526862848527199,17607862946339575⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert171 : superBatch [(46187456,230017698060,[(255,64)])] ⟨44360384,44352194526862848527199,17607862946339575⟩ = some ⟨44621504,44614208892892397392053,17613732022750115⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert172 : superBatch [(46187456,230017698060,[(255,64)])] ⟨44621504,44614208892892397392053,17613732022750115⟩ = some ⟨44882624,44875235527350310272672,17619566853992478⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert173 : superBatch [(46187456,230017698060,[(255,64)])] ⟨44882624,44875235527350310272672,17619566853992478⟩ = some ⟨45143744,45136718447435283068641,17625367837380211⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert174 : superBatch [(46187456,230017698060,[(255,64)])] ⟨45143744,45136718447435283068641,17625367837380211⟩ = some ⟨45404864,45399415469543059510005,17631135363352268⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert175 : superBatch [(46187456,230017698060,[(208,78)])] ⟨45404864,45399415469543059510005,17631135363352268⟩ = some ⟨45664448,45659746516531953252597,17636836179523085⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert176 : superBatch [(46187456,230017698060,[(176,93)])] ⟨45664448,45659746516531953252597,17636836179523085⟩ = some ⟨45926336,45922525660201108680060,17642554849075712⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert177 : superBatch [(46187456,230017698060,[(160,102)])] ⟨45926336,45922525660201108680060,17642554849075712⟩ = some ⟨46187456,46182354500957378584168,17648224373560800⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert178 : superBatch [(46710720,231620256236,[(224,73)])] ⟨46187456,46182354500957378584168,17648224373560800⟩ = some ⟨46449088,46443414120069520177379,17653872958549237⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert179 : superBatch [(46710720,231620256236,[(224,73)])] ⟨46449088,46443414120069520177379,17653872958549237⟩ = some ⟨46710720,46706093239609111564683,17659489816156197⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert180 : superBatch [(48278464,234970933668,[(192,85)])] ⟨46710720,46706093239609111564683,17659489816156197⟩ = some ⟨46971840,46966665331584663197330,17665064400719268⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert181 : superBatch [(48278464,234970933668,[(224,73)])] ⟨46971840,46966665331584663197330,17665064400719268⟩ = some ⟨47233472,47227990943334727267938,17670618921316256⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert182 : superBatch [(48278464,234970933668,[(224,73)])] ⟨47233472,47227990943334727267938,17670618921316256⟩ = some ⟨47495104,47489911035309937012120,17676142759561459⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert183 : superBatch [(48278464,234970933668,[(240,68)])] ⟨47495104,47489911035309937012120,17676142759561459⟩ = some ⟨47756224,47749702830350365818671,17681625531505741⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert184 : superBatch [(48278464,234970933668,[(255,64)])] ⟨47756224,47749702830350365818671,17681625531505741⟩ = some ⟨48017344,48010406086521375710945,17687078406506191⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert185 : superBatch [(48278464,234970933668,[(255,64)])] ⟨48017344,48010406086521375710945,17687078406506191⟩ = some ⟨48278464,48270358214573438906145,17692501708843991⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert186 : superBatch [(49845184,239749495980,[(255,64)])] ⟨48278464,48270358214573438906145,17692501708843991⟩ = some ⟨48539584,48531929288139031214673,17697895757553462⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert187 : superBatch [(49845184,239749495980,[(255,64)])] ⟨48539584,48531929288139031214673,17697895757553462⟩ = some ⟨48800704,48791278778333882754859,17703260866533942⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert188 : superBatch [(49845184,239749495980,[(255,64)])] ⟨48800704,48791278778333882754859,17703260866533942⟩ = some ⟨49061824,49053132307956866093922,17708597344659364⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert189 : superBatch [(49845184,239749495980,[(255,64)])] ⟨49061824,49053132307956866093922,17708597344659364⟩ = some ⟨49322944,49314214507959876436615,17713905495884979⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert190 : superBatch [(49845184,239749495980,[(255,64)])] ⟨49322944,49314214507959876436615,17713905495884979⟩ = some ⟨49584064,49577553899160328088784,17719185619351253⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert191 : superBatch [(49845184,239749495980,[(255,64)])] ⟨49584064,49577553899160328088784,17719185619351253⟩ = some ⟨49845184,49838596791784792739071,17724438009485006⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert192 : superBatch [(52978624,245913661144,[(255,64)])] ⟨49845184,49838596791784792739071,17724438009485006⟩ = some ⟨50106304,50099823174063865051124,17729662956097924⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert193 : superBatch [(52978624,245913661144,[(255,64)])] ⟨50106304,50099823174063865051124,17729662956097924⟩ = some ⟨50367424,50360878189805570377595,17734860744482534⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert194 : superBatch [(52978624,245913661144,[(255,64)])] ⟨50367424,50360878189805570377595,17734860744482534⟩ = some ⟨50628544,50622382041985495892611,17740031655505658⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert195 : superBatch [(52978624,245913661144,[(255,64)])] ⟨50628544,50622382041985495892611,17740031655505658⟩ = some ⟨50889664,50884228063849218878191,17745175965699505⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert196 : superBatch [(52978624,245913661144,[(255,64)])] ⟨50889664,50884228063849218878191,17745175965699505⟩ = some ⟨51150784,51143611920867227252049,17750293947350373⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert197 : superBatch [(52978624,245913661144,[(255,64)])] ⟨51150784,51143611920867227252049,17750293947350373⟩ = some ⟨51411904,51405697839954858789526,17755385868585178⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert198 : superBatch [(52978624,245913661144,[(255,64)])] ⟨51411904,51405697839954858789526,17755385868585178⟩ = some ⟨51673024,51666047283473937419670,17760451993455694⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert199 : superBatch [(52978624,245913661144,[(255,64)])] ⟨51673024,51666047283473937419670,17760451993455694⟩ = some ⟨51934144,51928353667134498086586,17765492582020754⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert200 : superBatch [(52978624,245913661144,[(255,64)])] ⟨51934144,51928353667134498086586,17765492582020754⟩ = some ⟨52195264,52189419473613243701353,17770507890426326⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert201 : superBatch [(52978624,245913661144,[(255,64)])] ⟨52195264,52189419473613243701353,17770507890426326⟩ = some ⟨52456384,52449883519062340513522,17775498170983647⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert202 : superBatch [(52978624,245913661144,[(255,64)])] ⟨52456384,52449883519062340513522,17775498170983647⟩ = some ⟨52717504,52711007171331992855128,17780463672245373⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert203 : superBatch [(52978624,245913661144,[(255,64)])] ⟨52717504,52711007171331992855128,17780463672245373⟩ = some ⟨52978624,52971990093274430130855,17785404639079865⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert204 : superBatch [(56112064,252095155008,[(255,64)])] ⟨52978624,52971990093274430130855,17785404639079865⟩ = some ⟨53239744,53233187618070458242533,17790321312743643⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert205 : superBatch [(56112064,252095155008,[(255,64)])] ⟨53239744,53233187618070458242533,17790321312743643⟩ = some ⟨53500864,53493656310820297967365,17795213930952082⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert206 : superBatch [(56112064,252095155008,[(255,64)])] ⟨53500864,53493656310820297967365,17795213930952082⟩ = some ⟨53761984,53754392508245195917234,17800082727948374⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert207 : superBatch [(56112064,252095155008,[(255,64)])] ⟨53761984,53754392508245195917234,17800082727948374⟩ = some ⟨54023104,54015733946873345705583,17804927934570821⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert208 : superBatch [(56112064,252095155008,[(255,64)])] ⟨54023104,54015733946873345705583,17804927934570821⟩ = some ⟨54284224,54275543565049568246894,17809749778318501⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert209 : superBatch [(56112064,252095155008,[(255,64)])] ⟨54284224,54275543565049568246894,17809749778318501⟩ = some ⟨54545344,54536135938540981997948,17814548483415373⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert210 : superBatch [(56112064,252095155008,[(255,64)])] ⟨54545344,54536135938540981997948,17814548483415373⟩ = some ⟨54806464,54797261480815666642740,17819324270872844⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert211 : superBatch [(56112064,252095155008,[(255,64)])] ⟨54806464,54797261480815666642740,17819324270872844⟩ = some ⟨55067584,55058581892134214845382,17824077358550838⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert212 : superBatch [(56112064,252095155008,[(255,64)])] ⟨55067584,55058581892134214845382,17824077358550838⟩ = some ⟨55328704,55319543750744923471739,17828807961217436⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert213 : superBatch [(56112064,252095155008,[(255,64)])] ⟨55328704,55319543750744923471739,17828807961217436⟩ = some ⟨55589824,55579522625284649718954,17833516290607110⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert214 : superBatch [(56112064,252095155008,[(255,64)])] ⟨55589824,55579522625284649718954,17833516290607110⟩ = some ⟨55850944,55842495064178440899277,17838202555477577⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert215 : superBatch [(56112064,252095155008,[(255,64)])] ⟨55850944,55842495064178440899277,17838202555477577⟩ = some ⟨56112064,56103770425048794611056,17842866961665347⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert216 : superBatch [(59245504,260207066052,[(255,64)])] ⟨56112064,56103770425048794611056,17842866961665347⟩ = some ⟨56373184,56365292084443703611085,17847509712139969⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert217 : superBatch [(59245504,260207066052,[(255,64)])] ⟨56373184,56365292084443703611085,17847509712139969⟩ = some ⟨56634304,56625043330177427315892,17852131007057044⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert218 : superBatch [(59245504,260207066052,[(255,64)])] ⟨56634304,56625043330177427315892,17852131007057044⟩ = some ⟨56895424,56888092974001644108549,17856731043809983⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert219 : superBatch [(59245504,260207066052,[(255,64)])] ⟨56895424,56888092974001644108549,17856731043809983⟩ = some ⟨57156544,57149388862855995882377,17861310017080594⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert220 : superBatch [(59245504,260207066052,[(255,64)])] ⟨57156544,57149388862855995882377,17861310017080594⟩ = some ⟨57417664,57411609039183282063893,17865868118888542⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert221 : superBatch [(59245504,260207066052,[(255,64)])] ⟨57417664,57411609039183282063893,17865868118888542⟩ = some ⟨57678784,57671912615455472414613,17870405538639661⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert222 : superBatch [(59245504,260207066052,[(255,64)])] ⟨57678784,57671912615455472414613,17870405538639661⟩ = some ⟨57939904,57931888972973300194712,17874922463173160⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert223 : superBatch [(59245504,260207066052,[(255,64)])] ⟨57939904,57931888972973300194712,17874922463173160⟩ = some ⟨58201024,58192771073572219497169,17879419076807823⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert224 : superBatch [(59245504,260207066052,[(255,64)])] ⟨58201024,58192771073572219497169,17879419076807823⟩ = some ⟨58462144,58453700718373857507484,17883895561387116⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert225 : superBatch [(59245504,260207066052,[(255,64)])] ⟨58462144,58453700718373857507484,17883895561387116⟩ = some ⟨58723264,58715375188307872681236,17888352096323303⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert226 : superBatch [(59245504,260207066052,[(255,64)])] ⟨58723264,58715375188307872681236,17888352096323303⟩ = some ⟨58984384,58977365072620246235491,17892788858640621⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert227 : superBatch [(59245504,260207066052,[(255,64)])] ⟨58984384,58977365072620246235491,17892788858640621⟩ = some ⟨59245504,59236986176434862104348,17897206023017464⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert228 : superBatch [(62378944,266237453652,[(255,64)])] ⟨59245504,59236986176434862104348,17897206023017464⟩ = some ⟨59506624,59497548340576795609235,17901603761827638⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert229 : superBatch [(62378944,266237453652,[(255,64)])] ⟨59506624,59497548340576795609235,17901603761827638⟩ = some ⟨59767744,59758783042667010964744,17905982245180726⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert230 : superBatch [(62378944,266237453652,[(255,64)])] ⟨59767744,59758783042667010964744,17905982245180726⟩ = some ⟨60028864,60020242657781570471096,17910341640961581⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert231 : superBatch [(62378944,266237453652,[(255,64)])] ⟨60028864,60020242657781570471096,17910341640961581⟩ = some ⟨60289984,60280547794165565325415,17914682114868950⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert232 : superBatch [(62378944,266237453652,[(255,64)])] ⟨60289984,60280547794165565325415,17914682114868950⟩ = some ⟨60551104,60542438660059560520115,17919003830453253⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert233 : superBatch [(62378944,266237453652,[(255,64)])] ⟨60551104,60542438660059560520115,17919003830453253⟩ = some ⟨60812224,60804500217447186595198,17923306949153575⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert234 : superBatch [(62378944,266237453652,[(255,64)])] ⟨60812224,60804500217447186595198,17923306949153575⟩ = some ⟨61073344,61066534828719369697405,17927591630333837⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert235 : superBatch [(62378944,266237453652,[(255,64)])] ⟨61073344,61066534828719369697405,17927591630333837⟩ = some ⟨61334464,61324956406267761176074,17931858031318235⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert236 : superBatch [(62378944,266237453652,[(255,64)])] ⟨61334464,61324956406267761176074,17931858031318235⟩ = some ⟨61595584,61585968033124301897855,17936106307425878⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert237 : superBatch [(62378944,266237453652,[(255,64)])] ⟨61595584,61585968033124301897855,17936106307425878⟩ = some ⟨61856704,61846575071155170563308,17940336612004723⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert238 : superBatch [(62378944,266237453652,[(255,64)])] ⟨61856704,61846575071155170563308,17940336612004723⟩ = some ⟨62117824,62108696786607149256026,17944549096464791⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert239 : superBatch [(62378944,266237453652,[(255,64)])] ⟨62117824,62108696786607149256026,17944549096464791⟩ = some ⟨62378944,62369838988691136469625,17948743910310686⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert240 : superBatch [(65512384,272895140192,[(255,64)])] ⟨62378944,62369838988691136469625,17948743910310686⟩ = some ⟨62640064,62629354610365017569104,17952921201173434⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert241 : superBatch [(65512384,272895140192,[(255,64)])] ⟨62640064,62629354610365017569104,17952921201173434⟩ = some ⟨62901184,62891121032755232441766,17957081114841649⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert242 : superBatch [(65512384,272895140192,[(255,64)])] ⟨62901184,62891121032755232441766,17957081114841649⟩ = some ⟨63162304,63151636903670175392998,17961223795292072⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert243 : superBatch [(65512384,272895140192,[(255,64)])] ⟨63162304,63151636903670175392998,17961223795292072⟩ = some ⟨63423424,63413344466199534669439,17965349384719477⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert244 : superBatch [(65512384,272895140192,[(255,64)])] ⟨63423424,63413344466199534669439,17965349384719477⟩ = some ⟨63684544,63675219823511667228984,17969458023565938⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert245 : superBatch [(65512384,272895140192,[(255,64)])] ⟨63684544,63675219823511667228984,17969458023565938⟩ = some ⟨63945664,63937766067717750738098,17973549850549539⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert246 : superBatch [(65512384,272895140192,[(255,64)])] ⟨63945664,63937766067717750738098,17973549850549539⟩ = some ⟨64206784,64198808062989053059726,17977625002692457⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert247 : superBatch [(65512384,272895140192,[(255,64)])] ⟨64206784,64198808062989053059726,17977625002692457⟩ = some ⟨64467904,64460268686165528690014,17981683615348508⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert248 : superBatch [(65512384,272895140192,[(255,64)])] ⟨64467904,64460268686165528690014,17981683615348508⟩ = some ⟨64729024,64719738131268021808215,17985725822230112⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert249 : superBatch [(65512384,272895140192,[(255,64)])] ⟨64729024,64719738131268021808215,17985725822230112⟩ = some ⟨64990144,64979625591404792156550,17989751755434730⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert250 : superBatch [(65512384,272895140192,[(255,64)])] ⟨64990144,64979625591404792156550,17989751755434730⟩ = some ⟨65251264,65239786771158894380016,17993761545470771⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert251 : superBatch [(65512384,272895140192,[(255,64)])] ⟨65251264,65239786771158894380016,17993761545470771⟩ = some ⟨65512384,65502525364532706635308,17997755321282973⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert252 : superBatch [(68645824,278884632060,[(255,64)])] ⟨65512384,65502525364532706635308,17997755321282973⟩ = some ⟨65773504,65762082178854573858130,18001733210277281⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert253 : superBatch [(68645824,278884632060,[(255,64)])] ⟨65773504,65762082178854573858130,18001733210277281⟩ = some ⟨66034624,66024540849656352227244,18005695338345245⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert254 : superBatch [(68645824,278884632060,[(255,64)])] ⟨66034624,66024540849656352227244,18005695338345245⟩ = some ⟨66295744,66286390781803124010946,18009641829887912⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert255 : superBatch [(68645824,278884632060,[(255,64)])] ⟨66295744,66286390781803124010946,18009641829887912⟩ = some ⟨66556864,66548802199660283617676,18013572807839275⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert256 : superBatch [(68645824,278884632060,[(255,64)])] ⟨66556864,66548802199660283617676,18013572807839275⟩ = some ⟨66817984,66810045790861524369061,18017488393689240⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert257 : superBatch [(68645824,278884632060,[(255,64)])] ⟨66817984,66810045790861524369061,18017488393689240⟩ = some ⟨67079104,67070643351232491298256,18021388707506176⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert258 : superBatch [(68645824,278884632060,[(255,64)])] ⟨67079104,67070643351232491298256,18021388707506176⟩ = some ⟨67340224,67332937436936801942015,18025273867958962⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert259 : superBatch [(68645824,278884632060,[(255,64)])] ⟨67340224,67332937436936801942015,18025273867958962⟩ = some ⟨67601344,67595035518505530127155,18029143992338714⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert260 : superBatch [(68645824,278884632060,[(255,64)])] ⟨67601344,67595035518505530127155,18029143992338714⟩ = some ⟨67862464,67856089883536681817537,18032999196579989⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert261 : superBatch [(68645824,278884632060,[(255,64)])] ⟨67862464,67856089883536681817537,18032999196579989⟩ = some ⟨68123584,68117073628132339148535,18036839595281620⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert262 : superBatch [(68645824,278884632060,[(255,64)])] ⟨68123584,68117073628132339148535,18036839595281620⟩ = some ⟨68384704,68377301060096463324158,18040665301727189⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert263 : superBatch [(68645824,278884632060,[(255,64)])] ⟨68384704,68377301060096463324158,18040665301727189⟩ = some ⟨68645824,68638197004654503372011,18044476427905052⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert264 : superBatch [(71779264,285077909440,[(255,64)])] ⟨68645824,68638197004654503372011,18044476427905052⟩ = some ⟨68906944,68899057792106835889243,18048273084528015⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert265 : superBatch [(71779264,285077909440,[(255,64)])] ⟨68906944,68899057792106835889243,18048273084528015⟩ = some ⟨69168064,69159540137118598829659,18052055381052633⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert266 : superBatch [(71779264,285077909440,[(255,64)])] ⟨69168064,69159540137118598829659,18052055381052633⟩ = some ⟨69429184,69420781171052505975350,18055823425698153⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert267 : superBatch [(71779264,285077909440,[(255,64)])] ⟨69429184,69420781171052505975350,18055823425698153⟩ = some ⟨69690304,69683557210793983347575,18059577325465071⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert268 : superBatch [(71779264,285077909440,[(255,64)])] ⟨69690304,69683557210793983347575,18059577325465071⟩ = some ⟨69951424,69944671947083689701667,18063317186153393⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert269 : superBatch [(71779264,285077909440,[(255,64)])] ⟨69951424,69944671947083689701667,18063317186153393⟩ = some ⟨70212544,70204160688184338543170,18067043112380501⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert270 : superBatch [(71779264,285077909440,[(255,64)])] ⟨70212544,70204160688184338543170,18067043112380501⟩ = some ⟨70473664,70466955164414909784932,18070755207598728⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert271 : superBatch [(71779264,285077909440,[(255,64)])] ⟨70473664,70466955164414909784932,18070755207598728⟩ = some ⟨70734784,70727905902305164525246,18074453574112589⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert272 : superBatch [(71779264,285077909440,[(255,64)])] ⟨70734784,70727905902305164525246,18074453574112589⟩ = some ⟨70995904,70987807411658855137535,18078138313095700⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert273 : superBatch [(71779264,285077909440,[(255,64)])] ⟨70995904,70987807411658855137535,18078138313095700⟩ = some ⟨71257024,71248900760029763810138,18081809524607385⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert274 : superBatch [(71779264,285077909440,[(255,64)])] ⟨71257024,71248900760029763810138,18081809524607385⟩ = some ⟨71518144,71511638462574129110887,18085467307608973⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert275 : superBatch [(71779264,285077909440,[(255,64)])] ⟨71518144,71511638462574129110887,18085467307608973⟩ = some ⟨71779264,71770757239156037761820,18089111759979814⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert276 : superBatch [(73868224,288170735816,[(255,64)])] ⟨71779264,71770757239156037761820,18089111759979814⟩ = some ⟨72040384,72031954387500025421127,18092742978532984⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert277 : superBatch [(73868224,288170735816,[(240,68)])] ⟨72040384,72031954387500025421127,18092742978532984⟩ = some ⟨72301504,72296569530654067180827,18096361059030513⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert278 : superBatch [(73868224,288170735816,[(240,68)])] ⟨72301504,72296569530654067180827,18096361059030513⟩ = some ⟨72562624,72557780852781840930402,18099966096199188⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert279 : superBatch [(73868224,288170735816,[(255,64)])] ⟨72562624,72557780852781840930402,18099966096199188⟩ = some ⟨72823744,72817795144681559444588,18103558183744987⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert280 : superBatch [(73868224,288170735816,[(240,68)])] ⟨72823744,72817795144681559444588,18103558183744987⟩ = some ⟨73084864,73079689400972415066328,18107137414367045⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert281 : superBatch [(73868224,288170735816,[(255,64)])] ⟨73084864,73079689400972415066328,18107137414367045⟩ = some ⟨73345984,73339987558589577457988,18110703879773539⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert282 : superBatch [(73868224,288170735816,[(255,64)])] ⟨73345984,73339987558589577457988,18110703879773539⟩ = some ⟨73607104,73601079498925533220827,18114257670694254⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert283 : superBatch [(73868224,288170735816,[(255,64)])] ⟨73607104,73601079498925533220827,18114257670694254⟩ = some ⟨73868224,73862222451692958695807,18117798876895315⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert284 : superBatch [(74912704,290687556204,[(255,64)])] ⟨73868224,73862222451692958695807,18117798876895315⟩ = some ⟨74129344,74121713022583576744448,18121327587192575⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert285 : superBatch [(74912704,290687556204,[(255,64)])] ⟨74129344,74121713022583576744448,18121327587192575⟩ = some ⟨74390464,74382685876390555643376,18124843889464966⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert286 : superBatch [(74912704,290687556204,[(255,64)])] ⟨74390464,74382685876390555643376,18124843889464966⟩ = some ⟨74651584,74643455506368841229559,18128347870667630⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert287 : superBatch [(74912704,290687556204,[(255,64)])] ⟨74651584,74643455506368841229559,18128347870667630⟩ = some ⟨74912704,74905055092504447042081,18131839616844847⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert288 : superBatch [(77522368,296209866320,[(255,64)])] ⟨74912704,74905055092504447042081,18131839616844847⟩ = some ⟨75173824,75165762036129584634681,18135319213142686⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert289 : superBatch [(77522368,296209866320,[(255,64)])] ⟨75173824,75165762036129584634681,18135319213142686⟩ = some ⟨75434944,75428804130634979034897,18138786743821476⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert290 : superBatch [(77522368,296209866320,[(255,64)])] ⟨75434944,75428804130634979034897,18138786743821476⟩ = some ⟨75696064,75689429327446762496987,18142242292268044⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert291 : superBatch [(77522368,296209866320,[(255,64)])] ⟨75696064,75689429327446762496987,18142242292268044⟩ = some ⟨75957184,75951646302064199124846,18145685941007756⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert292 : superBatch [(77522368,296209866320,[(208,78)])] ⟨75957184,75951646302064199124846,18145685941007756⟩ = some ⟨76216768,76211517222653938880162,18149097618873256⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert293 : superBatch [(77522368,296209866320,[(255,64)])] ⟨76216768,76211517222653938880162,18149097618873256⟩ = some ⟨76477888,76471164967880381264403,18152517781195956⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert294 : superBatch [(77522368,296209866320,[(255,64)])] ⟨76477888,76471164967880381264403,18152517781195956⟩ = some ⟨76739008,76730226057949903599406,18155926285868070⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert295 : superBatch [(77522368,296209866320,[(255,64)])] ⟨76739008,76730226057949903599406,18155926285868070⟩ = some ⟨77000128,76992404426330028900599,18159323212090111⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert296 : superBatch [(77522368,296209866320,[(255,64)])] ⟨77000128,76992404426330028900599,18159323212090111⟩ = some ⟨77261248,77253796292841759144649,18162708638258200⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert297 : superBatch [(77522368,296209866320,[(255,64)])] ⟨77261248,77253796292841759144649,18162708638258200⟩ = some ⟨77522368,77514128794790291250293,18166082641974938⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert298 : superBatch [(78044608,297374354960,[(255,64)])] ⟨77522368,77514128794790291250293,18166082641974938⟩ = some ⟨77783488,77774872941350774861388,18169445300060068⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert299 : superBatch [(78044608,297374354960,[(255,64)])] ⟨77783488,77774872941350774861388,18169445300060068⟩ = some ⟨78044608,78036283073825756124103,18172796688560970⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert300 : superBatch [(81178048,303105995772,[(255,64)])] ⟨78044608,78036283073825756124103,18172796688560970⟩ = some ⟨78305728,78296796192850422140094,18176136882762984⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert301 : superBatch [(81178048,303105995772,[(255,64)])] ⟨78305728,78296796192850422140094,18176136882762984⟩ = some ⟨78566848,78556975540455264951773,18179465957199558⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert302 : superBatch [(81178048,303105995772,[(255,64)])] ⟨78566848,78556975540455264951773,18179465957199558⟩ = some ⟨78827968,78818547780088332498700,18182783985662228⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert303 : superBatch [(81178048,303105995772,[(255,64)])] ⟨78827968,78818547780088332498700,18182783985662228⟩ = some ⟨79089088,79079331283409768231054,18186091041210418⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert304 : superBatch [(81178048,303105995772,[(255,64)])] ⟨79089088,79079331283409768231054,18186091041210418⟩ = some ⟨79350208,79339107071860704644576,18189387196181123⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert305 : superBatch [(81178048,303105995772,[(255,64)])] ⟨79350208,79339107071860704644576,18189387196181123⟩ = some ⟨79611328,79600912673989901043568,18192672522198367⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert306 : superBatch [(81178048,303105995772,[(255,64)])] ⟨79611328,79600912673989901043568,18192672522198367⟩ = some ⟨79872448,79862310688082550538633,18195947090182565⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert307 : superBatch [(81178048,303105995772,[(255,64)])] ⟨79872448,79862310688082550538633,18195947090182565⟩ = some ⟨80133568,80122445524621565019601,18199210970359710⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert308 : superBatch [(81178048,303105995772,[(255,64)])] ⟨80133568,80122445524621565019601,18199210970359710⟩ = some ⟨80394688,80383700762890546296352,18202464232270395⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert309 : superBatch [(81178048,303105995772,[(255,64)])] ⟨80394688,80383700762890546296352,18202464232270395⟩ = some ⟨80655808,80644911493160309298939,18205706944778703⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert310 : superBatch [(81178048,303105995772,[(255,64)])] ⟨80655808,80644911493160309298939,18205706944778703⟩ = some ⟨80916928,80907243007685142891027,18208939176080987⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert311 : superBatch [(81178048,303105995772,[(255,64)])] ⟨80916928,80907243007685142891027,18208939176080987⟩ = some ⟨81178048,81170822855687144509531,18212160993714423⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert312 : superBatch [(84311488,308850113248,[(255,64)])] ⟨81178048,81170822855687144509531,18212160993714423⟩ = some ⟨81439168,81432154393240821072069,18215372464565518⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert313 : superBatch [(84311488,308850113248,[(255,64)])] ⟨81439168,81432154393240821072069,18215372464565518⟩ = some ⟨81700288,81692876066902144786798,18218573654878421⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert314 : superBatch [(84311488,308850113248,[(255,64)])] ⟨81700288,81692876066902144786798,18218573654878421⟩ = some ⟨81961408,81953734629164003080414,18221764630263133⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert315 : superBatch [(84311488,308850113248,[(255,64)])] ⟨81961408,81953734629164003080414,18221764630263133⟩ = some ⟨82222528,82214547500765080491469,18224945455703574⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert316 : superBatch [(84311488,308850113248,[(255,64)])] ⟨82222528,82214547500765080491469,18224945455703574⟩ = some ⟨82483648,82475551842707128038910,18228116195565514⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert317 : superBatch [(84311488,308850113248,[(255,64)])] ⟨82483648,82475551842707128038910,18228116195565514⟩ = some ⟨82744768,82736783802530154826567,18231276913604406⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert318 : superBatch [(84311488,308850113248,[(255,64)])] ⟨82744768,82736783802530154826567,18231276913604406⟩ = some ⟨83005888,82999282511922269921902,18234427672973055⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert319 : superBatch [(84311488,308850113248,[(255,64)])] ⟨83005888,82999282511922269921902,18234427672973055⟩ = some ⟨83267008,83258252268527925168247,18237568536229212⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert320 : superBatch [(84311488,308850113248,[(255,64)])] ⟨83267008,83258252268527925168247,18237568536229212⟩ = some ⟨83528128,83519145196071097494984,18240699565343000⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert321 : superBatch [(84311488,308850113248,[(255,64)])] ⟨83528128,83519145196071097494984,18240699565343000⟩ = some ⟨83789248,83780101119554900390420,18243820821704291⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert322 : superBatch [(84311488,308850113248,[(255,64)])] ⟨83789248,83780101119554900390420,18243820821704291⟩ = some ⟨84050368,84043218002067961350354,18246932366129891⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert323 : superBatch [(84311488,308850113248,[(255,64)])] ⟨84050368,84043218002067961350354,18246932366129891⟩ = some ⟨84311488,84302346902704513850161,18250034258870651⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert324 : superBatch [(87444928,315093297284,[(255,64)])] ⟨84311488,84302346902704513850161,18250034258870651⟩ = some ⟨84572608,84563947155714876878433,18253126559618503⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert325 : superBatch [(87444928,315093297284,[(255,64)])] ⟨84572608,84563947155714876878433,18253126559618503⟩ = some ⟨84833728,84824149607828885085975,18256209327513309⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert326 : superBatch [(87444928,315093297284,[(255,64)])] ⟨84833728,84824149607828885085975,18256209327513309⟩ = some ⟨85094848,85084249872200355691954,18259282621149676⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert327 : superBatch [(87444928,315093297284,[(255,64)])] ⟨85094848,85084249872200355691954,18259282621149676⟩ = some ⟨85355968,85345288674211807440917,18262346498583637⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert328 : superBatch [(87444928,315093297284,[(255,64)])] ⟨85355968,85345288674211807440917,18262346498583637⟩ = some ⟨85617088,85606517155653406092894,18265401017339207⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert329 : superBatch [(87444928,315093297284,[(255,64)])] ⟨85617088,85606517155653406092894,18265401017339207⟩ = some ⟨85878208,85867953720687326931248,18268446234414891⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert330 : superBatch [(87444928,315093297284,[(255,64)])] ⟨85878208,85867953720687326931248,18268446234414891⟩ = some ⟨86139328,86129305909355687663772,18271482206290049⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert331 : superBatch [(87444928,315093297284,[(255,64)])] ⟨86139328,86129305909355687663772,18271482206290049⟩ = some ⟨86400448,86389897526401809144921,18274508988931198⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert332 : superBatch [(87444928,315093297284,[(255,64)])] ⟨86400448,86389897526401809144921,18274508988931198⟩ = some ⟨86661568,86651372831796828127840,18277526637798188⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert333 : superBatch [(87444928,315093297284,[(255,64)])] ⟨86661568,86651372831796828127840,18277526637798188⟩ = some ⟨86922688,86912671937537236666348,18280535207850295⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert334 : superBatch [(87444928,315093297284,[(255,64)])] ⟨86922688,86912671937537236666348,18280535207850295⟩ = some ⟨87183808,87173118145754079153339,18283534753552242⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert335 : superBatch [(87444928,315093297284,[(255,64)])] ⟨87183808,87173118145754079153339,18283534753552242⟩ = some ⟨87444928,87433186352163103294426,18286525328880110⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert336 : superBatch [(90578368,321299744476,[(255,64)])] ⟨87444928,87433186352163103294426,18286525328880110⟩ = some ⟨87706048,87694869902951927034023,18289506987327164⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert337 : superBatch [(90578368,321299744476,[(255,64)])] ⟨87706048,87694869902951927034023,18289506987327164⟩ = some ⟨87967168,87955480376007069137863,18292479781909589⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert338 : superBatch [(90578368,321299744476,[(255,64)])] ⟨87967168,87955480376007069137863,18292479781909589⟩ = some ⟨88228288,88218145379270080753694,18295443765172154⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert339 : superBatch [(90578368,321299744476,[(255,64)])] ⟨88228288,88218145379270080753694,18295443765172154⟩ = some ⟨88489408,88479754985521682950957,18298398989193784⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert340 : superBatch [(90578368,321299744476,[(255,64)])] ⟨88489408,88479754985521682950957,18298398989193784⟩ = some ⟨88750528,88739211003682394430332,18301345505593052⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert341 : superBatch [(90578368,321299744476,[(255,64)])] ⟨88750528,88739211003682394430332,18301345505593052⟩ = some ⟨89011648,89001417397256246679439,18304283365533578⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert342 : superBatch [(90578368,321299744476,[(255,64)])] ⟨89011648,89001417397256246679439,18304283365533578⟩ = some ⟨89272768,89263995447908457414030,18307212619729368⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert343 : superBatch [(90578368,321299744476,[(255,64)])] ⟨89272768,89263995447908457414030,18307212619729368⟩ = some ⟨89533888,89523338161793413443977,18310133318450076⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert344 : superBatch [(90578368,321299744476,[(255,64)])] ⟨89533888,89523338161793413443977,18310133318450076⟩ = some ⟨89795008,89781257187778236681847,18313045511526162⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert345 : superBatch [(90578368,321299744476,[(255,64)])] ⟨89795008,89781257187778236681847,18313045511526162⟩ = some ⟨90056128,90042678655668942505447,18315949248354004⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert346 : superBatch [(90578368,321299744476,[(255,64)])] ⟨90056128,90042678655668942505447,18315949248354004⟩ = some ⟨90317248,90305716802568170980430,18318844577900915⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert347 : superBatch [(90578368,321299744476,[(255,64)])] ⟨90317248,90305716802568170980430,18318844577900915⟩ = some ⟨90578368,90566817820173473272700,18321731548710118⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert348 : superBatch [(93711808,326294568964,[(255,64)])] ⟨90578368,90566817820173473272700,18321731548710118⟩ = some ⟨90839488,90828234876287223176945,18324610208905613⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert349 : superBatch [(93711808,326294568964,[(255,64)])] ⟨90839488,90828234876287223176945,18324610208905613⟩ = some ⟨91100608,91088868205164903185479,18327480606196980⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert350 : superBatch [(93711808,326294568964,[(255,64)])] ⟨91100608,91088868205164903185479,18327480606196980⟩ = some ⟨91361728,91351668477802483676999,18330342787884162⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert351 : superBatch [(93711808,326294568964,[(255,64)])] ⟨91361728,91351668477802483676999,18330342787884162⟩ = some ⟨91622848,91611979991188013967360,18333196800862097⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert352 : superBatch [(93711808,326294568964,[(255,64)])] ⟨91622848,91611979991188013967360,18333196800862097⟩ = some ⟨91883968,91872368481582378808871,18336042691625363⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert353 : superBatch [(93711808,326294568964,[(255,64)])] ⟨91883968,91872368481582378808871,18336042691625363⟩ = some ⟨92145088,92134209434926700170030,18338880506272702⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert354 : superBatch [(93711808,326294568964,[(255,64)])] ⟨92145088,92134209434926700170030,18338880506272702⟩ = some ⟨92406208,92394330190490724884710,18341710290511495⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert355 : superBatch [(93711808,326294568964,[(255,64)])] ⟨92406208,92394330190490724884710,18341710290511495⟩ = some ⟨92667328,92655279755380757930198,18344532089662218⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert356 : superBatch [(93711808,326294568964,[(255,64)])] ⟨92667328,92655279755380757930198,18344532089662218⟩ = some ⟨92928448,92917755397983511847325,18347345948662745⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert357 : superBatch [(93711808,326294568964,[(255,64)])] ⟨92928448,92917755397983511847325,18347345948662745⟩ = some ⟨93189568,93177115428456972552694,18350151912072676⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert358 : superBatch [(93711808,326294568964,[(255,64)])] ⟨93189568,93177115428456972552694,18350151912072676⟩ = some ⟨93450688,93437836250300007069106,18352950024077561⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert359 : superBatch [(93711808,326294568964,[(255,64)])] ⟨93450688,93437836250300007069106,18352950024077561⟩ = some ⟨93711808,93697990967924879819800,18355740328493084⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert360 : superBatch [(96845248,332083741060,[(255,64)])] ⟨93711808,93697990967924879819800,18355740328493084⟩ = some ⟨93972928,93959800705855259593726,18358522868769161⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert361 : superBatch [(96845248,332083741060,[(255,64)])] ⟨93972928,93959800705855259593726,18358522868769161⟩ = some ⟨94234048,94221613296281524456627,18361297687994016⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert362 : superBatch [(96845248,332083741060,[(255,64)])] ⟨94234048,94221613296281524456627,18361297687994016⟩ = some ⟨94495168,94482400438259381726964,18364064828898181⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert363 : superBatch [(96845248,332083741060,[(255,64)])] ⟨94495168,94482400438259381726964,18364064828898181⟩ = some ⟨94756288,94743392078452106977821,18366824333858431⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert364 : superBatch [(96845248,332083741060,[(255,64)])] ⟨94756288,94743392078452106977821,18366824333858431⟩ = some ⟨95017408,95007563828199920503450,18369576244901698⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert365 : superBatch [(96845248,332083741060,[(255,64)])] ⟨95017408,95007563828199920503450,18369576244901698⟩ = some ⟨95278528,95267788680445411920556,18372320603708904⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert366 : superBatch [(96845248,332083741060,[(255,64)])] ⟨95278528,95267788680445411920556,18372320603708904⟩ = some ⟨95539648,95530293941536120196197,18375057451618742⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert367 : superBatch [(96845248,332083741060,[(255,64)])] ⟨95539648,95530293941536120196197,18375057451618742⟩ = some ⟨95800768,95789659090088853110666,18377786829631424⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert368 : superBatch [(96845248,332083741060,[(255,64)])] ⟨95800768,95789659090088853110666,18377786829631424⟩ = some ⟨96061888,96051433518070987378691,18380508778412342⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert369 : superBatch [(96845248,332083741060,[(255,64)])] ⟨96061888,96051433518070987378691,18380508778412342⟩ = some ⟨96323008,96311665897029386365167,18383223338295745⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert370 : superBatch [(96845248,332083741060,[(255,64)])] ⟨96323008,96311665897029386365167,18383223338295745⟩ = some ⟨96584128,96572561722488379304390,18385930549288293⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert371 : superBatch [(96845248,332083741060,[(255,64)])] ⟨96584128,96572561722488379304390,18385930549288293⟩ = some ⟨96845248,96834930063019254894678,18388630451072593⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert372 : superBatch [(99978688,336897653920,[(255,64)])] ⟨96845248,96834930063019254894678,18388630451072593⟩ = some ⟨97106368,97096307130076767463291,18391323083010712⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert373 : superBatch [(99978688,336897653920,[(255,64)])] ⟨97106368,97096307130076767463291,18391323083010712⟩ = some ⟨97367488,97355570491073635355872,18394008484147605⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert374 : superBatch [(99978688,336897653920,[(255,64)])] ⟨97367488,97355570491073635355872,18394008484147605⟩ = some ⟨97628608,97619893558008451925926,18396686693214516⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert375 : superBatch [(99978688,336897653920,[(255,64)])] ⟨97628608,97619893558008451925926,18396686693214516⟩ = some ⟨97889728,97880336273057982519335,18399357748632321⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert376 : superBatch [(99978688,336897653920,[(255,64)])] ⟨97889728,97880336273057982519335,18399357748632321⟩ = some ⟨98150848,98140503822870314727534,18402021688514851⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert377 : superBatch [(99978688,336897653920,[(255,64)])] ⟨98150848,98140503822870314727534,18402021688514851⟩ = some ⟨98411968,98401794885251508693106,18404678550672137⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert378 : superBatch [(99978688,336897653920,[(255,64)])] ⟨98411968,98401794885251508693106,18404678550672137⟩ = some ⟨98673088,98664356803094409984439,18407328372613652⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert379 : superBatch [(99978688,336897653920,[(255,64)])] ⟨98673088,98664356803094409984439,18407328372613652⟩ = some ⟨98934208,98922685726458244015187,18409971191551470⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert380 : superBatch [(99978688,336897653920,[(255,64)])] ⟨98934208,98922685726458244015187,18409971191551470⟩ = some ⟨99195328,99183463518564472245854,18412607044403409⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert381 : superBatch [(99978688,336897653920,[(255,64)])] ⟨99195328,99183463518564472245854,18412607044403409⟩ = some ⟨99456448,99442897583372888552463,18415235967796126⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert382 : superBatch [(99978688,336897653920,[(255,64)])] ⟨99456448,99442897583372888552463,18415235967796126⟩ = some ⟨99717568,99705720377241941786901,18417857998068160⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert383 : superBatch [(99978688,336897653920,[(255,64)])] ⟨99717568,99705720377241941786901,18417857998068160⟩ = some ⟨99978688,99966978207703581847251,18420473171272964⟩ := by decide +kernel

set_option maxRecDepth 24576 in
private theorem cert384 : superBatch [(100003168,336897653920,[(255,6)])] ⟨99978688,99966978207703581847251,18420473171272964⟩ = some ⟨100003168,99991311842384075450838,18420717993484528⟩ := by decide +kernel

theorem covered : Cover ⟨100003168,99991311842384075450838,18420717993484528⟩ := by
  have h0 : Inv ⟨16384,16255687688812000000,9704060534000000⟩ := ⟨by decide, PsiSeed22.seed⟩
  have h1 := superBatch_sound ⟨16384,16255687688812000000,9704060534000000⟩ [(1262080,40298238424,[(8,1920)])] ⟨262144,261466967279724340829,12476654322604517⟩ h0.1 h0.2.1 h0.2.2 cert0
  have h2 := superBatch_sound ⟨262144,261466967279724340829,12476654322604517⟩ [(1262080,40298238424,[(32,512)])] ⟨524288,523695989867085295983,13169801741583188⟩ h1.1 h1.2.1 h1.2.2 cert1
  have h3 := superBatch_sound ⟨524288,523695989867085295983,13169801741583188⟩ [(1262080,40298238424,[(64,256)])] ⟨786432,785475627501479512607,13575267026297740⟩ h2.1 h2.2.1 h2.2.2 cert2
  have h4 := superBatch_sound ⟨786432,785475627501479512607,13575267026297740⟩ [(1262080,40298238424,[(64,208)])] ⟨999424,998014583681808166365,13814939933366253⟩ h3.1 h3.2.1 h3.2.2 cert3
  have h5 := superBatch_sound ⟨999424,998014583681808166365,13814939933366253⟩ [(1262080,40298238424,[(36,1)])] ⟨1000000,998539573293583461045,13815516099349860⟩ h4.1 h4.2.1 h4.2.2 cert4
  have h6 := superBatch_sound ⟨1000000,998539573293583461045,13815516099349860⟩ [(1262080,40298238424,[(14,1170)])] ⟨1262080,1260913542491305390693,14048277254458736⟩ h5.1 h5.2.1 h5.2.2 cert5
  have h7 := superBatch_sound ⟨1262080,1260913542491305390693,14048277254458736⟩ [(1524160,43867950624,[(20,819)])] ⟨1524160,1523314608378671219506,14236959541221460⟩ h6.1 h6.2.1 h6.2.2 cert6
  have h8 := superBatch_sound ⟨1524160,1523314608378671219506,14236959541221460⟩ [(2047808,49679996604,[(24,682)])] ⟨1786048,1784167092940238265709,14395521461821978⟩ h7.1 h7.2.1 h7.2.2 cert7
  have h9 := superBatch_sound ⟨1786048,1784167092940238265709,14395521461821978⟩ [(2047808,49679996604,[(40,409)])] ⟨2047808,2046671847726882454886,14532286059372256⟩ h8.1 h8.2.1 h8.2.2 cert8
  have h10 := superBatch_sound ⟨2047808,2046671847726882454886,14532286059372256⟩ [(2309952,53287831944,[(32,512)])] ⟨2309952,2308762299938410992379,14652742852802364⟩ h9.1 h9.2.1 h9.2.2 cert9
  have h11 := superBatch_sound ⟨2309952,2308762299938410992379,14652742852802364⟩ [(2833728,59253756780,[(48,341)])] ⟨2571840,2569675249954019367003,14760137705528224⟩ h10.1 h10.2.1 h10.2.2 cert10
  have h12 := superBatch_sound ⟨2571840,2569675249954019367003,14760137705528224⟩ [(2833728,59253756780,[(48,341)])] ⟨2833728,2832410843493371615521,14857109270041537⟩ h11.1 h11.2.1 h11.2.2 cert11
  have h13 := superBatch_sound ⟨2833728,2832410843493371615521,14857109270041537⟩ [(3620032,66417441360,[(32,512)])] ⟨3095872,3093927992315452758024,14945585722441264⟩ h12.1 h12.2.1 h12.2.2 cert12
  have h14 := superBatch_sound ⟨3095872,3093927992315452758024,14945585722441264⟩ [(3620032,66417441360,[(28,585)])] ⟨3357952,3356285454109414080609,15026847375830204⟩ h13.1 h13.2.1 h13.2.2 cert13
  have h15 := superBatch_sound ⟨3357952,3356285454109414080609,15026847375830204⟩ [(3620032,66417441360,[(20,819)])] ⟨3620032,3617736991361500271233,15101998977183406⟩ h14.1 h14.2.1 h14.2.2 cert14
  have h16 := superBatch_sound ⟨3620032,3617736991361500271233,15101998977183406⟩ [(4143680,70712879516,[(72,227)])] ⟨3881536,3879401729625700420121,15171747064290209⟩ h15.1 h15.2.1 h15.2.2 cert15
  have h17 := superBatch_sound ⟨3881536,3879401729625700420121,15171747064290209⟩ [(4143680,70712879516,[(64,256)])] ⟨4143680,4141198398851012634587,15237100395313800⟩ h16.1 h16.2.1 h16.2.2 cert16
  have h18 := superBatch_sound ⟨4143680,4141198398851012634587,15237100395313800⟩ [(4927424,76704450828,[(80,204)])] ⟨4404800,4401578950603804452514,15298210969736606⟩ h17.1 h17.2.1 h17.2.2 cert17
  have h19 := superBatch_sound ⟨4404800,4401578950603804452514,15298210969736606⟩ [(4927424,76704450828,[(80,204)])] ⟨4665920,4663154215019811604488,15355801143241870⟩ h18.1 h18.2.1 h18.2.2 cert18
  have h20 := superBatch_sound ⟨4665920,4663154215019811604488,15355801143241870⟩ [(4927424,76704450828,[(72,227)])] ⟨4927424,4925518596671081295669,15410332451904049⟩ h19.1 h19.2.1 h19.2.2 cert19
  have h21 := superBatch_sound ⟨4927424,4925518596671081295669,15410332451904049⟩ [(5450816,80585386480,[(40,409)])] ⟨5189184,5186980663043749775293,15462092575142594⟩ h20.1 h20.2.1 h20.2.2 cert20
  have h22 := superBatch_sound ⟨5189184,5186980663043749775293,15462092575142594⟩ [(5450816,80585386480,[(56,292)])] ⟨5450816,5449236400283579016793,15511281438230621⟩ h21.1 h21.2.1 h21.2.2 cert21
  have h23 := superBatch_sound ⟨5450816,5449236400283579016793,15511281438230621⟩ [(5974080,85217694564,[(56,292)])] ⟨5712448,5709572036870291082482,15558163769528395⟩ h22.1 h22.2.1 h22.2.2 cert22
  have h24 := superBatch_sound ⟨5712448,5709572036870291082482,15558163769528395⟩ [(5974080,85217694564,[(112,146)])] ⟨5974080,5971331070837685620173,15602946227963604⟩ h23.1 h23.2.1 h23.2.2 cert23
  have h25 := superBatch_sound ⟨5974080,5971331070837685620173,15602946227963604⟩ [(6496832,87823931044,[(112,146)])] ⟨6235712,6232559805994413900730,15645808884190963⟩ h24.1 h24.2.1 h24.2.2 cert24
  have h26 := superBatch_sound ⟨6235712,6232559805994413900730,15645808884190963⟩ [(6496832,87823931044,[(96,170)])] ⟨6496832,6493140833450748772826,15686830791386924⟩ h25.1 h25.2.1 h25.2.2 cert25
  have h27 := superBatch_sound ⟨6496832,6493140833450748772826,15686830791386924⟩ [(7282752,93208997856,[(128,128)])] ⟨6758976,6756137025143607411066,15726387517831934⟩ h26.1 h26.2.1 h26.2.2 cert26
  have h28 := superBatch_sound ⟨6758976,6756137025143607411066,15726387517831934⟩ [(7282752,93208997856,[(88,186)])] ⟨7020864,7018711179723255752399,15764402406193445⟩ h27.1 h27.2.1 h27.2.2 cert27
  have h29 := superBatch_sound ⟨7020864,7018711179723255752399,15764402406193445⟩ [(7282752,93208997856,[(48,341)])] ⟨7282752,7280611764322308988623,15801024931630908⟩ h28.1 h28.2.1 h28.2.2 cert28
  have h30 := superBatch_sound ⟨7282752,7280611764322308988623,15801024931630908⟩ [(8067136,98753488708,[(80,204)])] ⟨7543872,7540957713812934840144,15836251697112844⟩ h29.1 h29.2.1 h29.2.2 cert29
  have h31 := superBatch_sound ⟨7543872,7540957713812934840144,15836251697112844⟩ [(8067136,98753488708,[(112,146)])] ⟨7805504,7802318093083899755687,15870345245235458⟩ h30.1 h30.2.1 h30.2.2 cert30
  have h32 := superBatch_sound ⟨7805504,7802318093083899755687,15870345245235458⟩ [(8067136,98753488708,[(112,146)])] ⟨8067136,8064262964006194926569,15903314644262415⟩ h31.1 h31.2.1 h31.2.2 cert31
  have h33 := superBatch_sound ⟨8067136,8064262964006194926569,15903314644262415⟩ [(9114048,103891794832,[(128,128)])] ⟨8329280,8326171295048502979807,15935293137844251⟩ h32.1 h32.2.1 h32.2.2 cert32
  have h34 := superBatch_sound ⟨8329280,8326171295048502979807,15935293137844251⟩ [(9114048,103891794832,[(128,128)])] ⟨8591424,8588661448441375932872,15966280616690975⟩ h33.1 h33.2.1 h33.2.2 cert33
  have h35 := superBatch_sound ⟨8591424,8588661448441375932872,15966280616690975⟩ [(9114048,103891794832,[(72,227)])] ⟨8852928,8850516461091130659590,15996264372124666⟩ h34.1 h34.2.1 h34.2.2 cert34
  have h36 := superBatch_sound ⟨8852928,8850516461091130659590,15996264372124666⟩ [(9114048,103891794832,[(96,170)])] ⟨9114048,9110662279803628073379,16025333079957517⟩ h35.1 h35.2.1 h35.2.2 cert35
  have h37 := superBatch_sound ⟨9114048,9110662279803628073379,16025333079957517⟩ [(10161088,109009999664,[(112,146)])] ⟨9375680,9373119021485845301015,16053635223243675⟩ h36.1 h36.2.1 h36.2.2 cert36
  have h38 := superBatch_sound ⟨9375680,9373119021485845301015,16053635223243675⟩ [(10161088,109009999664,[(128,128)])] ⟨9637824,9634796480025587339438,16081211477899102⟩ h37.1 h37.2.1 h37.2.2 cert37
  have h39 := superBatch_sound ⟨9637824,9634796480025587339438,16081211477899102⟩ [(10161088,109009999664,[(128,128)])] ⟨9899968,9896416927260074739650,16108047645906503⟩ h38.1 h38.2.1 h38.2.2 cert38
  have h40 := superBatch_sound ⟨9899968,9896416927260074739650,16108047645906503⟩ [(10161088,109009999664,[(192,85)])] ⟨10161088,10157163033734848457942,16134081644532716⟩ h39.1 h39.2.1 h39.2.2 cert39
  have h41 := superBatch_sound ⟨10161088,10157163033734848457942,16134081644532716⟩ [(10946752,112637936296,[(224,73)])] ⟨10422720,10418454910898344317148,16159504160745027⟩ h40.1 h40.2.1 h40.2.2 cert40
  have h42 := superBatch_sound ⟨10422720,10418454910898344317148,16159504160745027⟩ [(10946752,112637936296,[(176,93)])] ⟨10684608,10681300128690901335953,16184320323463977⟩ h41.1 h41.2.1 h41.2.2 cert41
  have h43 := superBatch_sound ⟨10684608,10681300128690901335953,16184320323463977⟩ [(10946752,112637936296,[(128,128)])] ⟨10946752,10943652615144671491547,16208558913712343⟩ h42.1 h42.2.1 h42.2.2 cert42
  have h44 := superBatch_sound ⟨10946752,10943652615144671491547,16208558913712343⟩ [(11992000,117932893868,[(128,128)])] ⟨11208896,11205938879153025084782,16232223871327385⟩ h43.1 h43.2.1 h43.2.2 cert43
  have h45 := superBatch_sound ⟨11208896,11205938879153025084782,16232223871327385⟩ [(11992000,117932893868,[(144,113)])] ⟨11469248,11465580913896802551063,16255185489403552⟩ h44.1 h44.2.1 h44.2.2 cert44
  have h46 := superBatch_sound ⟨11469248,11465580913896802551063,16255185489403552⟩ [(11992000,117932893868,[(96,170)])] ⟨11730368,11727162998650927899049,16277697157536289⟩ h45.1 h45.2.1 h45.2.2 cert45
  have h47 := superBatch_sound ⟨11730368,11727162998650927899049,16277697157536289⟩ [(11992000,117932893868,[(112,146)])] ⟨11992000,11989380935425444948453,16299755883698297⟩ h46.1 h46.2.1 h46.2.2 cert46
  have h48 := superBatch_sound ⟨11992000,11989380935425444948453,16299755883698297⟩ [(12254144,119544462968,[(128,128)])] ⟨12254144,12250645672932526510083,16321380288500251⟩ h47.1 h47.2.1 h47.2.2 cert47
  have h49 := superBatch_sound ⟨12254144,12250645672932526510083,16321380288500251⟩ [(13038784,123648592276,[(80,204)])] ⟨12515264,12512316403563260923549,16342465142386216⟩ h48.1 h48.2.1 h48.2.2 cert48
  have h50 := superBatch_sound ⟨12515264,12512316403563260923549,16342465142386216⟩ [(13038784,123648592276,[(88,186)])] ⟨12777152,12775222451517431649979,16363174698996203⟩ h49.1 h49.2.1 h49.2.2 cert49
  have h51 := superBatch_sound ⟨12777152,12775222451517431649979,16363174698996203⟩ [(13038784,123648592276,[(56,292)])] ⟨13038784,13035804617552358071325,16383444423714474⟩ h50.1 h50.2.1 h50.2.2 cert50
  have h52 := superBatch_sound ⟨13038784,13035804617552358071325,16383444423714474⟩ [(14603968,131014676072,[(144,113)])] ⟨13299136,13295018236532338972845,16403215193910386⟩ h51.1 h51.2.1 h51.2.2 cert51
  have h53 := superBatch_sound ⟨13299136,13295018236532338972845,16403215193910386⟩ [(14603968,131014676072,[(176,93)])] ⟨13561024,13556084671998757685096,16422715919227035⟩ h52.1 h52.2.1 h52.2.2 cert52
  have h54 := superBatch_sound ⟨13561024,13556084671998757685096,16422715919227035⟩ [(14603968,131014676072,[(192,85)])] ⟨13822144,13818148358260453826354,16441788067290748⟩ h53.1 h53.2.1 h53.2.2 cert53
  have h55 := superBatch_sound ⟨13822144,13818148358260453826354,16441788067290748⟩ [(14603968,131014676072,[(144,113)])] ⟨14082496,14078126788266090063486,16460448731332979⟩ h54.1 h54.2.1 h54.2.2 cert54
  have h56 := superBatch_sound ⟨14082496,14078126788266090063486,16460448731332979⟩ [(14603968,131014676072,[(192,85)])] ⟨14343616,14339386852256542764628,16478821088899126⟩ h55.1 h55.2.1 h55.2.2 cert55
  have h57 := superBatch_sound ⟨14343616,14339386852256542764628,16478821088899126⟩ [(14603968,131014676072,[(144,113)])] ⟨14603968,14600588258815765455011,16496809396416406⟩ h56.1 h56.2.1 h56.2.2 cert56
  have h58 := superBatch_sound ⟨14603968,14600588258815765455011,16496809396416406⟩ [(15126976,133396332600,[(160,102)])] ⟨14865088,14861660684224386045251,16514531500273856⟩ h57.1 h57.2.1 h57.2.2 cert57
  have h59 := superBatch_sound ⟨14865088,14861660684224386045251,16514531500273856⟩ [(15126976,133396332600,[(176,93)])] ⟨15126976,15122350389014244597674,16531995764009572⟩ h58.1 h58.2.1 h58.2.2 cert58
  have h60 := superBatch_sound ⟨15126976,15122350389014244597674,16531995764009572⟩ [(15388608,134455462744,[(224,73)])] ⟨15388608,15383594253692540572323,16549143619572588⟩ h59.1 h59.2.1 h59.2.2 cert59
  have h61 := superBatch_sound ⟨15388608,15383594253692540572323,16549143619572588⟩ [(16169408,138086171968,[(224,73)])] ⟨15650240,15645521005056572351506,16566002376637321⟩ h60.1 h60.2.1 h60.2.2 cert60
  have h62 := superBatch_sound ⟨15650240,15645521005056572351506,16566002376637321⟩ [(16169408,138086171968,[(208,78)])] ⟨15909824,15905655607015644848564,16582452904490981⟩ h61.1 h61.2.1 h61.2.2 cert61
  have h63 := superBatch_sound ⟨15909824,15905655607015644848564,16582452904490981⟩ [(16169408,138086171968,[(208,78)])] ⟨16169408,16164221057644626671520,16598637186454438⟩ h62.1 h62.2.1 h62.2.2 cert62
  have h64 := superBatch_sound ⟨16169408,16164221057644626671520,16598637186454438⟩ [(16691648,139683184960,[(240,68)])] ⟨16430528,16425346043640938104036,16614657192560681⟩ h63.1 h63.2.1 h63.2.2 cert63
  have h65 := superBatch_sound ⟨16430528,16425346043640938104036,16614657192560681⟩ [(16691648,139683184960,[(255,64)])] ⟨16691648,16686638208528276092894,16630424599412072⟩ h64.1 h64.2.1 h64.2.2 cert64
  have h66 := superBatch_sound ⟨16691648,16686638208528276092894,16630424599412072⟩ [(17214400,142017707424,[(224,73)])] ⟨16953280,16948825082705089965347,16645977450399379⟩ h65.1 h65.2.1 h65.2.2 cert65
  have h67 := superBatch_sound ⟨16953280,16948825082705089965347,16645977450399379⟩ [(17214400,142017707424,[(160,102)])] ⟨17214400,17209155047869720210227,16661262367883915⟩ h66.1 h66.2.1 h66.2.2 cert66
  have h68 := superBatch_sound ⟨17214400,17209155047869720210227,16661262367883915⟩ [(17997760,144958041240,[(160,102)])] ⟨17475520,17472039790444381536420,16676317169553693⟩ h67.1 h67.2.1 h67.2.2 cert67
  have h69 := superBatch_sound ⟨17475520,17472039790444381536420,16676317169553693⟩ [(17997760,144958041240,[(96,170)])] ⟨17736640,17733541107703628882074,16691148681562266⟩ h68.1 h68.2.1 h68.2.2 cert68
  have h70 := superBatch_sound ⟨17736640,17733541107703628882074,16691148681562266⟩ [(17997760,144958041240,[(96,170)])] ⟨17997760,17995508052986590564672,16705763430825980⟩ h69.1 h69.2.1 h69.2.2 cert69
  have h71 := superBatch_sound ⟨17997760,17995508052986590564672,16705763430825980⟩ [(18520512,147546949020,[(96,170)])] ⟨18258880,18255178882973780754573,16720167662167010⟩ h70.1 h70.2.1 h70.2.2 cert70
  have h72 := superBatch_sound ⟨18258880,18255178882973780754573,16720167662167010⟩ [(18520512,147546949020,[(112,146)])] ⟨18520512,18516041342075603317991,16734394999782265⟩ h71.1 h71.2.1 h71.2.2 cert71
  have h73 := superBatch_sound ⟨18520512,18516041342075603317991,16734394999782265⟩ [(19042752,149156438676,[(160,102)])] ⟨18781632,18778095647416311389620,16748395496164961⟩ h72.1 h72.2.1 h72.2.2 cert72
  have h74 := superBatch_sound ⟨18781632,18778095647416311389620,16748395496164961⟩ [(19042752,149156438676,[(160,102)])] ⟨19042752,19038859784341556379173,16762202681978027⟩ h73.1 h73.2.1 h73.2.2 cert73
  have h75 := superBatch_sound ⟨19042752,19038859784341556379173,16762202681978027⟩ [(20346816,153764486580,[(192,85)])] ⟨19303872,19299351221193713533419,16775821822853224⟩ h74.1 h74.2.1 h74.2.2 cert74
  have h76 := superBatch_sound ⟨19303872,19299351221193713533419,16775821822853224⟩ [(20346816,153764486580,[(144,113)])] ⟨19564224,19559413822128663506891,16789218717546896⟩ h75.1 h75.2.1 h75.2.2 cert75
  have h77 := superBatch_sound ⟨19564224,19559413822128663506891,16789218717546896⟩ [(20346816,153764486580,[(208,78)])] ⟨19823808,19819599577642755595700,16802399765006656⟩ h76.1 h76.2.1 h76.2.2 cert76
  have h78 := superBatch_sound ⟨19823808,19819599577642755595700,16802399765006656⟩ [(20346816,153764486580,[(176,93)])] ⟨20085696,20082157028052084681538,16815524045377171⟩ h77.1 h77.2.1 h77.2.2 cert77
  have h79 := superBatch_sound ⟨20085696,20082157028052084681538,16815524045377171⟩ [(20346816,153764486580,[(160,102)])] ⟨20346816,20342125084725898427443,16828440563205676⟩ h78.1 h78.2.1 h78.2.2 cert78
  have h80 := superBatch_sound ⟨20346816,20342125084725898427443,16828440563205676⟩ [(21647808,158913883072,[(208,78)])] ⟨20606400,20601298016979006422092,16841117832687101⟩ h79.1 h79.2.1 h79.2.2 cert79
  have h81 := superBatch_sound ⟨20606400,20601298016979006422092,16841117832687101⟩ [(21647808,158913883072,[(192,85)])] ⟨20867520,20862956353379152651012,16853710008747410⟩ h80.1 h80.2.1 h80.2.2 cert80
  have h82 := superBatch_sound ⟨20867520,20862956353379152651012,16853710008747410⟩ [(21647808,158913883072,[(208,78)])] ⟨21127104,21122448366570521934039,16866072891545598⟩ h81.1 h81.2.1 h81.2.2 cert81
  have h83 := superBatch_sound ⟨21127104,21122448366570521934039,16866072891545598⟩ [(21647808,158913883072,[(240,68)])] ⟨21388224,21383227143879887788183,16878356615889749⟩ h82.1 h82.2.1 h82.2.2 cert82
  have h84 := superBatch_sound ⟨21388224,21383227143879887788183,16878356615889749⟩ [(21647808,158913883072,[(208,78)])] ⟨21647808,21642758338297147394115,16890420327953223⟩ h83.1 h83.2.1 h83.2.2 cert83
  have h85 := superBatch_sound ⟨21647808,21642758338297147394115,16890420327953223⟩ [(22169024,160538621984,[(208,78)])] ⟨21907392,21903166613857265899020,16902340239907323⟩ h84.1 h84.2.1 h84.2.2 cert84
  have h86 := superBatch_sound ⟨21907392,21903166613857265899020,16902340239907323⟩ [(22169024,160538621984,[(112,146)])] ⟨22169024,22164771826089147892676,16914212125007356⟩ h85.1 h85.2.1 h85.2.2 cert85
  have h87 := superBatch_sound ⟨22169024,22164771826089147892676,16914212125007356⟩ [(24255936,166968955980,[(208,78)])] ⟨22428608,22422482312414436717344,16925853412711488⟩ h86.1 h86.2.1 h86.2.2 cert86
  have h88 := superBatch_sound ⟨22428608,22422482312414436717344,16925853412711488⟩ [(24255936,166968955980,[(255,64)])] ⟨22689728,22684060852677347614212,16937428436969849⟩ h87.1 h87.2.1 h87.2.2 cert87
  have h89 := superBatch_sound ⟨22689728,22684060852677347614212,16937428436969849⟩ [(24255936,166968955980,[(255,64)])] ⟨22950848,22945647611911988690961,16948871011685704⟩ h88.1 h88.2.1 h88.2.2 cert88
  have h90 := superBatch_sound ⟨22950848,22945647611911988690961,16948871011685704⟩ [(24255936,166968955980,[(224,73)])] ⟨23212480,23206918130016688388116,16960206191090017⟩ h89.1 h89.2.1 h89.2.2 cert89
  have h91 := superBatch_sound ⟨23212480,23206918130016688388116,16960206191090017⟩ [(24255936,166968955980,[(208,78)])] ⟨23472064,23467360788584217307153,16971327074103963⟩ h90.1 h90.2.1 h90.2.2 cert90
  have h92 := superBatch_sound ⟨23472064,23467360788584217307153,16971327074103963⟩ [(24255936,166968955980,[(224,73)])] ⟨23733696,23728041865494237320612,16982411936628602⟩ h91.1 h91.2.1 h91.2.2 cert91
  have h93 := superBatch_sound ⟨23733696,23728041865494237320612,16982411936628602⟩ [(24255936,166968955980,[(255,64)])] ⟨23994816,23989198152308233674065,16993353933166580⟩ h92.1 h92.2.1 h92.2.2 cert92
  have h94 := superBatch_sound ⟨23994816,23989198152308233674065,16993353933166580⟩ [(24255936,166968955980,[(255,64)])] ⟨24255936,24250895740389340546597,17004177497135676⟩ h93.1 h93.2.1 h93.2.2 cert93
  have h95 := superBatch_sound ⟨24255936,24250895740389340546597,17004177497135676⟩ [(24515520,168330991800,[(208,78)])] ⟨24515520,24510767893570481553533,17014822512616103⟩ h94.1 h94.2.1 h94.2.2 cert94
  have h96 := superBatch_sound ⟨24515520,24510767893570481553533,17014822512616103⟩ [(24777408,169420620456,[(176,93)])] ⟨24777408,24773730209566128702999,17025448396503595⟩ h95.1 h95.2.1 h95.2.2 cert95
  have h97 := superBatch_sound ⟨24777408,24773730209566128702999,17025448396503595⟩ [(25821120,173289772592,[(176,93)])] ⟨25039296,25034028610668627707020,17035962557101006⟩ h96.1 h96.2.1 h96.2.2 cert96
  have h98 := superBatch_sound ⟨25039296,25034028610668627707020,17035962557101006⟩ [(25821120,173289772592,[(208,78)])] ⟨25298880,25292083054371315835858,17046276252289290⟩ h97.1 h97.2.1 h97.2.2 cert97
  have h99 := superBatch_sound ⟨25298880,25292083054371315835858,17046276252289290⟩ [(25821120,173289772592,[(255,64)])] ⟨25560000,25553431375209140167191,17056544755863835⟩ h98.1 h98.2.1 h98.2.2 cert98
  have h100 := superBatch_sound ⟨25560000,25553431375209140167191,17056544755863835⟩ [(25821120,173289772592,[(255,64)])] ⟨25821120,25815038809773799509734,17066708888101946⟩ h99.1 h99.2.1 h99.2.2 cert99
  have h101 := superBatch_sound ⟨25821120,25815038809773799509734,17066708888101946⟩ [(27127232,176849087572,[(255,64)])] ⟨26082240,26075998591624151357288,17076770749379447⟩ h100.1 h100.2.1 h100.2.2 cert100
  have h102 := superBatch_sound ⟨26082240,26075998591624151357288,17076770749379447⟩ [(27127232,176849087572,[(255,64)])] ⟨26343360,26336701471692023931348,17086732377301078⟩ h101.1 h101.2.1 h101.2.2 cert101
  have h103 := superBatch_sound ⟨26343360,26336701471692023931348,17086732377301078⟩ [(27127232,176849087572,[(255,64)])] ⟨26604480,26599230651643691961035,17096595749177130⟩ h102.1 h102.2.1 h102.2.2 cert102
  have h104 := superBatch_sound ⟨26604480,26599230651643691961035,17096595749177130⟩ [(27127232,176849087572,[(255,64)])] ⟨26865600,26859499308601463820816,17106362784379093⟩ h103.1 h103.2.1 h103.2.2 cert103
  have h105 := superBatch_sound ⟨26865600,26859499308601463820816,17106362784379093⟩ [(27127232,176849087572,[(224,73)])] ⟨27127232,27122294297925112752041,17116054220774160⟩ h104.1 h104.2.1 h104.2.2 cert104
  have h106 := superBatch_sound ⟨27127232,27122294297925112752041,17116054220774160⟩ [(27910080,179319467044,[(208,78)])] ⟨27386816,27380716802590774431567,17125577856320644⟩ h105.1 h105.2.1 h105.2.2 cert105
  have h107 := superBatch_sound ⟨27386816,27380716802590774431567,17125577856320644⟩ [(27910080,179319467044,[(224,73)])] ⟨27648448,27643342999542370259635,17135085722829231⟩ h106.1 h106.2.1 h106.2.2 cert106
  have h108 := superBatch_sound ⟨27648448,27643342999542370259635,17135085722829231⟩ [(27910080,179319467044,[(224,73)])] ⟨27910080,27904691781690683225085,17144504040561593⟩ h107.1 h107.2.1 h107.2.2 cert107
  have h109 := superBatch_sound ⟨27910080,27904691781690683225085,17144504040561593⟩ [(29215168,182776196120,[(224,73)])] ⟨28171712,28166509151996434893830,17153834480601307⟩ h108.1 h108.2.1 h108.2.2 cert108
  have h110 := superBatch_sound ⟨28171712,28166509151996434893830,17153834480601307⟩ [(29215168,182776196120,[(208,78)])] ⟨28431296,28426031167103271463744,17163006636980825⟩ h109.1 h109.2.1 h109.2.2 cert109
  have h111 := superBatch_sound ⟨28431296,28426031167103271463744,17163006636980825⟩ [(29215168,182776196120,[(224,73)])] ⟨28692928,28688421579296139745478,17172166807983561⟩ h110.1 h110.2.1 h110.2.2 cert110
  have h112 := superBatch_sound ⟨28692928,28688421579296139745478,17172166807983561⟩ [(29215168,182776196120,[(240,68)])] ⟨28954048,28948546753221421159318,17181226148291368⟩ h111.1 h111.2.1 h111.2.2 cert111
  have h113 := superBatch_sound ⟨28954048,28948546753221421159318,17181226148291368⟩ [(29215168,182776196120,[(255,64)])] ⟨29215168,29209014707231772881163,17190204153248854⟩ h112.1 h112.2.1 h112.2.2 cert112
  have h114 := superBatch_sound ⟨29215168,29209014707231772881163,17190204153248854⟩ [(30782400,188658943196,[(255,64)])] ⟨29476288,29469497564226206219973,17199102270334937⟩ h113.1 h113.2.1 h113.2.2 cert113
  have h115 := superBatch_sound ⟨29476288,29469497564226206219973,17199102270334937⟩ [(30782400,188658943196,[(255,64)])] ⟨29737408,29732144960532218733663,17207921908732419⟩ h114.1 h114.2.1 h114.2.2 cert114
  have h116 := superBatch_sound ⟨29737408,29732144960532218733663,17207921908732419⟩ [(30782400,188658943196,[(255,64)])] ⟨29998528,29993687407177373168763,17216664440663890⟩ h115.1 h115.2.1 h115.2.2 cert115
  have h117 := superBatch_sound ⟨29998528,29993687407177373168763,17216664440663890⟩ [(30782400,188658943196,[(160,102)])] ⟨30259648,30256015520170128668633,17225331202657063⟩ h116.1 h116.2.1 h116.2.2 cert116
  have h118 := superBatch_sound ⟨30259648,30256015520170128668633,17225331202657063⟩ [(30782400,188658943196,[(112,146)])] ⟨30521280,30517148244708479192829,17233940272136226⟩ h117.1 h117.2.1 h117.2.2 cert117
  have h119 := superBatch_sound ⟨30521280,30517148244708479192829,17233940272136226⟩ [(30782400,188658943196,[(80,204)])] ⟨30782400,30779548302137864908746,17242459224970897⟩ h118.1 h118.2.1 h118.2.2 cert118
  have h120 := superBatch_sound ⟨30782400,30779548302137864908746,17242459224970897⟩ [(31044032,189488641352,[(56,292)])] ⟨31044032,31041008300658479263831,17250922710678023⟩ h119.1 h119.2.1 h119.2.2 cert119
  have h121 := superBatch_sound ⟨31044032,31041008300658479263831,17250922710678023⟩ [(32088256,192715245292,[(144,113)])] ⟨31304384,31300077320429678307007,17259274278535154⟩ h120.1 h120.2.1 h120.2.2 cert120
  have h122 := superBatch_sound ⟨31304384,31300077320429678307007,17259274278535154⟩ [(32088256,192715245292,[(192,85)])] ⟨31565504,31560203462438469564329,17267581005656812⟩ h121.1 h121.2.1 h121.2.2 cert121
  have h123 := superBatch_sound ⟨31565504,31560203462438469564329,17267581005656812⟩ [(32088256,192715245292,[(240,68)])] ⟨31826624,31821369827898206763780,17275819299139501⟩ h122.1 h122.2.1 h122.2.2 cert122
  have h124 := superBatch_sound ⟨31826624,31821369827898206763780,17275819299139501⟩ [(32088256,192715245292,[(224,73)])] ⟨32088256,32083074929714622271323,17284006233446227⟩ h123.1 h123.2.1 h123.2.2 cert123
  have h125 := superBatch_sound ⟨32088256,32083074929714622271323,17284006233446227⟩ [(32870848,194656059692,[(208,78)])] ⟨32347840,32342845768029027626705,17292063375975713⟩ h124.1 h124.2.1 h124.2.2 cert124
  have h126 := superBatch_sound ⟨32347840,32342845768029027626705,17292063375975713⟩ [(32870848,194656059692,[(176,93)])] ⟨32609728,32605643394594345524516,17300126775741231⟩ h125.1 h125.2.1 h125.2.2 cert125
  have h127 := superBatch_sound ⟨32609728,32605643394594345524516,17300126775741231⟩ [(32870848,194656059692,[(192,85)])] ⟨32870848,32865811421852990723794,17308102312930125⟩ h126.1 h126.2.1 h126.2.2 cert126
  have h128 := superBatch_sound ⟨32870848,32865811421852990723794,17308102312930125⟩ [(33654464,196897700324,[(192,85)])] ⟨33131968,33127535807982591998627,17316014743899610⟩ h127.1 h127.2.1 h127.2.2 cert127
  have h129 := superBatch_sound ⟨33131968,33127535807982591998627,17316014743899610⟩ [(33654464,196897700324,[(144,113)])] ⟨33392320,33389032837471676334546,17323842060426619⟩ h128.1 h128.2.1 h128.2.2 cert128
  have h130 := superBatch_sound ⟨33392320,33389032837471676334546,17323842060426619⟩ [(33654464,196897700324,[(128,128)])] ⟨33654464,33650301136262364094256,17331661834033690⟩ h129.1 h129.2.1 h129.2.2 cert129
  have h131 := superBatch_sound ⟨33654464,33650301136262364094256,17331661834033690⟩ [(34178240,198565414412,[(112,146)])] ⟨33916096,33913004257783316377170,17339405836972857⟩ h130.1 h130.2.1 h130.2.2 cert130
  have h132 := superBatch_sound ⟨33916096,33913004257783316377170,17339405836972857⟩ [(34178240,198565414412,[(128,128)])] ⟨34178240,34172511945005833809919,17347105311278378⟩ h131.1 h131.2.1 h131.2.2 cert131
  have h133 := superBatch_sound ⟨34178240,34172511945005833809919,17347105311278378⟩ [(37311680,206829818016,[(255,64)])] ⟨34439360,34431509984761606231838,17354716223379204⟩ h132.1 h132.2.1 h132.2.2 cert132
  have h134 := superBatch_sound ⟨34439360,34431509984761606231838,17354716223379204⟩ [(37311680,206829818016,[(255,64)])] ⟨34700480,34692131062037844783477,17362269646763048⟩ h133.1 h133.2.1 h133.2.2 cert133
  have h135 := superBatch_sound ⟨34700480,34692131062037844783477,17362269646763048⟩ [(37311680,206829818016,[(255,64)])] ⟨34961600,34954029102474821723283,17369766443400522⟩ h134.1 h134.2.1 h134.2.2 cert134
  have h136 := superBatch_sound ⟨34961600,34954029102474821723283,17369766443400522⟩ [(37311680,206829818016,[(255,64)])] ⟨35222720,35214163416738351355372,17377207456020166⟩ h135.1 h135.2.1 h135.2.2 cert135
  have h137 := superBatch_sound ⟨35222720,35214163416738351355372,17377207456020166⟩ [(37311680,206829818016,[(255,64)])] ⟨35483840,35475312234012302253636,17384593508676941⟩ h136.1 h136.2.1 h136.2.2 cert136
  have h138 := superBatch_sound ⟨35483840,35475312234012302253636,17384593508676941⟩ [(37311680,206829818016,[(255,64)])] ⟨35744960,35736954284822004461365,17391925407299916⟩ h137.1 h137.2.1 h137.2.2 cert137
  have h139 := superBatch_sound ⟨35744960,35736954284822004461365,17391925407299916⟩ [(37311680,206829818016,[(255,64)])] ⟨36006080,35997488597640400154445,17399203940219957⟩ h138.1 h138.2.1 h138.2.2 cert138
  have h140 := superBatch_sound ⟨36006080,35997488597640400154445,17399203940219957⟩ [(37311680,206829818016,[(255,64)])] ⟨36267200,36258966846764456313331,17406429878678421⟩ h139.1 h139.2.1 h139.2.2 cert139
  have h141 := superBatch_sound ⟨36267200,36258966846764456313331,17406429878678421⟩ [(37311680,206829818016,[(255,64)])] ⟨36528320,36520379028668427437075,17413603977317570⟩ h140.1 h140.2.1 h140.2.2 cert140
  have h142 := superBatch_sound ⟨36528320,36520379028668427437075,17413603977317570⟩ [(37311680,206829818016,[(255,64)])] ⟨36789440,36781097490399463382837,17420726974653510⟩ h141.1 h141.2.1 h141.2.2 cert141
  have h143 := superBatch_sound ⟨36789440,36781097490399463382837,17420726974653510⟩ [(37311680,206829818016,[(255,64)])] ⟨37050560,37041347380744891345644,17427799593532415⟩ h142.1 h142.2.1 h142.2.2 cert142
  have h144 := superBatch_sound ⟨37050560,37041347380744891345644,17427799593532415⟩ [(37311680,206829818016,[(255,64)])] ⟨37311680,37302660791342602530067,17434822541570743⟩ h143.1 h143.2.1 h143.2.2 cert143
  have h145 := superBatch_sound ⟨37311680,37302660791342602530067,17434822541570743⟩ [(40184768,215274440100,[(255,64)])] ⟨37572800,37564480472679480010813,17441796511580074⟩ h144.1 h144.2.1 h144.2.2 cert144
  have h146 := superBatch_sound ⟨37572800,37564480472679480010813,17441796511580074⟩ [(40184768,215274440100,[(255,64)])] ⟨37833920,37825165847442112220511,17448722181977260⟩ h145.1 h145.2.1 h145.2.2 cert145
  have h147 := superBatch_sound ⟨37833920,37825165847442112220511,17448722181977260⟩ [(40184768,215274440100,[(255,64)])] ⟨38095040,38086041736075459259927,17455600217180466⟩ h146.1 h146.2.1 h146.2.2 cert146
  have h148 := superBatch_sound ⟨38095040,38086041736075459259927,17455600217180466⟩ [(40184768,215274440100,[(255,64)])] ⟨38356160,38348975313607185875947,17462431267991668⟩ h147.1 h147.2.1 h147.2.2 cert147
  have h149 := superBatch_sound ⟨38356160,38348975313607185875947,17462431267991668⟩ [(40184768,215274440100,[(255,64)])] ⟨38617280,38609356593124271755713,17469215971966193⟩ h148.1 h148.2.1 h148.2.2 cert148
  have h150 := superBatch_sound ⟨38617280,38609356593124271755713,17469215971966193⟩ [(40184768,215274440100,[(255,64)])] ⟨38878400,38872337451490237882254,17475954953769799⟩ h149.1 h149.2.1 h149.2.2 cert149
  have h151 := superBatch_sound ⟨38878400,38872337451490237882254,17475954953769799⟩ [(40184768,215274440100,[(255,64)])] ⟨39139520,39133234386879126398724,17482648825523801⟩ h150.1 h150.2.1 h150.2.2 cert150
  have h152 := superBatch_sound ⟨39139520,39133234386879126398724,17482648825523801⟩ [(40184768,215274440100,[(224,73)])] ⟨39401152,39396171819726334359969,17489311181764368⟩ h151.1 h151.2.1 h151.2.2 cert151
  have h153 := superBatch_sound ⟨39401152,39396171819726334359969,17489311181764368⟩ [(40184768,215274440100,[(144,113)])] ⟨39661504,39657984116798664873120,17495897172025526⟩ h152.1 h152.2.1 h152.2.2 cert152
  have h154 := superBatch_sound ⟨39661504,39657984116798664873120,17495897172025526⟩ [(40184768,215274440100,[(128,128)])] ⟨39923648,39919492424650488081367,17502484957349639⟩ h153.1 h153.2.1 h153.2.2 cert153
  have h155 := superBatch_sound ⟨39923648,39919492424650488081367,17502484957349639⟩ [(40184768,215274440100,[(192,85)])] ⟨40184768,40179803615714502305290,17509004145671953⟩ h154.1 h154.2.1 h154.2.2 cert154
  have h156 := superBatch_sound ⟨40184768,40179803615714502305290,17509004145671953⟩ [(40445120,216178998240,[(144,113)])] ⟨40445120,40440823883005243936141,17515462120783735⟩ h155.1 h155.2.1 h155.2.2 cert155
  have h157 := superBatch_sound ⟨40445120,40440823883005243936141,17515462120783735⟩ [(41749184,218986247640,[(176,93)])] ⟨40707008,40701677729117620076263,17521916391689534⟩ h156.1 h156.2.1 h156.2.2 cert156
  have h158 := superBatch_sound ⟨40707008,40701677729117620076263,17521916391689534⟩ [(41749184,218986247640,[(144,113)])] ⟨40967360,40962363758685994458994,17528291779424058⟩ h157.1 h157.2.1 h157.2.2 cert157
  have h159 := superBatch_sound ⟨40967360,40962363758685994458994,17528291779424058⟩ [(41749184,218986247640,[(192,85)])] ⟨41228480,41224494912457403743788,17534645407020414⟩ h158.1 h158.2.1 h158.2.2 cert158
  have h160 := superBatch_sound ⟨41228480,41224494912457403743788,17534645407020414⟩ [(41749184,218986247640,[(208,78)])] ⟨41488064,41482792154059833615958,17540921898757295⟩ h159.1 h159.2.1 h159.2.2 cert159
  have h161 := superBatch_sound ⟨41488064,41482792154059833615958,17540921898757295⟩ [(41749184,218986247640,[(240,68)])] ⟨41749184,41742883654958478248497,17547196033552061⟩ h160.1 h160.2.1 h160.2.2 cert160
  have h162 := superBatch_sound ⟨41749184,41742883654958478248497,17547196033552061⟩ [(43577024,223619248872,[(255,64)])] ⟨42010304,42002821861829093087207,17553431048893677⟩ h161.1 h161.2.1 h161.2.2 cert161
  have h163 := superBatch_sound ⟨42010304,42002821861829093087207,17553431048893677⟩ [(43577024,223619248872,[(255,64)])] ⟨42271424,42265117279690562225820,17559627429582190⟩ h162.1 h162.2.1 h162.2.2 cert162
  have h164 := superBatch_sound ⟨42271424,42265117279690562225820,17559627429582190⟩ [(43577024,223619248872,[(255,64)])] ⟨42532544,42527013059876803644612,17565785651462169⟩ h163.1 h163.2.1 h163.2.2 cert163
  have h165 := superBatch_sound ⟨42532544,42527013059876803644612,17565785651462169⟩ [(43577024,223619248872,[(255,64)])] ⟨42793664,42787419320738239094277,17571906181640838⟩ h164.1 h164.2.1 h164.2.2 cert164
  have h166 := superBatch_sound ⟨42793664,42787419320738239094277,17571906181640838⟩ [(43577024,223619248872,[(255,64)])] ⟨43054784,43046492281908943952726,17577989478700687⟩ h165.1 h165.2.1 h165.2.2 cert165
  have h167 := superBatch_sound ⟨43054784,43046492281908943952726,17577989478700687⟩ [(43577024,223619248872,[(255,64)])] ⟨43315904,43307887366341911193008,17584035992905649⟩ h166.1 h166.2.1 h166.2.2 cert166
  have h168 := superBatch_sound ⟨43315904,43307887366341911193008,17584035992905649⟩ [(43577024,223619248872,[(255,64)])] ⟨43577024,43570849639458287434196,17590046166401091⟩ h167.1 h167.2.1 h167.2.2 cert167
  have h169 := superBatch_sound ⟨43577024,43570849639458287434196,17590046166401091⟩ [(46187456,230017698060,[(255,64)])] ⟨43838144,43829855206929557109208,17596020433407823⟩ h168.1 h168.2.1 h168.2.2 cert168
  have h170 := superBatch_sound ⟨43838144,43829855206929557109208,17596020433407823⟩ [(46187456,230017698060,[(255,64)])] ⟨44099264,44091148120138539737649,17601959220410348⟩ h169.1 h169.2.1 h169.2.2 cert169
  have h171 := superBatch_sound ⟨44099264,44091148120138539737649,17601959220410348⟩ [(46187456,230017698060,[(255,64)])] ⟨44360384,44352194526862848527199,17607862946339575⟩ h170.1 h170.2.1 h170.2.2 cert170
  have h172 := superBatch_sound ⟨44360384,44352194526862848527199,17607862946339575⟩ [(46187456,230017698060,[(255,64)])] ⟨44621504,44614208892892397392053,17613732022750115⟩ h171.1 h171.2.1 h171.2.2 cert171
  have h173 := superBatch_sound ⟨44621504,44614208892892397392053,17613732022750115⟩ [(46187456,230017698060,[(255,64)])] ⟨44882624,44875235527350310272672,17619566853992478⟩ h172.1 h172.2.1 h172.2.2 cert172
  have h174 := superBatch_sound ⟨44882624,44875235527350310272672,17619566853992478⟩ [(46187456,230017698060,[(255,64)])] ⟨45143744,45136718447435283068641,17625367837380211⟩ h173.1 h173.2.1 h173.2.2 cert173
  have h175 := superBatch_sound ⟨45143744,45136718447435283068641,17625367837380211⟩ [(46187456,230017698060,[(255,64)])] ⟨45404864,45399415469543059510005,17631135363352268⟩ h174.1 h174.2.1 h174.2.2 cert174
  have h176 := superBatch_sound ⟨45404864,45399415469543059510005,17631135363352268⟩ [(46187456,230017698060,[(208,78)])] ⟨45664448,45659746516531953252597,17636836179523085⟩ h175.1 h175.2.1 h175.2.2 cert175
  have h177 := superBatch_sound ⟨45664448,45659746516531953252597,17636836179523085⟩ [(46187456,230017698060,[(176,93)])] ⟨45926336,45922525660201108680060,17642554849075712⟩ h176.1 h176.2.1 h176.2.2 cert176
  have h178 := superBatch_sound ⟨45926336,45922525660201108680060,17642554849075712⟩ [(46187456,230017698060,[(160,102)])] ⟨46187456,46182354500957378584168,17648224373560800⟩ h177.1 h177.2.1 h177.2.2 cert177
  have h179 := superBatch_sound ⟨46187456,46182354500957378584168,17648224373560800⟩ [(46710720,231620256236,[(224,73)])] ⟨46449088,46443414120069520177379,17653872958549237⟩ h178.1 h178.2.1 h178.2.2 cert178
  have h180 := superBatch_sound ⟨46449088,46443414120069520177379,17653872958549237⟩ [(46710720,231620256236,[(224,73)])] ⟨46710720,46706093239609111564683,17659489816156197⟩ h179.1 h179.2.1 h179.2.2 cert179
  have h181 := superBatch_sound ⟨46710720,46706093239609111564683,17659489816156197⟩ [(48278464,234970933668,[(192,85)])] ⟨46971840,46966665331584663197330,17665064400719268⟩ h180.1 h180.2.1 h180.2.2 cert180
  have h182 := superBatch_sound ⟨46971840,46966665331584663197330,17665064400719268⟩ [(48278464,234970933668,[(224,73)])] ⟨47233472,47227990943334727267938,17670618921316256⟩ h181.1 h181.2.1 h181.2.2 cert181
  have h183 := superBatch_sound ⟨47233472,47227990943334727267938,17670618921316256⟩ [(48278464,234970933668,[(224,73)])] ⟨47495104,47489911035309937012120,17676142759561459⟩ h182.1 h182.2.1 h182.2.2 cert182
  have h184 := superBatch_sound ⟨47495104,47489911035309937012120,17676142759561459⟩ [(48278464,234970933668,[(240,68)])] ⟨47756224,47749702830350365818671,17681625531505741⟩ h183.1 h183.2.1 h183.2.2 cert183
  have h185 := superBatch_sound ⟨47756224,47749702830350365818671,17681625531505741⟩ [(48278464,234970933668,[(255,64)])] ⟨48017344,48010406086521375710945,17687078406506191⟩ h184.1 h184.2.1 h184.2.2 cert184
  have h186 := superBatch_sound ⟨48017344,48010406086521375710945,17687078406506191⟩ [(48278464,234970933668,[(255,64)])] ⟨48278464,48270358214573438906145,17692501708843991⟩ h185.1 h185.2.1 h185.2.2 cert185
  have h187 := superBatch_sound ⟨48278464,48270358214573438906145,17692501708843991⟩ [(49845184,239749495980,[(255,64)])] ⟨48539584,48531929288139031214673,17697895757553462⟩ h186.1 h186.2.1 h186.2.2 cert186
  have h188 := superBatch_sound ⟨48539584,48531929288139031214673,17697895757553462⟩ [(49845184,239749495980,[(255,64)])] ⟨48800704,48791278778333882754859,17703260866533942⟩ h187.1 h187.2.1 h187.2.2 cert187
  have h189 := superBatch_sound ⟨48800704,48791278778333882754859,17703260866533942⟩ [(49845184,239749495980,[(255,64)])] ⟨49061824,49053132307956866093922,17708597344659364⟩ h188.1 h188.2.1 h188.2.2 cert188
  have h190 := superBatch_sound ⟨49061824,49053132307956866093922,17708597344659364⟩ [(49845184,239749495980,[(255,64)])] ⟨49322944,49314214507959876436615,17713905495884979⟩ h189.1 h189.2.1 h189.2.2 cert189
  have h191 := superBatch_sound ⟨49322944,49314214507959876436615,17713905495884979⟩ [(49845184,239749495980,[(255,64)])] ⟨49584064,49577553899160328088784,17719185619351253⟩ h190.1 h190.2.1 h190.2.2 cert190
  have h192 := superBatch_sound ⟨49584064,49577553899160328088784,17719185619351253⟩ [(49845184,239749495980,[(255,64)])] ⟨49845184,49838596791784792739071,17724438009485006⟩ h191.1 h191.2.1 h191.2.2 cert191
  have h193 := superBatch_sound ⟨49845184,49838596791784792739071,17724438009485006⟩ [(52978624,245913661144,[(255,64)])] ⟨50106304,50099823174063865051124,17729662956097924⟩ h192.1 h192.2.1 h192.2.2 cert192
  have h194 := superBatch_sound ⟨50106304,50099823174063865051124,17729662956097924⟩ [(52978624,245913661144,[(255,64)])] ⟨50367424,50360878189805570377595,17734860744482534⟩ h193.1 h193.2.1 h193.2.2 cert193
  have h195 := superBatch_sound ⟨50367424,50360878189805570377595,17734860744482534⟩ [(52978624,245913661144,[(255,64)])] ⟨50628544,50622382041985495892611,17740031655505658⟩ h194.1 h194.2.1 h194.2.2 cert194
  have h196 := superBatch_sound ⟨50628544,50622382041985495892611,17740031655505658⟩ [(52978624,245913661144,[(255,64)])] ⟨50889664,50884228063849218878191,17745175965699505⟩ h195.1 h195.2.1 h195.2.2 cert195
  have h197 := superBatch_sound ⟨50889664,50884228063849218878191,17745175965699505⟩ [(52978624,245913661144,[(255,64)])] ⟨51150784,51143611920867227252049,17750293947350373⟩ h196.1 h196.2.1 h196.2.2 cert196
  have h198 := superBatch_sound ⟨51150784,51143611920867227252049,17750293947350373⟩ [(52978624,245913661144,[(255,64)])] ⟨51411904,51405697839954858789526,17755385868585178⟩ h197.1 h197.2.1 h197.2.2 cert197
  have h199 := superBatch_sound ⟨51411904,51405697839954858789526,17755385868585178⟩ [(52978624,245913661144,[(255,64)])] ⟨51673024,51666047283473937419670,17760451993455694⟩ h198.1 h198.2.1 h198.2.2 cert198
  have h200 := superBatch_sound ⟨51673024,51666047283473937419670,17760451993455694⟩ [(52978624,245913661144,[(255,64)])] ⟨51934144,51928353667134498086586,17765492582020754⟩ h199.1 h199.2.1 h199.2.2 cert199
  have h201 := superBatch_sound ⟨51934144,51928353667134498086586,17765492582020754⟩ [(52978624,245913661144,[(255,64)])] ⟨52195264,52189419473613243701353,17770507890426326⟩ h200.1 h200.2.1 h200.2.2 cert200
  have h202 := superBatch_sound ⟨52195264,52189419473613243701353,17770507890426326⟩ [(52978624,245913661144,[(255,64)])] ⟨52456384,52449883519062340513522,17775498170983647⟩ h201.1 h201.2.1 h201.2.2 cert201
  have h203 := superBatch_sound ⟨52456384,52449883519062340513522,17775498170983647⟩ [(52978624,245913661144,[(255,64)])] ⟨52717504,52711007171331992855128,17780463672245373⟩ h202.1 h202.2.1 h202.2.2 cert202
  have h204 := superBatch_sound ⟨52717504,52711007171331992855128,17780463672245373⟩ [(52978624,245913661144,[(255,64)])] ⟨52978624,52971990093274430130855,17785404639079865⟩ h203.1 h203.2.1 h203.2.2 cert203
  have h205 := superBatch_sound ⟨52978624,52971990093274430130855,17785404639079865⟩ [(56112064,252095155008,[(255,64)])] ⟨53239744,53233187618070458242533,17790321312743643⟩ h204.1 h204.2.1 h204.2.2 cert204
  have h206 := superBatch_sound ⟨53239744,53233187618070458242533,17790321312743643⟩ [(56112064,252095155008,[(255,64)])] ⟨53500864,53493656310820297967365,17795213930952082⟩ h205.1 h205.2.1 h205.2.2 cert205
  have h207 := superBatch_sound ⟨53500864,53493656310820297967365,17795213930952082⟩ [(56112064,252095155008,[(255,64)])] ⟨53761984,53754392508245195917234,17800082727948374⟩ h206.1 h206.2.1 h206.2.2 cert206
  have h208 := superBatch_sound ⟨53761984,53754392508245195917234,17800082727948374⟩ [(56112064,252095155008,[(255,64)])] ⟨54023104,54015733946873345705583,17804927934570821⟩ h207.1 h207.2.1 h207.2.2 cert207
  have h209 := superBatch_sound ⟨54023104,54015733946873345705583,17804927934570821⟩ [(56112064,252095155008,[(255,64)])] ⟨54284224,54275543565049568246894,17809749778318501⟩ h208.1 h208.2.1 h208.2.2 cert208
  have h210 := superBatch_sound ⟨54284224,54275543565049568246894,17809749778318501⟩ [(56112064,252095155008,[(255,64)])] ⟨54545344,54536135938540981997948,17814548483415373⟩ h209.1 h209.2.1 h209.2.2 cert209
  have h211 := superBatch_sound ⟨54545344,54536135938540981997948,17814548483415373⟩ [(56112064,252095155008,[(255,64)])] ⟨54806464,54797261480815666642740,17819324270872844⟩ h210.1 h210.2.1 h210.2.2 cert210
  have h212 := superBatch_sound ⟨54806464,54797261480815666642740,17819324270872844⟩ [(56112064,252095155008,[(255,64)])] ⟨55067584,55058581892134214845382,17824077358550838⟩ h211.1 h211.2.1 h211.2.2 cert211
  have h213 := superBatch_sound ⟨55067584,55058581892134214845382,17824077358550838⟩ [(56112064,252095155008,[(255,64)])] ⟨55328704,55319543750744923471739,17828807961217436⟩ h212.1 h212.2.1 h212.2.2 cert212
  have h214 := superBatch_sound ⟨55328704,55319543750744923471739,17828807961217436⟩ [(56112064,252095155008,[(255,64)])] ⟨55589824,55579522625284649718954,17833516290607110⟩ h213.1 h213.2.1 h213.2.2 cert213
  have h215 := superBatch_sound ⟨55589824,55579522625284649718954,17833516290607110⟩ [(56112064,252095155008,[(255,64)])] ⟨55850944,55842495064178440899277,17838202555477577⟩ h214.1 h214.2.1 h214.2.2 cert214
  have h216 := superBatch_sound ⟨55850944,55842495064178440899277,17838202555477577⟩ [(56112064,252095155008,[(255,64)])] ⟨56112064,56103770425048794611056,17842866961665347⟩ h215.1 h215.2.1 h215.2.2 cert215
  have h217 := superBatch_sound ⟨56112064,56103770425048794611056,17842866961665347⟩ [(59245504,260207066052,[(255,64)])] ⟨56373184,56365292084443703611085,17847509712139969⟩ h216.1 h216.2.1 h216.2.2 cert216
  have h218 := superBatch_sound ⟨56373184,56365292084443703611085,17847509712139969⟩ [(59245504,260207066052,[(255,64)])] ⟨56634304,56625043330177427315892,17852131007057044⟩ h217.1 h217.2.1 h217.2.2 cert217
  have h219 := superBatch_sound ⟨56634304,56625043330177427315892,17852131007057044⟩ [(59245504,260207066052,[(255,64)])] ⟨56895424,56888092974001644108549,17856731043809983⟩ h218.1 h218.2.1 h218.2.2 cert218
  have h220 := superBatch_sound ⟨56895424,56888092974001644108549,17856731043809983⟩ [(59245504,260207066052,[(255,64)])] ⟨57156544,57149388862855995882377,17861310017080594⟩ h219.1 h219.2.1 h219.2.2 cert219
  have h221 := superBatch_sound ⟨57156544,57149388862855995882377,17861310017080594⟩ [(59245504,260207066052,[(255,64)])] ⟨57417664,57411609039183282063893,17865868118888542⟩ h220.1 h220.2.1 h220.2.2 cert220
  have h222 := superBatch_sound ⟨57417664,57411609039183282063893,17865868118888542⟩ [(59245504,260207066052,[(255,64)])] ⟨57678784,57671912615455472414613,17870405538639661⟩ h221.1 h221.2.1 h221.2.2 cert221
  have h223 := superBatch_sound ⟨57678784,57671912615455472414613,17870405538639661⟩ [(59245504,260207066052,[(255,64)])] ⟨57939904,57931888972973300194712,17874922463173160⟩ h222.1 h222.2.1 h222.2.2 cert222
  have h224 := superBatch_sound ⟨57939904,57931888972973300194712,17874922463173160⟩ [(59245504,260207066052,[(255,64)])] ⟨58201024,58192771073572219497169,17879419076807823⟩ h223.1 h223.2.1 h223.2.2 cert223
  have h225 := superBatch_sound ⟨58201024,58192771073572219497169,17879419076807823⟩ [(59245504,260207066052,[(255,64)])] ⟨58462144,58453700718373857507484,17883895561387116⟩ h224.1 h224.2.1 h224.2.2 cert224
  have h226 := superBatch_sound ⟨58462144,58453700718373857507484,17883895561387116⟩ [(59245504,260207066052,[(255,64)])] ⟨58723264,58715375188307872681236,17888352096323303⟩ h225.1 h225.2.1 h225.2.2 cert225
  have h227 := superBatch_sound ⟨58723264,58715375188307872681236,17888352096323303⟩ [(59245504,260207066052,[(255,64)])] ⟨58984384,58977365072620246235491,17892788858640621⟩ h226.1 h226.2.1 h226.2.2 cert226
  have h228 := superBatch_sound ⟨58984384,58977365072620246235491,17892788858640621⟩ [(59245504,260207066052,[(255,64)])] ⟨59245504,59236986176434862104348,17897206023017464⟩ h227.1 h227.2.1 h227.2.2 cert227
  have h229 := superBatch_sound ⟨59245504,59236986176434862104348,17897206023017464⟩ [(62378944,266237453652,[(255,64)])] ⟨59506624,59497548340576795609235,17901603761827638⟩ h228.1 h228.2.1 h228.2.2 cert228
  have h230 := superBatch_sound ⟨59506624,59497548340576795609235,17901603761827638⟩ [(62378944,266237453652,[(255,64)])] ⟨59767744,59758783042667010964744,17905982245180726⟩ h229.1 h229.2.1 h229.2.2 cert229
  have h231 := superBatch_sound ⟨59767744,59758783042667010964744,17905982245180726⟩ [(62378944,266237453652,[(255,64)])] ⟨60028864,60020242657781570471096,17910341640961581⟩ h230.1 h230.2.1 h230.2.2 cert230
  have h232 := superBatch_sound ⟨60028864,60020242657781570471096,17910341640961581⟩ [(62378944,266237453652,[(255,64)])] ⟨60289984,60280547794165565325415,17914682114868950⟩ h231.1 h231.2.1 h231.2.2 cert231
  have h233 := superBatch_sound ⟨60289984,60280547794165565325415,17914682114868950⟩ [(62378944,266237453652,[(255,64)])] ⟨60551104,60542438660059560520115,17919003830453253⟩ h232.1 h232.2.1 h232.2.2 cert232
  have h234 := superBatch_sound ⟨60551104,60542438660059560520115,17919003830453253⟩ [(62378944,266237453652,[(255,64)])] ⟨60812224,60804500217447186595198,17923306949153575⟩ h233.1 h233.2.1 h233.2.2 cert233
  have h235 := superBatch_sound ⟨60812224,60804500217447186595198,17923306949153575⟩ [(62378944,266237453652,[(255,64)])] ⟨61073344,61066534828719369697405,17927591630333837⟩ h234.1 h234.2.1 h234.2.2 cert234
  have h236 := superBatch_sound ⟨61073344,61066534828719369697405,17927591630333837⟩ [(62378944,266237453652,[(255,64)])] ⟨61334464,61324956406267761176074,17931858031318235⟩ h235.1 h235.2.1 h235.2.2 cert235
  have h237 := superBatch_sound ⟨61334464,61324956406267761176074,17931858031318235⟩ [(62378944,266237453652,[(255,64)])] ⟨61595584,61585968033124301897855,17936106307425878⟩ h236.1 h236.2.1 h236.2.2 cert236
  have h238 := superBatch_sound ⟨61595584,61585968033124301897855,17936106307425878⟩ [(62378944,266237453652,[(255,64)])] ⟨61856704,61846575071155170563308,17940336612004723⟩ h237.1 h237.2.1 h237.2.2 cert237
  have h239 := superBatch_sound ⟨61856704,61846575071155170563308,17940336612004723⟩ [(62378944,266237453652,[(255,64)])] ⟨62117824,62108696786607149256026,17944549096464791⟩ h238.1 h238.2.1 h238.2.2 cert238
  have h240 := superBatch_sound ⟨62117824,62108696786607149256026,17944549096464791⟩ [(62378944,266237453652,[(255,64)])] ⟨62378944,62369838988691136469625,17948743910310686⟩ h239.1 h239.2.1 h239.2.2 cert239
  have h241 := superBatch_sound ⟨62378944,62369838988691136469625,17948743910310686⟩ [(65512384,272895140192,[(255,64)])] ⟨62640064,62629354610365017569104,17952921201173434⟩ h240.1 h240.2.1 h240.2.2 cert240
  have h242 := superBatch_sound ⟨62640064,62629354610365017569104,17952921201173434⟩ [(65512384,272895140192,[(255,64)])] ⟨62901184,62891121032755232441766,17957081114841649⟩ h241.1 h241.2.1 h241.2.2 cert241
  have h243 := superBatch_sound ⟨62901184,62891121032755232441766,17957081114841649⟩ [(65512384,272895140192,[(255,64)])] ⟨63162304,63151636903670175392998,17961223795292072⟩ h242.1 h242.2.1 h242.2.2 cert242
  have h244 := superBatch_sound ⟨63162304,63151636903670175392998,17961223795292072⟩ [(65512384,272895140192,[(255,64)])] ⟨63423424,63413344466199534669439,17965349384719477⟩ h243.1 h243.2.1 h243.2.2 cert243
  have h245 := superBatch_sound ⟨63423424,63413344466199534669439,17965349384719477⟩ [(65512384,272895140192,[(255,64)])] ⟨63684544,63675219823511667228984,17969458023565938⟩ h244.1 h244.2.1 h244.2.2 cert244
  have h246 := superBatch_sound ⟨63684544,63675219823511667228984,17969458023565938⟩ [(65512384,272895140192,[(255,64)])] ⟨63945664,63937766067717750738098,17973549850549539⟩ h245.1 h245.2.1 h245.2.2 cert245
  have h247 := superBatch_sound ⟨63945664,63937766067717750738098,17973549850549539⟩ [(65512384,272895140192,[(255,64)])] ⟨64206784,64198808062989053059726,17977625002692457⟩ h246.1 h246.2.1 h246.2.2 cert246
  have h248 := superBatch_sound ⟨64206784,64198808062989053059726,17977625002692457⟩ [(65512384,272895140192,[(255,64)])] ⟨64467904,64460268686165528690014,17981683615348508⟩ h247.1 h247.2.1 h247.2.2 cert247
  have h249 := superBatch_sound ⟨64467904,64460268686165528690014,17981683615348508⟩ [(65512384,272895140192,[(255,64)])] ⟨64729024,64719738131268021808215,17985725822230112⟩ h248.1 h248.2.1 h248.2.2 cert248
  have h250 := superBatch_sound ⟨64729024,64719738131268021808215,17985725822230112⟩ [(65512384,272895140192,[(255,64)])] ⟨64990144,64979625591404792156550,17989751755434730⟩ h249.1 h249.2.1 h249.2.2 cert249
  have h251 := superBatch_sound ⟨64990144,64979625591404792156550,17989751755434730⟩ [(65512384,272895140192,[(255,64)])] ⟨65251264,65239786771158894380016,17993761545470771⟩ h250.1 h250.2.1 h250.2.2 cert250
  have h252 := superBatch_sound ⟨65251264,65239786771158894380016,17993761545470771⟩ [(65512384,272895140192,[(255,64)])] ⟨65512384,65502525364532706635308,17997755321282973⟩ h251.1 h251.2.1 h251.2.2 cert251
  have h253 := superBatch_sound ⟨65512384,65502525364532706635308,17997755321282973⟩ [(68645824,278884632060,[(255,64)])] ⟨65773504,65762082178854573858130,18001733210277281⟩ h252.1 h252.2.1 h252.2.2 cert252
  have h254 := superBatch_sound ⟨65773504,65762082178854573858130,18001733210277281⟩ [(68645824,278884632060,[(255,64)])] ⟨66034624,66024540849656352227244,18005695338345245⟩ h253.1 h253.2.1 h253.2.2 cert253
  have h255 := superBatch_sound ⟨66034624,66024540849656352227244,18005695338345245⟩ [(68645824,278884632060,[(255,64)])] ⟨66295744,66286390781803124010946,18009641829887912⟩ h254.1 h254.2.1 h254.2.2 cert254
  have h256 := superBatch_sound ⟨66295744,66286390781803124010946,18009641829887912⟩ [(68645824,278884632060,[(255,64)])] ⟨66556864,66548802199660283617676,18013572807839275⟩ h255.1 h255.2.1 h255.2.2 cert255
  have h257 := superBatch_sound ⟨66556864,66548802199660283617676,18013572807839275⟩ [(68645824,278884632060,[(255,64)])] ⟨66817984,66810045790861524369061,18017488393689240⟩ h256.1 h256.2.1 h256.2.2 cert256
  have h258 := superBatch_sound ⟨66817984,66810045790861524369061,18017488393689240⟩ [(68645824,278884632060,[(255,64)])] ⟨67079104,67070643351232491298256,18021388707506176⟩ h257.1 h257.2.1 h257.2.2 cert257
  have h259 := superBatch_sound ⟨67079104,67070643351232491298256,18021388707506176⟩ [(68645824,278884632060,[(255,64)])] ⟨67340224,67332937436936801942015,18025273867958962⟩ h258.1 h258.2.1 h258.2.2 cert258
  have h260 := superBatch_sound ⟨67340224,67332937436936801942015,18025273867958962⟩ [(68645824,278884632060,[(255,64)])] ⟨67601344,67595035518505530127155,18029143992338714⟩ h259.1 h259.2.1 h259.2.2 cert259
  have h261 := superBatch_sound ⟨67601344,67595035518505530127155,18029143992338714⟩ [(68645824,278884632060,[(255,64)])] ⟨67862464,67856089883536681817537,18032999196579989⟩ h260.1 h260.2.1 h260.2.2 cert260
  have h262 := superBatch_sound ⟨67862464,67856089883536681817537,18032999196579989⟩ [(68645824,278884632060,[(255,64)])] ⟨68123584,68117073628132339148535,18036839595281620⟩ h261.1 h261.2.1 h261.2.2 cert261
  have h263 := superBatch_sound ⟨68123584,68117073628132339148535,18036839595281620⟩ [(68645824,278884632060,[(255,64)])] ⟨68384704,68377301060096463324158,18040665301727189⟩ h262.1 h262.2.1 h262.2.2 cert262
  have h264 := superBatch_sound ⟨68384704,68377301060096463324158,18040665301727189⟩ [(68645824,278884632060,[(255,64)])] ⟨68645824,68638197004654503372011,18044476427905052⟩ h263.1 h263.2.1 h263.2.2 cert263
  have h265 := superBatch_sound ⟨68645824,68638197004654503372011,18044476427905052⟩ [(71779264,285077909440,[(255,64)])] ⟨68906944,68899057792106835889243,18048273084528015⟩ h264.1 h264.2.1 h264.2.2 cert264
  have h266 := superBatch_sound ⟨68906944,68899057792106835889243,18048273084528015⟩ [(71779264,285077909440,[(255,64)])] ⟨69168064,69159540137118598829659,18052055381052633⟩ h265.1 h265.2.1 h265.2.2 cert265
  have h267 := superBatch_sound ⟨69168064,69159540137118598829659,18052055381052633⟩ [(71779264,285077909440,[(255,64)])] ⟨69429184,69420781171052505975350,18055823425698153⟩ h266.1 h266.2.1 h266.2.2 cert266
  have h268 := superBatch_sound ⟨69429184,69420781171052505975350,18055823425698153⟩ [(71779264,285077909440,[(255,64)])] ⟨69690304,69683557210793983347575,18059577325465071⟩ h267.1 h267.2.1 h267.2.2 cert267
  have h269 := superBatch_sound ⟨69690304,69683557210793983347575,18059577325465071⟩ [(71779264,285077909440,[(255,64)])] ⟨69951424,69944671947083689701667,18063317186153393⟩ h268.1 h268.2.1 h268.2.2 cert268
  have h270 := superBatch_sound ⟨69951424,69944671947083689701667,18063317186153393⟩ [(71779264,285077909440,[(255,64)])] ⟨70212544,70204160688184338543170,18067043112380501⟩ h269.1 h269.2.1 h269.2.2 cert269
  have h271 := superBatch_sound ⟨70212544,70204160688184338543170,18067043112380501⟩ [(71779264,285077909440,[(255,64)])] ⟨70473664,70466955164414909784932,18070755207598728⟩ h270.1 h270.2.1 h270.2.2 cert270
  have h272 := superBatch_sound ⟨70473664,70466955164414909784932,18070755207598728⟩ [(71779264,285077909440,[(255,64)])] ⟨70734784,70727905902305164525246,18074453574112589⟩ h271.1 h271.2.1 h271.2.2 cert271
  have h273 := superBatch_sound ⟨70734784,70727905902305164525246,18074453574112589⟩ [(71779264,285077909440,[(255,64)])] ⟨70995904,70987807411658855137535,18078138313095700⟩ h272.1 h272.2.1 h272.2.2 cert272
  have h274 := superBatch_sound ⟨70995904,70987807411658855137535,18078138313095700⟩ [(71779264,285077909440,[(255,64)])] ⟨71257024,71248900760029763810138,18081809524607385⟩ h273.1 h273.2.1 h273.2.2 cert273
  have h275 := superBatch_sound ⟨71257024,71248900760029763810138,18081809524607385⟩ [(71779264,285077909440,[(255,64)])] ⟨71518144,71511638462574129110887,18085467307608973⟩ h274.1 h274.2.1 h274.2.2 cert274
  have h276 := superBatch_sound ⟨71518144,71511638462574129110887,18085467307608973⟩ [(71779264,285077909440,[(255,64)])] ⟨71779264,71770757239156037761820,18089111759979814⟩ h275.1 h275.2.1 h275.2.2 cert275
  have h277 := superBatch_sound ⟨71779264,71770757239156037761820,18089111759979814⟩ [(73868224,288170735816,[(255,64)])] ⟨72040384,72031954387500025421127,18092742978532984⟩ h276.1 h276.2.1 h276.2.2 cert276
  have h278 := superBatch_sound ⟨72040384,72031954387500025421127,18092742978532984⟩ [(73868224,288170735816,[(240,68)])] ⟨72301504,72296569530654067180827,18096361059030513⟩ h277.1 h277.2.1 h277.2.2 cert277
  have h279 := superBatch_sound ⟨72301504,72296569530654067180827,18096361059030513⟩ [(73868224,288170735816,[(240,68)])] ⟨72562624,72557780852781840930402,18099966096199188⟩ h278.1 h278.2.1 h278.2.2 cert278
  have h280 := superBatch_sound ⟨72562624,72557780852781840930402,18099966096199188⟩ [(73868224,288170735816,[(255,64)])] ⟨72823744,72817795144681559444588,18103558183744987⟩ h279.1 h279.2.1 h279.2.2 cert279
  have h281 := superBatch_sound ⟨72823744,72817795144681559444588,18103558183744987⟩ [(73868224,288170735816,[(240,68)])] ⟨73084864,73079689400972415066328,18107137414367045⟩ h280.1 h280.2.1 h280.2.2 cert280
  have h282 := superBatch_sound ⟨73084864,73079689400972415066328,18107137414367045⟩ [(73868224,288170735816,[(255,64)])] ⟨73345984,73339987558589577457988,18110703879773539⟩ h281.1 h281.2.1 h281.2.2 cert281
  have h283 := superBatch_sound ⟨73345984,73339987558589577457988,18110703879773539⟩ [(73868224,288170735816,[(255,64)])] ⟨73607104,73601079498925533220827,18114257670694254⟩ h282.1 h282.2.1 h282.2.2 cert282
  have h284 := superBatch_sound ⟨73607104,73601079498925533220827,18114257670694254⟩ [(73868224,288170735816,[(255,64)])] ⟨73868224,73862222451692958695807,18117798876895315⟩ h283.1 h283.2.1 h283.2.2 cert283
  have h285 := superBatch_sound ⟨73868224,73862222451692958695807,18117798876895315⟩ [(74912704,290687556204,[(255,64)])] ⟨74129344,74121713022583576744448,18121327587192575⟩ h284.1 h284.2.1 h284.2.2 cert284
  have h286 := superBatch_sound ⟨74129344,74121713022583576744448,18121327587192575⟩ [(74912704,290687556204,[(255,64)])] ⟨74390464,74382685876390555643376,18124843889464966⟩ h285.1 h285.2.1 h285.2.2 cert285
  have h287 := superBatch_sound ⟨74390464,74382685876390555643376,18124843889464966⟩ [(74912704,290687556204,[(255,64)])] ⟨74651584,74643455506368841229559,18128347870667630⟩ h286.1 h286.2.1 h286.2.2 cert286
  have h288 := superBatch_sound ⟨74651584,74643455506368841229559,18128347870667630⟩ [(74912704,290687556204,[(255,64)])] ⟨74912704,74905055092504447042081,18131839616844847⟩ h287.1 h287.2.1 h287.2.2 cert287
  have h289 := superBatch_sound ⟨74912704,74905055092504447042081,18131839616844847⟩ [(77522368,296209866320,[(255,64)])] ⟨75173824,75165762036129584634681,18135319213142686⟩ h288.1 h288.2.1 h288.2.2 cert288
  have h290 := superBatch_sound ⟨75173824,75165762036129584634681,18135319213142686⟩ [(77522368,296209866320,[(255,64)])] ⟨75434944,75428804130634979034897,18138786743821476⟩ h289.1 h289.2.1 h289.2.2 cert289
  have h291 := superBatch_sound ⟨75434944,75428804130634979034897,18138786743821476⟩ [(77522368,296209866320,[(255,64)])] ⟨75696064,75689429327446762496987,18142242292268044⟩ h290.1 h290.2.1 h290.2.2 cert290
  have h292 := superBatch_sound ⟨75696064,75689429327446762496987,18142242292268044⟩ [(77522368,296209866320,[(255,64)])] ⟨75957184,75951646302064199124846,18145685941007756⟩ h291.1 h291.2.1 h291.2.2 cert291
  have h293 := superBatch_sound ⟨75957184,75951646302064199124846,18145685941007756⟩ [(77522368,296209866320,[(208,78)])] ⟨76216768,76211517222653938880162,18149097618873256⟩ h292.1 h292.2.1 h292.2.2 cert292
  have h294 := superBatch_sound ⟨76216768,76211517222653938880162,18149097618873256⟩ [(77522368,296209866320,[(255,64)])] ⟨76477888,76471164967880381264403,18152517781195956⟩ h293.1 h293.2.1 h293.2.2 cert293
  have h295 := superBatch_sound ⟨76477888,76471164967880381264403,18152517781195956⟩ [(77522368,296209866320,[(255,64)])] ⟨76739008,76730226057949903599406,18155926285868070⟩ h294.1 h294.2.1 h294.2.2 cert294
  have h296 := superBatch_sound ⟨76739008,76730226057949903599406,18155926285868070⟩ [(77522368,296209866320,[(255,64)])] ⟨77000128,76992404426330028900599,18159323212090111⟩ h295.1 h295.2.1 h295.2.2 cert295
  have h297 := superBatch_sound ⟨77000128,76992404426330028900599,18159323212090111⟩ [(77522368,296209866320,[(255,64)])] ⟨77261248,77253796292841759144649,18162708638258200⟩ h296.1 h296.2.1 h296.2.2 cert296
  have h298 := superBatch_sound ⟨77261248,77253796292841759144649,18162708638258200⟩ [(77522368,296209866320,[(255,64)])] ⟨77522368,77514128794790291250293,18166082641974938⟩ h297.1 h297.2.1 h297.2.2 cert297
  have h299 := superBatch_sound ⟨77522368,77514128794790291250293,18166082641974938⟩ [(78044608,297374354960,[(255,64)])] ⟨77783488,77774872941350774861388,18169445300060068⟩ h298.1 h298.2.1 h298.2.2 cert298
  have h300 := superBatch_sound ⟨77783488,77774872941350774861388,18169445300060068⟩ [(78044608,297374354960,[(255,64)])] ⟨78044608,78036283073825756124103,18172796688560970⟩ h299.1 h299.2.1 h299.2.2 cert299
  have h301 := superBatch_sound ⟨78044608,78036283073825756124103,18172796688560970⟩ [(81178048,303105995772,[(255,64)])] ⟨78305728,78296796192850422140094,18176136882762984⟩ h300.1 h300.2.1 h300.2.2 cert300
  have h302 := superBatch_sound ⟨78305728,78296796192850422140094,18176136882762984⟩ [(81178048,303105995772,[(255,64)])] ⟨78566848,78556975540455264951773,18179465957199558⟩ h301.1 h301.2.1 h301.2.2 cert301
  have h303 := superBatch_sound ⟨78566848,78556975540455264951773,18179465957199558⟩ [(81178048,303105995772,[(255,64)])] ⟨78827968,78818547780088332498700,18182783985662228⟩ h302.1 h302.2.1 h302.2.2 cert302
  have h304 := superBatch_sound ⟨78827968,78818547780088332498700,18182783985662228⟩ [(81178048,303105995772,[(255,64)])] ⟨79089088,79079331283409768231054,18186091041210418⟩ h303.1 h303.2.1 h303.2.2 cert303
  have h305 := superBatch_sound ⟨79089088,79079331283409768231054,18186091041210418⟩ [(81178048,303105995772,[(255,64)])] ⟨79350208,79339107071860704644576,18189387196181123⟩ h304.1 h304.2.1 h304.2.2 cert304
  have h306 := superBatch_sound ⟨79350208,79339107071860704644576,18189387196181123⟩ [(81178048,303105995772,[(255,64)])] ⟨79611328,79600912673989901043568,18192672522198367⟩ h305.1 h305.2.1 h305.2.2 cert305
  have h307 := superBatch_sound ⟨79611328,79600912673989901043568,18192672522198367⟩ [(81178048,303105995772,[(255,64)])] ⟨79872448,79862310688082550538633,18195947090182565⟩ h306.1 h306.2.1 h306.2.2 cert306
  have h308 := superBatch_sound ⟨79872448,79862310688082550538633,18195947090182565⟩ [(81178048,303105995772,[(255,64)])] ⟨80133568,80122445524621565019601,18199210970359710⟩ h307.1 h307.2.1 h307.2.2 cert307
  have h309 := superBatch_sound ⟨80133568,80122445524621565019601,18199210970359710⟩ [(81178048,303105995772,[(255,64)])] ⟨80394688,80383700762890546296352,18202464232270395⟩ h308.1 h308.2.1 h308.2.2 cert308
  have h310 := superBatch_sound ⟨80394688,80383700762890546296352,18202464232270395⟩ [(81178048,303105995772,[(255,64)])] ⟨80655808,80644911493160309298939,18205706944778703⟩ h309.1 h309.2.1 h309.2.2 cert309
  have h311 := superBatch_sound ⟨80655808,80644911493160309298939,18205706944778703⟩ [(81178048,303105995772,[(255,64)])] ⟨80916928,80907243007685142891027,18208939176080987⟩ h310.1 h310.2.1 h310.2.2 cert310
  have h312 := superBatch_sound ⟨80916928,80907243007685142891027,18208939176080987⟩ [(81178048,303105995772,[(255,64)])] ⟨81178048,81170822855687144509531,18212160993714423⟩ h311.1 h311.2.1 h311.2.2 cert311
  have h313 := superBatch_sound ⟨81178048,81170822855687144509531,18212160993714423⟩ [(84311488,308850113248,[(255,64)])] ⟨81439168,81432154393240821072069,18215372464565518⟩ h312.1 h312.2.1 h312.2.2 cert312
  have h314 := superBatch_sound ⟨81439168,81432154393240821072069,18215372464565518⟩ [(84311488,308850113248,[(255,64)])] ⟨81700288,81692876066902144786798,18218573654878421⟩ h313.1 h313.2.1 h313.2.2 cert313
  have h315 := superBatch_sound ⟨81700288,81692876066902144786798,18218573654878421⟩ [(84311488,308850113248,[(255,64)])] ⟨81961408,81953734629164003080414,18221764630263133⟩ h314.1 h314.2.1 h314.2.2 cert314
  have h316 := superBatch_sound ⟨81961408,81953734629164003080414,18221764630263133⟩ [(84311488,308850113248,[(255,64)])] ⟨82222528,82214547500765080491469,18224945455703574⟩ h315.1 h315.2.1 h315.2.2 cert315
  have h317 := superBatch_sound ⟨82222528,82214547500765080491469,18224945455703574⟩ [(84311488,308850113248,[(255,64)])] ⟨82483648,82475551842707128038910,18228116195565514⟩ h316.1 h316.2.1 h316.2.2 cert316
  have h318 := superBatch_sound ⟨82483648,82475551842707128038910,18228116195565514⟩ [(84311488,308850113248,[(255,64)])] ⟨82744768,82736783802530154826567,18231276913604406⟩ h317.1 h317.2.1 h317.2.2 cert317
  have h319 := superBatch_sound ⟨82744768,82736783802530154826567,18231276913604406⟩ [(84311488,308850113248,[(255,64)])] ⟨83005888,82999282511922269921902,18234427672973055⟩ h318.1 h318.2.1 h318.2.2 cert318
  have h320 := superBatch_sound ⟨83005888,82999282511922269921902,18234427672973055⟩ [(84311488,308850113248,[(255,64)])] ⟨83267008,83258252268527925168247,18237568536229212⟩ h319.1 h319.2.1 h319.2.2 cert319
  have h321 := superBatch_sound ⟨83267008,83258252268527925168247,18237568536229212⟩ [(84311488,308850113248,[(255,64)])] ⟨83528128,83519145196071097494984,18240699565343000⟩ h320.1 h320.2.1 h320.2.2 cert320
  have h322 := superBatch_sound ⟨83528128,83519145196071097494984,18240699565343000⟩ [(84311488,308850113248,[(255,64)])] ⟨83789248,83780101119554900390420,18243820821704291⟩ h321.1 h321.2.1 h321.2.2 cert321
  have h323 := superBatch_sound ⟨83789248,83780101119554900390420,18243820821704291⟩ [(84311488,308850113248,[(255,64)])] ⟨84050368,84043218002067961350354,18246932366129891⟩ h322.1 h322.2.1 h322.2.2 cert322
  have h324 := superBatch_sound ⟨84050368,84043218002067961350354,18246932366129891⟩ [(84311488,308850113248,[(255,64)])] ⟨84311488,84302346902704513850161,18250034258870651⟩ h323.1 h323.2.1 h323.2.2 cert323
  have h325 := superBatch_sound ⟨84311488,84302346902704513850161,18250034258870651⟩ [(87444928,315093297284,[(255,64)])] ⟨84572608,84563947155714876878433,18253126559618503⟩ h324.1 h324.2.1 h324.2.2 cert324
  have h326 := superBatch_sound ⟨84572608,84563947155714876878433,18253126559618503⟩ [(87444928,315093297284,[(255,64)])] ⟨84833728,84824149607828885085975,18256209327513309⟩ h325.1 h325.2.1 h325.2.2 cert325
  have h327 := superBatch_sound ⟨84833728,84824149607828885085975,18256209327513309⟩ [(87444928,315093297284,[(255,64)])] ⟨85094848,85084249872200355691954,18259282621149676⟩ h326.1 h326.2.1 h326.2.2 cert326
  have h328 := superBatch_sound ⟨85094848,85084249872200355691954,18259282621149676⟩ [(87444928,315093297284,[(255,64)])] ⟨85355968,85345288674211807440917,18262346498583637⟩ h327.1 h327.2.1 h327.2.2 cert327
  have h329 := superBatch_sound ⟨85355968,85345288674211807440917,18262346498583637⟩ [(87444928,315093297284,[(255,64)])] ⟨85617088,85606517155653406092894,18265401017339207⟩ h328.1 h328.2.1 h328.2.2 cert328
  have h330 := superBatch_sound ⟨85617088,85606517155653406092894,18265401017339207⟩ [(87444928,315093297284,[(255,64)])] ⟨85878208,85867953720687326931248,18268446234414891⟩ h329.1 h329.2.1 h329.2.2 cert329
  have h331 := superBatch_sound ⟨85878208,85867953720687326931248,18268446234414891⟩ [(87444928,315093297284,[(255,64)])] ⟨86139328,86129305909355687663772,18271482206290049⟩ h330.1 h330.2.1 h330.2.2 cert330
  have h332 := superBatch_sound ⟨86139328,86129305909355687663772,18271482206290049⟩ [(87444928,315093297284,[(255,64)])] ⟨86400448,86389897526401809144921,18274508988931198⟩ h331.1 h331.2.1 h331.2.2 cert331
  have h333 := superBatch_sound ⟨86400448,86389897526401809144921,18274508988931198⟩ [(87444928,315093297284,[(255,64)])] ⟨86661568,86651372831796828127840,18277526637798188⟩ h332.1 h332.2.1 h332.2.2 cert332
  have h334 := superBatch_sound ⟨86661568,86651372831796828127840,18277526637798188⟩ [(87444928,315093297284,[(255,64)])] ⟨86922688,86912671937537236666348,18280535207850295⟩ h333.1 h333.2.1 h333.2.2 cert333
  have h335 := superBatch_sound ⟨86922688,86912671937537236666348,18280535207850295⟩ [(87444928,315093297284,[(255,64)])] ⟨87183808,87173118145754079153339,18283534753552242⟩ h334.1 h334.2.1 h334.2.2 cert334
  have h336 := superBatch_sound ⟨87183808,87173118145754079153339,18283534753552242⟩ [(87444928,315093297284,[(255,64)])] ⟨87444928,87433186352163103294426,18286525328880110⟩ h335.1 h335.2.1 h335.2.2 cert335
  have h337 := superBatch_sound ⟨87444928,87433186352163103294426,18286525328880110⟩ [(90578368,321299744476,[(255,64)])] ⟨87706048,87694869902951927034023,18289506987327164⟩ h336.1 h336.2.1 h336.2.2 cert336
  have h338 := superBatch_sound ⟨87706048,87694869902951927034023,18289506987327164⟩ [(90578368,321299744476,[(255,64)])] ⟨87967168,87955480376007069137863,18292479781909589⟩ h337.1 h337.2.1 h337.2.2 cert337
  have h339 := superBatch_sound ⟨87967168,87955480376007069137863,18292479781909589⟩ [(90578368,321299744476,[(255,64)])] ⟨88228288,88218145379270080753694,18295443765172154⟩ h338.1 h338.2.1 h338.2.2 cert338
  have h340 := superBatch_sound ⟨88228288,88218145379270080753694,18295443765172154⟩ [(90578368,321299744476,[(255,64)])] ⟨88489408,88479754985521682950957,18298398989193784⟩ h339.1 h339.2.1 h339.2.2 cert339
  have h341 := superBatch_sound ⟨88489408,88479754985521682950957,18298398989193784⟩ [(90578368,321299744476,[(255,64)])] ⟨88750528,88739211003682394430332,18301345505593052⟩ h340.1 h340.2.1 h340.2.2 cert340
  have h342 := superBatch_sound ⟨88750528,88739211003682394430332,18301345505593052⟩ [(90578368,321299744476,[(255,64)])] ⟨89011648,89001417397256246679439,18304283365533578⟩ h341.1 h341.2.1 h341.2.2 cert341
  have h343 := superBatch_sound ⟨89011648,89001417397256246679439,18304283365533578⟩ [(90578368,321299744476,[(255,64)])] ⟨89272768,89263995447908457414030,18307212619729368⟩ h342.1 h342.2.1 h342.2.2 cert342
  have h344 := superBatch_sound ⟨89272768,89263995447908457414030,18307212619729368⟩ [(90578368,321299744476,[(255,64)])] ⟨89533888,89523338161793413443977,18310133318450076⟩ h343.1 h343.2.1 h343.2.2 cert343
  have h345 := superBatch_sound ⟨89533888,89523338161793413443977,18310133318450076⟩ [(90578368,321299744476,[(255,64)])] ⟨89795008,89781257187778236681847,18313045511526162⟩ h344.1 h344.2.1 h344.2.2 cert344
  have h346 := superBatch_sound ⟨89795008,89781257187778236681847,18313045511526162⟩ [(90578368,321299744476,[(255,64)])] ⟨90056128,90042678655668942505447,18315949248354004⟩ h345.1 h345.2.1 h345.2.2 cert345
  have h347 := superBatch_sound ⟨90056128,90042678655668942505447,18315949248354004⟩ [(90578368,321299744476,[(255,64)])] ⟨90317248,90305716802568170980430,18318844577900915⟩ h346.1 h346.2.1 h346.2.2 cert346
  have h348 := superBatch_sound ⟨90317248,90305716802568170980430,18318844577900915⟩ [(90578368,321299744476,[(255,64)])] ⟨90578368,90566817820173473272700,18321731548710118⟩ h347.1 h347.2.1 h347.2.2 cert347
  have h349 := superBatch_sound ⟨90578368,90566817820173473272700,18321731548710118⟩ [(93711808,326294568964,[(255,64)])] ⟨90839488,90828234876287223176945,18324610208905613⟩ h348.1 h348.2.1 h348.2.2 cert348
  have h350 := superBatch_sound ⟨90839488,90828234876287223176945,18324610208905613⟩ [(93711808,326294568964,[(255,64)])] ⟨91100608,91088868205164903185479,18327480606196980⟩ h349.1 h349.2.1 h349.2.2 cert349
  have h351 := superBatch_sound ⟨91100608,91088868205164903185479,18327480606196980⟩ [(93711808,326294568964,[(255,64)])] ⟨91361728,91351668477802483676999,18330342787884162⟩ h350.1 h350.2.1 h350.2.2 cert350
  have h352 := superBatch_sound ⟨91361728,91351668477802483676999,18330342787884162⟩ [(93711808,326294568964,[(255,64)])] ⟨91622848,91611979991188013967360,18333196800862097⟩ h351.1 h351.2.1 h351.2.2 cert351
  have h353 := superBatch_sound ⟨91622848,91611979991188013967360,18333196800862097⟩ [(93711808,326294568964,[(255,64)])] ⟨91883968,91872368481582378808871,18336042691625363⟩ h352.1 h352.2.1 h352.2.2 cert352
  have h354 := superBatch_sound ⟨91883968,91872368481582378808871,18336042691625363⟩ [(93711808,326294568964,[(255,64)])] ⟨92145088,92134209434926700170030,18338880506272702⟩ h353.1 h353.2.1 h353.2.2 cert353
  have h355 := superBatch_sound ⟨92145088,92134209434926700170030,18338880506272702⟩ [(93711808,326294568964,[(255,64)])] ⟨92406208,92394330190490724884710,18341710290511495⟩ h354.1 h354.2.1 h354.2.2 cert354
  have h356 := superBatch_sound ⟨92406208,92394330190490724884710,18341710290511495⟩ [(93711808,326294568964,[(255,64)])] ⟨92667328,92655279755380757930198,18344532089662218⟩ h355.1 h355.2.1 h355.2.2 cert355
  have h357 := superBatch_sound ⟨92667328,92655279755380757930198,18344532089662218⟩ [(93711808,326294568964,[(255,64)])] ⟨92928448,92917755397983511847325,18347345948662745⟩ h356.1 h356.2.1 h356.2.2 cert356
  have h358 := superBatch_sound ⟨92928448,92917755397983511847325,18347345948662745⟩ [(93711808,326294568964,[(255,64)])] ⟨93189568,93177115428456972552694,18350151912072676⟩ h357.1 h357.2.1 h357.2.2 cert357
  have h359 := superBatch_sound ⟨93189568,93177115428456972552694,18350151912072676⟩ [(93711808,326294568964,[(255,64)])] ⟨93450688,93437836250300007069106,18352950024077561⟩ h358.1 h358.2.1 h358.2.2 cert358
  have h360 := superBatch_sound ⟨93450688,93437836250300007069106,18352950024077561⟩ [(93711808,326294568964,[(255,64)])] ⟨93711808,93697990967924879819800,18355740328493084⟩ h359.1 h359.2.1 h359.2.2 cert359
  have h361 := superBatch_sound ⟨93711808,93697990967924879819800,18355740328493084⟩ [(96845248,332083741060,[(255,64)])] ⟨93972928,93959800705855259593726,18358522868769161⟩ h360.1 h360.2.1 h360.2.2 cert360
  have h362 := superBatch_sound ⟨93972928,93959800705855259593726,18358522868769161⟩ [(96845248,332083741060,[(255,64)])] ⟨94234048,94221613296281524456627,18361297687994016⟩ h361.1 h361.2.1 h361.2.2 cert361
  have h363 := superBatch_sound ⟨94234048,94221613296281524456627,18361297687994016⟩ [(96845248,332083741060,[(255,64)])] ⟨94495168,94482400438259381726964,18364064828898181⟩ h362.1 h362.2.1 h362.2.2 cert362
  have h364 := superBatch_sound ⟨94495168,94482400438259381726964,18364064828898181⟩ [(96845248,332083741060,[(255,64)])] ⟨94756288,94743392078452106977821,18366824333858431⟩ h363.1 h363.2.1 h363.2.2 cert363
  have h365 := superBatch_sound ⟨94756288,94743392078452106977821,18366824333858431⟩ [(96845248,332083741060,[(255,64)])] ⟨95017408,95007563828199920503450,18369576244901698⟩ h364.1 h364.2.1 h364.2.2 cert364
  have h366 := superBatch_sound ⟨95017408,95007563828199920503450,18369576244901698⟩ [(96845248,332083741060,[(255,64)])] ⟨95278528,95267788680445411920556,18372320603708904⟩ h365.1 h365.2.1 h365.2.2 cert365
  have h367 := superBatch_sound ⟨95278528,95267788680445411920556,18372320603708904⟩ [(96845248,332083741060,[(255,64)])] ⟨95539648,95530293941536120196197,18375057451618742⟩ h366.1 h366.2.1 h366.2.2 cert366
  have h368 := superBatch_sound ⟨95539648,95530293941536120196197,18375057451618742⟩ [(96845248,332083741060,[(255,64)])] ⟨95800768,95789659090088853110666,18377786829631424⟩ h367.1 h367.2.1 h367.2.2 cert367
  have h369 := superBatch_sound ⟨95800768,95789659090088853110666,18377786829631424⟩ [(96845248,332083741060,[(255,64)])] ⟨96061888,96051433518070987378691,18380508778412342⟩ h368.1 h368.2.1 h368.2.2 cert368
  have h370 := superBatch_sound ⟨96061888,96051433518070987378691,18380508778412342⟩ [(96845248,332083741060,[(255,64)])] ⟨96323008,96311665897029386365167,18383223338295745⟩ h369.1 h369.2.1 h369.2.2 cert369
  have h371 := superBatch_sound ⟨96323008,96311665897029386365167,18383223338295745⟩ [(96845248,332083741060,[(255,64)])] ⟨96584128,96572561722488379304390,18385930549288293⟩ h370.1 h370.2.1 h370.2.2 cert370
  have h372 := superBatch_sound ⟨96584128,96572561722488379304390,18385930549288293⟩ [(96845248,332083741060,[(255,64)])] ⟨96845248,96834930063019254894678,18388630451072593⟩ h371.1 h371.2.1 h371.2.2 cert371
  have h373 := superBatch_sound ⟨96845248,96834930063019254894678,18388630451072593⟩ [(99978688,336897653920,[(255,64)])] ⟨97106368,97096307130076767463291,18391323083010712⟩ h372.1 h372.2.1 h372.2.2 cert372
  have h374 := superBatch_sound ⟨97106368,97096307130076767463291,18391323083010712⟩ [(99978688,336897653920,[(255,64)])] ⟨97367488,97355570491073635355872,18394008484147605⟩ h373.1 h373.2.1 h373.2.2 cert373
  have h375 := superBatch_sound ⟨97367488,97355570491073635355872,18394008484147605⟩ [(99978688,336897653920,[(255,64)])] ⟨97628608,97619893558008451925926,18396686693214516⟩ h374.1 h374.2.1 h374.2.2 cert374
  have h376 := superBatch_sound ⟨97628608,97619893558008451925926,18396686693214516⟩ [(99978688,336897653920,[(255,64)])] ⟨97889728,97880336273057982519335,18399357748632321⟩ h375.1 h375.2.1 h375.2.2 cert375
  have h377 := superBatch_sound ⟨97889728,97880336273057982519335,18399357748632321⟩ [(99978688,336897653920,[(255,64)])] ⟨98150848,98140503822870314727534,18402021688514851⟩ h376.1 h376.2.1 h376.2.2 cert376
  have h378 := superBatch_sound ⟨98150848,98140503822870314727534,18402021688514851⟩ [(99978688,336897653920,[(255,64)])] ⟨98411968,98401794885251508693106,18404678550672137⟩ h377.1 h377.2.1 h377.2.2 cert377
  have h379 := superBatch_sound ⟨98411968,98401794885251508693106,18404678550672137⟩ [(99978688,336897653920,[(255,64)])] ⟨98673088,98664356803094409984439,18407328372613652⟩ h378.1 h378.2.1 h378.2.2 cert378
  have h380 := superBatch_sound ⟨98673088,98664356803094409984439,18407328372613652⟩ [(99978688,336897653920,[(255,64)])] ⟨98934208,98922685726458244015187,18409971191551470⟩ h379.1 h379.2.1 h379.2.2 cert379
  have h381 := superBatch_sound ⟨98934208,98922685726458244015187,18409971191551470⟩ [(99978688,336897653920,[(255,64)])] ⟨99195328,99183463518564472245854,18412607044403409⟩ h380.1 h380.2.1 h380.2.2 cert380
  have h382 := superBatch_sound ⟨99195328,99183463518564472245854,18412607044403409⟩ [(99978688,336897653920,[(255,64)])] ⟨99456448,99442897583372888552463,18415235967796126⟩ h381.1 h381.2.1 h381.2.2 cert381
  have h383 := superBatch_sound ⟨99456448,99442897583372888552463,18415235967796126⟩ [(99978688,336897653920,[(255,64)])] ⟨99717568,99705720377241941786901,18417857998068160⟩ h382.1 h382.2.1 h382.2.2 cert382
  have h384 := superBatch_sound ⟨99717568,99705720377241941786901,18417857998068160⟩ [(99978688,336897653920,[(255,64)])] ⟨99978688,99966978207703581847251,18420473171272964⟩ h383.1 h383.2.1 h383.2.2 cert383
  have h385 := superBatch_sound ⟨99978688,99966978207703581847251,18420473171272964⟩ [(100003168,336897653920,[(255,6)])] ⟨100003168,99991311842384075450838,18420717993484528⟩ h384.1 h384.2.1 h384.2.2 cert384
  exact h385.2.2

end PsiWalk22

theorem Conjectures.Cuts.Task16e69cc98eb5e79078b13618 : (∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (8 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x hl hu
  have he : x < (100003168:ℝ) := hu.trans_lt (by norm_num)
  rw [show (0.94:ℝ) = 94/100 by norm_num]
  exact PsiWalk22.covered x hl hu he
