import BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertCheck
import BuchstabSwitchingK2.FiniteSlabs.SharedDataExt
import BuchstabSwitchingK2.FiniteSlabs.TreeCerts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Pure-Init Packed GMP & DAG-Memoized `TreeMetaTab` Core (`TreeMetaCore.lean`)

Zero-Mathlib (`Init` + `OrdinaryCertCheck` + `SharedDataExt` + `TreeCerts` only)
soundness framework certifying `checkTreeMetaTab sharedTreeEntries sharedGridsExt.treeMetaTab = true`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore

open BuchstabSwitchingK2.FiniteSlabs

/-! ## Section 1: Pure-Init `Int`/`Nat` Order, `ceilDiv`, and `leS18SciHi` Lemmas -/

theorem bleInt_eq_true_iff (a b : Int) : bleInt a b = true ↔ a ≤ b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => simp [bleInt, Nat.ble_eq]
    | negSucc n => simp [bleInt]; omega
  | negSucc m =>
    cases b with
    | ofNat n => simp [bleInt]; omega
    | negSucc n => simp [bleInt, Nat.ble_eq]; omega

theorem bleInt_mono_left {a b c : Int} (hab : a ≤ b) (hbc : bleInt b c = true) :
    bleInt a c = true := by
  rw [bleInt_eq_true_iff] at hbc ⊢
  exact Int.le_trans hab hbc

theorem pow10Int_go_pos : ∀ (fuel : Nat) (base acc : Int) (e : Nat),
    0 < base → 0 < acc → 0 < pow10Int.go fuel base acc e
  | 0, _, _, _, _, ha => ha
  | f + 1, base, acc, e, hb, ha => by
    unfold pow10Int.go
    split
    · exact ha
    · split
      · exact pow10Int_go_pos f (base * base) (acc * base) (e / 2)
          (Int.mul_pos hb hb) (Int.mul_pos ha hb)
      · exact pow10Int_go_pos f (base * base) acc (e / 2)
          (Int.mul_pos hb hb) ha

theorem pow10Int_pos (n : Nat) : 0 < pow10Int n :=
  pow10Int_go_pos (n + 1) 10 1 n (by decide) (by decide)

theorem leS18SciHi_mono {v1 v2 : Int} {b : SciHi} (h12 : v1 ≤ v2)
    (h2 : leS18SciHi v2 b = true) : leS18SciHi v1 b = true := by
  unfold leS18SciHi at h2 ⊢
  by_cases hv1 : bleInt v1 0 = true
  · simp only [hv1, ↓reduceIte]
    by_cases hv2 : bleInt v2 0 = true
    · simp only [hv2, ↓reduceIte] at h2; exact h2
    · simp only [hv2, Bool.false_eq_true, ↓reduceIte] at h2
      by_cases hb : bleInt b.mant 0 = true
      · simp only [hb, ↓reduceIte] at h2; cases h2
      · rw [bleInt_eq_true_iff]
        have hnb : ¬ (b.mant ≤ 0) := fun h => hb ((bleInt_eq_true_iff b.mant 0).mpr h)
        omega
  · have hv1_gt : 0 < v1 := by
      have : ¬ (v1 ≤ 0) := fun h => hv1 ((bleInt_eq_true_iff v1 0).mpr h)
      omega
    have hv2_f : bleInt v2 0 = false := by
      cases h : bleInt v2 0 with
      | false => rfl
      | true =>
        have := (bleInt_eq_true_iff v2 0).mp h
        omega
    simp only [hv1, Bool.false_eq_true, ↓reduceIte]
    simp only [hv2_f, Bool.false_eq_true, ↓reduceIte] at h2
    by_cases hb : bleInt b.mant 0 = true
    · simp only [hb, ↓reduceIte] at h2; cases h2
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
      split at h2
      · rename_i hsh
        simp only [hsh]
        split at h2
        · rename_i h40
          simp only [h40]
          exact bleInt_mono_left h12 h2
        · rename_i h40
          simp only [h40]
          exact bleInt_mono_left h12 h2
      · rename_i hsh
        simp only [hsh]
        split at h2
        · cases h2
        · rename_i h40
          simp only [h40]
          have hp := pow10Int_pos (-(b.exp10 + 18)).toNat
          have hmul : v1 * pow10Int (-(b.exp10 + 18)).toNat ≤ v2 * pow10Int (-(b.exp10 + 18)).toNat :=
            Int.mul_le_mul_of_nonneg_right h12 (Int.le_of_lt hp)
          exact bleInt_mono_left hmul h2

theorem ceilDiv_ofNat (a b : Nat) (hb : 0 < b) :
    ceilDiv (a : Int) (b : Int) = (((a + (b - 1)) / b : Nat) : Int) := by
  cases b with
  | zero => omega
  | succ d => rfl

theorem ceilDiv_mono_nonneg {a b : Int} {d : Nat} (ha : 0 ≤ a) (hab : a ≤ b) (hd : 0 < d) :
    ceilDiv a (Int.ofNat d) ≤ ceilDiv b (Int.ofNat d) := by
  cases a with
  | negSucc _ => omega
  | ofNat m =>
    cases b with
    | negSucc _ => omega
    | ofNat n =>
      change ceilDiv (m : Int) (d : Int) ≤ ceilDiv (n : Int) (d : Int)
      rw [ceilDiv_ofNat m d hd, ceilDiv_ofNat n d hd]
      have hmn : m ≤ n := Int.ofNat_le.mp hab
      have hdiv : (m + (d - 1)) / d ≤ (n + (d - 1)) / d := Nat.div_le_div_right (by omega)
      exact Int.ofNat_le.mpr hdiv

theorem ceilDiv_nat_le_div_add_one (a d : Nat) (hd : 0 < d) :
    (a + (d - 1)) / d ≤ a / d + 1 := by
  have h1 : a + (d - 1) ≤ a + d := by omega
  calc (a + (d - 1)) / d ≤ (a + d) / d := Nat.div_le_div_right h1
    _ = a / d + 1 := Nat.add_div_right a hd

theorem nat_div_add_le (a b d : Nat) (hd : 0 < d) :
    a / d + b / d ≤ (a + b) / d := by
  have ha := Nat.div_mul_le_self a d
  have hb := Nat.div_mul_le_self b d
  have hsum : (a / d + b / d) * d ≤ a + b := by
    rw [Nat.add_mul]; omega
  exact (Nat.le_div_iff_mul_le hd).mpr hsum

theorem ceilDiv_le_mul_ceil_div_add_one (s phi S : Nat) (hphi : 0 < phi) (hS : 0 < S) :
    (s + (phi - 1)) / phi ≤ (s * ((S + (phi - 1)) / phi)) / S + 1 := by
  let q := (S + (phi - 1)) / phi
  have hq : S ≤ q * phi := by
    have h1 := Nat.div_add_mod (S + (phi - 1)) phi
    have h2 := Nat.mod_lt (S + (phi - 1)) hphi
    rw [Nat.mul_comm] at h1
    dsimp [q]; omega
  have hdiv : s / phi ≤ (s * q) / S := by
    refine (Nat.le_div_iff_mul_le hS).mpr ?_
    calc (s / phi) * S ≤ (s / phi) * (q * phi) := Nat.mul_le_mul_left _ hq
      _ = ((s / phi) * phi) * q := by rw [Nat.mul_comm q phi, ← Nat.mul_assoc]
      _ ≤ s * q := Nat.mul_le_mul_right q (Nat.div_mul_le_self s phi)
  calc (s + (phi - 1)) / phi ≤ s / phi + 1 := ceilDiv_nat_le_div_add_one s phi hphi
    _ ≤ (s * q) / S + 1 := Nat.add_le_add_right hdiv 1

/-- Key moment-bound arithmetic lemma: for `w = ceilDiv(up * prim, phi)`,
    `r = ceilDiv(prim * S, phi)`, `rLog = ceilDiv(r * logHi, S)`, and `logHi ≤ 13 * S`:
    1) `w ≤ (up * r) / S + 1`,
    2) `ceilDiv(w * logHi, S) ≤ (up * rLog) / S + 14` (and `0` when `logHi = 0`). -/
theorem moment_w_bounds (up prim phi logHi S : Nat) (hphi : 0 < phi) (hS : 0 < S) :
    let w := (up * prim + (phi - 1)) / phi
    let r := (prim * S + (phi - 1)) / phi
    let rLog := (r * logHi + (S - 1)) / S
    w ≤ (up * r) / S + 1 ∧
    (logHi ≤ 13 * S → (w * logHi + (S - 1)) / S ≤ (up * rLog) / S + (if logHi == 0 then 0 else 14)) := by
  intro w r rLog
  have hr : prim * S ≤ r * phi := by
    have h1 := Nat.div_add_mod (prim * S + (phi - 1)) phi
    have h2 := Nat.mod_lt (prim * S + (phi - 1)) hphi
    rw [Nat.mul_comm] at h1
    dsimp [r]; omega
  have hw_mul : w * phi ≤ up * prim + (phi - 1) := Nat.div_mul_le_self _ phi
  have hwS_phi : w * S * phi ≤ (up * r + S) * phi := by
    calc w * S * phi = (w * phi) * S := by rw [Nat.mul_right_comm]
      _ ≤ (up * prim + (phi - 1)) * S := Nat.mul_le_mul_right S hw_mul
      _ = up * (prim * S) + (phi - 1) * S := by rw [Nat.add_mul, Nat.mul_assoc]
      _ ≤ up * (r * phi) + phi * S :=
        Nat.add_le_add (Nat.mul_le_mul_left up hr) (Nat.mul_le_mul_right S (by omega))
      _ = (up * r + S) * phi := by
        rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm phi S]
  have hwS : w * S ≤ up * r + S := Nat.le_of_mul_le_mul_right hwS_phi hphi
  have h1 : w ≤ (up * r) / S + 1 := by
    rw [← Nat.add_div_right (up * r) hS]
    exact (Nat.le_div_iff_mul_le hS).mpr hwS
  refine ⟨h1, fun hlog => ?_⟩
  by_cases hz : logHi = 0
  · subst hz; simp [Nat.div_eq_of_lt (show S - 1 < S by omega)]
  · have hbz : (logHi == 0) = false := beq_false_of_ne hz
    rw [hbz]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hrLog : r * logHi ≤ rLog * S := by
      have ha := Nat.div_add_mod (r * logHi + (S - 1)) S
      have hb := Nat.mod_lt (r * logHi + (S - 1)) hS
      rw [Nat.mul_comm] at ha
      dsimp [rLog]; omega
    have hwL_S : w * logHi * S ≤ (up * rLog + logHi) * S := by
      calc w * logHi * S = (w * S) * logHi := by rw [Nat.mul_right_comm]
        _ ≤ (up * r + S) * logHi := Nat.mul_le_mul_right logHi hwS
        _ = up * (r * logHi) + logHi * S := by
          rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm S logHi]
        _ ≤ up * (rLog * S) + logHi * S :=
          Nat.add_le_add_right (Nat.mul_le_mul_left up hrLog) _
        _ = (up * rLog + logHi) * S := by rw [Nat.add_mul, Nat.mul_assoc]
    have hwL : w * logHi ≤ up * rLog + logHi := Nat.le_of_mul_le_mul_right hwL_S hS
    have hnum : w * logHi + (S - 1) ≤ up * rLog + 14 * S := by omega
    calc (w * logHi + (S - 1)) / S ≤ (up * rLog + 14 * S) / S := Nat.div_le_div_right hnum
      _ = (up * rLog) / S + 14 := by
        rw [Nat.add_mul_div_right _ _ hS]

/-! ## Section 2: Pure-Init Packed `Nat` Vector & Convolution Library -/

def laneOf (W x i : Nat) : Nat :=
  (x >>> (W * i)) &&& ((1 <<< W) - 1)

def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

def packSum (W : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => packSum W n f + f n * (2 ^ (W * n))

theorem sumRange_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRange, ih]; omega

theorem sumRange_zero (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumRange, ih]

theorem sumRange_le_of_le {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i ≤ g i) :
    sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumRange]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem sumRange_mul_right (n : Nat) (f : Nat → Nat) (c : Nat) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange, ih, Nat.add_mul]

theorem sumRange_mul_left (n : Nat) (c : Nat) (f : Nat → Nat) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange, ih, Nat.mul_add]

theorem sumRange_div_le (n : Nat) (f : Nat → Nat) (d : Nat) (hd : 0 < d) :
    sumRange n (fun i => f i / d) ≤ sumRange n f / d := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange]
    exact Nat.le_trans (Nat.add_le_add_right ih _) (nat_div_add_le _ _ d hd)

theorem packSum_congr {W n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i = g i) :
    packSum W n f = packSum W n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [packSum]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem packSum_zero (W n : Nat) : packSum W n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [packSum, ih]

theorem packSum_add (W n : Nat) (f g : Nat → Nat) :
    packSum W n f + packSum W n g = packSum W n (fun i => f i + g i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [packSum]
    rw [Nat.add_mul]
    omega

theorem packSum_single {W n idx val : Nat} (hidx : idx < n) :
    packSum W n (fun i => if i == idx then val else 0) = val * 2 ^ (W * idx) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [packSum]
    by_cases h : n = idx
    · subst h
      have h0 : packSum W n (fun i => if i == n then val else 0) = 0 := by
        rw [packSum_congr (g := fun _ => 0)]
        · exact packSum_zero W n
        · intro i hi; simp [beq_false_of_ne (show i ≠ n by omega)]
      rw [h0, beq_self_eq_true]; simp
    · rw [ih (by omega), beq_false_of_ne h]; simp

theorem packSum_lt (W : Nat) : ∀ (n : Nat) (f : Nat → Nat),
    (∀ i < n, f i < 2 ^ W) → packSum W n f < 2 ^ (W * n)
  | 0, _, _ => by simp [packSum]
  | n + 1, f, hf => by
    simp only [packSum]
    have ih := packSum_lt W n f (fun i hi => hf i (by omega))
    have hn := hf n (by omega)
    have hmul : f n * 2 ^ (W * n) + 2 ^ (W * n) ≤ 2 ^ W * 2 ^ (W * n) := by
      have : f n + 1 ≤ 2 ^ W := hn
      calc f n * 2 ^ (W * n) + 2 ^ (W * n) = (f n + 1) * 2 ^ (W * n) := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ 2 ^ W * 2 ^ (W * n) := Nat.mul_le_mul_right _ this
    have hexp : 2 ^ W * 2 ^ (W * n) = 2 ^ (W * (n + 1)) := by
      rw [← Nat.pow_add, Nat.mul_succ, Nat.add_comm]
    omega

theorem packSum_split (W : Nat) : ∀ (n k : Nat) (f : Nat → Nat), k ≤ n →
    packSum W n f = packSum W k f + packSum W (n - k) (fun j => f (k + j)) * 2 ^ (W * k) := by
  intro n k f hkn
  induction n with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; simp [packSum]
  | succ n ih =>
    by_cases h : k = n + 1
    · subst h; simp [packSum]
    · have hkn' : k ≤ n := by omega
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      rw [hsub]
      simp only [packSum]
      rw [ih hkn', Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add]
      have hidx : k + (n - k) = n := by omega
      have hexp : W * (n - k) + W * k = W * n := by
        rw [← Nat.mul_add, Nat.add_comm, hidx]
      rw [hidx, hexp, Nat.add_assoc]

theorem laneOf_packSum {W n i : Nat} {f : Nat → Nat}
    (hf : ∀ j < n, f j < 2 ^ W) (hi : i < n) :
    laneOf W (packSum W n f) i = f i := by
  unfold laneOf
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
  have h1 := packSum_split W n i f (by omega)
  rw [h1]
  have hlo := packSum_lt W i f (fun j hj => hf j (by omega))
  have hpos : 0 < 2 ^ (W * i) := Nat.two_pow_pos _
  rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlo, Nat.zero_add]
  have hsub : 1 ≤ n - i := by omega
  have h2 := packSum_split W (n - i) 1 (fun j => f (i + j)) hsub
  rw [h2]
  simp only [packSum, Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf i hi)]

theorem testBit_packSum {W n k : Nat} {f : Nat → Nat}
    (hW : 0 < W) (hf : ∀ j < n, f j < 2 ^ W) :
    (packSum W n f).testBit k =
      if k / W < n then (f (k / W)).testBit (k % W) else false := by
  let q := k / W
  let r := k % W
  have hr : r < W := Nat.mod_lt k hW
  have hk : k = W * q + r := by
    have := Nat.div_add_mod k W
    dsimp [q, r]; omega
  by_cases hq : k / W < n
  · simp only [hq, ↓reduceIte]
    have hl := laneOf_packSum hf hq
    have htb : (laneOf W (packSum W n f) q).testBit r = (f q).testBit r := by rw [hl]
    rw [← htb]
    unfold laneOf
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.testBit_two_pow_sub_one, decide_eq_true hr, Bool.and_true, ← hk]
  · simp only [hq, ↓reduceIte]
    have hlt : packSum W n f < 2 ^ k := by
      have h1 := packSum_lt W n f hf
      have h2 : W * n ≤ k := by
        have : n ≤ q := by omega
        calc W * n ≤ W * q := Nat.mul_le_mul_left W this
          _ ≤ W * q + r := Nat.le_add_right _ _
          _ = k := hk.symm
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2)
    exact Nat.testBit_lt_two_pow hlt

theorem packSum_or {W n : Nat} {f g : Nat → Nat} (hW : 0 < W)
    (hf : ∀ i < n, f i < 2 ^ W) (hg : ∀ i < n, g i < 2 ^ W) :
    packSum W n f ||| packSum W n g = packSum W n (fun i => f i ||| g i) := by
  have hfg : ∀ i < n, (f i ||| g i) < 2 ^ W := fun i hi =>
    Nat.or_lt_two_pow (hf i hi) (hg i hi)
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or, testBit_packSum hW hf, testBit_packSum hW hg, testBit_packSum hW hfg]
  split
  · rw [Nat.testBit_or]
  · rfl

theorem packSum_and {W n : Nat} {f g : Nat → Nat} (hW : 0 < W)
    (hf : ∀ i < n, f i < 2 ^ W) (hg : ∀ i < n, g i < 2 ^ W) :
    packSum W n f &&& packSum W n g = packSum W n (fun i => f i &&& g i) := by
  have hfg : ∀ i < n, (f i &&& g i) < 2 ^ W := fun i hi =>
    Nat.lt_of_le_of_lt Nat.and_le_left (hf i hi)
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, testBit_packSum hW hf, testBit_packSum hW hg, testBit_packSum hW hfg]
  split
  · rw [Nat.testBit_and]
  · rfl

theorem packSum_sub {W n : Nat} {f g : Nat → Nat}
    (hge : ∀ i < n, g i ≤ f i) :
    packSum W n f - packSum W n g = packSum W n (fun i => f i - g i) := by
  have hadd : packSum W n (fun i => f i - g i) + packSum W n g = packSum W n f := by
    rw [packSum_add]
    exact packSum_congr (fun i hi => Nat.sub_add_cancel (hge i hi))
  exact Nat.sub_eq_of_eq_add hadd.symm

theorem packSum_mul_const (W n : Nat) (f : Nat → Nat) (c : Nat) :
    packSum W n f * c = packSum W n (fun i => f i * c) := by
  induction n with
  | zero => simp [packSum]
  | succ n ih =>
    simp only [packSum, Nat.add_mul, ih]
    rw [Nat.mul_right_comm]

theorem packSum_const_mul (W n : Nat) (c : Nat) (f : Nat → Nat) :
    c * packSum W n f = packSum W n (fun i => c * f i) := by
  rw [Nat.mul_comm, packSum_mul_const]
  exact packSum_congr (fun _ _ => Nat.mul_comm _ _)

theorem packSum_shiftRight_pow {W n s : Nat} (g : Nat → Nat) :
    (packSum W n (fun i => g i * 2 ^ s)) >>> s = packSum W n g := by
  rw [← packSum_mul_const, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos s)]

theorem packSum_xor_allMask {W n : Nat} {f : Nat → Nat} (hW : 0 < W)
    (hf : ∀ i < n, f i < 2 ^ W) :
    ((1 <<< (W * n)) - 1) ^^^ packSum W n f =
      packSum W n (fun i => ((1 <<< W) - 1) ^^^ f i) := by
  have hxf : ∀ i < n, (((1 <<< W) - 1) ^^^ f i) < 2 ^ W := fun i hi => by
    have hm : (1 <<< W) - 1 < 2 ^ W := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.sub_lt (Nat.two_pow_pos W) (by decide)
    exact Nat.xor_lt_two_pow hm (hf i hi)
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one,
      testBit_packSum hW hf, testBit_packSum hW hxf]
  by_cases hq : k / W < n
  · have hk : k < W * n := by
      have hr := Nat.mod_lt k hW
      have hdm := Nat.div_add_mod k W
      have : k / W + 1 ≤ n := hq
      have hmul : W * (k / W + 1) ≤ W * n := Nat.mul_le_mul_left W this
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    simp only [hq, ↓reduceIte, decide_eq_true hk]
    rw [Nat.testBit_xor, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one,
        decide_eq_true (Nat.mod_lt k hW)]
  · have hk : ¬ (k < W * n) := by
      have hdm := Nat.div_add_mod k W
      have : n ≤ k / W := by omega
      have hmul : W * n ≤ W * (k / W) := Nat.mul_le_mul_left W this
      omega
    simp only [hq, ↓reduceIte, decide_eq_false hk]
    rfl

/-- Geometric repetition `repLane W N c = packSum W N (fun _ => c)` for `c < 2^W`. -/
def repLane (W N c : Nat) : Nat :=
  c * (((1 <<< (W * N)) - 1) / ((1 <<< W) - 1))

theorem repLane_eq_packSum (W N c : Nat) (hW : 0 < W) :
    repLane W N c = packSum W N (fun _ => c) := by
  have hone : ((1 <<< (W * N)) - 1) / ((1 <<< W) - 1) = packSum W N (fun _ => 1) := by
    have hm_pos : 0 < (1 <<< W) - 1 := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      have : 2 ^ 1 ≤ 2 ^ W := Nat.pow_le_pow_right (show 0 < 2 by decide) hW
      omega
    have hmul : packSum W N (fun _ => 1) * ((1 <<< W) - 1) = (1 <<< (W * N)) - 1 := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftLeft_eq, Nat.one_mul]
      induction N with
      | zero => simp [packSum]
      | succ k ih =>
        simp only [packSum, Nat.one_mul, Nat.add_mul, ih]
        have hp1 : 1 ≤ 2 ^ (W * k) := Nat.two_pow_pos (W * k)
        have hp2 : 1 ≤ 2 ^ W := Nat.two_pow_pos W
        have hexp : 2 ^ (W * k) * 2 ^ W = 2 ^ (W * (k + 1)) := by
          rw [← Nat.pow_add, Nat.mul_succ]
        rw [Nat.mul_sub_left_distrib, Nat.mul_one, hexp]
        have hle : 2 ^ (W * k) ≤ 2 ^ (W * (k + 1)) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left W (Nat.le_succ k))
        omega
    rw [← hmul, Nat.mul_div_cancel _ hm_pos]
  unfold repLane
  rw [hone, packSum_const_mul]
  exact packSum_congr (fun _ _ => Nat.mul_one c)

/-- Exact GMP convolution dot product: extracts coefficient of `2^(W * (N - 1))` from `a * wRev`. -/
def dotPacked (W N a wRev : Nat) : Nat :=
  ((a * wRev) >>> (W * (N - 1))) &&& ((1 <<< W) - 1)

/-- Pure-Init proof of GMP convolution dot product!
    Requires `N ≥ 1` and `∀ i < N, ∀ j < N, (i + j = N - 1 → ...)`, specifically:
    `sumRange N (fun i => a i * w i) < 2^W` and `a i * w j` fits so lower diagonal `< 2^(W*(N-1))`.
    Clean sufficient condition: `∀ i < N, a i * wSum < 2^W` or `∀ i < N, w i < 2^(W/2)` and `a i < 2^(W/2)`
    and `N * (max_a) * (max_w) < 2^W` — even cleaner: `∑_{i<N} a i * (∑_{j<N} w j) < 2^W`! -/
theorem dotPacked_eq_sumRange {W N : Nat} {a w : Nat → Nat}
    (hN : 1 ≤ N)
    (hbound : sumRange N a * sumRange N w < 2 ^ W) :
    dotPacked W N (packSum W N a) (packSum W N (fun j => w (N - 1 - j))) =
      sumRange N (fun i => a i * w i) := by
  -- Expand product by double recursion into: lo (< 2^(W*(N-1))) + mid * 2^(W*(N-1)) + hi * 2^(W*N)!
  let M := N - 1
  have hN_eq : N = M + 1 := by omega
  let B := 2 ^ W
  have hB_pos : 0 < B := Nat.two_pow_pos W
  -- Helper: for each term `i < N`, split `a i * 2^(W*i) * packSum W N wRev` into lo, mid, hi!
  -- Specifically, `packSum W N wRev` splits at `j = M - i`:
  -- - `j < M - i`: exponent `W*(i+j) ≤ W*(M-1)`, value `< (a i * sumRange N w) * 2^(W*(M-1))`?
  -- Wait: even cleaner! Write `packSum W N wRev = loPart + w i * 2^(W*(M-i)) + hiPart * 2^(W*(M-i+1))`!
  have hterm : ∀ i < N,
      ∃ lo_i hi_i : Nat,
        a i * 2 ^ (W * i) * packSum W N (fun j => w (N - 1 - j)) =
          lo_i + (a i * w i) * 2 ^ (W * M) + hi_i * 2 ^ (W * N) ∧
        lo_i * B ≤ a i * sumRange N w * 2 ^ (W * M) := by
    intro i hi
    let k := M - i
    have hk_le : k ≤ N := by omega
    have hk1_le : k + 1 ≤ N := by omega
    have hsp1 := packSum_split W N k (fun j => w (N - 1 - j)) hk_le
    have hsp2 := packSum_split W (N - k) 1 (fun j => w (N - 1 - (k + j))) (by omega)
    have hNk : N - k - 1 = i := by omega
    have hidx : N - 1 - k = i := by omega
    -- Extract the 3 parts of `packSum W N wRev`:
    let P0 := packSum W k (fun j => w (N - 1 - j))
    let P2 := packSum W (N - k - 1) (fun j => w (N - 1 - (k + (1 + j))))
    have hrev_eq : packSum W N (fun j => w (N - 1 - j)) =
        P0 + w i * 2 ^ (W * k) + P2 * 2 ^ (W * (k + 1)) := by
      rw [hsp1, hsp2]
      simp only [packSum, Nat.add_zero, Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.zero_add, hidx]
      rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add]
      have hexp : W + W * k = W * (k + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      rw [hexp, Nat.add_assoc]
    have hP0_le : ∀ m ≤ N, packSum W m (fun j => w (N - 1 - j)) * B ≤ sumRange N w * 2 ^ (W * m) := by
      intro m hm
      induction m with
      | zero => simp [packSum]
      | succ m ihm =>
        simp only [packSum]
        have hgen : ∀ (q : Nat) (g : Nat → Nat), packSum W q g * B ≤ sumRange q g * 2 ^ (W * q) := by
          intro q g
          induction q with
          | zero => simp [packSum, sumRange]
          | succ q ihq =>
            simp only [packSum, sumRange, Nat.add_mul]
            have hpow : 2 ^ (W * q) * B = 2 ^ (W * (q + 1)) := by
              dsimp [B]; rw [← Nat.pow_add, Nat.mul_succ]
            have hle : 2 ^ (W * q) ≤ 2 ^ (W * (q + 1)) :=
              Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left W (Nat.le_succ q))
            calc packSum W q g * B + g q * 2 ^ (W * q) * B
                ≤ sumRange q g * 2 ^ (W * q) + g q * 2 ^ (W * (q + 1)) := by
                  rw [Nat.mul_assoc, hpow]
                  exact Nat.add_le_add_right ihq _
              _ ≤ sumRange q g * 2 ^ (W * (q + 1)) + g q * 2 ^ (W * (q + 1)) :=
                  Nat.add_le_add_right (Nat.mul_le_mul_left _ hle) _
        have hsr : sumRange (m + 1) (fun j => w (N - 1 - j)) ≤ sumRange N w := by
          -- Every `N - 1 - j` for `j < m + 1` is distinct in `[N - 1 - m, N - 1]`!
          -- Simpler: `sumRange N (fun j => w (N - 1 - j)) = sumRange N w`!
          have hrev_sum : ∀ (p q : Nat) (g : Nat → Nat),
              sumRange (p + q) g = sumRange p g + sumRange q (fun j => g (p + j)) := by
            intro p q g
            induction q with
            | zero => simp [sumRange]
            | succ q ihq =>
              rw [Nat.add_succ]
              simp only [sumRange, ihq, Nat.add_assoc]
          have hmono : ∀ (a b : Nat) (g : Nat → Nat), a ≤ b → sumRange a g ≤ sumRange b g := by
            intro a b g hab
            have h := hrev_sum a (b - a) g
            rw [Nat.add_sub_cancel' hab] at h
            omega
          have hsym : ∀ (n : Nat) (g : Nat → Nat),
              sumRange n (fun j => g (n - 1 - j)) = sumRange n g := by
            intro n
            induction n with
            | zero => intro g; rfl
            | succ n ihn =>
              intro g
              have hshift := hrev_sum 1 n g
              rw [Nat.add_comm 1 n] at hshift
              rw [hshift]
              simp only [sumRange, Nat.zero_add]
              have h0 : n + 1 - 1 - n = 0 := by omega
              rw [h0, Nat.add_comm (g 0)]
              congr 1
              rw [← ihn (fun j => g (1 + j))]
              exact sumRange_congr (fun j hj => by congr 1; omega)
          calc sumRange (m + 1) (fun j => w (N - 1 - j))
              ≤ sumRange N (fun j => w (N - 1 - j)) := hmono (m + 1) N _ hm
            _ = sumRange N w := hsym N w
        exact Nat.le_trans (hgen (m + 1) _) (Nat.mul_le_mul_right _ hsr)
    refine ⟨a i * 2 ^ (W * i) * P0, a i * P2, ?_, ?_⟩
    · rw [hrev_eq, Nat.mul_add, Nat.mul_add]
      have he1 : 2 ^ (W * i) * 2 ^ (W * k) = 2 ^ (W * M) := by
        rw [← Nat.pow_add, ← Nat.mul_add]
        congr 2; omega
      have he2 : 2 ^ (W * i) * 2 ^ (W * (k + 1)) = 2 ^ (W * N) := by
        rw [← Nat.pow_add, ← Nat.mul_add]
        congr 2; omega
      have hm1 : a i * 2 ^ (W * i) * (w i * 2 ^ (W * k)) = a i * w i * 2 ^ (W * M) := by
        calc a i * 2 ^ (W * i) * (w i * 2 ^ (W * k))
            = (a i * w i) * (2 ^ (W * i) * 2 ^ (W * k)) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm (2 ^ (W * i)), ← Nat.mul_assoc]
          _ = a i * w i * 2 ^ (W * M) := by rw [he1]
      have hm2 : a i * 2 ^ (W * i) * (P2 * 2 ^ (W * (k + 1))) = a i * P2 * 2 ^ (W * N) := by
        calc a i * 2 ^ (W * i) * (P2 * 2 ^ (W * (k + 1)))
            = (a i * P2) * (2 ^ (W * i) * 2 ^ (W * (k + 1))) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm (2 ^ (W * i)), ← Nat.mul_assoc]
          _ = a i * P2 * 2 ^ (W * N) := by rw [he2]
      rw [hm1, hm2]
    · have hP0 := hP0_le k hk_le
      have he1 : 2 ^ (W * i) * 2 ^ (W * k) = 2 ^ (W * M) := by
        rw [← Nat.pow_add, ← Nat.mul_add]; congr 2; omega
      calc a i * 2 ^ (W * i) * P0 * B
          = a i * 2 ^ (W * i) * (P0 * B) := Nat.mul_assoc _ _ _
        _ ≤ a i * 2 ^ (W * i) * (sumRange N w * 2 ^ (W * k)) := Nat.mul_le_mul_left _ hP0
        _ = a i * sumRange N w * (2 ^ (W * i) * 2 ^ (W * k)) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (2 ^ (W * i)), ← Nat.mul_assoc]
        _ = a i * sumRange N w * 2 ^ (W * M) := by rw [he1]
  -- Sum `hterm` over `i = 0 .. N - 1` by induction on `n ≤ N`!
  have hsum : ∀ n ≤ N,
      ∃ lo hi : Nat,
        packSum W n a * packSum W N (fun j => w (N - 1 - j)) =
          lo + sumRange n (fun i => a i * w i) * 2 ^ (W * M) + hi * 2 ^ (W * N) ∧
        lo * B ≤ sumRange n a * sumRange N w * 2 ^ (W * M) := by
    intro n hn
    induction n with
    | zero => exact ⟨0, 0, by simp [packSum, sumRange], by simp⟩
    | succ n ihn =>
      obtain ⟨lo1, hi1, heq1, hle1⟩ := ihn (by omega)
      obtain ⟨lo2, hi2, heq2, hle2⟩ := hterm n (by omega)
      refine ⟨lo1 + lo2, hi1 + hi2, ?_, ?_⟩
      · simp only [packSum, sumRange, Nat.add_mul]
        rw [heq1, heq2]
        omega
      · simp only [sumRange, Nat.add_mul]
        exact Nat.add_le_add hle1 hle2
  obtain ⟨lo, hi, heq, hle⟩ := hsum N (Nat.le_refl N)
  have hlo_lt : lo < 2 ^ (W * M) := by
    cases Nat.lt_or_ge lo (2 ^ (W * M)) with
    | inl h => exact h
    | inr h1 =>
      have h2 : 2 ^ (W * M) * B ≤ lo * B := Nat.mul_le_mul_right B h1
      have h3 : sumRange N a * sumRange N w * 2 ^ (W * M) < B * 2 ^ (W * M) :=
        Nat.mul_lt_mul_of_pos_right hbound (Nat.two_pow_pos _)
      rw [Nat.mul_comm B] at h3
      omega
  have hmid_lt : sumRange N (fun i => a i * w i) < B := by
    have hle_mid : sumRange N (fun i => a i * w i) ≤ sumRange N a * sumRange N w := by
      have hw_le_gen : ∀ m i, i < m → w i ≤ sumRange m w := by
        intro m
        induction m with
        | zero => intro _ hi; omega
        | succ q ihq =>
          intro i hi
          simp only [sumRange]
          by_cases h : i = q
          · subst h; omega
          · have := ihq i (by omega); omega
      have hw_le : ∀ i < N, w i ≤ sumRange N w := hw_le_gen N
      calc sumRange N (fun i => a i * w i)
          ≤ sumRange N (fun i => a i * sumRange N w) :=
            sumRange_le_of_le (fun i hi => Nat.mul_le_mul_left _ (hw_le i hi))
        _ = sumRange N a * sumRange N w := sumRange_mul_right N a (sumRange N w)
    exact Nat.lt_of_le_of_lt hle_mid hbound
  unfold dotPacked
  rw [heq, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
  have hpowN : 2 ^ (W * N) = B * 2 ^ (W * M) := by
    dsimp [B]; rw [← Nat.pow_add, hN_eq, Nat.mul_succ, Nat.add_comm]
  rw [hpowN, ← Nat.mul_assoc, Nat.add_assoc, ← Nat.add_mul]
  rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlo_lt, Nat.zero_add]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmid_lt]

/-! ## Section 3: Exact Linear Stop-Weight Soundness for `treeGap18` -/

/-- Packing parameters for the 41-lane non-root stop weights `rejW`. -/
def N_REJ : Nat := 41
def RW : Nat := 80
def RLANE_MASK : Nat := (1 <<< RW) - 1

/-- Dot product of `stops : List Int` against packed 80-bit-lane `wPack`. -/
def rejDotAux : Nat → List Int → Nat → Int → Int
  | _, [], _, acc => acc
  | r, s :: ss, wPack, acc =>
    let w := (wPack >>> (RW * r)) &&& RLANE_MASK
    rejDotAux (r + 1) ss wPack (acc + s * (w : Int))

def rejDot (stops : List Int) (wPack : Nat) : Int :=
  rejDotAux 0 stops wPack 0

theorem rejDotAux_add_acc : ∀ (r : Nat) (stops : List Int) (wPack : Nat) (acc : Int),
    rejDotAux r stops wPack acc = acc + rejDotAux r stops wPack 0
  | _, [], _, acc => by simp [rejDotAux]
  | r, s :: ss, wPack, acc => by
    simp only [rejDotAux]
    rw [rejDotAux_add_acc (r + 1) ss wPack (acc + _),
        rejDotAux_add_acc (r + 1) ss wPack (0 + _)]
    omega

theorem rejDotAux_packSum_add : ∀ (r : Nat) (stops : List Int) (f g : Nat → Nat),
    (∀ i < N_REJ, f i + g i < 2 ^ RW) →
    (∀ i, N_REJ ≤ i → f i = 0 ∧ g i = 0) →
    rejDotAux r stops (packSum RW N_REJ (fun i => f i + g i)) 0 =
      rejDotAux r stops (packSum RW N_REJ f) 0 +
      rejDotAux r stops (packSum RW N_REJ g) 0
  | _, [], _, _, _, _ => by simp [rejDotAux]
  | r, s :: ss, f, g, hfg, hzero => by
    simp only [rejDotAux]
    rw [rejDotAux_add_acc, rejDotAux_add_acc (r + 1) ss (packSum RW N_REJ f),
        rejDotAux_add_acc (r + 1) ss (packSum RW N_REJ g)]
    rw [rejDotAux_packSum_add (r + 1) ss f g hfg hzero]
    have hlane : ∀ (h : Nat → Nat), (∀ i < N_REJ, h i < 2 ^ RW) →
        ((packSum RW N_REJ h >>> (RW * r)) &&& RLANE_MASK) = if r < N_REJ then h r else 0 := by
      intro h hh
      by_cases hr : r < N_REJ
      · simp only [hr, ↓reduceIte]
        exact laneOf_packSum hh hr
      · simp only [hr, ↓reduceIte]
        have hlt : packSum RW N_REJ h < 2 ^ (RW * r) := by
          have h1 := packSum_lt RW N_REJ h hh
          have h2 : RW * N_REJ ≤ RW * r := Nat.mul_le_mul_left RW (by omega)
          exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2)
        rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]; simp
    have hf : ∀ i < N_REJ, f i < 2 ^ RW := fun i hi => by have := hfg i hi; omega
    have hg : ∀ i < N_REJ, g i < 2 ^ RW := fun i hi => by have := hfg i hi; omega
    rw [hlane _ hfg, hlane _ hf, hlane _ hg]
    by_cases hr : r < N_REJ
    · simp only [hr, ↓reduceIte]; rw [Int.natCast_add, Int.mul_add]; omega
    · simp only [hr, ↓reduceIte]; omega

/-- Pure-Init non-root rejected weight & count collector mirroring `treeGap18`. -/
def rejNodeLoop (accIdxs : List Nat) (lim q : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, wPack, cnt => (wPack, cnt)
  | r + 1, wPack, cnt =>
    if accIdxs.contains r then rejNodeLoop accIdxs lim q r wPack cnt
    else rejNodeLoop accIdxs lim q r (wPack + (q <<< (RW * r))) (cnt + 1)

/-- Soundness of `sumRejStops` vs `rejDot` on a single non-root node with `lim ≤ N_REJ`. -/
def sumRejStops_spec_w (accIdxs : List Nat) (lim phi : Nat) (r : Nat) : Nat :=
  if r < lim && !(accIdxs.contains r) then (OrdS18.toNat + (phi - 1)) / phi else 0

def sumRejStops_spec_c (accIdxs : List Nat) (lim : Nat) : Nat :=
  sumRange lim (fun r => if !(accIdxs.contains r) then 1 else 0)

theorem rejDot_nonneg_of_stops_nonneg : ∀ (r : Nat) (stops : List Int) (wPack : Nat),
    (∀ s ∈ stops, 0 ≤ s) → 0 ≤ rejDotAux r stops wPack 0
  | _, [], _, _ => by simp [rejDotAux]
  | r, s :: ss, wPack, hss => by
    simp only [rejDotAux]
    rw [rejDotAux_add_acc]
    have hs : 0 ≤ s := hss s (List.Mem.head _)
    have hrest := rejDot_nonneg_of_stops_nonneg (r + 1) ss wPack (fun x hx => hss x (List.Mem.tail _ hx))
    have hmul : 0 ≤ s * (((wPack >>> (RW * r)) &&& RLANE_MASK : Nat) : Int) :=
      Int.mul_nonneg hs (Int.natCast_nonneg _)
    omega

theorem int_div_add_le_nonneg {a b : Int} {d : Nat} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < d) :
    a / (Int.ofNat d) + b / (Int.ofNat d) ≤ (a + b) / (Int.ofNat d) := by
  cases a with
  | negSucc _ => omega
  | ofNat m =>
    cases b with
    | negSucc _ => omega
    | ofNat n =>
      change Int.ofNat (m / d) + Int.ofNat (n / d) ≤ Int.ofNat ((m + n) / d)
      exact Int.ofNat_le.mpr (nat_div_add_le m n d hd)

theorem sumRejStops_le_rejDot (accIdxs : List Nat) (lim phi : Nat)
    (hlim : lim ≤ N_REJ) (hphi : 0 < phi) (stops : List Int) (hstops : ∀ s ∈ stops, 0 ≤ s) :
    sumRejStops accIdxs lim phi 0 stops 0 ≤
      rejDot stops (packSum RW N_REJ (sumRejStops_spec_w accIdxs lim phi)) / OrdS18 +
        (sumRejStops_spec_c accIdxs lim : Int) := by
  -- Prove generalized starting from index `j`, remaining `stops`!
  have hgen : ∀ (j : Nat) (ss : List Int) (acc : Int),
      (∀ s ∈ ss, 0 ≤ s) →
      sumRejStops accIdxs lim phi j ss acc ≤
        acc +
        rejDotAux j ss (packSum RW N_REJ (sumRejStops_spec_w accIdxs lim phi)) 0 / OrdS18 +
        (sumRange (lim - j) (fun t => if !(accIdxs.contains (j + t)) then 1 else 0) : Int) := by
    intro j ss
    induction ss generalizing j with
    | nil =>
      intro acc _
      simp only [sumRejStops, rejDotAux]
      have : (0 : Int) / OrdS18 = 0 := rfl
      rw [this]; omega
    | cons s ss ih =>
      intro acc hss
      unfold sumRejStops
      by_cases hge : j ≥ lim
      · simp only [hge, ↓reduceIte]
        have hsub : lim - j = 0 := by omega
        rw [hsub]; simp only [sumRange]
        have hnn := rejDot_nonneg_of_stops_nonneg j (s :: ss)
          (packSum RW N_REJ (sumRejStops_spec_w accIdxs lim phi)) hss
        have hd : 0 ≤ rejDotAux j (s :: ss)
            (packSum RW N_REJ (sumRejStops_spec_w accIdxs lim phi)) 0 / OrdS18 :=
          Int.ediv_nonneg hnn (show (0 : Int) ≤ OrdS18 by decide)
        omega
      · simp only [hge, ↓reduceIte]
        have hj_lt : j < lim := by omega
        have hjN : j < N_REJ := by omega
        have hs0 : 0 ≤ s := hss s (List.Mem.head _)
        have htail : ∀ x ∈ ss, 0 ≤ x := fun x hx => hss x (List.Mem.tail _ hx)
        have hrec := ih (j + 1)
          (if accIdxs.contains j then acc else acc + ceilDiv s (phi : Int)) htail
        -- Unfold `rejDotAux j (s :: ss)` and split off term `j`!
        have hw_lt : ∀ i < N_REJ, sumRejStops_spec_w accIdxs lim phi i < 2 ^ RW := by
          intro i _
          unfold sumRejStops_spec_w
          split
          · have h1 : (OrdS18.toNat + (phi - 1)) / phi ≤ OrdS18.toNat := by
              calc (OrdS18.toNat + (phi - 1)) / phi
                  ≤ (OrdS18.toNat * phi + (phi - 1)) / phi := by
                    apply Nat.div_le_div_right
                    have : OrdS18.toNat ≤ OrdS18.toNat * phi := Nat.le_mul_of_pos_right _ hphi
                    omega
                _ = OrdS18.toNat + (phi - 1) / phi := by
                    rw [Nat.mul_comm, Nat.mul_add_div hphi]
                _ = OrdS18.toNat := by
                    rw [Nat.div_eq_of_lt (show phi - 1 < phi by omega), Nat.add_zero]
            have h2 : OrdS18.toNat < 2 ^ RW := by decide
            omega
          · exact Nat.two_pow_pos RW
        have hlane : ((packSum RW N_REJ (sumRejStops_spec_w accIdxs lim phi) >>> (RW * j)) &&& RLANE_MASK) =
            sumRejStops_spec_w accIdxs lim phi j := laneOf_packSum hw_lt hjN
        have hdot_step : rejDotAux j (s :: ss)
              (packSum RW N_REJ (sumRejStops_spec_w accIdxs lim phi)) 0 =
            s * (sumRejStops_spec_w accIdxs lim phi j : Int) +
            rejDotAux (j + 1) ss (packSum RW N_REJ (sumRejStops_spec_w accIdxs lim phi)) 0 := by
          simp only [rejDotAux, hlane]
          rw [rejDotAux_add_acc]; omega
        -- Split `sumRange (lim - j)` at 0:
        have hsr_split : sumRange (lim - j) (fun t => if !(accIdxs.contains (j + t)) then 1 else 0) =
            (if !(accIdxs.contains j) then 1 else 0) +
            sumRange (lim - (j + 1)) (fun t => if !(accIdxs.contains (j + 1 + t)) then 1 else 0) := by
          have hsub : lim - j = 1 + (lim - (j + 1)) := by omega
          rw [hsub]
          have hsplit : ∀ (m : Nat) (g : Nat → Nat),
              sumRange (1 + m) g = g 0 + sumRange m (fun t => g (1 + t)) := by
            intro m g
            induction m with
            | zero => simp [sumRange]
            | succ m ihm =>
              rw [Nat.add_succ]; simp only [sumRange, ihm, Nat.add_assoc]
          rw [hsplit]
          simp only [Nat.add_zero]
          congr 1
          exact sumRange_congr (fun t _ => by rw [Nat.add_assoc])
        rw [hdot_step, hsr_split]
        have hdiv_add := int_div_add_le_nonneg
          (a := s * (sumRejStops_spec_w accIdxs lim phi j : Int))
          (b := rejDotAux (j + 1) ss (packSum RW N_REJ (sumRejStops_spec_w accIdxs lim phi)) 0)
          (d := OrdS18.toNat)
          (Int.mul_nonneg hs0 (Int.natCast_nonneg _))
          (rejDot_nonneg_of_stops_nonneg (j + 1) ss _ htail)
          (by decide)
        change _ / OrdS18 + _ / OrdS18 ≤ _ / OrdS18 at hdiv_add
        by_cases hc : accIdxs.contains j = true
        · have hw0 : sumRejStops_spec_w accIdxs lim phi j = 0 := by
            unfold sumRejStops_spec_w; rw [hc]; simp
          rw [hw0]
          simp only [hc, ↓reduceIte, Bool.not_true, Bool.false_eq_true, Nat.zero_add] at hrec ⊢
          have h0 : s * ((0 : Nat) : Int) = 0 := Int.mul_zero s
          rw [h0, Int.zero_add]
          exact hrec
        · have hcf : accIdxs.contains j = false := by
            cases h : accIdxs.contains j with | false => rfl | true => exact absurd h hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hrec ⊢
          have hw_val : sumRejStops_spec_w accIdxs lim phi j = (OrdS18.toNat + (phi - 1)) / phi := by
            unfold sumRejStops_spec_w
            simp only [hj_lt, decide_eq_true_eq, hcf, Bool.not_false, Bool.and_true, ↓reduceIte]
          have hterm_le : ceilDiv s (phi : Int) ≤
              (s * (sumRejStops_spec_w accIdxs lim phi j : Int)) / OrdS18 + 1 := by
            rw [hw_val]
            cases s with
            | negSucc _ => omega
            | ofNat sn =>
              change ceilDiv (sn : Int) (phi : Int) ≤
                ((sn : Int) * (((OrdS18.toNat + (phi - 1)) / phi : Nat) : Int)) / (OrdS18.toNat : Int) + 1
              rw [ceilDiv_ofNat sn phi hphi]
              have hc1 := ceilDiv_le_mul_ceil_div_add_one sn phi OrdS18.toNat hphi (by decide)
              exact Int.ofNat_le.mpr hc1
          have hcast : ((1 + sumRange (lim - (j + 1)) (fun t => if !accIdxs.contains (j + 1 + t) then 1 else 0) : Nat) : Int) =
              1 + (sumRange (lim - (j + 1)) (fun t => if !accIdxs.contains (j + 1 + t) then 1 else 0) : Int) := by
            rw [Int.natCast_add]; rfl
          rw [hcast]
          omega
  have h0 := hgen 0 stops 0 hstops
  simp only [Nat.sub_zero, Nat.zero_add, Int.zero_add] at h0
  exact h0

/-! ## Section 4: `LaneTrie` & 5,244-Lane GMP SWAR Soundness for `computeTreeMoments18` -/

def N_LANES : Nat := 6548
def W : Nat := 160
def LANE_MASK : Nat := (1 <<< W) - 1
def HALF_BIAS : Nat := 1 <<< 76
def SIGN_BIT : Nat := 76
def TOT_BITS : Nat := N_LANES * W
def ALL_MASK : Nat := (1 <<< TOT_BITS) - 1
def BIAS_VEC : Nat := repLane W N_LANES HALF_BIAS
def SIGN_MASK : Nat := repLane W N_LANES (1 <<< SIGN_BIT)

/-- Compact binary trie of conductor masks storing `(lane, logHi, phi, prim)` at each valid mask. -/
inductive LaneTrie : Type where
  | empty
  | node (entry : Option (Nat × Int × Nat × Nat)) (b0 b1 : LaneTrie)
  deriving Repr, Inhabited

def LaneTrie.lookup : Nat → Nat → LaneTrie → Option (Nat × Int × Nat × Nat)
  | _, _, .empty => none
  | 0, _, .node e _ _ => e
  | fuel + 1, mask, .node e b0 b1 =>
    if mask == 0 then e
    else if mask % 2 == 0 then LaneTrie.lookup fuel (mask / 2) b0
    else LaneTrie.lookup fuel (mask / 2) b1

/-- Collect all `(lane, logHi, phi, prim)` entries in pre-order (matching `CondTrie.foldMoments`). -/
def LaneTrie.collectAux : LaneTrie → List (Nat × Int × Nat × Nat) → List (Nat × Int × Nat × Nat)
  | .empty, acc => acc
  | .node e b0 b1, acc =>
    let acc1 := LaneTrie.collectAux b1 acc
    let acc2 := LaneTrie.collectAux b0 acc1
    match e with
    | none => acc2
    | some x => x :: acc2

def LaneTrie.collect (lt : LaneTrie) : List (Nat × Int × Nat × Nat) :=
  LaneTrie.collectAux lt []

/-- Check that `lt` has exact lanes `0 .. N_LANES - 1` in pre-order, `lane 0` has `logHi = 0`,
    and every lane has `0 < phi`, `0 ≤ logHi ≤ 13 * OrdS18`. -/
def checkLaneTrieWF (lt : LaneTrie) : Bool :=
  let rec go : Nat → List (Nat × Int × Nat × Nat) → Bool
    | i, [] => i == N_LANES
    | i, (ln, lg, ph, _pr) :: rest =>
      (ln == i) &&
      (if i == 0 then lg == 0 else true) &&
      Nat.ble 1 ph &&
      bleInt 0 lg &&
      bleInt lg (13 * OrdS18) &&
      go (i + 1) rest
  go 0 lt.collect

/-- Signed net value of lane `i` represented by `(p i, q i)`. -/
def signedVal (p q : Nat → Nat) (i : Nat) : Int :=
  (p i : Int) - (q i : Int)

/-- Up-value `max (-val) (val + nodeCount)` for a present lane `i`, `0` if absent. -/
def upNatAt (p q b : Nat → Nat) (nodeCount : Nat) (i : Nat) : Nat :=
  if b i == 1 then
    let v := signedVal p q i
    (max (-v) (v + (nodeCount : Int))).toNat
  else 0

/-- 8-GMP-op simultaneous `upVec` computation across all `N_LANES = 6548` lanes! -/
def computeUpVec (posVec negVec presBit nodeCount : Nat) : Nat :=
  let cntVec := presBit * nodeCount
  let test := BIAS_VEC + 2 * posVec + cntVec - 2 * negVec
  let geBits := test &&& SIGN_MASK
  let geLane := (geBits >>> SIGN_BIT) * LANE_MASK
  let ltLane := ALL_MASK ^^^ geLane
  let posPart := ((posVec + cntVec) &&& geLane) - (negVec &&& geLane)
  let negPart := (negVec &&& ltLane) - (posVec &&& ltLane)
  posPart + negPart

theorem computeUpVec_eq_packSum {p q b : Nat → Nat} {nodeCount : Nat}
    (hb : ∀ i < N_LANES, b i ≤ 1)
    (habs : ∀ i < N_LANES, b i = 0 → p i = 0 ∧ q i = 0)
    (hp : ∀ i < N_LANES, 2 * p i + nodeCount < HALF_BIAS)
    (hq : ∀ i < N_LANES, 2 * q i < HALF_BIAS) :
    computeUpVec (packSum W N_LANES p) (packSum W N_LANES q) (packSum W N_LANES b) nodeCount =
      packSum W N_LANES (upNatAt p q b nodeCount) := by
  have hW : 0 < W := by decide
  have hSB : SIGN_BIT < W := by decide
  have hHB_eq : HALF_BIAS = 2 ^ SIGN_BIT := rfl
  have h2HB_lt : 2 * HALF_BIAS < 2 ^ W := by decide
  have hp_lt : ∀ i < N_LANES, p i < 2 ^ W := fun i hi => by have := hp i hi; omega
  have hq_lt : ∀ i < N_LANES, q i < 2 ^ W := fun i hi => by have := hq i hi; omega
  have hb_lt : ∀ i < N_LANES, b i < 2 ^ W := fun i hi => by
    have h1 := hb i hi
    have h2 : 1 < 2 ^ W := by decide
    omega
  unfold computeUpVec
  -- 1. `cntVec = packSum W N_LANES (fun i => b i * nodeCount)`
  have hcnt : packSum W N_LANES b * nodeCount = packSum W N_LANES (fun i => b i * nodeCount) :=
    packSum_mul_const W N_LANES b nodeCount
  rw [hcnt]
  -- 2. `test = packSum W N_LANES tFun` where `tFun i = HALF_BIAS + 2 * p i + b i * nodeCount - 2 * q i`
  let tFun : Nat → Nat := fun i => HALF_BIAS + 2 * p i + b i * nodeCount - 2 * q i
  have htest_eq : BIAS_VEC + 2 * packSum W N_LANES p + packSum W N_LANES (fun i => b i * nodeCount) -
      2 * packSum W N_LANES q = packSum W N_LANES tFun := by
    unfold BIAS_VEC
    rw [repLane_eq_packSum W N_LANES HALF_BIAS hW,
        packSum_const_mul W N_LANES 2 p, packSum_const_mul W N_LANES 2 q,
        packSum_add, packSum_add]
    exact packSum_sub (fun i hi => by have := hq i hi; omega)
  dsimp only; rw [htest_eq]
  have ht_lt : ∀ i < N_LANES, tFun i < 2 ^ W := fun i hi => by
    have := hp i hi; have := hq i hi; have := hb i hi
    have hbc : b i * nodeCount ≤ nodeCount := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hb i hi) with h0 | h1
      · simp [h0]
      · simp [h1]
    dsimp [tFun]; omega
  -- 3. `geBits = packSum W N_LANES (fun i => (if 2 * q i ≤ 2 * p i + b i * nodeCount then 1 else 0) * 2^SIGN_BIT)`
  let geFlag : Nat → Nat := fun i => if 2 * q i ≤ 2 * p i + b i * nodeCount then 1 else 0
  have hgeBits : packSum W N_LANES tFun &&& SIGN_MASK =
      packSum W N_LANES (fun i => geFlag i * 2 ^ SIGN_BIT) := by
    unfold SIGN_MASK
    rw [repLane_eq_packSum W N_LANES (1 <<< SIGN_BIT) hW]
    have hsm_lt : ∀ i < N_LANES, (1 <<< SIGN_BIT) < 2 ^ W := fun _ _ => by decide
    rw [packSum_and hW ht_lt hsm_lt]
    refine packSum_congr (fun i hi => ?_)
    have h2p : 2 * p i + b i * nodeCount < 2 ^ SIGN_BIT := by
      have := hp i hi
      have hbc : b i * nodeCount ≤ nodeCount := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hb i hi) with h0 | h1
        · simp [h0]
        · simp [h1]
      omega
    have h2q : 2 * q i < 2 ^ SIGN_BIT := hq i hi
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
    by_cases hk : SIGN_BIT = k
    · subst hk
      simp only [decide_true, Bool.and_true]
      dsimp only [tFun, geFlag]
      by_cases hcmp : 2 * q i ≤ 2 * p i + b i * nodeCount
      · simp only [hcmp, ↓reduceIte, Nat.one_mul, Nat.testBit_two_pow, decide_true]
        have hval : HALF_BIAS + 2 * p i + b i * nodeCount - 2 * q i =
            2 ^ SIGN_BIT + (2 * p i + b i * nodeCount - 2 * q i) := by rw [hHB_eq]; omega
        rw [hval, Nat.testBit_eq_decide_div_mod_eq]
        have hrem : 2 * p i + b i * nodeCount - 2 * q i < 2 ^ SIGN_BIT := by omega
        have hdiv : (2 ^ SIGN_BIT + (2 * p i + b i * nodeCount - 2 * q i)) / 2 ^ SIGN_BIT = 1 := by
          rw [Nat.add_comm, Nat.add_div_right _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hrem]
        rw [hdiv]; decide
      · simp only [hcmp, ↓reduceIte, Nat.zero_mul, Nat.zero_testBit]
        have hlt : HALF_BIAS + 2 * p i + b i * nodeCount - 2 * q i < 2 ^ SIGN_BIT := by
          rw [hHB_eq]; omega
        exact Nat.testBit_lt_two_pow hlt
    · simp only [decide_eq_false hk, Bool.and_false]
      dsimp only [geFlag]
      split
      · rw [Nat.one_mul, Nat.testBit_two_pow, decide_eq_false hk]
      · simp
  rw [hgeBits, packSum_shiftRight_pow geFlag, packSum_mul_const]
  -- 4. `geLane` and `ltLane`
  have hgeLane_lt : ∀ i < N_LANES, geFlag i * LANE_MASK < 2 ^ W := fun i _ => by
    dsimp [geFlag, LANE_MASK]
    split
    · rw [Nat.one_mul, Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.sub_lt (Nat.two_pow_pos W) (by decide)
    · simp [Nat.two_pow_pos W]
  have hltLane : ALL_MASK ^^^ packSum W N_LANES (fun i => geFlag i * LANE_MASK) =
      packSum W N_LANES (fun i => (1 - geFlag i) * LANE_MASK) := by
    unfold ALL_MASK TOT_BITS
    rw [Nat.mul_comm N_LANES W, packSum_xor_allMask hW hgeLane_lt]
    refine packSum_congr (fun i _ => ?_)
    dsimp only [geFlag, LANE_MASK]
    split
    · rw [Nat.one_mul, Nat.sub_self, Nat.zero_mul, Nat.xor_self]
    · rw [Nat.zero_mul, Nat.sub_zero, Nat.one_mul, Nat.xor_zero]
  rw [hltLane]
  -- 5. Combine `posPart + negPart` lane-by-lane!
  have hltLane_lt : ∀ i < N_LANES, (1 - geFlag i) * LANE_MASK < 2 ^ W := fun i _ => by
    dsimp [geFlag, LANE_MASK]
    split
    · simp [Nat.two_pow_pos W]
    · rw [Nat.sub_zero, Nat.one_mul, Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.sub_lt (Nat.two_pow_pos W) (by decide)
  have hpc_lt : ∀ i < N_LANES, p i + b i * nodeCount < 2 ^ W := fun i hi => by
    have := hp i hi
    have hbc : b i * nodeCount ≤ nodeCount := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hb i hi) with h0 | h1
      · simp [h0]
      · simp [h1]
    omega
  rw [packSum_add, packSum_and hW hpc_lt hgeLane_lt, packSum_and hW hq_lt hgeLane_lt,
      packSum_and hW hq_lt hltLane_lt, packSum_and hW hp_lt hltLane_lt]
  have hand_mask : ∀ x : Nat, x < 2 ^ W → x &&& LANE_MASK = x := fun x hx => by
    unfold LANE_MASK
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]
  have hsub1 : ∀ i < N_LANES, (q i &&& (geFlag i * LANE_MASK)) ≤ ((p i + b i * nodeCount) &&& (geFlag i * LANE_MASK)) := by
    intro i hi
    dsimp only [geFlag]
    split
    · rename_i hcmp
      rw [Nat.one_mul, hand_mask _ (hq_lt i hi), hand_mask _ (hpc_lt i hi)]
      omega
    · rw [Nat.zero_mul, Nat.and_zero, Nat.and_zero]; exact Nat.le_refl 0
  have hsub2 : ∀ i < N_LANES, (p i &&& ((1 - geFlag i) * LANE_MASK)) ≤ (q i &&& ((1 - geFlag i) * LANE_MASK)) := by
    intro i hi
    dsimp only [geFlag]
    split
    · rw [Nat.sub_self, Nat.zero_mul, Nat.and_zero, Nat.and_zero]; exact Nat.le_refl 0
    · rename_i hcmp
      rw [Nat.sub_zero, Nat.one_mul, hand_mask _ (hp_lt i hi), hand_mask _ (hq_lt i hi)]
      omega
  rw [packSum_sub hsub1, packSum_sub hsub2, packSum_add]
  refine packSum_congr (fun i hi => ?_)
  unfold upNatAt signedVal
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hb i hi) with hb0 | hb1
  · obtain ⟨hp0, hq0⟩ := habs i hi hb0
    simp [hb0, hp0, hq0, geFlag]
  · dsimp only [geFlag]
    rw [hb1]
    simp only [beq_self_eq_true, ↓reduceIte, Nat.one_mul]
    by_cases hcmp : 2 * q i ≤ 2 * p i + nodeCount
    · simp only [hcmp, ↓reduceIte, Nat.one_mul, Nat.sub_self, Nat.zero_mul, Nat.and_zero, Nat.add_zero]
      have hpc1 : p i + nodeCount < 2 ^ W := by simpa [hb1] using hpc_lt i hi
      rw [hand_mask _ hpc1, hand_mask _ (hq_lt i hi)]
      have hmax : max (-((p i : Int) - (q i : Int))) ((p i : Int) - (q i : Int) + (nodeCount : Int)) =
          ((p i : Int) - (q i : Int) + (nodeCount : Int)) := by omega
      rw [hmax]; omega
    · simp only [hcmp, ↓reduceIte, Nat.zero_mul, Nat.and_zero, Nat.sub_zero, Nat.one_mul, Nat.zero_add]
      rw [hand_mask _ (hq_lt i hi), hand_mask _ (hp_lt i hi)]
      have hmax : max (-((p i : Int) - (q i : Int))) ((p i : Int) - (q i : Int) + (nodeCount : Int)) =
          -((p i : Int) - (q i : Int)) := by omega
      rw [hmax]; omega

/-- Structural conformity of a `CondTrie` to a `LaneTrie` and abstract lane arrays `(p, q, b)`. -/
def Conforms (p q b : Nat → Nat) : CondTrie → LaneTrie → Prop
  | .empty, .empty => True
  | .empty, .node oe lb0 lb1 =>
    (match oe with
     | none => True
     | some (i, _, _, _) => b i = 0 ∧ p i = 0 ∧ q i = 0) ∧
    Conforms p q b .empty lb0 ∧ Conforms p q b .empty lb1
  | .node _ _ _ _ _ _ _, .empty => False
  | .node pres val logHi phi prim tb0 tb1, .node oe lb0 lb1 =>
    (if pres then
       ∃ i, oe = some (i, logHi, phi, prim) ∧ b i = 1 ∧ signedVal p q i = val
     else
       match oe with
       | none => True
       | some (i, _, _, _) => b i = 0 ∧ p i = 0 ∧ q i = 0) ∧
    Conforms p q b tb0 lb0 ∧ Conforms p q b tb1 lb1

theorem Conforms_empty_zero (lt : LaneTrie) :
    Conforms (fun _ => 0) (fun _ => 0) (fun _ => 0) .empty lt := by
  induction lt with
  | empty => trivial
  | node oe lb0 lb1 ih0 ih1 =>
    refine ⟨?_, ih0, ih1⟩
    cases oe with
    | none => trivial
    | some x => exact ⟨rfl, rfl, rfl⟩

/-- Every lane appearing in `lt` satisfies `P`. -/
def AllLanesIn (P : Nat → Prop) : LaneTrie → Prop
  | .empty => True
  | .node oe b0 b1 =>
    (match oe with | none => True | some (i, _, _, _) => P i) ∧
    AllLanesIn P b0 ∧ AllLanesIn P b1

theorem Conforms_congr {p1 q1 b1 p2 q2 b2 : Nat → Nat} {tr : CondTrie} {lt : LaneTrie}
    (hc : Conforms p1 q1 b1 tr lt)
    (heq : AllLanesIn (fun i => p1 i = p2 i ∧ q1 i = q2 i ∧ b1 i = b2 i) lt) :
    Conforms p2 q2 b2 tr lt := by
  induction lt generalizing tr with
  | empty =>
    cases tr with
    | empty => trivial
    | node _ _ _ _ _ _ _ => exact hc
  | node oe lb0 lb1 ih0 ih1 =>
    rcases heq with ⟨he, he0, he1⟩
    cases tr with
    | empty =>
      rcases hc with ⟨h0, hc0, hc1⟩
      refine ⟨?_, ih0 hc0 he0, ih1 hc1 he1⟩
      cases oe with
      | none => trivial
      | some x =>
        rcases x with ⟨i, lg, ph, pr⟩
        rcases he with ⟨hp, hq, hb⟩
        rcases h0 with ⟨hbi, hpi, hqi⟩
        exact ⟨hb ▸ hbi, hp ▸ hpi, hq ▸ hqi⟩
    | node pres val logHi phi prim tb0 tb1 =>
      rcases hc with ⟨h0, hc0, hc1⟩
      refine ⟨?_, ih0 hc0 he0, ih1 hc1 he1⟩
      cases pres with
      | true =>
        simp only [↓reduceIte] at h0 ⊢
        rcases h0 with ⟨i, hoe, hbi, hsv⟩
        rw [hoe] at he
        rcases he with ⟨hp, hq, hb⟩
        refine ⟨i, hoe, hb ▸ hbi, ?_⟩
        unfold signedVal at hsv ⊢
        rw [← hp, ← hq]; exact hsv
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h0 ⊢
        cases oe with
        | none => trivial
        | some x =>
          rcases x with ⟨i, lg, ph, pr⟩
          rcases he with ⟨hp, hq, hb⟩
          rcases h0 with ⟨hbi, hpi, hqi⟩
          exact ⟨hb ▸ hbi, hp ▸ hpi, hq ▸ hqi⟩

/-- Positive and negative `Nat` parts of an `Int`. -/
def posPart (v : Int) : Nat := if bleInt 0 v then v.toNat else 0
def negPart (v : Int) : Nat := if bleInt 0 v then 0 else (-v).toNat

theorem posPart_sub_negPart (v : Int) : (posPart v : Int) - (negPart v : Int) = v := by
  unfold posPart negPart
  cases h : bleInt 0 v with
  | true =>
    have hv := (bleInt_eq_true_iff 0 v).mp h
    simp; omega
  | false =>
    have hnv : ¬ (0 ≤ v) := fun hle => by rw [(bleInt_eq_true_iff 0 v).mpr hle] at h; cases h
    simp; omega

/-- Distinctness of lanes in `LaneTrie`: `idx` does not appear in a sub-trie! -/
def NotInTrie (idx : Nat) (lt : LaneTrie) : Prop :=
  AllLanesIn (fun i => i ≠ idx) lt

/-- No duplicate lane indices anywhere in `lt`. -/
def LanesUnique : LaneTrie → Prop
  | .empty => True
  | .node oe b0 b1 =>
    (match oe with | none => True | some (i, _, _, _) => NotInTrie i b0 ∧ NotInTrie i b1) ∧
    (∀ i, NotInTrie i b0 ∨ NotInTrie i b1) ∧
    LanesUnique b0 ∧ LanesUnique b1

theorem lookup_in_notInTrie {fuel mask idx : Nat} {lt : LaneTrie} {lg : Int} {ph pr : Nat}
    (hl : LaneTrie.lookup fuel mask lt = some (idx, lg, ph, pr))
    (hni : NotInTrie idx lt) : False := by
  induction fuel generalizing mask lt with
  | zero =>
    cases lt with
    | empty => cases hl
    | node oe _ _ =>
      simp only [LaneTrie.lookup] at hl
      rw [hl] at hni
      exact hni.1 rfl
  | succ f ih =>
    cases lt with
    | empty => cases hl
    | node oe b0 b1 =>
      simp only [LaneTrie.lookup] at hl
      split at hl
      · rw [hl] at hni; exact hni.1 rfl
      · split at hl
        · exact ih hl hni.2.1
        · exact ih hl hni.2.2

theorem Conforms_addTerm {fuel mask idx : Nat} {v lg : Int} {ph pr : Nat}
    {p q b : Nat → Nat} {tr : CondTrie} {lt : LaneTrie}
    (hu : LanesUnique lt)
    (hc : Conforms p q b tr lt)
    (hl : LaneTrie.lookup fuel mask lt = some (idx, lg, ph, pr)) :
    Conforms
      (fun i => if i == idx then p i + posPart v else p i)
      (fun i => if i == idx then q i + negPart v else q i)
      (fun i => if i == idx then 1 else b i)
      (CondTrie.addTerm fuel mask v lg ph pr tr) lt := by
  let p' := fun i => if i == idx then p i + posPart v else p i
  let q' := fun i => if i == idx then q i + negPart v else q i
  let b' := fun i => if i == idx then 1 else b i
  have hcongr_not : ∀ {t : CondTrie} {l : LaneTrie},
      Conforms p q b t l → NotInTrie idx l → Conforms p' q' b' t l := by
    intro t l hct hni
    refine Conforms_congr hct ?_
    clear hct
    induction l with
    | empty => trivial
    | node oe l0 l1 ih0 ih1 =>
      refine ⟨?_, ih0 hni.2.1, ih1 hni.2.2⟩
      cases oe with
      | none => trivial
      | some x =>
        rcases x with ⟨j, _, _, _⟩
        have hne : (j == idx) = false := beq_false_of_ne hni.1
        dsimp only [p', q', b']; simp [hne]
  induction fuel generalizing mask tr lt with
  | zero =>
    cases lt with
    | empty => cases hl
    | node oe lb0 lb1 =>
      simp only [LaneTrie.lookup] at hl
      rw [hl] at hu hc
      rcases hu with ⟨⟨hni0, hni1⟩, _, _, _⟩
      cases tr with
      | empty =>
        rcases hc with ⟨⟨hb0, hp0, hq0⟩, hc0, hc1⟩
        refine ⟨?_, hcongr_not hc0 hni0, hcongr_not hc1 hni1⟩
        simp only [↓reduceIte]
        refine ⟨idx, hl, by simp, ?_⟩
        unfold signedVal; simp [hp0, hq0, posPart_sub_negPart]
      | node pres oldV oldLg oldPh oldPr tb0 tb1 =>
        rcases hc with ⟨h0, hc0, hc1⟩
        cases pres with
        | true =>
          simp only [↓reduceIte] at h0
          rcases h0 with ⟨i0, hi0, hbi, hsv⟩
          cases hi0
          simp only [CondTrie.addTerm, ↓reduceIte]
          refine ⟨?_, hcongr_not hc0 hni0, hcongr_not hc1 hni1⟩
          simp only [↓reduceIte]
          refine ⟨idx, hl, by simp, ?_⟩
          unfold signedVal at hsv ⊢
          simp only [beq_self_eq_true, ↓reduceIte, Int.natCast_add]
          have hpn := posPart_sub_negPart v
          omega
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h0
          rcases h0 with ⟨hb0, hp0, hq0⟩
          simp only [CondTrie.addTerm, Bool.false_eq_true, ↓reduceIte]
          refine ⟨?_, hcongr_not hc0 hni0, hcongr_not hc1 hni1⟩
          simp only [↓reduceIte]
          refine ⟨idx, hl, by simp, ?_⟩
          unfold signedVal; simp [hp0, hq0, posPart_sub_negPart]
  | succ f ih =>
    cases lt with
    | empty => cases hl
    | node oe lb0 lb1 =>
      simp only [LaneTrie.lookup] at hl
      unfold CondTrie.addTerm
      by_cases hm0 : (mask == 0) = true
      · simp only [hm0, ↓reduceIte] at hl ⊢
        rw [hl] at hu hc
        rcases hu with ⟨⟨hni0, hni1⟩, _, _, _⟩
        cases tr with
        | empty =>
          rcases hc with ⟨⟨hb0, hp0, hq0⟩, hc0, hc1⟩
          refine ⟨?_, hcongr_not hc0 hni0, hcongr_not hc1 hni1⟩
          simp only [↓reduceIte]
          refine ⟨idx, hl, by simp, ?_⟩
          unfold signedVal; simp [hp0, hq0, posPart_sub_negPart]
        | node pres oldV oldLg oldPh oldPr tb0 tb1 =>
          rcases hc with ⟨h0, hc0, hc1⟩
          cases pres with
          | true =>
            simp only [↓reduceIte] at h0 ⊢
            rcases h0 with ⟨i0, hi0, hbi, hsv⟩
            cases hi0
            refine ⟨?_, hcongr_not hc0 hni0, hcongr_not hc1 hni1⟩
            simp only [↓reduceIte]
            refine ⟨idx, hl, by simp, ?_⟩
            unfold signedVal at hsv ⊢
            simp only [beq_self_eq_true, ↓reduceIte, Int.natCast_add]
            have hpn := posPart_sub_negPart v
            omega
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h0 ⊢
            rcases h0 with ⟨hb0, hp0, hq0⟩
            refine ⟨?_, hcongr_not hc0 hni0, hcongr_not hc1 hni1⟩
            simp only [↓reduceIte]
            refine ⟨idx, hl, by simp, ?_⟩
            unfold signedVal; simp [hp0, hq0, posPart_sub_negPart]
      · simp only [hm0, Bool.false_eq_true, ↓reduceIte] at hl ⊢
        rcases hu with ⟨hoe_ni, hdisj, hu0, hu1⟩
        have hoe_ne : ∀ j lg' ph' pr', oe = some (j, lg', ph', pr') → j ≠ idx := by
          intro j lg' ph' pr' hoe hjeq
          subst hjeq
          rw [hoe] at hoe_ni
          by_cases hbit : (mask % 2 == 0) = true
          · simp only [hbit, ↓reduceIte] at hl
            exact lookup_in_notInTrie hl hoe_ni.1
          · simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hl
            exact lookup_in_notInTrie hl hoe_ni.2
        by_cases hbit : (mask % 2 == 0) = true
        · simp only [hbit, ↓reduceIte] at hl ⊢
          have hni1 : NotInTrie idx lb1 := by
            rcases hdisj idx with h0 | h1
            · exact absurd hl (fun h => lookup_in_notInTrie h h0)
            · exact h1
          cases tr with
          | empty =>
            rcases hc with ⟨h0, hc0, hc1⟩
            refine ⟨?_, ih hu0 hc0 hl, hcongr_not hc1 hni1⟩
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases oe with
            | none => trivial
            | some x =>
              rcases x with ⟨j, lg', ph', pr'⟩
              have hne : (j == idx) = false := beq_false_of_ne (hoe_ne j lg' ph' pr' rfl)
              dsimp only [p', q', b']; simp [hne, h0]
          | node pres oldV oldLg oldPh oldPr tb0 tb1 =>
            rcases hc with ⟨h0, hc0, hc1⟩
            refine ⟨?_, ih hu0 hc0 hl, hcongr_not hc1 hni1⟩
            cases pres with
            | true =>
              simp only [↓reduceIte] at h0 ⊢
              rcases h0 with ⟨j, hoe, hbj, hsv⟩
              have hne : (j == idx) = false := beq_false_of_ne (hoe_ne j oldLg oldPh oldPr hoe)
              refine ⟨j, hoe, by simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact hbj, ?_⟩
              unfold signedVal at hsv ⊢; simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact hsv
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h0 ⊢
              cases oe with
              | none => trivial
              | some x =>
                rcases x with ⟨j, lg', ph', pr'⟩
                have hne : (j == idx) = false := beq_false_of_ne (hoe_ne j lg' ph' pr' rfl)
                dsimp only [p', q', b']; simp [hne, h0]
        · simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hl ⊢
          have hni0 : NotInTrie idx lb0 := by
            rcases hdisj idx with h0 | h1
            · exact h0
            · exact absurd hl (fun h => lookup_in_notInTrie h h1)
          cases tr with
          | empty =>
            rcases hc with ⟨h0, hc0, hc1⟩
            refine ⟨?_, hcongr_not hc0 hni0, ih hu1 hc1 hl⟩
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases oe with
            | none => trivial
            | some x =>
              rcases x with ⟨j, lg', ph', pr'⟩
              have hne : (j == idx) = false := beq_false_of_ne (hoe_ne j lg' ph' pr' rfl)
              dsimp only [p', q', b']; simp [hne, h0]
          | node pres oldV oldLg oldPh oldPr tb0 tb1 =>
            rcases hc with ⟨h0, hc0, hc1⟩
            refine ⟨?_, hcongr_not hc0 hni0, ih hu1 hc1 hl⟩
            cases pres with
            | true =>
              simp only [↓reduceIte] at h0 ⊢
              rcases h0 with ⟨j, hoe, hbj, hsv⟩
              have hne : (j == idx) = false := beq_false_of_ne (hoe_ne j oldLg oldPh oldPr hoe)
              refine ⟨j, hoe, by simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact hbj, ?_⟩
              unfold signedVal at hsv ⊢; simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact hsv
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h0 ⊢
              cases oe with
              | none => trivial
              | some x =>
                rcases x with ⟨j, lg', ph', pr'⟩
                have hne : (j == idx) = false := beq_false_of_ne (hoe_ne j lg' ph' pr' rfl)
                dsimp only [p', q', b']; simp [hne, h0]

/-- Flat structure (zero nested `Prod`s) for upper-bound moment sums over `LaneTrie.collect`. -/
structure MomentSums where
  sAM : Nat
  sLA : Nat
  sPM : Nat
  sLP : Nat
  nPres : Nat
  nNz : Nat

def MomentSums.zero : MomentSums := ⟨0, 0, 0, 0, 0, 0⟩

def MomentSums.add (a b : MomentSums) : MomentSums :=
  ⟨a.sAM + b.sAM, a.sLA + b.sLA, a.sPM + b.sPM, a.sLP + b.sLP, a.nPres + b.nPres, a.nNz + b.nNz⟩

def sumEntriesMoments (S : Nat) (p q b : Nat → Nat) (nodeCount : Nat) :
    List (Nat × Int × Nat × Nat) → MomentSums
  | [] => MomentSums.zero
  | (i, lg, ph, pr) :: rest =>
    let r := sumEntriesMoments S p q b nodeCount rest
    let up := upNatAt p q b nodeCount i
    let lgN := lg.toNat
    let rVal := (pr * S + (ph - 1)) / ph
    let rLog := (rVal * lgN + (S - 1)) / S
    let presN := if b i == 1 then 1 else 0
    let nzN := if b i == 1 && !(lgN == 0) then 1 else 0
    ⟨r.sAM + up, r.sLA + up * lgN, r.sPM + up * rVal, r.sLP + up * rLog,
     r.nPres + presN, r.nNz + nzN⟩

theorem foldMoments_shift_acc (nc : Int) : ∀ (tr : CondTrie) (acc : Int × Int × Int × Int),
    let m := CondTrie.foldMoments nc tr (0, 0, 0, 0)
    CondTrie.foldMoments nc tr acc =
      (acc.1 + m.1, acc.2.1 + m.2.1, acc.2.2.1 + m.2.2.1, acc.2.2.2 + m.2.2.2)
  | .empty, acc => by simp [CondTrie.foldMoments]
  | .node pres val logHi phi prim b0 b1, acc => by
    simp only [CondTrie.foldMoments]
    cases pres with
    | true =>
      simp only [↓reduceIte]
      let up := max (-val) (val + nc)
      let w := ceilDiv (up * (prim : Int)) (phi : Int)
      let d2 := ceilDiv (up * logHi) OrdS18
      let d4 := ceilDiv (w * logHi) OrdS18
      rw [foldMoments_shift_acc nc b1, foldMoments_shift_acc nc b0,
          foldMoments_shift_acc nc b1 (CondTrie.foldMoments nc b0 (0 + up, 0 + d2, 0 + w, 0 + d4)),
          foldMoments_shift_acc nc b0 (0 + up, 0 + d2, 0 + w, 0 + d4)]
      refine Prod.ext (by dsimp only [up]; omega)
        (Prod.ext (by dsimp only [up, d2]; omega)
        (Prod.ext (by dsimp only [up, w]; omega)
        (by dsimp only [up, w, d4]; omega)))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [foldMoments_shift_acc nc b1, foldMoments_shift_acc nc b0,
          foldMoments_shift_acc nc b1 (CondTrie.foldMoments nc b0 (0, 0, 0, 0))]
      refine Prod.ext (by dsimp only; omega)
        (Prod.ext (by dsimp only; omega)
        (Prod.ext (by dsimp only; omega)
        (by dsimp only; omega)))

def MetaWF : LaneTrie → Prop
  | .empty => True
  | .node oe b0 b1 =>
    (match oe with
     | none => True
     | some (_, lg, ph, _) => 0 < ph ∧ 0 ≤ lg ∧ lg ≤ 13 * OrdS18) ∧
    MetaWF b0 ∧ MetaWF b1

theorem sumEntriesMoments_append (S : Nat) (p q b : Nat → Nat) (nc : Nat) :
    ∀ (xs ys : List (Nat × Int × Nat × Nat)),
      sumEntriesMoments S p q b nc (xs ++ ys) =
        MomentSums.add (sumEntriesMoments S p q b nc xs) (sumEntriesMoments S p q b nc ys)
  | [], ys => by
    simp only [List.nil_append, sumEntriesMoments, MomentSums.zero, MomentSums.add, Nat.zero_add]
  | (i, lg, ph, pr) :: xs, ys => by
    simp only [List.cons_append, sumEntriesMoments, MomentSums.add]
    rw [sumEntriesMoments_append S p q b nc xs ys]
    simp only [MomentSums.add]
    congr 1 <;> omega

theorem collectAux_eq_append : ∀ (lt : LaneTrie) (acc : List (Nat × Int × Nat × Nat)),
    LaneTrie.collectAux lt acc = LaneTrie.collectAux lt [] ++ acc
  | .empty, acc => by simp [LaneTrie.collectAux]
  | .node oe b0 b1, acc => by
    simp only [LaneTrie.collectAux]
    rw [collectAux_eq_append b1 acc, collectAux_eq_append b0 (LaneTrie.collectAux b1 [] ++ acc),
        collectAux_eq_append b0 (LaneTrie.collectAux b1 [])]
    cases oe with
    | none => simp [List.append_assoc]
    | some x => simp [List.append_assoc]

def oeToList (oe : Option (Nat × Int × Nat × Nat)) : List (Nat × Int × Nat × Nat) :=
  match oe with | none => [] | some x => [x]

private theorem add_div_combine (a b c S : Nat) (hS : 0 < S) :
    a / S + b / S + c / S ≤ (a + (b + c)) / S := by
  rw [Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add_left (nat_div_add_le b c S hS) (a / S))
    (nat_div_add_le a (b + c) S hS)

private theorem node_false_step (m0 m1 : Int) (s0 s1 sc n0 n1 nc c : Nat) (S : Nat) (hS : 0 < S)
    (h0 : m0 ≤ ((s0 / S + c * n0 : Nat) : Int))
    (h1 : m1 ≤ ((s1 / S + c * n1 : Nat) : Int)) :
    m0 + m1 ≤ (((sc + (s0 + s1)) / S + c * (nc + (n0 + n1)) : Nat) : Int) := by
  have hdiv : s0 / S + s1 / S ≤ (sc + (s0 + s1)) / S :=
    Nat.le_trans (nat_div_add_le s0 s1 S hS) (Nat.div_le_div_right (Nat.le_add_left _ _))
  have hnat : (s0 / S + c * n0) + (s1 / S + c * n1) ≤ (sc + (s0 + s1)) / S + c * (nc + (n0 + n1)) := by
    have hm : c * n0 + c * n1 ≤ c * (nc + (n0 + n1)) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left c (Nat.le_add_left _ _)
    omega
  have hint := Int.ofNat_le.mpr hnat
  simp only [Int.natCast_add] at hint
  omega

private theorem node_true_step (mc m0 m1 : Int) (sc s0 s1 nc n0 n1 c : Nat) (S : Nat) (hS : 0 < S)
    (hc : mc ≤ ((sc / S + c * nc : Nat) : Int))
    (h0 : m0 ≤ ((s0 / S + c * n0 : Nat) : Int))
    (h1 : m1 ≤ ((s1 / S + c * n1 : Nat) : Int)) :
    mc + m0 + m1 ≤ (((sc + (s0 + s1)) / S + c * (nc + (n0 + n1)) : Nat) : Int) := by
  have hdiv : sc / S + s0 / S + s1 / S ≤ (sc + (s0 + s1)) / S := add_div_combine sc s0 s1 S hS
  have hmul : c * nc + c * n0 + c * n1 = c * (nc + (n0 + n1)) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.add_assoc]
  have hnat : (sc / S + c * nc) + (s0 / S + c * n0) + (s1 / S + c * n1) ≤
      (sc + (s0 + s1)) / S + c * (nc + (n0 + n1)) := by omega
  have hint := Int.ofNat_le.mpr hnat
  simp only [Int.natCast_add] at hint
  omega

/-- Master `CondTrie.foldMoments` upper bound over `lt.collect` (fast, zero `Prod` blowup!). -/
theorem foldMoments_le_collect {p q b : Nat → Nat} {nc : Nat} {tr : CondTrie} {lt : LaneTrie}
    (hmwf : MetaWF lt) (hc : Conforms p q b tr lt) :
    let m := CondTrie.foldMoments (nc : Int) tr (0, 0, 0, 0)
    let r := sumEntriesMoments OrdS18.toNat p q b nc lt.collect
    m.1 ≤ (r.sAM : Int) ∧
    m.2.1 ≤ ((r.sLA / OrdS18.toNat + r.nNz : Nat) : Int) ∧
    m.2.2.1 ≤ ((r.sPM / OrdS18.toNat + r.nPres : Nat) : Int) ∧
    m.2.2.2 ≤ ((r.sLP / OrdS18.toNat + 14 * r.nNz : Nat) : Int) := by
  have hS_pos : 0 < OrdS18.toNat := by decide
  induction lt generalizing tr with
  | empty =>
    cases tr with
    | empty => simp [CondTrie.foldMoments, LaneTrie.collect, LaneTrie.collectAux, sumEntriesMoments, MomentSums.zero]
    | node _ _ _ _ _ _ _ => exact False.elim hc
  | node oe lb0 lb1 ih0 ih1 =>
    rcases hmwf with ⟨hm0, hm_b0, hm_b1⟩
    have hcol : LaneTrie.collect (.node oe lb0 lb1) = oeToList oe ++ (lb0.collect ++ lb1.collect) := by
      unfold LaneTrie.collect oeToList
      simp only [LaneTrie.collectAux]
      rw [collectAux_eq_append lb0 (LaneTrie.collectAux lb1 [])]
      cases oe <;> rfl
    rw [hcol, sumEntriesMoments_append, sumEntriesMoments_append]
    cases tr with
    | empty =>
      simp only [CondTrie.foldMoments]
      exact ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _⟩
    | node pres val logHi phi prim tb0 tb1 =>
      rcases hc with ⟨hcur, hc0, hc1⟩
      obtain ⟨h0_1, h0_2, h0_3, h0_4⟩ := ih0 hm_b0 hc0
      obtain ⟨h1_1, h1_2, h1_3, h1_4⟩ := ih1 hm_b1 hc1
      simp only [CondTrie.foldMoments, MomentSums.add]
      cases pres with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [foldMoments_shift_acc (nc : Int) tb1, foldMoments_shift_acc (nc : Int) tb0]
        simp only [Int.zero_add]
        refine ⟨?_, ?_, ?_, ?_⟩
        · have hnat := Int.ofNat_le.mpr (Nat.le_add_left
            ((sumEntriesMoments OrdS18.toNat p q b nc lb0.collect).sAM +
             (sumEntriesMoments OrdS18.toNat p q b nc lb1.collect).sAM)
            (sumEntriesMoments OrdS18.toNat p q b nc (oeToList oe)).sAM)
          rw [Int.natCast_add] at hnat; omega
        · simpa only [Nat.one_mul] using node_false_step _ _ _ _ _ _ _ _ 1 OrdS18.toNat hS_pos
            (by simpa only [Nat.one_mul] using h0_2) (by simpa only [Nat.one_mul] using h1_2)
        · simpa only [Nat.one_mul] using node_false_step _ _ _ _ _ _ _ _ 1 OrdS18.toNat hS_pos
            (by simpa only [Nat.one_mul] using h0_3) (by simpa only [Nat.one_mul] using h1_3)
        · exact node_false_step _ _ _ _ _ _ _ _ 14 OrdS18.toNat hS_pos h0_4 h1_4
      | true =>
        simp only [↓reduceIte] at hcur ⊢
        rw [foldMoments_shift_acc (nc : Int) tb1, foldMoments_shift_acc (nc : Int) tb0]
        simp only [Int.zero_add]
        rcases hcur with ⟨i, hoe, hbi, hsv⟩
        have hoeL : oeToList oe = [(i, logHi, phi, prim)] := by rw [hoe]; rfl
        rw [hoe] at hm0
        rw [hoeL]
        rcases hm0 with ⟨hphi_pos, hlg_nn, hlg_le⟩
        simp only [sumEntriesMoments, MomentSums.zero, Nat.zero_add, hbi, beq_self_eq_true, ↓reduceIte, Bool.true_and]
        let upI : Int := max (-val) (val + (nc : Int))
        have hupI_nn : 0 ≤ upI := by dsimp only [upI]; omega
        have hup_eq : upNatAt p q b nc i = upI.toNat := by unfold upNatAt; simp [hbi, hsv, upI]
        have hup_cast : (upNatAt p q b nc i : Int) = upI := by rw [hup_eq]; omega
        let upN := upNatAt p q b nc i
        let lgN := logHi.toNat
        have hlg_cast : (lgN : Int) = logHi := by dsimp only [lgN]; omega
        have hlg_leN : lgN ≤ 13 * OrdS18.toNat := by
          have : (13 * OrdS18.toNat : Int) = 13 * OrdS18 := by decide
          omega
        obtain ⟨hw_ub, hwl_ub⟩ := moment_w_bounds upN prim phi lgN OrdS18.toNat hphi_pos hS_pos
        have hwl_ub' := hwl_ub hlg_leN
        have hw_eq : ceilDiv (upI * (prim : Int)) (phi : Int) =
            (((upN * prim + (phi - 1)) / phi : Nat) : Int) := by
          rw [← hup_cast]; exact ceilDiv_ofNat (upN * prim) phi hphi_pos
        have hla_eq : ceilDiv (upI * logHi) OrdS18 =
            (((upN * lgN + (OrdS18.toNat - 1)) / OrdS18.toNat : Nat) : Int) := by
          rw [← hup_cast, ← hlg_cast]; exact ceilDiv_ofNat (upN * lgN) OrdS18.toNat hS_pos
        have hlp_eq : ceilDiv (ceilDiv (upI * (prim : Int)) (phi : Int) * logHi) OrdS18 =
            (((((upN * prim + (phi - 1)) / phi) * lgN + (OrdS18.toNat - 1)) / OrdS18.toNat : Nat) : Int) := by
          rw [hw_eq, ← hlg_cast]
          exact ceilDiv_ofNat (((upN * prim + (phi - 1)) / phi) * lgN) OrdS18.toNat hS_pos
        have hla_ub : ceilDiv (upI * logHi) OrdS18 ≤
            (((upN * lgN) / OrdS18.toNat + 1 * (if !(lgN == 0) then 1 else 0) : Nat) : Int) := by
          rw [hla_eq]
          apply Int.ofNat_le.mpr
          rw [Nat.one_mul]
          by_cases hz : lgN = 0
          · rw [hz]; simp [Nat.div_eq_of_lt (show OrdS18.toNat - 1 < OrdS18.toNat by decide)]
          · simp only [beq_false_of_ne hz, Bool.not_false, ↓reduceIte]
            exact ceilDiv_nat_le_div_add_one (upN * lgN) OrdS18.toNat hS_pos
        have hpm_ub : ceilDiv (upI * (prim : Int)) (phi : Int) ≤
            (((upN * ((prim * OrdS18.toNat + (phi - 1)) / phi)) / OrdS18.toNat + 1 * 1 : Nat) : Int) := by
          rw [hw_eq]; exact Int.ofNat_le.mpr hw_ub
        have hlp_ub : ceilDiv (ceilDiv (upI * (prim : Int)) (phi : Int) * logHi) OrdS18 ≤
            (((upN * ((((prim * OrdS18.toNat + (phi - 1)) / phi) * lgN + (OrdS18.toNat - 1)) / OrdS18.toNat)) / OrdS18.toNat +
              14 * (if !(lgN == 0) then 1 else 0) : Nat) : Int) := by
          rw [hlp_eq]
          apply Int.ofNat_le.mpr
          by_cases hz : lgN = 0
          · rw [hz]; simp [Nat.div_eq_of_lt (show OrdS18.toNat - 1 < OrdS18.toNat by decide)]
          · simp only [beq_false_of_ne hz, Bool.not_false, ↓reduceIte, Nat.mul_one] at hwl_ub' ⊢
            exact hwl_ub'
        refine ⟨?_, ?_, ?_, ?_⟩
        · have : upI = (upN : Int) := hup_cast.symm
          simp only [Int.natCast_add]; omega
        · simpa only [Nat.one_mul] using node_true_step _ _ _ _ _ _ _ _ _ 1 OrdS18.toNat hS_pos
            hla_ub (by simpa only [Nat.one_mul] using h0_2) (by simpa only [Nat.one_mul] using h1_2)
        · simpa only [Nat.one_mul] using node_true_step _ _ _ _ _ _ _ _ _ 1 OrdS18.toNat hS_pos
            hpm_ub (by simpa only [Nat.one_mul] using h0_3) (by simpa only [Nat.one_mul] using h1_3)
        · exact node_true_step _ _ _ _ _ _ _ _ _ 14 OrdS18.toNat hS_pos hlp_ub h0_4 h1_4

end BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore
