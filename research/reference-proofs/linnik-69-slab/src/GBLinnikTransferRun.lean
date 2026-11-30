import GBLinnikTransferCells

namespace GBLinnikTransfer

/-- A suffix of the given length consists entirely of a fixed bit. -/
def uniformSuffix (len p : ℕ) (bit : Bool) : Prop :=
  p % 2^len = if bit then 2^len - 1 else 0

private theorem bit_mod (n k : ℕ) (b : Bool) :
    (2*n+(if b then 1 else 0)) % (2^k*2) = 2*(n%2^k)+(if b then 1 else 0) := by
  let c : ℕ := if b then 1 else 0
  have hc : c ≤ 1 := by cases b <;> decide
  have h := Nat.mod_add_div n (2^k)
  have he : 2*n+c = (2*(n%2^k)+c) + (2^k*2)*(n/2^k) := by rw [mul_comm (2^k) 2, Nat.mul_assoc]; omega
  change (2*n+c) % (2^k*2) = 2*(n%2^k)+c
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  have hlt := Nat.mod_lt n (show 0 < 2^k by positivity)
  omega

theorem uniformSuffix_append {len n : ℕ} {b e : Bool} :
    uniformSuffix (len+1) (2*n+(if b then 1 else 0)) e ↔
      b = e ∧ uniformSuffix len n e := by
  unfold uniformSuffix
  rw [pow_succ, bit_mod]
  have hp : 0 < 2^len := by positivity
  cases b <;> cases e <;> simp <;> omega

theorem uniformSuffix_down {l m n : ℕ} {b : Bool} (hlm : l ≤ m)
    (h : uniformSuffix m n b) : uniformSuffix l n b := by
  have hp : 0 < 2^l := by positivity
  have hd : 2^l ∣ 2^m := pow_dvd_pow 2 hlm
  unfold uniformSuffix at *
  rw [← Nat.mod_mod_of_dvd n hd, h]
  cases b
  · simp
  · simp only [↓reduceIte]
    obtain ⟨k,hk⟩ := hd
    have hm : 0 < 2^m := by positivity
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [hk, Nat.mul_succ]
      have he : 2^l*k+2^l-1 = (2^l-1)+2^l*k := by omega
      rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

def validUniform (bits length value : ℕ) (b : Bool) : Prop :=
  length ≤ bits ∧ uniformSuffix length value b

theorem validUniform_append {len n j : ℕ} {b e : Bool} :
    validUniform (j+1) (len+1) (2*n+(if b then 1 else 0)) e ↔
      b = e ∧ validUniform j len n e := by
  simp only [validUniform, Nat.add_le_add_iff_right, uniformSuffix_append]
  tauto

theorem validUniform_down {j l m n : ℕ} {b : Bool} (hlm : l ≤ m)
    (h : validUniform j m n b) : validUniform j l n b :=
  ⟨hlm.trans h.1, uniformSuffix_down hlm h.2⟩

/-- A forbidden run ending at the newest bit is either the first crossing or has
already been present at a strictly earlier ending position. -/
theorem forbidden_after_append {M K j n : ℕ} {b e : Bool} (hM : 0 < M) :
    (validUniform (j+1) M (2*n+(if b then 1 else 0)) e ∧ (j+1)-M ≤ K) →
    (validUniform j (M-1) n e ∧ ¬validUniform j M n e ∧ b=e ∧ (j+1)-M ≤ K) ∨
      (validUniform j M n e ∧ j-M ≤ K) := by
  rintro ⟨h,hK⟩
  have hj := (show M-1+1 = M by omega)
  have h' := validUniform_append (len := M-1) (j := j) (n := n) (b := b) (e := e)
  rw [hj] at h'
  obtain ⟨he, hlen⟩ := h'.mp h
  by_cases hh : validUniform j M n e
  · exact Or.inr ⟨hh, by omega⟩
  · exact Or.inl ⟨hlen, hh, he, hK⟩

#print axioms validUniform_append
#print axioms forbidden_after_append

/-- Window 0 begins at physical phase 2α, so its bit numbers carry a
one-position offset relative to the removed arcs at 2^k α. -/
theorem register_start_index {B M s : ℕ} (hBM : B ≤ M) (hSM : M ≤ B+s) :
    1+(B+s-M) = s+2-(M-B+1) := by omega

/-- The script's transition filter tests the same index as the prefix calculus. -/
theorem forbidden_script_index {B M s K : ℕ} (hBM : B ≤ M) (hSM : M ≤ B+s) :
    s+2-(M-B+1) ≤ K ↔ 1+(B+s-M) ≤ K := by
  rw [register_start_index hBM hSM]


noncomputable def bitPrefix (j : ℕ) (x : ℝ) : ℕ :=
  (⌊(2:ℝ)^j*x⌋ : ℤ).toNat

/-- The real excluded dyadic cylinders are exactly the two uniform binary
suffixes of the prefix read up to their endpoint. -/
theorem cylinder_eq_suffix (k M : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    extremeCylinder M (Int.fract ((2:ℝ)^k*x)) ↔
      ∃ b : Bool, validUniform (k+M) M (bitPrefix (k+M) x) b := by
  unfold extremeCylinder
  change window M ((2:ℝ)^k*x) = 0 ∨
    window M ((2:ℝ)^k*x) = (2:ℤ)^M-1 ↔ _
  rw [window_eq_emod, ← mul_assoc, ← pow_add, add_comm M k]
  have hp : 0 ≤ (⌊(2:ℝ)^(k+M)*x⌋ : ℤ) := Int.floor_nonneg.mpr (by positivity)
  have hn : ((bitPrefix (k+M) x : ℕ):ℤ) = ⌊(2:ℝ)^(k+M)*x⌋ :=
    Int.toNat_of_nonneg hp
  rw [← hn]
  have hM : 1 ≤ 2^M := Nat.succ_le_of_lt (by positivity)
  rw [show ((2:ℤ)^M) = ((2^M:ℕ):ℤ) by push_cast; rfl, ← Int.natCast_mod]
  have h1 : ((2 ^ M : ℕ):ℤ)-1 = (((2^M:ℕ)-1:ℕ):ℤ) := by omega
  rw [h1]
  norm_cast
  constructor
  · rintro (h | h)
    · exact ⟨false, by omega, h⟩
    · exact ⟨true, by omega, h⟩
  · rintro ⟨b, _, h⟩
    cases b
    · exact Or.inl h
    · exact Or.inr h

#print axioms cylinder_eq_suffix

theorem bitPrefix_append (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∃ b : Bool, bitPrefix (j+1) x = 2*bitPrefix j x + if b then 1 else 0 := by
  let k := (⌊(2:ℝ)^(j+1)*x⌋ : ℤ)
  have hk : 0 ≤ k := Int.floor_nonneg.mpr (by positivity)
  have hdiv : k/2 = ⌊(2:ℝ)^j*x⌋ := by
    dsimp [k]
    rw [pow_succ, show (2:ℝ)^j*2*x = ((2:ℝ)^j*x)*2 by ring]
    simpa only [Int.cast_ofNat] using
      Int.mul_cast_floor_div_cancel_of_pos (n := (2:ℤ)) (by decide) ((2:ℝ)^j*x)
  have hnat : ((bitPrefix (j+1) x:ℕ):ℤ) = k := Int.toNat_of_nonneg hk
  have hnat' : ((bitPrefix j x:ℕ):ℤ) = k/2 := by
    rw [hdiv]
    exact Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))
  have hr : k%2=0 ∨ k%2=1 := by omega
  rcases hr with (h | h)
  · refine ⟨false, ?_⟩
    simp
    exact_mod_cast (show ((bitPrefix (j+1) x:ℕ):ℤ) = 2*(bitPrefix j x:ℕ) by omega)
  · refine ⟨true, ?_⟩
    simp
    exact_mod_cast (show ((bitPrefix (j+1) x:ℕ):ℤ) = 2*(bitPrefix j x:ℕ)+1 by omega)

theorem retained_phase_has_no_crossing {x : ℝ} (hx : 0 ≤ x) {B M s K : ℕ}
    (hBM : B ≤ M) (hSM : M ≤ B+s)
    (hret : ∀ k ≤ K, ¬ extremeCylinder M (Int.fract ((2:ℝ)^k*x)))
    (hK : s+2-(M-B+1) ≤ K) (b : Bool) :
    ¬validUniform (1+(B+s)) M (bitPrefix (1+(B+s)) x) b := by
  have hstart : 1+(B+s-M) ≤ K := (forbidden_script_index hBM hSM).mp hK
  have he : 1+(B+s-M)+M = 1+(B+s) := by omega
  intro hf
  apply hret (1+(B+s-M)) hstart
  rw [cylinder_eq_suffix _ _ hx, he]
  exact ⟨b,hf⟩

#print axioms bitPrefix_append
#print axioms retained_phase_has_no_crossing

/-- Compressed extreme-state register: in an all-bits-equal B-window, the
register records how much the run extends left, saturated at R. -/
def runRegister (B R j n : ℕ) (e : Bool) (r : ℕ) : Prop :=
  1 ≤ r ∧ r ≤ R ∧ validUniform j (B+r-1) n e ∧
    (r < R → ¬validUniform j (B+r) n e)

theorem runRegister_extend {B R j n r : ℕ} {e : Bool} (hB : 1 ≤ B)
    (h : runRegister B R j n e r) :
    runRegister B R (j+1) (2*n+(if e then 1 else 0)) e (min R (r+1)) := by
  obtain ⟨hr0, hrR, hu, hx⟩ := h
  have hmain {k : ℕ} (hk : 1 ≤ k) :
      validUniform (j+1) k (2*n+(if e then 1 else 0)) e ↔
      validUniform j (k-1) n e := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [validUniform_append]
  by_cases hr : r < R
  · have hh : min R (r+1) = r+1 := min_eq_right (by omega)
    rw [hh]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [hmain (by omega), show B+(r+1)-1-1 = B+r-1 by omega]
      exact hu
    · intro hR
      rw [hmain (by omega), show B+(r+1)-1 = B+r by omega]
      exact hx hr
  · have hh : min R (r+1) = r := by rw [min_eq_left (by omega)]; omega
    rw [hh]
    refine ⟨hr0,hrR, ?_, fun h => False.elim (hr h)⟩
    rw [hmain (by omega)]
    exact validUniform_down (by omega) hu

theorem runRegister_enter {B R j n : ℕ} {b e : Bool} (hB : 1 ≤ B) (hR : 1 ≤ R)
    (h0 : ¬validUniform j B n e)
    (hn : validUniform (j+1) B (2*n+(if b then 1 else 0)) e) :
    runRegister B R (j+1) (2*n+(if b then 1 else 0)) e 1 := by
  refine ⟨le_rfl,hR,by simpa using hn,?_⟩
  intro _ hh
  exact h0 (validUniform_append.mp hh).2

theorem runRegister_saturates {B M j n r : ℕ} {e : Bool} (hBM : B ≤ M)
    (h : runRegister B (M-B+1) j n e r) :
    validUniform j M n e ↔ r = M-B+1 := by
  obtain ⟨hr0, hrR, hull, hneg⟩ := h
  refine ⟨?_,?_⟩
  · intro h
    by_contra! hc
    exact (hneg (by omega)) (validUniform_down (by omega) h)
  · intro h
    rw [h, show B+(M-B+1)-1 = M by omega] at hull
    exact hull

#print axioms runRegister_extend
#print axioms runRegister_enter
#print axioms runRegister_saturates

theorem bitPrefix_shift (j : ℕ) (x : ℝ) :
    bitPrefix j (2*x) = bitPrefix (1+j) x := by
  unfold bitPrefix
  rw [← mul_assoc, ← pow_succ, Nat.add_comm j 1]

theorem shifted_retained_phase_has_no_crossing {x : ℝ} (hx : 0 ≤ x) {B M s K : ℕ}
    (hBM : B ≤ M) (hSM : M ≤ B+s)
    (hret : ∀ k ≤ K, ¬ extremeCylinder M (Int.fract ((2:ℝ)^k*x)))
    (hK : s+2-(M-B+1) ≤ K) (b : Bool) :
    ¬validUniform (B+s) M (bitPrefix (B+s) (2*x)) b := by
  intro h
  exact retained_phase_has_no_crossing hx hBM hSM hret hK b
    ⟨by omega, by simpa only [← bitPrefix_shift] using h.2⟩

theorem runRegister_init {B R n : ℕ} {b : Bool} (hR : 1 ≤ R)
    (h : uniformSuffix B n b) : runRegister B R B n b 1 := by
  exact ⟨le_rfl,hR,by simpa [validUniform] using h,
    fun _ hn => Nat.not_succ_le_self B hn.1⟩

/-- When the crossing is allowed, the counter saturates and remains saturated.
When it is forbidden, any genuinely retained phase cannot traverse that edge. -/
theorem crossing_guard_sound {x : ℝ} (hx : 0 ≤ x)
    {B M s K r : ℕ} (hB : 1 ≤ B) (hBM : B ≤ M) (hs : 0 < s)
    (hret : ∀ k ≤ K, ¬ extremeCylinder M (Int.fract ((2:ℝ)^k*x)))
    (b : Bool)
    (hprev : runRegister B (M-B+1) (B+s-1) (bitPrefix (B+s-1) (2*x)) b r)
    (hbit : bitPrefix (B+s) (2*x) =
      2*bitPrefix (B+s-1) (2*x)+(if b then 1 else 0))
    (hnew : min (M-B+1) (r+1) = M-B+1) :
    K < s+2-(M-B+1) := by
  have hs' : B+s-1+1 = B+s := by omega
  have hreg := runRegister_extend hB hprev
  rw [hs', ← hbit] at hreg
  have hlength := (runRegister_saturates hBM hreg).mpr hnew
  by_contra! hK
  exact shifted_retained_phase_has_no_crossing hx hBM hlength.1 hret hK b hlength

#print axioms crossing_guard_sound
end GBLinnikTransfer
