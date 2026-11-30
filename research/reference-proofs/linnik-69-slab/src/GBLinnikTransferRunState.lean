import GBLinnikTransferGuarded

namespace GBLinnikTransfer

abbrev RunState := ℕ × ℕ

def isExtreme (B w : ℕ) : Prop := w = 0 ∨ w = 2^B-1

instance (B w : ℕ) : Decidable (isExtreme B w) := inferInstanceAs (Decidable (_ ∨ _))

def runInit (B w : ℕ) : RunState :=
  (w, if isExtreme B w then 1 else 0)

def runStep (B M K s : ℕ) (v : RunState) (b : Bool) : Option RunState :=
  let w' := next B v.1 b
  let R := M-B+1
  if isExtreme B w' then
    if w' = v.1 then
      if v.2+1 = R ∧ s+2-R ≤ K then none
      else some (w', min R (v.2+1))
    else some (w',1)
  else some (w',0)

def correctRun (B M j p : ℕ) (v : RunState) : Prop :=
  v.1 = p % 2^B ∧
  (∀ e, uniformSuffix B p e → runRegister B (M-B+1) j p e v.2) ∧
  (¬isExtreme B v.1 → v.2 = 0)

theorem extreme_iff (B p : ℕ) :
    isExtreme B (p % 2^B) ↔ ∃ e, uniformSuffix B p e := by
  constructor
  · rintro (hn|hn)
    · exact ⟨false, hn⟩
    · exact ⟨true, hn⟩
  · rintro ⟨e,h⟩
    cases e
    · exact Or.inl h
    · exact Or.inr h

theorem runInit_correct (B M p : ℕ) :
    correctRun B M B p (runInit B (p % 2^B)) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro e h
    have he : isExtreme B (p % 2^B) := (extreme_iff B p).mpr ⟨e,h⟩
    simpa [runInit, he] using runRegister_init (R := M-B+1) (by omega) h
  · intro he
    change ¬isExtreme B (p % 2^B) at he
    simp only [runInit, ite_eq_right he]

theorem next_prefix (B n : ℕ) (b : Bool) :
    next B (n%2^B) b = (2*n+(if b then 1 else 0))%2^B := by
  unfold next
  exact (Nat.ModEq.mul_left _ (Nat.mod_modEq n (2^B))).add_right _

private theorem next_uniform_bit {B j n : ℕ} {b e : Bool} (hB : 1 ≤ B)
    (h : validUniform (j+1) B (2*n+(if b then 1 else 0)) e) : b = e := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : B ≠ 0)
  exact (validUniform_append.mp h).1

/-- Any real phase retained after deleting the dyadic arcs has a live
transition in exactly the compressed script state machine. -/
theorem runStep_correct {B M K s : ℕ} (hB : 1 ≤ B) (hBM : B ≤ M) (hs : 0 < s)
    {x : ℝ} (hx : 0 ≤ x)
    (hret : ∀ k ≤ K, ¬extremeCylinder M (Int.fract ((2:ℝ)^k*x)))
    (b : Bool) (v : RunState)
    (hbit : bitPrefix (B+s) (2*x) =
      2*bitPrefix (B+s-1) (2*x)+(if b then 1 else 0))
    (hv : correctRun B M (B+s-1) (bitPrefix (B+s-1) (2*x)) v) :
    ∃ w, runStep B M K s v b = some w ∧
      correctRun B M (B+s) (bitPrefix (B+s) (2*x)) w := by
  let n := bitPrefix (B+s-1) (2*x)
  let p := bitPrefix (B+s) (2*x)
  let j := next B v.1 b
  let R := M-B+1
  have hj : j = p % 2^B := by
    change next B v.1 b = _
    rw [hv.1, next_prefix, ← hbit]
  have hp : p = 2*n+(if b then 1 else 0) := hbit
  have hlen : B+s-1+1 = B+s := by omega
  have hgate (e : Bool) (he : uniformSuffix B p e) :
      b = e := by
    apply next_uniform_bit (j := B+s-1) (n := n) hB
    rw [hlen, ← hp]
    exact ⟨by omega, he⟩
  unfold runStep
  change (∃ w, (if isExtreme B j then
    if j=v.1 then if v.2+1=R ∧ s+2-R ≤ K then none else some (j,min R (v.2+1))
      else some (j,1) else some (j,0)) = some w ∧ correctRun B M (B+s) p w)
  by_cases he : isExtreme B j
  · rw [ite_eq_left he]
    by_cases hh : j = v.1
    · rw [ite_eq_left hh]
      have both : ∀ e, uniformSuffix B p e → runRegister B R (B+s-1) n e v.2 := by
        intro e he'
        apply hv.2.1 e
        unfold uniformSuffix at *
        rw [← hv.1, ← hh, hj]
        exact he'
      obtain ⟨e,he'⟩ := (extreme_iff B p).mp (hj ▸ he)
      have hno : ¬(v.2+1=R ∧ s+2-R ≤ K) := by
        intro hbad
        have hc := crossing_guard_sound hx hB hBM hs hret e (both e he')
          (by simpa only [hgate e he'] using hp)
          (by change min R (v.2+1) = R; rw [hbad.1, min_self])
        exact (not_lt_of_ge hbad.2) hc
      refine ⟨(j,min R (v.2+1)), by rw [ite_eq_right hno], hj, ?_, fun h => False.elim (h he)⟩
      intro e' h'
      have hreg := runRegister_extend hB (both e' h')
      have hp' : p = 2*n+(if e' then 1 else 0) := by rw [← hgate e' h']; exact hp
      rw [hlen, ← hp'] at hreg
      exact hreg
    · rw [ite_eq_right hh]
      refine ⟨(j,1),rfl,hj,?_,fun h => False.elim (h he)⟩
      intro e' h'
      have hnot : ¬validUniform (B+s-1) B n e' := by
        intro hn
        apply hh
        rw [hj, hv.1, h']
        exact hn.2.symm
      have hr : runRegister B R (B+s-1+1) (2*n+(if b then 1 else 0)) e' 1 :=
        runRegister_enter hB (by dsimp [R]; omega) hnot (by rw [hlen, ← hp]; exact ⟨by omega,h'⟩)
      rwa [hlen, ← hp] at hr
  · rw [ite_eq_right he]
    refine ⟨(j,0),rfl,hj,?_,fun _ => rfl⟩
    intro e hu
    exact False.elim (he (hj.symm ▸ (extreme_iff B p).mpr ⟨e,hu⟩))

#print axioms runStep_correct

theorem bitPrefix_on_cell {D d k : ℕ} {x : ℝ} (hd : d ≤ D) (hx : x ∈ cell D (k:ℤ)) :
    bitPrefix d x = k/2^(D-d) := by
  unfold bitPrefix
  rw [floor_index_on_cell hd hx]
  have hcast : (k:ℤ)/(2:ℤ)^(D-d) = ((k/2^(D-d):ℕ):ℤ) := by norm_cast
  rw [hcast, Int.toNat_natCast]

theorem lowBits_append (k l : ℕ) :
    k/(2^l) = 2*(k/2^(l+1)) + (if k%2^(l+1) < 2^l then 0 else 1) := by
  have hM : (k % 2^(l+1)) / 2^l = (k/2^l)%2 := by
    rw [pow_succ, Nat.mod_mul_right_div_self]
  have hD : (k/2^l)/2 = k/2^(l+1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
  have hp : 0 < 2^l := by positivity
  have hb : (k/2^l)%2 = if k%2^(l+1) < 2^l then 0 else 1 := by
    rw [← hM]
    have hlt := Nat.mod_lt k (show 0 < 2^(l+1) by positivity)
    split_ifs with hh
    · exact Nat.div_eq_of_lt hh
    · apply Nat.eq_of_le_of_lt_succ
      · exact (Nat.le_div_iff_mul_le hp).mpr (by simpa using le_of_not_gt hh)
      · rw [Nat.div_lt_iff_lt_mul hp]
        rw [pow_succ, Nat.mul_comm (2^l)] at hlt
        simpa only [pow_succ, Nat.mul_comm (2^l), show (1:ℕ)+1=2 by rfl] using hlt
  have hm := Nat.mod_add_div (k/2^l) 2
  omega

theorem lowBits_drop (k l : ℕ) :
    (if k % 2^(l+1) < 2^l then k % 2^(l+1) else k % 2^(l+1) - 2^l) = k % 2^l := by
  have hd : 2^l ∣ 2^(l+1) := pow_dvd_pow 2 (by omega)
  have hm := Nat.mod_mod_of_dvd k hd
  split_ifs with hh
  · rwa [Nat.mod_eq_of_lt hh] at hm
  · have hp : 0 < 2^l := by positivity
    have hlt := Nat.mod_lt k (show 0 < 2^(l+1) by positivity)
    rw [pow_succ] at hlt
    let u := k%2^(l+1)-2^l
    have hu : u+2^l = k%2^(l+1) := by dsimp [u]; omega
    have hv : u < 2^l := by dsimp [u]; omega
    rw [← hu, Nat.add_mod_right, Nat.mod_eq_of_lt hv] at hm
    exact hm

#print axioms bitPrefix_on_cell
#print axioms lowBits_append
#print axioms lowBits_drop
end GBLinnikTransfer
