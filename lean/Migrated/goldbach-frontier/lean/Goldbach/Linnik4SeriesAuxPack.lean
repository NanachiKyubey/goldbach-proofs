import Goldbach.Linnik4SeriesAuxBasic

/-!
# 4T · packed natural numbers for the residue laws

A function `f : ℕ → ℕ` on `n` lanes of `w` bits is packed as `pk w f n = Σ_{r<n} f r 2^(w r)`.
The kernel checks of the main-term certificate work on packed numbers only:

* `rb`: change of lane width (structural halving), exact when the lanes fit;
* `lawP`: the law of a list of kinds, one `Nat.mul` and one reduction mod `2^(w d) - 1` per
  exponent (cyclic convolution);
* `comb`: integer combination of laws;
* `chk`: lanewise comparison of two packed numbers (structural halving);
* tiling of a law mod `d` to a multiple modulus by one multiplication.

Every function is a structural recursion on natural numbers or lists, so that `decide +kernel`
evaluates it with the kernel's GMP arithmetic. The soundness theorems identify the result with
`pk w (lawZ d o ks ·) d` and turn a successful check into lanewise inequalities.
-/

namespace Goldbach.Lk4T

open Finset

/-! ### Packing -/

/-- `n` lanes of `w` bits. -/
def pk (w : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ r ∈ range n, f r * 2 ^ (w * r)

lemma pk_add (w : ℕ) (f : ℕ → ℕ) (m n : ℕ) :
    pk w f (m + n) = pk w f m + 2 ^ (w * m) * pk w (fun r => f (m + r)) n := by
  unfold pk
  rw [sum_range_add, mul_sum]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [mul_add, pow_add]
  ring

lemma pk_congr {w n : ℕ} {f g : ℕ → ℕ} (h : ∀ r < n, f r = g r) : pk w f n = pk w g n :=
  sum_congr rfl fun r hr => by rw [h r (mem_range.mp hr)]

lemma pk_lt {w n : ℕ} {f : ℕ → ℕ} (hf : ∀ r < n, f r < 2 ^ w) : pk w f n < 2 ^ (w * n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have h1 := ih (fun r hr => hf r (by omega))
    have h2 := hf n (by omega)
    unfold pk at h1 ⊢
    rw [sum_range_succ]
    have e : 2 ^ (w * (n + 1)) = 2 ^ w * 2 ^ (w * n) := by
      rw [mul_add, mul_one, pow_add, mul_comm]
    rw [e]
    calc ∑ x ∈ range n, f x * 2 ^ (w * x) + f n * 2 ^ (w * n)
        < 2 ^ (w * n) + f n * 2 ^ (w * n) := by omega
      _ = (f n + 1) * 2 ^ (w * n) := by ring
      _ ≤ 2 ^ w * 2 ^ (w * n) := Nat.mul_le_mul_right _ h2

lemma pk_mod_div {w m n : ℕ} {f : ℕ → ℕ} (hf : ∀ r < m, f r < 2 ^ w) :
    pk w f (m + n) % 2 ^ (w * m) = pk w f m ∧
      pk w f (m + n) / 2 ^ (w * m) = pk w (fun r => f (m + r)) n := by
  rw [pk_add]
  have hlt := pk_lt hf
  have hpos : 0 < 2 ^ (w * m) := by positivity
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]

lemma pk_extend {w n m : ℕ} {f : ℕ → ℕ} (hnm : n ≤ m) (h0 : ∀ r, n ≤ r → r < m → f r = 0) :
    pk w f m = pk w f n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [pk_add]
  have : pk w (fun r => f (n + r)) k = 0 := by
    unfold pk
    exact sum_eq_zero fun r hr => by
      dsimp only
      rw [h0 (n + r) (by omega) (by simp at hr; omega), zero_mul]
  rw [this, mul_zero, add_zero]

lemma pk_one (w : ℕ) (f : ℕ → ℕ) : pk w f 1 = f 0 := by simp [pk]

lemma pk_fadd (w n : ℕ) (f g : ℕ → ℕ) : pk w (fun r => f r + g r) n = pk w f n + pk w g n := by
  unfold pk
  rw [← sum_add_distrib]
  exact sum_congr rfl fun r _ => by ring

lemma pk_smul (w n c : ℕ) (f : ℕ → ℕ) : pk w (fun r => c * f r) n = c * pk w f n := by
  unfold pk
  rw [mul_sum]
  exact sum_congr rfl fun r _ => by ring

lemma pk_zero_fun (w n : ℕ) : pk w (fun _ => 0) n = 0 := by simp [pk]

lemma pk_le_mul {w n B : ℕ} {f : ℕ → ℕ} (hf : ∀ r < n, f r ≤ B) :
    pk w f n ≤ B * pk w (fun _ => 1) n := by
  unfold pk
  rw [mul_sum]
  exact sum_le_sum fun r hr => by
    have := hf r (mem_range.mp hr)
    rw [one_mul]
    exact Nat.mul_le_mul_right _ this

/-- The repunit: `(2^w - 1) · Σ_{r<n} 2^(w r) + 1 = 2^(w n)`. -/
lemma rep_eq (w n : ℕ) : pk w (fun _ => 1) n * (2 ^ w - 1) + 1 = 2 ^ (w * n) := by
  have hX : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    unfold pk at ih ⊢
    rw [sum_range_succ, one_mul, add_mul]
    have e : 2 ^ (w * (n + 1)) = 2 ^ (w * n) * 2 ^ w := by rw [mul_add, mul_one, pow_add]
    rw [e]
    have e2 : 2 ^ (w * n) * (2 ^ w - 1) + 2 ^ (w * n) = 2 ^ (w * n) * 2 ^ w := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hX]
    omega

lemma rep_div (w n : ℕ) (hw : 1 ≤ w) :
    (2 ^ (w * n) - 1) / (2 ^ w - 1) = pk w (fun _ => 1) n := by
  have h := rep_eq w n
  have hX : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  rw [← h, Nat.add_sub_cancel]
  exact Nat.mul_div_cancel _ (by omega)

lemma pk_lt_rep {w n B : ℕ} {f : ℕ → ℕ} (hn : 0 < n) (hB : B + 2 ≤ 2 ^ w)
    (hf : ∀ r < n, f r ≤ B) : pk w f n < 2 ^ (w * n) - 1 := by
  have h1 := pk_le_mul (w := w) hf
  have h2 := rep_eq w n
  have hR : 1 ≤ pk w (fun _ => 1) n := by
    unfold pk
    calc 1 = 1 * 2 ^ (w * 0) := by simp
      _ ≤ ∑ r ∈ range n, 1 * 2 ^ (w * r) :=
          single_le_sum (f := fun r => 1 * 2 ^ (w * r)) (fun _ _ => Nat.zero_le _)
            (mem_range.mpr hn)
  have h3 : B * pk w (fun _ => 1) n < (2 ^ w - 1) * pk w (fun _ => 1) n :=
    Nat.mul_lt_mul_of_pos_right (by omega) hR
  rw [mul_comm (2 ^ w - 1)] at h3
  omega

/-! ### Lanes, and the lanewise comparison by guard bits -/

lemma pk_lane {w n : ℕ} {h : ℕ → ℕ} (hh : ∀ r < n, h r < 2 ^ w) {r : ℕ} (hr : r < n) :
    pk w h n / 2 ^ (w * r) % 2 ^ w = h r := by
  obtain ⟨m, rfl⟩ : ∃ m, n = r + (1 + m) := ⟨n - r - 1, by omega⟩
  rw [(pk_mod_div (n := 1 + m) (fun i hi => hh i (by omega))).2]
  have := (pk_mod_div (w := w) (m := 1) (n := m) (f := fun i => h (r + i))
    (fun i hi => hh (r + i) (by omega))).1
  rw [mul_one] at this
  rw [this, pk_one, add_zero]

lemma testBit_pk {w n : ℕ} {h : ℕ → ℕ} (hh : ∀ r < n, h r < 2 ^ w) {r i : ℕ} (hr : r < n)
    (hi : i < w) : (pk w h n).testBit (i + w * r) = (h r).testBit i := by
  rw [← pk_lane hh hr, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [hi]

/-- Lanewise `b ≤ a` on `n` lanes of `w` bits, lanes below `2^(w-1)`: one subtraction and one
`&&&` with the guard bits `G`. -/
def gchk (w n a b : ℕ) : Bool :=
  decide ((a + 2 ^ (w - 1) * ((2 ^ (w * n) - 1) / (2 ^ w - 1)) - b) &&&
    (2 ^ (w - 1) * ((2 ^ (w * n) - 1) / (2 ^ w - 1))) =
    2 ^ (w - 1) * ((2 ^ (w * n) - 1) / (2 ^ w - 1)))

theorem gchk_sound {w n : ℕ} (hw : 1 ≤ w) {f g : ℕ → ℕ} (hf : ∀ r < n, f r < 2 ^ (w - 1))
    (hg : ∀ r < n, g r < 2 ^ (w - 1)) (h : gchk w n (pk w f n) (pk w g n) = true) :
    ∀ r < n, g r ≤ f r := by
  set c := 2 ^ (w - 1) with hc
  have hc2 : 2 ^ w = c + c := by
    rw [hc, ← two_mul, ← pow_succ']; congr 1; omega
  have hG : c * ((2 ^ (w * n) - 1) / (2 ^ w - 1)) = pk w (fun _ => c) n := by
    rw [rep_div w n hw, ← pk_smul]; simp
  unfold gchk at h
  rw [← hc, hG, decide_eq_true_eq] at h
  set H : ℕ → ℕ := fun r => f r + c - g r with hH
  have hsum : pk w f n + pk w (fun _ => c) n = pk w H n + pk w g n := by
    rw [← pk_fadd, ← pk_fadd]
    exact pk_congr fun r hr => by have := hg r hr; simp only [hH]; omega
  rw [hsum, Nat.add_sub_cancel] at h
  have hHl : ∀ r < n, H r < 2 ^ w := fun r hr => by
    have := hf r hr; simp only [hH]; omega
  have hc0 : 0 < c := by positivity
  have hcl : ∀ r < n, (fun _ => c) r < 2 ^ w := fun r _ => by simp only; omega
  intro r hr
  have hb := congrArg (fun x => x.testBit (w - 1 + w * r)) h
  simp only [Nat.testBit_and] at hb
  rw [testBit_pk hHl hr (by omega), testBit_pk hcl hr (by omega), hc,
    Nat.testBit_two_pow_self] at hb
  have hge := Nat.ge_two_pow_of_testBit (by simpa using hb)
  rw [← hc] at hge
  simp only [hH] at hge
  have := hg r hr
  omega

/-! ### Sums of powers and residues -/

lemma list_sum_range (o : ℕ) (F : ℕ → ℕ) : ((List.range o).map F).sum = ∑ j ∈ range o, F j := by
  induction o with
  | zero => simp
  | succ o ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-- Powers at residues `p j < d` as a packed count. -/
lemma sum_pow_eq_pk (w d o : ℕ) (p : ℕ → ℕ) (hp : ∀ j, p j < d) :
    ∑ j ∈ range o, 2 ^ (w * p j) = pk w (fun x => ((range o).filter (fun j => p j = x)).card) d := by
  unfold pk
  rw [← sum_fiberwise_of_maps_to (s := range o) (t := range d) (g := p)
    (fun j _ => mem_range.mpr (hp j))]
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  rw [card_eq_sum_ones, sum_mul]
  exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2, one_mul]

lemma card_filter_lt (o x : ℕ) (p : ℕ → ℕ) : ((range o).filter (fun j => p j = x)).card ≤ o :=
  (card_filter_le _ _).trans (card_range o).le

/-- The packed base of one kind: `Σ_{j<o} 2^(w posN d k j)`. -/
def baseW (w d o k : ℕ) : ℕ := ((List.range o).map fun j => 2 ^ (w * posN d k j)).sum

lemma base_sound (w d o k : ℕ) : baseW w d o k = ∑ j ∈ range o, 2 ^ (w * posN d k j) := by
  unfold baseW
  rw [list_sum_range]

/-! ### Cyclic convolution modulo `2^(w d) - 1` -/

lemma sum_range_zmod {R : Type*} [AddCommMonoid R] {d : ℕ} (hd : 0 < d) (F : ℕ → R) (c : ZMod d) :
    ∑ y ∈ range d, (if (y : ZMod d) = c then F y else 0) = F c.val := by
  have : NeZero d := ⟨hd.ne'⟩
  rw [sum_eq_single c.val]
  · simp
  · intro y hy hne
    rw [if_neg]
    intro h
    apply hne
    rw [← h, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hy)]
  · intro h
    exact absurd (mem_range.mpr (ZMod.val_lt c)) h

lemma natCast_inj_lt {d a b : ℕ} (ha : a < d) (hb : b < d) (h : (a : ZMod d) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

lemma pow_mod_period {M d : ℕ} {Y : ZMod M} (hY : Y ^ d = 1) (n : ℕ) : Y ^ n = Y ^ (n % d) := by
  conv_lhs => rw [← Nat.div_add_mod n d, pow_add, pow_mul, hY, one_pow, one_mul]

/-- One exponent: multiplication by the packed base is the cyclic convolution. -/
theorem prod_step {w d o M : ℕ} (hd : 0 < d) (hM : M + 1 = 2 ^ (w * d)) (p : ℕ → ℕ)
    (hp : ∀ j, p j < d) (g : ZMod d → ℕ) :
    (((∑ j ∈ range o, 2 ^ (w * p j)) * pk w (fun r => g r) d : ℕ) : ZMod M) =
      ((pk w (fun r => ∑ j ∈ range o, g ((r : ZMod d) - (p j : ZMod d))) d : ℕ) : ZMod M) := by
  unfold pk
  push_cast
  simp only [pow_mul]
  set Y : ZMod M := (2 : ZMod M) ^ w with hYdef
  have hY : Y ^ d = 1 := by
    rw [hYdef, ← pow_mul]
    have : ((2 ^ (w * d) : ℕ) : ZMod M) = 1 := by
      rw [← hM, Nat.cast_add, ZMod.natCast_self, Nat.cast_one, zero_add]
    exact_mod_cast this
  rw [sum_mul]
  simp only [mul_sum, sum_mul]
  rw [sum_comm (s := range d) (t := range o)]
  refine sum_congr rfl fun j _ => ?_
  have hpj := hp j
  refine sum_nbij' (fun y => (p j + y) % d) (fun r => (r + d - p j) % d) ?_ ?_ ?_ ?_ ?_
  · intro y _; exact mem_range.mpr (Nat.mod_lt _ hd)
  · intro r _; exact mem_range.mpr (Nat.mod_lt _ hd)
  · intro y hy
    apply natCast_inj_lt (Nat.mod_lt _ hd) (mem_range.mp hy)
    have hle : p j ≤ (p j + y) % d + d := by omega
    simp only [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self]
    ring
  · intro r hr
    apply natCast_inj_lt (Nat.mod_lt _ hd) (mem_range.mp hr)
    have hle : p j ≤ r + d := by omega
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hle, ZMod.natCast_self]
    ring
  · intro y _
    have e1 : (((p j + y) % d : ℕ) : ZMod d) - (p j : ZMod d) = (y : ZMod d) := by
      rw [ZMod.natCast_mod]; push_cast; ring
    simp only [e1]
    rw [← pow_mod_period hY (p j + y), pow_add]
    ring

/-! ### Laws -/

/-- The packed law of a list of kinds: one product and one reduction per exponent. -/
def lawP (w d : ℕ) (base : ℕ → ℕ) : List ℕ → ℕ
  | [] => 1
  | k :: ks => base k * lawP w d base ks % (2 ^ (w * d) - 1)

theorem lawP_eq {w d o : ℕ} (hd : 0 < d) (ho : 1 ≤ o) (base : ℕ → ℕ)
    (hb : ∀ k, base k = ∑ j ∈ range o, 2 ^ (w * posN d k j)) :
    ∀ ks : List ℕ, o ^ ks.length + 2 ≤ 2 ^ w →
      lawP w d base ks = pk w (fun r => lawZ d o ks r) d
  | [], _ => by
    simp only [lawP, lawZ, cntG]
    unfold pk
    have h := sum_range_zmod hd (fun r => 2 ^ (w * r)) (0 : ZMod d)
    simp only [ite_mul, one_mul, zero_mul]
    rw [h]
    have : NeZero d := ⟨hd.ne'⟩
    simp [ZMod.val_zero]
  | k :: ks, hw => by
    have hw' : o ^ ks.length + 2 ≤ 2 ^ w := by
      have : o ^ ks.length ≤ o ^ (k :: ks).length :=
        Nat.pow_le_pow_right ho (by simp)
      omega
    simp only [lawP]
    rw [hb k, lawP_eq hd ho base hb ks hw']
    have hM : (2 ^ (w * d) - 1) + 1 = 2 ^ (w * d) := Nat.sub_add_cancel Nat.one_le_two_pow
    have hlt : pk w (fun r => lawZ d o (k :: ks) r) d < 2 ^ (w * d) - 1 :=
      pk_lt_rep hd hw (fun r _ => lawZ_le d o (k :: ks) _)
    rw [← Nat.mod_eq_of_lt hlt, ← ZMod.natCast_eq_natCast_iff',
      prod_step hd hM (posN d k) (posN_lt hd k) (lawZ d o ks)]
    rfl

/-! ### Integer combinations of laws -/

/-- Packed combination `Σ sel(e) 2^(4-k) o^(4-k) law(e)` over a coefficient table. -/
def comb (o : ℕ) (law : List ℕ → ℕ) (tab : List (List ℕ × ℕ × ℕ)) (sel : ℕ × ℕ → ℕ) : ℕ :=
  (tab.map fun e => sel e.2 * (2 ^ (4 - e.1.length) * o ^ (4 - e.1.length)) * law e.1).sum

/-- The same combination lanewise. -/
def combF (d o : ℕ) (tab : List (List ℕ × ℕ × ℕ)) (sel : ℕ × ℕ → ℕ) (r : ℕ) : ℕ :=
  (tab.map fun e => sel e.2 * (2 ^ (4 - e.1.length) * o ^ (4 - e.1.length)) *
    lawZ d o e.1 r).sum

/-- A lane bound for `combF`. -/
def combB (o : ℕ) (tab : List (List ℕ × ℕ × ℕ)) (sel : ℕ × ℕ → ℕ) : ℕ :=
  (tab.map fun e => sel e.2 * (2 ^ (4 - e.1.length) * o ^ (4 - e.1.length)) *
    o ^ e.1.length).sum

lemma comb_pk {w d o : ℕ} {law : List ℕ → ℕ} (sel : ℕ × ℕ → ℕ) :
    ∀ tab : List (List ℕ × ℕ × ℕ), (∀ e ∈ tab, law e.1 = pk w (fun r => lawZ d o e.1 r) d) →
      comb o law tab sel = pk w (combF d o tab sel) d
  | [], _ => by unfold pk; simp [comb, combF]
  | e :: tab, h => by
    have ih := comb_pk sel tab (fun e he => h e (List.mem_cons_of_mem _ he))
    unfold comb combF at *
    simp only [List.map_cons, List.sum_cons]
    rw [ih, h e List.mem_cons_self, ← pk_smul, ← pk_fadd]

lemma combF_le (d o : ℕ) (sel : ℕ × ℕ → ℕ) (r : ℕ) :
    ∀ tab : List (List ℕ × ℕ × ℕ), combF d o tab sel r ≤ combB o tab sel
  | [] => by simp [combF, combB]
  | e :: tab => by
    have ih := combF_le d o sel r tab
    unfold combF combB at *
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (lawZ_le d o e.1 _)) ih

/-! ### The check of one modulus -/

/-- Lane width of the laws and of the combinations. -/
def W : ℕ := 96

/-- The packed laws mod `d` with period `o`. -/
def lawsOf (d o : ℕ) : List ℕ → ℕ := lawP W d (fun k => baseW W d o k)

/-- `combF fst + Bn ≥ combF snd + Bp` on all lanes `r < d`. -/
def exCheck (d o : ℕ) (tab : List (List ℕ × ℕ × ℕ)) (Bp Bn : ℕ) : Bool :=
  gchk W d (comb o (lawsOf d o) tab Prod.fst + Bn * ((2 ^ (W * d) - 1) / (2 ^ W - 1)))
    (comb o (lawsOf d o) tab Prod.snd + Bp * ((2 ^ (W * d) - 1) / (2 ^ W - 1))) &&
  decide (combB o tab Prod.fst + Bn < 2 ^ (W - 1)) &&
  decide (combB o tab Prod.snd + Bp < 2 ^ (W - 1))

lemma lawsOf_eq {d o : ℕ} (hd : 0 < d) (ho : 1 ≤ o) (ho4 : o ^ 4 + 2 ≤ 2 ^ W) (ks : List ℕ)
    (hks : ks.length ≤ 4) : lawsOf d o ks = pk W (fun r => lawZ d o ks r) d := by
  refine lawP_eq hd ho _ (fun k => base_sound W d o k) ks ?_
  have : o ^ ks.length ≤ o ^ 4 := Nat.pow_le_pow_right ho hks
  omega

lemma comb_rep {d o : ℕ} (tab : List (List ℕ × ℕ × ℕ)) (sel : ℕ × ℕ → ℕ)
    (law : List ℕ → ℕ) (h : ∀ e ∈ tab, law e.1 = pk W (fun r => lawZ d o e.1 r) d) (B : ℕ) :
    comb o law tab sel + B * ((2 ^ (W * d) - 1) / (2 ^ W - 1)) =
      pk W (fun r => combF d o tab sel r + B) d := by
  rw [comb_pk sel tab h, rep_div W d (by norm_num [W]), ← pk_smul, pk_fadd]
  simp

theorem exCheck_sound {d o : ℕ} {tab : List (List ℕ × ℕ × ℕ)} {Bp Bn : ℕ} (hd : 0 < d)
    (ho : 1 ≤ o) (ho4 : o ^ 4 + 2 ≤ 2 ^ W) (htab : ∀ e ∈ tab, e.1.length ≤ 4)
    (h : exCheck d o tab Bp Bn = true) :
    ∀ r < d, combF d o tab Prod.snd r + Bp ≤ combF d o tab Prod.fst r + Bn := by
  unfold exCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hc, hb1⟩, hb2⟩ := h
  have hlaw : ∀ e ∈ tab, lawsOf d o e.1 = pk W (fun r => lawZ d o e.1 r) d :=
    fun e he => lawsOf_eq hd ho ho4 e.1 (htab e he)
  rw [comb_rep tab _ _ hlaw, comb_rep tab _ _ hlaw] at hc
  exact gchk_sound (by norm_num [W])
    (fun r _ => by have := combF_le d o Prod.fst r tab; omega)
    (fun r _ => by have := combF_le d o Prod.snd r tab; omega) hc

/-! ### Tiling a law to a multiple modulus -/

lemma pk_tile (w d : ℕ) (f : ℕ → ℕ) :
    ∀ q : ℕ, pk w f d * ∑ i ∈ range q, (2 ^ (w * d)) ^ i = pk w (fun r => f (r % d)) (d * q)
  | 0 => by simp [pk]
  | q + 1 => by
    rw [sum_range_succ, mul_add, pk_tile w d f q, Nat.mul_succ, pk_add]
    congr 1
    rw [mul_comm (pk w f d), ← pow_mul, show w * d * q = w * (d * q) by ring]
    congr 1
    exact pk_congr fun r hr => by rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt hr]

lemma tile_eq {w d Q : ℕ} (hw : 1 ≤ w) (hd : 0 < d) (hdQ : d ∣ Q) (f : ℕ → ℕ) :
    pk w f d * ((2 ^ (w * Q) - 1) / (2 ^ (w * d) - 1)) = pk w (fun r => f (r % d)) Q := by
  obtain ⟨q, rfl⟩ := hdQ
  have h2 : 2 ≤ 2 ^ (w * d) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (w * d) := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero (by omega) hd.ne'))
  rw [show 2 ^ (w * (d * q)) = (2 ^ (w * d)) ^ q by rw [← pow_mul, mul_assoc],
    ← Nat.geomSum_eq h2 q, pk_tile]

/-! ### The joint check over the divisors of one modulus -/

/-- Rows `(d, o, H)`: modulus, period, `H = 1 / h(d)`. Weighted tiled sum of combinations. -/
def jtSum (Q Tj : ℕ) (rows : List (ℕ × ℕ × ℕ)) (tab : List (List ℕ × ℕ × ℕ))
    (sel : ℕ × ℕ → ℕ) : ℕ :=
  (rows.map fun x => Tj / (x.2.1 ^ 4 * x.2.2) *
    (comb x.2.1 (lawsOf x.1 x.2.1) tab sel * ((2 ^ (W * Q) - 1) / (2 ^ (W * x.1) - 1)))).sum

def jtF (Tj : ℕ) (rows : List (ℕ × ℕ × ℕ)) (tab : List (List ℕ × ℕ × ℕ))
    (sel : ℕ × ℕ → ℕ) (r : ℕ) : ℕ :=
  (rows.map fun x => Tj / (x.2.1 ^ 4 * x.2.2) * combF x.1 x.2.1 tab sel (r % x.1)).sum

def jtB (Tj : ℕ) (rows : List (ℕ × ℕ × ℕ)) (tab : List (List ℕ × ℕ × ℕ))
    (sel : ℕ × ℕ → ℕ) : ℕ :=
  (rows.map fun x => Tj / (x.2.1 ^ 4 * x.2.2) * combB x.2.1 tab sel).sum

def jtCheck (Q Tj : ℕ) (rows : List (ℕ × ℕ × ℕ)) (tab : List (List ℕ × ℕ × ℕ))
    (Bp Bn : ℕ) : Bool :=
  gchk W Q (jtSum Q Tj rows tab Prod.fst + Bn * ((2 ^ (W * Q) - 1) / (2 ^ W - 1)))
    (jtSum Q Tj rows tab Prod.snd + Bp * ((2 ^ (W * Q) - 1) / (2 ^ W - 1))) &&
  decide (jtB Tj rows tab Prod.fst + Bn < 2 ^ (W - 1)) &&
  decide (jtB Tj rows tab Prod.snd + Bp < 2 ^ (W - 1))

/-- The conditions on one row of the joint check. -/
def jtRowOK (Q : ℕ) (x : ℕ × ℕ × ℕ) : Prop :=
  0 < x.1 ∧ x.1 ∣ Q ∧ 1 ≤ x.2.1 ∧ x.2.1 ^ 4 + 2 ≤ 2 ^ W

lemma jtSum_pk {Q Tj : ℕ} (tab : List (List ℕ × ℕ × ℕ)) (sel : ℕ × ℕ → ℕ)
    (htab : ∀ e ∈ tab, e.1.length ≤ 4) :
    ∀ rows : List (ℕ × ℕ × ℕ), (∀ x ∈ rows, jtRowOK Q x) →
      jtSum Q Tj rows tab sel = pk W (jtF Tj rows tab sel) Q
  | [], _ => by unfold pk; simp [jtSum, jtF]
  | x :: rows, h => by
    have ih := jtSum_pk (Q := Q) (Tj := Tj) tab sel htab rows
      (fun y hy => h y (List.mem_cons_of_mem _ hy))
    obtain ⟨h1, h2, h4, h6⟩ := h x List.mem_cons_self
    have hlaw : ∀ e ∈ tab, lawsOf x.1 x.2.1 e.1 = pk W (fun r => lawZ x.1 x.2.1 e.1 r) x.1 :=
      fun e he => lawsOf_eq h1 h4 h6 e.1 (htab e he)
    unfold jtSum jtF at *
    simp only [List.map_cons, List.sum_cons]
    rw [ih, comb_pk sel tab hlaw, tile_eq (by norm_num [W]) h1 h2, ← pk_smul, ← pk_fadd]

lemma jtF_le (Tj : ℕ) (tab : List (List ℕ × ℕ × ℕ)) (sel : ℕ × ℕ → ℕ) (r : ℕ) :
    ∀ rows : List (ℕ × ℕ × ℕ), jtF Tj rows tab sel r ≤ jtB Tj rows tab sel
  | [] => by simp [jtF, jtB]
  | x :: rows => by
    have ih := jtF_le Tj tab sel r rows
    unfold jtF jtB at *
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (combF_le _ _ _ _ _)) ih

theorem jtCheck_sound {Q Tj : ℕ} {rows : List (ℕ × ℕ × ℕ)} {tab : List (List ℕ × ℕ × ℕ)}
    {Bp Bn : ℕ} (htab : ∀ e ∈ tab, e.1.length ≤ 4)
    (hrows : ∀ x ∈ rows, jtRowOK Q x) (h : jtCheck Q Tj rows tab Bp Bn = true) :
    ∀ r < Q, jtF Tj rows tab Prod.snd r + Bp ≤ jtF Tj rows tab Prod.fst r + Bn := by
  unfold jtCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hc, hb1⟩, hb2⟩ := h
  have e : ∀ (sel : ℕ × ℕ → ℕ) (B : ℕ), jtSum Q Tj rows tab sel +
      B * ((2 ^ (W * Q) - 1) / (2 ^ W - 1)) = pk W (fun r => jtF Tj rows tab sel r + B) Q := by
    intro sel B
    rw [jtSum_pk tab sel htab rows hrows, rep_div W Q (by norm_num [W]), ← pk_smul, pk_fadd]
    simp
  rw [e, e] at hc
  exact gchk_sound (by norm_num [W])
    (fun r _ => by have := jtF_le Tj tab Prod.fst r rows; omega)
    (fun r _ => by have := jtF_le Tj tab Prod.snd r rows; omega) hc

/-! ### Coefficient tables and rows of the certificate -/

/-- Class `N ≡ 0 (mod 3)`, `κ = -1/5`, design `designK4`: entries `(kinds, cp, cn)` with
`c_m λ_m · 25 · 10^6 = cp - cn`. -/
def tab0 : List (List ℕ × ℕ × ℕ) :=
  [([1, 1, 1, 1], 36000000, 0), ([0, 1, 1, 1], 33857984, 0), ([0, 0, 1, 1], 211139520, 0),
   ([0, 0, 0, 1], 138003120, 0), ([0, 0, 0, 0], 11215920, 0), ([0, 0, 0], 0, 7312848),
   ([0, 0, 1], 0, 6647520), ([0, 1, 1], 0, 15923520), ([1, 1, 1], 0, 6930384),
   ([0, 0], 0, 979092), ([0, 1], 0, 1459536), ([1, 1], 0, 98736), ([0, 2], 0, 150816),
   ([0, 3], 0, 180612), ([1, 3], 0, 98880)]
/-- Class `N ≡ 1`, `κ = -1/5`, the mirror design. -/
def tab1 : List (List ℕ × ℕ × ℕ) :=
  [([0, 0, 0, 0], 48000000, 0), ([0, 0, 0, 1], 33857984, 0), ([0, 0, 1, 1], 158354640, 0),
   ([0, 1, 1, 1], 184004160, 0), ([1, 1, 1, 1], 11215920, 0), ([1, 1, 1], 0, 5484636),
   ([0, 1, 1], 0, 6647520), ([0, 0, 1], 0, 21231360), ([0, 0, 0], 0, 5197788),
   ([1, 1], 0, 1305456), ([0, 1], 0, 1094652), ([0, 0], 0, 98736), ([1, 3], 0, 113112),
   ([1, 2], 0, 240816), ([0, 2], 0, 74160)]
/-- Class `N ≡ 2`, `κ = 1/5`, design `designK4`. -/
def tab2 : List (List ℕ × ℕ × ℕ) :=
  [([1, 1, 1, 1], 48000000, 0), ([0, 1, 1, 1], 33857984, 0), ([0, 0, 1, 1], 158354640, 0),
   ([0, 0, 0, 1], 184004160, 0), ([0, 0, 0, 0], 11215920, 0), ([0, 0, 0], 0, 5484636),
   ([0, 0, 1], 0, 6647520), ([0, 1, 1], 0, 21231360), ([1, 1, 1], 0, 5197788),
   ([0, 0], 0, 1305456), ([0, 1], 0, 1094652), ([1, 1], 0, 98736), ([0, 2], 0, 113112),
   ([0, 3], 0, 240816), ([1, 3], 0, 74160)]

def tabOf (t : ℕ) : List (List ℕ × ℕ × ℕ) := if t = 0 then tab0 else if t = 1 then tab1 else tab2

def E18 : ℕ := 10 ^ 18
/-- `25 · 10^6 · 16 · o^4`: the common denominator of a class function mod `d`. -/
def SS (o : ℕ) : ℕ := 400000000 * o ^ 4
def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b
/-- `Π (p - 2)`: the reciprocal of `h(d)` for `d = Π p`. -/
def hden (ps : List ℕ) : ℕ := (ps.map fun p => p - 2).prod
/-- A period of `4` from a period of `2`. -/
def oOf (p : ℕ) : ℕ := if p % 2 = 0 then p / 2 else p
/-- Trial division up to `45`, enough below `2116 = 46²`. -/
def isPr (p : ℕ) : Bool := decide (2 ≤ p) && decide (p < 2116) &&
  (List.range 46).all fun m => decide (m < 2) || decide (m = p) || decide (p % m ≠ 0)
def sortedLt : List ℕ → Bool
  | a :: b :: l => decide (a < b) && sortedLt (b :: l)
  | _ => true
def primesOK (ps : List ℕ) : Bool := sortedLt ps && ps.all fun p => isPr p && decide (3 < p)
/-- The modulus `d = Π ps` (distinct primes `> 3`), with `2^p ≡ 1 (mod d)`. -/
def modOK (d : ℕ) (ps : List ℕ) (p : ℕ) : Bool :=
  primesOK ps && decide (ps.prod = d) && decide (0 < p) && decide (2 ^ p % d = 1 % d) &&
  decide (oOf p ^ 4 + 2 ≤ 2 ^ W)

/-- One extra modulus: `d`, its primes, a period `p` of `2`, and for the classes `t = 0, 1, 2`
the lower bound `(zp_t - zn_t) / 10^18` of `h(d) · min_r F_{t,d}(r)`. -/
structure XRow where
  d : ℕ
  ps : List ℕ
  p : ℕ
  zp : List ℕ
  zn : List ℕ

def exRow (x : XRow) : Bool :=
  modOK x.d x.ps x.p && decide (5005 % x.d ≠ 0) &&
  (List.range 3).all fun t =>
    exCheck x.d (oOf x.p) (tabOf t)
      (cdiv (x.zp.getD t 0 * hden x.ps * SS (oOf x.p)) E18)
      (x.zn.getD t 0 * hden x.ps * SS (oOf x.p) / E18)

/-- One divisor of `5005` in the joint check. -/
structure JRow where
  d : ℕ
  ps : List ℕ
  p : ℕ

def jtRows (js : List JRow) : List (ℕ × ℕ × ℕ) := js.map fun x => (x.d, oOf x.p, hden x.ps)
/-- `30^4 · 1485`: common multiple of `o_d^4 / h(d)` over the divisors of `5005`. -/
def TJ : ℕ := 1202850000

def jointOK (js : List JRow) (jzp jzn : List ℕ) : Bool :=
  js.all (fun x => modOK x.d x.ps x.p && decide (5005 % x.d = 0) &&
    decide (TJ % (oOf x.p ^ 4 * hden x.ps) = 0)) &&
  (List.range 3).all fun t => jtCheck 5005 TJ (jtRows js) (tabOf t)
    (cdiv (jzp.getD t 0 * (TJ * 400000000)) E18) (jzn.getD t 0 * (TJ * 400000000) / E18)

def sumZ (xs : List XRow) (t : ℕ) (sel : XRow → List ℕ) : ℕ := (xs.map fun x => (sel x).getD t 0).sum
/-- `certMain` in units of `10^-18`, by class (`t = 1` uses the class `2` value). -/
def certNum (t : ℕ) : ℕ := if t = 0 then 965203173948000000 else 970097235864000000

def totalOK (xs : List XRow) (jzp jzn : List ℕ) : Bool := (List.range 3).all fun t =>
  decide (jzn.getD t 0 + sumZ xs t XRow.zn + certNum t ≤ jzp.getD t 0 + sumZ xs t XRow.zp)

/-- `⌊10^18 K̄(p) / (p · Π (q - 2))⌋` with `K̄ = 3/2` for odd `p`, `2` for even `p`. -/
def retTerm (ps : List ℕ) (p : ℕ) : ℕ :=
  if p % 2 = 1 then E18 * 3 / (2 * p * hden ps) else E18 * 2 / (p * hden ps)

def retOK (js : List JRow) (xs : List XRow) : Bool :=
  decide (1929457926362000000 ≤ (js.map fun x => retTerm x.ps x.p).sum +
    (xs.map fun x => retTerm x.ps x.p).sum)

end Goldbach.Lk4T
