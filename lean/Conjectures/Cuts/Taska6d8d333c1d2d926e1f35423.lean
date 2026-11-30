import Mathlib

namespace Conjectures.Cuts.Taska6d8d333c1d2d926e1f35423_aux

def oddMask : Nat := 277750963886142822178424017750633815255845771009041660501528902077499749507860618321785697921473922555513371967094720499512364860187230711481500615812060149352396868377800335721417374152141400316289945455030968365489420771499052668149869860562673749550489827637187523051544592614864423656485955913295981485887413906438225596054791896887523349978912043878118495628938715540642806137119093516891566265847058361459432331127010560753188048954105339465150545405476580251385923490459821572276164554048628699801540777984868764462037884201906331362819306481690484436600185784549364369486249095148089617414534077515776234247962380145126852459723354777967058943348562656608849736123586669070682138134420013755429409348358974509293221229861890282419374885931001253194523221797518488236734191685532031877165121839895612685177254934667166764228944065195573130684129368661558345121239182585898356150545715650403559277738057269714578758771335291154059764974641618416333966264082686396092203311560847704081773166642470954094860766235198978398476897873793780818664555321752069628115896962504499100226880870073123674845904958697328565603316880577724319399946311666408814462244509602636816354597086584147911465814094172921902314370818319565401283300376550379179460319139964436311361278843357066623878047463156631434965667090075166380457491168723426280108530808436044968475146234073312737359590459177666444088887457659529273499762252742346307779699538982877578078116228451662301615483139371056112281359468099205131420180802330126296968086030896122569493208732758392166249014512746880820637926671153187123470588050649920084536540919837468489965163639099417332491577022879584660960724890558050119075077733013608425681754599478926206195444689299550503707592295738835961742339145338708903120743054853339195362580984199970901284720155504442617286016807111349144684809799404081005921074931041936225302533987441355998488328658632932346884067437639015719366395775503869342090744107080635226537476357424725111058911708683332826583004415205970085147561794643839424506711476721051307588937138731797173288736196100849408987557821002391337859186183237936847785560422806582958856011686307750656128261235421356786192045057771780677584915694906694917616374801156194644291246721063891089275152431688085147044083382768787475014549927959953960732532116499992726029234585795683040840049403411310628678136340473473605071822410682437696800902421631226892643844650046598030262497933943614678169784426385689454
def mask250 : Nat := 1809251394333065553493296640760748560207343510400633813116524750123642650623
def divs128 : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]
def tinyQs : List Nat := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

theorem natMod_eq {a b : Nat} (hb : 0 < b) : a = b * (a / b) + Nat.mod a b ∧ Nat.mod a b < b :=
  ⟨(Nat.div_add_mod a b).symm, Nat.mod_lt a hb⟩

def isPrimeLt16384 (n : Nat) : Bool :=
  Nat.ble 2 n && Nat.blt n 16384 && divs128.all (fun d => Nat.ble n d || Nat.mod n d != 0)

theorem divs128_complete : ∀ m : Nat, m < 128 → Nat.Prime m → m ∈ divs128 := by
  decide

theorem isPrimeLt16384_sound {n : Nat} (h : isPrimeLt16384 n = true) : Nat.Prime n := by
  simp only [isPrimeLt16384, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨hn2, _⟩, hall⟩ := h
  by_contra hnp
  let m := n.minFac
  have hm_prime : Nat.Prime m := Nat.minFac_prime (by omega)
  have hm_dvd : m ∣ n := Nat.minFac_dvd n
  have hm_sq : m ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hm_lt128 : m < 128 := by
    by_contra hge
    have h128 : 128 ≤ m := by omega
    have hmul : 128 * 128 ≤ m * m := Nat.mul_le_mul h128 h128
    rw [sq] at hm_sq
    omega
  have hm_mem : m ∈ divs128 := divs128_complete m hm_lt128 hm_prime
  have hcond := hall m hm_mem
  have hm_le : m ≤ n := Nat.minFac_le (by omega)
  have hm_ne : m ≠ n := fun heq => hnp (heq ▸ hm_prime)
  rcases hcond with hle | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hm_dvd)

theorem oddChunk0 : (List.range 32).all (fun a => (List.range 16).all (fun b => let k := 0 + 16 * a + b; !Nat.testBit oddMask k || isPrimeLt16384 (2 * k + 1))) = true := by decide
theorem oddChunk1 : (List.range 32).all (fun a => (List.range 16).all (fun b => let k := 512 + 16 * a + b; !Nat.testBit oddMask k || isPrimeLt16384 (2 * k + 1))) = true := by decide
theorem oddChunk2 : (List.range 32).all (fun a => (List.range 16).all (fun b => let k := 1024 + 16 * a + b; !Nat.testBit oddMask k || isPrimeLt16384 (2 * k + 1))) = true := by decide
theorem oddChunk3 : (List.range 32).all (fun a => (List.range 16).all (fun b => let k := 1536 + 16 * a + b; !Nat.testBit oddMask k || isPrimeLt16384 (2 * k + 1))) = true := by decide
theorem oddChunk4 : (List.range 32).all (fun a => (List.range 16).all (fun b => let k := 2048 + 16 * a + b; !Nat.testBit oddMask k || isPrimeLt16384 (2 * k + 1))) = true := by decide
theorem oddChunk5 : (List.range 32).all (fun a => (List.range 16).all (fun b => let k := 2560 + 16 * a + b; !Nat.testBit oddMask k || isPrimeLt16384 (2 * k + 1))) = true := by decide
theorem oddChunk6 : (List.range 32).all (fun a => (List.range 16).all (fun b => let k := 3072 + 16 * a + b; !Nat.testBit oddMask k || isPrimeLt16384 (2 * k + 1))) = true := by decide
theorem oddChunk7 : (List.range 32).all (fun a => (List.range 16).all (fun b => let k := 3584 + 16 * a + b; !Nat.testBit oddMask k || isPrimeLt16384 (2 * k + 1))) = true := by decide
theorem oddChunk8 : (List.range 32).all (fun a => (List.range 16).all (fun b => let k := 4096 + 16 * a + b; !Nat.testBit oddMask k || isPrimeLt16384 (2 * k + 1))) = true := by decide
theorem oddChunk9 : (List.range 32).all (fun a => (List.range 16).all (fun b => let k := 4608 + 16 * a + b; !Nat.testBit oddMask k || isPrimeLt16384 (2 * k + 1))) = true := by decide
theorem oddChunk10 : (List.range 32).all (fun a => (List.range 16).all (fun b => let k := 5120 + 16 * a + b; !Nat.testBit oddMask k || isPrimeLt16384 (2 * k + 1))) = true := by decide
theorem oddChunk11 : (List.range 32).all (fun a => (List.range 16).all (fun b => let k := 5632 + 16 * a + b; !Nat.testBit oddMask k || isPrimeLt16384 (2 * k + 1))) = true := by decide
theorem oddChunk12 : (List.range 32).all (fun a => (List.range 16).all (fun b => let k := 6144 + 16 * a + b; !Nat.testBit oddMask k || isPrimeLt16384 (2 * k + 1))) = true := by decide
theorem oddChunk13 : (List.range 32).all (fun a => (List.range 16).all (fun b => let k := 6656 + 16 * a + b; !Nat.testBit oddMask k || isPrimeLt16384 (2 * k + 1))) = true := by decide
theorem oddChunk14 : (List.range 32).all (fun a => (List.range 16).all (fun b => let k := 7168 + 16 * a + b; !Nat.testBit oddMask k || isPrimeLt16384 (2 * k + 1))) = true := by decide
theorem oddChunk15 : (List.range 32).all (fun a => (List.range 16).all (fun b => let k := 7680 + 16 * a + b; !Nat.testBit oddMask k || isPrimeLt16384 (2 * k + 1))) = true := by decide

theorem oddMask_prime {k : Nat} (hk : k < 8192) (hb : Nat.testBit oddMask k = true) :
    Nat.Prime (2 * k + 1) := by
  have hchunk : ∀ (c : Nat),
      (List.range 32).all (fun a => (List.range 16).all (fun b => let m := c * 512 + 16 * a + b; !Nat.testBit oddMask m || isPrimeLt16384 (2 * m + 1))) = true →
      k / 512 = c → Nat.Prime (2 * k + 1) := by
    intro c hchk hc
    rw [List.all_eq_true] at hchk
    let r512 := Nat.mod k 512
    have hmod512 := natMod_eq (a := k) (b := 512) (by decide)
    let a := r512 / 16
    let b := Nat.mod r512 16
    have hmod16 := natMod_eq (a := r512) (b := 16) (by decide)
    have ha_lt : a < 32 := by omega
    have hb_lt : b < 16 := hmod16.2
    have hstep1 := hchk a (List.mem_range.mpr ha_lt)
    rw [List.all_eq_true] at hstep1
    have hstep := hstep1 b (List.mem_range.mpr hb_lt)
    have hk_eq : c * 512 + 16 * a + b = k := by omega
    dsimp only at hstep
    rw [hk_eq, hb] at hstep
    simp only [Bool.not_true, Bool.false_or] at hstep
    exact isPrimeLt16384_sound hstep
  have hdiv : k / 512 < 16 := by omega
  rcases (by omega : k / 512 = 0 ∨ k / 512 = 1 ∨ k / 512 = 2 ∨ k / 512 = 3 ∨
    k / 512 = 4 ∨ k / 512 = 5 ∨ k / 512 = 6 ∨ k / 512 = 7 ∨
    k / 512 = 8 ∨ k / 512 = 9 ∨ k / 512 = 10 ∨ k / 512 = 11 ∨
    k / 512 = 12 ∨ k / 512 = 13 ∨ k / 512 = 14 ∨ k / 512 = 15) with
    h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact hchunk 0 oddChunk0 h
  · exact hchunk 1 oddChunk1 h
  · exact hchunk 2 oddChunk2 h
  · exact hchunk 3 oddChunk3 h
  · exact hchunk 4 oddChunk4 h
  · exact hchunk 5 oddChunk5 h
  · exact hchunk 6 oddChunk6 h
  · exact hchunk 7 oddChunk7 h
  · exact hchunk 8 oddChunk8 h
  · exact hchunk 9 oddChunk9 h
  · exact hchunk 10 oddChunk10 h
  · exact hchunk 11 oddChunk11 h
  · exact hchunk 12 oddChunk12 h
  · exact hchunk 13 oddChunk13 h
  · exact hchunk 14 oddChunk14 h
  · exact hchunk 15 oddChunk15 h

theorem mask250_all : (List.range 25).all (fun a => (List.range 10).all (fun b => Nat.testBit mask250 (10 * a + b))) = true := by
  decide

theorem mask250_bit {i : Nat} (hi : i < 250) : Nat.testBit mask250 i = true := by
  have h := mask250_all
  rw [List.all_eq_true] at h
  have hmod10 := natMod_eq (a := i) (b := 10) (by decide)
  have ha : i / 10 < 25 := by omega
  have h1 := h (i / 10) (List.mem_range.mpr ha)
  rw [List.all_eq_true] at h1
  have h2 := h1 (Nat.mod i 10) (List.mem_range.mpr hmod10.2)
  have heq : 10 * (i / 10) + Nat.mod i 10 = i := by omega
  rwa [heq] at h2

def modPowGo (m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, acc, _ => acc
  | fuel + 1, b, acc, e =>
    let acc' := if Nat.mod e 2 == 1 then Nat.mod (acc * b) m else acc
    modPowGo m fuel (Nat.mod (b * b) m) acc' (e / 2)

def modPow20 (a e m : Nat) : Nat :=
  Nat.mod (modPowGo m 21 a 1 e) m

theorem modPowGo_modEq (m fuel b acc e : Nat) (he : e < 2 ^ fuel) :
    modPowGo m fuel b acc e ≡ acc * b ^ e [MOD m] := by
  induction fuel generalizing b acc e with
  | zero =>
    have he0 : e = 0 := by simpa using he
    subst he0
    simp [modPowGo, Nat.ModEq.refl]
  | succ fuel ih =>
    dsimp only [modPowGo]
    have he2 : e / 2 < 2 ^ fuel := by
      have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      omega
    have hbb : Nat.mod (b * b) m ≡ b * b [MOD m] := Nat.mod_modEq (b * b) m
    have hbb_pow : (Nat.mod (b * b) m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] := hbb.pow (e / 2)
    have hpow_eq : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by
      rw [← sq, ← pow_mul]
    rcases Nat.mod_two_eq_zero_or_one e with he0 | he1
    · have ih1 := ih (Nat.mod (b * b) m) acc (e / 2) he2
      have hcond : (Nat.mod e 2 == 1) = false := by
        change (e % 2 == 1) = false
        rw [he0]
        rfl
      simp only [hcond, Bool.false_eq_true, ↓reduceIte] at ih1 ⊢
      have hmul : acc * (Nat.mod (b * b) m) ^ (e / 2) ≡ acc * (b * b) ^ (e / 2) [MOD m] :=
        Nat.ModEq.mul_left acc hbb_pow
      have hmod2 := natMod_eq (a := e) (b := 2) (by decide)
      have hde : e = 2 * (e / 2) := by omega
      have hrhs : acc * (b * b) ^ (e / 2) = acc * b ^ e := by
        rw [hpow_eq, ← hde]
      exact ih1.trans (hrhs ▸ hmul)
    · have ih1 := ih (Nat.mod (b * b) m) (Nat.mod (acc * b) m) (e / 2) he2
      have hcond : (Nat.mod e 2 == 1) = true := by
        change (e % 2 == 1) = true
        rw [he1]
        rfl
      simp only [hcond, ↓reduceIte] at ih1 ⊢
      have hacc : Nat.mod (acc * b) m ≡ acc * b [MOD m] := Nat.mod_modEq (acc * b) m
      have hmul := hacc.mul hbb_pow
      have hmod2 := natMod_eq (a := e) (b := 2) (by decide)
      have hde : e = 2 * (e / 2) + 1 := by omega
      have hrhs : acc * b * (b * b) ^ (e / 2) = acc * b ^ e := by
        conv_rhs => rw [hde]
        rw [hpow_eq]
        ring
      exact ih1.trans (hrhs ▸ hmul)

theorem modPow20_modEq {a e m : Nat} (he : e < 2 ^ 21) :
    modPow20 a e m ≡ a ^ e [MOD m] := by
  dsimp only [modPow20]
  have h1 : Nat.mod (modPowGo m 21 a 1 e) m ≡ modPowGo m 21 a 1 e [MOD m] :=
    Nat.mod_modEq _ m
  have h2 := modPowGo_modEq m 21 a 1 e he
  rw [one_mul] at h2
  exact h1.trans h2

def checkPock (q r a : Nat) : Bool :=
  Nat.ble 16384 q && Nat.ble q 1000000 && Nat.mod q 2 == 1 &&
  Nat.ble 1001 r && Nat.ble r 16383 && Nat.mod r 2 == 1 &&
  Nat.testBit oddMask ((r - 1) / 2) &&
  Nat.mod (q - 1) r == 0 &&
  modPow20 a (q - 1) q == 1 &&
  Nat.gcd (modPow20 a ((q - 1) / r) q - 1) q == 1

theorem checkPock_sound {q r a : Nat} (h : checkPock q r a = true) :
    Nat.Prime q ∧ Nat.mod q 2 = 1 := by
  simp only [checkPock, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hq1, hq2⟩, hqodd⟩, hr1⟩, hr2⟩, hrodd⟩, hrmask⟩, hrdvd⟩, hfermat⟩, hgcd⟩
  refine ⟨?_, hqodd⟩
  have hr_mod := natMod_eq (a := r) (b := 2) (by decide)
  have hr_lt : (r - 1) / 2 < 8192 := by omega
  have hr_eq : 2 * ((r - 1) / 2) + 1 = r := by omega
  have hr_prime : Nat.Prime r := hr_eq ▸ oddMask_prime hr_lt hrmask
  by_contra hnp
  let p := q.minFac
  have hp_prime : Nat.Prime p := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ q := Nat.minFac_dvd q
  have hp_sq : p ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hnp
  have hp_le : p ≤ 1000 := by
    by_contra hgt
    have hp1001 : 1001 ≤ p := by omega
    have hmul : 1001 * 1001 ≤ p * p := Nat.mul_le_mul hp1001 hp1001
    rw [sq] at hp_sq
    omega
  haveI : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hq_pow : q - 1 < 2 ^ 21 := by omega
  have hm1 : modPow20 a (q - 1) q ≡ a ^ (q - 1) [MOD q] := modPow20_modEq hq_pow
  rw [hfermat] at hm1
  have hm1_p : 1 ≡ a ^ (q - 1) [MOD p] := hm1.of_dvd hp_dvd
  have hz_q1 : (a : ZMod p) ^ (q - 1) = 1 := by
    have hz := (ZMod.natCast_eq_natCast_iff 1 (a ^ (q - 1)) p).mpr hm1_p
    push_cast at hz
    exact hz.symm
  have ha_ne : (a : ZMod p) ≠ 0 := by
    intro h0
    have hq_ne : q - 1 ≠ 0 := by omega
    rw [h0, zero_pow hq_ne] at hz_q1
    exact zero_ne_one hz_q1
  let u : (ZMod p)ˣ := Units.mk0 (a : ZMod p) ha_ne
  have hu_q1 : u ^ (q - 1) = 1 := by
    ext
    push_cast
    exact hz_q1
  let k := (q - 1) / r
  have hr_dvd' : r ∣ q - 1 := Nat.dvd_of_mod_eq_zero hrdvd
  have hrk : r * k = q - 1 := Nat.mul_div_cancel' hr_dvd'
  have hk_lt : k < 2 ^ 21 := by
    have : k ≤ q - 1 := Nat.div_le_self _ _
    omega
  have hu_k : u ^ k ≠ 1 := by
    intro hk1
    have hzk : (a : ZMod p) ^ k = 1 := by
      have := congrArg Units.val hk1
      simpa [u] using this
    have hmp_k : a ^ k ≡ 1 [MOD p] := by
      refine (ZMod.natCast_eq_natCast_iff (a ^ k) 1 p).mp ?_
      push_cast
      exact hzk
    have hmp_pow : modPow20 a k q ≡ a ^ k [MOD p] := (modPow20_modEq hk_lt).of_dvd hp_dvd
    have hmp_1 : modPow20 a k q ≡ 1 [MOD p] := hmp_pow.trans hmp_k
    have hpos : 1 ≤ modPow20 a k q := by
      by_contra h0
      have hz0 : modPow20 a k q = 0 := by omega
      rw [hz0] at hmp_1
      have hp1 : p ∣ 1 := Nat.modEq_zero_iff_dvd.mp hmp_1.symm
      exact hp_prime.not_dvd_one hp1
    have hp_sub : p ∣ modPow20 a k q - 1 := (Nat.modEq_iff_dvd' hpos).mp hmp_1.symm
    have hp_gcd : p ∣ Nat.gcd (modPow20 a k q - 1) q := Nat.dvd_gcd hp_sub hp_dvd
    rw [hgcd] at hp_gcd
    exact hp_prime.not_dvd_one hp_gcd
  have hord_rk : orderOf u ∣ r * k := orderOf_dvd_of_pow_eq_one (by rwa [hrk])
  have hord_nk : ¬ orderOf u ∣ k := fun h => hu_k (orderOf_dvd_iff_pow_eq_one.mp h)
  have hr_dvd_ord : r ∣ orderOf u := by
    by_contra hnr
    have hcop : Nat.Coprime (orderOf u) r := (hr_prime.coprime_iff_not_dvd.mpr hnr).symm
    exact hord_nk (hcop.dvd_of_dvd_mul_left hord_rk)
  have hord_p1 : orderOf u ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.units_pow_card_sub_one_eq_one p u)
  have hr_p1 : r ∣ p - 1 := dvd_trans hr_dvd_ord hord_p1
  have hp_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp_prime.one_lt
  have hr_le : r ≤ p - 1 := Nat.le_of_dvd hp_pos hr_p1
  omega

inductive QTree where
  | leaf : Nat → Nat → Nat → QTree
  | node : QTree → QTree → QTree

def treeOk : QTree → Bool
  | QTree.leaf q r a => checkPock q r a
  | QTree.node l r => treeOk l && treeOk r

def getQ : QTree → Nat → Nat
  | QTree.leaf q _ _, _ => q
  | QTree.node l r, idx =>
    if Nat.mod idx 2 == 0 then getQ l (idx / 2) else getQ r (idx / 2)

theorem getQ_prime (t : QTree) (h : treeOk t = true) (idx : Nat) :
    Nat.Prime (getQ t idx) ∧ Nat.mod (getQ t idx) 2 = 1 := by
  induction t generalizing idx with
  | leaf q r a => exact checkPock_sound h
  | node l r ihl ihr =>
    simp only [treeOk, Bool.and_eq_true] at h
    dsimp only [getQ]
    split_ifs
    · exact ihl h.1 (idx / 2)
    · exact ihr h.2 (idx / 2)

def qt0 : QTree := QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16603 2767 2)) (QTree.node (QTree.leaf 16649 2081 2) (QTree.leaf 16691 1669 2))) (QTree.node (QTree.node (QTree.leaf 16747 2791 2) (QTree.leaf 16889 2111 2)) (QTree.node (QTree.leaf 16931 1693 2) (QTree.leaf 17387 8693 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 17419 2903 2) (QTree.leaf 17483 8741 2)) (QTree.node (QTree.leaf 17939 8969 2) (QTree.leaf 18311 1831 2))) (QTree.node (QTree.node (QTree.leaf 18917 4729 2) (QTree.leaf 18919 1051 2)) (QTree.node (QTree.leaf 19079 9539 2) (QTree.leaf 19577 2447 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 19727 1409 2) (QTree.leaf 19973 4993 2)) (QTree.node (QTree.leaf 20183 10091 2) (QTree.leaf 20261 1013 2))) (QTree.node (QTree.node (QTree.leaf 20947 3491 2) (QTree.leaf 21067 3511 2)) (QTree.node (QTree.leaf 21283 3547 2) (QTree.leaf 21613 1801 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 22637 5659 2) (QTree.leaf 22691 2269 2)) (QTree.node (QTree.leaf 22871 2287 2) (QTree.leaf 22943 11471 2))) (QTree.node (QTree.node (QTree.leaf 23339 1667 2) (QTree.leaf 23627 11813 2)) (QTree.node (QTree.leaf 23813 5953 2) (QTree.leaf 23917 1993 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 24203 12101 2) (QTree.leaf 24793 1033 2)) (QTree.node (QTree.leaf 24917 6229 2) (QTree.leaf 24953 3119 2))) (QTree.node (QTree.node (QTree.leaf 25933 2161 2) (QTree.leaf 26171 2617 2)) (QTree.node (QTree.leaf 26309 6577 2) (QTree.leaf 26687 1213 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 26699 1907 2) (QTree.leaf 26717 6679 2)) (QTree.node (QTree.leaf 26891 2689 2) (QTree.leaf 26959 4493 2))) (QTree.node (QTree.node (QTree.leaf 27191 2719 2) (QTree.leaf 27767 13883 2)) (QTree.node (QTree.leaf 27953 1747 2) (QTree.leaf 28789 2399 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 28807 4801 2) (QTree.leaf 28871 2887 2)) (QTree.node (QTree.leaf 28933 2411 2) (QTree.leaf 29179 1621 2))) (QTree.node (QTree.node (QTree.leaf 29741 1487 2) (QTree.leaf 30271 1009 2)) (QTree.node (QTree.leaf 30931 1031 2) (QTree.leaf 30937 1289 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 30949 2579 2) (QTree.leaf 31643 1217 2)) (QTree.node (QTree.leaf 31957 2663 2) (QTree.leaf 32183 16091 2))) (QTree.node (QTree.node (QTree.leaf 32327 2309 2) (QTree.leaf 32933 8233 2)) (QTree.node (QTree.leaf 33911 3391 2) (QTree.leaf 33941 1697 2))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 34739 1579 2) (QTree.leaf 34757 8689 2)) (QTree.node (QTree.leaf 34949 8737 2) (QTree.leaf 34963 5827 2))) (QTree.node (QTree.node (QTree.leaf 35977 1499 2) (QTree.leaf 36013 3001 2)) (QTree.node (QTree.leaf 36319 6053 2) (QTree.leaf 36787 6131 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 36871 1229 2) (QTree.leaf 36931 1231 2)) (QTree.node (QTree.leaf 37529 4691 2) (QTree.leaf 37897 1579 2))) (QTree.node (QTree.node (QTree.leaf 37957 3163 2) (QTree.leaf 38653 3221 2)) (QTree.node (QTree.leaf 38671 1289 2) (QTree.leaf 39133 1087 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 39727 2207 2) (QTree.leaf 40031 4003 2)) (QTree.node (QTree.leaf 40289 1259 2) (QTree.leaf 40429 1123 2))) (QTree.node (QTree.node (QTree.leaf 40519 2251 2) (QTree.leaf 40693 3391 2)) (QTree.node (QTree.leaf 40709 10177 2) (QTree.leaf 40841 1021 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 40847 1571 2) (QTree.leaf 41189 1471 2)) (QTree.node (QTree.leaf 41399 2957 2) (QTree.leaf 41443 6907 2))) (QTree.node (QTree.node (QTree.leaf 41597 10399 2) (QTree.leaf 42923 1951 2)) (QTree.node (QTree.leaf 42937 1789 2) (QTree.leaf 43591 1453 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 43613 10903 2) (QTree.leaf 43669 1213 2)) (QTree.node (QTree.leaf 44809 1867 2) (QTree.leaf 44879 1181 2))) (QTree.node (QTree.node (QTree.leaf 44953 1873 2) (QTree.leaf 45533 11383 2)) (QTree.node (QTree.leaf 45869 11467 2) (QTree.leaf 45959 2089 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 45971 4597 2) (QTree.leaf 46477 1291 2)) (QTree.node (QTree.leaf 47407 7901 2) (QTree.leaf 47623 7937 2))) (QTree.node (QTree.node (QTree.leaf 47699 3407 2) (QTree.leaf 47939 2179 2)) (QTree.node (QTree.leaf 48073 2003 2) (QTree.leaf 48883 8147 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 49117 4093 2) (QTree.leaf 49891 1663 2)) (QTree.node (QTree.leaf 49937 3121 2) (QTree.leaf 50093 1789 2))) (QTree.node (QTree.node (QTree.leaf 50591 5059 2) (QTree.leaf 50683 8447 2)) (QTree.node (QTree.leaf 50893 4241 2) (QTree.leaf 50957 12739 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 51427 2857 2) (QTree.leaf 51551 1031 2)) (QTree.node (QTree.leaf 51869 12967 2) (QTree.leaf 51971 5197 2))) (QTree.node (QTree.node (QTree.leaf 52253 13063 2) (QTree.leaf 52879 1259 2)) (QTree.node (QTree.leaf 53813 1223 2) (QTree.leaf 53887 1283 2)))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 54139 1289 2) (QTree.leaf 54311 5431 2)) (QTree.node (QTree.leaf 54409 2267 2) (QTree.leaf 54581 2729 2))) (QTree.node (QTree.node (QTree.leaf 54629 1951 2) (QTree.leaf 54907 9151 2)) (QTree.node (QTree.leaf 55799 1213 2) (QTree.leaf 55817 6977 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 56921 1423 2) (QTree.leaf 57667 1373 2)) (QTree.node (QTree.leaf 57859 9643 2) (QTree.leaf 57881 1447 2))) (QTree.node (QTree.node (QTree.leaf 57917 14479 2) (QTree.leaf 58453 4871 2)) (QTree.node (QTree.leaf 58573 1627 2) (QTree.leaf 59051 1181 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 59141 2957 2) (QTree.leaf 59399 1747 2)) (QTree.node (QTree.leaf 59407 9901 2) (QTree.leaf 59539 9923 2))) (QTree.node (QTree.node (QTree.leaf 59791 1993 2) (QTree.leaf 60091 2003 2)) (QTree.node (QTree.leaf 60659 2333 2) (QTree.leaf 60937 2539 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 60943 1451 2) (QTree.leaf 61631 6163 2)) (QTree.node (QTree.leaf 61819 10303 2) (QTree.leaf 61837 5153 2))) (QTree.node (QTree.node (QTree.leaf 61961 1549 2) (QTree.leaf 62233 2593 2)) (QTree.node (QTree.leaf 62897 3931 2) (QTree.leaf 62971 2099 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 63149 15787 2) (QTree.leaf 63409 1321 2)) (QTree.node (QTree.leaf 63913 2663 2) (QTree.leaf 64451 1289 2))) (QTree.node (QTree.node (QTree.leaf 64811 6481 2) (QTree.leaf 64919 4637 2)) (QTree.node (QTree.leaf 64937 8117 2) (QTree.leaf 64969 2707 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 65839 10973 2) (QTree.leaf 65957 1499 2)) (QTree.node (QTree.leaf 67429 1873 2) (QTree.leaf 67807 3767 2))) (QTree.node (QTree.node (QTree.leaf 67927 11321 2) (QTree.leaf 67931 6793 2)) (QTree.node (QTree.leaf 67967 1999 2) (QTree.leaf 68489 1223 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 68897 2153 2) (QTree.leaf 69457 1447 2)) (QTree.node (QTree.leaf 70843 11807 2) (QTree.leaf 70879 11813 2))) (QTree.node (QTree.node (QTree.leaf 71333 1049 2) (QTree.leaf 71647 11941 2)) (QTree.node (QTree.leaf 71993 8999 2) (QTree.leaf 72551 1451 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 72859 12143 2) (QTree.leaf 72949 6079 2)) (QTree.node (QTree.leaf 72973 2027 2) (QTree.leaf 73277 2617 2))) (QTree.node (QTree.node (QTree.leaf 73771 2459 2) (QTree.leaf 73783 4099 2)) (QTree.node (QTree.leaf 73907 5279 2) (QTree.leaf 74323 4129 2))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 74411 1063 2) (QTree.leaf 74609 4663 2)) (QTree.node (QTree.leaf 74771 7477 2) (QTree.leaf 74843 1627 2))) (QTree.node (QTree.node (QTree.leaf 75353 9419 2) (QTree.leaf 75869 1459 2)) (QTree.node (QTree.leaf 75913 3163 2) (QTree.leaf 75967 1151 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 76123 4229 2) (QTree.leaf 76493 1471 2)) (QTree.node (QTree.leaf 76717 2131 2) (QTree.leaf 76991 7699 2))) (QTree.node (QTree.node (QTree.leaf 77509 2153 2) (QTree.leaf 77731 2591 2)) (QTree.node (QTree.leaf 77893 6491 2) (QTree.leaf 78341 3917 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 78787 1459 2) (QTree.leaf 78857 9857 2)) (QTree.node (QTree.leaf 78941 3947 2) (QTree.leaf 80233 3343 2))) (QTree.node (QTree.node (QTree.leaf 80309 1181 2) (QTree.leaf 80651 1613 2)) (QTree.node (QTree.leaf 80681 2017 2) (QTree.leaf 80953 3373 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 80963 5783 2) (QTree.leaf 81157 6763 2)) (QTree.node (QTree.leaf 81799 13633 2) (QTree.leaf 81931 2731 2))) (QTree.node (QTree.node (QTree.leaf 82183 13697 2) (QTree.leaf 82883 1429 2)) (QTree.node (QTree.leaf 83117 1889 2) (QTree.leaf 83389 6949 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 83737 1163 2) (QTree.leaf 83891 8389 2)) (QTree.node (QTree.leaf 84221 4211 2) (QTree.leaf 84659 6047 2))) (QTree.node (QTree.node (QTree.leaf 84919 14153 2) (QTree.leaf 85711 2857 2)) (QTree.node (QTree.leaf 85831 2861 2) (QTree.leaf 85909 7159 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 85991 8599 2) (QTree.leaf 86249 10781 2)) (QTree.node (QTree.leaf 86939 2557 2) (QTree.leaf 86969 1553 2))) (QTree.node (QTree.node (QTree.leaf 87427 1619 2) (QTree.leaf 87541 1459 2)) (QTree.node (QTree.leaf 87739 2089 2) (QTree.leaf 87833 10979 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 87977 1571 2) (QTree.leaf 88117 1049 2)) (QTree.node (QTree.leaf 88337 5521 2) (QTree.leaf 88729 3697 2))) (QTree.node (QTree.node (QTree.leaf 89561 2239 2) (QTree.leaf 89963 1451 2)) (QTree.node (QTree.leaf 90353 5647 2) (QTree.leaf 90379 5021 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 90911 9091 2) (QTree.leaf 90977 2843 2)) (QTree.node (QTree.leaf 91253 3259 2) (QTree.leaf 91331 9133 2))) (QTree.node (QTree.node (QTree.leaf 91367 4153 2) (QTree.leaf 91673 1637 2)) (QTree.node (QTree.leaf 92153 11519 2) (QTree.leaf 93911 9391 2))))))))
theorem qt_ok_0 : treeOk qt0 = true := by decide
def qt1 : QTree := QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 93949 7829 2) (QTree.leaf 94819 15803 2)) (QTree.node (QTree.leaf 94837 1129 2) (QTree.leaf 95009 2969 2))) (QTree.node (QTree.node (QTree.leaf 95071 3169 2) (QTree.leaf 95737 3989 2)) (QTree.node (QTree.leaf 95819 2083 2) (QTree.leaf 95917 7993 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 96377 1721 2) (QTree.leaf 96737 3023 2)) (QTree.node (QTree.leaf 96847 16141 2) (QTree.leaf 96857 12107 2))) (QTree.node (QTree.node (QTree.leaf 96953 12119 2) (QTree.leaf 97871 9787 2)) (QTree.node (QTree.leaf 97879 1483 2) (QTree.leaf 97973 3499 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 98773 8231 2) (QTree.leaf 99347 3821 2)) (QTree.node (QTree.leaf 99497 12437 2) (QTree.leaf 99923 1063 2))) (QTree.node (QTree.node (QTree.leaf 99929 12491 2) (QTree.leaf 100391 10039 2)) (QTree.node (QTree.leaf 100403 2953 2) (QTree.leaf 100517 1933 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 100931 10093 2) (QTree.leaf 101771 10177 2)) (QTree.node (QTree.leaf 101833 4243 2) (QTree.leaf 102229 1217 2))) (QTree.node (QTree.node (QTree.leaf 102499 1553 2) (QTree.leaf 102587 4663 2)) (QTree.node (QTree.leaf 102769 2141 2) (QTree.leaf 103049 1171 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 103217 6451 2) (QTree.leaf 103423 1567 2)) (QTree.node (QTree.leaf 103687 1571 2) (QTree.leaf 103811 1483 2))) (QTree.node (QTree.node (QTree.leaf 104383 1933 2) (QTree.leaf 104459 1801 2)) (QTree.node (QTree.leaf 104527 5807 2) (QTree.leaf 104693 3739 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 104971 3499 2) (QTree.leaf 105319 5851 2)) (QTree.node (QTree.leaf 105499 5861 2) (QTree.leaf 106433 1663 2))) (QTree.node (QTree.node (QTree.leaf 106703 1721 2) (QTree.leaf 106871 10687 2)) (QTree.node (QTree.leaf 106957 2971 2) (QTree.leaf 107171 1531 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 107507 1097 2) (QTree.leaf 107719 1381 2)) (QTree.node (QTree.leaf 108287 1867 2) (QTree.leaf 108893 3889 2))) (QTree.node (QTree.node (QTree.leaf 109111 3637 2) (QTree.leaf 109661 5483 2)) (QTree.node (QTree.leaf 109819 6101 2) (QTree.leaf 109937 6871 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 109961 2749 2) (QTree.leaf 110359 6131 2)) (QTree.node (QTree.leaf 110731 3691 2) (QTree.leaf 110807 3259 2))) (QTree.node (QTree.node (QTree.leaf 110863 2053 2) (QTree.leaf 111487 1093 2)) (QTree.node (QTree.leaf 111791 1597 2) (QTree.leaf 112261 1871 2))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 112807 2089 2) (QTree.leaf 113809 2371 2)) (QTree.node (QTree.leaf 114013 3167 2) (QTree.leaf 114967 2129 2))) (QTree.node (QTree.node (QTree.leaf 115153 2399 2) (QTree.leaf 115849 1609 2)) (QTree.node (QTree.leaf 115931 11593 2) (QTree.leaf 116923 1499 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 117571 3919 2) (QTree.leaf 117617 7351 2)) (QTree.node (QTree.leaf 117643 2801 2) (QTree.leaf 117851 2357 2))) (QTree.node (QTree.node (QTree.leaf 117989 2269 2) (QTree.leaf 118399 2819 2)) (QTree.node (QTree.leaf 118927 6607 2) (QTree.leaf 119677 9973 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 119689 4987 2) (QTree.leaf 119737 1663 2)) (QTree.node (QTree.leaf 119869 1427 2) (QTree.leaf 120851 2417 2))) (QTree.node (QTree.node (QTree.leaf 121493 4339 2) (QTree.leaf 121763 2647 2)) (QTree.node (QTree.leaf 121867 1069 2) (QTree.leaf 121937 7621 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 121997 4357 2) (QTree.leaf 122653 3407 2)) (QTree.node (QTree.leaf 122869 3413 2) (QTree.leaf 122887 6827 2))) (QTree.node (QTree.node (QTree.leaf 122963 8783 2) (QTree.leaf 123419 2683 2)) (QTree.node (QTree.leaf 123427 6857 2) (QTree.leaf 124513 1297 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 124799 2713 2) (QTree.leaf 124897 1301 2)) (QTree.node (QTree.leaf 124909 1487 2) (QTree.leaf 125597 1847 2))) (QTree.node (QTree.node (QTree.leaf 125753 1429 2) (QTree.leaf 125933 1657 2)) (QTree.node (QTree.leaf 126307 2339 2) (QTree.leaf 126613 3517 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 127189 3533 2) (QTree.leaf 127321 1061 2)) (QTree.node (QTree.leaf 127733 2903 2) (QTree.leaf 127877 4567 2))) (QTree.node (QTree.node (QTree.leaf 127931 1163 2) (QTree.leaf 128939 2803 2)) (QTree.node (QTree.leaf 128951 2579 2) (QTree.leaf 128971 1433 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 129119 5869 2) (QTree.leaf 129347 9239 2)) (QTree.node (QTree.leaf 129737 16217 2) (QTree.leaf 129853 3607 2))) (QTree.node (QTree.node (QTree.leaf 129937 2707 2) (QTree.leaf 130547 5021 2)) (QTree.node (QTree.leaf 130657 1361 2) (QTree.leaf 130693 10891 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 131381 6569 2) (QTree.leaf 131519 3461 2)) (QTree.node (QTree.leaf 131969 1031 2) (QTree.leaf 132911 13291 2))) (QTree.node (QTree.node (QTree.leaf 132949 1231 2) (QTree.leaf 133543 2473 2)) (QTree.node (QTree.leaf 133559 1553 2) (QTree.leaf 133657 5569 2)))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 133811 13381 2) (QTree.leaf 134513 1201 2)) (QTree.node (QTree.leaf 135799 1741 2) (QTree.leaf 135929 1307 2))) (QTree.node (QTree.node (QTree.leaf 136237 11353 2) (QTree.leaf 136547 1019 2)) (QTree.node (QTree.leaf 136859 1669 2) (QTree.leaf 136963 1087 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 137791 1531 2) (QTree.leaf 138079 2557 2)) (QTree.node (QTree.leaf 138661 2311 2) (QTree.leaf 138899 1877 2))) (QTree.node (QTree.node (QTree.leaf 138923 9923 2) (QTree.leaf 139367 4099 2)) (QTree.node (QTree.leaf 139387 1787 2) (QTree.leaf 139703 3037 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 139901 1399 2) (QTree.leaf 139943 6361 2)) (QTree.node (QTree.leaf 140191 4673 2) (QTree.leaf 140663 1327 2))) (QTree.node (QTree.node (QTree.leaf 140939 10067 2) (QTree.leaf 141499 1123 2)) (QTree.node (QTree.leaf 141851 2837 2) (QTree.leaf 141853 11821 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 141937 2957 2) (QTree.leaf 142327 7907 2)) (QTree.node (QTree.leaf 142733 2099 2) (QTree.leaf 142811 14281 2))) (QTree.node (QTree.node (QTree.leaf 143197 11933 2) (QTree.leaf 143329 1493 2)) (QTree.node (QTree.leaf 143333 5119 2) (QTree.leaf 143719 1409 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 143953 2999 2) (QTree.leaf 144037 4001 2)) (QTree.node (QTree.leaf 144071 14407 2) (QTree.leaf 144719 10337 2))) (QTree.node (QTree.node (QTree.leaf 144941 7247 2) (QTree.leaf 145259 1231 2)) (QTree.node (QTree.leaf 145547 1193 2) (QTree.leaf 145753 6073 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 145969 3041 2) (QTree.leaf 146977 1531 2)) (QTree.node (QTree.leaf 147671 14767 2) (QTree.leaf 148207 1453 2))) (QTree.node (QTree.node (QTree.leaf 148723 3541 2) (QTree.leaf 148873 6203 2)) (QTree.node (QTree.leaf 148957 12413 2) (QTree.leaf 149021 7451 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 149033 1433 2) (QTree.leaf 149333 1009 2)) (QTree.node (QTree.leaf 149893 12491 2) (QTree.leaf 149971 4999 2))) (QTree.node (QTree.node (QTree.leaf 150413 1213 2) (QTree.leaf 150497 4703 2)) (QTree.node (QTree.leaf 150611 15061 2) (QTree.leaf 151847 3301 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 152287 1493 2) (QTree.leaf 152423 4483 2)) (QTree.node (QTree.leaf 152729 1123 2) (QTree.leaf 152941 2549 2))) (QTree.node (QTree.node (QTree.leaf 153073 1063 2) (QTree.leaf 153343 1217 2)) (QTree.node (QTree.leaf 153949 12829 2) (QTree.leaf 154153 2141 2))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 154267 3673 2) (QTree.leaf 154669 12889 2)) (QTree.node (QTree.leaf 155773 4327 2) (QTree.leaf 155921 1949 2))) (QTree.node (QTree.node (QTree.leaf 156109 13009 2) (QTree.leaf 156887 1669 2)) (QTree.node (QTree.leaf 156943 8719 2) (QTree.leaf 156971 1427 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 157771 1753 2) (QTree.leaf 157793 4931 2)) (QTree.node (QTree.leaf 157823 11273 2) (QTree.leaf 157907 11279 2))) (QTree.node (QTree.node (QTree.leaf 158141 7907 2) (QTree.leaf 158771 15877 2)) (QTree.node (QTree.leaf 158959 8831 2) (QTree.leaf 159287 1091 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 159463 2953 2) (QTree.leaf 159869 2351 2)) (QTree.node (QTree.leaf 160781 8039 2) (QTree.leaf 160933 13411 2))) (QTree.node (QTree.node (QTree.leaf 161221 2687 2) (QTree.leaf 161341 2689 2)) (QTree.node (QTree.leaf 161807 4759 2) (QTree.leaf 161831 16183 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 161879 2791 2) (QTree.leaf 162529 1693 2)) (QTree.node (QTree.leaf 162829 4523 2) (QTree.leaf 162907 1429 2))) (QTree.node (QTree.node (QTree.leaf 163199 11657 2) (QTree.leaf 163883 1223 2)) (QTree.node (QTree.leaf 163927 1301 2) (QTree.leaf 164231 1493 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 164683 1307 2) (QTree.leaf 165211 5507 2)) (QTree.node (QTree.leaf 165749 3767 2) (QTree.leaf 165811 5527 2))) (QTree.node (QTree.node (QTree.leaf 165931 5531 2) (QTree.leaf 166219 2131 2)) (QTree.node (QTree.leaf 166301 1663 2) (QTree.leaf 166393 2311 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 167047 2531 2) (QTree.leaf 167339 2699 2)) (QTree.node (QTree.leaf 167663 7621 2) (QTree.leaf 167917 1999 2))) (QTree.node (QTree.node (QTree.leaf 168451 1123 2) (QTree.leaf 168719 7669 2)) (QTree.node (QTree.leaf 168761 4219 2) (QTree.leaf 168937 7039 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 169531 5651 2) (QTree.leaf 169837 14153 2)) (QTree.node (QTree.leaf 169943 2741 2) (QTree.leaf 170197 1091 2))) (QTree.node (QTree.node (QTree.leaf 170843 12203 2) (QTree.leaf 171637 14303 2)) (QTree.node (QTree.leaf 171713 2683 2) (QTree.leaf 171881 4297 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 171889 3581 2) (QTree.leaf 172619 5077 2)) (QTree.node (QTree.leaf 172787 4547 2) (QTree.leaf 172877 3929 2))) (QTree.node (QTree.node (QTree.leaf 173683 9649 2) (QTree.leaf 173909 6211 2)) (QTree.node (QTree.leaf 174281 4357 2) (QTree.leaf 174367 3229 2))))))))
theorem qt_ok_1 : treeOk qt1 = true := by decide
def qt2 : QTree := QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 174613 14551 2) (QTree.leaf 174673 1213 2)) (QTree.node (QTree.leaf 174773 3361 2) (QTree.leaf 174821 8741 2))) (QTree.node (QTree.node (QTree.leaf 174959 12497 2) (QTree.leaf 175499 1867 2)) (QTree.node (QTree.leaf 175837 14653 2) (QTree.leaf 176677 14723 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 176741 8837 2) (QTree.leaf 176977 1229 2)) (QTree.node (QTree.leaf 177691 5923 2) (QTree.leaf 177917 2341 2))) (QTree.node (QTree.node (QTree.leaf 177967 9887 2) (QTree.leaf 178559 1223 2)) (QTree.node (QTree.leaf 178897 3727 2) (QTree.leaf 178951 1193 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 179233 1867 2) (QTree.leaf 179441 2243 2)) (QTree.node (QTree.leaf 179603 1009 2) (QTree.leaf 179689 7487 2))) (QTree.node (QTree.node (QTree.leaf 179939 8179 2) (QTree.leaf 179957 6427 2)) (QTree.node (QTree.leaf 180773 1051 2) (QTree.leaf 180907 2741 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 181361 2267 2) (QTree.leaf 181763 12983 2)) (QTree.node (QTree.leaf 182059 1597 2) (QTree.leaf 182233 2531 2))) (QTree.node (QTree.node (QTree.leaf 182389 15199 2) (QTree.leaf 182687 13049 2)) (QTree.node (QTree.leaf 182893 15241 2) (QTree.leaf 183661 3061 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 183707 2963 2) (QTree.leaf 183949 15329 2)) (QTree.node (QTree.leaf 184721 2309 2) (QTree.leaf 184957 15413 2))) (QTree.node (QTree.node (QTree.leaf 184967 4021 2) (QTree.leaf 185063 5443 2)) (QTree.node (QTree.leaf 185747 8443 2) (QTree.leaf 185897 1223 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 186041 4651 2) (QTree.leaf 186343 2389 2)) (QTree.node (QTree.leaf 186679 3457 2) (QTree.leaf 186859 1483 2))) (QTree.node (QTree.node (QTree.leaf 187711 6257 2) (QTree.leaf 187907 1999 2)) (QTree.node (QTree.leaf 187909 2237 2) (QTree.leaf 188473 7853 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 188707 4493 2) (QTree.leaf 188891 1453 2)) (QTree.node (QTree.leaf 188939 5557 2) (QTree.leaf 189593 1823 2))) (QTree.node (QTree.node (QTree.leaf 189851 3797 2) (QTree.leaf 190331 2719 2)) (QTree.node (QTree.leaf 190669 15889 2) (QTree.leaf 190769 11923 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 190909 5303 2) (QTree.leaf 191563 4561 2)) (QTree.node (QTree.leaf 191833 7993 2) (QTree.leaf 192383 2237 2))) (QTree.node (QTree.node (QTree.leaf 192461 9623 2) (QTree.leaf 192811 6427 2)) (QTree.node (QTree.leaf 192949 2297 2) (QTree.leaf 193073 1097 2))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 193093 16091 2) (QTree.leaf 193247 4201 2)) (QTree.node (QTree.leaf 193379 3119 2) (QTree.leaf 193741 3229 2))) (QTree.node (QTree.node (QTree.leaf 193957 2309 2) (QTree.leaf 194203 10789 2)) (QTree.node (QTree.leaf 194521 1621 2) (QTree.leaf 194827 1709 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 195127 1913 2) (QTree.leaf 195259 4649 2)) (QTree.node (QTree.leaf 195599 7523 2) (QTree.leaf 195761 2447 2))) (QTree.node (QTree.node (QTree.leaf 195791 2797 2) (QTree.leaf 196033 1021 2)) (QTree.node (QTree.leaf 196661 9833 2) (QTree.leaf 196853 1697 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 197033 2239 2) (QTree.leaf 197689 8237 2)) (QTree.node (QTree.leaf 197921 1237 2) (QTree.leaf 198281 4957 2))) (QTree.node (QTree.node (QTree.leaf 198337 1033 2) (QTree.leaf 198673 4139 2)) (QTree.node (QTree.leaf 198761 4969 2) (QTree.leaf 198959 3209 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 198977 3109 2) (QTree.leaf 199403 14243 2)) (QTree.node (QTree.leaf 199853 2939 2) (QTree.leaf 199967 7691 2))) (QTree.node (QTree.node (QTree.leaf 200579 14327 2) (QTree.leaf 200771 1181 2)) (QTree.node (QTree.leaf 200867 1499 2) (QTree.leaf 200927 9133 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 201037 1523 2) (QTree.leaf 201337 8389 2)) (QTree.node (QTree.leaf 201673 2801 2) (QTree.leaf 201947 2729 2))) (QTree.node (QTree.node (QTree.leaf 201953 6311 2) (QTree.leaf 202099 2591 2)) (QTree.node (QTree.leaf 202529 6329 2) (QTree.leaf 202717 1877 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 202933 1879 2) (QTree.leaf 203221 1129 2)) (QTree.node (QTree.leaf 204067 3779 2) (QTree.leaf 204749 3011 2))) (QTree.node (QTree.node (QTree.leaf 204913 1423 2) (QTree.leaf 205913 3677 2)) (QTree.node (QTree.leaf 205951 1373 2) (QTree.leaf 206237 1097 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 206651 4133 2) (QTree.leaf 206807 1951 2)) (QTree.node (QTree.leaf 206951 4139 2) (QTree.leaf 206953 8623 2))) (QTree.node (QTree.node (QTree.leaf 207763 1117 2) (QTree.leaf 207971 2971 2)) (QTree.node (QTree.leaf 208141 3469 2) (QTree.leaf 208493 1109 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 208529 13033 2) (QTree.leaf 209269 5813 2)) (QTree.node (QTree.leaf 209743 2689 2) (QTree.leaf 209801 1049 2))) (QTree.node (QTree.node (QTree.leaf 209929 8747 2) (QTree.leaf 209939 2837 2)) (QTree.node (QTree.leaf 210403 11689 2) (QTree.leaf 210967 5023 2)))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 211039 2069 2) (QTree.leaf 211949 4817 2)) (QTree.node (QTree.leaf 212917 1613 2) (QTree.leaf 212923 3943 2))) (QTree.node (QTree.node (QTree.leaf 212969 3803 2) (QTree.leaf 213217 2221 2)) (QTree.node (QTree.leaf 213649 4451 2) (QTree.leaf 213947 4651 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 213953 3343 2) (QTree.leaf 214003 1321 2)) (QTree.node (QTree.leaf 214391 1949 2) (QTree.leaf 214771 7159 2))) (QTree.node (QTree.node (QTree.leaf 214943 1181 2) (QTree.leaf 215573 7699 2)) (QTree.node (QTree.leaf 215893 1999 2) (QTree.leaf 215927 1009 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 216703 4013 2) (QTree.leaf 216781 3613 2)) (QTree.node (QTree.leaf 216851 4337 2) (QTree.leaf 216947 1619 2))) (QTree.node (QTree.node (QTree.leaf 217027 4019 2) (QTree.leaf 217253 7759 2)) (QTree.node (QTree.leaf 217619 2053 2) (QTree.leaf 217661 10883 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 217901 2179 2) (QTree.leaf 217909 6053 2)) (QTree.node (QTree.leaf 218117 1759 2) (QTree.leaf 218819 2957 2))) (QTree.node (QTree.node (QTree.leaf 219959 1549 2) (QTree.leaf 220841 5521 2)) (QTree.node (QTree.leaf 220939 1601 2) (QTree.leaf 221827 3361 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 221831 3169 2) (QTree.leaf 222161 2777 2)) (QTree.node (QTree.leaf 222323 1249 2) (QTree.leaf 222787 12377 2))) (QTree.node (QTree.node (QTree.leaf 222947 5867 2) (QTree.leaf 222991 7433 2)) (QTree.node (QTree.leaf 223423 1619 2) (QTree.leaf 223679 1229 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 223829 5087 2) (QTree.leaf 223903 1777 2)) (QTree.node (QTree.leaf 223999 1009 2) (QTree.leaf 225241 1877 2))) (QTree.node (QTree.node (QTree.leaf 225613 2089 2) (QTree.leaf 225989 1153 2)) (QTree.node (QTree.leaf 226169 1663 2) (QTree.leaf 226937 1493 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 227303 3919 2) (QTree.leaf 227399 1697 2)) (QTree.node (QTree.leaf 227629 6323 2) (QTree.leaf 228869 1973 2))) (QTree.node (QTree.node (QTree.leaf 228923 6733 2) (QTree.leaf 229777 4787 2)) (QTree.node (QTree.leaf 229799 1291 2) (QTree.leaf 229813 1741 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 230149 2131 2) (QTree.leaf 230647 2957 2)) (QTree.node (QTree.leaf 230849 3607 2) (QTree.leaf 230891 2099 2))) (QTree.node (QTree.node (QTree.leaf 231533 8269 2) (QTree.leaf 231923 1901 2)) (QTree.node (QTree.leaf 232381 1291 2) (QTree.leaf 232853 2531 2))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 233407 12967 2) (QTree.leaf 233861 1063 2)) (QTree.node (QTree.leaf 233923 2999 2) (QTree.leaf 233993 2659 2))) (QTree.node (QTree.node (QTree.leaf 234287 9011 2) (QTree.leaf 234457 9769 2)) (QTree.node (QTree.leaf 234673 4889 2) (QTree.leaf 234893 8389 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 235069 1031 2) (QTree.leaf 235231 7841 2)) (QTree.node (QTree.leaf 235241 5881 2) (QTree.leaf 235349 3461 2))) (QTree.node (QTree.node (QTree.leaf 235513 3271 2) (QTree.leaf 235793 14737 2)) (QTree.node (QTree.leaf 236893 1039 2) (QTree.leaf 237137 14821 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 237563 9137 2) (QTree.leaf 237683 5167 2)) (QTree.node (QTree.leaf 237767 6257 2) (QTree.leaf 237967 2333 2))) (QTree.node (QTree.node (QTree.leaf 238223 6269 2) (QTree.leaf 238781 11939 2)) (QTree.node (QTree.leaf 238939 5689 2) (QTree.leaf 239423 2029 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 239641 1997 2) (QTree.leaf 239671 2663 2)) (QTree.node (QTree.leaf 239737 1427 2) (QTree.leaf 239849 4283 2))) (QTree.node (QTree.node (QTree.leaf 240049 1667 2) (QTree.leaf 240169 10007 2)) (QTree.node (QTree.leaf 240883 2113 2) (QTree.leaf 240943 3089 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 241951 1613 2) (QTree.leaf 242483 3911 2)) (QTree.node (QTree.leaf 242863 2381 2) (QTree.leaf 242927 5281 2))) (QTree.node (QTree.node (QTree.leaf 243401 1217 2) (QTree.leaf 243701 2437 2)) (QTree.node (QTree.leaf 243851 4877 2) (QTree.leaf 244303 2143 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 244667 1723 2) (QTree.leaf 244841 6121 2)) (QTree.node (QTree.leaf 244859 5323 2) (QTree.leaf 244877 2111 2))) (QTree.node (QTree.node (QTree.leaf 244889 4373 2) (QTree.leaf 245629 6823 2)) (QTree.node (QTree.leaf 245963 5347 2) (QTree.leaf 246439 13691 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 246557 1163 2) (QTree.leaf 246941 12347 2)) (QTree.node (QTree.leaf 247739 1277 2) (QTree.leaf 247873 1291 2))) (QTree.node (QTree.node (QTree.leaf 248299 1427 2) (QTree.leaf 248723 5407 2)) (QTree.node (QTree.leaf 248797 6911 2) (QTree.leaf 248893 2963 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 249199 1013 2) (QTree.leaf 249659 2903 2)) (QTree.node (QTree.leaf 249947 2659 2) (QTree.leaf 249967 1543 2))) (QTree.node (QTree.node (QTree.leaf 251611 8387 2) (QTree.leaf 251761 1049 2)) (QTree.node (QTree.leaf 251947 13997 2) (QTree.leaf 252037 7001 2))))))))
theorem qt_ok_2 : treeOk qt2 = true := by decide
def qt3 : QTree := QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 252319 3823 2) (QTree.leaf 252691 8423 2)) (QTree.node (QTree.leaf 252911 3613 2) (QTree.leaf 252937 1171 2))) (QTree.node (QTree.node (QTree.leaf 253387 2011 2) (QTree.leaf 253661 1153 2)) (QTree.node (QTree.leaf 253901 2539 2) (QTree.leaf 253907 1607 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 253909 2351 2) (QTree.leaf 254489 2447 2)) (QTree.node (QTree.leaf 254833 5309 2) (QTree.leaf 254959 3863 2))) (QTree.node (QTree.node (QTree.leaf 254993 15937 2) (QTree.leaf 255763 1093 2)) (QTree.node (QTree.leaf 255887 1319 2) (QTree.leaf 257249 8039 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 257947 3307 2) (QTree.leaf 257953 2687 2)) (QTree.node (QTree.leaf 258407 2749 2) (QTree.leaf 258871 8629 2))) (QTree.node (QTree.node (QTree.leaf 258977 8093 2) (QTree.leaf 259271 2357 2)) (QTree.node (QTree.leaf 259429 1663 2) (QTree.leaf 259867 14437 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 259937 8123 2) (QTree.leaf 259949 4999 2)) (QTree.node (QTree.leaf 260809 10867 2) (QTree.leaf 260857 3623 2))) (QTree.node (QTree.node (QTree.leaf 260861 13043 2) (QTree.leaf 260863 6211 2)) (QTree.node (QTree.leaf 260999 3527 2) (QTree.leaf 261823 3967 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 261887 3539 2) (QTree.leaf 262103 4519 2)) (QTree.node (QTree.leaf 262321 1093 2) (QTree.leaf 262733 3457 2))) (QTree.node (QTree.node (QTree.leaf 262781 1877 2) (QTree.leaf 262783 1123 2)) (QTree.node (QTree.leaf 262949 9391 2) (QTree.leaf 263821 4397 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 263869 1999 2) (QTree.leaf 264581 13229 2)) (QTree.node (QTree.leaf 264893 1409 2) (QTree.leaf 264899 6971 2))) (QTree.node (QTree.node (QTree.leaf 265079 12049 2) (QTree.leaf 265417 11059 2)) (QTree.node (QTree.leaf 265619 2251 2) (QTree.leaf 265831 8861 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 266029 3167 2) (QTree.leaf 266333 6053 2)) (QTree.node (QTree.leaf 266599 4937 2) (QTree.leaf 266671 2963 2))) (QTree.node (QTree.node (QTree.leaf 266797 7411 2) (QTree.leaf 267479 7867 2)) (QTree.node (QTree.leaf 267941 13397 2) (QTree.leaf 268049 1523 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 268643 12211 2) (QTree.leaf 268969 1601 2)) (QTree.node (QTree.leaf 269389 1069 2) (QTree.leaf 269431 1283 2))) (QTree.node (QTree.node (QTree.leaf 270371 1423 2) (QTree.leaf 270821 1231 2)) (QTree.node (QTree.leaf 270953 3079 2) (QTree.leaf 270961 1129 2))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 271553 4243 2) (QTree.leaf 271571 2089 2)) (QTree.node (QTree.leaf 271969 2833 2) (QTree.leaf 272179 15121 2))) (QTree.node (QTree.node (QTree.leaf 272231 3889 2) (QTree.leaf 273473 4273 2)) (QTree.node (QTree.leaf 273527 12433 2) (QTree.leaf 274709 9811 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 274957 2083 2) (QTree.leaf 275593 11483 2)) (QTree.node (QTree.leaf 275929 11497 2) (QTree.leaf 275939 10613 2))) (QTree.node (QTree.node (QTree.leaf 275963 4451 2) (QTree.leaf 276869 3643 2)) (QTree.node (QTree.leaf 276953 2663 2) (QTree.leaf 277157 6299 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 277273 3851 2) (QTree.leaf 277279 1249 2)) (QTree.node (QTree.leaf 277897 11579 2) (QTree.leaf 277903 15439 2))) (QTree.node (QTree.node (QTree.leaf 277961 6949 2) (QTree.leaf 278207 1231 2)) (QTree.node (QTree.leaf 278813 1621 2) (QTree.leaf 278843 1303 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 278909 1423 2) (QTree.leaf 278947 15497 2)) (QTree.node (QTree.leaf 279731 2543 2) (QTree.leaf 279919 15551 2))) (QTree.node (QTree.node (QTree.leaf 279967 1609 2) (QTree.leaf 280337 2503 2)) (QTree.node (QTree.leaf 280751 1123 2) (QTree.leaf 280921 2341 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 280927 15607 2) (QTree.leaf 281641 2347 2)) (QTree.node (QTree.leaf 281933 10069 2) (QTree.leaf 282281 7057 2))) (QTree.node (QTree.node (QTree.leaf 282677 4157 2) (QTree.leaf 282889 3929 2)) (QTree.node (QTree.leaf 283541 14177 2) (QTree.leaf 283637 3083 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 283949 10141 2) (QTree.leaf 284507 7487 2)) (QTree.node (QTree.leaf 284651 5693 2) (QTree.leaf 284743 5273 2))) (QTree.node (QTree.node (QTree.leaf 284803 6781 2) (QTree.leaf 284927 1307 2)) (QTree.node (QTree.leaf 284957 10177 2) (QTree.leaf 285031 3167 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 285289 11887 2) (QTree.leaf 285539 12979 2)) (QTree.node (QTree.leaf 286493 1069 2) (QTree.leaf 286619 1031 2))) (QTree.node (QTree.node (QTree.leaf 286831 3187 2) (QTree.leaf 286873 11953 2)) (QTree.node (QTree.leaf 287341 4789 2) (QTree.leaf 287867 4643 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 288023 2939 2) (QTree.leaf 288467 6271 2)) (QTree.node (QTree.leaf 288571 9619 2) (QTree.leaf 288731 2221 2))) (QTree.node (QTree.node (QTree.leaf 289243 16069 2) (QTree.leaf 289361 3617 2)) (QTree.node (QTree.leaf 289759 6899 2) (QTree.leaf 289847 6301 2)))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 289951 1933 2) (QTree.leaf 290527 1181 2)) (QTree.node (QTree.leaf 290557 1153 2) (QTree.leaf 290617 12109 2))) (QTree.node (QTree.node (QTree.leaf 290671 9689 2) (QTree.leaf 290861 14543 2)) (QTree.node (QTree.leaf 290999 1753 2) (QTree.leaf 291503 6337 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 292627 5419 2) (QTree.leaf 292849 6101 2)) (QTree.node (QTree.leaf 293659 2879 2) (QTree.leaf 293681 3671 2))) (QTree.node (QTree.node (QTree.leaf 293983 3769 2) (QTree.leaf 294157 8171 2)) (QTree.node (QTree.leaf 294347 11321 2) (QTree.leaf 294649 12277 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 294821 14741 2) (QTree.leaf 295879 4483 2)) (QTree.node (QTree.leaf 295943 2027 2) (QTree.leaf 295951 1973 2))) (QTree.node (QTree.node (QTree.leaf 296557 1901 2) (QTree.leaf 296753 1091 2)) (QTree.node (QTree.leaf 296929 1031 2) (QTree.leaf 296969 5303 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 297289 4129 2) (QTree.leaf 297809 2659 2)) (QTree.node (QTree.leaf 297811 1103 2) (QTree.leaf 297893 10639 2))) (QTree.node (QTree.node (QTree.leaf 298021 4967 2) (QTree.leaf 298709 1409 2)) (QTree.node (QTree.leaf 299903 1327 2) (QTree.leaf 299941 4999 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 300779 1489 2) (QTree.leaf 300931 1433 2)) (QTree.node (QTree.leaf 300977 1447 2) (QTree.leaf 301361 3767 2))) (QTree.node (QTree.node (QTree.leaf 301643 13711 2) (QTree.leaf 301657 12569 2)) (QTree.node (QTree.leaf 301831 10061 2) (QTree.leaf 302143 1361 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 302429 1543 2) (QTree.leaf 302921 7573 2)) (QTree.node (QTree.leaf 302971 10099 2) (QTree.leaf 303139 1531 2))) (QTree.node (QTree.node (QTree.leaf 303937 1583 2) (QTree.leaf 304217 3457 2)) (QTree.node (QTree.leaf 304393 1153 2) (QTree.leaf 304643 11717 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 304831 1129 2) (QTree.leaf 304901 3049 2)) (QTree.node (QTree.leaf 304949 10891 2) (QTree.leaf 305023 1753 2))) (QTree.node (QTree.node (QTree.leaf 305471 2777 2) (QTree.leaf 305479 5657 2)) (QTree.node (QTree.leaf 305867 13903 2) (QTree.leaf 305873 2731 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 306167 1151 2) (QTree.leaf 307033 1163 2)) (QTree.node (QTree.leaf 307103 1583 2) (QTree.leaf 307187 13963 2))) (QTree.node (QTree.node (QTree.leaf 307903 7331 2) (QTree.leaf 308927 1861 2)) (QTree.node (QTree.leaf 308929 1609 2) (QTree.leaf 309059 3769 2))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 309577 12899 2) (QTree.leaf 309781 1721 2)) (QTree.node (QTree.leaf 310021 5167 2) (QTree.leaf 310111 10337 2))) (QTree.node (QTree.node (QTree.leaf 310481 3881 2) (QTree.leaf 310507 7393 2)) (QTree.node (QTree.leaf 310883 1087 2) (QTree.leaf 311021 15551 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 311807 14173 2) (QTree.leaf 312289 3253 2)) (QTree.node (QTree.leaf 312517 8681 2) (QTree.leaf 313849 1453 2))) (QTree.node (QTree.node (QTree.leaf 313853 1019 2) (QTree.leaf 314339 2153 2)) (QTree.node (QTree.leaf 314927 2971 2) (QTree.leaf 314957 1109 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 315313 6569 2) (QTree.leaf 315349 2389 2)) (QTree.node (QTree.leaf 315851 6317 2) (QTree.leaf 315937 1097 2))) (QTree.node (QTree.node (QTree.leaf 315961 2633 2) (QTree.leaf 316219 7529 2)) (QTree.node (QTree.leaf 316531 3517 2) (QTree.leaf 316753 6599 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 316819 5867 2) (QTree.leaf 316951 2113 2)) (QTree.node (QTree.leaf 317063 3373 2) (QTree.leaf 317209 13217 2))) (QTree.node (QTree.node (QTree.leaf 317923 4817 2) (QTree.leaf 318377 2341 2)) (QTree.node (QTree.leaf 318671 2897 2) (QTree.leaf 318811 10627 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 319169 4987 2) (QTree.leaf 319897 1481 2)) (QTree.node (QTree.leaf 319937 4999 2) (QTree.leaf 320611 10687 2))) (QTree.node (QTree.node (QTree.leaf 320821 5347 2) (QTree.leaf 320843 2719 2)) (QTree.node (QTree.leaf 320939 4337 2) (QTree.leaf 320941 1783 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 321743 9463 2) (QTree.leaf 321829 2063 2)) (QTree.node (QTree.leaf 321991 10733 2) (QTree.leaf 322627 3163 2))) (QTree.node (QTree.node (QTree.leaf 322963 2833 2) (QTree.leaf 322969 13457 2)) (QTree.node (QTree.leaf 323651 6473 2) (QTree.leaf 323699 5581 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 323789 1327 2) (QTree.leaf 324589 2459 2)) (QTree.node (QTree.leaf 324809 3691 2) (QTree.leaf 324931 10831 2))) (QTree.node (QTree.node (QTree.leaf 325849 13577 2) (QTree.leaf 325861 5431 2)) (QTree.node (QTree.leaf 325957 1181 2) (QTree.leaf 326863 6053 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 326941 5449 2) (QTree.leaf 327059 3803 2)) (QTree.node (QTree.leaf 327829 1607 2) (QTree.leaf 327917 1123 2))) (QTree.node (QTree.node (QTree.leaf 327967 1163 2) (QTree.leaf 328481 2053 2)) (QTree.node (QTree.leaf 328709 2221 2) (QTree.leaf 328789 9133 2))))))))
theorem qt_ok_3 : treeOk qt3 = true := by decide
def qt4 : QTree := QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 329101 1097 2) (QTree.leaf 329177 1789 2)) (QTree.node (QTree.leaf 329591 1433 2) (QTree.leaf 329957 7499 2))) (QTree.node (QTree.node (QTree.leaf 330689 5167 2) (QTree.leaf 330749 7517 2)) (QTree.node (QTree.leaf 330839 1993 2) (QTree.leaf 331259 1861 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 331489 1151 2) (QTree.leaf 331897 13829 2)) (QTree.node (QTree.leaf 332117 1051 2) (QTree.leaf 332803 6163 2))) (QTree.node (QTree.node (QTree.leaf 332837 11887 2) (QTree.leaf 332903 7237 2)) (QTree.node (QTree.leaf 333581 1283 2) (QTree.leaf 333737 3209 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 333791 1151 2) (QTree.leaf 333997 2141 2)) (QTree.node (QTree.leaf 334189 9283 2) (QTree.leaf 334493 4919 2))) (QTree.node (QTree.node (QTree.leaf 334693 1033 2) (QTree.leaf 335411 1973 2)) (QTree.node (QTree.leaf 335953 2333 2) (QTree.leaf 336499 3299 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 336803 3583 2) (QTree.leaf 336887 15313 2)) (QTree.node (QTree.leaf 336911 4813 2) (QTree.leaf 337361 4217 2))) (QTree.node (QTree.node (QTree.leaf 337721 8443 2) (QTree.leaf 337907 1579 2)) (QTree.node (QTree.leaf 337973 4447 2) (QTree.leaf 338293 9397 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 338383 1709 2) (QTree.leaf 339863 1559 2)) (QTree.node (QTree.leaf 339943 1069 2) (QTree.leaf 339991 1619 2))) (QTree.node (QTree.node (QTree.leaf 340619 2333 2) (QTree.leaf 340877 2749 2)) (QTree.node (QTree.leaf 340937 2243 2) (QTree.leaf 341491 11383 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 341521 1423 2) (QTree.leaf 341927 13151 2)) (QTree.node (QTree.leaf 342413 1747 2) (QTree.leaf 342547 1543 2))) (QTree.node (QTree.node (QTree.leaf 342553 2039 2) (QTree.leaf 342871 1039 2)) (QTree.node (QTree.leaf 343559 9041 2) (QTree.leaf 344857 14369 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 344941 5749 2) (QTree.leaf 345229 2213 2)) (QTree.node (QTree.leaf 345379 5233 2) (QTree.leaf 345637 9601 2))) (QTree.node (QTree.node (QTree.leaf 345881 8647 2) (QTree.leaf 346589 7877 2)) (QTree.node (QTree.leaf 346607 13331 2) (QTree.leaf 346669 4127 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 346943 4231 2) (QTree.leaf 347959 1487 2)) (QTree.node (QTree.leaf 348247 6449 2) (QTree.leaf 348571 1291 2))) (QTree.node (QTree.node (QTree.leaf 348629 12451 2) (QTree.leaf 348889 14537 2)) (QTree.node (QTree.leaf 349553 3121 2) (QTree.leaf 349729 3643 2))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 350087 15913 2) (QTree.leaf 350191 1297 2)) (QTree.node (QTree.leaf 350729 6263 2) (QTree.leaf 350771 5011 2))) (QTree.node (QTree.node (QTree.leaf 351179 3313 2) (QTree.leaf 351479 5669 2)) (QTree.node (QTree.leaf 351517 2663 2) (QTree.leaf 352097 11003 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 352193 5503 2) (QTree.leaf 352349 1493 2)) (QTree.node (QTree.leaf 352633 2099 2) (QTree.leaf 352741 5879 2))) (QTree.node (QTree.node (QTree.leaf 352973 1117 2) (QTree.leaf 353681 4421 2)) (QTree.node (QTree.leaf 353783 1237 2) (QTree.leaf 354169 4919 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 354587 10429 2) (QTree.leaf 354791 2087 2)) (QTree.node (QTree.leaf 354953 3413 2) (QTree.leaf 355109 6829 2))) (QTree.node (QTree.node (QTree.leaf 355441 1481 2) (QTree.leaf 355513 14813 2)) (QTree.node (QTree.leaf 355967 13691 2) (QTree.leaf 356039 2657 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 356509 3301 2) (QTree.leaf 357263 2447 2)) (QTree.node (QTree.leaf 357503 4157 2) (QTree.leaf 357649 7451 2))) (QTree.node (QTree.node (QTree.leaf 357883 8521 2) (QTree.leaf 358373 12799 2)) (QTree.node (QTree.leaf 358591 11953 2) (QTree.leaf 358727 2161 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 358909 2719 2) (QTree.leaf 359929 4999 2)) (QTree.node (QTree.leaf 360091 4001 2) (QTree.leaf 360421 6007 2))) (QTree.node (QTree.node (QTree.leaf 360769 1879 2) (QTree.leaf 360817 7517 2)) (QTree.node (QTree.leaf 361013 5309 2) (QTree.leaf 361793 5653 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 361807 1283 2) (QTree.leaf 362147 4211 2)) (QTree.node (QTree.leaf 362741 2591 2) (QTree.leaf 363059 1087 2))) (QTree.node (QTree.node (QTree.leaf 363067 5501 2) (QTree.leaf 363463 5507 2)) (QTree.node (QTree.leaf 363577 15149 2) (QTree.leaf 363611 2797 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 363901 1213 2) (QTree.leaf 364643 7927 2)) (QTree.node (QTree.leaf 364921 3041 2) (QTree.leaf 364961 2281 2))) (QTree.node (QTree.node (QTree.leaf 365089 3803 2) (QTree.leaf 365327 14051 2)) (QTree.node (QTree.leaf 365683 1033 2) (QTree.leaf 365809 7621 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 366019 1151 2) (QTree.leaf 366397 1607 2)) (QTree.node (QTree.leaf 366517 10181 2) (QTree.leaf 366869 2237 2))) (QTree.node (QTree.node (QTree.leaf 367957 3407 2) (QTree.leaf 368107 3229 2)) (QTree.node (QTree.leaf 368117 13147 2) (QTree.leaf 368609 11519 2)))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 368803 2927 2) (QTree.leaf 368939 6361 2)) (QTree.node (QTree.leaf 369029 8387 2) (QTree.leaf 369913 15413 2))) (QTree.node (QTree.node (QTree.leaf 369959 1907 2) (QTree.leaf 370813 2377 2)) (QTree.node (QTree.leaf 370837 10301 2) (QTree.leaf 370897 7727 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 371311 12377 2) (QTree.leaf 371737 1721 2)) (QTree.node (QTree.leaf 372629 4903 2) (QTree.leaf 372773 2273 2))) (QTree.node (QTree.node (QTree.leaf 372803 3517 2) (QTree.leaf 372871 1381 2)) (QTree.node (QTree.leaf 373393 2593 2) (QTree.leaf 374177 1063 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 374653 3469 2) (QTree.leaf 374849 5857 2)) (QTree.node (QTree.leaf 374893 4463 2) (QTree.leaf 374909 4933 2))) (QTree.node (QTree.node (QTree.leaf 375311 2887 2) (QTree.leaf 375623 14447 2)) (QTree.node (QTree.leaf 375707 9887 2) (QTree.leaf 375773 2539 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 376231 12541 2) (QTree.leaf 376297 15679 2)) (QTree.node (QTree.leaf 376483 3691 2) (QTree.leaf 376709 2297 2))) (QTree.node (QTree.node (QTree.leaf 376729 1427 2) (QTree.leaf 377173 10477 2)) (QTree.node (QTree.leaf 377749 1499 2) (QTree.leaf 378817 1973 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 378919 2339 2) (QTree.leaf 378929 2153 2)) (QTree.node (QTree.leaf 379459 7027 2) (QTree.leaf 379649 1483 2))) (QTree.node (QTree.node (QTree.leaf 379723 9041 2) (QTree.leaf 379727 6547 2)) (QTree.node (QTree.leaf 380201 1901 2) (QTree.leaf 380291 2237 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 380311 1811 2) (QTree.leaf 380837 5011 2)) (QTree.node (QTree.leaf 380977 7937 2) (QTree.leaf 381011 5443 2))) (QTree.node (QTree.node (QTree.leaf 381181 6353 2) (QTree.leaf 381853 10607 2)) (QTree.node (QTree.leaf 382493 8693 2) (QTree.leaf 382583 8317 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 382643 14717 2) (QTree.leaf 382751 1531 2)) (QTree.node (QTree.leaf 382847 1789 2) (QTree.leaf 383659 5813 2))) (QTree.node (QTree.node (QTree.leaf 384619 4931 2) (QTree.leaf 384973 4583 2)) (QTree.node (QTree.leaf 385621 6427 2) (QTree.leaf 385739 10151 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 385897 2297 2) (QTree.leaf 386149 4597 2)) (QTree.node (QTree.leaf 386159 3643 2) (QTree.leaf 386161 1609 2))) (QTree.node (QTree.node (QTree.leaf 386731 4297 2) (QTree.leaf 386887 3793 2)) (QTree.node (QTree.leaf 386891 5527 2) (QTree.leaf 387677 5101 2))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 387913 2309 2) (QTree.leaf 387971 3527 2)) (QTree.node (QTree.leaf 389743 3821 2) (QTree.leaf 390809 4441 2))) (QTree.node (QTree.node (QTree.leaf 390967 3833 2) (QTree.leaf 391367 2477 2)) (QTree.node (QTree.leaf 391537 2719 2) (QTree.leaf 392423 5303 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 392593 8179 2) (QTree.leaf 392809 1259 2)) (QTree.node (QTree.leaf 393847 1601 2) (QTree.leaf 393929 1201 2))) (QTree.node (QTree.node (QTree.leaf 393931 1459 2) (QTree.leaf 394187 15161 2)) (QTree.node (QTree.leaf 394489 5479 2) (QTree.leaf 394673 1451 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 394721 2467 2) (QTree.leaf 394943 1091 2)) (QTree.node (QTree.leaf 394967 1381 2) (QTree.leaf 395491 13183 2))) (QTree.node (QTree.node (QTree.leaf 395701 1319 2) (QTree.leaf 395749 10993 2)) (QTree.node (QTree.leaf 396833 12401 2) (QTree.leaf 397867 9473 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 397939 2287 2) (QTree.leaf 398341 2213 2)) (QTree.node (QTree.leaf 398681 9967 2) (QTree.leaf 398731 13291 2))) (QTree.node (QTree.node (QTree.leaf 399181 6653 2) (QTree.leaf 399283 5119 2)) (QTree.node (QTree.leaf 399871 1481 2) (QTree.leaf 399887 1117 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 400297 1283 2) (QTree.leaf 400679 2251 2)) (QTree.node (QTree.leaf 400823 1873 2) (QTree.leaf 400859 5417 2))) (QTree.node (QTree.node (QTree.leaf 401477 3461 2) (QTree.leaf 401519 15443 2)) (QTree.node (QTree.leaf 401903 8737 2) (QTree.leaf 402091 1031 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 402299 15473 2) (QTree.leaf 402613 4793 2)) (QTree.node (QTree.leaf 402817 1049 2) (QTree.leaf 402851 1151 2))) (QTree.node (QTree.node (QTree.leaf 402863 1283 2) (QTree.leaf 403979 10631 2)) (QTree.node (QTree.leaf 404419 9629 2) (QTree.leaf 404531 5779 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 404851 2699 2) (QTree.leaf 405049 2411 2)) (QTree.node (QTree.leaf 405089 12659 2) (QTree.leaf 405967 6151 2))) (QTree.node (QTree.node (QTree.leaf 406481 5081 2) (QTree.leaf 406837 3767 2)) (QTree.node (QTree.leaf 406951 2713 2) (QTree.leaf 407369 3917 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 407483 2579 2) (QTree.leaf 407801 2039 2)) (QTree.node (QTree.leaf 407971 1511 2) (QTree.leaf 408773 1123 2))) (QTree.node (QTree.node (QTree.leaf 408943 7573 2) (QTree.leaf 409397 7873 2)) (QTree.node (QTree.leaf 409639 1019 2) (QTree.leaf 409777 8537 2))))))))
theorem qt_ok_4 : treeOk qt4 = true := by decide
def qt5 : QTree := QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 409781 2927 2) (QTree.leaf 409943 15767 2)) (QTree.node (QTree.leaf 410491 4561 2) (QTree.leaf 410497 1069 2))) (QTree.node (QTree.node (QTree.leaf 410561 1283 2) (QTree.leaf 410749 2633 2)) (QTree.node (QTree.leaf 411703 1163 2) (QTree.leaf 411709 3119 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 411883 3613 2) (QTree.leaf 411919 5281 2)) (QTree.node (QTree.leaf 411967 2543 2) (QTree.leaf 412339 3617 2))) (QTree.node (QTree.node (QTree.leaf 412891 13763 2) (QTree.leaf 413069 2791 2)) (QTree.node (QTree.leaf 413711 3761 2) (QTree.leaf 413807 1831 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 413887 6271 2) (QTree.leaf 414457 2467 2)) (QTree.node (QTree.leaf 414709 4937 2) (QTree.leaf 414913 2161 2))) (QTree.node (QTree.node (QTree.leaf 414971 2441 2) (QTree.leaf 414977 1621 2)) (QTree.node (QTree.leaf 415133 1549 2) (QTree.leaf 415559 1453 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 415819 1777 2) (QTree.leaf 415957 2039 2)) (QTree.node (QTree.leaf 416153 4729 2) (QTree.leaf 416497 8677 2))) (QTree.node (QTree.node (QTree.leaf 416531 1811 2) (QTree.leaf 417437 1321 2)) (QTree.node (QTree.leaf 417821 1607 2) (QTree.leaf 417839 3541 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 418273 4357 2) (QTree.leaf 418559 4271 2)) (QTree.node (QTree.leaf 419057 2381 2) (QTree.leaf 419423 4877 2))) (QTree.node (QTree.node (QTree.leaf 420779 3449 2) (QTree.leaf 420853 2063 2)) (QTree.node (QTree.leaf 420941 1619 2) (QTree.leaf 421159 4129 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 421459 3697 2) (QTree.leaf 421639 10039 2)) (QTree.node (QTree.leaf 421643 16217 2) (QTree.leaf 421943 1867 2))) (QTree.node (QTree.node (QTree.leaf 422203 6397 2) (QTree.leaf 422311 2011 2)) (QTree.node (QTree.leaf 422549 15091 2) (QTree.leaf 422899 10069 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 423091 1567 2) (QTree.leaf 423713 13241 2)) (QTree.node (QTree.leaf 423859 1723 2) (QTree.leaf 424139 1483 2))) (QTree.node (QTree.node (QTree.leaf 424157 5581 2) (QTree.leaf 424777 1609 2)) (QTree.node (QTree.leaf 424903 3079 2) (QTree.leaf 425027 4337 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 425801 2129 2) (QTree.leaf 425911 14197 2)) (QTree.node (QTree.leaf 425989 11833 2) (QTree.leaf 426229 3229 2))) (QTree.node (QTree.node (QTree.leaf 426841 3557 2) (QTree.leaf 427733 1753 2)) (QTree.node (QTree.leaf 427883 2351 2) (QTree.leaf 427949 1289 2))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 428693 9743 2) (QTree.leaf 428843 12613 2)) (QTree.node (QTree.leaf 429127 1933 2) (QTree.leaf 429259 2467 2))) (QTree.node (QTree.node (QTree.leaf 429361 1789 2) (QTree.leaf 429953 3359 2)) (QTree.node (QTree.leaf 430433 13451 2) (QTree.leaf 430571 6151 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 430873 1381 2) (QTree.leaf 431423 1979 2)) (QTree.node (QTree.leaf 431533 11987 2) (QTree.leaf 431867 1193 2))) (QTree.node (QTree.node (QTree.leaf 431911 4799 2) (QTree.leaf 432023 11369 2)) (QTree.node (QTree.leaf 432241 1801 2) (QTree.leaf 432793 6011 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 433859 4093 2) (QTree.leaf 433861 1033 2)) (QTree.node (QTree.leaf 433931 6199 2) (QTree.leaf 434761 3623 2))) (QTree.node (QTree.node (QTree.leaf 434867 2111 2) (QTree.leaf 434873 2861 2)) (QTree.node (QTree.leaf 435187 8059 2) (QTree.leaf 435427 2341 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 435779 1831 2) (QTree.leaf 435817 6053 2)) (QTree.node (QTree.leaf 436673 6823 2) (QTree.leaf 436819 1549 2))) (QTree.node (QTree.node (QTree.leaf 436967 5081 2) (QTree.leaf 437137 1301 2)) (QTree.node (QTree.leaf 437351 8747 2) (QTree.leaf 437651 8753 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 437909 1319 2) (QTree.leaf 438761 1567 2)) (QTree.node (QTree.leaf 439577 2389 2) (QTree.leaf 439781 1999 2))) (QTree.node (QTree.node (QTree.leaf 439867 3491 2) (QTree.leaf 439973 8461 2)) (QTree.node (QTree.leaf 440183 1733 2) (QTree.leaf 440651 1259 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 440959 10499 2) (QTree.leaf 441403 5659 2)) (QTree.node (QTree.leaf 441569 13799 2) (QTree.leaf 441647 9601 2))) (QTree.node (QTree.node (QTree.leaf 441787 2539 2) (QTree.leaf 441887 2027 2)) (QTree.node (QTree.leaf 442447 1993 2) (QTree.leaf 442609 9221 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 442837 12301 2) (QTree.leaf 442991 1429 2)) (QTree.node (QTree.leaf 443363 7151 2) (QTree.leaf 443591 6337 2))) (QTree.node (QTree.node (QTree.leaf 443759 1093 2) (QTree.leaf 443777 3467 2)) (QTree.node (QTree.leaf 444701 4447 2) (QTree.leaf 444901 1483 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 445931 2347 2) (QTree.leaf 446441 11161 2)) (QTree.node (QTree.leaf 446773 1201 2) (QTree.leaf 446909 1451 2))) (QTree.node (QTree.node (QTree.leaf 446921 11173 2) (QTree.leaf 447569 2543 2)) (QTree.node (QTree.leaf 447907 3929 2) (QTree.leaf 448207 6791 2)))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 448687 1187 2) (QTree.leaf 448969 1439 2)) (QTree.node (QTree.leaf 449149 5347 2) (QTree.leaf 449263 2269 2))) (QTree.node (QTree.node (QTree.leaf 449609 1307 2) (QTree.leaf 449851 2999 2)) (QTree.node (QTree.leaf 449951 8999 2) (QTree.leaf 449959 3947 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 450581 1733 2) (QTree.leaf 450943 4421 2)) (QTree.node (QTree.leaf 451523 3701 2) (QTree.leaf 451961 11299 2))) (QTree.node (QTree.node (QTree.leaf 452537 8081 2) (QTree.leaf 452689 9431 2)) (QTree.node (QTree.leaf 452731 15091 2) (QTree.leaf 452989 12583 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 453209 8093 2) (QTree.leaf 453571 1163 2)) (QTree.node (QTree.leaf 453631 15121 2) (QTree.leaf 454079 2551 2))) (QTree.node (QTree.node (QTree.leaf 454823 11969 2) (QTree.leaf 454967 2087 2)) (QTree.node (QTree.leaf 454973 16249 2) (QTree.leaf 455317 1997 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 455603 4649 2) (QTree.leaf 456233 8147 2)) (QTree.node (QTree.leaf 456499 3623 2) (QTree.leaf 456539 3407 2))) (QTree.node (QTree.node (QTree.leaf 456737 2039 2) (QTree.leaf 456811 15227 2)) (QTree.node (QTree.leaf 457153 2381 2) (QTree.leaf 457403 1223 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 457673 3011 2) (QTree.leaf 458611 15287 2)) (QTree.node (QTree.leaf 458789 10427 2) (QTree.leaf 458849 1103 2))) (QTree.node (QTree.node (QTree.leaf 458947 2833 2) (QTree.leaf 459013 1319 2)) (QTree.node (QTree.leaf 459463 1049 2) (QTree.leaf 459961 3833 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 460711 5119 2) (QTree.leaf 460771 15359 2)) (QTree.node (QTree.leaf 460871 2711 2) (QTree.leaf 460937 8231 2))) (QTree.node (QTree.node (QTree.leaf 461803 6997 2) (QTree.leaf 461921 2887 2)) (QTree.node (QTree.leaf 461933 5021 2) (QTree.leaf 462149 3727 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 462641 5783 2) (QTree.leaf 462659 4721 2)) (QTree.node (QTree.leaf 462947 1913 2) (QTree.leaf 463717 1171 2))) (QTree.node (QTree.node (QTree.leaf 463823 7481 2) (QTree.leaf 463921 1933 2)) (QTree.node (QTree.leaf 464813 4007 2) (QTree.leaf 464857 2767 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 464927 3019 2) (QTree.leaf 464939 7499 2)) (QTree.node (QTree.leaf 465007 4079 2) (QTree.leaf 465067 3691 2))) (QTree.node (QTree.node (QTree.leaf 465701 4657 2) (QTree.leaf 465781 1109 2)) (QTree.node (QTree.leaf 465887 3191 2) (QTree.leaf 465893 2377 2))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 466619 1289 2) (QTree.leaf 466747 11113 2)) (QTree.node (QTree.leaf 466751 1867 2) (QTree.leaf 467329 1217 2))) (QTree.node (QTree.node (QTree.leaf 467477 6151 2) (QTree.leaf 467491 15583 2)) (QTree.node (QTree.leaf 467617 4871 2) (QTree.leaf 468157 3001 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 468973 1861 2) (QTree.leaf 469141 1117 2)) (QTree.node (QTree.leaf 469379 2579 2) (QTree.leaf 469747 8699 2))) (QTree.node (QTree.node (QTree.leaf 469969 9791 2) (QTree.leaf 470651 9413 2)) (QTree.node (QTree.leaf 470791 5231 2) (QTree.leaf 470959 1481 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 471659 1949 2) (QTree.leaf 471703 1021 2)) (QTree.node (QTree.leaf 471923 1129 2) (QTree.leaf 472741 7879 2))) (QTree.node (QTree.node (QTree.leaf 472937 1907 2) (QTree.leaf 473191 15773 2)) (QTree.node (QTree.leaf 473503 1489 2) (QTree.leaf 473833 6581 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 473939 10303 2) (QTree.leaf 473951 9479 2)) (QTree.node (QTree.leaf 474029 6971 2) (QTree.leaf 474931 1759 2))) (QTree.node (QTree.node (QTree.leaf 475619 1663 2) (QTree.leaf 475841 1487 2)) (QTree.node (QTree.leaf 475927 7211 2) (QTree.leaf 475933 2333 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 476059 7213 2) (QTree.leaf 476167 1301 2)) (QTree.node (QTree.leaf 476647 4673 2) (QTree.leaf 476759 1877 2))) (QTree.node (QTree.node (QTree.leaf 476921 11923 2) (QTree.leaf 477047 2459 2)) (QTree.node (QTree.leaf 477077 2909 2) (QTree.leaf 477469 4421 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 477511 1447 2) (QTree.leaf 477517 3061 2)) (QTree.node (QTree.leaf 477623 12569 2) (QTree.leaf 478391 4349 2))) (QTree.node (QTree.node (QTree.leaf 478421 1259 2) (QTree.leaf 478831 1451 2)) (QTree.node (QTree.leaf 478913 1069 2) (QTree.leaf 478943 2371 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 479489 1873 2) (QTree.leaf 479639 14107 2)) (QTree.node (QTree.leaf 479761 1999 2) (QTree.leaf 479783 5851 2))) (QTree.node (QTree.node (QTree.leaf 479957 1237 2) (QTree.leaf 480967 4219 2)) (QTree.node (QTree.leaf 481409 3761 2) (QTree.leaf 481843 8923 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 481883 14173 2) (QTree.leaf 481939 1709 2)) (QTree.node (QTree.leaf 482863 3499 2) (QTree.leaf 482917 5749 2))) (QTree.node (QTree.node (QTree.leaf 483367 6197 2) (QTree.leaf 483541 8059 2)) (QTree.node (QTree.leaf 484613 1249 2) (QTree.leaf 484639 1049 2))))))))
theorem qt_ok_5 : treeOk qt5 = true := by decide
def qt6 : QTree := QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 484853 2579 2) (QTree.leaf 485437 5779 2)) (QTree.node (QTree.leaf 485657 3571 2) (QTree.leaf 485701 1619 2))) (QTree.node (QTree.node (QTree.leaf 486509 11057 2) (QTree.leaf 486653 1367 2)) (QTree.node (QTree.leaf 486907 11593 2) (QTree.leaf 486929 2341 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 486977 1087 2) (QTree.leaf 487111 1249 2)) (QTree.node (QTree.leaf 487651 3251 2) (QTree.leaf 487789 5807 2))) (QTree.node (QTree.node (QTree.leaf 488827 2089 2) (QTree.leaf 488947 4289 2)) (QTree.node (QTree.leaf 489479 1171 2) (QTree.leaf 489791 6997 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 489817 6803 2) (QTree.leaf 489961 1361 2)) (QTree.node (QTree.leaf 490481 6131 2) (QTree.leaf 490849 5113 2))) (QTree.node (QTree.node (QTree.leaf 490891 16363 2) (QTree.leaf 491129 5581 2)) (QTree.node (QTree.leaf 491159 1019 2) (QTree.leaf 492587 1511 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 492839 7949 2) (QTree.leaf 492871 2347 2)) (QTree.node (QTree.leaf 492911 4481 2) (QTree.leaf 493111 5479 2))) (QTree.node (QTree.node (QTree.leaf 493579 1613 2) (QTree.leaf 493939 3049 2)) (QTree.node (QTree.leaf 494621 3533 2) (QTree.leaf 494873 8837 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 494939 14557 2) (QTree.leaf 495437 4271 2)) (QTree.node (QTree.leaf 496681 4139 2) (QTree.leaf 496711 5519 2))) (QTree.node (QTree.node (QTree.leaf 496871 4517 2) (QTree.leaf 496877 7307 2)) (QTree.node (QTree.leaf 496913 2389 2) (QTree.leaf 496963 9203 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 497867 2797 2) (QTree.leaf 497869 5927 2)) (QTree.node (QTree.leaf 498643 2027 2) (QTree.leaf 498653 1619 2))) (QTree.node (QTree.node (QTree.leaf 498779 1549 2) (QTree.leaf 498787 1409 2)) (QTree.node (QTree.leaf 499481 12487 2) (QTree.leaf 499633 1487 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 500363 5323 2) (QTree.leaf 500483 8629 2)) (QTree.node (QTree.leaf 500671 5563 2) (QTree.leaf 500719 4909 2))) (QTree.node (QTree.node (QTree.leaf 500933 2053 2) (QTree.leaf 500947 2879 2)) (QTree.node (QTree.leaf 501451 3343 2) (QTree.leaf 502339 2887 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 502699 11969 2) (QTree.leaf 502883 8111 2)) (QTree.node (QTree.leaf 502961 6287 2) (QTree.leaf 503359 1951 2))) (QTree.node (QTree.node (QTree.leaf 503857 3499 2) (QTree.leaf 504353 15761 2)) (QTree.node (QTree.leaf 504857 5737 2) (QTree.leaf 504943 3659 2))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 505537 2633 2) (QTree.leaf 505607 2503 2)) (QTree.node (QTree.leaf 505693 1277 2) (QTree.leaf 505711 1873 2))) (QTree.node (QTree.node (QTree.leaf 506201 2531 2) (QTree.leaf 506647 4021 2)) (QTree.node (QTree.leaf 506809 7039 2) (QTree.leaf 506873 3727 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 507901 1693 2) (QTree.leaf 507917 2953 2)) (QTree.node (QTree.leaf 508841 12721 2) (QTree.leaf 508969 7069 2))) (QTree.node (QTree.node (QTree.leaf 509263 6529 2) (QTree.leaf 509429 6703 2)) (QTree.node (QTree.leaf 509731 1307 2) (QTree.leaf 509921 3187 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 509963 2383 2) (QTree.leaf 510007 12143 2)) (QTree.node (QTree.leaf 510101 5101 2) (QTree.leaf 510241 1063 2))) (QTree.node (QTree.node (QTree.leaf 510551 10211 2) (QTree.leaf 510569 3359 2)) (QTree.node (QTree.leaf 510589 1091 2) (QTree.leaf 511477 6089 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 511559 1867 2) (QTree.leaf 511793 1103 2)) (QTree.node (QTree.leaf 511859 6917 2) (QTree.leaf 511867 9479 2))) (QTree.node (QTree.node (QTree.leaf 511961 12799 2) (QTree.leaf 511963 7757 2)) (QTree.node (QTree.leaf 512419 2083 2) (QTree.leaf 513109 4751 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 513917 9883 2) (QTree.leaf 514889 5851 2)) (QTree.node (QTree.leaf 515579 5261 2) (QTree.leaf 515773 14327 2))) (QTree.node (QTree.node (QTree.leaf 516053 7589 2) (QTree.leaf 516871 5743 2)) (QTree.node (QTree.leaf 516947 6011 2) (QTree.leaf 516949 1873 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 517217 2309 2) (QTree.leaf 517507 7841 2)) (QTree.node (QTree.leaf 517873 10789 2) (QTree.leaf 517927 2333 2))) (QTree.node (QTree.node (QTree.leaf 517949 4177 2) (QTree.leaf 518579 8941 2)) (QTree.node (QTree.leaf 518699 1163 2) (QTree.leaf 518717 11789 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 518807 15259 2) (QTree.leaf 518953 3089 2)) (QTree.node (QTree.leaf 519427 9619 2) (QTree.leaf 519667 12373 2))) (QTree.node (QTree.node (QTree.leaf 519769 7219 2) (QTree.leaf 519917 6841 2)) (QTree.node (QTree.leaf 520867 1523 2) (QTree.leaf 520963 6679 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 521201 1303 2) (QTree.leaf 521231 1109 2)) (QTree.node (QTree.leaf 521923 2351 2) (QTree.leaf 522059 9001 2))) (QTree.node (QTree.node (QTree.leaf 522083 1249 2) (QTree.leaf 522281 1187 2)) (QTree.node (QTree.leaf 522337 5441 2) (QTree.leaf 522391 1583 2)))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 523681 1091 2) (QTree.leaf 523793 1723 2)) (QTree.node (QTree.leaf 523927 2239 2) (QTree.leaf 523969 2729 2))) (QTree.node (QTree.node (QTree.leaf 524149 1409 2) (QTree.leaf 524413 2081 2)) (QTree.node (QTree.leaf 524827 9719 2) (QTree.leaf 524863 2243 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 524963 1319 2) (QTree.leaf 525769 1153 2)) (QTree.node (QTree.leaf 525869 2683 2) (QTree.leaf 525913 1289 2))) (QTree.node (QTree.node (QTree.leaf 526121 1879 2) (QTree.leaf 526249 7309 2)) (QTree.node (QTree.leaf 526571 4787 2) (QTree.leaf 526601 2633 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 526651 3511 2) (QTree.leaf 526837 1021 2)) (QTree.node (QTree.leaf 526943 1559 2) (QTree.leaf 526951 1171 2))) (QTree.node (QTree.node (QTree.leaf 527843 1019 2) (QTree.leaf 527921 6599 2)) (QTree.node (QTree.leaf 528833 8263 2) (QTree.leaf 528863 11497 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 529489 3677 2) (QTree.leaf 529681 2207 2)) (QTree.node (QTree.leaf 530947 2269 2) (QTree.leaf 530969 2141 2))) (QTree.node (QTree.node (QTree.leaf 530977 5531 2) (QTree.leaf 531133 6323 2)) (QTree.node (QTree.leaf 531343 4217 2) (QTree.leaf 532709 12107 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 533009 4759 2) (QTree.leaf 533593 7411 2)) (QTree.node (QTree.leaf 533837 3607 2) (QTree.leaf 534511 5939 2))) (QTree.node (QTree.node (QTree.leaf 534923 15733 2) (QTree.leaf 535637 7877 2)) (QTree.node (QTree.leaf 535679 1873 2) (QTree.leaf 535879 4253 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 535939 6871 2) (QTree.leaf 535943 1433 2)) (QTree.node (QTree.leaf 536677 6389 2) (QTree.leaf 536953 1721 2))) (QTree.node (QTree.node (QTree.leaf 537347 6553 2) (QTree.leaf 537781 8963 2)) (QTree.node (QTree.leaf 538121 1223 2) (QTree.leaf 538147 4271 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 538739 2777 2) (QTree.leaf 538931 7699 2)) (QTree.node (QTree.leaf 539339 8699 2) (QTree.leaf 539639 1291 2))) (QTree.node (QTree.node (QTree.leaf 539687 5507 2) (QTree.leaf 540557 2017 2)) (QTree.node (QTree.leaf 540629 1117 2) (QTree.leaf 541859 15937 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 541967 2683 2) (QTree.leaf 542183 1567 2)) (QTree.node (QTree.leaf 542587 8221 2) (QTree.leaf 542719 2741 2))) (QTree.node (QTree.node (QTree.leaf 542761 4523 2) (QTree.leaf 542951 10859 2)) (QTree.node (QTree.leaf 543113 2341 2) (QTree.leaf 543427 6967 2))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 543463 1709 2) (QTree.leaf 543793 11329 2)) (QTree.node (QTree.leaf 543889 1259 2) (QTree.leaf 543967 5333 2))) (QTree.node (QTree.node (QTree.leaf 544451 10889 2) (QTree.leaf 544613 8009 2)) (QTree.node (QTree.leaf 544771 6053 2) (QTree.leaf 545641 4547 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 545939 16057 2) (QTree.leaf 546031 6067 2)) (QTree.node (QTree.leaf 546109 2677 2) (QTree.leaf 547831 2029 2))) (QTree.node (QTree.node (QTree.leaf 547901 5479 2) (QTree.leaf 548393 5273 2)) (QTree.node (QTree.leaf 548677 15241 2) (QTree.leaf 548909 3347 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 548963 3307 2) (QTree.leaf 549281 3433 2)) (QTree.node (QTree.leaf 549511 1409 2) (QTree.leaf 549737 6247 2))) (QTree.node (QTree.node (QTree.leaf 550351 1223 2) (QTree.leaf 550513 3823 2)) (QTree.node (QTree.leaf 550663 1873 2) (QTree.leaf 550969 2087 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 551407 3169 2) (QTree.leaf 551443 1259 2)) (QTree.node (QTree.leaf 551549 8111 2) (QTree.leaf 551959 8363 2))) (QTree.node (QTree.node (QTree.leaf 552283 1109 2) (QTree.leaf 552659 2017 2)) (QTree.node (QTree.leaf 552847 13163 2) (QTree.leaf 552913 11519 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 553099 1013 2) (QTree.leaf 553873 1049 2)) (QTree.node (QTree.leaf 554233 3299 2) (QTree.leaf 554627 4139 2))) (QTree.node (QTree.node (QTree.leaf 554927 7499 2) (QTree.leaf 555251 2221 2)) (QTree.node (QTree.leaf 555421 9257 2) (QTree.leaf 555853 4211 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 555871 2647 2) (QTree.leaf 556219 2377 2)) (QTree.node (QTree.leaf 556741 1031 2) (QTree.leaf 556967 14657 2))) (QTree.node (QTree.node (QTree.leaf 557321 13933 2) (QTree.leaf 557927 3361 2)) (QTree.node (QTree.leaf 558563 14699 2) (QTree.leaf 558869 4507 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 558973 15527 2) (QTree.leaf 559157 10753 2)) (QTree.node (QTree.leaf 559277 1571 2) (QTree.leaf 559781 2153 2))) (QTree.node (QTree.node (QTree.leaf 559973 2857 2) (QTree.leaf 560089 2593 2)) (QTree.node (QTree.leaf 560653 2459 2) (QTree.leaf 560683 3461 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 560873 5393 2) (QTree.leaf 560929 5843 2)) (QTree.node (QTree.leaf 561917 2381 2) (QTree.leaf 562297 3347 2))) (QTree.node (QTree.node (QTree.leaf 562721 3517 2) (QTree.leaf 562897 1303 2)) (QTree.node (QTree.leaf 562931 1373 2) (QTree.leaf 563131 6257 2))))))))
theorem qt_ok_6 : treeOk qt6 = true := by decide
def qt7 : QTree := QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 563183 2903 2) (QTree.leaf 563413 1619 2)) (QTree.node (QTree.leaf 563971 1709 2) (QTree.leaf 564313 3359 2))) (QTree.node (QTree.node (QTree.leaf 564959 1733 2) (QTree.leaf 565517 1063 2)) (QTree.node (QTree.leaf 565553 2719 2) (QTree.leaf 565889 4421 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 566911 6299 2) (QTree.leaf 567389 1709 2)) (QTree.node (QTree.leaf 567569 1867 2) (QTree.leaf 567661 9461 2))) (QTree.node (QTree.node (QTree.leaf 567689 6451 2) (QTree.leaf 567829 15773 2)) (QTree.node (QTree.leaf 567883 4507 2) (QTree.leaf 567961 4733 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 568049 2731 2) (QTree.leaf 568367 14957 2)) (QTree.node (QTree.leaf 568903 1789 2) (QTree.leaf 569887 4999 2))) (QTree.node (QTree.node (QTree.leaf 569903 4253 2) (QTree.leaf 570083 9829 2)) (QTree.node (QTree.leaf 570221 4073 2) (QTree.leaf 570421 3169 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 570613 6793 2) (QTree.leaf 570959 9209 2)) (QTree.node (QTree.leaf 571709 3041 2) (QTree.leaf 571789 2269 2))) (QTree.node (QTree.node (QTree.leaf 571933 15887 2) (QTree.leaf 572491 6361 2)) (QTree.node (QTree.leaf 572657 5113 2) (QTree.leaf 572941 1061 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 573371 8191 2) (QTree.leaf 573739 8693 2)) (QTree.node (QTree.leaf 573901 1913 2) (QTree.leaf 573973 6833 2))) (QTree.node (QTree.node (QTree.leaf 574363 1877 2) (QTree.leaf 574859 3463 2)) (QTree.node (QTree.leaf 575669 2027 2) (QTree.leaf 575677 15991 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 575963 4721 2) (QTree.leaf 576019 10667 2)) (QTree.node (QTree.leaf 576533 13103 2) (QTree.leaf 576749 6269 2))) (QTree.node (QTree.node (QTree.leaf 576881 7211 2) (QTree.leaf 577909 5351 2)) (QTree.node (QTree.leaf 578047 13763 2) (QTree.leaf 578131 2753 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 578503 3571 2) (QTree.leaf 578803 13781 2)) (QTree.node (QTree.leaf 579277 16091 2) (QTree.leaf 579379 1583 2))) (QTree.node (QTree.node (QTree.leaf 579497 4261 2) (QTree.leaf 580633 1861 2)) (QTree.node (QTree.leaf 580687 5693 2) (QTree.leaf 580691 5279 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 580711 1489 2) (QTree.leaf 580969 8069 2)) (QTree.node (QTree.leaf 580997 11173 2) (QTree.leaf 581447 6761 2))) (QTree.node (QTree.node (QTree.leaf 581869 2309 2) (QTree.leaf 581921 3637 2)) (QTree.node (QTree.leaf 582773 1637 2) (QTree.leaf 582851 11657 2))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 583181 2243 2) (QTree.leaf 583537 12157 2)) (QTree.node (QTree.leaf 583603 4229 2) (QTree.leaf 583981 9733 2))) (QTree.node (QTree.node (QTree.leaf 583991 5309 2) (QTree.leaf 584849 3323 2)) (QTree.node (QTree.leaf 584951 11699 2) (QTree.leaf 585721 1627 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 585911 4507 2) (QTree.leaf 586667 1489 2)) (QTree.node (QTree.leaf 586819 10867 2) (QTree.leaf 586897 12227 2))) (QTree.node (QTree.node (QTree.leaf 586903 3373 2) (QTree.leaf 587579 3301 2)) (QTree.node (QTree.leaf 587887 7537 2) (QTree.leaf 587959 13999 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 588703 1663 2) (QTree.leaf 588877 1583 2)) (QTree.node (QTree.leaf 589711 1787 2) (QTree.leaf 589793 2633 2))) (QTree.node (QTree.node (QTree.leaf 589873 12289 2) (QTree.leaf 589921 1229 2)) (QTree.node (QTree.leaf 590599 10937 2) (QTree.leaf 591581 2689 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 591623 15569 2) (QTree.leaf 591881 14797 2)) (QTree.node (QTree.leaf 591937 3083 2) (QTree.leaf 591959 7219 2))) (QTree.node (QTree.node (QTree.leaf 592099 7591 2) (QTree.leaf 592747 1283 2)) (QTree.node (QTree.leaf 592759 3659 2) (QTree.leaf 592919 3331 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 592931 4561 2) (QTree.leaf 593293 1009 2)) (QTree.node (QTree.leaf 593501 1187 2) (QTree.leaf 593903 15629 2))) (QTree.node (QTree.node (QTree.leaf 594137 3229 2) (QTree.leaf 594359 15641 2)) (QTree.node (QTree.leaf 594889 3541 2) (QTree.leaf 594931 2833 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 594953 2399 2) (QTree.leaf 595043 2237 2)) (QTree.node (QTree.leaf 595073 4649 2) (QTree.leaf 595939 2027 2))) (QTree.node (QTree.node (QTree.leaf 596341 3313 2) (QTree.leaf 596839 9043 2)) (QTree.node (QTree.leaf 596977 12437 2) (QTree.leaf 597407 1063 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 597637 1277 2) (QTree.leaf 597869 1091 2)) (QTree.node (QTree.leaf 597899 6101 2) (QTree.leaf 598307 1021 2))) (QTree.node (QTree.node (QTree.leaf 598799 1907 2) (QTree.leaf 598973 13613 2)) (QTree.node (QTree.leaf 599143 1637 2) (QTree.leaf 599657 3259 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 599759 3613 2) (QTree.leaf 599899 7691 2)) (QTree.node (QTree.leaf 599927 3797 2) (QTree.leaf 600841 1669 2))) (QTree.node (QTree.node (QTree.leaf 601631 3539 2) (QTree.leaf 601717 1223 2)) (QTree.node (QTree.leaf 601807 5279 2) (QTree.leaf 602543 4127 2)))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 602717 2843 2) (QTree.leaf 602831 2621 2)) (QTree.node (QTree.leaf 602909 7933 2) (QTree.leaf 603769 2287 2))) (QTree.node (QTree.node (QTree.leaf 603893 3511 2) (QTree.leaf 603919 4793 2)) (QTree.node (QTree.leaf 604727 1433 2) (QTree.leaf 604781 2749 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 605051 12101 2) (QTree.leaf 605329 12611 2)) (QTree.node (QTree.leaf 605873 1993 2) (QTree.leaf 606899 15971 2))) (QTree.node (QTree.node (QTree.leaf 606943 4817 2) (QTree.leaf 606997 1297 2)) (QTree.node (QTree.leaf 607181 4337 2) (QTree.leaf 607573 2411 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 607909 7237 2) (QTree.leaf 607961 15199 2)) (QTree.node (QTree.leaf 608659 1663 2) (QTree.leaf 608669 8951 2))) (QTree.node (QTree.node (QTree.leaf 608857 1103 2) (QTree.leaf 608977 4229 2)) (QTree.node (QTree.leaf 609683 1367 2) (QTree.leaf 609877 5647 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 609911 8713 2) (QTree.leaf 610409 1861 2)) (QTree.node (QTree.leaf 610933 1039 2) (QTree.leaf 610957 5657 2))) (QTree.node (QTree.node (QTree.leaf 611839 1789 2) (QTree.leaf 611921 7649 2)) (QTree.node (QTree.leaf 611951 12239 2) (QTree.leaf 612037 1889 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 612841 5107 2) (QTree.leaf 612923 7127 2)) (QTree.node (QTree.leaf 613469 1489 2) (QTree.leaf 614543 2819 2))) (QTree.node (QTree.node (QTree.leaf 614759 5039 2) (QTree.leaf 614843 1777 2)) (QTree.node (QTree.leaf 614851 4099 2) (QTree.leaf 615449 4049 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 615793 12829 2) (QTree.leaf 615833 1571 2)) (QTree.node (QTree.leaf 615887 1051 2) (QTree.leaf 616073 1453 2))) (QTree.node (QTree.node (QTree.leaf 616111 1867 2) (QTree.leaf 616313 1879 2)) (QTree.node (QTree.leaf 616391 1163 2) (QTree.leaf 616489 1511 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 616787 5227 2) (QTree.leaf 616799 3389 2)) (QTree.node (QTree.leaf 617767 5419 2) (QTree.leaf 617801 3089 2))) (QTree.node (QTree.node (QTree.leaf 618377 7027 2) (QTree.leaf 618823 1109 2)) (QTree.node (QTree.leaf 618883 9377 2) (QTree.leaf 619363 1811 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 619471 6883 2) (QTree.leaf 619849 8609 2)) (QTree.node (QTree.leaf 620579 2333 2) (QTree.leaf 620947 3833 2))) (QTree.node (QTree.node (QTree.leaf 621113 4567 2) (QTree.leaf 621631 6907 2)) (QTree.node (QTree.leaf 621799 3343 2) (QTree.leaf 621833 4091 2))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 621871 1091 2) (QTree.leaf 622241 3889 2)) (QTree.node (QTree.leaf 622619 1613 2) (QTree.leaf 622967 4649 2))) (QTree.node (QTree.node (QTree.leaf 623321 15583 2) (QTree.leaf 623933 1033 2)) (QTree.node (QTree.leaf 624229 4729 2) (QTree.leaf 624469 4003 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 624791 1453 2) (QTree.leaf 625343 2767 2)) (QTree.node (QTree.leaf 625777 13037 2) (QTree.leaf 625927 2129 2))) (QTree.node (QTree.node (QTree.leaf 626833 1451 2) (QTree.leaf 626963 2357 2)) (QTree.node (QTree.leaf 627749 1297 2) (QTree.leaf 627973 1217 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 628373 5417 2) (QTree.leaf 628783 1361 2)) (QTree.node (QTree.leaf 628909 7487 2) (QTree.leaf 629737 1381 2))) (QTree.node (QTree.node (QTree.leaf 629779 2441 2) (QTree.leaf 629939 10861 2)) (QTree.node (QTree.leaf 630127 1667 2) (QTree.leaf 630871 1237 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 630911 9013 2) (QTree.leaf 631013 2161 2)) (QTree.node (QTree.leaf 631223 10181 2) (QTree.leaf 631259 13723 2))) (QTree.node (QTree.node (QTree.leaf 631291 1913 2) (QTree.leaf 631429 7517 2)) (QTree.node (QTree.leaf 631937 4937 2) (QTree.leaf 632227 15053 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 632299 6199 2) (QTree.leaf 632381 4517 2)) (QTree.node (QTree.leaf 632923 2851 2) (QTree.leaf 632977 13187 2))) (QTree.node (QTree.node (QTree.leaf 633187 1213 2) (QTree.leaf 633461 1667 2)) (QTree.node (QTree.leaf 633653 1009 2) (QTree.leaf 633803 1283 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 634307 1327 2) (QTree.leaf 634757 5119 2)) (QTree.node (QTree.leaf 635813 6911 2) (QTree.leaf 635867 4129 2))) (QTree.node (QTree.node (QTree.leaf 635909 1747 2) (QTree.leaf 635959 11777 2)) (QTree.node (QTree.leaf 636211 7069 2) (QTree.leaf 636877 5897 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 637129 8849 2) (QTree.leaf 637699 4621 2)) (QTree.node (QTree.leaf 637751 2551 2) (QTree.leaf 637771 3037 2))) (QTree.node (QTree.node (QTree.leaf 638459 4373 2) (QTree.leaf 638699 7789 2)) (QTree.node (QTree.leaf 639263 1069 2) (QTree.leaf 639307 11839 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 639959 1531 2) (QTree.leaf 640649 1097 2)) (QTree.node (QTree.leaf 640727 11047 2) (QTree.leaf 640847 4513 2))) (QTree.node (QTree.node (QTree.leaf 640891 7121 2) (QTree.leaf 641051 12821 2)) (QTree.node (QTree.leaf 641923 1289 2) (QTree.leaf 642223 1699 2))))))))
theorem qt_ok_7 : treeOk qt7 = true := by decide
def qt8 : QTree := QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 642769 1913 2) (QTree.leaf 642797 2087 2)) (QTree.node (QTree.leaf 642871 2381 2) (QTree.leaf 643493 8467 2))) (QTree.node (QTree.node (QTree.leaf 643691 1091 2) (QTree.leaf 643883 7487 2)) (QTree.node (QTree.leaf 644153 1103 2) (QTree.leaf 644717 1811 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 644863 3467 2) (QTree.leaf 644899 5657 2)) (QTree.node (QTree.leaf 644977 1493 2) (QTree.leaf 645529 2069 2))) (QTree.node (QTree.node (QTree.leaf 645641 16141 2) (QTree.leaf 645937 13457 2)) (QTree.node (QTree.leaf 646843 15401 2) (QTree.leaf 647417 1051 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 647659 3271 2) (QTree.leaf 647723 8753 2)) (QTree.node (QTree.leaf 647743 1213 2) (QTree.leaf 647951 12959 2))) (QTree.node (QTree.node (QTree.leaf 647963 1493 2) (QTree.leaf 648257 1447 2)) (QTree.node (QTree.leaf 648889 1423 2) (QTree.leaf 648937 9013 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 649717 1867 2) (QTree.leaf 650669 3461 2)) (QTree.node (QTree.leaf 650821 10847 2) (QTree.leaf 650911 1669 2))) (QTree.node (QTree.node (QTree.leaf 651647 3359 2) (QTree.leaf 651943 12073 2)) (QTree.node (QTree.leaf 652117 1753 2) (QTree.leaf 652369 13591 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 652753 1511 2) (QTree.leaf 652933 2591 2)) (QTree.node (QTree.leaf 652969 3023 2) (QTree.leaf 653561 16339 2))) (QTree.node (QTree.node (QTree.leaf 653707 1579 2) (QTree.leaf 653893 1879 2)) (QTree.node (QTree.leaf 653927 3593 2) (QTree.leaf 653963 4139 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 654541 10909 2) (QTree.leaf 654571 1039 2)) (QTree.node (QTree.leaf 655243 15601 2) (QTree.leaf 656939 1447 2))) (QTree.node (QTree.node (QTree.leaf 656977 13687 2) (QTree.leaf 657893 7151 2)) (QTree.node (QTree.leaf 657911 5981 2) (QTree.leaf 657947 5393 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 658319 3259 2) (QTree.leaf 658639 12197 2)) (QTree.node (QTree.leaf 658817 5147 2) (QTree.leaf 658883 2477 2))) (QTree.node (QTree.node (QTree.leaf 658907 3079 2) (QTree.leaf 659671 1999 2)) (QTree.node (QTree.leaf 659849 11783 2) (QTree.leaf 659963 14347 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 660409 3931 2) (QTree.leaf 660509 2707 2)) (QTree.node (QTree.leaf 660617 7507 2) (QTree.leaf 660851 13217 2))) (QTree.node (QTree.node (QTree.leaf 660901 2203 2) (QTree.leaf 661189 5009 2)) (QTree.node (QTree.leaf 661393 1531 2) (QTree.leaf 661889 5171 2))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 662353 13799 2) (QTree.leaf 662477 5711 2)) (QTree.node (QTree.leaf 662867 1223 2) (QTree.leaf 662939 3041 2))) (QTree.node (QTree.node (QTree.leaf 663263 8963 2) (QTree.leaf 663281 8291 2)) (QTree.node (QTree.leaf 663557 8731 2) (QTree.leaf 663881 2371 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 664613 12781 2) (QTree.leaf 664691 5113 2)) (QTree.node (QTree.leaf 665351 1901 2) (QTree.leaf 665789 9791 2))) (QTree.node (QTree.node (QTree.leaf 665923 2707 2) (QTree.leaf 666277 4271 2)) (QTree.node (QTree.leaf 667243 1951 2) (QTree.leaf 667867 1409 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 668791 2477 2) (QTree.leaf 669377 10459 2)) (QTree.node (QTree.leaf 669401 3347 2) (QTree.leaf 669551 1913 2))) (QTree.node (QTree.node (QTree.leaf 669661 11161 2) (QTree.leaf 669869 9851 2)) (QTree.node (QTree.leaf 670541 2579 2) (QTree.leaf 670627 1129 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 670849 1747 2) (QTree.leaf 670897 1553 2)) (QTree.node (QTree.leaf 671633 3229 2) (QTree.leaf 671701 2239 2))) (QTree.node (QTree.node (QTree.leaf 671939 1759 2) (QTree.leaf 671947 10181 2)) (QTree.node (QTree.leaf 672641 1051 2) (QTree.leaf 672779 7823 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 673397 2131 2) (QTree.leaf 673403 3089 2)) (QTree.node (QTree.leaf 673429 8017 2) (QTree.leaf 673451 13469 2))) (QTree.node (QTree.node (QTree.leaf 673801 1123 2) (QTree.leaf 673943 1063 2)) (QTree.node (QTree.leaf 674563 16061 2) (QTree.leaf 674813 2311 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 674903 6367 2) (QTree.leaf 674941 1607 2)) (QTree.node (QTree.leaf 675419 14683 2) (QTree.leaf 675457 1759 2))) (QTree.node (QTree.node (QTree.leaf 675823 16091 2) (QTree.leaf 675889 14081 2)) (QTree.node (QTree.leaf 675959 2467 2) (QTree.leaf 675977 12071 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 676043 2153 2) (QTree.leaf 676903 1117 2)) (QTree.node (QTree.leaf 676967 5737 2) (QTree.leaf 677423 7877 2))) (QTree.node (QTree.node (QTree.leaf 677543 1223 2) (QTree.leaf 677687 2029 2)) (QTree.node (QTree.leaf 677779 1361 2) (QTree.leaf 677947 1097 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 678169 9419 2) (QTree.leaf 678463 1549 2)) (QTree.node (QTree.leaf 678637 2693 2) (QTree.leaf 679123 1301 2))) (QTree.node (QTree.node (QTree.leaf 679741 11329 2) (QTree.leaf 680327 10973 2)) (QTree.node (QTree.leaf 680881 2837 2) (QTree.leaf 681539 2383 2)))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 681607 1993 2) (QTree.leaf 681971 1451 2)) (QTree.node (QTree.leaf 682183 4211 2) (QTree.leaf 682259 4673 2))) (QTree.node (QTree.node (QTree.leaf 682901 6829 2) (QTree.leaf 683713 1187 2)) (QTree.node (QTree.leaf 683807 6451 2) (QTree.leaf 683957 1879 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 684427 3083 2) (QTree.leaf 684473 1277 2)) (QTree.node (QTree.leaf 684961 1427 2) (QTree.leaf 685381 11423 2))) (QTree.node (QTree.node (QTree.leaf 685513 9521 2) (QTree.leaf 685547 2699 2)) (QTree.node (QTree.leaf 685781 2017 2) (QTree.leaf 686003 4831 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 686879 5821 2) (QTree.leaf 686989 6361 2)) (QTree.node (QTree.leaf 687437 1931 2) (QTree.leaf 687637 6367 2))) (QTree.node (QTree.node (QTree.leaf 687737 12281 2) (QTree.leaf 687773 1237 2)) (QTree.node (QTree.leaf 687977 3739 2) (QTree.leaf 688063 2797 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 688661 4919 2) (QTree.leaf 688969 1367 2)) (QTree.node (QTree.leaf 689827 6763 2) (QTree.leaf 689959 4259 2))) (QTree.node (QTree.node (QTree.leaf 690139 1667 2) (QTree.leaf 690661 1279 2)) (QTree.node (QTree.leaf 690721 1439 2) (QTree.leaf 691637 1429 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 691829 9103 2) (QTree.leaf 691903 4271 2)) (QTree.node (QTree.leaf 692239 1021 2) (QTree.leaf 692297 7867 2))) (QTree.node (QTree.node (QTree.leaf 692863 3121 2) (QTree.leaf 692933 1619 2)) (QTree.node (QTree.leaf 693337 4127 2) (QTree.leaf 693661 1051 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 693851 13877 2) (QTree.leaf 694313 1471 2)) (QTree.node (QTree.leaf 694919 1013 2) (QTree.leaf 694957 1997 2))) (QTree.node (QTree.node (QTree.leaf 695917 1487 2) (QTree.leaf 696659 2659 2)) (QTree.node (QTree.leaf 696719 2879 2) (QTree.leaf 696833 1361 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 696907 5531 2) (QTree.leaf 697637 7583 2)) (QTree.node (QTree.leaf 698557 2531 2) (QTree.leaf 698713 4159 2))) (QTree.node (QTree.node (QTree.leaf 698891 1487 2) (QTree.leaf 699169 7283 2)) (QTree.node (QTree.leaf 699443 1831 2) (QTree.leaf 699539 1723 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 700303 6143 2) (QTree.leaf 700751 2803 2)) (QTree.node (QTree.leaf 700883 3851 2) (QTree.leaf 700937 2137 2))) (QTree.node (QTree.node (QTree.leaf 701417 2039 2) (QTree.leaf 701489 2579 2)) (QTree.node (QTree.leaf 701581 1063 2) (QTree.leaf 701671 1231 2))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 701699 3617 2) (QTree.leaf 701837 2221 2)) (QTree.node (QTree.leaf 702353 6271 2) (QTree.leaf 702523 1259 2))) (QTree.node (QTree.node (QTree.leaf 702551 14051 2) (QTree.leaf 702743 15277 2)) (QTree.node (QTree.leaf 702817 7321 2) (QTree.leaf 703141 11719 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 703691 5413 2) (QTree.leaf 703699 6899 2)) (QTree.node (QTree.leaf 704477 3323 2) (QTree.leaf 704929 1049 2))) (QTree.node (QTree.node (QTree.leaf 705883 1657 2) (QTree.leaf 705919 4057 2)) (QTree.node (QTree.leaf 706009 1279 2) (QTree.leaf 706417 14717 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 706747 1931 2) (QTree.leaf 706829 2129 2)) (QTree.node (QTree.leaf 706961 8837 2) (QTree.leaf 707279 2473 2))) (QTree.node (QTree.node (QTree.leaf 707723 5801 2) (QTree.leaf 707929 2269 2)) (QTree.node (QTree.leaf 707951 14159 2) (QTree.leaf 708599 1039 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 709451 2027 2) (QTree.leaf 709729 7393 2)) (QTree.node (QTree.leaf 709817 1069 2) (QTree.leaf 710389 2819 2))) (QTree.node (QTree.node (QTree.leaf 710713 9871 2) (QTree.leaf 710887 10771 2)) (QTree.node (QTree.leaf 710971 1823 2) (QTree.leaf 711209 4679 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 711889 14831 2) (QTree.leaf 712687 9137 2)) (QTree.node (QTree.leaf 712711 7919 2) (QTree.leaf 712973 13711 2))) (QTree.node (QTree.node (QTree.leaf 713861 5099 2) (QTree.leaf 713917 2833 2)) (QTree.node (QTree.leaf 713981 1231 2) (QTree.leaf 714839 3163 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 714949 4583 2) (QTree.leaf 715643 1999 2)) (QTree.node (QTree.leaf 715739 4021 2) (QTree.leaf 715873 7457 2))) (QTree.node (QTree.node (QTree.leaf 715961 2557 2) (QTree.leaf 716483 1621 2)) (QTree.node (QTree.leaf 717323 6079 2) (QTree.leaf 717679 3067 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 718169 8161 2) (QTree.leaf 718387 7043 2)) (QTree.node (QTree.leaf 718453 2851 2) (QTree.leaf 718807 10891 2))) (QTree.node (QTree.node (QTree.leaf 718931 4229 2) (QTree.leaf 719071 2179 2)) (QTree.node (QTree.leaf 719639 1031 2) (QTree.leaf 719717 7823 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 719753 8179 2) (QTree.leaf 720133 8573 2)) (QTree.node (QTree.leaf 720653 2689 2) (QTree.leaf 720931 3433 2))) (QTree.node (QTree.node (QTree.leaf 720971 4241 2) (QTree.leaf 720991 8011 2)) (QTree.node (QTree.leaf 721267 1321 2) (QTree.leaf 721333 6679 2))))))))
theorem qt_ok_8 : treeOk qt8 = true := by decide
def qt9 : QTree := QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 721381 1093 2) (QTree.leaf 721397 13873 2)) (QTree.node (QTree.leaf 721793 5639 2) (QTree.leaf 722411 5557 2))) (QTree.node (QTree.node (QTree.leaf 722663 5393 2) (QTree.leaf 722783 1277 2)) (QTree.node (QTree.leaf 722899 1217 2) (QTree.leaf 724433 2383 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 724651 4831 2) (QTree.leaf 725147 6841 2)) (QTree.node (QTree.leaf 725437 2239 2) (QTree.leaf 725723 3329 2))) (QTree.node (QTree.node (QTree.leaf 726893 7901 2) (QTree.leaf 726899 5119 2)) (QTree.node (QTree.leaf 727703 1259 2) (QTree.leaf 727729 15161 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 727847 1061 2) (QTree.leaf 727981 1103 2)) (QTree.node (QTree.leaf 728551 1619 2) (QTree.leaf 728731 2699 2))) (QTree.node (QTree.node (QTree.leaf 728947 13499 2) (QTree.leaf 728953 4339 2)) (QTree.node (QTree.leaf 729451 1621 2) (QTree.leaf 729613 1559 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 729679 3923 2) (QTree.leaf 730603 1097 2)) (QTree.node (QTree.leaf 730619 2269 2) (QTree.leaf 730727 1319 2))) (QTree.node (QTree.node (QTree.leaf 730901 7309 2) (QTree.leaf 731233 2539 2)) (QTree.node (QTree.leaf 731567 3023 2) (QTree.leaf 731737 10163 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 731821 12197 2) (QTree.leaf 731957 9631 2)) (QTree.node (QTree.leaf 732079 4519 2) (QTree.leaf 732133 6779 2))) (QTree.node (QTree.node (QTree.leaf 732713 1367 2) (QTree.leaf 732749 4951 2)) (QTree.node (QTree.leaf 732967 9397 2) (QTree.leaf 733919 5477 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 733937 6553 2) (QTree.leaf 734737 15307 2)) (QTree.node (QTree.leaf 734897 1997 2) (QTree.leaf 735187 6449 2))) (QTree.node (QTree.node (QTree.leaf 735439 1013 2) (QTree.leaf 735451 4903 2)) (QTree.node (QTree.leaf 735719 1019 2) (QTree.leaf 735809 11497 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 737207 4441 2) (QTree.leaf 737309 1289 2)) (QTree.node (QTree.leaf 737773 8783 2) (QTree.leaf 737843 7529 2))) (QTree.node (QTree.node (QTree.leaf 737887 5347 2) (QTree.leaf 738317 1409 2)) (QTree.node (QTree.leaf 738791 5683 2) (QTree.leaf 738889 1811 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 738977 3299 2) (QTree.leaf 739337 7109 2)) (QTree.node (QTree.leaf 739699 1091 2) (QTree.leaf 739943 3109 2))) (QTree.node (QTree.node (QTree.leaf 739951 4933 2) (QTree.leaf 740191 2243 2)) (QTree.node (QTree.leaf 740323 3739 2) (QTree.leaf 741101 7411 2))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 741229 3251 2) (QTree.leaf 741569 11587 2)) (QTree.node (QTree.leaf 741859 9511 2) (QTree.leaf 741883 2027 2))) (QTree.node (QTree.node (QTree.leaf 742193 4217 2) (QTree.leaf 742219 1201 2)) (QTree.node (QTree.leaf 742619 2459 2) (QTree.leaf 742759 1567 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 743881 6199 2) (QTree.leaf 743891 10627 2)) (QTree.node (QTree.leaf 743917 1319 2) (QTree.leaf 744071 2011 2))) (QTree.node (QTree.node (QTree.leaf 744559 4003 2) (QTree.leaf 744959 10067 2)) (QTree.node (QTree.leaf 745673 1123 2) (QTree.leaf 745697 3329 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 745939 1429 2) (QTree.leaf 746507 2939 2)) (QTree.node (QTree.leaf 747037 6917 2) (QTree.leaf 747811 1187 2))) (QTree.node (QTree.node (QTree.leaf 747863 2089 2) (QTree.leaf 748463 2617 2)) (QTree.node (QTree.leaf 748541 2879 2) (QTree.leaf 748807 3373 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 748987 1049 2) (QTree.leaf 749393 6691 2)) (QTree.node (QTree.leaf 749659 1373 2) (QTree.leaf 749803 7351 2))) (QTree.node (QTree.node (QTree.leaf 749843 10133 2) (QTree.leaf 749851 4999 2)) (QTree.node (QTree.leaf 749927 1459 2) (QTree.leaf 750137 2287 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 750151 1667 2) (QTree.leaf 750661 12511 2)) (QTree.node (QTree.leaf 750977 5867 2) (QTree.leaf 751631 6833 2))) (QTree.node (QTree.node (QTree.leaf 751759 2557 2) (QTree.leaf 752023 1019 2)) (QTree.node (QTree.leaf 752639 3517 2) (QTree.leaf 752867 12143 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 752881 3137 2) (QTree.leaf 753427 2203 2)) (QTree.node (QTree.leaf 753527 16381 2) (QTree.leaf 753803 2341 2))) (QTree.node (QTree.node (QTree.leaf 754037 1439 2) (QTree.leaf 754337 2143 2)) (QTree.node (QTree.leaf 754723 1823 2) (QTree.leaf 754973 1091 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 755809 7873 2) (QTree.leaf 755969 2953 2)) (QTree.node (QTree.leaf 755977 2423 2) (QTree.leaf 756253 3001 2))) (QTree.node (QTree.node (QTree.leaf 756293 2663 2) (QTree.leaf 756331 1483 2)) (QTree.node (QTree.leaf 756641 4729 2) (QTree.leaf 756971 1283 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 757327 1117 2) (QTree.leaf 757633 1973 2)) (QTree.node (QTree.leaf 757693 1619 2) (QTree.leaf 757711 8419 2))) (QTree.node (QTree.node (QTree.leaf 757763 9241 2) (QTree.leaf 758819 12239 2)) (QTree.node (QTree.leaf 758837 14593 2) (QTree.leaf 759961 2111 2)))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 760043 1297 2) (QTree.leaf 760723 6673 2)) (QTree.node (QTree.leaf 760769 11887 2) (QTree.leaf 760927 4091 2))) (QTree.node (QTree.node (QTree.leaf 761129 1069 2) (QTree.leaf 761351 15227 2)) (QTree.node (QTree.leaf 761777 1013 2) (QTree.leaf 762379 2083 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 762919 9781 2) (QTree.leaf 763223 13159 2)) (QTree.node (QTree.leaf 763619 1999 2) (QTree.leaf 763699 9791 2))) (QTree.node (QTree.node (QTree.leaf 763901 7639 2) (QTree.leaf 763907 2671 2)) (QTree.node (QTree.leaf 764809 2897 2) (QTree.leaf 765773 3907 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 765889 3989 2) (QTree.leaf 766333 3041 2)) (QTree.node (QTree.leaf 766639 14197 2) (QTree.leaf 766769 2819 2))) (QTree.node (QTree.node (QTree.leaf 766873 10651 2) (QTree.leaf 766901 7669 2)) (QTree.node (QTree.leaf 767357 4679 2) (QTree.leaf 767471 6977 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 767509 9137 2) (QTree.leaf 767831 1567 2)) (QTree.node (QTree.leaf 767863 1471 2) (QTree.leaf 768437 10111 2))) (QTree.node (QTree.node (QTree.leaf 768881 1373 2) (QTree.leaf 769597 1087 2)) (QTree.node (QTree.leaf 769663 4751 2) (QTree.leaf 769781 3499 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 770843 1997 2) (QTree.leaf 770929 16061 2)) (QTree.node (QTree.leaf 771289 4591 2) (QTree.leaf 771863 4241 2))) (QTree.node (QTree.node (QTree.leaf 771877 1021 2) (QTree.leaf 771889 1237 2)) (QTree.node (QTree.leaf 772127 2459 2) (QTree.leaf 772517 1279 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 772661 5519 2) (QTree.leaf 772853 1913 2)) (QTree.node (QTree.leaf 772909 2221 2) (QTree.leaf 773093 11369 2))) (QTree.node (QTree.node (QTree.leaf 773933 1013 2) (QTree.leaf 774491 1889 2)) (QTree.node (QTree.leaf 774511 2347 2) (QTree.leaf 774589 3797 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 774773 1777 2) (QTree.leaf 774931 1987 2)) (QTree.node (QTree.leaf 775361 2423 2) (QTree.leaf 775939 1637 2))) (QTree.node (QTree.node (QTree.leaf 775963 3919 2) (QTree.leaf 776099 13381 2)) (QTree.node (QTree.leaf 776143 1597 2) (QTree.leaf 776563 4463 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 776837 1237 2) (QTree.leaf 776899 14387 2)) (QTree.node (QTree.leaf 777389 1783 2) (QTree.leaf 778049 12157 2))) (QTree.node (QTree.node (QTree.leaf 778201 1297 2) (QTree.leaf 778847 2251 2)) (QTree.node (QTree.leaf 778871 1097 2) (QTree.leaf 778963 6833 2))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 779887 1171 2) (QTree.leaf 780817 16267 2)) (QTree.node (QTree.leaf 780961 1627 2) (QTree.leaf 780971 2693 2))) (QTree.node (QTree.node (QTree.leaf 781387 4201 2) (QTree.leaf 781799 8317 2)) (QTree.node (QTree.leaf 781853 2753 2) (QTree.leaf 781969 1481 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 782003 1583 2) (QTree.leaf 782581 13043 2)) (QTree.node (QTree.leaf 782911 8699 2) (QTree.leaf 783019 1061 2))) (QTree.node (QTree.node (QTree.leaf 783421 1187 2) (QTree.leaf 783599 1213 2)) (QTree.node (QTree.leaf 783953 3769 2) (QTree.leaf 784753 16349 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 784859 12659 2) (QTree.leaf 785627 5381 2)) (QTree.node (QTree.leaf 785801 3929 2) (QTree.leaf 785857 4093 2))) (QTree.node (QTree.node (QTree.leaf 785951 1429 2) (QTree.leaf 786701 7867 2)) (QTree.node (QTree.leaf 786889 3643 2) (QTree.leaf 786931 1543 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 787483 4861 2) (QTree.leaf 787747 7723 2)) (QTree.node (QTree.leaf 787939 3203 2) (QTree.leaf 788369 7039 2))) (QTree.node (QTree.node (QTree.leaf 788849 1049 2) (QTree.leaf 789673 2531 2)) (QTree.node (QTree.leaf 789851 15797 2) (QTree.leaf 789959 1321 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 790057 10973 2) (QTree.leaf 790199 5897 2)) (QTree.node (QTree.leaf 790271 6079 2) (QTree.leaf 790331 4649 2))) (QTree.node (QTree.node (QTree.leaf 791003 5903 2) (QTree.leaf 791387 8419 2)) (QTree.node (QTree.leaf 791933 6827 2) (QTree.leaf 792637 5081 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 792769 4129 2) (QTree.leaf 792797 4217 2)) (QTree.node (QTree.leaf 793519 1093 2) (QTree.leaf 793621 4409 2))) (QTree.node (QTree.node (QTree.leaf 793711 8819 2) (QTree.leaf 793733 3253 2)) (QTree.node (QTree.leaf 793789 2281 2) (QTree.leaf 794063 3931 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 794383 3079 2) (QTree.leaf 794471 1499 2)) (QTree.node (QTree.leaf 794473 4729 2) (QTree.leaf 794551 5297 2))) (QTree.node (QTree.node (QTree.leaf 795127 1489 2) (QTree.leaf 795799 14737 2)) (QTree.node (QTree.leaf 795937 8291 2) (QTree.leaf 795943 6317 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 796561 3319 2) (QTree.leaf 797567 5179 2)) (QTree.node (QTree.leaf 797591 1697 2) (QTree.leaf 798067 14779 2))) (QTree.node (QTree.node (QTree.leaf 798781 13313 2) (QTree.leaf 799417 3701 2)) (QTree.node (QTree.leaf 799441 3331 2) (QTree.leaf 799543 1033 2))))))))
theorem qt_ok_9 : treeOk qt9 = true := by decide
def qt10 : QTree := QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 799873 2083 2) (QTree.leaf 800351 16007 2)) (QTree.node (QTree.leaf 800693 4259 2) (QTree.leaf 800953 1451 2))) (QTree.node (QTree.node (QTree.leaf 801011 11443 2) (QTree.leaf 801833 1373 2)) (QTree.node (QTree.leaf 801949 9547 2) (QTree.leaf 802133 1579 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 802793 4363 2) (QTree.leaf 802913 2281 2)) (QTree.node (QTree.leaf 803087 12953 2) (QTree.leaf 803323 3433 2))) (QTree.node (QTree.node (QTree.leaf 803741 5741 2) (QTree.leaf 804511 1277 2)) (QTree.node (QTree.leaf 804689 2647 2) (QTree.leaf 804893 1663 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 804929 12577 2) (QTree.leaf 805153 8387 2)) (QTree.node (QTree.leaf 805967 2503 2) (QTree.leaf 806263 1619 2))) (QTree.node (QTree.node (QTree.leaf 806639 8231 2) (QTree.leaf 806941 4483 2)) (QTree.node (QTree.leaf 807731 1049 2) (QTree.leaf 807869 1453 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 807871 3847 2) (QTree.leaf 807973 6121 2)) (QTree.node (QTree.leaf 808679 1637 2) (QTree.leaf 809189 2273 2))) (QTree.node (QTree.node (QTree.leaf 809521 3373 2) (QTree.leaf 809603 1103 2)) (QTree.node (QTree.leaf 810053 3821 2) (QTree.leaf 810071 1373 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 810343 3463 2) (QTree.leaf 810361 2251 2)) (QTree.node (QTree.leaf 810487 5003 2) (QTree.leaf 810893 5479 2))) (QTree.node (QTree.node (QTree.leaf 810973 2503 2) (QTree.leaf 811519 4363 2)) (QTree.node (QTree.leaf 811583 9437 2) (QTree.leaf 812519 8291 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 812711 1213 2) (QTree.leaf 812717 1021 2)) (QTree.node (QTree.leaf 813251 3253 2) (QTree.leaf 813529 11299 2))) (QTree.node (QTree.node (QTree.leaf 814013 1867 2) (QTree.leaf 814019 1153 2)) (QTree.node (QTree.leaf 814577 1039 2) (QTree.leaf 814601 4073 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 814789 1741 2) (QTree.leaf 814823 7687 2)) (QTree.node (QTree.leaf 814883 1931 2) (QTree.leaf 814949 10723 2))) (QTree.node (QTree.node (QTree.leaf 815819 9949 2) (QTree.leaf 815977 1619 2)) (QTree.node (QTree.leaf 816427 1163 2) (QTree.leaf 816691 3889 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 816859 2161 2) (QTree.leaf 816917 1559 2)) (QTree.node (QTree.leaf 817147 4127 2) (QTree.leaf 817913 5381 2))) (QTree.node (QTree.node (QTree.leaf 818399 1193 2) (QTree.leaf 818821 4549 2)) (QTree.node (QTree.leaf 819131 6301 2) (QTree.leaf 819271 9103 2))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 819787 12421 2) (QTree.leaf 819827 1889 2)) (QTree.node (QTree.leaf 819899 3761 2) (QTree.leaf 820073 9319 2))) (QTree.node (QTree.node (QTree.leaf 820177 2441 2) (QTree.leaf 820429 9767 2)) (QTree.node (QTree.leaf 820793 14657 2) (QTree.leaf 821477 5009 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 821803 4723 2) (QTree.leaf 822631 1613 2)) (QTree.node (QTree.leaf 822889 1039 2) (QTree.leaf 823399 3709 2))) (QTree.node (QTree.node (QTree.leaf 823747 1783 2) (QTree.leaf 823843 1237 2)) (QTree.node (QTree.leaf 824939 6991 2) (QTree.leaf 825689 3559 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 825947 3413 2) (QTree.leaf 825961 6883 2)) (QTree.node (QTree.leaf 826039 5099 2) (QTree.leaf 826129 5737 2))) (QTree.node (QTree.node (QTree.leaf 826717 6263 2) (QTree.leaf 826753 2153 2)) (QTree.node (QTree.leaf 826831 9187 2) (QTree.leaf 827041 1723 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 827417 1753 2) (QTree.leaf 827929 3833 2)) (QTree.node (QTree.leaf 828547 8123 2) (QTree.leaf 828701 8287 2))) (QTree.node (QTree.node (QTree.leaf 828703 6577 2) (QTree.leaf 828721 1151 2)) (QTree.node (QTree.leaf 828811 9209 2) (QTree.leaf 829319 1601 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 830359 15377 2) (QTree.leaf 830923 1753 2)) (QTree.node (QTree.leaf 831091 2131 2) (QTree.leaf 831529 11549 2))) (QTree.node (QTree.node (QTree.leaf 831631 1459 2) (QTree.leaf 831913 2039 2)) (QTree.node (QTree.leaf 832253 12239 2) (QTree.leaf 832309 1613 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 832483 6607 2) (QTree.leaf 832721 1487 2)) (QTree.node (QTree.leaf 832747 2953 2) (QTree.leaf 832763 3499 2))) (QTree.node (QTree.node (QTree.leaf 833101 2777 2) (QTree.leaf 833821 1069 2)) (QTree.node (QTree.leaf 833897 14891 2) (QTree.leaf 833933 1723 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 834593 2371 2) (QTree.leaf 834611 11923 2)) (QTree.node (QTree.leaf 834653 2293 2) (QTree.leaf 834787 5153 2))) (QTree.node (QTree.node (QTree.leaf 834947 2593 2) (QTree.leaf 835099 12653 2)) (QTree.node (QTree.leaf 835511 6427 2) (QTree.leaf 835721 1229 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 835897 1201 2) (QTree.leaf 836477 7211 2)) (QTree.node (QTree.leaf 836569 1291 2) (QTree.leaf 836713 11621 2))) (QTree.node (QTree.node (QTree.leaf 836863 10729 2) (QTree.leaf 838969 2689 2)) (QTree.node (QTree.leaf 839653 6361 2) (QTree.leaf 839921 10499 2)))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 839963 9767 2) (QTree.leaf 840863 1033 2)) (QTree.node (QTree.leaf 841397 11071 2) (QTree.leaf 841549 3691 2))) (QTree.node (QTree.node (QTree.leaf 841931 1427 2) (QTree.leaf 842489 1987 2)) (QTree.node (QTree.leaf 842507 8597 2) (QTree.leaf 843679 4261 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 843797 1093 2) (QTree.leaf 844141 1279 2)) (QTree.node (QTree.leaf 844153 2069 2) (QTree.leaf 844777 3911 2))) (QTree.node (QTree.node (QTree.leaf 844927 2657 2) (QTree.leaf 845303 11423 2)) (QTree.node (QTree.leaf 845567 3329 2) (QTree.leaf 845653 3709 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 845683 8291 2) (QTree.leaf 845849 4597 2)) (QTree.node (QTree.leaf 845951 2417 2) (QTree.leaf 846457 2713 2))) (QTree.node (QTree.node (QTree.leaf 846667 15679 2) (QTree.leaf 847549 1811 2)) (QTree.node (QTree.leaf 847937 13249 2) (QTree.leaf 847949 3593 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 848779 2887 2) (QTree.leaf 848791 9431 2)) (QTree.node (QTree.leaf 848843 13691 2) (QTree.leaf 848851 5659 2))) (QTree.node (QTree.node (QTree.leaf 849049 2081 2) (QTree.leaf 849593 6247 2)) (QTree.node (QTree.leaf 849943 2053 2) (QTree.leaf 850849 8863 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 850973 11197 2) (QTree.leaf 851171 1811 2)) (QTree.node (QTree.leaf 851231 3701 2) (QTree.leaf 851899 3463 2))) (QTree.node (QTree.node (QTree.leaf 852799 1597 2) (QTree.leaf 853211 2081 2)) (QTree.node (QTree.leaf 853477 5471 2) (QTree.leaf 853687 15809 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 854047 2791 2) (QTree.leaf 854333 1559 2)) (QTree.node (QTree.leaf 854771 12211 2) (QTree.leaf 854869 10177 2))) (QTree.node (QTree.node (QTree.leaf 854899 12953 2) (QTree.leaf 854957 9293 2)) (QTree.node (QTree.leaf 855721 2377 2) (QTree.leaf 855733 2459 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 855919 6793 2) (QTree.leaf 855947 4703 2)) (QTree.node (QTree.leaf 856343 4157 2) (QTree.leaf 857009 1847 2))) (QTree.node (QTree.node (QTree.leaf 857137 2551 2) (QTree.leaf 857431 1361 2)) (QTree.node (QTree.leaf 857867 1669 2) (QTree.leaf 858149 3517 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 858479 1237 2) (QTree.leaf 858527 2179 2)) (QTree.node (QTree.leaf 858821 1867 2) (QTree.leaf 858953 5651 2))) (QTree.node (QTree.node (QTree.leaf 858961 1193 2) (QTree.leaf 859081 7159 2)) (QTree.node (QTree.leaf 859093 5507 2) (QTree.leaf 859801 1433 2))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 859913 2287 2) (QTree.leaf 859919 4831 2)) (QTree.node (QTree.leaf 860599 15937 2) (QTree.leaf 860753 2339 2))) (QTree.node (QTree.node (QTree.leaf 861353 1607 2) (QTree.leaf 861761 2693 2)) (QTree.node (QTree.leaf 862397 5827 2) (QTree.leaf 862483 4637 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 862811 6637 2) (QTree.leaf 863251 1151 2)) (QTree.node (QTree.leaf 863537 1741 2) (QTree.leaf 863897 9817 2))) (QTree.node (QTree.node (QTree.leaf 864251 3457 2) (QTree.leaf 865327 1873 2)) (QTree.node (QTree.leaf 865783 16033 2) (QTree.leaf 865817 15461 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 865859 2689 2) (QTree.leaf 866513 1747 2)) (QTree.node (QTree.leaf 866909 4423 2) (QTree.leaf 867079 16057 2))) (QTree.node (QTree.node (QTree.leaf 867553 1291 2) (QTree.leaf 867619 16067 2)) (QTree.node (QTree.leaf 867653 9431 2) (QTree.leaf 867871 9643 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 868583 3037 2) (QTree.leaf 868817 4177 2)) (QTree.node (QTree.leaf 868937 2311 2) (QTree.leaf 868951 1931 2))) (QTree.node (QTree.node (QTree.leaf 869683 13177 2) (QTree.leaf 869753 8363 2)) (QTree.node (QTree.leaf 870731 1777 2) (QTree.leaf 870833 1471 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 870901 2903 2) (QTree.leaf 870907 3923 2)) (QTree.node (QTree.leaf 870929 1877 2) (QTree.leaf 871303 7643 2))) (QTree.node (QTree.node (QTree.leaf 871571 12451 2) (QTree.leaf 871817 9907 2)) (QTree.node (QTree.leaf 871901 8719 2) (QTree.leaf 871963 1597 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 872387 11789 2) (QTree.leaf 872737 9091 2)) (QTree.node (QTree.leaf 873529 2141 2) (QTree.leaf 873709 6619 2))) (QTree.node (QTree.node (QTree.leaf 873787 1063 2) (QTree.leaf 873913 2801 2)) (QTree.node (QTree.leaf 874739 1663 2) (QTree.leaf 874957 4289 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 875629 1871 2) (QTree.leaf 875821 1327 2)) (QTree.node (QTree.leaf 875851 5839 2) (QTree.leaf 876019 1021 2))) (QTree.node (QTree.node (QTree.leaf 876349 2213 2) (QTree.leaf 876373 10433 2)) (QTree.node (QTree.leaf 876529 2029 2) (QTree.leaf 876619 1571 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 876871 9743 2) (QTree.leaf 877321 2437 2)) (QTree.node (QTree.leaf 877621 14627 2) (QTree.leaf 877949 12911 2))) (QTree.node (QTree.node (QTree.leaf 878893 10463 2) (QTree.leaf 879371 1871 2)) (QTree.node (QTree.leaf 879413 2017 2) (QTree.leaf 879457 9161 2))))))))
theorem qt_ok_10 : treeOk qt10 = true := by decide
def qt11 : QTree := QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 880007 1753 2) (QTree.leaf 880109 3607 2)) (QTree.node (QTree.leaf 880513 2293 2) (QTree.leaf 880661 4003 2))) (QTree.node (QTree.node (QTree.leaf 880793 10009 2) (QTree.leaf 880949 1949 2)) (QTree.node (QTree.leaf 881141 3389 2) (QTree.leaf 881473 4591 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 882587 15217 2) (QTree.leaf 882599 11927 2)) (QTree.node (QTree.leaf 882863 6047 2) (QTree.leaf 883279 1487 2))) (QTree.node (QTree.node (QTree.leaf 883627 8663 2) (QTree.leaf 883691 4651 2)) (QTree.node (QTree.leaf 883969 1151 2) (QTree.leaf 884267 6599 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 884717 1663 2) (QTree.leaf 884951 1609 2)) (QTree.node (QTree.leaf 885403 7027 2) (QTree.leaf 885503 1187 2))) (QTree.node (QTree.node (QTree.leaf 885971 4663 2) (QTree.leaf 886339 1201 2)) (QTree.node (QTree.leaf 886549 5683 2) (QTree.leaf 886807 2593 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 886909 6719 2) (QTree.leaf 887717 7159 2)) (QTree.node (QTree.leaf 887849 8537 2) (QTree.leaf 887903 14321 2))) (QTree.node (QTree.node (QTree.leaf 887911 1741 2) (QTree.leaf 887947 7789 2)) (QTree.node (QTree.leaf 888389 5417 2) (QTree.leaf 888761 1307 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 888793 1277 2) (QTree.leaf 888799 3613 2)) (QTree.node (QTree.leaf 889237 1453 2) (QTree.leaf 889271 5231 2))) (QTree.node (QTree.node (QTree.leaf 889597 8237 2) (QTree.leaf 889673 15887 2)) (QTree.node (QTree.leaf 889963 6449 2) (QTree.leaf 890597 1871 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 890843 2111 2) (QTree.leaf 890963 5639 2)) (QTree.node (QTree.leaf 891017 2273 2) (QTree.leaf 891593 8573 2))) (QTree.node (QTree.node (QTree.leaf 891797 1973 2) (QTree.leaf 891859 13513 2)) (QTree.node (QTree.leaf 892663 4021 2) (QTree.leaf 892817 1361 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 893359 1601 2) (QTree.leaf 893407 2441 2)) (QTree.node (QTree.leaf 893681 11171 2) (QTree.leaf 893821 14897 2))) (QTree.node (QTree.node (QTree.leaf 894419 2203 2) (QTree.leaf 894793 1621 2)) (QTree.node (QTree.leaf 895463 15439 2) (QTree.leaf 895579 5147 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 896299 11491 2) (QTree.leaf 896803 1091 2)) (QTree.node (QTree.leaf 896879 6143 2) (QTree.leaf 897691 1301 2))) (QTree.node (QTree.node (QTree.leaf 897907 8803 2) (QTree.leaf 898439 2129 2)) (QTree.node (QTree.leaf 898553 6607 2) (QTree.leaf 898853 11827 2))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 899687 4127 2) (QTree.leaf 899881 7499 2)) (QTree.node (QTree.leaf 899893 3571 2) (QTree.leaf 900673 4691 2))) (QTree.node (QTree.node (QTree.leaf 900773 9791 2) (QTree.leaf 900797 1019 2)) (QTree.node (QTree.leaf 900917 2851 2) (QTree.leaf 900929 2011 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 901427 10993 2) (QTree.leaf 901751 3607 2)) (QTree.node (QTree.leaf 901937 8053 2) (QTree.leaf 902611 3343 2))) (QTree.node (QTree.node (QTree.leaf 902849 14107 2) (QTree.leaf 902977 4703 2)) (QTree.node (QTree.leaf 903251 3613 2) (QTree.leaf 903443 2293 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 903691 3347 2) (QTree.leaf 903919 1907 2)) (QTree.node (QTree.leaf 904441 7537 2) (QTree.leaf 904601 4523 2))) (QTree.node (QTree.node (QTree.leaf 904679 4003 2) (QTree.leaf 904879 1289 2)) (QTree.node (QTree.leaf 905897 6661 2) (QTree.leaf 905909 6121 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 906029 2729 2) (QTree.leaf 906403 3083 2)) (QTree.node (QTree.leaf 906601 1511 2) (QTree.leaf 906673 1453 2))) (QTree.node (QTree.node (QTree.leaf 906869 1187 2) (QTree.leaf 906901 3023 2)) (QTree.node (QTree.leaf 907469 7823 2) (QTree.leaf 907561 2521 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 907811 3947 2) (QTree.leaf 907969 4729 2)) (QTree.node (QTree.leaf 908441 1747 2) (QTree.leaf 908807 11083 2))) (QTree.node (QTree.node (QTree.leaf 908927 1373 2) (QTree.leaf 909463 3697 2)) (QTree.node (QTree.leaf 909631 1123 2) (QTree.leaf 909977 6691 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 910631 13009 2) (QTree.leaf 910853 3733 2)) (QTree.node (QTree.leaf 911101 3037 2) (QTree.leaf 911357 3209 2))) (QTree.node (QTree.node (QTree.leaf 911783 6421 2) (QTree.leaf 911839 1831 2)) (QTree.node (QTree.leaf 911851 6079 2) (QTree.leaf 911959 4903 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 912167 15727 2) (QTree.leaf 912839 4519 2)) (QTree.node (QTree.leaf 912941 6521 2) (QTree.leaf 912959 1613 2))) (QTree.node (QTree.node (QTree.leaf 912991 2341 2) (QTree.leaf 913447 1637 2)) (QTree.node (QTree.leaf 913579 3541 2) (QTree.leaf 913907 2251 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 914047 3109 2) (QTree.leaf 914239 3907 2)) (QTree.node (QTree.leaf 914561 1429 2) (QTree.leaf 914813 12037 2))) (QTree.node (QTree.node (QTree.leaf 915259 1481 2) (QTree.leaf 915947 8641 2)) (QTree.node (QTree.leaf 915973 2063 2) (QTree.leaf 916463 1783 2)))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 916781 1993 2) (QTree.leaf 917209 12739 2)) (QTree.node (QTree.leaf 917251 1223 2) (QTree.leaf 917363 10667 2))) (QTree.node (QTree.node (QTree.leaf 917713 6373 2) (QTree.leaf 917831 5399 2)) (QTree.node (QTree.leaf 917951 1669 2) (QTree.leaf 918793 1823 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 918947 9377 2) (QTree.leaf 918989 1427 2)) (QTree.node (QTree.leaf 919409 8209 2) (QTree.leaf 919903 1103 2))) (QTree.node (QTree.node (QTree.leaf 919937 7187 2) (QTree.leaf 919949 2371 2)) (QTree.node (QTree.leaf 919951 6133 2) (QTree.leaf 920653 4513 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 921703 6679 2) (QTree.leaf 921751 1229 2)) (QTree.node (QTree.leaf 921787 2293 2) (QTree.leaf 922739 2549 2))) (QTree.node (QTree.node (QTree.leaf 922813 6991 2) (QTree.leaf 923371 4397 2)) (QTree.node (QTree.leaf 923599 3947 2) (QTree.leaf 923773 3347 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 923809 9623 2) (QTree.leaf 923849 6793 2)) (QTree.node (QTree.leaf 923971 1621 2) (QTree.leaf 924101 9241 2))) (QTree.node (QTree.node (QTree.leaf 924241 3851 2) (QTree.leaf 924281 3301 2)) (QTree.node (QTree.leaf 924773 4919 2) (QTree.leaf 924967 2447 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 925843 6709 2) (QTree.leaf 925937 5261 2)) (QTree.node (QTree.leaf 925949 2789 2) (QTree.leaf 925961 3307 2))) (QTree.node (QTree.node (QTree.leaf 926747 9859 2) (QTree.leaf 926803 1907 2)) (QTree.node (QTree.leaf 927847 2713 2) (QTree.leaf 927967 11897 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 928547 4339 2) (QTree.leaf 928819 4691 2)) (QTree.node (QTree.leaf 928903 11909 2) (QTree.leaf 929791 10331 2))) (QTree.node (QTree.node (QTree.leaf 929843 4793 2) (QTree.leaf 929963 1031 2)) (QTree.node (QTree.leaf 930379 5347 2) (QTree.leaf 930637 1231 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 930749 2557 2) (QTree.leaf 931709 1429 2)) (QTree.node (QTree.leaf 931943 3851 2) (QTree.leaf 932003 16069 2))) (QTree.node (QTree.node (QTree.leaf 932447 7643 2) (QTree.leaf 932579 1951 2)) (QTree.node (QTree.leaf 932647 1087 2) (QTree.leaf 932927 1193 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 932963 2417 2) (QTree.leaf 933221 1609 2)) (QTree.node (QTree.leaf 933739 11971 2) (QTree.leaf 933853 1319 2))) (QTree.node (QTree.node (QTree.leaf 933953 14593 2) (QTree.leaf 934763 1447 2)) (QTree.node (QTree.leaf 934907 1553 2) (QTree.leaf 934919 6977 2))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 935813 1307 2) (QTree.leaf 935903 2239 2)) (QTree.node (QTree.leaf 935971 4457 2) (QTree.leaf 936437 1213 2))) (QTree.node (QTree.node (QTree.leaf 936967 8219 2) (QTree.leaf 937127 2011 2)) (QTree.node (QTree.leaf 937463 9973 2) (QTree.leaf 937681 3907 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 938017 3257 2) (QTree.leaf 938747 3583 2)) (QTree.node (QTree.leaf 939713 14683 2) (QTree.leaf 939773 2281 2))) (QTree.node (QTree.node (QTree.leaf 939923 2017 2) (QTree.leaf 939973 7121 2)) (QTree.node (QTree.leaf 940279 2339 2) (QTree.leaf 940949 3511 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 940957 4127 2) (QTree.leaf 941903 2131 2)) (QTree.node (QTree.leaf 941947 4243 2) (QTree.leaf 941971 1847 2))) (QTree.node (QTree.node (QTree.leaf 941981 3623 2) (QTree.leaf 942061 2243 2)) (QTree.node (QTree.leaf 942091 1013 2) (QTree.leaf 942661 5237 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 942749 1117 2) (QTree.leaf 942859 1069 2)) (QTree.node (QTree.leaf 942869 3229 2) (QTree.leaf 943763 7043 2))) (QTree.node (QTree.node (QTree.leaf 943799 1051 2) (QTree.leaf 944393 1217 2)) (QTree.node (QTree.leaf 944857 1193 2) (QTree.leaf 944897 3691 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 945883 7507 2) (QTree.leaf 945937 6569 2)) (QTree.node (QTree.leaf 945943 4261 2) (QTree.leaf 945949 4637 2))) (QTree.node (QTree.node (QTree.leaf 945961 7883 2) (QTree.leaf 946487 10069 2)) (QTree.node (QTree.leaf 946607 3613 2) (QTree.leaf 946873 13151 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 947357 1453 2) (QTree.leaf 947411 5573 2)) (QTree.node (QTree.leaf 947803 3361 2) (QTree.leaf 947911 1663 2))) (QTree.node (QTree.node (QTree.leaf 948349 2927 2) (QTree.leaf 948929 14827 2)) (QTree.node (QTree.leaf 949303 2293 2) (QTree.leaf 949381 15823 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 949423 2003 2) (QTree.leaf 949789 3769 2)) (QTree.node (QTree.leaf 950447 2341 2) (QTree.leaf 950819 3929 2))) (QTree.node (QTree.node (QTree.leaf 950959 2297 2) (QTree.leaf 951791 13597 2)) (QTree.node (QTree.leaf 951803 7103 2) (QTree.leaf 952823 2819 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 952937 5179 2) (QTree.leaf 953333 5813 2)) (QTree.node (QTree.leaf 953399 1523 2) (QTree.leaf 953941 1223 2))) (QTree.node (QTree.node (QTree.leaf 954491 3079 2) (QTree.leaf 954649 13259 2)) (QTree.node (QTree.leaf 954743 9007 2) (QTree.leaf 954911 8681 2))))))))
theorem qt_ok_11 : treeOk qt11 = true := by decide
def qt12 : QTree := QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 954929 4591 2) (QTree.leaf 954979 8377 2)) (QTree.node (QTree.leaf 955939 1489 2) (QTree.leaf 955951 6373 2))) (QTree.node (QTree.node (QTree.leaf 955967 2287 2) (QTree.leaf 956387 1223 2)) (QTree.node (QTree.leaf 956699 2053 2) (QTree.leaf 956723 1187 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 956999 4021 2) (QTree.leaf 957751 1277 2)) (QTree.node (QTree.leaf 957769 5701 2) (QTree.leaf 957811 4561 2))) (QTree.node (QTree.node (QTree.leaf 958123 1613 2) (QTree.leaf 958897 6659 2)) (QTree.node (QTree.leaf 958963 6949 2) (QTree.leaf 958967 12959 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 959801 4799 2) (QTree.leaf 959941 5333 2)) (QTree.node (QTree.leaf 960709 11437 2) (QTree.leaf 960737 4289 2))) (QTree.node (QTree.node (QTree.leaf 960763 14557 2) (QTree.leaf 960977 3533 2)) (QTree.node (QTree.leaf 961657 2357 2) (QTree.leaf 961783 1021 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 961817 1103 2) (QTree.leaf 961957 2969 2)) (QTree.node (QTree.leaf 962617 2111 2) (QTree.leaf 962807 1949 2))) (QTree.node (QTree.node (QTree.leaf 962861 1553 2) (QTree.leaf 962959 8447 2)) (QTree.node (QTree.leaf 963659 3517 2) (QTree.leaf 963707 8167 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 963761 1721 2) (QTree.leaf 963847 1373 2)) (QTree.node (QTree.leaf 963877 1709 2) (QTree.leaf 964793 1453 2))) (QTree.node (QTree.node (QTree.leaf 964973 12697 2) (QTree.leaf 965429 12703 2)) (QTree.node (QTree.leaf 965611 10729 2) (QTree.leaf 965857 10061 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 966751 1289 2) (QTree.leaf 967361 3023 2)) (QTree.node (QTree.leaf 967397 3313 2) (QTree.leaf 967753 13441 2))) (QTree.node (QTree.node (QTree.leaf 967903 12409 2) (QTree.leaf 968663 8209 2)) (QTree.node (QTree.leaf 968819 4703 2) (QTree.leaf 968917 6211 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 969533 12757 2) (QTree.leaf 969593 9323 2)) (QTree.node (QTree.leaf 969719 6829 2) (QTree.leaf 969907 3299 2))) (QTree.node (QTree.node (QTree.leaf 969923 5449 2) (QTree.leaf 970351 6469 2)) (QTree.node (QTree.leaf 970603 1949 2) (QTree.leaf 970829 1489 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 970969 1759 2) (QTree.leaf 971143 9521 2)) (QTree.node (QTree.leaf 971921 12149 2) (QTree.leaf 972581 6947 2))) (QTree.node (QTree.node (QTree.leaf 972827 1213 2) (QTree.leaf 972847 1103 2)) (QTree.node (QTree.leaf 973459 2003 2) (QTree.leaf 973813 11593 2))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 973891 3607 2) (QTree.leaf 973901 9739 2)) (QTree.node (QTree.leaf 974189 10589 2) (QTree.leaf 974473 2137 2))) (QTree.node (QTree.node (QTree.leaf 974761 8123 2) (QTree.leaf 974957 1093 2)) (QTree.node (QTree.leaf 974969 2593 2) (QTree.leaf 975439 1153 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 975629 1277 2) (QTree.leaf 975901 3253 2)) (QTree.node (QTree.leaf 975941 6971 2) (QTree.leaf 976009 3697 2))) (QTree.node (QTree.node (QTree.leaf 976127 1087 2) (QTree.leaf 976933 2467 2)) (QTree.node (QTree.leaf 977323 8573 2) (QTree.leaf 977927 15773 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 977971 4657 2) (QTree.leaf 978683 2459 2)) (QTree.node (QTree.leaf 978973 3547 2) (QTree.leaf 979949 14411 2))) (QTree.node (QTree.node (QTree.leaf 980417 15319 2) (QTree.leaf 980423 1481 2)) (QTree.node (QTree.leaf 980449 1459 2) (QTree.leaf 980587 6053 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 980893 2477 2) (QTree.leaf 981797 2383 2)) (QTree.node (QTree.leaf 981919 7793 2) (QTree.leaf 981979 2683 2))) (QTree.node (QTree.node (QTree.leaf 982321 4093 2) (QTree.leaf 982573 2213 2)) (QTree.node (QTree.leaf 982931 7561 2) (QTree.leaf 983429 5231 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 983803 7129 2) (QTree.leaf 983951 1789 2)) (QTree.node (QTree.leaf 984397 11719 2) (QTree.leaf 984413 1721 2))) (QTree.node (QTree.node (QTree.leaf 984539 1259 2) (QTree.leaf 984667 5659 2)) (QTree.node (QTree.leaf 984707 4517 2) (QTree.leaf 985483 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 985741 2347 2) (QTree.leaf 985937 8803 2)) (QTree.node (QTree.leaf 986779 4217 2) (QTree.leaf 987533 2713 2))) (QTree.node (QTree.node (QTree.leaf 987941 1051 2) (QTree.leaf 987971 3187 2)) (QTree.node (QTree.leaf 988837 4337 2) (QTree.leaf 989119 1409 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 989341 1499 2) (QTree.leaf 989743 12689 2)) (QTree.node (QTree.leaf 989929 4583 2) (QTree.leaf 990211 2539 2))) (QTree.node (QTree.node (QTree.leaf 990487 1123 2) (QTree.leaf 990643 4027 2)) (QTree.node (QTree.leaf 990953 1277 2) (QTree.leaf 991541 4507 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 991751 3967 2) (QTree.leaf 991889 1319 2)) (QTree.node (QTree.leaf 992371 1741 2) (QTree.leaf 992857 1009 2))) (QTree.node (QTree.node (QTree.leaf 993233 2699 2) (QTree.leaf 993611 1483 2)) (QTree.node (QTree.leaf 993781 5521 2) (QTree.leaf 994181 4519 2)))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 994247 1051 2) (QTree.leaf 994453 1049 2)) (QTree.node (QTree.leaf 994901 9949 2) (QTree.leaf 994963 1193 2))) (QTree.node (QTree.node (QTree.leaf 995447 9391 2) (QTree.leaf 995713 2593 2)) (QTree.node (QTree.leaf 996857 2543 2) (QTree.leaf 996899 2297 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 996953 11329 2) (QTree.leaf 997357 4889 2)) (QTree.node (QTree.leaf 997511 4337 2) (QTree.leaf 997879 1033 2))) (QTree.node (QTree.node (QTree.leaf 997933 6397 2) (QTree.leaf 998947 1423 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))))))
theorem qt_ok_12 : treeOk qt12 = true := by decide
def qt13 : QTree := QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))))))
theorem qt_ok_13 : treeOk qt13 = true := by decide
def qt14 : QTree := QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))))))
theorem qt_ok_14 : treeOk qt14 = true := by decide
def qt15 : QTree := QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))) (QTree.node (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)))) (QTree.node (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))) (QTree.node (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2)) (QTree.node (QTree.leaf 16529 1033 2) (QTree.leaf 16529 1033 2))))))))
theorem qt_ok_15 : treeOk qt15 = true := by decide
def qTree : QTree := QTree.node (QTree.node (QTree.node (QTree.node (qt0) (qt1)) (QTree.node (qt2) (qt3))) (QTree.node (QTree.node (qt4) (qt5)) (QTree.node (qt6) (qt7)))) (QTree.node (QTree.node (QTree.node (qt8) (qt9)) (QTree.node (qt10) (qt11))) (QTree.node (QTree.node (qt12) (qt13)) (QTree.node (qt14) (qt15))))
theorem qTree_ok : treeOk qTree = true := by
  simp only [qTree, treeOk, qt_ok_0, qt_ok_1, qt_ok_2, qt_ok_3, qt_ok_4, qt_ok_5, qt_ok_6, qt_ok_7, qt_ok_8, qt_ok_9, qt_ok_10, qt_ok_11, qt_ok_12, qt_ok_13, qt_ok_14, qt_ok_15, Bool.and_self]

def validQ (B q : Nat) : Bool :=
  Nat.ble 3 q && Nat.mod q 2 == 1 && Nat.ble 23 (B - q) && Nat.ble (B - q) 15384

def covQ (B q : Nat) : Nat :=
  (oddMask >>> ((B - 10 - q - 1) / 2)) ||| (oddMask >>> ((B - 20 - q - 1) / 2))

def covList (B : Nat) (qs : List Nat) : Nat :=
  qs.foldl (fun acc q => if validQ B q then acc ||| covQ B q else acc) 0

def coversBlock (B : Nat) (qs : List Nat) : Bool :=
  let c := covList B qs
  ((c &&& mask250) == mask250) && (((c >>> 250) &&& mask250) == mask250)

theorem testBit_covList {B i : Nat} (qs : List Nat) (init : Nat)
    (h : Nat.testBit (qs.foldl (fun acc q => if validQ B q then acc ||| covQ B q else acc) init) i = true) :
    Nat.testBit init i = true ∨ ∃ q ∈ qs, validQ B q = true ∧ Nat.testBit (covQ B q) i = true := by
  induction qs generalizing init with
  | nil => left; exact h
  | cons q tl ih =>
    dsimp only [List.foldl] at h
    rcases ih _ h with hinit | ⟨q', hmem, hv, hbit⟩
    · by_cases hqv : validQ B q = true
      · rw [if_pos hqv, Nat.testBit_lor] at hinit
        rcases Bool.or_eq_true_iff.mp hinit with h1 | h2
        · left; exact h1
        · right; exact ⟨q, List.mem_cons_self, hqv, h2⟩
      · have hqv_f : validQ B q = false := Bool.eq_false_iff.mpr hqv
        rw [if_neg (by simp [hqv_f])] at hinit
        left; exact hinit
    · right; exact ⟨q', List.mem_cons_of_mem q hmem, hv, hbit⟩

theorem coversBlock_sound {B x1 : Nat} {qs : List Nat}
    (hB_ev : Nat.mod B 2 = 0) (hx1_ev : Even x1)
    (hx_lo : B ≤ x1) (hx_hi : x1 < B + 1000)
    (hqs_prime : ∀ q ∈ qs, Nat.Prime q)
    (hcov : coversBlock B qs = true) :
    ∃ x5 ≤ x1, Nat.Prime x5 ∧ (Nat.Prime (x1 - 10 - x5) ∨ Nat.Prime (x1 - 20 - x5)) := by
  have hx1_mod : Nat.mod x1 2 = 0 := by
    rcases hx1_ev with ⟨m, hm⟩
    have hmx := natMod_eq (a := x1) (b := 2) (by decide)
    omega
  have hB2 := natMod_eq (a := B) (b := 2) (by decide)
  have hx2 := natMod_eq (a := x1) (b := 2) (by decide)
  have hxB2 := natMod_eq (a := x1 - B) (b := 2) (by decide)
  let i := (x1 - B) / 2
  have hi_lt : i < 500 := by omega
  have hx1_eq : x1 = B + 2 * i := by omega
  simp only [coversBlock, Bool.and_eq_true, beq_iff_eq] at hcov
  have hbit_c : Nat.testBit (covList B qs) i = true := by
    by_cases hi250 : i < 250
    · have h1 := congrArg (fun n => Nat.testBit n i) hcov.1
      rw [Nat.testBit_land, mask250_bit hi250] at h1
      simpa using h1
    · have hi2 : i - 250 < 250 := by omega
      have h1 := congrArg (fun n => Nat.testBit n (i - 250)) hcov.2
      rw [Nat.testBit_land, Nat.testBit_shiftRight, mask250_bit hi2] at h1
      have hadd : 250 + (i - 250) = i := by omega
      rw [hadd] at h1
      simpa using h1
  rcases testBit_covList qs 0 hbit_c with h0 | ⟨q, hq_mem, hq_val, hq_bit⟩
  · simp at h0
  · simp only [validQ, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hq_val
    rcases hq_val with ⟨⟨⟨hq3, hq_odd⟩, h23⟩, h15384⟩
    have hq2 := natMod_eq (a := q) (b := 2) (by decide)
    have hbq10 := natMod_eq (a := B - 10 - q - 1) (b := 2) (by decide)
    have hbq20 := natMod_eq (a := B - 20 - q - 1) (b := 2) (by decide)
    have hq_le : q ≤ x1 := by omega
    refine ⟨q, hq_le, hqs_prime q hq_mem, ?_⟩
    dsimp only [covQ] at hq_bit
    rw [Nat.testBit_lor, Nat.testBit_shiftRight, Nat.testBit_shiftRight] at hq_bit
    rcases Bool.or_eq_true_iff.mp hq_bit with h1 | h2
    · left
      have hk_lt : (B - 10 - q - 1) / 2 + i < 8192 := by omega
      have hk_eq : 2 * ((B - 10 - q - 1) / 2 + i) + 1 = x1 - 10 - q := by omega
      exact hk_eq ▸ oddMask_prime hk_lt h1
    · right
      have hk_lt : (B - 20 - q - 1) / 2 + i < 8192 := by omega
      have hk_eq : 2 * ((B - 20 - q - 1) / 2 + i) + 1 = x1 - 20 - q := by omega
      exact hk_eq ▸ oddMask_prime hk_lt h2

def checkTiny (k : Nat) : Bool :=
  let x1 := 24 + 2 * k
  tinyQs.any (fun q => Nat.ble (q + 13) x1 && Nat.testBit oddMask ((x1 - 10 - q - 1) / 2))

theorem tinyQs_prime : tinyQs.all (fun q => Nat.Prime q) = true := by decide

theorem tiny_all_ok : (List.range 16).all (fun a => (List.range 31).all (fun b => let k := 31 * a + b; Nat.ble 488 k || checkTiny k)) = true := by decide

theorem tiny_sound {x1 : Nat} (hx_ev : Even x1) (hx24 : 24 ≤ x1) (hx_lt : x1 < 1000) :
    ∃ x5 ≤ x1, Nat.Prime x5 ∧ (Nat.Prime (x1 - 10 - x5) ∨ Nat.Prime (x1 - 20 - x5)) := by
  have hx_mod : Nat.mod x1 2 = 0 := by
    rcases hx_ev with ⟨m, hm⟩
    have hx2 := natMod_eq (a := x1) (b := 2) (by decide)
    omega
  have hx2 := natMod_eq (a := x1) (b := 2) (by decide)
  let k := (x1 - 24) / 2
  have hk_lt : k < 488 := by omega
  have hx_eq : 24 + 2 * k = x1 := by omega
  have hok := tiny_all_ok
  rw [List.all_eq_true] at hok
  have hk31 := natMod_eq (a := k) (b := 31) (by decide)
  have ha_lt : k / 31 < 16 := by omega
  have h1 := hok (k / 31) (List.mem_range.mpr ha_lt)
  rw [List.all_eq_true] at h1
  have h2 := h1 (Nat.mod k 31) (List.mem_range.mpr hk31.2)
  have hk_eq : 31 * (k / 31) + Nat.mod k 31 = k := by omega
  dsimp only at h2
  rw [hk_eq] at h2
  have h488 : Nat.ble 488 k = false := by
    rw [Bool.eq_false_iff]
    intro hble
    rw [Nat.ble_eq] at hble
    omega
  rw [h488, Bool.false_or] at h2
  simp only [checkTiny, hx_eq, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq] at h2
  rcases h2 with ⟨q, hq_mem, hq13, hq_bit⟩
  have hqp : Nat.Prime q := by
    have ht := tinyQs_prime
    rw [List.all_eq_true] at ht
    exact of_decide_eq_true (ht q hq_mem)
  have hq_odd : Nat.mod q 2 = 1 := by
    have : q ≠ 2 := by
      intro heq; subst heq
      have : 2 ∈ tinyQs := hq_mem
      exact absurd this (by decide)
    exact hqp.eq_two_or_odd.resolve_left this
  have hq2 := natMod_eq (a := q) (b := 2) (by decide)
  have hxq2 := natMod_eq (a := x1 - 10 - q - 1) (b := 2) (by decide)
  have hidx_lt : (x1 - 10 - q - 1) / 2 < 8192 := by omega
  have hidx_eq : 2 * ((x1 - 10 - q - 1) / 2) + 1 = x1 - 10 - q := by omega
  refine ⟨q, by omega, hqp, Or.inl (hidx_eq ▸ oddMask_prime hidx_lt hq_bit)⟩

def smallBuckets : List (Nat × List Nat) := [
(1000, [977, 859, 733, 941, 929, 967]),
  (2000, [1973, 1951, 1447, 1901, 1823]),
  (3000, [2971, 2963, 1877, 1093, 2389]),
  (4000, [3967, 3929, 3931, 3923, 3793]),
  (5000, [4973, 4951, 4957, 4289, 4657]),
  (6000, [5953, 5651, 5879, 5701, 3557, 5939]),
  (7000, [6977, 6709, 6703, 6971, 6779]),
  (8000, [7963, 7951, 7937, 7789, 7691, 7949]),
  (9000, [8971, 8963, 7877, 6329, 8233]),
  (10000, [9973, 9967, 9839, 9851, 3049, 9907]),
  (11000, [10973, 10909, 9601, 10837, 2729]),
  (12000, [11971, 11969, 11897, 11953, 11801, 11959]),
  (13000, [12973, 12671, 12899, 12487, 9901, 12967]),
  (14000, [13967, 13903, 13831, 7109, 13781, 13537]),
  (15000, [14969, 14957, 14851, 13513, 14831, 14939]),
  (16000, [15973, 15971, 14887, 3769, 15643, 15959])
]

theorem smallBuckets_ok : smallBuckets.all (fun p =>
    Nat.mod p.1 2 == 0 &&
    p.2.all (fun q => Nat.ble 3 q && Nat.ble q 16383 && Nat.mod q 2 == 1 && Nat.testBit oddMask ((q - 1) / 2)) &&
    coversBlock p.1 p.2) = true := by decide

theorem smallBuckets_sound {x1 : Nat} (hx_ev : Even x1) (hx_lo : 1000 ≤ x1) (hx_lt : x1 < 17000) :
    ∃ x5 ≤ x1, Nat.Prime x5 ∧ (Nat.Prime (x1 - 10 - x5) ∨ Nat.Prime (x1 - 20 - x5)) := by
  let b := (x1 - 1000) / 1000
  have hb_lt : b < 16 := by omega
  have hx_eq : 1000 + 1000 * b ≤ x1 ∧ x1 < (1000 + 1000 * b) + 1000 := by omega
  have hget : ∃ p ∈ smallBuckets, p.1 = 1000 + 1000 * b := by
    have : (List.range 16).all (fun j => (smallBuckets.map Prod.fst).getD j 0 == 1000 + 1000 * j) = true := by decide
    rw [List.all_eq_true] at this
    have hb := this b (List.mem_range.mpr hb_lt)
    simp only [beq_iff_eq] at hb
    have hlen : b < smallBuckets.length := by
      have : smallBuckets.length = 16 := by decide
      omega
    have hmem : smallBuckets[b] ∈ smallBuckets := List.getElem_mem hlen
    refine ⟨smallBuckets[b], hmem, ?_⟩
    simpa [List.getD_eq_getElem?_getD, hlen] using hb
  rcases hget with ⟨p, hp_mem, hp1⟩
  have hok := smallBuckets_ok
  rw [List.all_eq_true] at hok
  have hpok := hok p hp_mem
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Nat.ble_eq] at hpok
  rcases hpok with ⟨⟨hp_ev, hqs⟩, hcov⟩
  have hqs_prime : ∀ q ∈ p.2, Nat.Prime q := by
    intro q hq
    rcases hqs q hq with ⟨⟨⟨hq3, hq16⟩, hqodd⟩, hbit⟩
    have hq2 := natMod_eq (a := q) (b := 2) (by decide)
    have hlt : (q - 1) / 2 < 8192 := by omega
    have heq : 2 * ((q - 1) / 2) + 1 = q := by omega
    exact heq ▸ oddMask_prime hlt hbit
  exact coversBlock_sound hp_ev hx_ev (hp1 ▸ hx_eq.1) (hp1 ▸ hx_eq.2) hqs_prime hcov

def bigChunk0 : List (Nat × List Nat) := [
(17000, [1536, 2048, 512, 1024, 0, 3072, 2560]),
  (18000, [1536, 2048, 512, 1280, 2304, 3584, 256]),
  (19000, [1536, 2048, 512, 1280, 768, 2816, 3328]),
  (20000, [1536, 2048, 512, 2816, 2176, 128, 2304]),
  (21000, [1536, 2048, 512, 1024, 1792, 1152, 2560, 640]),
  (22000, [1536, 2048, 512, 1024, 3840, 3200, 3712]),
  (23000, [1536, 2048, 512, 0, 384, 2432, 3456, 1408]),
  (24000, [1536, 2048, 512, 1024, 896, 2944, 1664, 3968]),
  (25000, [1536, 2048, 512, 1024, 1088, 2816, 2112, 3136]),
  (26000, [1536, 2048, 512, 1024, 576, 2688, 2432]),
  (27000, [1536, 2048, 512, 0, 3648, 64, 320, 3392]),
  (28000, [1536, 2048, 512, 1024, 1856, 1344, 2880, 832]),
  (29000, [1536, 2048, 512, 1024, 192, 3904, 2240, 1216]),
  (30000, [1536, 2048, 512, 1024, 576, 704, 3264, 2368]),
  (31000, [1536, 2048, 512, 1024, 448, 1728, 1920, 3776]),
  (32000, [1536, 512, 1024, 2304, 1472, 2752, 2496]),
  (33000, [1280, 768, 2816, 3328, 1472, 3520, 2624, 3008]),
  (34000, [768, 2816, 2176, 128, 448, 4032, 960, 1984]),
  (35000, [2176, 128, 1152, 640, 448, 1056, 1344, 2080]),
  (36000, [640, 3712, 384, 2432, 448, 3104, 32, 544]),
  (37000, [384, 2432, 3456, 896, 2336, 3616, 2592, 288]),
  (38000, [384, 2432, 3456, 1408, 3904, 3360, 1600, 800]),
  (39000, [2944, 3968, 1088, 2112, 320, 1824, 2848, 1312]),
  (40000, [1088, 2112, 3136, 320, 1312, 160, 3872]),
  (41000, [576, 3648, 320, 3904, 3744, 416, 2720]),
  (42000, [3648, 320, 3392, 1856, 3488, 2208, 672, 928]),
  (43000, [1856, 2880, 192, 3904, 1440, 1952, 2976, 1184]),
  (44000, [192, 3904, 2240, 1216, 1696, 96, 4000, 2144]),
  (45000, [704, 448, 1728, 3776, 1952, 3168, 1120, 608]),
  (46000, [448, 1728, 3776, 2496, 3680, 352, 2656, 1632]),
  (47000, [1472, 2496, 3520, 4032, 3168, 3232, 2400]),
  (48000, [3008, 4032, 1984, 1056, 544, 3424, 1568, 2912]),
  (49000, [4032, 1984, 1056, 2080, 3616, 608, 864, 3936]),
  (50000, [1056, 2080, 3104, 32, 2272, 1888, 224, 1248]),
  (51000, [544, 2336, 3616, 2592, 1312, 2784, 3808, 1760]),
  (52000, [2336, 3616, 288, 800, 1312, 3296, 3552, 1504]),
  (53000, [3360, 800, 1824, 2848, 1440, 992, 2528, 3040]),
  (54000, [1824, 2848, 160, 3744, 1440, 2016, 2464, 4064]),
  (55000, [160, 3744, 416, 2720, 3040, 3088, 528, 2576]),
  (56000, [3744, 416, 2720, 3488, 1552, 3600, 3680]),
  (57000, [1952, 2976, 96, 4000, 3168, 480, 272, 16]),
  (58000, [1952, 2976, 96, 4000, 1296, 3344, 2320]),
  (59000, [2144, 3168, 1120, 608, 352, 2064, 784, 1808]),
  (60000, [3168, 1120, 608, 352, 656, 2192, 1376]),
  (61000, [3680, 352, 1632, 2400, 400, 2704, 3856, 3728]),
  (62000, [3424, 2912, 864, 2272, 912, 1168, 3472, 1424]),
  (63000, [3424, 2912, 864, 3936, 3552, 1936, 144, 3984]),
  (64000, [3936, 2272, 224, 2784, 3552, 2128, 1680, 1104]),
  (65000, [2272, 1248, 2784, 1504, 2640, 736, 1616, 3664]),
  (66000, [2784, 3808, 1760, 3552, 336, 2384, 3152])
]
theorem bigChunk_ok_0 : bigChunk0.all (fun p => Nat.mod p.1 2 == 0 && coversBlock p.1 (p.2.map (getQ qTree))) = true := by decide
theorem bigChunk_fst_0 : (List.range 50).all (fun j => (bigChunk0.map Prod.fst).getD j 0 == 17000 + 1000 * j) = true := by decide
theorem bigChunk_len_0 : bigChunk0.length = 50 := by decide
def bigChunk1 : List (Nat × List Nat) := [
(67000, [3552, 1504, 992, 4064, 2832, 1040, 2448]),
  (68000, [3040, 2016, 4064, 3088, 3408, 80, 2896, 1872]),
  (69000, [2016, 4064, 3088, 528, 3920, 208, 592]),
  (70000, [528, 2576, 1552, 3600, 592, 1360, 2960, 2256]),
  (71000, [1552, 3600, 272, 1296, 2896, 1232, 848, 3280]),
  (72000, [272, 1296, 3344, 2320, 2768, 720, 3216]),
  (73000, [1296, 3344, 2320, 784, 1488, 3792, 1744, 2512]),
  (74000, [656, 2192, 400, 2704, 2000, 3024, 976, 3536]),
  (75000, [656, 400, 2704, 3728, 1680, 3120, 1072, 2096]),
  (76000, [400, 3728, 912, 1424, 2608, 3632, 48, 1584]),
  (77000, [912, 3472, 1424, 1936, 4048, 464, 304, 1328]),
  (78000, [1936, 3984, 2128, 3120, 816, 2864, 560, 1840]),
  (79000, [1104, 2640, 1616, 3664, 3888, 2224, 176, 1200]),
  (80000, [2640, 1616, 3664, 3408, 1840, 3376, 2224, 2352]),
  (81000, [336, 2384, 3408, 3920, 2864, 432, 1712, 3760]),
  (82000, [3408, 2896, 1872, 3920, 3760, 688, 3504, 1456]),
  (83000, [3408, 2896, 1872, 3920, 944, 2992, 1456]),
  (84000, [208, 2256, 1232, 3280, 1744, 4016, 2160, 112]),
  (85000, [1232, 3280, 2768, 3792, 2736, 1968, 3184, 624]),
  (86000, [1232, 3280, 2768, 3792, 3696, 1136, 2480, 1648]),
  (87000, [2768, 1488, 3792, 1744, 3440, 2672, 2416, 1392]),
  (88000, [1488, 2512, 2000, 976, 1392, 3952, 2928, 240]),
  (89000, [2000, 3024, 976, 3120, 3312, 2288, 368]),
  (90000, [3120, 1072, 2608, 3632, 4016, 880, 2800]),
  (91000, [2608, 3632, 1584, 304, 496, 1776, 752, 2544]),
  (92000, [1328, 816, 2864, 1840, 688, 3568, 1008, 3056]),
  (93000, [2864, 1840, 3888, 2224, 2032, 3824, 1520]),
  (94000, [2224, 176, 1200, 432, 1456, 2032, 4080, 8]),
  (95000, [432, 1712, 3760, 688, 3504, 1032, 3248, 2056]),
  (96000, [432, 1712, 3760, 3504, 4016, 3592, 2056, 1544]),
  (97000, [3504, 1456, 944, 4016, 1264, 776, 3080, 3336]),
  (98000, [2992, 4016, 2160, 112, 3848, 1800, 2568, 2824]),
  (99000, [2160, 112, 3184, 3952, 136, 520, 2312]),
  (100000, [3184, 624, 1648, 2672, 1160, 648, 2184, 3208]),
  (101000, [3696, 1648, 3440, 2672, 1672, 3720, 264, 392]),
  (102000, [3440, 1392, 3952, 2928, 2440, 2184, 1904]),
  (103000, [3952, 240, 3312, 496, 3464, 1416, 2952, 904]),
  (104000, [3312, 2800, 496, 752, 2120, 1096, 3976, 3144]),
  (105000, [2800, 496, 1776, 2544, 3824, 1608, 3656, 2632, 328]),
  (106000, [496, 2544, 3568, 1008, 136, 2376, 1288]),
  (107000, [3056, 2032, 4080, 8, 1864, 2696, 2888, 840]),
  (108000, [4080, 8, 1032, 3592, 1544, 3400, 3912, 1352]),
  (109000, [4080, 8, 1032, 776, 3272, 72, 1928]),
  (110000, [1032, 2056, 3592, 1544, 3272, 2760, 3784, 456]),
  (111000, [3592, 1544, 776, 1800, 2696, 1480, 200, 968]),
  (112000, [776, 3336, 3848, 1800, 1992, 3016, 1736]),
  (113000, [3848, 1800, 2824, 1160, 40, 584, 328]),
  (114000, [136, 1160, 648, 3208, 328, 2088, 1224]),
  (115000, [648, 3208, 1672, 3720, 1096, 4040, 2504, 3112]),
  (116000, [392, 2440, 3464, 1416, 552, 2600, 1064, 1576])
]
theorem bigChunk_ok_1 : bigChunk1.all (fun p => Nat.mod p.1 2 == 0 && coversBlock p.1 (p.2.map (getQ qTree))) = true := by decide
theorem bigChunk_fst_1 : (List.range 50).all (fun j => (bigChunk1.map Prod.fst).getD j 0 == 67000 + 1000 * j) = true := by decide
theorem bigChunk_len_1 : bigChunk1.length = 50 := by decide
def bigChunk2 : List (Nat × List Nat) := [
(117000, [2440, 3464, 1416, 2952, 3528, 712, 2248, 3624]),
  (118000, [2120, 1096, 3976, 3144, 1320, 296, 2344]),
  (119000, [1096, 3144, 1608, 3656, 808, 3368, 3624, 2856]),
  (120000, [3656, 328, 2376, 3400, 2216, 168, 3880, 1192]),
  (121000, [1864, 2888, 840, 3400, 2088, 3240, 1832]),
  (122000, [1864, 2888, 840, 3912, 168, 2728, 680, 3752]),
  (123000, [3272, 2760, 3784, 456, 2088, 1448, 3496, 936]),
  (124000, [3272, 2760, 3784, 968, 2984, 1960, 2472]),
  (125000, [2760, 3784, 456, 968, 2472, 1128, 424, 104]),
  (126000, [1480, 968, 1992, 3016, 616, 3176, 2152, 2664]),
  (127000, [1992, 40, 2088, 4040, 2728, 104, 1640, 2664]),
  (128000, [40, 2088, 3112, 552, 1576, 360, 872, 3432]),
  (129000, [2088, 3112, 552, 1064, 3432, 1896, 2920, 3944]),
  (130000, [3112, 552, 2600, 1576, 232, 3304, 1256, 744]),
  (131000, [2600, 1576, 3624, 296, 3432, 3816, 1768, 2792]),
  (132000, [3624, 1320, 296, 2344, 2792, 488, 2536, 1512]),
  (133000, [1320, 2344, 808, 3368, 3560, 1000, 1704]),
  (134000, [2216, 168, 3880, 1192, 24, 1384, 3688]),
  (135000, [2216, 168, 3880, 1192, 616, 2072, 2024, 3048]),
  (136000, [3240, 2728, 680, 3752, 24, 1048, 2408, 3096]),
  (137000, [2728, 3752, 1448, 104, 4072, 4008, 536, 1560]),
  (138000, [1448, 3496, 936, 2984, 2584, 3608, 2280, 280]),
  (139000, [1128, 104, 616, 3176, 872, 1304, 2328, 792]),
  (140000, [1128, 104, 616, 3176, 1304, 152, 1816, 2200]),
  (141000, [616, 2664, 1640, 360, 664, 2840, 1176]),
  (142000, [360, 872, 3432, 3944, 3304, 3224, 408, 1688]),
  (143000, [872, 3432, 1896, 2920, 3736, 2456, 2712, 1432]),
  (144000, [1896, 2920, 3944, 3304, 920, 3992, 1944, 88]),
  (145000, [3304, 1256, 744, 3816, 1112, 3160, 2136, 600]),
  (146000, [3816, 1768, 488, 2536, 2648, 3672, 3480, 344]),
  (147000, [1512, 3560, 1000, 24, 920, 3864, 2968, 2392]),
  (148000, [3560, 1000, 24, 2072, 2024, 536, 1624]),
  (149000, [24, 2072, 1048, 4072, 3416, 3352, 2904, 1880]),
  (150000, [1048, 3096, 536, 1560, 2584, 3288, 2264, 1240]),
  (151000, [1048, 3096, 536, 2584, 3736, 1752, 2776, 728]),
  (152000, [1560, 3608, 280, 2328, 1752, 3800, 856]),
  (153000, [280, 1304, 2328, 792, 1496, 2520, 472, 3544]),
  (154000, [1304, 792, 152, 1816, 344, 3032, 216, 2008]),
  (155000, [152, 2200, 664, 1176, 3800, 2104, 4056, 56]),
  (156000, [664, 3224, 408, 1688, 2104, 1080, 3928, 3128]),
  (157000, [408, 1688, 3736, 1432, 568, 3160, 1592, 3640]),
  (158000, [1432, 920, 3992, 1112, 2360, 312, 984, 3384]),
  (159000, [3992, 88, 1112, 3160, 2616, 1848, 1336, 2872]),
  (160000, [3160, 600, 2648, 3672, 3896, 824, 184, 2232]),
  (161000, [3672, 344, 2392, 3416, 1496, 1208, 1368, 3256]),
  (162000, [2392, 3416, 2904, 3288, 440, 3768, 696, 1720]),
  (163000, [3416, 2904, 1880, 2264, 1752, 1464, 696, 3512]),
  (164000, [2904, 1880, 3288, 2264, 952, 1976, 2744, 3000]),
  (165000, [3288, 1240, 1752, 2776, 2520, 952, 4024, 120]),
  (166000, [3800, 1496, 2520, 472, 312, 2488, 3192, 632])
]
theorem bigChunk_ok_2 : bigChunk2.all (fun p => Nat.mod p.1 2 == 0 && coversBlock p.1 (p.2.map (getQ qTree))) = true := by decide
theorem bigChunk_fst_2 : (List.range 50).all (fun j => (bigChunk2.map Prod.fst).getD j 0 == 117000 + 1000 * j) = true := by decide
theorem bigChunk_len_2 : bigChunk2.length = 50 := by decide
def bigChunk3 : List (Nat × List Nat) := [
(167000, [3800, 1496, 2520, 472, 2680, 3704, 1656]),
  (168000, [1496, 3544, 3032, 1080, 376, 2424, 1400, 3448]),
  (169000, [2008, 2104, 4056, 56, 1912, 1144, 888, 3960]),
  (170000, [2104, 1080, 3128, 1592, 1912, 2296, 2936, 1272]),
  (171000, [1080, 3128, 568, 3384, 248, 760, 3320]),
  (172000, [1592, 3640, 2360, 312, 3320, 504, 2808, 3832]),
  (173000, [2360, 312, 3384, 1848, 3576, 1784, 2552, 1528]),
  (174000, [1848, 2872, 3896, 184, 1016, 3064, 2168]),
  (175000, [2232, 1208, 3256, 3768, 4088, 2052, 2040, 516]),
  (176000, [1208, 3256, 440, 1976, 2564, 3076, 1540]),
  (177000, [440, 3768, 1720, 1464, 3588, 1028, 260, 2308]),
  (178000, [1464, 3512, 952, 4024, 772, 4, 1284, 3332]),
  (179000, [1976, 3000, 4024, 2680, 2820, 1796, 3844]),
  (180000, [120, 3192, 632, 2680, 2936, 2692, 132, 644]),
  (181000, [3192, 632, 2680, 3704, 2692, 3204, 1668, 3716]),
  (182000, [376, 2424, 1400, 1912, 2436, 2180, 3588]),
  (183000, [1400, 3448, 1912, 2936, 1412, 2948, 900, 1924]),
  (184000, [1912, 3960, 2296, 2936, 1924, 3972, 2116, 68]),
  (185000, [2296, 1272, 760, 3320, 2116, 388, 1156, 1092]),
  (186000, [760, 504, 2808, 3832, 2820, 3460, 1604, 3652]),
  (187000, [504, 2808, 3832, 3576, 3396, 2372, 2628]),
  (188000, [3576, 2552, 1528, 1016, 1860, 324, 2884, 836]),
  (189000, [1016, 3064, 4088, 2040, 2244, 1348, 196, 1220]),
  (190000, [2052, 516, 2564, 3076, 708, 580, 3908]),
  (191000, [1540, 3588, 260, 2820, 452, 2756, 3268, 3780]),
  (192000, [3588, 260, 2308, 2820, 644, 1476, 1732, 2500]),
  (193000, [772, 1284, 3332, 2820, 1988, 3524, 964, 3012]),
  (194000, [1796, 3844, 2692, 132, 1060, 4036, 3108, 548]),
  (195000, [2692, 644, 3204, 1668, 1572, 2084, 2596, 3620]),
  (196000, [1668, 3716, 2436, 1412, 804, 1316, 292, 3364]),
  (197000, [2436, 1412, 2948, 1092, 2852, 2340, 3876, 1828]),
  (198000, [2948, 1924, 3972, 3396, 1188, 164, 2212]),
  (199000, [3972, 2116, 68, 3396, 2724, 420, 3140, 3748]),
  (200000, [1092, 1604, 3652, 3396, 1476, 1700, 1444, 3492]),
  (201000, [1604, 3652, 3396, 2372, 1700, 932, 2980, 4004]),
  (202000, [3396, 1860, 2884, 836, 3268, 2148, 612, 3172]),
  (203000, [1860, 2884, 836, 708, 356, 2468, 3684, 1636]),
  (204000, [2244, 196, 1220, 3268, 100, 2404, 3236]),
  (205000, [708, 452, 2756, 3780, 868, 676, 1124, 3428]),
  (206000, [452, 3780, 1476, 2500, 3364, 1892, 868, 2916]),
  (207000, [1476, 1988, 3524, 964, 2276, 2660, 1380, 3300]),
  (208000, [1988, 3012, 1060, 4036, 3940, 36, 2788, 740]),
  (209000, [3108, 548, 1572, 2596, 2852, 484, 1764, 3812]),
  (210000, [3620, 804, 1316, 2852, 3556, 996, 1508]),
  (211000, [804, 3364, 2852, 3876, 4068, 2532, 228, 2020]),
  (212000, [3876, 1828, 1188, 164, 2148, 3044, 2068, 20]),
  (213000, [1188, 2212, 2724, 2148, 532, 1044, 3812]),
  (214000, [2724, 420, 3748, 2980, 1556, 276, 1956]),
  (215000, [1444, 3492, 932, 2980, 3604, 1300, 2324, 3348]),
  (216000, [2980, 4004, 2148, 612, 2660, 1812, 2836, 3860])
]
theorem bigChunk_ok_3 : bigChunk3.all (fun p => Nat.mod p.1 2 == 0 && coversBlock p.1 (p.2.map (getQ qTree))) = true := by decide
theorem bigChunk_fst_3 : (List.range 50).all (fun j => (bigChunk3.map Prod.fst).getD j 0 == 167000 + 1000 * j) = true := by decide
theorem bigChunk_len_3 : bigChunk3.length = 50 := by decide
def bigChunk4 : List (Nat × List Nat) := [
(217000, [612, 3172, 356, 1636, 2196, 788, 1172, 3220]),
  (218000, [356, 3684, 2404, 868, 2068, 404, 660, 2452]),
  (219000, [868, 3428, 1892, 2916, 1428, 1684, 404, 3476]),
  (220000, [868, 3428, 1892, 2276, 916, 148, 1252]),
  (221000, [1892, 2916, 2276, 3300, 1940, 2964, 3092]),
  (222000, [2276, 3300, 2788, 740, 1556, 3732, 660, 84]),
  (223000, [2788, 740, 484, 1764, 596, 3988, 2132]),
  (224000, [3556, 996, 1508, 4068, 3668, 1108, 2644, 2388]),
  (225000, [3556, 996, 1508, 2068, 3156, 3732, 340]),
  (226000, [4068, 2068, 20, 1044, 2132, 1364, 2708, 3412]),
  (227000, [2068, 532, 1044, 276, 2644, 3924, 852, 1876]),
  (228000, [532, 1044, 1556, 1300, 212, 2260, 2580]),
  (229000, [1556, 276, 3604, 1300, 3284, 1620, 1236, 724]),
  (230000, [3348, 1812, 2836, 3860, 3284, 1748, 3796, 2772]),
  (231000, [1812, 3860, 2196, 1428, 1492, 3540, 2900]),
  (232000, [2196, 1172, 3220, 660, 916, 468, 980, 3028]),
  (233000, [404, 2452, 1428, 84, 4052, 2004, 2516]),
  (234000, [3476, 916, 1940, 2964, 84, 1076, 2100, 52]),
  (235000, [916, 1940, 2964, 84, 3988, 3636, 2612, 1588]),
  (236000, [1940, 2964, 84, 596, 52, 2868, 3124, 1332]),
  (237000, [84, 596, 3988, 2132, 3796, 308, 564, 820]),
  (238000, [596, 3668, 2644, 3156, 2228, 180, 3380, 3252]),
  (239000, [3668, 2388, 340, 3412, 1204, 2356, 1716, 2740]),
  (240000, [3412, 3924, 852, 1876, 436, 3764, 1460, 3508]),
  (241000, [3924, 1876, 212, 1236, 2484, 1460, 948, 4020]),
  (242000, [3924, 212, 2260, 1236, 2484, 3892, 1972, 116]),
  (243000, [3284, 1236, 724, 2772, 3540, 1140, 2996, 3188]),
  (244000, [3284, 724, 1748, 3796, 2772, 628, 2676, 692, 1652]),
  (245000, [1748, 3796, 2772, 3540, 884, 2164, 372, 1396]),
  (246000, [1492, 3540, 980, 4052, 2516, 2420, 948, 1908]),
  (247000, [3028, 4052, 2004, 2100, 2612, 244, 3956, 2292]),
  (248000, [4052, 1076, 2100, 52, 1268, 2932, 3444, 3316]),
  (249000, [1076, 2100, 3636, 2612, 1780, 1844, 3828]),
  (250000, [3636, 1588, 2868, 1332, 1780, 1524, 2548, 756]),
  (251000, [2868, 2228, 180, 3252, 1204, 756, 500, 3572, 2804]),
  (252000, [2228, 180, 3252, 1716, 2292, 2036, 1012, 3060]),
  (253000, [2228, 3252, 1204, 1716, 1036, 12, 2060, 3084]),
  (254000, [1716, 2740, 436, 3764, 3596, 1548, 268, 2572]),
  (255000, [436, 1460, 3508, 1140, 1548, 4084, 1292]),
  (256000, [4020, 1972, 116, 3188, 12, 2316, 2572, 1804]),
  (257000, [116, 1140, 3188, 628, 2932, 2828, 524, 3340]),
  (258000, [1140, 3188, 628, 1652, 3340, 140, 3852, 2188]),
  (259000, [2676, 1652, 884, 372, 140, 780, 3700, 652]),
  (260000, [884, 372, 1396, 2420, 3724, 2700, 2444, 396]),
  (261000, [1908, 244, 3956, 2292, 908, 2956, 1420, 3468]),
  (262000, [2292, 1268, 3316, 1524, 3212, 76, 1676, 3980]),
  (263000, [1268, 3316, 1780, 1524, 588, 1676, 3148, 1612]),
  (264000, [1780, 3828, 1524, 2548, 1612, 588, 2124, 3660]),
  (265000, [1524, 2548, 3572, 1012, 1356, 2380, 1932, 3404]),
  (266000, [2036, 1012, 3060, 12, 3148, 332, 2892, 1868])
]
theorem bigChunk_ok_4 : bigChunk4.all (fun p => Nat.mod p.1 2 == 0 && coversBlock p.1 (p.2.map (getQ qTree))) = true := by decide
theorem bigChunk_fst_4 : (List.range 50).all (fun j => (bigChunk4.map Prod.fst).getD j 0 == 217000 + 1000 * j) = true := by decide
theorem bigChunk_len_4 : bigChunk4.length = 50 := by decide
def bigChunk5 : List (Nat × List Nat) := [
(267000, [2036, 3060, 1036, 12, 3148, 2252, 1164, 1228]),
  (268000, [1036, 2060, 3084, 3596, 3980, 204, 2764, 1740]),
  (269000, [3596, 1548, 268, 1292, 3916, 460, 3788, 2508]),
  (270000, [1292, 1804, 2828, 3340, 2444, 716, 3532, 3276]),
  (271000, [1804, 2828, 140, 3852, 204, 3020, 1996, 4044]),
  (272000, [140, 3852, 2188, 2700, 4044, 1484, 44, 2092]),
  (273000, [140, 2188, 652, 2700, 3116, 556, 844]),
  (274000, [652, 3724, 2700, 2444, 3980, 2604, 1068, 1580]),
  (275000, [3724, 2444, 396, 2956, 972, 2636, 3628]),
  (276000, [908, 2956, 1420, 3404, 812, 300, 3372, 1324]),
  (277000, [76, 3980, 588, 1612, 1100, 2860, 2348, 1836]),
  (278000, [588, 3148, 1612, 3660, 3244, 2220, 1196, 684]),
  (279000, [3660, 1356, 2380, 3404, 3756, 2476, 2732, 428]),
  (280000, [1356, 3404, 2892, 1868, 1452, 3500, 172, 940]),
  (281000, [1868, 2252, 1228, 204, 3916, 108, 4012, 1964]),
  (282000, [2764, 1740, 460, 2508, 300, 2156, 1132, 2988]),
  (283000, [1740, 460, 3788, 4044, 2668, 3180, 1708]),
  (284000, [460, 2508, 3532, 44, 1644, 3692, 364]),
  (285000, [3020, 1996, 4044, 3116, 2412, 3436, 1388, 2924]),
  (286000, [3020, 1996, 4044, 44, 1324, 1900, 2284, 620]),
  (287000, [3116, 556, 2604, 1580, 748, 3308, 3884, 2796]),
  (288000, [2604, 1580, 3628, 812, 748, 236, 3948, 3820]),
  (289000, [3628, 812, 300, 3372, 1516, 492, 2540, 3564]),
  (290000, [3628, 812, 300, 3372, 4076, 3052, 2028, 28]),
  (291000, [812, 3372, 1324, 3244, 1196, 3564, 1052, 1260, 2588]),
  (292000, [2860, 1836, 3244, 2220, 1452, 2076, 1564, 3612]),
  (293000, [3244, 1196, 684, 364, 284, 2332, 540]),
  (294000, [3756, 2476, 428, 1452, 1308, 1004, 3356]),
  (295000, [1452, 3500, 940, 1132, 796, 156, 3868]),
  (296000, [108, 4012, 1964, 1132, 1180, 2204, 3228]),
  (297000, [2156, 1132, 2668, 3180, 668, 3740, 876, 1692]),
  (298000, [2668, 1644, 3692, 3436, 412, 2716, 1436, 2460]),
  (299000, [3692, 364, 2412, 3436, 3948, 2972, 1772, 3484]),
  (300000, [3436, 1388, 2924, 1900, 2204, 1948, 3100, 3996]),
  (301000, [748, 3308, 2796, 492, 2140, 92, 2844, 1116]),
  (302000, [748, 3308, 2796, 4076, 604, 1628, 2652]),
  (303000, [3820, 1516, 492, 3564, 3676, 348, 1820, 1372]),
  (304000, [3564, 4076, 3052, 2028, 3420, 860, 348, 2396]),
  (305000, [4076, 2028, 28, 2076, 3932, 1244, 2908, 2268]),
  (306000, [2588, 1564, 3612, 284, 3804, 220, 2780, 1756]),
  (307000, [284, 2332, 1308, 3356, 1180, 732, 3292, 476]),
  (308000, [284, 2332, 1308, 3356, 1500, 3164, 3548, 988]),
  (309000, [1308, 3356, 796, 1180, 3036, 2012, 3420]),
  (310000, [156, 3868, 1180, 2204, 3548, 2524, 60, 4060]),
  (311000, [1180, 2204, 3228, 412, 572, 2620, 2108, 1596]),
  (312000, [3740, 1692, 412, 2716, 1436, 316, 3644, 1084]),
  (313000, [1436, 2460, 2972, 3484, 1340, 924, 1884]),
  (314000, [2972, 1948, 3996, 2140, 3548, 828, 860, 3388]),
  (315000, [1948, 3996, 2140, 92, 1340, 1852, 3132, 3900]),
  (316000, [2140, 92, 1116, 604, 700, 2236, 188, 1212])
]
theorem bigChunk_ok_5 : bigChunk5.all (fun p => Nat.mod p.1 2 == 0 && coversBlock p.1 (p.2.map (getQ qTree))) = true := by decide
theorem bigChunk_fst_5 : (List.range 50).all (fun j => (bigChunk5.map Prod.fst).getD j 0 == 267000 + 1000 * j) = true := by decide
theorem bigChunk_len_5 : bigChunk5.length = 50 := by decide
def bigChunk6 : List (Nat × List Nat) := [
(317000, [604, 1628, 2652, 348, 2492, 3772, 2876, 1724]),
  (318000, [1372, 3420, 860, 2396, 1756, 1468, 444, 956]),
  (319000, [860, 3932, 1244, 2908, 4028, 2748, 3004]),
  (320000, [3932, 1244, 2268, 220, 1148, 2172, 2364]),
  (321000, [3804, 1756, 476, 1500, 2012, 1660, 3708, 2684, 636]),
  (322000, [1500, 3548, 988, 2012, 636, 124, 3196, 2684]),
  (323000, [988, 3036, 2012, 4060, 892, 1980, 3452, 2940]),
  (324000, [3036, 2012, 60, 572, 380, 2428, 3964, 1916]),
  (325000, [572, 2620, 2108, 1596, 892, 3516, 1276, 3324]),
  (326000, [1596, 316, 3644, 1340, 764, 2812, 2300, 1788]),
  (327000, [316, 1340, 828, 3388, 2876, 508, 3836, 2300]),
  (328000, [828, 3388, 1852, 3900, 700, 1532, 252, 3580]),
  (329000, [828, 3388, 1852, 700, 3068, 2044, 1020, 4092]),
  (330000, [1852, 3900, 700, 2236, 188, 2556, 3074, 1026]),
  (331000, [700, 1212, 2492, 3772, 1468, 1538, 2050, 3260]),
  (332000, [2492, 3772, 1468, 444, 3068, 258, 2306, 2562]),
  (333000, [956, 4028, 3004, 1148, 2818, 514, 1404]),
  (334000, [4028, 1148, 2172, 1660, 3330, 1794, 2818, 130]),
  (335000, [1148, 2172, 1660, 3708, 642, 1154, 3202]),
  (336000, [1660, 3708, 2684, 380, 3580, 2690, 3842, 1666]),
  (337000, [892, 3452, 2940, 380, 3068, 2434, 1410, 386]),
  (338000, [892, 3452, 2940, 3964, 3458, 3586, 2946, 898]),
  (339000, [3964, 1916, 1276, 3324, 3580, 3970, 2178, 898]),
  (340000, [1276, 3324, 764, 2812, 2946, 1090, 3842, 2114]),
  (341000, [764, 2812, 1788, 3836, 1602, 578, 2, 2626]),
  (342000, [508, 3836, 1532, 3580, 2370, 3650, 3714]),
  (343000, [1532, 3580, 3068, 2044, 834, 3394, 1346, 2882]),
  (344000, [2044, 4092, 3074, 1026, 1922, 66, 1282]),
  (345000, [3074, 1538, 258, 2306, 1346, 1858, 3906, 194]),
  (346000, [1538, 258, 2306, 2818, 706, 2242, 3266]),
  (347000, [2306, 2818, 3330, 1794, 2754, 450, 3778, 1730]),
  (348000, [2818, 3330, 1794, 130, 3266, 2498, 3138, 770]),
  (349000, [130, 642, 1154, 3842, 3522, 962, 1474, 3010]),
  (350000, [642, 2690, 1666, 2434, 2242, 4034, 1986, 322]),
  (351000, [1666, 2434, 1410, 3458, 3394, 1058, 34, 2082]),
  (352000, [2434, 1410, 386, 1090, 546, 1570, 3106]),
  (353000, [2946, 898, 3970, 1090, 2338, 3362, 2594, 802]),
  (354000, [1090, 2114, 1602, 578, 2626, 3362, 2850, 1826]),
  (355000, [1090, 2114, 1602, 578, 2210, 3874, 3618, 1186]),
  (356000, [1602, 578, 2626, 3650, 2594, 2722, 674, 1698]),
  (357000, [2370, 834, 3394, 1346, 2210, 3234, 418, 162]),
  (358000, [2882, 1858, 3906, 706, 930, 3746, 2466]),
  (359000, [3906, 194, 706, 2242, 1826, 4002, 1314, 98]),
  (360000, [3906, 194, 706, 2242, 1186, 1218, 290, 2146]),
  (361000, [706, 3266, 2754, 450, 2978, 2658, 3170, 610]),
  (362000, [450, 3778, 2498, 3522, 1122, 3682, 354]),
  (363000, [2498, 3522, 962, 1474, 3682, 2402, 3490, 1378]),
  (364000, [962, 3010, 4034, 1986, 34, 3938, 1634, 226]),
  (365000, [4034, 1058, 34, 2082, 1250, 2274, 1890, 3298]),
  (366000, [1058, 546, 1570, 3106, 1762, 2786, 3810])
]
theorem bigChunk_ok_6 : bigChunk6.all (fun p => Nat.mod p.1 2 == 0 && coversBlock p.1 (p.2.map (getQ qTree))) = true := by decide
theorem bigChunk_fst_6 : (List.range 50).all (fun j => (bigChunk6.map Prod.fst).getD j 0 == 317000 + 1000 * j) = true := by decide
theorem bigChunk_len_6 : bigChunk6.length = 50 := by decide
def bigChunk7 : List (Nat × List Nat) := [
(367000, [2338, 3362, 802, 2210, 2658, 3554, 2530, 1506]),
  (368000, [3362, 802, 2850, 1826, 482, 866, 1954]),
  (369000, [2850, 1826, 2210, 3874, 2066, 994, 18, 2018]),
  (370000, [2210, 1186, 2722, 1698, 738, 3042, 1442, 530]),
  (371000, [1698, 418, 930, 3746, 3602, 3090, 2578, 1554]),
  (372000, [930, 2466, 4002, 98, 3170, 4066, 2914, 2322]),
  (373000, [930, 4002, 98, 2146, 2834, 3346, 1298, 786]),
  (374000, [4002, 98, 2146, 2658, 786, 274, 1042, 1810]),
  (375000, [2146, 2658, 3170, 1378, 3218, 1170, 146, 2194]),
  (376000, [2658, 610, 3682, 1378, 658, 2706, 3426, 3730]),
  (377000, [3682, 354, 2402, 1378, 3730, 914, 402]),
  (378000, [1378, 3938, 226, 2274, 1762, 3474, 1426, 1938]),
  (379000, [226, 1250, 2274, 2786, 2130, 2962, 3986, 82]),
  (380000, [1250, 2274, 3298, 1762, 2642, 3154, 2450, 1106]),
  (381000, [1762, 3810, 3554, 2530, 402, 2386, 594, 1362]),
  (382000, [3554, 2066, 994, 18, 3410, 2898, 3858, 3666]),
  (383000, [2066, 994, 18, 2018, 2898, 1618, 3922, 2258]),
  (384000, [2066, 18, 530, 3602, 658, 338, 1234, 3282]),
  (385000, [530, 3602, 3090, 2834, 722, 1682, 210, 2770]),
  (386000, [3602, 2578, 1554, 2834, 786, 3794, 466, 1746]),
  (387000, [2322, 2834, 3346, 1298, 2770, 2002, 2514]),
  (388000, [2834, 3346, 1298, 786, 2098, 3026, 50, 4050]),
  (389000, [3218, 1170, 146, 658, 3026, 850, 1874]),
  (390000, [3218, 1170, 146, 2194, 2386, 978, 1074, 1490]),
  (391000, [2706, 3730, 914, 402, 562, 3122, 3538]),
  (392000, [914, 3474, 1938, 2962, 3666, 3922, 2610, 1586]),
  (393000, [1938, 2130, 3986, 2386, 1074, 2354, 3634, 306]),
  (394000, [2130, 3986, 82, 2642, 1618, 818, 3378, 1330]),
  (395000, [2642, 3154, 2386, 594, 978, 1842, 2866, 2226]),
  (396000, [2386, 1362, 3410, 2898, 2226, 2738, 3250, 690]),
  (397000, [2898, 3922, 2258, 1234, 2354, 1714, 178, 3250]),
  (398000, [2258, 1234, 3282, 210, 3762, 434, 3890]),
  (399000, [3282, 722, 2770, 466, 178, 1458, 1202, 3506]),
  (400000, [722, 2770, 3794, 466, 1746, 4018, 2994, 1970]),
  (401000, [3794, 466, 1746, 50, 1138, 114, 946, 3186]),
  (402000, [2002, 2098, 3026, 50, 1138, 2674, 1650]),
  (403000, [2098, 50, 4050, 562, 370, 3698, 2162, 3442]),
  (404000, [1074, 562, 3122, 2354, 1650, 2482, 626, 2418]),
  (405000, [1074, 562, 3122, 2610, 3698, 1906, 882, 242]),
  (406000, [562, 3122, 2610, 2354, 242, 1266, 690, 3314]),
  (407000, [2354, 3634, 306, 818, 754, 2802, 2290, 1778]),
  (408000, [2354, 818, 3378, 1330, 3314, 498, 1522, 2546]),
  (409000, [818, 3378, 1330, 2226, 1010, 3954, 1394]),
  (410000, [2226, 2738, 3250, 114, 2930, 10, 2034, 4082]),
  (411000, [2738, 690, 1714, 3506, 3058, 2570, 3570, 3082]),
  (412000, [1714, 3762, 434, 1458, 1546, 2314, 522, 266, 1290]),
  (413000, [3762, 434, 1458, 3506, 114, 2058, 3338, 778]),
  (414000, [1458, 3506, 4018, 2994, 3826, 138, 2826, 1802]),
  (415000, [4018, 1970, 1138, 114, 1162, 2698, 650, 3210]),
  (416000, [1138, 3186, 2674, 1650, 626, 1034, 2442, 3594])
]
theorem bigChunk_ok_7 : bigChunk7.all (fun p => Nat.mod p.1 2 == 0 && coversBlock p.1 (p.2.map (getQ qTree))) = true := by decide
theorem bigChunk_fst_7 : (List.range 50).all (fun j => (bigChunk7.map Prod.fst).getD j 0 == 367000 + 1000 * j) = true := by decide
theorem bigChunk_len_7 : bigChunk7.length = 50 := by decide
def bigChunk8 : List (Nat × List Nat) := [
(417000, [1650, 370, 3698, 2418, 906, 3466, 3722]),
  (418000, [3442, 1906, 882, 3314, 1930, 3978, 3850]),
  (419000, [1906, 242, 1266, 3314, 650, 2122, 2954, 1418]),
  (420000, [242, 1266, 3314, 754, 3146, 1098, 394]),
  (421000, [3314, 754, 2802, 1778, 1010, 586, 1610, 2634]),
  (422000, [2802, 1778, 498, 10, 330, 1354, 2378, 3402]),
  (423000, [1522, 2546, 1010, 2034, 2186, 1866, 1674, 3914]),
  (424000, [1010, 10, 2034, 3058, 3658, 2250, 74, 1226]),
  (425000, [10, 2034, 4082, 2570, 3402, 2762, 202, 1738]),
  (426000, [2570, 1546, 2314, 266, 1802, 714, 458, 3402]),
  (427000, [1546, 2314, 266, 1290, 970, 3274, 458]),
  (428000, [778, 138, 2826, 1802, 1994, 1482, 2506, 4042]),
  (429000, [138, 1802, 1162, 906, 2090, 42, 3530]),
  (430000, [1162, 2698, 650, 3210, 3114, 3786, 2890, 2602]),
  (431000, [2442, 906, 3466, 1930, 3274, 1578, 554, 298]),
  (432000, [1930, 3978, 2122, 2954, 810, 842, 1066, 2346]),
  (433000, [1930, 3978, 2122, 3146, 2762, 3882, 3370, 1834]),
  (434000, [3146, 1098, 586, 1610, 2378, 2218, 2858, 170]),
  (435000, [586, 1610, 2634, 1866, 3242, 2730, 682]),
  (436000, [586, 1610, 2634, 2378, 1706, 1194, 3754, 426]),
  (437000, [1354, 2378, 3402, 1866, 2506, 2474, 3018, 938]),
  (438000, [3914, 2250, 1226, 202, 1962, 2986, 1322, 106]),
  (439000, [2250, 1226, 2762, 458, 3626, 1450, 3498, 2154]),
  (440000, [2762, 1738, 458, 970, 106, 618, 3178, 2666]),
  (441000, [458, 970, 1994, 1482, 362, 1130, 3690, 1642]),
  (442000, [970, 1994, 4042, 2602, 874, 1386, 2410, 2922]),
  (443000, [1994, 4042, 2090, 3114, 618, 3946, 1194, 234]),
  (444000, [2090, 42, 3114, 554, 2794, 746, 2282]),
  (445000, [2602, 1578, 298, 810, 170, 3818, 1898, 1770]),
  (446000, [298, 810, 2346, 3370, 234, 490, 2858]),
  (447000, [810, 3882, 3370, 1834, 3562, 1514, 3434, 1002]),
  (448000, [3882, 2218, 170, 682, 2026, 3050, 2538]),
  (449000, [2218, 170, 3242, 2730, 4074, 1258, 4010, 2074]),
  (450000, [3242, 2730, 682, 426, 2586, 1050, 1562, 3610]),
  (451000, [426, 2474, 938, 1962, 3610, 2330, 282]),
  (452000, [938, 1962, 2986, 106, 1306, 3306, 26, 3354]),
  (453000, [106, 2154, 618, 2666, 2842, 2794, 794, 1818]),
  (454000, [2154, 618, 3178, 2666, 2842, 3098, 154, 1178]),
  (455000, [618, 3178, 2666, 362, 1690, 2714, 3866, 666]),
  (456000, [362, 3690, 874, 1386, 410, 2202, 3226]),
  (457000, [874, 2922, 3946, 2282, 2970, 1434, 922]),
  (458000, [234, 2794, 746, 2282, 1946, 3994, 3482, 90]),
  (459000, [2794, 746, 3818, 1514, 2138, 3162, 1114, 602]),
  (460000, [3818, 1770, 490, 3562, 2074, 1626, 3674, 2650]),
  (461000, [490, 3562, 1514, 2026, 1370, 2458, 2394, 3418]),
  (462000, [3562, 1514, 1002, 2026, 2906, 858, 538, 1882]),
  (463000, [2026, 4074, 2074, 2586, 1882, 218, 1242, 2266]),
  (464000, [2074, 2586, 1050, 1562, 730, 3290, 2266, 2778]),
  (465000, [2586, 1562, 3610, 2330, 1754, 3802, 2522, 474]),
  (466000, [2330, 1306, 3354, 2842, 3034, 2010, 4058, 1498])
]
theorem bigChunk_ok_8 : bigChunk8.all (fun p => Nat.mod p.1 2 == 0 && coversBlock p.1 (p.2.map (getQ qTree))) = true := by decide
theorem bigChunk_fst_8 : (List.range 50).all (fun j => (bigChunk8.map Prod.fst).getD j 0 == 417000 + 1000 * j) = true := by decide
theorem bigChunk_len_8 : bigChunk8.length = 50 := by decide
def bigChunk9 : List (Nat × List Nat) := [
(467000, [3354, 2842, 794, 3866, 1082, 3738, 2106]),
  (468000, [2842, 1818, 154, 1178, 2458, 570, 2618, 58]),
  (469000, [1178, 1690, 2714, 3226, 3642, 3130, 986, 314]),
  (470000, [1690, 2714, 666, 2970, 826, 1338, 2362]),
  (471000, [2970, 1434, 922, 1946, 826, 1594, 2874, 3898]),
  (472000, [2970, 922, 1946, 3994, 186, 1850, 3386, 1210]),
  (473000, [90, 2138, 3162, 1114, 2106, 3258, 2234, 698]),
  (474000, [3162, 1114, 602, 1626, 2490, 3546, 3770, 442]),
  (475000, [3674, 1370, 2394, 3418, 1242, 1466, 1722, 3514]),
  (476000, [1370, 2394, 3418, 858, 954, 1978, 346, 4026]),
  (477000, [2906, 858, 1882, 218, 1146, 3930, 3194, 634]),
  (478000, [218, 1242, 2266, 730, 314, 2426, 122, 1402]),
  (479000, [730, 3290, 2778, 2522, 3002, 2170, 3962]),
  (480000, [1754, 3802, 2522, 3034, 250, 762, 890, 3322]),
  (481000, [3034, 2010, 4058, 58, 3706, 1914, 1274, 2810]),
  (482000, [1082, 2106, 570, 2618, 1722, 2554, 506, 1786]),
  (483000, [3642, 314, 826, 1338, 1402, 378, 2298, 3578]),
  (484000, [314, 826, 1338, 2362, 1658, 2746, 1018, 3066]),
  (485000, [826, 2874, 3898, 186, 3386, 6, 3450, 1530]),
  (486000, [2874, 3898, 186, 1850, 1978, 2054, 3834, 1030]),
  (487000, [186, 1210, 3258, 2234, 262, 3590, 2938, 1542]),
  (488000, [3258, 698, 2490, 3770, 3590, 2054, 3078, 3334]),
  (489000, [2490, 3770, 442, 1466, 2822, 2310, 2566]),
  (490000, [3514, 954, 1978, 4026, 3846, 518, 134, 2182]),
  (491000, [954, 1978, 4026, 3194, 646, 2566, 774]),
  (492000, [1146, 3194, 634, 3834, 1158, 2682, 2042]),
  (493000, [1402, 3962, 250, 762, 2810, 2438, 3206, 3718, 1414]),
  (494000, [3962, 250, 762, 1914, 1274, 3462, 2950, 902]),
  (495000, [762, 3322, 1274, 2810, 70, 1926, 2694, 3974]),
  (496000, [2810, 2554, 506, 1786, 1926, 2118, 1798]),
  (497000, [2554, 506, 3578, 3066, 1606, 2630, 3142, 3654]),
  (498000, [3578, 1018, 3066, 6, 2374, 1670, 582, 326]),
  (499000, [6, 2054, 1030, 3590, 582, 1350, 4090, 2886]),
  (500000, [6, 2054, 1030, 3590, 1094, 838, 1862]),
  (501000, [1030, 262, 3590, 3078, 3910, 3270, 1222, 2758]),
  (502000, [262, 3590, 1542, 3334, 710, 2246, 1286, 1734]),
  (503000, [3334, 2822, 3846, 1158, 2502, 3782, 1478, 454]),
  (504000, [2822, 3846, 134, 3206, 710, 3526, 1350, 966]),
  (505000, [3846, 134, 2182, 3206, 3014, 390, 4038]),
  (506000, [646, 2438, 3206, 70, 4038, 1062, 1990, 3110]),
  (507000, [2438, 3718, 1414, 2950, 3622, 38, 550, 1574]),
  (508000, [2438, 1414, 3462, 2950, 2118, 2086, 3398, 2598]),
  (509000, [2950, 70, 1926, 3974, 38, 1318, 198, 3366]),
  (510000, [70, 1926, 3974, 2118, 166, 1830, 2342, 2854]),
  (511000, [1606, 2630, 3142, 3654, 1702, 2214, 678, 3238]),
  (512000, [1606, 2630, 3142, 2374, 3494, 1446, 422, 934]),
  (513000, [2374, 326, 1350, 1862, 2982, 1958, 294]),
  (514000, [1350, 2886, 838, 1862, 2470, 3750, 4006, 102]),
  (515000, [3910, 3270, 1222, 2758, 2150, 1190, 806]),
  (516000, [3270, 1222, 2758, 710, 1126, 3878, 3174])
]
theorem bigChunk_ok_9 : bigChunk9.all (fun p => Nat.mod p.1 2 == 0 && coversBlock p.1 (p.2.map (getQ qTree))) = true := by decide
theorem bigChunk_fst_9 : (List.range 50).all (fun j => (bigChunk9.map Prod.fst).getD j 0 == 467000 + 1000 * j) = true := by decide
theorem bigChunk_len_9 : bigChunk9.length = 50 := by decide
def bigChunk10 : List (Nat × List Nat) := [
(517000, [2502, 3782, 1478, 454, 1638, 2662, 614, 3686]),
  (518000, [2502, 1478, 454, 966, 1382, 358, 2726, 870]),
  (519000, [966, 3014, 4038, 3110, 1894, 2662, 2918, 2278]),
  (520000, [4038, 1062, 1990, 3110, 870, 742, 3430, 2790]),
  (521000, [1062, 3110, 3622, 550, 1126, 3302, 3814, 1766]),
  (522000, [3622, 1574, 2598, 2854, 486, 1510, 1254]),
  (523000, [1318, 3366, 166, 1830, 2278, 2406, 4070, 998]),
  (524000, [1318, 3366, 166, 2854, 4070, 2070, 22, 3094]),
  (525000, [166, 1830, 1702, 678, 278, 3942, 3046, 3606]),
  (526000, [3494, 1446, 422, 934, 1510, 3350, 1558, 1302]),
  (527000, [3494, 1446, 934, 2982, 1174, 2838, 3222, 2198]),
  (528000, [4006, 102, 2150, 3174, 2710, 790, 150, 662]),
  (529000, [102, 2150, 1126, 3174, 2662, 2022, 1686, 3734]),
  (530000, [2150, 1126, 3174, 1638, 22, 230, 2582, 2454]),
  (531000, [3174, 1638, 2662, 614, 3478, 1430, 406, 918]),
  (532000, [1638, 2662, 3686, 1382, 1942, 3862, 2326]),
  (533000, [1382, 870, 1894, 2918, 1430, 2534, 3990, 2966]),
  (534000, [1894, 2278, 742, 2790, 1110, 2134, 86]),
  (535000, [742, 2790, 3302, 3814, 3862, 598, 3558, 3158]),
  (536000, [3814, 1766, 486, 1510, 342, 1814, 3670, 2390]),
  (537000, [1510, 4070, 998, 22, 3478, 2646, 534, 1366]),
  (538000, [2070, 22, 3094, 2838, 854, 2902, 3414]),
  (539000, [2070, 22, 3094, 3606, 214, 1046, 854]),
  (540000, [278, 3606, 3350, 1558, 790, 3286, 1878, 726]),
  (541000, [3350, 1302, 1174, 2838, 2454, 2774, 2262, 1750]),
  (542000, [1174, 3222, 2198, 150, 3798, 3926, 1238, 470]),
  (543000, [2710, 662, 1686, 2454, 3670, 982, 1494, 2518]),
  (544000, [1686, 3734, 2454, 3478, 3126, 3030, 1622, 1078]),
  (545000, [2454, 3478, 1430, 918, 2614, 1590, 54]),
  (546000, [3478, 1430, 918, 1942, 566, 2006, 310, 3638]),
  (547000, [3990, 1110, 2134, 86, 2358, 470, 2102]),
  (548000, [3990, 1110, 2134, 342, 822, 4054, 1334, 3382]),
  (549000, [1110, 598, 3158, 3670, 3894, 2870, 1846, 182]),
  (550000, [598, 342, 3670, 2646, 2902, 3254, 1206, 2230]),
  (551000, [342, 3670, 2390, 2646, 694, 3766, 1718]),
  (552000, [1366, 854, 2902, 3414, 2006, 1462, 438, 2486]),
  (553000, [2902, 214, 3286, 1878, 3126, 4022, 1974, 2998]),
  (554000, [214, 3286, 726, 2262, 2166, 118, 822]),
  (555000, [3286, 726, 2774, 982, 1142, 3510, 3542, 630]),
  (556000, [1750, 3798, 470, 982, 2102, 3702, 2678, 374]),
  (557000, [3798, 470, 982, 2518, 2422, 950, 1654, 3446]),
  (558000, [982, 3126, 3030, 1078, 3894, 2934, 2742, 886]),
  (559000, [3126, 1078, 2614, 1590, 246, 3958, 2934]),
  (560000, [1590, 310, 3638, 822, 3766, 758, 2294, 3318]),
  (561000, [310, 3638, 2358, 822, 2870, 3830, 1270, 2806]),
  (562000, [822, 3382, 3894, 2870, 438, 2550, 1526, 1782]),
  (563000, [822, 3382, 3894, 2870, 3062, 3958, 3574, 2038]),
  (564000, [3894, 1846, 182, 1206, 1014, 2062, 14, 1038]),
  (565000, [3254, 694, 3766, 1718, 526, 502, 1398]),
  (566000, [3766, 1718, 1462, 438, 2574, 4086, 1550, 3598])
]
theorem bigChunk_ok_10 : bigChunk10.all (fun p => Nat.mod p.1 2 == 0 && coversBlock p.1 (p.2.map (getQ qTree))) = true := by decide
theorem bigChunk_fst_10 : (List.range 50).all (fun j => (bigChunk10.map Prod.fst).getD j 0 == 517000 + 1000 * j) = true := by decide
theorem bigChunk_len_10 : bigChunk10.length = 50 := by decide
def bigChunk11 : List (Nat × List Nat) := [
(567000, [4022, 1974, 2998, 630, 270, 3086, 1910]),
  (568000, [4022, 1974, 2998, 2678, 782, 3854, 1806, 3342]),
  (569000, [2166, 1142, 630, 2678, 2830, 2318, 3190, 1166]),
  (570000, [630, 3702, 2678, 2422, 3214, 142, 654]),
  (571000, [3702, 374, 2422, 3446, 2446, 2702, 3214, 398]),
  (572000, [3446, 2934, 886, 246, 910, 3470, 1678]),
  (573000, [2934, 246, 3958, 758, 270, 1934, 1422, 3982]),
  (574000, [246, 3958, 758, 2294, 1102, 2126, 1526, 3150]),
  (575000, [758, 3318, 3830, 2806, 1102, 2638, 1526, 590]),
  (576000, [3830, 2550, 1526, 2038, 334, 1614, 2190]),
  (577000, [1526, 3062, 3574, 2038, 2062, 2382, 846, 3406]),
  (578000, [3062, 2038, 1014, 2062, 1358, 2894, 3662]),
  (579000, [1038, 526, 2574, 3598, 206, 3726, 1870, 2254]),
  (580000, [526, 2574, 1550, 270, 1230, 2958, 1294]),
  (581000, [3598, 270, 782, 3854, 1934, 2766, 3790, 718, 2510]),
  (582000, [270, 782, 3854, 1806, 3534, 974, 462, 3022]),
  (583000, [782, 3854, 1806, 3214, 1998, 1486, 78, 4046]),
  (584000, [1166, 3214, 654, 2446, 3790, 1742, 3918, 1070]),
  (585000, [3214, 654, 2446, 2702, 2606, 46, 2094]),
  (586000, [2446, 910, 3470, 1934, 302, 3630, 3278]),
  (587000, [910, 3470, 1934, 1422, 1582, 814, 1326, 3374]),
  (588000, [1934, 3982, 1102, 2126, 814, 2350, 2862, 3886]),
  (589000, [1102, 2126, 3150, 2638, 2222, 174, 1838]),
  (590000, [2638, 334, 1614, 2382, 846, 686, 558, 2734]),
  (591000, [334, 1614, 2382, 846, 2222, 3246, 1198, 1710]),
  (592000, [846, 3406, 2894, 206, 1454, 3502, 3758, 2478]),
  (593000, [2894, 206, 1870, 3790, 4014, 110, 2990, 1966]),
  (594000, [2254, 1230, 2766, 3790, 4014, 3182, 942, 2158]),
  (595000, [2766, 3790, 2510, 3534, 3694, 1646, 2670, 366]),
  (596000, [2766, 3790, 2510, 462, 622, 1390, 430, 3438]),
  (597000, [974, 3022, 1998, 46, 1902, 2926, 2414]),
  (598000, [1998, 4046, 1070, 2606, 238, 878, 1454, 2286]),
  (599000, [2606, 302, 3630, 814, 238, 750, 3118, 2798]),
  (600000, [2606, 302, 3630, 814, 1774, 3822, 1518, 2542]),
  (601000, [302, 3630, 814, 1326, 1774, 3310, 494, 3566]),
  (602000, [814, 1326, 3374, 2350, 1006, 1262, 2030]),
  (603000, [3886, 2222, 174, 2734, 4078, 1054, 30, 2078]),
  (604000, [2222, 174, 686, 2734, 3502, 2590, 3950, 3102]),
  (605000, [686, 2734, 3246, 1198, 1566, 4014, 3054]),
  (606000, [1454, 3502, 3758, 110, 1310, 2334, 286]),
  (607000, [1454, 3502, 2478, 4014, 798, 3614, 542, 3358]),
  (608000, [4014, 110, 2990, 3182, 158, 1134, 2846, 2206]),
  (609000, [3182, 3694, 1646, 2670, 2718, 1822, 1182, 670]),
  (610000, [3694, 1646, 366, 2414, 414, 3742, 3230, 1694]),
  (611000, [3438, 1902, 2926, 238, 2798, 2462, 3486, 3870]),
  (612000, [1902, 2926, 238, 2286, 1950, 1438, 2974]),
  (613000, [238, 2286, 750, 2798, 3566, 2142, 926, 3998]),
  (614000, [750, 2798, 1774, 2542, 1950, 94, 926]),
  (615000, [3822, 1518, 2542, 494, 2654, 1630, 606, 3166]),
  (616000, [3566, 1006, 2030, 4078, 3166, 1374, 1118, 350])
]
theorem bigChunk_ok_11 : bigChunk11.all (fun p => Nat.mod p.1 2 == 0 && coversBlock p.1 (p.2.map (getQ qTree))) = true := by decide
theorem bigChunk_fst_11 : (List.range 50).all (fun j => (bigChunk11.map Prod.fst).getD j 0 == 567000 + 1000 * j) = true := by decide
theorem bigChunk_len_11 : bigChunk11.length = 50 := by decide
def bigChunk12 : List (Nat × List Nat) := [
(617000, [1006, 2030, 4078, 1054, 222, 3934, 2910, 2270]),
  (618000, [1054, 30, 2078, 2590, 3294, 1246, 3422]),
  (619000, [2590, 3102, 1566, 1310, 1886, 1758, 3678, 2782]),
  (620000, [1566, 1310, 2334, 286, 3806, 478, 2270]),
  (621000, [1310, 798, 3358, 158, 414, 3550, 2398, 2526]),
  (622000, [798, 3358, 158, 2846, 1822, 4062, 62, 2014]),
  (623000, [158, 2206, 2718, 1438, 3134, 990, 862]),
  (624000, [2718, 1182, 670, 414, 350, 1086, 574, 2622]),
  (625000, [414, 3742, 1694, 2142, 3646, 318, 734]),
  (626000, [3486, 1950, 1438, 2974, 2270, 2366, 1598, 3390]),
  (627000, [1950, 2974, 2142, 926, 3390, 2878, 3038, 830]),
  (628000, [2142, 94, 2654, 1630, 1086, 1854, 830, 1342]),
  (629000, [2654, 1630, 606, 3166, 1342, 2110, 3902, 1214]),
  (630000, [2654, 1630, 606, 222, 702, 3262, 2238, 2750]),
  (631000, [1374, 350, 222, 3934, 446, 190, 1726, 3774]),
  (632000, [222, 2270, 3294, 1758, 1470, 3518, 958, 1982]),
  (633000, [3294, 1246, 1758, 3550, 1470, 958, 2494, 3198]),
  (634000, [1758, 2782, 3806, 478, 1854, 638, 1502, 3710]),
  (635000, [3550, 2526, 4062, 1086, 2430, 2686, 126]),
  (636000, [3550, 4062, 62, 2014, 2942, 1406, 3454, 894]),
  (637000, [4062, 62, 2014, 3134, 1406, 1918, 3006, 3966]),
  (638000, [3134, 1086, 574, 2622, 3326, 254, 382, 2302]),
  (639000, [2622, 3646, 318, 2366, 3262, 766, 1662, 2814]),
  (640000, [318, 2366, 3390, 1854, 3838, 1278, 1790, 510]),
  (641000, [3390, 2878, 830, 1854, 3774, 2558, 3582, 1022]),
  (642000, [2878, 830, 1854, 1214, 638, 4030, 3070, 2046]),
  (643000, [1854, 3902, 1214, 446, 1025, 4094, 1150, 1]),
  (644000, [1214, 702, 3262, 2238, 2430, 2561, 513, 1534]),
  (645000, [702, 3262, 2750, 446, 257, 3585, 1537, 1281]),
  (646000, [446, 3774, 1470, 3518, 2049, 3329, 769, 2817]),
  (647000, [1982, 3198, 638, 3710, 2686, 1793, 2305, 2174]),
  (648000, [3198, 638, 3710, 2686, 129, 2177, 3201, 641]),
  (649000, [3710, 2430, 2942, 1918, 1153, 3841, 2305, 3713]),
  (650000, [2430, 2942, 1406, 894, 1278, 385, 1665, 2177]),
  (651000, [2942, 1406, 3454, 1918, 1153, 1409, 2689, 2433]),
  (652000, [3966, 3326, 254, 2302, 3073, 3457, 897, 2945]),
  (653000, [3326, 2302, 766, 3838, 1921, 65, 2113, 1089]),
  (654000, [2814, 3838, 1790, 1, 3137, 2625, 577, 3649]),
  (655000, [510, 2558, 3582, 1022, 3649, 2369, 1601]),
  (656000, [2558, 3582, 1022, 3070, 1601, 1345, 65]),
  (657000, [2046, 1025, 4094, 513, 3585, 833, 3969, 3393]),
  (658000, [1025, 1, 2561, 513, 2881, 3905, 1857]),
  (659000, [2561, 513, 257, 3585, 193, 321, 705, 3265]),
  (660000, [257, 3585, 1281, 3329, 3777, 2753, 1217]),
  (661000, [769, 2817, 1793, 129, 2497, 961, 1473, 449]),
  (662000, [1793, 129, 2177, 3201, 3009, 1473, 1985, 4033]),
  (663000, [129, 2177, 3201, 1921, 3105, 1985, 1057]),
  (664000, [3713, 385, 1665, 1409, 2113, 3617, 1729, 545]),
  (665000, [385, 1409, 2433, 3457, 545, 3105, 2593, 2337]),
  (666000, [1409, 2433, 3457, 897, 801, 2081, 1313])
]
theorem bigChunk_ok_12 : bigChunk12.all (fun p => Nat.mod p.1 2 == 0 && coversBlock p.1 (p.2.map (getQ qTree))) = true := by decide
theorem bigChunk_fst_12 : (List.range 50).all (fun j => (bigChunk12.map Prod.fst).getD j 0 == 617000 + 1000 * j) = true := by decide
theorem bigChunk_len_12 : bigChunk12.length = 50 := by decide
def bigChunk13 : List (Nat × List Nat) := [
(667000, [897, 2945, 1921, 1089, 193, 289, 1569, 3361]),
  (668000, [65, 2113, 1089, 3137, 3873, 3521, 2241]),
  (669000, [2625, 577, 3649, 2369, 3393, 2849, 33, 161]),
  (670000, [1345, 833, 3393, 2881, 3233, 1825, 2721, 1185]),
  (671000, [833, 3393, 2881, 1857, 2465, 417, 1697, 3745]),
  (672000, [833, 3393, 2881, 3905, 3489, 1441, 2977, 929]),
  (673000, [2881, 3905, 1857, 193, 1825, 2977, 1953, 4001]),
  (674000, [705, 3265, 3777, 2753, 1121, 609, 2145, 2657]),
  (675000, [3777, 2753, 2497, 961, 3681, 2209, 353, 2401]),
  (676000, [961, 1473, 3009, 1985, 1889, 97, 865, 3937]),
  (677000, [4033, 3105, 1057, 3617, 545, 2273, 3169, 2913, 1249]),
  (678000, [3105, 1057, 3617, 545, 1761, 1633, 673, 737]),
  (679000, [3617, 2337, 801, 289, 2465, 481, 3297, 2785]),
  (680000, [2337, 801, 1313, 3361, 3745, 993, 3809, 2529]),
  (681000, [801, 3361, 3873, 161, 3041, 2017, 1377]),
  (682000, [3873, 161, 3233, 1825, 4001, 4065, 3553, 2065]),
  (683000, [3873, 161, 3233, 2721, 737, 529, 1505, 3089]),
  (684000, [161, 3233, 2721, 1185, 2465, 2577, 225, 3601]),
  (685000, [2721, 2465, 417, 1697, 2017, 2321, 273, 1297]),
  (686000, [2465, 417, 3745, 3489, 2145, 3345, 1041, 2833]),
  (687000, [3489, 1441, 2977, 2145, 145, 1809, 3857]),
  (688000, [1953, 4001, 1121, 609, 2145, 657, 1169, 3217]),
  (689000, [609, 2657, 3681, 2401, 1889, 3729, 1553, 2449]),
  (690000, [3681, 353, 2401, 1889, 1425, 3425, 2705, 3473]),
  (691000, [1889, 865, 3937, 2913, 2961, 1681, 913, 1937]),
  (692000, [2273, 1249, 1761, 737, 81, 3985, 2193, 2129]),
  (693000, [1761, 481, 2785, 993, 593, 3153, 401]),
  (694000, [993, 3041, 2017, 4065, 593, 1617, 2641, 337]),
  (695000, [993, 3041, 2017, 4065, 1361, 2385, 3409]),
  (696000, [2017, 4065, 2065, 3089, 2321, 17, 1105, 849]),
  (697000, [2065, 529, 3089, 2577, 3729, 209, 3921, 2897]),
  (698000, [529, 2577, 3601, 273, 3665, 2257, 785]),
  (699000, [2577, 3601, 2321, 1297, 2897, 1873, 721, 1233]),
  (700000, [1297, 3345, 2833, 145, 209, 1745, 3281, 3793]),
  (701000, [145, 1809, 3857, 657, 2513, 2769, 1489, 3537]),
  (702000, [145, 657, 1169, 3217, 3473, 4049, 2001, 3025]),
  (703000, [657, 3217, 3729, 2449, 2769, 561, 3121, 1585]),
  (704000, [2449, 1425, 3473, 2961, 2641, 305, 465, 2353]),
  (705000, [1425, 3473, 2961, 913, 1073, 1329, 305, 3377]),
  (706000, [2961, 1937, 81, 3985, 2609, 2865, 977, 817]),
  (707000, [81, 3985, 2129, 593, 2225, 1201, 1841]),
  (708000, [593, 1617, 2641, 337, 3249, 689, 2737, 1713]),
  (709000, [337, 1361, 2385, 3409, 817, 3761, 177]),
  (710000, [1361, 3409, 849, 3921, 3761, 433, 2481, 1457]),
  (711000, [849, 209, 3921, 2897, 4049, 3505, 1969, 945]),
  (712000, [209, 3921, 2897, 721, 113, 3633, 2097]),
  (713000, [2257, 721, 1233, 1745, 2737, 3185, 1137, 49]),
  (714000, [721, 1745, 3281, 3793, 2993, 2673, 4017, 625]),
  (715000, [2513, 1489, 3537, 561, 3121, 3697, 3889, 369]),
  (716000, [2513, 1489, 3537, 4049, 3441, 2161, 2417, 881])
]
theorem bigChunk_ok_13 : bigChunk13.all (fun p => Nat.mod p.1 2 == 0 && coversBlock p.1 (p.2.map (getQ qTree))) = true := by decide
theorem bigChunk_fst_13 : (List.range 50).all (fun j => (bigChunk13.map Prod.fst).getD j 0 == 667000 + 1000 * j) = true := by decide
theorem bigChunk_len_13 : bigChunk13.length = 50 := by decide
def bigChunk14 : List (Nat × List Nat) := [
(717000, [4049, 561, 3121, 1585, 369, 2929, 1393]),
  (718000, [1585, 305, 2353, 1329, 1905, 3953, 1649]),
  (719000, [305, 2353, 1329, 3249, 1265, 753, 3953, 3313]),
  (720000, [3377, 2865, 817, 1201, 497, 2801, 3825, 1777]),
  (721000, [2865, 817, 2225, 1201, 2289, 1521, 3569, 1009]),
  (722000, [2225, 1201, 3249, 689, 3569, 2033, 9, 1033]),
  (723000, [689, 2737, 1713, 3761, 2033, 2569, 3081, 1545]),
  (724000, [433, 2481, 1457, 113, 521, 3057, 4081]),
  (725000, [2481, 1457, 3505, 1969, 2417, 265, 3593, 2545]),
  (726000, [1969, 945, 113, 3185, 3825, 241, 1289, 3337]),
  (727000, [113, 3185, 1137, 3313, 2825, 777, 2313]),
  (728000, [3185, 1137, 2673, 625, 1393, 3849, 137, 1801]),
  (729000, [2673, 625, 3697, 369, 2697, 649, 2185]),
  (730000, [3697, 369, 3441, 2417, 2801, 2057, 393, 3721]),
  (731000, [3441, 2417, 881, 1393, 3465, 3209, 2441, 905]),
  (732000, [1905, 3953, 1265, 753, 649, 73, 1417, 2121]),
  (733000, [3953, 1265, 753, 2801, 2633, 1929, 3145, 1609]),
  (734000, [753, 3313, 497, 2801, 3657, 585, 1673, 329]),
  (735000, [497, 3825, 1777, 1521, 3569, 2377, 1097, 1353]),
  (736000, [1521, 3569, 1009, 2033, 2441, 1865, 2889, 3913]),
  (737000, [1033, 2569, 3081, 1545, 2377, 1161, 2953, 3401]),
  (738000, [2569, 1545, 521, 265, 2889, 2249, 201, 1225]),
  (739000, [265, 3593, 1289, 2825, 3785, 1737, 2761]),
  (740000, [265, 1289, 3337, 137, 1481, 969, 2505, 3529]),
  (741000, [3337, 2825, 777, 3849, 3209, 3017, 457, 1993]),
  (742000, [2825, 777, 3849, 137, 3113, 4041, 2089, 1065]),
  (743000, [3849, 137, 1801, 3529, 3625, 3977, 1577]),
  (744000, [2697, 649, 393, 3465, 2345, 3273, 297, 1321]),
  (745000, [393, 3465, 2441, 905, 2857, 3369, 553, 809]),
  (746000, [3465, 905, 73, 1417, 1833, 169, 713]),
  (747000, [73, 2121, 2633, 585, 3881, 2601, 3145]),
  (748000, [2633, 1609, 3657, 585, 3241, 681, 841, 2217]),
  (749000, [3657, 329, 2377, 1865, 3241, 2729, 41, 3753]),
  (750000, [2377, 1353, 1865, 2249, 2985, 937, 1449, 3497]),
  (751000, [1865, 3913, 2249, 201, 1225, 4009, 105, 2153, 1129]),
  (752000, [2249, 201, 1225, 969, 617, 2473, 1193]),
  (753000, [1225, 3785, 1737, 2761, 1641, 1961, 2665, 361]),
  (754000, [3785, 1737, 1481, 969, 681, 2409, 2665, 1385]),
  (755000, [1481, 969, 3529, 4041, 2921, 3945, 3689]),
  (756000, [3113, 4041, 2089, 2345, 1257, 2281, 1897, 233]),
  (757000, [3113, 1065, 3625, 2345, 3433, 3817, 745]),
  (758000, [3625, 1577, 2345, 1321, 1001, 425, 3305, 1513]),
  (759000, [2345, 297, 1321, 2857, 1897, 2025, 3177, 3049]),
  (760000, [2857, 1833, 169, 3881, 2025, 3561, 2537, 4073]),
  (761000, [1833, 169, 3881, 3241, 3753, 25, 1705, 3097]),
  (762000, [3241, 681, 2729, 3753, 2585, 489, 1049, 1561]),
  (763000, [3241, 681, 2729, 3753, 537, 873, 3609, 281]),
  (764000, [3753, 2985, 937, 1449, 793, 2329, 3353]),
  (765000, [2985, 937, 1449, 1129, 1305, 2841, 2793]),
  (766000, [2153, 1129, 617, 1385, 3865, 1817, 2841, 153])
]
theorem bigChunk_ok_14 : bigChunk14.all (fun p => Nat.mod p.1 2 == 0 && coversBlock p.1 (p.2.map (getQ qTree))) = true := by decide
theorem bigChunk_fst_14 : (List.range 50).all (fun j => (bigChunk14.map Prod.fst).getD j 0 == 717000 + 1000 * j) = true := by decide
theorem bigChunk_len_14 : bigChunk14.length = 50 := by decide
def bigChunk15 : List (Nat × List Nat) := [
(767000, [617, 1641, 2665, 361, 793, 3225, 2713, 665]),
  (768000, [1641, 361, 2409, 1385, 409, 1433, 3737, 2457]),
  (769000, [2921, 3945, 1257, 2281, 3561, 921, 2201, 1177]),
  (770000, [3945, 1257, 2281, 1897, 3993, 1689, 2969, 1945]),
  (771000, [1257, 2281, 233, 3817, 89, 1769, 3481, 2137]),
  (772000, [3817, 1001, 1513, 2025, 2649, 3161, 1113, 601]),
  (773000, [1001, 1513, 2025, 3049, 3561, 1369, 3673, 345]),
  (774000, [2025, 3049, 4073, 3609, 2393, 857, 1625]),
  (775000, [4073, 25, 3097, 2585, 1113, 217, 2265, 3929]),
  (776000, [3097, 2585, 1049, 1561, 729, 2905, 2073, 3289]),
  (777000, [1561, 3609, 281, 793, 729, 1241, 473, 2521]),
  (778000, [281, 793, 2329, 1305, 3801, 1497, 2969]),
  (779000, [793, 3353, 1305, 2841, 4057, 2009, 3545, 3033]),
  (780000, [3865, 1817, 153, 2713, 89, 57, 985, 3033]),
  (781000, [3865, 153, 3225, 2713, 57, 3129, 2105, 1081]),
  (782000, [3225, 2713, 665, 3737, 2617, 1753, 3641, 1593]),
  (783000, [1433, 2457, 921, 2969, 3289, 313, 2777, 1337]),
  (784000, [921, 3993, 2969, 1945, 3385, 2873, 569, 1849]),
  (785000, [3993, 1945, 89, 2137, 2521, 2361, 3417, 185]),
  (786000, [89, 2137, 2649, 3161, 1625, 697, 3257, 1209]),
  (787000, [2649, 3161, 601, 3673, 2745, 1721, 3897, 3769]),
  (788000, [1369, 345, 2393, 729, 2489, 1465, 1881]),
  (789000, [857, 217, 2265, 3929, 2905, 3513, 2233, 953]),
  (790000, [217, 2265, 729, 3289, 473, 1977, 4025, 3001]),
  (791000, [729, 3289, 473, 2521, 1145, 2233, 2169]),
  (792000, [473, 2521, 1497, 4057, 825, 633, 2681, 1657]),
  (793000, [4057, 2009, 3545, 3129, 3705, 2425, 441, 377]),
  (794000, [4057, 2009, 3033, 2617, 377, 2937, 889, 1913]),
  (795000, [57, 3129, 2105, 2617, 3897, 2297, 249, 1273]),
  (796000, [3129, 2105, 1081, 2617, 1657, 1785, 2809, 3833]),
  (797000, [2617, 3641, 1593, 313, 3449, 121, 3321]),
  (798000, [1337, 3385, 2873, 1849, 2553, 3961, 1529]),
  (799000, [1849, 185, 697, 3257, 2553, 1017, 1401]),
  (800000, [185, 697, 3257, 1209, 5, 3065, 4089, 3193]),
  (801000, [697, 3257, 1209, 1721, 5, 2053, 1029]),
  (802000, [2745, 1721, 3769, 3513, 3065, 2565, 2041, 1541]),
  (803000, [2489, 1465, 3513, 4025, 1529, 261, 3577, 2309]),
  (804000, [953, 1977, 4025, 3001, 773, 761, 3589, 3333]),
  (805000, [1977, 4025, 3001, 3705, 3845, 505, 1285, 133]),
  (806000, [633, 2681, 1657, 3705, 1913, 517, 2181, 1157]),
  (807000, [1657, 3705, 2425, 377, 2693, 3205, 1797, 645]),
  (808000, [3705, 2425, 377, 2937, 1669, 2437, 3717]),
  (809000, [2937, 889, 1913, 2553, 1413, 3077, 389]),
  (810000, [1785, 2809, 3833, 2553, 1529, 3461, 2821, 2949]),
  (811000, [1785, 2809, 3833, 2553, 3141, 2117, 3973, 581]),
  (812000, [2553, 1529, 1017, 5, 1605, 2629, 1093]),
  (813000, [1017, 5, 3065, 4089, 133, 325, 69, 3653]),
  (814000, [1017, 5, 3065, 4089, 1797, 1925, 3397, 1349]),
  (815000, [5, 2053, 1029, 1541, 3909, 2373, 1221, 3269]),
  (816000, [1029, 2565, 1541, 773, 1093, 2757, 2885, 1861])
]
theorem bigChunk_ok_15 : bigChunk15.all (fun p => Nat.mod p.1 2 == 0 && coversBlock p.1 (p.2.map (getQ qTree))) = true := by decide
theorem bigChunk_fst_15 : (List.range 50).all (fun j => (bigChunk15.map Prod.fst).getD j 0 == 767000 + 1000 * j) = true := by decide
theorem bigChunk_len_15 : bigChunk15.length = 50 := by decide
def bigChunk16 : List (Nat × List Nat) := [
(817000, [2565, 1541, 261, 773, 1733, 453, 901]),
  (818000, [261, 2309, 773, 1285, 1093, 197, 3781, 3525]),
  (819000, [773, 3845, 133, 2181, 2501, 837, 3013, 965]),
  (820000, [3845, 133, 2181, 1157, 2629, 37, 1061, 2085]),
  (821000, [1157, 2693, 3205, 645, 3109, 2597, 549, 1573]),
  (822000, [2693, 645, 1669, 2437, 2373, 293, 4037, 3621]),
  (823000, [1669, 2437, 3717, 389, 709, 1477, 2245, 2341]),
  (824000, [1413, 3461, 2949, 3141, 2757, 1989, 1317, 2853]),
  (825000, [3141, 2117, 3973, 581, 549, 1829, 2341, 805]),
  (826000, [3141, 581, 1605, 2629, 3653, 2213, 165, 3877]),
  (827000, [325, 3653, 3397, 1349, 2853, 677, 2725, 1701]),
  (828000, [325, 3397, 1349, 2373, 2853, 1189, 2245, 2469]),
  (829000, [3909, 1221, 3269, 2757, 37, 2981, 1957, 1445]),
  (830000, [1221, 3269, 2757, 453, 3749, 421, 3493, 4005]),
  (831000, [2757, 1733, 453, 3525, 2149, 101, 933]),
  (832000, [453, 3781, 3525, 2501, 3173, 1125, 2661, 613]),
  (833000, [3525, 3013, 965, 37, 3685, 2405, 1637, 3429]),
  (834000, [3013, 37, 1061, 2085, 3941, 3365, 1893, 2917]),
  (835000, [37, 1061, 2085, 3109, 869, 357, 741, 229]),
  (836000, [1573, 293, 3621, 2341, 2789, 3813, 485]),
  (837000, [293, 2341, 1317, 2853, 741, 1765, 997, 2533]),
  (838000, [2341, 1317, 2853, 1829, 2533, 1253, 3301, 1509]),
  (839000, [2853, 1829, 805, 2213, 3045, 3813, 1381]),
  (840000, [1829, 2213, 165, 3877, 997, 2277, 2021, 21]),
  (841000, [2213, 165, 3877, 2725, 2069, 4069, 3237]),
  (842000, [677, 2725, 1701, 2469, 21, 533, 3093]),
  (843000, [2469, 2981, 1957, 1445, 1557, 2581, 3557]),
  (844000, [2981, 1957, 3493, 4005, 2661, 1045, 277, 3605]),
  (845000, [2149, 101, 3173, 1125, 2405, 3349, 789, 1301]),
  (846000, [2149, 3173, 1125, 613, 277, 2197, 3861, 1813]),
  (847000, [2661, 613, 3685, 1637, 3221, 1173, 149]),
  (848000, [2405, 3429, 3941, 1893, 2917, 3733, 2709, 1685]),
  (849000, [3941, 1893, 2917, 2789, 3477, 405, 1429]),
  (850000, [741, 2789, 3813, 1253, 2197, 2453, 917, 1941]),
  (851000, [3813, 485, 997, 2533, 917, 2965, 3989, 85]),
  (852000, [997, 3045, 2021, 4069, 2133, 3157, 2837]),
  (853000, [3045, 2021, 21, 4069, 1557, 1109, 3157, 2325]),
  (854000, [3045, 2021, 21, 4069, 1685, 2645, 3669, 1621]),
  (855000, [2021, 21, 2069, 4069, 2581, 341, 1365, 3413, 2901]),
  (856000, [2069, 533, 3093, 1557, 213, 1877, 3925, 2261]),
  (857000, [533, 1557, 2581, 277, 1237, 853, 2389]),
  (858000, [277, 3605, 3349, 1301, 2773, 3285, 725, 1749]),
  (859000, [277, 3605, 3349, 1301, 3541, 469, 981, 1493]),
  (860000, [3349, 789, 2197, 3861, 53, 3029, 2101, 4053]),
  (861000, [2197, 3861, 3221, 1173, 3125, 1077, 661]),
  (862000, [3733, 2709, 1685, 3477, 3925, 2613, 1077, 565]),
  (863000, [3733, 1685, 3477, 1429, 3797, 1589, 3637, 309]),
  (864000, [3477, 405, 1429, 2453, 3381, 2357, 2517]),
  (865000, [1941, 3989, 85, 2133, 2645, 597, 1333, 2005]),
  (866000, [3989, 85, 2133, 3669, 181, 3893, 821])
]
theorem bigChunk_ok_16 : bigChunk16.all (fun p => Nat.mod p.1 2 == 0 && coversBlock p.1 (p.2.map (getQ qTree))) = true := by decide
theorem bigChunk_fst_16 : (List.range 50).all (fun j => (bigChunk16.map Prod.fst).getD j 0 == 817000 + 1000 * j) = true := by decide
theorem bigChunk_len_16 : bigChunk16.length = 50 := by decide
def bigChunk17 : List (Nat × List Nat) := [
(867000, [3157, 2645, 3669, 341, 2229, 1205, 1845]),
  (868000, [2645, 3669, 1621, 1365, 1237, 2741, 1717, 3765]),
  (869000, [3669, 341, 1365, 3413, 2229, 2485, 3253, 3509]),
  (870000, [1365, 3413, 2901, 1877, 853, 437, 1461, 2997]),
  (871000, [213, 1877, 3925, 2261, 1141, 4021, 117, 2165]),
  (872000, [2773, 3285, 725, 3541, 3189, 2677, 629, 3701]),
  (873000, [1749, 3541, 469, 981, 2421, 949, 1653, 373]),
  (874000, [3541, 981, 1493, 53, 3445, 885, 1973, 2933]),
  (875000, [53, 2101, 4053, 1333, 2869, 1909, 1397, 3957]),
  (876000, [3125, 2613, 565, 1589, 181, 245, 1269, 2293]),
  (877000, [2613, 1589, 3637, 2741, 757, 2805, 3829, 501]),
  (878000, [309, 3381, 2357, 1333, 1845, 3573, 1525, 3317]),
  (879000, [3381, 181, 3893, 821, 757, 2549, 693, 1013]),
  (880000, [181, 3893, 2229, 1845, 2293, 1781, 2037, 3061]),
  (881000, [181, 3893, 2229, 1845, 3085, 4085, 2573, 525]),
  (882000, [1205, 2741, 1717, 3765, 1549, 949, 13]),
  (883000, [2741, 1717, 3765, 2485, 2317, 3597, 269, 1293]),
  (884000, [2485, 3509, 1461, 2997, 3341, 2829, 781, 1805]),
  (885000, [2997, 1141, 4021, 117, 757, 2189, 3853, 141]),
  (886000, [1141, 4021, 117, 2165, 653, 1165, 2061]),
  (887000, [2677, 3701, 2421, 1653, 397, 3213, 3725]),
  (888000, [2421, 3445, 885, 1909, 2549, 909, 3469, 2957]),
  (889000, [3445, 885, 2933, 1269, 1933, 3981, 77, 2125]),
  (890000, [1909, 3957, 245, 1269, 2637, 3149, 1101, 1613]),
  (891000, [245, 1269, 2293, 2805, 2381, 589, 2445, 333]),
  (892000, [3829, 501, 3573, 1525, 2037, 845, 1037, 3405]),
  (893000, [3573, 1525, 1013, 3061, 3661, 1869, 1421, 3917]),
  (894000, [1013, 2037, 3061, 4085, 205, 1357, 909, 3277]),
  (895000, [3085, 2573, 525, 13, 2765, 2253, 1677]),
  (896000, [3085, 2573, 525, 1549, 3597, 2701, 1741, 3789]),
  (897000, [2317, 269, 1293, 2829, 2509, 1229, 589, 717]),
  (898000, [1293, 3341, 2829, 781, 1485, 3533, 3405, 973]),
  (899000, [2829, 781, 1805, 3853, 1997, 3021, 3533, 4045]),
  (900000, [2189, 141, 653, 1165, 1485, 1069, 2893, 2093]),
  (901000, [653, 397, 3725, 3469, 3629, 1581, 557, 2605]),
  (902000, [397, 3725, 909, 3469, 2349, 45, 461, 1325]),
  (903000, [909, 3469, 2957, 1933, 813, 3117, 2861]),
  (904000, [3981, 77, 2125, 2637, 301, 3373, 2221, 173]),
  (905000, [2637, 1613, 2381, 845, 3661, 2733, 3245, 1197]),
  (906000, [2381, 333, 845, 205, 1709, 3757, 1837]),
  (907000, [845, 1869, 3917, 205, 1453, 941, 3501, 2989]),
  (908000, [1869, 3917, 205, 3277, 2157, 4013, 685, 109]),
  (909000, [3277, 2765, 1741, 3789, 1453, 621, 1965, 3181]),
  (910000, [2765, 1741, 3789, 3533, 3693, 1645, 941]),
  (911000, [2509, 1485, 3533, 973, 365, 3885, 429, 2413]),
  (912000, [2509, 1485, 3533, 1581, 877, 3437, 3949, 2925]),
  (913000, [3533, 973, 1997, 3021, 3309, 1261, 237, 2285]),
  (914000, [4045, 1069, 2093, 3629, 3821, 1773, 1901, 2797]),
  (915000, [1069, 2093, 3629, 1581, 1517, 2541, 493, 3565]),
  (916000, [3629, 1581, 557, 2349, 1005, 3053, 2477, 2029])
]
theorem bigChunk_ok_17 : bigChunk17.all (fun p => Nat.mod p.1 2 == 0 && coversBlock p.1 (p.2.map (getQ qTree))) = true := by decide
theorem bigChunk_fst_17 : (List.range 50).all (fun j => (bigChunk17.map Prod.fst).getD j 0 == 867000 + 1000 * j) = true := by decide
theorem bigChunk_len_17 : bigChunk17.length = 50 := by decide
def bigChunk18 : List (Nat × List Nat) := [
(917000, [2349, 1325, 813, 2861, 4077, 1389, 2541]),
  (918000, [813, 2861, 2221, 3245, 3101, 2077, 2589, 1565]),
  (919000, [2221, 173, 2733, 3245, 285, 3613, 541]),
  (920000, [2733, 1709, 3757, 1453, 1821, 3357, 797, 2845]),
  (921000, [1709, 3757, 1453, 941, 3869, 29, 2333]),
  (922000, [941, 3501, 2989, 109, 1181, 2669, 2205, 157]),
  (923000, [2157, 109, 621, 3181, 3229, 669, 1133]),
  (924000, [621, 3181, 3693, 1645, 365, 2461, 3741, 413, 1437]),
  (925000, [3693, 1645, 365, 2413, 3741, 1693, 3485, 3997]),
  (926000, [365, 2413, 877, 3437, 2541, 2141, 1117, 93, 3165]),
  (927000, [877, 3949, 2925, 1261, 2653, 749, 1309, 605]),
  (928000, [3309, 1261, 2285, 3821, 2029, 3677, 2717, 1629]),
  (929000, [3821, 1517, 2541, 4077, 1053, 2397, 349, 1373]),
  (930000, [3565, 1005, 3053, 2077, 3421, 861, 349, 2909]),
  (931000, [3053, 2029, 4077, 2077, 3165, 1885, 1629, 221]),
  (932000, [3101, 2077, 2589, 541, 2269, 1629, 925, 1245]),
  (933000, [2589, 1565, 285, 3613, 2653, 1757, 2781, 477]),
  (934000, [285, 3613, 1821, 2845, 1501, 1949, 3933, 989]),
  (935000, [1821, 3357, 797, 2845, 4061, 733, 3037, 2013]),
  (936000, [3869, 1181, 2205, 3229, 2109, 2973, 3549, 1085]),
  (937000, [1181, 2205, 157, 3229, 3133, 3293, 2525, 573]),
  (938000, [3229, 669, 2461, 3741, 2717, 1597, 3645, 2621]),
  (939000, [2461, 3741, 413, 1437, 2365, 61, 317]),
  (940000, [3997, 2141, 1117, 3165, 2877, 3389, 317, 829]),
  (941000, [2141, 1117, 93, 3165, 189, 3901, 1341]),
  (942000, [2653, 605, 3677, 2397, 2781, 3261, 2237, 1213]),
  (943000, [3677, 1629, 2397, 3421, 989, 1469, 701, 445]),
  (944000, [2397, 1373, 3421, 861, 957, 3805, 1853, 3517]),
  (945000, [3421, 861, 2909, 1885, 1981, 2749, 3005, 4029]),
  (946000, [221, 2269, 1245, 1757, 1085, 637, 3197, 2173]),
  (947000, [2269, 1245, 1757, 4061, 3773, 1661, 1149]),
  (948000, [1757, 477, 1501, 4061, 3453, 3709, 381, 1405]),
  (949000, [1501, 989, 4061, 2013, 3645, 125, 2429, 2941]),
  (950000, [4061, 3037, 2013, 1085, 893, 1917, 2429]),
  (951000, [2109, 1085, 3133, 573, 765, 3325, 3965, 253]),
  (952000, [573, 1597, 3645, 2621, 2813, 1789, 2301]),
  (953000, [3645, 2365, 317, 2877, 3901, 3837, 2493, 509]),
  (954000, [2365, 2877, 3389, 3901, 2813, 3581, 1277, 2557]),
  (955000, [2877, 3389, 829, 189, 1469, 3, 1725, 1533]),
  (956000, [189, 3901, 3261, 2237, 1027, 4093, 515, 1021]),
  (957000, [3261, 2237, 1213, 1469, 3587, 2685, 3075]),
  (958000, [1469, 445, 957, 3517, 1981, 2307, 2563, 1539]),
  (959000, [957, 3517, 1981, 4029, 1283, 1795, 3331, 3843]),
  (960000, [1981, 4029, 637, 3197, 2557, 131, 2045, 2179]),
  (961000, [637, 3197, 2173, 1661, 643, 1155, 259, 2691]),
  (962000, [3453, 3709, 381, 2941, 1283, 387, 3715, 2435]),
  (963000, [3453, 1405, 2941, 765, 899, 3203, 2947, 3459]),
  (964000, [2941, 1917, 765, 3965, 2115, 67, 1923, 1091]),
  (965000, [765, 3325, 2813, 1789, 3581, 579, 387, 3139]),
  (966000, [765, 3325, 2813, 1789, 3651, 1603, 2051])
]
theorem bigChunk_ok_18 : bigChunk18.all (fun p => Nat.mod p.1 2 == 0 && coversBlock p.1 (p.2.map (getQ qTree))) = true := by decide
theorem bigChunk_fst_18 : (List.range 50).all (fun j => (bigChunk18.map Prod.fst).getD j 0 == 917000 + 1000 * j) = true := by decide
theorem bigChunk_len_18 : bigChunk18.length = 50 := by decide
def bigChunk19 : List (Nat × List Nat) := [
(967000, [2813, 1789, 3837, 509, 2115, 3069, 771, 323]),
  (968000, [3837, 509, 3581, 2557, 2371, 1347, 3395, 835]),
  (969000, [3581, 3, 1027, 4093, 3907, 2883, 1667, 1859]),
  (970000, [3, 1027, 4093, 515, 323, 3267, 707, 1219]),
  (971000, [1027, 515, 3587, 3075, 2755, 3779, 3971]),
  (972000, [3587, 2307, 1539, 1795, 1475, 451, 1731]),
  (973000, [2307, 1283, 1795, 3331, 963, 195, 1411, 3523]),
  (974000, [1795, 3843, 131, 2179, 4035, 1987, 2819, 35]),
  (975000, [131, 2179, 643, 1155, 2595, 2243, 35, 1571]),
  (976000, [643, 1155, 2691, 3715, 1315, 3619, 291, 2339]),
  (977000, [387, 3715, 2435, 899, 579, 3619, 1059, 2851]),
  (978000, [899, 2947, 3459, 1091, 1827, 163, 3363, 3875]),
  (979000, [2115, 67, 1923, 1091, 2211, 547, 2627]),
  (980000, [579, 3139, 3651, 1603, 3235, 1187, 2083]),
  (981000, [3651, 323, 2371, 1347, 1731, 2723, 3011, 3747, 419]),
  (982000, [323, 2371, 1347, 3395, 3235, 1699, 2499, 1443]),
  (983000, [3395, 835, 3907, 1859, 1987, 1955, 675, 2979]),
  (984000, [3907, 2883, 1859, 2755, 4003, 2467, 931, 2147]),
  (985000, [3267, 707, 1219, 2755, 2147, 2659, 1123, 3171]),
  (986000, [3779, 1475, 451, 963, 2979, 355, 3107, 2403]),
  (987000, [1475, 963, 3523, 4035, 1987, 99, 611, 1635]),
  (988000, [963, 4035, 1987, 1315, 867, 1187, 2403, 2915]),
  (989000, [4035, 35, 2595, 1571, 1891, 3427, 3491]),
  (990000, [2595, 1571, 1315, 3619, 2275, 227, 803, 1251]),
  (991000, [1315, 291, 2339, 2851, 2467, 2787, 2915, 1763]),
  (992000, [2851, 1827, 163, 3875, 611, 739, 2531, 483]),
  (993000, [163, 3875, 2211, 419, 3811, 1379, 1507, 3555]),
  (994000, [2211, 3235, 1187, 3747, 3939, 2019, 3043, 995]),
  (995000, [3235, 2723, 3747, 1699, 4067, 19, 1043, 3091]),
  (996000, [419, 1443, 1955, 4003, 1635, 2067, 3299, 531]),
  (997000, [1443, 1955, 2979, 2467, 3603, 275, 1555]),
  (998000, [1955, 4003, 2147, 2659, 787, 2323, 2579, 3347]),
  (999000, [2147, 2659, 1123, 3171, 3347, 3683, 1299, 2835])
]
theorem bigChunk_ok_19 : bigChunk19.all (fun p => Nat.mod p.1 2 == 0 && coversBlock p.1 (p.2.map (getQ qTree))) = true := by decide
theorem bigChunk_fst_19 : (List.range 33).all (fun j => (bigChunk19.map Prod.fst).getD j 0 == 967000 + 1000 * j) = true := by decide
theorem bigChunk_len_19 : bigChunk19.length = 33 := by decide

theorem bigChunk_sound (ch : List (Nat × List Nat)) (base len : Nat)
    (hok : ch.all (fun p => Nat.mod p.1 2 == 0 && coversBlock p.1 (p.2.map (getQ qTree))) = true)
    (hfst : (List.range len).all (fun j => (ch.map Prod.fst).getD j 0 == base + 1000 * j) = true)
    (hlen : ch.length = len)
    {x1 : Nat} (hx_ev : Even x1) (hx_lo : base ≤ x1) (hx_hi : x1 < base + 1000 * len) :
    ∃ x5 ≤ x1, Nat.Prime x5 ∧ (Nat.Prime (x1 - 10 - x5) ∨ Nat.Prime (x1 - 20 - x5)) := by
  let j := (x1 - base) / 1000
  have hj_lt : j < len := by omega
  have hx_eq : base + 1000 * j ≤ x1 ∧ x1 < (base + 1000 * j) + 1000 := by omega
  have hj_len : j < ch.length := hlen ▸ hj_lt
  have hmem : ch[j] ∈ ch := List.getElem_mem hj_len
  rw [List.all_eq_true] at hfst
  have hj_eq : (ch.map Prod.fst).getD j 0 = base + 1000 * j := by
    have := hfst j (List.mem_range.mpr hj_lt)
    simpa [beq_iff_eq] using this
  have hp1 : ch[j].1 = base + 1000 * j := by
    simpa [List.getD_eq_getElem?_getD, hj_len] using hj_eq
  rw [List.all_eq_true] at hok
  have hpok := hok ch[j] hmem
  simp only [Bool.and_eq_true, beq_iff_eq] at hpok
  have hqs_prime : ∀ q ∈ ch[j].2.map (getQ qTree), Nat.Prime q := by
    intro q hq
    rw [List.mem_map] at hq
    rcases hq with ⟨idx, _, rfl⟩
    exact (getQ_prime qTree qTree_ok idx).1
  exact coversBlock_sound hpok.1 hx_ev (hp1 ▸ hx_eq.1) (hp1 ▸ hx_eq.2) hqs_prime hpok.2

theorem bigBuckets_sound {x1 : Nat} (hx_ev : Even x1) (hx_lo : 17000 ≤ x1) (hx_lt : x1 < 1000000) :
    ∃ x5 ≤ x1, Nat.Prime x5 ∧ (Nat.Prime (x1 - 10 - x5) ∨ Nat.Prime (x1 - 20 - x5)) := by
  let c := (x1 - 17000) / 50000
  have hc_lt : c < 20 := by omega

  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 ∨ c = 16 ∨ c = 17 ∨ c = 18 ∨ c = 19) with hc0|hc1|hc2|hc3|hc4|hc5|hc6|hc7|hc8|hc9|hc10|hc11|hc12|hc13|hc14|hc15|hc16|hc17|hc18|hc19
  · exact bigChunk_sound bigChunk0 17000 50 bigChunk_ok_0 bigChunk_fst_0 bigChunk_len_0 hx_ev (by omega) (by omega)
  · exact bigChunk_sound bigChunk1 67000 50 bigChunk_ok_1 bigChunk_fst_1 bigChunk_len_1 hx_ev (by omega) (by omega)
  · exact bigChunk_sound bigChunk2 117000 50 bigChunk_ok_2 bigChunk_fst_2 bigChunk_len_2 hx_ev (by omega) (by omega)
  · exact bigChunk_sound bigChunk3 167000 50 bigChunk_ok_3 bigChunk_fst_3 bigChunk_len_3 hx_ev (by omega) (by omega)
  · exact bigChunk_sound bigChunk4 217000 50 bigChunk_ok_4 bigChunk_fst_4 bigChunk_len_4 hx_ev (by omega) (by omega)
  · exact bigChunk_sound bigChunk5 267000 50 bigChunk_ok_5 bigChunk_fst_5 bigChunk_len_5 hx_ev (by omega) (by omega)
  · exact bigChunk_sound bigChunk6 317000 50 bigChunk_ok_6 bigChunk_fst_6 bigChunk_len_6 hx_ev (by omega) (by omega)
  · exact bigChunk_sound bigChunk7 367000 50 bigChunk_ok_7 bigChunk_fst_7 bigChunk_len_7 hx_ev (by omega) (by omega)
  · exact bigChunk_sound bigChunk8 417000 50 bigChunk_ok_8 bigChunk_fst_8 bigChunk_len_8 hx_ev (by omega) (by omega)
  · exact bigChunk_sound bigChunk9 467000 50 bigChunk_ok_9 bigChunk_fst_9 bigChunk_len_9 hx_ev (by omega) (by omega)
  · exact bigChunk_sound bigChunk10 517000 50 bigChunk_ok_10 bigChunk_fst_10 bigChunk_len_10 hx_ev (by omega) (by omega)
  · exact bigChunk_sound bigChunk11 567000 50 bigChunk_ok_11 bigChunk_fst_11 bigChunk_len_11 hx_ev (by omega) (by omega)
  · exact bigChunk_sound bigChunk12 617000 50 bigChunk_ok_12 bigChunk_fst_12 bigChunk_len_12 hx_ev (by omega) (by omega)
  · exact bigChunk_sound bigChunk13 667000 50 bigChunk_ok_13 bigChunk_fst_13 bigChunk_len_13 hx_ev (by omega) (by omega)
  · exact bigChunk_sound bigChunk14 717000 50 bigChunk_ok_14 bigChunk_fst_14 bigChunk_len_14 hx_ev (by omega) (by omega)
  · exact bigChunk_sound bigChunk15 767000 50 bigChunk_ok_15 bigChunk_fst_15 bigChunk_len_15 hx_ev (by omega) (by omega)
  · exact bigChunk_sound bigChunk16 817000 50 bigChunk_ok_16 bigChunk_fst_16 bigChunk_len_16 hx_ev (by omega) (by omega)
  · exact bigChunk_sound bigChunk17 867000 50 bigChunk_ok_17 bigChunk_fst_17 bigChunk_len_17 hx_ev (by omega) (by omega)
  · exact bigChunk_sound bigChunk18 917000 50 bigChunk_ok_18 bigChunk_fst_18 bigChunk_len_18 hx_ev (by omega) (by omega)
  · exact bigChunk_sound bigChunk19 967000 33 bigChunk_ok_19 bigChunk_fst_19 bigChunk_len_19 hx_ev (by omega) (by omega)

theorem p_1e6_bit : Nat.testBit oddMask 1055 = true := by decide

theorem case_1e6 : ∃ x5 ≤ (1000000 : ℕ), Nat.Prime x5 ∧
    (Nat.Prime ((1000000 : ℕ) - 10 - x5) ∨ Nat.Prime ((1000000 : ℕ) - 20 - x5)) := by
  have hq : getQ qTree 3347 = 997879 := by decide
  have hqp : Nat.Prime 997879 := hq ▸ (getQ_prime qTree qTree_ok 3347).1
  have hp : Nat.Prime 2111 := oddMask_prime (k := 1055) (by decide) p_1e6_bit
  exact ⟨997879, by decide, hqp, Or.inl (by simpa only [show (1000000 : ℕ) - 10 - 997879 = 2111 by decide] using hp)⟩

end Conjectures.Cuts.Taska6d8d333c1d2d926e1f35423_aux

theorem Conjectures.Cuts.Taska6d8d333c1d2d926e1f35423 : (∀ (x1 : ℕ), Even x1 → x1 ≤ (1000000 : ℕ) → (24 : ℕ) ≤ x1 → ∃ x5 ≤ x1, Nat.Prime x5 ∧ (Nat.Prime (x1 - (10 : ℕ) - x5) ∨ Nat.Prime (x1 - (20 : ℕ) - x5))) := by
  intro x1 hx_ev hx_le hx_24
  by_cases h1e6 : x1 = 1000000
  · subst h1e6
    exact Conjectures.Cuts.Taska6d8d333c1d2d926e1f35423_aux.case_1e6
  · have hx_lt : x1 < 1000000 := by omega
    by_cases h1000 : x1 < 1000
    · exact Conjectures.Cuts.Taska6d8d333c1d2d926e1f35423_aux.tiny_sound hx_ev hx_24 h1000
    · by_cases h17000 : x1 < 17000
      · exact Conjectures.Cuts.Taska6d8d333c1d2d926e1f35423_aux.smallBuckets_sound hx_ev (by omega) h17000
      · exact Conjectures.Cuts.Taska6d8d333c1d2d926e1f35423_aux.bigBuckets_sound hx_ev (by omega) hx_lt
