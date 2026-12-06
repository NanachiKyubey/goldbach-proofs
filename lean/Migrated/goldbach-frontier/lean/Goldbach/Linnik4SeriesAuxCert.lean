import Goldbach.Linnik4SeriesCheck02
import Goldbach.Linnik4SeriesAuxTail

/-!
# 4T · the main-term certificate in real numbers (plan §2.7, item 6; §3.3)

From the kernel checks of `Linnik4SeriesCheck01/02`:

* `rows4`: the 16 divisors of `5005` and the 594 extra moduli, with periods of `4`;
* `rows4_ok`: eligible, prime to 3, distinct, `4^o ≡ 1`;
* `ret4_le`: `retained4 ≤ Σ K̄(o_d) h(d) / o_d` over the rows;
* `cert4_le`: for every `N`, `certMain (cls N) ≤ Σ_d h(d) F_{N mod 3, d}(N)`, the class function
  `F` being the signed combination of the limit laws of the design of the class of `N`;
* `coefs_facts`: the tail coefficient `tailCoef (cls N)` and the size of the coefficients.
-/

namespace Goldbach.Lk4T

open Finset Goldbach.Linnik Goldbach.Linnik4 Goldbach.LkG

noncomputable section

/-! ### Primes and moduli -/

lemma sortedLt_pairwise : ∀ l : List ℕ, sortedLt l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    simp only [sortedLt, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := sortedLt_pairwise (b :: l) h.2
    refine List.Pairwise.cons ?_ ih
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact h.1.trans (List.rel_of_pairwise_cons ih hx)

lemma isPr_prime {p : ℕ} (h : isPr p = true) : p.Prime := by
  simp only [isPr, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, ne_eq] at h
  obtain ⟨⟨h2, h3⟩, h4⟩ := h
  rw [Nat.prime_def_lt']
  refine ⟨h2, fun m hm2 hmp hdvd => ?_⟩
  have key : ∀ k, 2 ≤ k → k < 46 → k < p → ¬ k ∣ p := by
    intro k hk2 hk46 hkp hk
    rcases h4 k hk46 with (h | h) | h
    · omega
    · omega
    · exact h (Nat.mod_eq_zero_of_dvd hk)
  by_cases hm : m < 46
  · exact key m hm2 hm hmp hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with hk | hk
      · interval_cases k <;> omega
      · exact hk
    have hk46 : k < 46 := by nlinarith
    exact key k hk2 hk46 (by nlinarith) (dvd_mul_left k m)

/-- A product of distinct primes `> 3`. -/
lemma prod_primes : ∀ ps : List ℕ, (∀ p ∈ ps, p.Prime ∧ 3 < p) → ps.Nodup →
    eligible ps.prod ∧ ¬ 3 ∣ ps.prod ∧ ps.prod.primeFactors = ps.toFinset
  | [], _, _ => by
    refine ⟨⟨by simp, by simp⟩, by simp, by simp⟩
  | p :: ps, hp, hnd => by
    obtain ⟨hpp, hp3⟩ := hp p List.mem_cons_self
    have hps : ∀ q ∈ ps, q.Prime ∧ 3 < q := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    obtain ⟨hpn, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨he, h3, hpf⟩ := prod_primes ps hps hnd'
    have hcop : Nat.Coprime p ps.prod := Nat.coprime_list_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hpp (hps q hq).1).mpr fun h => hpn (h ▸ hq)
    rw [List.prod_cons]
    refine ⟨⟨Odd.mul (hpp.odd_of_ne_two (by omega)) he.1,
      (Nat.squarefree_mul hcop).mpr ⟨Irreducible.squarefree hpp, he.2⟩⟩, ?_, ?_⟩
    · intro h
      rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h | h
      · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp h; omega
      · exact h3 h
    · rw [Nat.Coprime.primeFactors_mul hcop, hpp.primeFactors, hpf, List.toFinset_cons,
        Finset.insert_eq]

lemma prod_inv_hden : ∀ ps : List ℕ, (∀ p ∈ ps, 2 ≤ p) →
    (ps.map fun p : ℕ => 1 / ((p : ℝ) - 2)).prod = 1 / (hden ps : ℝ)
  | [], _ => by simp [hden]
  | p :: ps, h => by
    have h2 := h p List.mem_cons_self
    have ih := prod_inv_hden ps fun q hq => h q (List.mem_cons_of_mem _ hq)
    have e : hden (p :: ps) = (p - 2) * hden ps := by simp [hden]
    rw [List.map_cons, List.prod_cons, ih, e, Nat.cast_mul, Nat.cast_sub h2]
    push_cast
    rw [one_div_mul_one_div]

/-- The facts carried by a successful `modOK`. -/
lemma modOK_facts {d : ℕ} {ps : List ℕ} {p : ℕ} (h : modOK d ps p = true) :
    eligible d ∧ ¬ 3 ∣ d ∧ hWeight d = 1 / (hden ps : ℝ) ∧ 0 < p ∧ 0 < oOf p ∧
      (4 : ZMod d) ^ oOf p = 1 ∧ ord d ∣ p ∧ oOf p ^ 4 + 2 ≤ 2 ^ W ∧ 0 < hden ps := by
  simp only [modOK, primesOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hs, hpr⟩, hprod⟩, hp0⟩, h2p⟩, ho4⟩ := h
  have hpr' : ∀ q ∈ ps, q.Prime ∧ 3 < q := fun q hq => by
    have := hpr q hq
    exact ⟨isPr_prime this.1, this.2⟩
  have hnd := (sortedLt_pairwise ps hs).nodup
  obtain ⟨he, h3, hpf⟩ := prod_primes ps hpr' hnd
  rw [hprod] at he h3 hpf
  have hH : 0 < hden ps := List.prod_pos fun x hx => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    have := (hpr' q hq).2; omega
  have hW : hWeight d = 1 / (hden ps : ℝ) := by
    unfold hWeight
    rw [if_pos he, hpf, List.prod_toFinset _ hnd]
    exact prod_inv_hden ps fun q hq => by have := (hpr' q hq).2; omega
  have h2 : (2 : ZMod d) ^ p = 1 := by
    have : ((2 ^ p : ℕ) : ZMod d) = 1 := by
      rw [← ZMod.natCast_mod, h2p, ZMod.natCast_mod, Nat.cast_one]
    exact_mod_cast this
  have h4 : (4 : ZMod d) ^ oOf p = 1 := by
    have e4 : (4 : ZMod d) = 2 ^ 2 := by norm_num
    unfold oOf
    split_ifs with hev
    · rw [e4, ← pow_mul, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hev), h2]
    · rw [e4, ← pow_mul, mul_comm, pow_mul, h2, one_pow]
  have ho : 0 < oOf p := by unfold oOf; split_ifs <;> omega
  refine ⟨he, h3, hW, hp0, ho, h4, ?_, ho4, hH⟩
  rw [ord_eq_orderOf]
  exact orderOf_dvd_of_pow_eq_one h2

lemma kbar_div_le {o p : ℕ} (ho : 0 < o) (hdv : o ∣ p) (hp : 0 < p) :
    Kbar p / p ≤ Kbar o / o := by
  obtain ⟨k, rfl⟩ := hdv
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; simp at hp)
  rcases Nat.eq_or_lt_of_le hk with h | h
  · subst h; simp
  · have hoR : (0 : ℝ) < o := by exact_mod_cast ho
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast h
    have h1 : Kbar (o * k) ≤ 2 := by unfold Kbar; split_ifs <;> norm_num
    have h2 : 3 / 2 ≤ Kbar o := by unfold Kbar; split_ifs <;> norm_num
    push_cast
    rw [div_le_div_iff₀ (by positivity) hoR]
    have e1 := mul_le_mul_of_nonneg_right h1 hoR.le
    have e2 : 2 * (o : ℝ) ≤ (3 / 2) * (o * k) := by nlinarith
    have e3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ o * k)
    linarith

lemma cdiv_ge (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ (cdiv a b : ℕ) := by
  unfold cdiv
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have h := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  have : a ≤ (a + b - 1) / b * b := by
    have : (a + b - 1) / b * b = a + b - 1 - (a + b - 1) % b := by
      rw [mul_comm]; omega
    omega
  exact_mod_cast this

/-! ### The table form of the class functions -/

/-- The coefficient list of a design for the target class `t`. -/
def coefs (D : Design) (κ : ℝ) (t : ℕ) : List (List ℕ × ℝ) :=
  D.map fun mc => (kinds mc.1, mc.2 * lamK κ t (kinds mc.1))

/-- The real coefficients of an integer table. -/
def tabCo (tab : List (List ℕ × ℕ × ℕ)) : List (List ℕ × ℝ) :=
  tab.map fun e => (e.1, ((e.2.1 : ℝ) - e.2.2) / 25000000)

/-- The class function mod `d` with period `o`. -/
def Fco (cs : List (List ℕ × ℝ)) (d o : ℕ) (r : ZMod d) : ℝ :=
  (cs.map fun e => e.2 * ((1 / 2) ^ e.1.length * (lawZ d o e.1 r : ℝ) / (o : ℝ) ^ e.1.length)).sum

def tailOf (cs : List (List ℕ × ℝ)) : ℝ :=
  (cs.map fun e => if e.2 < 0 then -e.2 * (1 / 2) ^ e.1.length else 0).sum

def absOf (cs : List (List ℕ × ℝ)) : ℝ := (cs.map fun e => |e.2|).sum

lemma pow_split {o : ℝ} (ho : 0 < o) {k : ℕ} (hk : k ≤ 4) :
    (1 / 2 : ℝ) ^ k / o ^ k = (2 : ℝ) ^ (4 - k) * o ^ (4 - k) / (16 * o ^ 4) := by
  obtain ⟨m, hm⟩ : ∃ m, m + k = 4 := ⟨4 - k, by omega⟩
  have e : 4 - k = m := by omega
  rw [e, show (16 : ℝ) = 2 ^ 4 by norm_num, ← hm, pow_add, pow_add]
  field_simp
  rw [← mul_pow]; norm_num

lemma Fco_tab {d o : ℕ} (ho : 0 < o) (tab : List (List ℕ × ℕ × ℕ))
    (htab : ∀ e ∈ tab, e.1.length ≤ 4) (r : ℕ) :
    Fco (tabCo tab) d o (r : ZMod d) =
      ((combF d o tab Prod.fst r : ℝ) - combF d o tab Prod.snd r) / SS o := by
  have hoR : (0 : ℝ) < o := by exact_mod_cast ho
  induction tab with
  | nil => simp [Fco, tabCo, combF]
  | cons e tab ih =>
    have ih' := ih fun e' he' => htab e' (List.mem_cons_of_mem _ he')
    have hk := htab e List.mem_cons_self
    simp only [Fco, tabCo, combF, List.map_cons, List.sum_cons] at ih' ⊢
    rw [ih']
    push_cast
    have hp := pow_split hoR hk
    have ht : (1 / 2 : ℝ) ^ e.1.length * (lawZ d o e.1 r : ℝ) / (o : ℝ) ^ e.1.length =
        (lawZ d o e.1 r : ℝ) * (2 ^ (4 - e.1.length) * (o : ℝ) ^ (4 - e.1.length)) / (16 * o ^ 4) := by
      rw [mul_comm ((1 / 2 : ℝ) ^ e.1.length), mul_div_assoc, hp]; ring
    rw [ht]
    unfold SS
    push_cast
    field_simp
    ring

lemma tabs_len (t : ℕ) : ∀ e ∈ tabOf t, 1 ≤ e.1.length ∧ e.1.length ≤ 4 := by
  unfold tabOf
  split_ifs <;> simp [tab0, tab1, tab2]

lemma rep4 (a : ℕ) : List.replicate 4 a = [a, a, a, a] := rfl
lemma rep3 (a : ℕ) : List.replicate 3 a = [a, a, a] := rfl
lemma rep2 (a : ℕ) : List.replicate 2 a = [a, a] := rfl
lemma rep1 (a : ℕ) : List.replicate 1 a = [a] := rfl
lemma rep0 (a : ℕ) : List.replicate 0 a = [] := rfl
lemma toNat2 : (2 : ℤ).toNat = 2 := rfl

lemma coefs_tab (N : ℕ) :
    coefs (designOf N) (kapOf N) (N % 3) = tabCo (tabOf (N % 3)) := by
  have h3 : N % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hD : designOf N = if N % 3 = 1 then mirror designK4 else designK4 := rfl
  have hK : kapOf N = if N % 3 = 2 then kap else -kap := rfl
  rw [hD, hK]
  interval_cases (N % 3)
  · simp only [coefs, designK4, tabCo, tabOf, tab0, kinds, lamK, kap, List.map_cons, List.map_nil,
      rep4, rep3, rep2, rep1, rep0, List.nil_append, List.cons_append]
    norm_num [sh, cl, lam3, rep4, rep3, rep2, rep1, rep0, toNat2]
  · simp only [coefs, mirror, designK4, Mono.swap, tabCo, tabOf, tab1, kinds, lamK, kap,
      List.map_cons, List.map_nil, rep4, rep3, rep2, rep1, rep0, List.nil_append, List.cons_append]
    norm_num [sh, cl, lam3, rep4, rep3, rep2, rep1, rep0, toNat2]
  · simp only [coefs, designK4, tabCo, tabOf, tab2, kinds, lamK, kap, List.map_cons, List.map_nil,
      rep4, rep3, rep2, rep1, rep0, List.nil_append, List.cons_append]
    norm_num [sh, cl, lam3, rep4, rep3, rep2, rep1, rep0, toNat2]

lemma tab_facts (N : ℕ) : tailOf (tabCo (tabOf (N % 3))) = tailCoef (cls N) ∧
    absOf (tabCo (tabOf (N % 3))) ≤ 20 := by
  have h3 : N % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hc : cls N = if N % 3 = 0 then 0 else 2 := rfl
  rw [hc]
  interval_cases (N % 3) <;>
    norm_num [tailOf, absOf, tabCo, tabOf, tab0, tab1, tab2, tailCoef, abs_of_nonneg, abs_of_neg]

/-! ### The rows and the facts from the kernel checks -/

/-- The retained moduli with their periods of `4`. -/
def rows4 : List (ℕ × ℕ) :=
  (jRows.map fun x => (x.d, oOf x.p)) ++ (xsAll.map fun x => (x.d, oOf x.p))

lemma xs_ok : xsAll.all exRow = true := by
  simp only [xsAll, List.all_append, xs00_ok, xs01_ok, xs02_ok, xs03_ok, xs04_ok, xs05_ok, xs06_ok, xs07_ok, xs08_ok, xs09_ok, xs10_ok, xs11_ok, xs12_ok, xs13_ok, xs14_ok, xs15_ok, xs16_ok, xs17_ok, xs18_ok, Bool.and_self]

lemma ex_facts {x : XRow} (hx : x ∈ xsAll) : modOK x.d x.ps x.p = true ∧ 5005 % x.d ≠ 0 ∧
    ∀ t < 3, exCheck x.d (oOf x.p) (tabOf t) (cdiv (x.zp.getD t 0 * hden x.ps * SS (oOf x.p)) E18)
      (x.zn.getD t 0 * hden x.ps * SS (oOf x.p) / E18) = true := by
  have := List.all_eq_true.mp xs_ok x hx
  simp only [exRow, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

lemma jt_facts : (∀ x ∈ jRows, modOK x.d x.ps x.p = true ∧ 5005 % x.d = 0 ∧
    TJ % (oOf x.p ^ 4 * hden x.ps) = 0) ∧
    ∀ t < 3, jtCheck 5005 TJ (jtRows jRows) (tabOf t) (cdiv (jzP.getD t 0 * (TJ * 400000000)) E18)
      (jzN.getD t 0 * (TJ * 400000000) / E18) = true := by
  have := joint_ok
  simp only [jointOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at this
  exact ⟨fun x hx => ⟨(this.1 x hx).1.1, (this.1 x hx).1.2, (this.1 x hx).2⟩, this.2⟩

theorem rows4_ok : RowsOK rows4 := by
  refine ⟨?_, ?_⟩
  · have e : rows4.map Prod.fst = jRows.map JRow.d ++ xsAll.map XRow.d := by
      simp [rows4, List.map_map, Function.comp_def]
    rw [e]
    refine List.Nodup.append (sortedLt_pairwise _ jsorted_ok).nodup
      (sortedLt_pairwise _ sorted_ok).nodup ?_
    rw [List.disjoint_left]
    intro a ha hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hb
    exact (ex_facts hy).2.1 (hxy ▸ (jt_facts.1 x hx).2.1)
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      obtain ⟨he, h3, -, -, ho, h4, -⟩ := modOK_facts (jt_facts.1 x hx).1
      exact ⟨he, h3, ho, h4⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      obtain ⟨he, h3, -, -, ho, h4, -⟩ := modOK_facts (ex_facts hx).1
      exact ⟨he, h3, ho, h4⟩

lemma retTerm_le {d : ℕ} {ps : List ℕ} {p : ℕ} (h : modOK d ps p = true) :
    (retTerm ps p : ℝ) / E18 ≤ Kbar (ord d) * hWeight d / ord d := by
  obtain ⟨he, -, hW, hp0, -, -, hord, -, hH⟩ := modOK_facts h
  have hHR : (0 : ℝ) < hden ps := by exact_mod_cast hH
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
  have hE : (0 : ℝ) < (E18 : ℕ) := by norm_num [E18]
  have ho := (ord_pos_and_pow he).1
  have hk := kbar_div_le ho hord hp0
  have h1 : (retTerm ps p : ℝ) ≤ (E18 : ℝ) * Kbar p / (p * hden ps) := by
    unfold retTerm Kbar
    split_ifs with h
    · refine (Nat.cast_div_le).trans (le_of_eq ?_)
      push_cast; field_simp
    · refine (Nat.cast_div_le).trans (le_of_eq ?_)
      push_cast; field_simp
  rw [div_le_iff₀ hE]
  calc (retTerm ps p : ℝ) ≤ (E18 : ℝ) * Kbar p / (p * hden ps) := h1
    _ = Kbar p / p * hWeight d * E18 := by rw [hW]; field_simp
    _ ≤ Kbar (ord d) / ord d * hWeight d * E18 := by
        gcongr
        exact hW ▸ (by positivity)
    _ = _ := by ring

theorem ret4_le : retained4 ≤ (rows4.map fun p => Kbar (ord p.1) * hWeight p.1 / ord p.1).sum := by
  have h := ret_ok
  simp only [retOK, decide_eq_true_eq] at h
  have hE : (0 : ℝ) < (E18 : ℕ) := by norm_num [E18]
  have hR : retained4 = ((1929457926362000000 : ℕ) : ℝ) / (E18 : ℕ) := by
    unfold retained4 E18; norm_num
  rw [hR]
  have hc : ((1929457926362000000 : ℕ) : ℝ) ≤ ((jRows.map fun x => retTerm x.ps x.p).sum : ℕ) +
      ((xsAll.map fun x => retTerm x.ps x.p).sum : ℕ) := by exact_mod_cast h
  rw [rows4, List.map_append, List.sum_append, List.map_map, List.map_map]
  calc ((1929457926362000000 : ℕ) : ℝ) / (E18 : ℕ)
      ≤ (((jRows.map fun x => retTerm x.ps x.p).sum : ℕ) +
          ((xsAll.map fun x => retTerm x.ps x.p).sum : ℕ)) / (E18 : ℕ) :=
        div_le_div_of_nonneg_right hc hE.le
    _ = (jRows.map fun x => (retTerm x.ps x.p : ℝ) / (E18 : ℕ)).sum +
        (xsAll.map fun x => (retTerm x.ps x.p : ℝ) / (E18 : ℕ)).sum := by
        rw [add_div, Nat.cast_list_sum, Nat.cast_list_sum, list_sum_div, list_sum_div,
          List.map_map, List.map_map]
        rfl
    _ ≤ _ := by
        gcongr
        · exact List.sum_le_sum fun x hx => retTerm_le (jt_facts.1 x hx).1
        · exact List.sum_le_sum fun x hx => retTerm_le (ex_facts hx).1

/-! ### The certificate in real numbers -/

lemma ex_row_le {x : XRow} (hx : x ∈ xsAll) {t : ℕ} (ht : t < 3) (N : ℕ) :
    ((x.zp.getD t 0 : ℝ) - x.zn.getD t 0) / (E18 : ℕ) ≤
      hWeight x.d * Fco (tabCo (tabOf t)) x.d (oOf x.p) (N : ZMod x.d) := by
  obtain ⟨hm, -, hc⟩ := ex_facts hx
  obtain ⟨he, -, hW, -, ho, -, -, ho4, hH⟩ := modOK_facts hm
  have hd0 : 0 < x.d := he.1.pos
  have hlen : ∀ e ∈ tabOf t, e.1.length ≤ 4 := fun e he => (tabs_len t e he).2
  have hs := exCheck_sound hd0 ho ho4 hlen (hc t ht) (N % x.d) (Nat.mod_lt _ hd0)
  rw [← ZMod.natCast_mod N x.d, Fco_tab ho _ hlen, hW]
  set o := oOf x.p
  set H := hden x.ps
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  have hSR : (0 : ℝ) < SS o := by unfold SS; positivity
  have hE : (0 : ℝ) < (E18 : ℕ) := by norm_num [E18]
  have hs' : (cdiv (x.zp.getD t 0 * H * SS o) E18 : ℝ) - (x.zn.getD t 0 * H * SS o / E18 : ℕ) ≤
      (combF x.d o (tabOf t) Prod.fst (N % x.d) : ℝ) - combF x.d o (tabOf t) Prod.snd (N % x.d) := by
    have : ((combF x.d o (tabOf t) Prod.snd (N % x.d) + cdiv (x.zp.getD t 0 * H * SS o) E18 : ℕ) : ℝ)
        ≤ ((combF x.d o (tabOf t) Prod.fst (N % x.d) + x.zn.getD t 0 * H * SS o / E18 : ℕ) : ℝ) := by
      exact_mod_cast hs
    push_cast at this
    linarith
  have h1 := cdiv_ge (x.zp.getD t 0 * H * SS o) E18 (by norm_num [E18])
  have h2 : ((x.zn.getD t 0 * H * SS o / E18 : ℕ) : ℝ) ≤ ((x.zn.getD t 0 * H * SS o : ℕ) : ℝ) / (E18 : ℕ) :=
    Nat.cast_div_le
  rw [one_div_mul_eq_div, div_div, le_div_iff₀ (by positivity)]
  have e : ((x.zp.getD t 0 : ℝ) - x.zn.getD t 0) / (E18 : ℕ) * (SS o * H) =
      ((x.zp.getD t 0 * H * SS o : ℕ) : ℝ) / (E18 : ℕ) - ((x.zn.getD t 0 * H * SS o : ℕ) : ℝ) / (E18 : ℕ) := by
    push_cast; ring
  rw [e]
  linarith

lemma jt_sum_eq {t : ℕ} (N : ℕ) :
    (jRows.map fun x => hWeight x.d * Fco (tabCo (tabOf t)) x.d (oOf x.p) (N : ZMod x.d)).sum =
      ((jtF TJ (jtRows jRows) (tabOf t) Prod.fst (N % 5005) : ℝ) -
        jtF TJ (jtRows jRows) (tabOf t) Prod.snd (N % 5005)) / (TJ * 400000000 : ℕ) := by
  have hlen : ∀ e ∈ tabOf t, e.1.length ≤ 4 := fun e he => (tabs_len t e he).2
  have key : ∀ sel : ℕ × ℕ → ℕ, (jtF TJ (jtRows jRows) (tabOf t) sel (N % 5005) : ℝ) =
      (jRows.map fun x => ((TJ / (oOf x.p ^ 4 * hden x.ps) : ℕ) : ℝ) *
        (combF x.d (oOf x.p) (tabOf t) sel (N % x.d) : ℝ)).sum := by
    intro sel
    unfold jtF jtRows
    rw [Nat.cast_list_sum, List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
    simp only [Function.comp_apply, Nat.cast_mul]
    rw [Nat.mod_mod_of_dvd N (Nat.dvd_of_mod_eq_zero (jt_facts.1 x hx).2.1)]
  rw [key, key, ← list_sum_sub, list_sum_div]
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  obtain ⟨hm, -, hT⟩ := jt_facts.1 x hx
  obtain ⟨-, -, hW, -, ho, -, -, -, hH⟩ := modOK_facts hm
  have hdv : oOf x.p ^ 4 * hden x.ps ∣ TJ := Nat.dvd_of_mod_eq_zero hT
  have hne : ((oOf x.p ^ 4 * hden x.ps : ℕ) : ℝ) ≠ 0 := by positivity
  rw [← ZMod.natCast_mod N x.d, Fco_tab ho _ hlen, hW, Nat.cast_div hdv hne]
  unfold SS TJ
  push_cast
  field_simp
  ring

lemma jt_rows_ok : ∀ x ∈ jtRows jRows, jtRowOK 5005 x := by
  intro x hx
  unfold jtRows at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hm, h5, -⟩ := jt_facts.1 y hy
  obtain ⟨he, -, -, -, ho, -, -, ho4, -⟩ := modOK_facts hm
  exact ⟨he.1.pos, Nat.dvd_of_mod_eq_zero h5, ho, ho4⟩

lemma jt_le {t : ℕ} (ht : t < 3) (N : ℕ) :
    ((jzP.getD t 0 : ℝ) - jzN.getD t 0) / (E18 : ℕ) ≤
      (jRows.map fun x => hWeight x.d * Fco (tabCo (tabOf t)) x.d (oOf x.p) (N : ZMod x.d)).sum := by
  rw [jt_sum_eq]
  have hc := jtCheck_sound (fun e he => (tabs_len t e he).2) jt_rows_ok (jt_facts.2 t ht)
    (N % 5005) (Nat.mod_lt _ (by norm_num))
  set A := jtF TJ (jtRows jRows) (tabOf t) Prod.fst (N % 5005)
  set B := jtF TJ (jtRows jRows) (tabOf t) Prod.snd (N % 5005)
  set S := TJ * 400000000
  have hS : (0 : ℝ) < (S : ℕ) := by norm_num [S, TJ]
  have hs' : (cdiv (jzP.getD t 0 * S) E18 : ℝ) - (jzN.getD t 0 * S / E18 : ℕ) ≤ (A : ℝ) - B := by
    have : ((B + cdiv (jzP.getD t 0 * S) E18 : ℕ) : ℝ) ≤ ((A + jzN.getD t 0 * S / E18 : ℕ) : ℝ) := by
      exact_mod_cast hc
    push_cast at this
    linarith
  have h1 := cdiv_ge (jzP.getD t 0 * S) E18 (by norm_num [E18])
  have h2 : ((jzN.getD t 0 * S / E18 : ℕ) : ℝ) ≤ ((jzN.getD t 0 * S : ℕ) : ℝ) / (E18 : ℕ) :=
    Nat.cast_div_le
  have hE : (0 : ℝ) < (E18 : ℕ) := by norm_num [E18]
  rw [le_div_iff₀ hS]
  have e : ((jzP.getD t 0 : ℝ) - jzN.getD t 0) / (E18 : ℕ) * (S : ℕ) =
      ((jzP.getD t 0 * S : ℕ) : ℝ) / (E18 : ℕ) - ((jzN.getD t 0 * S : ℕ) : ℝ) / (E18 : ℕ) := by
    push_cast; ring
  rw [e]
  linarith

lemma certMain_eq (N : ℕ) : certMain (cls N) = (certNum (N % 3) : ℝ) / (E18 : ℕ) := by
  unfold certMain cls certNum E18
  have h3 : N % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases h : N % 3 <;> norm_num

theorem cert4_le (N : ℕ) : certMain (cls N) ≤ (rows4.map fun p =>
    hWeight p.1 * Fco (coefs (designOf N) (kapOf N) (N % 3)) p.1 p.2 (N : ZMod p.1)).sum := by
  rw [coefs_tab, certMain_eq]
  set t := N % 3 with htdef
  have ht : t < 3 := Nat.mod_lt _ (by norm_num)
  rw [rows4, List.map_append, List.sum_append, List.map_map, List.map_map]
  have hj := jt_le ht N
  have hx : (xsAll.map fun x => ((x.zp.getD t 0 : ℝ) - x.zn.getD t 0) / (E18 : ℕ)).sum ≤
      (xsAll.map fun x => hWeight x.d * Fco (tabCo (tabOf t)) x.d (oOf x.p) (N : ZMod x.d)).sum :=
    List.sum_le_sum fun x hx => ex_row_le hx ht N
  have htot := total_ok
  simp only [totalOK, List.all_eq_true, List.mem_range, decide_eq_true_eq] at htot
  have h := htot t ht
  have hE : (0 : ℝ) < (E18 : ℕ) := by norm_num [E18]
  have hsum : (xsAll.map fun x => ((x.zp.getD t 0 : ℝ) - x.zn.getD t 0) / (E18 : ℕ)).sum =
      ((sumZ xsAll t XRow.zp : ℕ) - (sumZ xsAll t XRow.zn : ℕ) : ℝ) / (E18 : ℕ) := by
    rw [← list_sum_div, list_sum_sub, sumZ, sumZ, Nat.cast_list_sum, Nat.cast_list_sum,
      List.map_map, List.map_map]
    rfl
  rw [hsum] at hx
  have h' : ((jzN.getD t 0 + sumZ xsAll t XRow.zn + certNum t : ℕ) : ℝ) ≤
      ((jzP.getD t 0 + sumZ xsAll t XRow.zp : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  have e1 : (certNum t : ℝ) / (E18 : ℕ) ≤
      ((jzP.getD t 0 : ℝ) - jzN.getD t 0) / (E18 : ℕ) +
        ((sumZ xsAll t XRow.zp : ℕ) - (sumZ xsAll t XRow.zn : ℕ) : ℝ) / (E18 : ℕ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hE.le
  calc (certNum t : ℝ) / (E18 : ℕ) ≤ _ := e1
    _ ≤ _ := add_le_add hj hx
    _ = _ := by simp only [Function.comp_def]

end

end Goldbach.Lk4T
