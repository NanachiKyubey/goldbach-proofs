import Mathlib
import Conjectures.Goldbach.CosetUnitCrt
import Conjectures.Goldbach.UnitPrimeAway
import Conjectures.Goldbach.UnitPrimeDivides

open scoped BigOperators

-- child 1 en: On the frozen long lags the signed high-prime correlation, centered by the exact mod-210 unit-pair density, eventually contributes at most n/4608 including the factor two.
-- child 1 zh: 在原长位移区间，以模 210 可逆剩余类对的精确密度为中心，高段素数相关的带符号超额对充分大的偶数至多为 n/4608，已含系数 2。
-- child 2 en: For d equal to 2, 6, 10 or 30, seven times the triangular cosine sum over multiples of 7d minus the sum over multiples of d is eventually at most n/960 on the original masked long lags.
-- child 2 zh: 在原余弦权与长位移上，对 d 取 2、6、10、30，7d 倍数的三角加权和乘 7 后减去 d 倍数的对应和，对充分大的偶数至多为 n/960。

theorem Conjectures.Cuts.Cutc52d0d298d95330a0d3144ee
    (hprime : (by
      classical
      let Q := fun n : ℕ => (Nat.log 2 (n + 2)) ^ 2
      let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧
        a.Coprime q ∧ |t - (a : ℝ) / q| ≤ (Q n : ℝ) / (q * (n : ℝ))}
      let L := fun n : ℕ => max 1 (Nat.log 2 n / 2)
      let packet := fun (n : ℕ) (t : ℝ) =>
        (∑ j ∈ Finset.range (L n), Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (L n : ℝ)
      let mask := fun n : ℕ => {t : ℝ | t ∉ arcs n ∧ (1 / 2 : ℝ) < packet n t}
      let V := fun n h : ℕ => intervalIntegral
        ((mask n).indicator fun t => Real.cos (2 * Real.pi * (h : ℝ) * t)) 0 1 MeasureTheory.volume
      let w := fun k : ℕ => if k.Prime then Real.log (k : ℝ) else 0
      let low := fun n k : ℕ => if k ^ 3 ≤ n then w k else 0
      let high := fun n k : ℕ => w k - low n k
      let A := fun n h : ℕ => ∑ k ∈ Finset.range (n + 1 - h), high n k * high n (k + h)
      let mean := fun h : ℕ => (210 / 48 ^ 2 : ℝ) *
        (((Finset.range 210).filter fun r => r.Coprime 210 ∧ (h + 210 - r).Coprime 210).card : ℝ)
      exact ∃ N : ℕ, ∀ n ≥ N, Even n →
        2 * ∑ h ∈ Finset.Icc (L n ^ 2 + 1) n,
          (A n h - (↑(n + 1 - h) : ℝ) * mean h) * V n h ≤ (n : ℝ) / 4608))
    (hgrid : (by
      classical
      let Q := fun n : ℕ => (Nat.log 2 (n + 2)) ^ 2
      let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧
        a.Coprime q ∧ |t - (a : ℝ) / q| ≤ (Q n : ℝ) / (q * (n : ℝ))}
      let L := fun n : ℕ => max 1 (Nat.log 2 n / 2)
      let packet := fun (n : ℕ) (t : ℝ) =>
        (∑ j ∈ Finset.range (L n), Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / (L n : ℝ)
      let mask := fun n : ℕ => {t : ℝ | t ∉ arcs n ∧ (1 / 2 : ℝ) < packet n t}
      let V := fun n h : ℕ => intervalIntegral
        ((mask n).indicator fun t => Real.cos (2 * Real.pi * (h : ℝ) * t)) 0 1 MeasureTheory.volume
      let multiple := fun d h : ℕ => if d ∣ h then (1 : ℝ) else 0
      exact ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ d : ℕ, d = 2 ∨ d = 6 ∨ d = 10 ∨ d = 30 →
        (∑ h ∈ Finset.Icc (L n ^ 2 + 1) n,
          (7 * multiple (7*d) h - multiple d h) * ((↑(n + 1 - h) : ℝ) * V n h)) ≤
            (n : ℝ) / 960)) : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - ↑x6 / ↑x5| ≤ ↑(x2 x3) / (↑x5 * ↑x3)}; have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => if x5 ^ (3 : ℕ) ≤ x4 then x1 x5 else (0 : ℝ); have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => x1 x6 - x4 x5 x6; have x6 : ℕ → ℕ := fun (x6 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x6 / (2 : ℕ)); have x7 : ℕ → ℝ → ℝ := fun (x7 : ℕ) (x8 : ℝ) => (∑ x9 ∈ Finset.range (x6 x7), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑(x6 x7); have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | x9 ∉ x3 x8 ∧ (1 / 2 : ℝ) < x7 x8 x9}; have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => intervalIntegral ((x8 x9).indicator fun (x11 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x10 * x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x10 : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun (x10 x11 : ℕ) (x12 : ℕ → ℝ) => ∑ x13 ∈ Finset.range (x10 + (1 : ℕ) - x11), x12 x13 * x12 (x13 + x11); have x11 : ℕ → ℝ := fun (x11 : ℕ) => if (2 : ℕ) ∣ x11 then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ x11 then (2 : ℝ) else (1 : ℝ)) * if (5 : ℕ) ∣ x11 then (4 : ℝ) else (3 : ℝ) else (0 : ℝ); ∃ (x12 : ℕ), ∀ x13 ≥ x12, Even x13 → (2 : ℝ) * ∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13, (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 ≤ ↑x13 / (2304 : ℝ)) := by
  classical
  intro primeWeight Q arcs low high L packet mask V A mean30
  let pairs := fun q h : ℕ => ((Finset.range q).filter fun a =>
    a.Coprime q ∧ (h + q - a).Coprime q).card
  let mean210 := fun h : ℕ => (210 / 48 ^ 2 : ℝ) * (pairs 210 h : ℝ)
  let multiple := fun d h : ℕ => if d ∣ h then (1 : ℝ) else 0
  let mode := fun d h : ℕ => 7 * multiple (7*d) h - multiple d h

  have pair_mul (a b h : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
      pairs (a*b) h = pairs a h * pairs b h := by
    simpa only [pairs, ZMod.coprime_mod_iff_coprime] using
      Conjectures.Goldbach.CosetUnitCrt h a b ha hb hab
  have prime_count (p h : ℕ) (hp : p.Prime) :
      (pairs p h : ℝ) = ((p : ℝ) - 2) + multiple p h := by
    by_cases hd : p ∣ h
    · have hc : pairs p h = p - 1 := Conjectures.Goldbach.UnitPrimeDivides p h hp hd
      rw [hc, Nat.cast_sub (le_trans (by decide : 1 ≤ 2) hp.two_le)]
      simp [multiple, hd]
      ring
    · have hc : pairs p h = p - 2 := Conjectures.Goldbach.UnitPrimeAway p h hp hd
      rw [hc, Nat.cast_sub hp.two_le]
      simp [multiple, hd]
  have coprime_product (a b h : ℕ) (hab : a.Coprime b) :
      multiple (a*b) h = multiple a h * multiple b h := by
    have hd : a*b ∣ h ↔ a ∣ h ∧ b ∣ h :=
      ⟨fun ht => ⟨(dvd_mul_right a b).trans ht, (dvd_mul_left b a).trans ht⟩,
       fun ht => hab.mul_dvd_of_dvd_of_dvd ht.1 ht.2⟩
    by_cases ha : a ∣ h <;> by_cases hb : b ∣ h <;> simp [multiple, hd, ha, hb]

  have calibration (h : ℕ) : mean210 h - mean30 h =
      (5 / 384 : ℝ) * (3 * mode 2 h + 3 * mode 6 h + mode 10 h + mode 30 h) := by
    have h210 : pairs 210 h = pairs 30 h * pairs 7 h :=
      pair_mul 30 7 h (by decide) (by decide) (by decide)
    have h30 : pairs 30 h = pairs 6 h * pairs 5 h :=
      pair_mul 6 5 h (by decide) (by decide) (by decide)
    have h6 : pairs 6 h = pairs 2 h * pairs 3 h :=
      pair_mul 2 3 h (by decide) (by decide) (by decide)
    have hold : mean30 h = (15 / 32 : ℝ) * multiple 2 h *
        (1 + multiple 3 h) * (3 + multiple 5 h) := by
      dsimp only [mean30, multiple]
      split_ifs <;> norm_num
    have hmode (d : ℕ) (hd : (7 : ℕ).Coprime d) :
        mode d h = (7 * multiple 7 h - 1) * multiple d h := by
      dsimp only [mode]
      rw [coprime_product 7 d h hd]
      ring
    have hm6 : multiple 6 h = multiple 2 h * multiple 3 h :=
      coprime_product 2 3 h (by decide)
    have hm10 : multiple 10 h = multiple 2 h * multiple 5 h :=
      coprime_product 2 5 h (by decide)
    have hm30 : multiple 30 h = multiple 6 h * multiple 5 h :=
      coprime_product 6 5 h (by decide)
    dsimp only [mean210]
    rw [h210, h30, h6, hold, hmode 2 (by decide), hmode 6 (by decide),
      hmode 10 (by decide), hmode 30 (by decide), hm30, hm6, hm10]
    push_cast
    rw [prime_count 2 h (by decide), prime_count 3 h (by decide),
      prime_count 5 h (by decide), prime_count 7 h (by decide)]
    ring

  -- The identity is valid for an arbitrary finite lag set and arbitrary real weights.
  have transfer (S : Finset ℕ) (raw len coeff : ℕ → ℝ) :
      2 * (∑ h ∈ S, (raw h - len h * mean30 h) * coeff h) =
      2 * (∑ h ∈ S, (raw h - len h * mean210 h) * coeff h) +
      (5 / 192 : ℝ) * (3 * (∑ h ∈ S, mode 2 h * (len h * coeff h)) +
        3 * (∑ h ∈ S, mode 6 h * (len h * coeff h)) +
        (∑ h ∈ S, mode 10 h * (len h * coeff h)) +
        (∑ h ∈ S, mode 30 h * (len h * coeff h))) := by
    have term (h : ℕ) : (raw h - len h * mean30 h) * coeff h =
        (raw h - len h * mean210 h) * coeff h + (5 / 384 : ℝ) *
          (3 * (mode 2 h * (len h * coeff h)) + 3 * (mode 6 h * (len h * coeff h)) +
            mode 10 h * (len h * coeff h) + mode 30 h * (len h * coeff h)) := by
      linear_combination len h * coeff h * calibration h
    simp_rw [term]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

  obtain ⟨N₁, h₁⟩ := hprime
  obtain ⟨N₂, h₂⟩ := hgrid
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn he
  let lags := Finset.Icc (L n ^ 2 + 1) n
  let len := fun h : ℕ => (↑(n + 1 - h) : ℝ)
  have hp : 2 * (∑ h ∈ lags, (A n h (high n) - len h * mean210 h) * V n h) ≤
      (n : ℝ) / 4608 := h₁ n ((le_max_left N₁ N₂).trans hn) he
  have hg (d : ℕ) (hd : d = 2 ∨ d = 6 ∨ d = 10 ∨ d = 30) :
      (∑ h ∈ lags, mode d h * (len h * V n h)) ≤ (n : ℝ) / 960 :=
    h₂ n ((le_max_right N₁ N₂).trans hn) he d hd
  change 2 * (∑ h ∈ lags, (A n h (high n) - len h * mean30 h) * V n h) ≤ _
  rw [transfer lags (fun h => A n h (high n)) len (V n)]
  linarith only [hp, hg 2 (by decide), hg 6 (by decide), hg 10 (by decide), hg 30 (by decide)]
