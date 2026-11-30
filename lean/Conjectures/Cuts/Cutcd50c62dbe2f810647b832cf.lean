import Mathlib

-- child 1 zh: 非负整数可写为恰好 k 个二幂之和，当且仅当其二进制中一的个数不超过 k，且 k 不超过该整数。
-- child 1 en: A natural number is the sum of exactly k powers of two precisely when its number of set bits is at most k and k is at most the number.
-- child 2 zh: 对有六个非零二进制位修正项的充分大偶数，找到一个六幂表示和一个标记幂，使首个素数加上该幂仍为素数。
-- child 2 en: For large even targets admitting a correction with six set bits, find a six-power representation with a marked power that shifts the first prime to another prime.

theorem Conjectures.Cuts.Cutcd50c62dbe2f810647b832cf
    (hBinary : ∀ m k : ℕ, (∃ a : Fin k → ℕ, m = ∑ i, (2:ℕ)^(a i)) ↔
      m.bitIndices.length ≤ k ∧ k ≤ m)
    (hMarked : let full := fun n : ℕ => ∃ p q m : ℕ, p.Prime ∧ q.Prime ∧
        n = p+q+2*m ∧ 6 ≤ m ∧ m.bitIndices.length = 6
      let marked := fun n : ℕ => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ ∃ a : Fin 6 → ℕ,
        n = p+q+∑ i, 2^(a i+1) ∧ ∃ i : Fin 6, (p+2^(a i+1)).Prime
      ∃ N : ℕ, ∀ n ≥ N, Even n → full n → marked n) : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ ∃ (x7 : Fin (6 : ℕ) → ℕ), x2 = x5 + x6 + ∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (x7 x8 + (1 : ℕ))) → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (5 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (5 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ))) := by
  obtain ⟨N,hN⟩ := hMarked
  refine ⟨N,?_⟩
  intro n hn he hSix
  obtain ⟨p,q,hp,hq,a,ha⟩ := hSix
  let m := ∑ i : Fin 6, (2:ℕ)^(a i)
  have twice {k : ℕ} (f : Fin k → ℕ) :
      (∑ i, (2:ℕ)^(f i+1)) = 2*(∑ i, (2:ℕ)^(f i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ,Nat.mul_comm]
  have nrep : n = p+q+2*m := ha.trans (by rw [twice])
  obtain ⟨hpop,hm⟩ := (hBinary m 6).mp ⟨a,rfl⟩
  by_cases low : m.bitIndices.length ≤ 5
  · obtain ⟨b,hb⟩ := (hBinary m 5).mpr ⟨low,by omega⟩
    exact ⟨p,q,hp,hq,b,by rw [twice,← hb]; exact nrep⟩
  · obtain ⟨r,s,_,hs,b,hb,i,hi⟩ := hN n hn he ⟨p,q,m,hp,hq,nrep,hm,by omega⟩
    refine ⟨r+2^(b i+1),s,hi,hs,fun j => b (i.succAbove j),?_⟩
    change n = r+2^(b i+1)+s+∑ j : Fin 5, 2^(b (i.succAbove j)+1)
    have split := Fin.sum_univ_succAbove (fun j : Fin 6 => (2:ℕ)^(b j+1)) i
    rw [hb,split]
    ac_rfl
