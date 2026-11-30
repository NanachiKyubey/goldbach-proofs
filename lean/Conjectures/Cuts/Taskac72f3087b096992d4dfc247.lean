import Mathlib

private def reach : ℕ → ℕ
  | 0 => 4 * 10 ^ 18
  | k + 1 => reach k + 2 ^ (k + 62)

private lemma overlap (k : ℕ) : 4 + 2*k + 2^(k+61) ≤ reach k := by
  induction k with
  | zero => norm_num [reach]
  | succ k ih =>
    have h : 2 ≤ (2:ℕ)^(k+61) := by
      calc
        2 = (2:ℕ)^1 := by norm_num
        _ ≤ 2^(k+61) := Nat.pow_le_pow_right (by decide) (by omega)
    change 4 + 2*(k+1) + 2^(k+61+1) ≤ reach k + 2^(k+61+1)
    rw [pow_succ]
    omega

private lemma subtractShift (k n : ℕ) (lo : 4 + 2*(k+1) ≤ n)
    (hi : n ≤ reach (k+1)) :
    ∃ e : ℕ, 4+2*k + 2^(e+1) ≤ n ∧ n ≤ reach k + 2^(e+1) := by
  have cover := overlap k
  change n ≤ reach k + 2^(k+61+1) at hi
  rw [pow_succ] at hi
  by_cases h : n ≤ reach k + 2
  · exact ⟨0, by norm_num; omega, by simpa using h⟩
  by_cases h' : n ≤ reach k + 2^(k+61)
  · exact ⟨k+60, by change 4+2*k+2^(k+61) ≤ n; omega, h'⟩
  · refine ⟨k+61, ?_, ?_⟩ <;> rw [pow_succ] <;> omega

private lemma representation
    (binary : ∀ n : ℕ, 4 ≤ n → n ≤ 4*10^18 → Even n →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p+q)
    (k n : ℕ) (lo : 4+2*k ≤ n) (hi : n ≤ reach k) (ev : Even n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
      ∃ f : Fin k → ℕ, n = p+q+ ∑ i, 2^(f i+1) := by
  induction k generalizing n with
  | zero =>
    obtain ⟨p,q,hp,hq,he⟩ := binary n (by omega) hi ev
    exact ⟨p,q,hp,hq,Fin.elim0,by simpa using he⟩
  | succ k ih =>
    obtain ⟨e,he,hu⟩ := subtractShift k n lo hi
    have hd : Even (2^(e+1) : ℕ) := by
      rw [pow_succ]
      exact ⟨2^e, by omega⟩
    obtain ⟨a,ha⟩ := ev
    obtain ⟨b,hb⟩ := hd
    have evSub : Even (n - 2^(e+1)) := ⟨a-b, by omega⟩
    obtain ⟨p,q,hp,hq,f,hf⟩ := ih (n-2^(e+1)) (by omega) (by omega) evSub
    refine ⟨p,q,hp,hq,Fin.cons e f,?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega


theorem Conjectures.Cuts.Taskac72f3087b096992d4dfc247 : ((∀ (x1 : ℕ), (4 : ℕ) ≤ x1 → x1 ≤ (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) → Even x1 → ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ x1 = x5 + x6) → ∀ (x2 : ℕ), (28 : ℕ) ≤ x2 → x2 ≤ ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) → Even x2 → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (12 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (12 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ))) := by
  intro binary n lo hi ev
  exact representation binary 12 n lo (by norm_num [reach] at hi ⊢; exact hi) ev
