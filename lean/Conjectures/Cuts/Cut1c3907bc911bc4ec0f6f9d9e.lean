import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push

-- child 1 en: For every k from 4 onward, construct a square-grid arc at side k squared with 16 times its size exceeding 24 times the side plus 15k.
-- child 1 zh: 对每个从 4 起的 k，在边长 k 平方上构造无三点共线集，使点数的十六倍超过边长的二十四倍加十五倍 k。
-- child 2 en: For every k from 4 onward, construct an arc at side k times its successor under the same inequality with the successor in the surplus term.
-- child 2 zh: 对每个从 4 起的 k，在边长 k 乘以其后继数上构造同类点集，余量项取十五倍后继数。
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
theorem Conjectures.Cuts.Cut1c3907bc911bc4ec0f6f9d9e
    (squares : ∀ k : ℕ, 4 ≤ k → let m := k*k; ∃ S : Finset (ℕ × ℕ), (∀ z ∈ S, z.1 < m ∧ z.2 < m) ∧
       (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
         ((b.1 : ℤ) - a.1) * ((c.2 : ℤ) - a.2) ≠ ((b.2 : ℤ) - a.2) * ((c.1 : ℤ) - a.1)) ∧
       24*m+15*k < 16*S.card)
    (rectangles : ∀ k : ℕ, 4 ≤ k → let m := k*(k+1); ∃ S : Finset (ℕ × ℕ), (∀ z ∈ S, z.1 < m ∧ z.2 < m) ∧
       (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
         ((b.1 : ℤ) - a.1) * ((c.2 : ℤ) - a.2) ≠ ((b.2 : ℤ) - a.2) * ((c.1 : ℤ) - a.1)) ∧
       24*m+15*(k+1) < 16*S.card) : (∀ (x1 : ℕ), (3 : ℕ) < x1 → Nat.Prime x1 → ∃ (x4 : Finset (ℕ × ℕ)), ((∀ x5 ∈ x4, x5.1 < x1 ∧ x5.2 < x1) ∧ ∀ x5 ∈ x4, ∀ x7 ∈ x4, ∀ x9 ∈ x4, x5 ≠ x7 → x5 ≠ x9 → x7 ≠ x9 → ((↑x7.1 : ℤ) - (↑x5.1 : ℤ)) * ((↑x9.2 : ℤ) - (↑x5.2 : ℤ)) ≠ ((↑x7.2 : ℤ) - (↑x5.2 : ℤ)) * ((↑x9.1 : ℤ) - (↑x5.1 : ℤ))) ∧ (3 : ℕ) * x1 < (2 : ℕ) * x4.card) := by
  let Inside (m : ℕ) (S : Finset (ℕ × ℕ)) :=
    ∀ z ∈ S, z.1 < m ∧ z.2 < m

  let Arc (S : Finset (ℕ × ℕ)) :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
      ((b.1 : ℤ) - a.1) * ((c.2 : ℤ) - a.2) ≠ ((b.2 : ℤ) - a.2) * ((c.1 : ℤ) - a.1)

  let Seed (m t : ℕ) :=
    ∃ S : Finset (ℕ × ℕ), Inside m S ∧ Arc S ∧ 24*m + 15*t < 16*S.card

  have singleStrip {S : Finset (ℕ × ℕ)} (hS : Arc S) (i : ℕ)
      (f : ℕ × ℕ → ℕ) (hf : f = Prod.fst ∨ f = Prod.snd) :
      (S.filter (fun z => f z = i)).card ≤ 2 := by
    by_contra! h
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h
    simp only [Finset.mem_filter] at ha hb hc
    have hdet := hS a ha.1 b hb.1 c hc.1 hab hac hbc
    rcases hf with rfl | rfl
    · simp [ha.2, hb.2, hc.2] at hdet
    · simp [ha.2, hb.2, hc.2] at hdet

  have trim {n m : ℕ} (hnm : n ≤ m) :
      ∀ (S : Finset (ℕ × ℕ)), Inside m S → Arc S →
        ∃ T : Finset (ℕ × ℕ), Inside n T ∧ Arc T ∧ S.card ≤ T.card + 4*(m-n) := by
    induction m, hnm using Nat.le_induction with
    | base => exact fun S h a => ⟨S,h,a,by omega⟩
    | succ m hm ih =>
      intro S hs ha
      let U := S.filter (fun z => z.1 ≠ m)
      let V := U.filter (fun z => z.2 ≠ m)
      have us : U ⊆ S := Finset.filter_subset _ _
      have vu : V ⊆ U := Finset.filter_subset _ _
      have subarc {A B : Finset (ℕ × ℕ)} (h : A ⊆ B) (a : Arc B) : Arc A :=
        fun i hi j hj k hk => a i (h hi) j (h hj) k (h hk)
      have aU := subarc us ha
      have aV := subarc vu aU
      have gridV : Inside m V := by
        intro z hz
        have huy := (Finset.mem_filter.mp hz : z ∈ U ∧ z.2 ≠ m)
        have hsx := (Finset.mem_filter.mp huy.1 : z ∈ S ∧ z.1 ≠ m)
        obtain ⟨hx,hy⟩ := hs z hsx.1
        exact ⟨by omega, by omega⟩
      obtain ⟨T,ht,atT,hc⟩ := ih V gridV aV
      have hx := singleStrip ha m Prod.fst (Or.inl rfl)
      have hy := singleStrip aU m Prod.snd (Or.inr rfl)
      have ex : (S.filter (fun z => z.1 = m)).card + U.card = S.card :=
        Finset.card_filter_add_card_filter_not _
      have ey : (U.filter (fun z => z.2 = m)).card + V.card = U.card :=
        Finset.card_filter_add_card_filter_not _
      exact ⟨T,ht,atT,by omega⟩

  have bridge {a b n t : ℕ} (ha : a ≤ n) (hb : n ≤ b)
      (hgap : b ≤ a+t) (sa : Seed a t) (sb : Seed b t) :
      ∃ S : Finset (ℕ × ℕ), (Inside n S ∧ Arc S) ∧ 3*n < 2*S.card := by
    obtain ⟨A,hA,arcA,sizeA⟩ := sa
    by_cases left : 3*n < 2*A.card
    · exact ⟨A,⟨fun z hz => ⟨(hA z hz).1.trans_le ha,(hA z hz).2.trans_le ha⟩,arcA⟩,left⟩
    · obtain ⟨B,hB,arcB,sizeB⟩ := sb
      obtain ⟨T,ht,atT,hc⟩ := trim hb B hB arcB
      exact ⟨T,⟨ht,atT⟩,by omega⟩

  have weaken {m t : ℕ} (s : Seed m (t+1)) : Seed m t := by
    obtain ⟨S,hs,arc,sz⟩ := s
    exact ⟨S,hs,arc,by omega⟩

  have seed4 : Seed 4 2 := by
    let S : Finset (ℕ × ℕ) := {(0,1), (0,2), (1,0), (1,3), (2,0), (2,3), (3,1), (3,2)}
    refine ⟨S, ?_, ?_, ?_⟩
    · change ∀ z ∈ S, z.1 < 4 ∧ z.2 < 4
      decide +kernel
    · change ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
          ((b.1 : ℤ) - a.1) * ((c.2 : ℤ) - a.2) ≠ ((b.2 : ℤ) - a.2) * ((c.1 : ℤ) - a.1)
      decide +kernel
    · decide +kernel

  have seed6 : Seed 6 3 := by
    let S : Finset (ℕ × ℕ) := {(0,1), (0,2), (1,4), (1,5), (2,0), (2,2), (3,3), (3,5), (4,0), (4,1), (5,3), (5,4)}
    refine ⟨S, ?_, ?_, ?_⟩
    · change ∀ z ∈ S, z.1 < 6 ∧ z.2 < 6
      decide +kernel
    · change ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
          ((b.1 : ℤ) - a.1) * ((c.2 : ℤ) - a.2) ≠ ((b.2 : ℤ) - a.2) * ((c.1 : ℤ) - a.1)
      decide +kernel
    · decide +kernel

  have seed9 : Seed 9 3 := by
    let S : Finset (ℕ × ℕ) := {(0,5), (0,6), (1,2), (1,4), (2,1), (2,8), (3,1), (3,5), (4,0), (4,8), (5,3), (5,7), (6,0), (6,7), (7,4), (7,6), (8,2), (8,3)}
    refine ⟨S, ?_, ?_, ?_⟩
    · change ∀ z ∈ S, z.1 < 9 ∧ z.2 < 9
      decide +kernel
    · change ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
          ((b.1 : ℤ) - a.1) * ((c.2 : ℤ) - a.2) ≠ ((b.2 : ℤ) - a.2) * ((c.1 : ℤ) - a.1)
      decide +kernel
    · decide +kernel

  have seed12 : Seed 12 4 := by
    let S : Finset (ℕ × ℕ) := {(0,2), (0,8), (1,1), (1,10), (2,6), (2,11), (3,0), (3,4), (4,6), (4,8), (5,2), (5,4), (6,7), (6,9), (7,3), (7,5), (8,7), (8,11), (9,0), (9,5), (10,1), (10,10), (11,3), (11,9)}
    refine ⟨S, ?_, ?_, ?_⟩
    · change ∀ z ∈ S, z.1 < 12 ∧ z.2 < 12
      decide +kernel
    · change ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
          ((b.1 : ℤ) - a.1) * ((c.2 : ℤ) - a.2) ≠ ((b.2 : ℤ) - a.2) * ((c.1 : ℤ) - a.1)
      decide +kernel
    · decide +kernel
  change ∀ k : ℕ, 4 ≤ k → Seed (k*k) k at squares
  change ∀ k : ℕ, 4 ≤ k → Seed (k*(k+1)) (k+1) at rectangles
  have sq (k : ℕ) (hk : 2 ≤ k) : Seed (k*k) k := by
    by_cases h : 4 ≤ k
    · exact squares k h
    · interval_cases k <;> first | exact seed4 | exact seed9
  have pr (k : ℕ) (hk : 2 ≤ k) : Seed (k*(k+1)) (k+1) := by
    by_cases h : 4 ≤ k
    · exact rectangles k h
    · interval_cases k <;> first | exact seed6 | exact seed12
  intro n hn _
  let k := Nat.sqrt n
  have hlo : k*k ≤ n := Nat.sqrt_le n
  have hhi : n < (k+1)*(k+1) := Nat.lt_succ_sqrt n
  have hk : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> omega
  by_cases h : n ≤ k*(k+1)
  · exact bridge hlo h (by rw [Nat.mul_add, Nat.mul_one]) (sq k hk) (weaken (pr k hk))
  · exact bridge (Nat.le_of_not_ge h) hhi.le (by rw [Nat.add_mul, Nat.one_mul]) (pr k hk) (sq (k+1) (by omega))
