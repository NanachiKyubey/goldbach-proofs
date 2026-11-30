import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith

-- child 1 zh: 核验 80 亿处每个互素余数类相对主项的亏损上界，作为第一段的起始值。
-- child 1 en: Verify the deficit bounds for every reduced class at 8 billion.
-- child 2 zh: 核验 80 亿至 86.65 亿的增量，覆盖段内原题网格点及右端交接值。
-- child 2 en: Bound the incremental deficit on the first window at all parent grid points and at its right boundary.
-- child 3 zh: 核验 86.65 亿至 93.30 亿的增量，覆盖段内原题网格点及右端交接值。
-- child 3 en: Bound the incremental deficit on the second window at all parent grid points and at its right boundary.
-- child 4 zh: 核验 93.30 亿至 100 亿的增量，覆盖段内原题网格点及上限。
-- child 4 en: Bound the incremental deficit at all parent grid points in the final window, including the cap.
theorem Conjectures.Cuts.Cut45c0152fe54c091416fad3ae
    (hAnchor : ∀ (q a : ℕ), 3 ≤ q → q ≤ 105 → a < q → a.Coprime q →
      (8000000000 : ℝ) / (q.totient : ℝ) -
        ∑ n ∈ Finset.range 8000000001 with n % q = a % q,
          ArithmeticFunction.vonMangoldt n ≤ 1024 * (((15817431513269369469033127451499207275843244277747786437544862313720948753724250252497689212563270733226483702153520507154720934842490479322041744111853380278838618693308827343922057311954054463685214444728057256446922145580559288262804802485117805 >>> (8 * (q - 3))) % 256 : ℕ) : ℝ))
    (hFirst : ∀ (q a : ℕ), 3 ≤ q → q ≤ 105 → a < q → a.Coprime q →
      let d : ℝ := 1024 * (((15817431513269369469033127451499207275843244277747786437544862313720948753724250252497689212563270733226483702153520507154720934842490479322041744111853380278838618693308827343922057311954054463685214444728057256446922145580559288262804802485117805 >>> (8 * (q - 3))) % 256 : ℕ) : ℝ)
      let e : ℝ := 1024 * (((21093898432435798435192822420246708015482388888427231674534676512351741058040208035923440622432995893720835020880930429711542108936017664681577605298653500872861705613887813507331200811948176411425537307215808870864263366441667826506953825674354037 >>> (8 * (q - 3))) % 256 : ℕ) : ℝ)
      (((8665000000 : ℝ) - (8000000000 : ℝ)) / (q.totient : ℝ) -
        ∑ n ∈ Finset.Ioc (8000000000 : ℕ) 8665000000 with n % q = a % q,
          ArithmeticFunction.vonMangoldt n ≤ e - d) ∧
      (        ∀ (j : ℕ),
          let x : ℕ := min (10 ^ 10) (8000000000 + 175000 * q.totient * j)
          8000000000 ≤ x → x ≤ 8665000000 →
          ((x : ℝ) - (8000000000 : ℝ)) / (q.totient : ℝ) -
          ∑ n ∈ Finset.Ioc (8000000000 : ℕ) x with n % q = a % q,
            ArithmeticFunction.vonMangoldt n ≤ 180000 - d))
    (hMiddle : ∀ (q a : ℕ), 3 ≤ q → q ≤ 105 → a < q → a.Coprime q →
      let d : ℝ := 1024 * (((21093898432435798435192822420246708015482388888427231674534676512351741058040208035923440622432995893720835020880930429711542108936017664681577605298653500872861705613887813507331200811948176411425537307215808870864263366441667826506953825674354037 >>> (8 * (q - 3))) % 256 : ℕ) : ℝ)
      let e : ℝ := 1024 * (((31182424729317843914849357557723058860012500965797080238743435030292315154366273973239935880237107568527636348465647795851992835586318784645003085231865786080786273620363190112044383404433423123644571245895134611128957333303099040405668533351311249 >>> (8 * (q - 3))) % 256 : ℕ) : ℝ)
      (((9330000000 : ℝ) - (8665000000 : ℝ)) / (q.totient : ℝ) -
        ∑ n ∈ Finset.Ioc (8665000000 : ℕ) 9330000000 with n % q = a % q,
          ArithmeticFunction.vonMangoldt n ≤ e - d) ∧
      (        ∀ (j : ℕ),
          let x : ℕ := min (10 ^ 10) (8000000000 + 175000 * q.totient * j)
          8665000000 ≤ x → x ≤ 9330000000 →
          ((x : ℝ) - (8665000000 : ℝ)) / (q.totient : ℝ) -
          ∑ n ∈ Finset.Ioc (8665000000 : ℕ) x with n % q = a % q,
            ArithmeticFunction.vonMangoldt n ≤ 180000 - d))
    (hLast : ∀ (q a : ℕ), 3 ≤ q → q ≤ 105 → a < q → a.Coprime q →
      let d : ℝ := 1024 * (((31182424729317843914849357557723058860012500965797080238743435030292315154366273973239935880237107568527636348465647795851992835586318784645003085231865786080786273620363190112044383404433423123644571245895134611128957333303099040405668533351311249 >>> (8 * (q - 3))) % 256 : ℕ) : ℝ)
      ∀ (j : ℕ),
        let x : ℕ := min (10 ^ 10) (8000000000 + 175000 * q.totient * j)
        9330000000 ≤ x → x ≤ 10000000000 →
        ((x : ℝ) - (9330000000 : ℝ)) / (q.totient : ℝ) -
        ∑ n ∈ Finset.Ioc (9330000000 : ℕ) x with n % q = a % q,
          ArithmeticFunction.vonMangoldt n ≤ 180000 - d) :
    (∀ (x1 x2 x3 : ℕ),   (3 : ℕ) ≤ x1 →     x1 ≤ (105 : ℕ) →       x2 < x1 →         x2.Coprime x1 →           have x8 : ℕ := Min.min ((10 : ℕ) ^ (10 : ℕ)) ((8000000000 : ℕ) + (175000 : ℕ) * x1.totient * x3);           ↑x8 / ↑x1.totient - ∑ x9 ∈ Finset.range (x8 + (1 : ℕ)) with x9 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x9 ≤ (180000 : ℝ)) := by
  let boundaryDeficit (table q : ℕ) : ℝ :=
    1024 * (((table >>> (8 * (q - 3))) % 256 : ℕ) : ℝ)

  let cumulativeDeficit (q a x : ℕ) : ℝ :=
    (x : ℝ) / (q.totient : ℝ) -
      ∑ n ∈ Finset.range (x+1) with n % q = a % q, ArithmeticFunction.vonMangoldt n

  let intervalDeficit (q a left right : ℕ) : ℝ :=
    ((right : ℝ) - (left : ℝ)) / (q.totient : ℝ) -
      ∑ n ∈ Finset.Ioc left right with n % q = a % q, ArithmeticFunction.vonMangoldt n

  have addDeficits {q a left right : ℕ} {before during : ℝ} (h : left ≤ right)
      (hBefore : cumulativeDeficit q a left ≤ before)
      (hDuring : intervalDeficit q a left right ≤ during) :
      cumulativeDeficit q a right ≤ before + during := by
    have hSplit :
        (Finset.range (right+1)).filter (fun n => n % q = a % q) =
          (Finset.range (left+1)).filter (fun n => n % q = a % q) ∪
            (Finset.Ioc left right).filter (fun n => n % q = a % q) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
      omega
    have hDisjoint : Disjoint
        ((Finset.range (left+1)).filter (fun n => n % q = a % q))
        ((Finset.Ioc left right).filter (fun n => n % q = a % q)) := by
      apply Finset.disjoint_left.mpr
      intro n hFirst hSecond
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hFirst hSecond
      omega
    unfold cumulativeDeficit at hBefore ⊢
    unfold intervalDeficit at hDuring
    rw [hSplit, Finset.sum_union hDisjoint]
    rw [sub_div] at hDuring
    linarith only [hBefore, hDuring]
  intro q a j hq hmax ha hc
  let x : ℕ := min (10 ^ 10) (8000000000 + 175000 * q.totient * j)
  let d0 := boundaryDeficit 15817431513269369469033127451499207275843244277747786437544862313720948753724250252497689212563270733226483702153520507154720934842490479322041744111853380278838618693308827343922057311954054463685214444728057256446922145580559288262804802485117805 q
  let d1 := boundaryDeficit 21093898432435798435192822420246708015482388888427231674534676512351741058040208035923440622432995893720835020880930429711542108936017664681577605298653500872861705613887813507331200811948176411425537307215808870864263366441667826506953825674354037 q
  let d2 := boundaryDeficit 31182424729317843914849357557723058860012500965797080238743435030292315154366273973239935880237107568527636348465647795851992835586318784645003085231865786080786273620363190112044383404433423123644571245895134611128957333303099040405668533351311249 q
  change cumulativeDeficit q a x ≤ 180000
  have hx0 : 8000000000 ≤ x :=
    le_min (by decide) (Nat.le_add_right _ _)
  have hxEnd : x ≤ 10000000000 := min_le_left _ _
  have anchor : cumulativeDeficit q a 8000000000 ≤ d0 := hAnchor q a hq hmax ha hc
  have first := hFirst q a hq hmax ha hc
  have middle := hMiddle q a hq hmax ha hc
  have last := hLast q a hq hmax ha hc
  have startMiddle : cumulativeDeficit q a 8665000000 ≤ d1 := by
    have h : intervalDeficit q a 8000000000 8665000000 ≤ d1 - d0 := first.1
    have hSum := addDeficits (by decide : 8000000000 ≤ 8665000000) anchor h
    linarith only [hSum]
  have startLast : cumulativeDeficit q a 9330000000 ≤ d2 := by
    have h : intervalDeficit q a 8665000000 9330000000 ≤ d2 - d1 := middle.1
    have hSum := addDeficits (by decide : 8665000000 ≤ 9330000000) startMiddle h
    linarith only [hSum]
  by_cases hFirstEnd : x ≤ 8665000000
  · have h : intervalDeficit q a 8000000000 x ≤ 180000 - d0 := first.2 j hx0 hFirstEnd
    have hSum := addDeficits hx0 anchor h
    linarith only [hSum]
  · have hxMiddle := (lt_of_not_ge hFirstEnd).le
    by_cases hMiddleEnd : x ≤ 9330000000
    · have h : intervalDeficit q a 8665000000 x ≤ 180000 - d1 := middle.2 j hxMiddle hMiddleEnd
      have hSum := addDeficits hxMiddle startMiddle h
      linarith only [hSum]
    · have hxLast := (lt_of_not_ge hMiddleEnd).le
      have h : intervalDeficit q a 9330000000 x ≤ 180000 - d2 := last j hxLast hxEnd
      have hSum := addDeficits hxLast startLast h
      linarith only [hSum]
