import Mathlib

/-!
Low-range cut of the log-square window density, for starts 10^6 ≤ x2 ≤ 10^9.

The witness x1 is taken so small that the floor of x1 times squared log is 0 on the whole
range, so only one sum of two odd primes per window has to be produced.

Two finite nets of odd primes are used.  Slist is a chain of odd primes with consecutive gaps
at most L = 23400, starting just below 10^6.  Alist is a chain of odd primes with consecutive
gaps at most G = (max Slist - min Slist) + L, starting at 3 and ending beyond 10^9 - max Slist.
For a start x2 the intervals (x2 - s, x2 + L - s] over s in Slist tile a contiguous integer
interval of length G, so one of them contains an entry a of Alist; for that a the interval
(x2 - a, x2 + L - a] has length L and meets Slist, which gives s with
x2 < s + a ≤ x2 + L.  Finally L ≤ 123 (log x2)^2 on the range, so s + a lies in the window.

The finitely many primality facts are certified with Mathlib's primality tactic
(Mathlib.Tactic.Primality, Lucas certificates).
-/

namespace Conjectures.Cuts.Task20b5659b31c04bbd09e1afb6_aux

/-- `Chain G l`: `l` is nonempty, strictly increasing, with consecutive gaps at most `G`. -/
def Chain (G : ℕ) : List ℕ → Prop
  | [] => False
  | [_] => True
  | a :: b :: t => a < b ∧ b ≤ a + G ∧ Chain G (b :: t)

/-- Every entry of a chain is at least its head. -/
lemma chain_head_le {G a : ℕ} : ∀ {t : List ℕ}, Chain G (a :: t) → ∀ x ∈ a :: t, a ≤ x
  | [], _, x, hx => by
    rcases List.mem_cons.mp hx with h1 | h1
    · omega
    · exact absurd h1 (by simp)
  | b :: t, h, x, hx => by
    obtain ⟨hab, _, hrest⟩ := h
    rcases List.mem_cons.mp hx with h1 | h1
    · omega
    · exact (le_of_lt hab).trans (chain_head_le hrest x h1)

/-- A chain of gap at most `G` meets every integer interval of length `G` that starts at or
after one of its entries and ends before one of its entries plus `G`. -/
lemma cover (G v : ℕ) : ∀ (l : List ℕ), Chain G l →
    (∃ lo ∈ l, lo ≤ v) → (∃ hi ∈ l, v < hi + G) → ∃ a ∈ l, v < a + G ∧ a ≤ v
  | [], h, _, _ => absurd h (by simp [Chain])
  | [a], _, ⟨lo, hlo, hlov⟩, ⟨hi, hhi, vhi⟩ => by
    have h1 : lo = a := List.mem_singleton.mp hlo
    have h2 : hi = a := List.mem_singleton.mp hhi
    refine ⟨a, List.mem_singleton_self a, by omega, by omega⟩
  | a :: b :: t, h, ⟨lo, hlo, hlov⟩, ⟨hi, hhi, vhi⟩ => by
    obtain ⟨hab, hgap, hrest⟩ := h
    by_cases hvb : v < b
    · have halo : a ≤ v := by
        rcases List.mem_cons.mp hlo with h1 | h1
        · omega
        · have h2 : b ≤ lo := chain_head_le hrest lo h1
          omega
      exact ⟨a, List.mem_cons_self, by omega, halo⟩
    · have hb : b ≤ v := by omega
      have hhi' : ∃ hi' ∈ b :: t, v < hi' + G := by
        rcases List.mem_cons.mp hhi with h1 | h1
        · refine ⟨b, List.mem_cons_self, by omega⟩
        · exact ⟨hi, h1, vhi⟩
      obtain ⟨c, hc, hc1, hc2⟩ := cover G v (b :: t) hrest ⟨b, List.mem_cons_self, hb⟩ hhi'
      exact ⟨c, List.mem_cons_of_mem a hc, hc1, hc2⟩

/-- The short net: odd primes with consecutive gaps at most 23400. -/
abbrev Slist : List ℕ := [999983, 1023367, 1046711, 1070093, 1093493, 1116893, 1140289, 1163689, 1187089, 1210483, 1233851, 1257251, 1280651, 1304033, 1327427, 1350823, 1374211, 1397609, 1420999, 1444309, 1467703, 1491103, 1514497, 1537897, 1561279, 1584643, 1608041, 1631407, 1654799, 1678199, 1701589, 1724981, 1748377, 1771751, 1795151, 1818539, 1841929, 1865329, 1888727, 1912121, 1935517, 1958917, 1982293, 2005693, 2029091, 2052473, 2075869, 2099263, 2122657, 2146051, 2169443, 2192837, 2216237, 2239607, 2263007, 2286379, 2309771, 2333167, 2356553, 2379953, 2403347, 2426747, 2450143, 2473529, 2496919, 2520319, 2543719, 2567113, 2590507, 2613901, 2637301, 2660659, 2684057, 2707457, 2730823, 2754203, 2777603, 2801003, 2824399, 2847799, 2871199, 2894587, 2917973, 2941363, 2964743, 2988143, 3011543, 3034921, 3058303, 3081703, 3105103, 3128501, 3151901, 3175259, 3198659, 3222059, 3245441, 3268831, 3292229, 3315619, 3339019, 3362417, 3385817, 3409213, 3432613, 3456001, 3479393, 3502789, 3526183, 3549547, 3572939, 3596323, 3619723, 3643099, 3666493, 3689887, 3713287, 3736669, 3760067, 3783467, 3806867, 3830263, 3853649, 3877043, 3900439, 3923839, 3947233, 3970633, 3994021, 4017407, 4040797, 4064197, 4087597, 4110989, 4134341, 4157731, 4181129, 4204523, 4227893, 4251293, 4274689, 4298089, 4321483, 4344881, 4368281, 4391671, 4415069, 4438463, 4461823, 4485223, 4508617, 4532009, 4555409, 4578767, 4602137, 4625519, 4648907, 4672307, 4695701, 4719097, 4742489, 4765883, 4789277, 4812653, 4836037, 4859431, 4882819, 4906207, 4929599, 4952993, 4976383, 4999783, 5023169, 5046557, 5069951, 5093351, 5116739, 5140133, 5163527, 5186927, 5210323, 5233703, 5257103, 5280503, 5303891, 5327291, 5350691, 5374079, 5397473, 5420873, 5444249, 5467621, 5491001, 5514401, 5537789, 5561189, 5584583, 5607971, 5631361, 5654749, 5678149, 5701517, 5724883, 5748269, 5771663, 5795059, 5818457]

/-- The long net: odd primes with consecutive gaps at most 4841874. -/
abbrev Alist : List ℕ := [3, 4841849, 9683719, 14525593, 19367461, 24209329, 29051203, 33893071, 38734897, 43576739, 48418609, 53260481, 58102351, 62944213, 67786087, 72627923, 77469781, 82311653, 87153499, 91995311, 96837163, 101679037, 106520903, 111362773, 116204629, 121046501, 125888363, 130730233, 135572069, 140413939, 145255811, 150097667, 154939517, 159781373, 164623231, 169465103, 174306971, 179148841, 183990707, 188832559, 193674433, 198516299, 203358173, 208200029, 213041897, 217883767, 222725627, 227567489, 232409351, 237251219, 242093087, 246934957, 251776831, 256618699, 261460571, 266302411, 271144267, 275986141, 280828003, 285669871, 290511743, 295353607, 300195473, 305037347, 309879197, 314721067, 319562933, 324404797, 329246669, 334088509, 338930381, 343772251, 348614089, 353455937, 358297789, 363139661, 367981513, 372823387, 377665247, 382507063, 387348931, 392190791, 397032617, 401874457, 406716319, 411558187, 416400053, 421241927, 426083783, 430925647, 435767509, 440609381, 445451243, 450293101, 455134951, 459976823, 464818693, 469660549, 474502411, 479344273, 484186141, 489028009, 493869881, 498711751, 503553623, 508395487, 513237287, 518079083, 522920933, 527762801, 532604671, 537446519, 542288393, 547130263, 551972119, 556813967, 561655823, 566497691, 571339529, 576181393, 581023253, 585865121, 590706983, 595548829, 600390701, 605232539, 610074373, 614916241, 619758071, 624599933, 629441789, 634283647, 639125521, 643967381, 648809243, 653651111, 658492981, 663334831, 668176651, 673018523, 677860357, 682702219, 687544069, 692385937, 697227809, 702069659, 706911521, 711753389, 716595259, 721437127, 726278999, 731120869, 735962737, 740804569, 745646423, 750488293, 755330141, 760172003, 765013841, 769855679, 774697541, 779539399, 784381267, 789223133, 794064847, 798906677, 803748541, 808590407, 813432239, 818274113, 823115981, 827957807, 832799657, 837641479, 842483347, 847325209, 852167051, 857008909, 861850721, 866692571, 871534429, 876376297, 881218153, 886060001, 890901871, 895743743, 900585601, 905427469, 910269343, 915111217, 919953091, 924794947, 929636809, 934478659, 939320519, 944162357, 949004201, 953846063, 958687913, 963529781, 968371637, 973213489, 978055357, 982897231, 987739099, 992580943, 997422779]

lemma chainS : Chain 23400 Slist := by
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  trivial

lemma chainA : Chain 4841874 Alist := by
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  trivial

lemma primeS : ∀ p ∈ Slist, Nat.Prime p ∧ p ≠ 2 := by
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 79, 6329] }, .lucas { root := 3, primeFactors := [2, 7, 113] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 79, 127] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 19, 787] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 267523] }, .lucas { root := 2, primeFactors := [2, 3, 44587] }, .lucas { root := 3, primeFactors := [2, 3, 2477] }, .lucas { root := 2, primeFactors := [2, 619] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 461, 593] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 113, 353] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5939] }, .lucas { root := 2, primeFactors := [2, 2969] }, .lucas { root := 3, primeFactors := [2, 7, 53] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 48487] }, .lucas { root := 5, primeFactors := [2, 3, 8081] }, .lucas { root := 3, primeFactors := [2, 5, 101] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7, 3533] }, .lucas { root := 2, primeFactors := [2, 883] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 13, 739] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 24677] }, .lucas { root := 2, primeFactors := [2, 31, 199] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 47, 107] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7, 3659] }, .lucas { root := 2, primeFactors := [2, 31, 59] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 40751] }, .lucas { root := 14, primeFactors := [2, 5, 163] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 663713] }, .lucas { root := 5, primeFactors := [2, 7, 2963] }, .lucas { root := 2, primeFactors := [2, 1481] }, .lucas { root := 3, primeFactors := [2, 5, 37] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 97, 211] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 15269] }, .lucas { root := 2, primeFactors := [2, 11, 347] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 41, 4261] }, .lucas { root := 2, primeFactors := [2, 3, 5, 71] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 47, 5039] }, .lucas { root := 11, primeFactors := [2, 11, 229] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 23, 5233] }, .lucas { root := 10, primeFactors := [2, 3, 109] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 67, 1217] }, .lucas { root := 3, primeFactors := [2, 19] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 53, 521] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 29] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 139, 461] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 260213] }, .lucas { root := 2, primeFactors := [2, 65053] }, .lucas { root := 5, primeFactors := [2, 3, 13, 139] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 109, 2423] }, .lucas { root := 5, primeFactors := [2, 7, 173] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 5743] }, .lucas { root := 10, primeFactors := [2, 3, 11, 29] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 31, 179] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 29, 103, 277] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 317, 2647] }, .lucas { root := 3, primeFactors := [2, 3, 7] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 47, 431] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 86249] }, .lucas { root := 3, primeFactors := [2, 10781] }, .lucas { root := 10, primeFactors := [2, 5, 7, 11] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 7, 3469] }, .lucas { root := 2, primeFactors := [2, 3, 17] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 19, 373] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 7, 23, 223] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 137, 6637] }, .lucas { root := 2, primeFactors := [2, 3, 7, 79] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 11, 6977] }, .lucas { root := 3, primeFactors := [2, 109] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 38861] }, .lucas { root := 14, primeFactors := [2, 5, 29, 67] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 134909] }, .lucas { root := 2, primeFactors := [2, 29, 1163] }, .lucas { root := 5, primeFactors := [2, 7, 83] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 6829] }, .lucas { root := 2, primeFactors := [2, 3, 569] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 31, 43] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 163243] }, .lucas { root := 3, primeFactors := [2, 3, 3023] }, .lucas { root := 5, primeFactors := [2, 1511] }, .lucas { root := 11, primeFactors := [2, 5, 151] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 97, 131] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 23, 43] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7, 41, 101] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 173, 1483] }, .lucas { root := 2, primeFactors := [2, 3, 13, 19] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 43, 149] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 17, 1871] }, .lucas { root := 14, primeFactors := [2, 5, 11, 17] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 22111] }, .lucas { root := 6, primeFactors := [2, 3, 5, 11, 67] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 19, 251] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 31, 3181] }, .lucas { root := 7, primeFactors := [2, 3, 5, 53] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 353, 1553] }, .lucas { root := 3, primeFactors := [2, 97] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 19, 241] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 58937] }, .lucas { root := 3, primeFactors := [2, 53, 139] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 17, 101, 659] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 37, 3433] }, .lucas { root := 5, primeFactors := [2, 3, 11, 13] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 230977] }, .lucas { root := 5, primeFactors := [2, 3, 401] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 23, 29, 53] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 11, 61, 439] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 148747] }, .lucas { root := 2, primeFactors := [2, 3, 13, 1907] }, .lucas { root := 2, primeFactors := [2, 953] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 29, 3767] }, .lucas { root := 5, primeFactors := [2, 7, 269] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 7, 97, 1787] }, .lucas { root := 2, primeFactors := [2, 19, 47] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 157] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 233, 1327] }, .lucas { root := 3, primeFactors := [2, 3, 13, 17] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 416153] }, .lucas { root := 3, primeFactors := [2, 11, 4729] }, .lucas { root := 17, primeFactors := [2, 3, 197] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 17, 24709] }, .lucas { root := 2, primeFactors := [2, 3, 29, 71] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 353, 1201] }, .lucas { root := 11, primeFactors := [2, 3, 5] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 106963] }, .lucas { root := 3, primeFactors := [2, 3, 17827] }, .lucas { root := 2, primeFactors := [2, 3, 2971] }, .lucas { root := 10, primeFactors := [2, 3, 5, 11] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 71, 2027] }, .lucas { root := 2, primeFactors := [2, 1013] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 18, primeFactors := [2, 3, 5, 8713] }, .lucas { root := 5, primeFactors := [2, 3, 11] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 59, 149] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 11, 13, 443] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 335507] }, .lucas { root := 2, primeFactors := [2, 227, 739] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 661] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 37, 12301] }, .lucas { root := 2, primeFactors := [2, 3, 5, 41] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 19, 599] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 59, 23539] }, .lucas { root := 2, primeFactors := [2, 3, 3923] }, .lucas { root := 2, primeFactors := [2, 37, 53] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 67, 20903] }, .lucas { root := 5, primeFactors := [2, 7, 1493] }, .lucas { root := 2, primeFactors := [2, 373] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 173, 907] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17579] }, .lucas { root := 2, primeFactors := [2, 11, 17, 47] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 17, 853] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 613, 787] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 729493] }, .lucas { root := 5, primeFactors := [2, 3, 31, 37, 53] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 163409] }, .lucas { root := 3, primeFactors := [2, 7, 1459] }, .lucas { root := 3, primeFactors := [2, 3] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 12251] }, .lucas { root := 2, primeFactors := [2, 5, 7] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1494071] }, .lucas { root := 13, primeFactors := [2, 5, 53, 2819] }, .lucas { root := 2, primeFactors := [2, 1409] }, .lucas { root := 3, primeFactors := [2, 11] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 73, 20627] }, .lucas { root := 2, primeFactors := [2, 10313] }, .lucas { root := 3, primeFactors := [2, 1289] }, .lucas { root := 6, primeFactors := [2, 7, 23] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 7, 3613] }, .lucas { root := 2, primeFactors := [2, 3, 7, 43] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 39209] }, .lucas { root := 3, primeFactors := [2, 13, 29] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 39509] }, .lucas { root := 3, primeFactors := [2, 7, 17, 83] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7, 11, 13, 47] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 5, 6257] }, .lucas { root := 3, primeFactors := [2, 17, 23] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 43, 733] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1587629] }, .lucas { root := 2, primeFactors := [2, 7, 56701] }, .lucas { root := 2, primeFactors := [2, 3, 5, 7] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 107, 14947] }, .lucas { root := 2, primeFactors := [2, 3, 47, 53] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 19, 12113] }, .lucas { root := 3, primeFactors := [2, 757] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11, 461] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 108961] }, .lucas { root := 7, primeFactors := [2, 3, 5, 227] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 457, 1801] }, .lucas { root := 11, primeFactors := [2, 3, 5] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 167, 1103] }, .lucas { root := 5, primeFactors := [2, 19, 29] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 61, 3041] }, .lucas { root := 3, primeFactors := [2, 5, 19] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 23, 9137] }, .lucas { root := 3, primeFactors := [2, 571] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 103, 587] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 43, 6607] }, .lucas { root := 3, primeFactors := [2, 3, 367] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 12437] }, .lucas { root := 2, primeFactors := [2, 3109] }, .lucas { root := 6, primeFactors := [2, 3, 7, 37] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 317] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 291899] }, .lucas { root := 2, primeFactors := [2, 145949] }, .lucas { root := 2, primeFactors := [2, 11, 31, 107] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 1619] }, .lucas { root := 2, primeFactors := [2, 809] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 11, 13, 197] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1786469] }, .lucas { root := 2, primeFactors := [2, 31, 14407] }, .lucas { root := 19, primeFactors := [2, 3, 7] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 599387] }, .lucas { root := 2, primeFactors := [2, 17, 61] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 29, 71, 293] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 19, 31957] }, .lucas { root := 2, primeFactors := [2, 3, 2663] }, .lucas { root := 5, primeFactors := [2, 11] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 1997] }, .lucas { root := 2, primeFactors := [2, 499] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 614981] }, .lucas { root := 2, primeFactors := [2, 5, 97, 317] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 53, 11677] }, .lucas { root := 2, primeFactors := [2, 3, 7, 139] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 17, 1409] }, .lucas { root := 3, primeFactors := [2, 11] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 83, 22651] }, .lucas { root := 3, primeFactors := [2, 3, 5, 151] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 113, 16741] }, .lucas { root := 6, primeFactors := [2, 3, 5, 31] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 271919] }, .lucas { root := 7, primeFactors := [2, 79, 1721] }, .lucas { root := 3, primeFactors := [2, 5, 43] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 29, 22013] }, .lucas { root := 2, primeFactors := [2, 5503] }, .lucas { root := 3, primeFactors := [2, 3, 7, 131] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 240853] }, .lucas { root := 2, primeFactors := [2, 3, 20071] }, .lucas { root := 3, primeFactors := [2, 3, 5, 223] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 13, 41, 3637] }, .lucas { root := 2, primeFactors := [2, 3, 101] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 337, 643] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 12823] }, .lucas { root := 3, primeFactors := [2, 3, 2137] }, .lucas { root := 10, primeFactors := [2, 3, 89] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 41117] }, .lucas { root := 2, primeFactors := [2, 19, 541] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 165443] }, .lucas { root := 2, primeFactors := [2, 82721] }, .lucas { root := 6, primeFactors := [2, 5, 11, 47] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 22189] }, .lucas { root := 2, primeFactors := [2, 3, 43] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 17, 173, 683] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 41, 43, 191] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 338683] }, .lucas { root := 2, primeFactors := [2, 3, 47, 1201] }, .lucas { root := 11, primeFactors := [2, 3, 5] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 340633] }, .lucas { root := 5, primeFactors := [2, 3, 19, 83] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 41, 3581] }, .lucas { root := 2, primeFactors := [2, 5, 179] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 29531] }, .lucas { root := 2, primeFactors := [2, 5, 2953] }, .lucas { root := 13, primeFactors := [2, 3, 41] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 29, 59] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 197, 379] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 300323] }, .lucas { root := 2, primeFactors := [2, 11, 17, 73] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 109, 9697] }, .lucas { root := 10, primeFactors := [2, 3, 101] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 101, 619] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 11, 23] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 31, 53, 109] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 41, 1597] }, .lucas { root := 11, primeFactors := [2, 3, 7, 19] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 54311] }, .lucas { root := 11, primeFactors := [2, 5, 5431] }, .lucas { root := 3, primeFactors := [2, 3, 5, 181] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 15601] }, .lucas { root := 23, primeFactors := [2, 3, 5, 13] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 146389] }, .lucas { root := 10, primeFactors := [2, 3, 11, 1109] }, .lucas { root := 2, primeFactors := [2, 277] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 7, 19, 43, 193] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 17, 1097] }, .lucas { root := 3, primeFactors := [2, 137] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 247879] }, .lucas { root := 3, primeFactors := [2, 3, 47, 293] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 35597] }, .lucas { root := 2, primeFactors := [2, 11, 809] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 7, 47, 571] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 43577] }, .lucas { root := 3, primeFactors := [2, 13, 419] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 13, 181] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 787, 2909] }, .lucas { root := 2, primeFactors := [2, 727] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 11, 31, 241] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 37, 62507] }, .lucas { root := 2, primeFactors := [2, 31253] }, .lucas { root := 2, primeFactors := [2, 13, 601] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2324453] }, .lucas { root := 2, primeFactors := [2, 13, 44701] }, .lucas { root := 2, primeFactors := [2, 3, 5, 149] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 80557] }, .lucas { root := 2, primeFactors := [2, 3, 7, 137] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 46957] }, .lucas { root := 5, primeFactors := [2, 3, 7, 13, 43] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 65543] }, .lucas { root := 5, primeFactors := [2, 32771] }, .lucas { root := 2, primeFactors := [2, 5, 29, 113] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 47, 12613] }, .lucas { root := 2, primeFactors := [2, 3, 1051] }, .lucas { root := 7, primeFactors := [2, 3, 5, 7] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 17, 12743] }, .lucas { root := 5, primeFactors := [2, 23, 277] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 269, 4451] }, .lucas { root := 2, primeFactors := [2, 5, 89] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 92551] }, .lucas { root := 7, primeFactors := [2, 3, 5, 617] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 403003] }, .lucas { root := 2, primeFactors := [2, 3, 17, 439] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 43, 3767] }, .lucas { root := 5, primeFactors := [2, 7, 269] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 103, 7901] }, .lucas { root := 2, primeFactors := [2, 5, 79] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 272567] }, .lucas { root := 5, primeFactors := [2, 7, 19469] }, .lucas { root := 2, primeFactors := [2, 31, 157] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 2464799] }, .lucas { root := 7, primeFactors := [2, 7, 3593] }, .lucas { root := 3, primeFactors := [2, 449] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 14071] }, .lucas { root := 7, primeFactors := [2, 3, 5, 7, 67] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 53, 15649] }, .lucas { root := 11, primeFactors := [2, 3, 163] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 43, 19379] }, .lucas { root := 2, primeFactors := [2, 9689] }, .lucas { root := 3, primeFactors := [2, 7, 173] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 78487] }, .lucas { root := 3, primeFactors := [2, 3, 103, 127] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1261639] }, .lucas { root := 11, primeFactors := [2, 3, 7, 17, 19, 31] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 5, 101399] }, .lucas { root := 7, primeFactors := [2, 11, 419] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 23, 43, 103] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 19, 12241] }, .lucas { root := 7, primeFactors := [2, 3, 5, 17] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 55871] }, .lucas { root := 7, primeFactors := [2, 5, 37, 151] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 43, 60041] }, .lucas { root := 3, primeFactors := [2, 5, 19, 79] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 59, 113, 389] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 67, 997] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 43, 3203] }, .lucas { root := 2, primeFactors := [2, 1601] }, .lucas { root := 3, primeFactors := [2, 5] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 41, 61, 1051] }, .lucas { root := 7, primeFactors := [2, 3, 5, 7] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 2640251] }, .lucas { root := 6, primeFactors := [2, 5, 59, 179] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 530389] }, .lucas { root := 6, primeFactors := [2, 3, 1637] }, .lucas { root := 2, primeFactors := [2, 409] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 17, 31337] }, .lucas { root := 3, primeFactors := [2, 3917] }, .lucas { root := 2, primeFactors := [2, 11, 89] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 647, 827] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 2687039] }, .lucas { root := 11, primeFactors := [2, 1343519] }, .lucas { root := 7, primeFactors := [2, 11, 173, 353] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 31, 5441] }, .lucas { root := 3, primeFactors := [2, 5, 17] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 101, 6709] }, .lucas { root := 2, primeFactors := [2, 3, 13, 43] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 680531] }, .lucas { root := 6, primeFactors := [2, 5, 68053] }, .lucas { root := 5, primeFactors := [2, 3, 53, 107] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 91127] }, .lucas { root := 5, primeFactors := [2, 7, 23, 283] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 17, 19] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 61, 113] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 41, 33767] }, .lucas { root := 5, primeFactors := [2, 16883] }, .lucas { root := 2, primeFactors := [2, 23, 367] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1390297] }, .lucas { root := 5, primeFactors := [2, 3, 53, 1093] }, .lucas { root := 5, primeFactors := [2, 3, 7, 13] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 43, 64937] }, .lucas { root := 3, primeFactors := [2, 8117] }, .lucas { root := 2, primeFactors := [2, 2029] }, .lucas { root := 2, primeFactors := [2, 3, 13] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 560797] }, .lucas { root := 5, primeFactors := [2, 3, 17, 2749] }, .lucas { root := 6, primeFactors := [2, 3, 229] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 26, primeFactors := [2, 3, 5, 7, 419] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 42839] }, .lucas { root := 11, primeFactors := [2, 21419] }, .lucas { root := 2, primeFactors := [2, 10709] }, .lucas { root := 2, primeFactors := [2, 2677] }, .lucas { root := 2, primeFactors := [2, 3, 223] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 23, 2939] }, .lucas { root := 2, primeFactors := [2, 13, 113] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 29, 2137] }, .lucas { root := 10, primeFactors := [2, 3, 89] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 47, 67, 101] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 151, 307] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 221987] }, .lucas { root := 2, primeFactors := [2, 17, 6529] }, .lucas { root := 7, primeFactors := [2, 3, 17] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 965843] }, .lucas { root := 2, primeFactors := [2, 337, 1433] }, .lucas { root := 3, primeFactors := [2, 179] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 14843] }, .lucas { root := 2, primeFactors := [2, 41, 181] }]), by decide⟩
  intro p hp
  simp at hp

lemma primeA : ∀ p ∈ Alist, Nat.Prime p ∧ p ≠ 2 := by
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses []), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 55021] }, .lucas { root := 6, primeFactors := [2, 3, 5, 7, 131] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 31, 4733] }, .lucas { root := 5, primeFactors := [2, 7, 13] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 605233] }, .lucas { root := 7, primeFactors := [2, 3, 467] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 19, 809] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 31, primeFactors := [2, 3, 11, 13, 3527] }, .lucas { root := 5, primeFactors := [2, 41, 43] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 89, 54403] }, .lucas { root := 2, primeFactors := [2, 3, 9067] }, .lucas { root := 3, primeFactors := [2, 3, 1511] }, .lucas { root := 11, primeFactors := [2, 5, 151] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 17, 66457] }, .lucas { root := 5, primeFactors := [2, 3, 13, 71] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 806977] }, .lucas { root := 5, primeFactors := [2, 3, 467] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 21788369] }, .lucas { root := 3, primeFactors := [2, 7, 227, 857] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 7, 144103] }, .lucas { root := 3, primeFactors := [2, 3, 7, 47, 73] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 13, 31, 59] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 509, 761] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 83, 63197] }, .lucas { root := 2, primeFactors := [2, 7, 37, 61] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 11297681] }, .lucas { root := 3, primeFactors := [2, 5, 141221] }, .lucas { root := 2, primeFactors := [2, 5, 23, 307] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 36313961] }, .lucas { root := 3, primeFactors := [2, 5, 907849] }, .lucas { root := 7, primeFactors := [2, 3, 467] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 18, primeFactors := [2, 3, 5, 1291163] }, .lucas { root := 2, primeFactors := [2, 645581] }, .lucas { root := 2, primeFactors := [2, 5, 13, 191] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1747, 11779] }, .lucas { root := 2, primeFactors := [2, 3, 97] }, .lucas { root := 2, primeFactors := [2, 3, 13, 151] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 2063, 2347] }, .lucas { root := 5, primeFactors := [2, 1031] }, .lucas { root := 14, primeFactors := [2, 5, 103] }, .lucas { root := 3, primeFactors := [2, 3, 17, 23] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 11, 269, 3109] }, .lucas { root := 6, primeFactors := [2, 3, 7, 37] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 41, 89, 4423] }, .lucas { root := 3, primeFactors := [2, 3, 11, 67] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 409, 20717] }, .lucas { root := 2, primeFactors := [2, 5179] }, .lucas { root := 2, primeFactors := [2, 3, 863] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 2137, 24923] }, .lucas { root := 10, primeFactors := [2, 3, 89] }, .lucas { root := 2, primeFactors := [2, 17, 733] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 269, 34499] }, .lucas { root := 2, primeFactors := [2, 47, 367] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 9683719] }, .lucas { root := 3, primeFactors := [2, 3, 11, 31, 4733] }, .lucas { root := 5, primeFactors := [2, 7, 13] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 5, 242093] }, .lucas { root := 2, primeFactors := [2, 29, 2087] }, .lucas { root := 5, primeFactors := [2, 7, 149] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 887, 2447] }, .lucas { root := 5, primeFactors := [2, 1223] }, .lucas { root := 5, primeFactors := [2, 13, 47] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 647, 8419] }, .lucas { root := 3, primeFactors := [2, 3, 23, 61] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19, 1783843] }, .lucas { root := 2, primeFactors := [2, 3, 127, 2341] }, .lucas { root := 7, primeFactors := [2, 3, 5, 13] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 1433, 2333] }, .lucas { root := 3, primeFactors := [2, 179] }, .lucas { root := 2, primeFactors := [2, 11, 53] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7, 23, 83, 1087] }, .lucas { root := 3, primeFactors := [2, 3, 181] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 75048833] }, .lucas { root := 3, primeFactors := [2, 586319] }, .lucas { root := 13, primeFactors := [2, 71, 4129] }, .lucas { root := 13, primeFactors := [2, 3, 43] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2887, 13417] }, .lucas { root := 5, primeFactors := [2, 3, 13, 37] }, .lucas { root := 5, primeFactors := [2, 3, 13, 43] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 39945343] }, .lucas { root := 5, primeFactors := [2, 3, 17, 23, 17027] }, .lucas { root := 2, primeFactors := [2, 8513] }, .lucas { root := 5, primeFactors := [2, 7, 19] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 443, 4129] }, .lucas { root := 13, primeFactors := [2, 3, 43] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 107, 263, 3011] }, .lucas { root := 2, primeFactors := [2, 5, 7, 43] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 17430697] }, .lucas { root := 5, primeFactors := [2, 3, 242093] }, .lucas { root := 2, primeFactors := [2, 29, 2087] }, .lucas { root := 5, primeFactors := [2, 7, 149] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 43, primeFactors := [2, 3, 5, 13, 23, 4993] }, .lucas { root := 5, primeFactors := [2, 3, 13] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 349, 263597] }, .lucas { root := 2, primeFactors := [2, 65899] }, .lucas { root := 3, primeFactors := [2, 3, 7, 523] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 47, 337, 1987] }, .lucas { root := 2, primeFactors := [2, 3, 331] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 144103] }, .lucas { root := 3, primeFactors := [2, 3, 7, 47, 73] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 99258149] }, .lucas { root := 2, primeFactors := [2, 11, 2255867] }, .lucas { root := 2, primeFactors := [2, 17, 43, 1543] }, .lucas { root := 5, primeFactors := [2, 3, 257] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 97, 524119] }, .lucas { root := 3, primeFactors := [2, 3, 7, 12479] }, .lucas { root := 23, primeFactors := [2, 17, 367] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 109, 477523] }, .lucas { root := 2, primeFactors := [2, 3, 37, 239] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 2797, 9521] }, .lucas { root := 2, primeFactors := [2, 3, 233] }, .lucas { root := 3, primeFactors := [2, 5, 7, 17] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 36313961] }, .lucas { root := 3, primeFactors := [2, 5, 907849] }, .lucas { root := 7, primeFactors := [2, 3, 467] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 1777, 2161] }, .lucas { root := 5, primeFactors := [2, 3, 37] }, .lucas { root := 23, primeFactors := [2, 3, 5] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1777871] }, .lucas { root := 7, primeFactors := [2, 5, 177787] }, .lucas { root := 2, primeFactors := [2, 3, 7, 17, 83] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 107, 43441] }, .lucas { root := 11, primeFactors := [2, 3, 5, 181] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 131, 53267] }, .lucas { root := 2, primeFactors := [2, 26633] }, .lucas { root := 3, primeFactors := [2, 3329] }, .lucas { root := 3, primeFactors := [2, 13] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 173, 359, 1949] }, .lucas { root := 2, primeFactors := [2, 487] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1747, 11779] }, .lucas { root := 2, primeFactors := [2, 3, 97] }, .lucas { root := 2, primeFactors := [2, 3, 13, 151] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 3, 5, 8392561] }, .lucas { root := 31, primeFactors := [2, 3, 5, 11, 17] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 7, 157, 38917] }, .lucas { root := 5, primeFactors := [2, 3, 23, 47] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7, 533593] }, .lucas { root := 10, primeFactors := [2, 3, 7411] }, .lucas { root := 2, primeFactors := [2, 3, 5, 13, 19] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 11, 806977] }, .lucas { root := 5, primeFactors := [2, 3, 467] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 199, 227089] }, .lucas { root := 13, primeFactors := [2, 3, 19, 83] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 193, 23833] }, .lucas { root := 5, primeFactors := [2, 3, 331] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7, 13, 37, 13901] }, .lucas { root := 2, primeFactors := [2, 5, 139] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 17, 560137] }, .lucas { root := 10, primeFactors := [2, 3, 23339] }, .lucas { root := 2, primeFactors := [2, 7, 1667] }, .lucas { root := 2, primeFactors := [2, 7, 17] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 17, 199, 42937] }, .lucas { root := 5, primeFactors := [2, 3, 1789] }, .lucas { root := 6, primeFactors := [2, 3, 149] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 577, 85313] }, .lucas { root := 3, primeFactors := [2, 31, 43] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 29, 239, 2707] }, .lucas { root := 2, primeFactors := [2, 3, 11, 41] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 701, 217573] }, .lucas { root := 2, primeFactors := [2, 3, 18131] }, .lucas { root := 7, primeFactors := [2, 5, 7, 37] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 17, 414277] }, .lucas { root := 2, primeFactors := [2, 3, 19, 23, 79] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 4768501] }, .lucas { root := 7, primeFactors := [2, 3, 5, 11, 17] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 37, 67] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 27033733] }, .lucas { root := 2, primeFactors := [2, 3, 11, 19, 3593] }, .lucas { root := 3, primeFactors := [2, 449] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 59, 101, 727] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 2141593] }, .lucas { root := 5, primeFactors := [2, 3, 17, 29, 181] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 16946519] }, .lucas { root := 7, primeFactors := [2, 17, 19, 37, 709] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 458363] }, .lucas { root := 2, primeFactors := [2, 229181] }, .lucas { root := 2, primeFactors := [2, 5, 7, 1637] }, .lucas { root := 2, primeFactors := [2, 409] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 14525587] }, .lucas { root := 2, primeFactors := [2, 3, 806977] }, .lucas { root := 5, primeFactors := [2, 3, 467] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19, 290671] }, .lucas { root := 3, primeFactors := [2, 3, 5, 9689] }, .lucas { root := 3, primeFactors := [2, 7, 173] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 37, 806977] }, .lucas { root := 5, primeFactors := [2, 3, 467] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13, 1396691] }, .lucas { root := 6, primeFactors := [2, 5, 19, 7351] }, .lucas { root := 6, primeFactors := [2, 3, 5, 7] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 19, 806977] }, .lucas { root := 5, primeFactors := [2, 3, 467] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 113, 42299] }, .lucas { root := 2, primeFactors := [2, 21149] }, .lucas { root := 3, primeFactors := [2, 17, 311] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 3853727] }, .lucas { root := 5, primeFactors := [2, 1926863] }, .lucas { root := 5, primeFactors := [2, 7, 137633] }, .lucas { root := 5, primeFactors := [2, 11, 17, 23] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 2027, 4493] }, .lucas { root := 2, primeFactors := [2, 1013] }, .lucas { root := 2, primeFactors := [2, 1123] }, .lucas { root := 2, primeFactors := [2, 3, 11, 17] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 37, 293, 397] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 151, 179, 1451] }, .lucas { root := 2, primeFactors := [2, 5, 29] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 101, 491377] }, .lucas { root := 5, primeFactors := [2, 3, 29, 353] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 41, 149, 2741] }, .lucas { root := 2, primeFactors := [2, 5, 137] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 19, 62591] }, .lucas { root := 7, primeFactors := [2, 5, 11, 569] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 5276387] }, .lucas { root := 2, primeFactors := [2, 31, 85103] }, .lucas { root := 5, primeFactors := [2, 17, 2503] }, .lucas { root := 3, primeFactors := [2, 3, 139] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 59, 1764407] }, .lucas { root := 5, primeFactors := [2, 7, 193, 653] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 4298387] }, .lucas { root := 2, primeFactors := [2, 59, 73, 499] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 213041891] }, .lucas { root := 2, primeFactors := [2, 5, 61, 71, 4919] }, .lucas { root := 13, primeFactors := [2, 2459] }, .lucas { root := 2, primeFactors := [2, 1229] }, .lucas { root := 2, primeFactors := [2, 307] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 223, 322067] }, .lucas { root := 2, primeFactors := [2, 161033] }, .lucas { root := 3, primeFactors := [2, 20129] }, .lucas { root := 3, primeFactors := [2, 17, 37] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 19, 57917] }, .lucas { root := 2, primeFactors := [2, 14479] }, .lucas { root := 3, primeFactors := [2, 3, 19, 127] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 661, 33329] }, .lucas { root := 3, primeFactors := [2, 2083] }, .lucas { root := 2, primeFactors := [2, 3, 347] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 47, 67, 70729] }, .lucas { root := 22, primeFactors := [2, 3, 7, 421] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 383, 3919] }, .lucas { root := 3, primeFactors := [2, 3, 653] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 109, 1031] }, .lucas { root := 14, primeFactors := [2, 5, 103] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 31, 37, 200513] }, .lucas { root := 3, primeFactors := [2, 13, 241] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 17, 53, 3307] }, .lucas { root := 2, primeFactors := [2, 3, 19, 29] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 5591197] }, .lucas { root := 2, primeFactors := [2, 3, 13, 919] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 5272249] }, .lucas { root := 7, primeFactors := [2, 3, 219677] }, .lucas { root := 2, primeFactors := [2, 54919] }, .lucas { root := 3, primeFactors := [2, 3, 113] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 907849] }, .lucas { root := 7, primeFactors := [2, 3, 467] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 521, 1721] }, .lucas { root := 3, primeFactors := [2, 5, 43] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7, 463, 6287] }, .lucas { root := 7, primeFactors := [2, 7, 449] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 1763821] }, .lucas { root := 2, primeFactors := [2, 3, 5, 41, 239] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 664949] }, .lucas { root := 2, primeFactors := [2, 166237] }, .lucas { root := 2, primeFactors := [2, 3, 7, 1979] }, .lucas { root := 2, primeFactors := [2, 23, 43] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 13, 29, 109, 557] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 84732581] }, .lucas { root := 2, primeFactors := [2, 5, 251, 16879] }, .lucas { root := 3, primeFactors := [2, 3, 29, 97] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 37, 61, 67, 1697] }, .lucas { root := 3, primeFactors := [2, 53] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 103, 2514947] }, .lucas { root := 2, primeFactors := [2, 7, 17, 10567] }, .lucas { root := 6, primeFactors := [2, 3, 587] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 130730233] }, .lucas { root := 5, primeFactors := [2, 3, 647, 8419] }, .lucas { root := 3, primeFactors := [2, 3, 23, 61] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 1319407] }, .lucas { root := 3, primeFactors := [2, 3, 11, 19991] }, .lucas { root := 11, primeFactors := [2, 5, 1999] }, .lucas { root := 3, primeFactors := [2, 3, 37] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 3, 5, 13, 853, 1601] }, .lucas { root := 3, primeFactors := [2, 5] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 109, 352193] }, .lucas { root := 3, primeFactors := [2, 5503] }, .lucas { root := 3, primeFactors := [2, 3, 7, 131] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 89, 101, 7541] }, .lucas { root := 2, primeFactors := [2, 5, 13, 29] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 13026911] }, .lucas { root := 7, primeFactors := [2, 5, 13, 100207] }, .lucas { root := 3, primeFactors := [2, 3, 19, 293] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 349, 263597] }, .lucas { root := 2, primeFactors := [2, 65899] }, .lucas { root := 3, primeFactors := [2, 3, 7, 523] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 43, 83, 78007] }, .lucas { root := 3, primeFactors := [2, 3, 13001] }, .lucas { root := 3, primeFactors := [2, 5, 13] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 7, 13, 3086021] }, .lucas { root := 2, primeFactors := [2, 5, 7, 47, 67] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 5149979] }, .lucas { root := 2, primeFactors := [2, 47, 54787] }, .lucas { root := 2, primeFactors := [2, 3, 23, 397] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 71417441] }, .lucas { root := 3, primeFactors := [2, 5, 47, 9497] }, .lucas { root := 3, primeFactors := [2, 1187] }, .lucas { root := 2, primeFactors := [2, 593] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 1151, 10429] }, .lucas { root := 17, primeFactors := [2, 5, 23] }, .lucas { root := 7, primeFactors := [2, 3, 11, 79] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 131, 1108823] }, .lucas { root := 5, primeFactors := [2, 11, 13, 3877] }, .lucas { root := 2, primeFactors := [2, 3, 17, 19] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 389, 9413] }, .lucas { root := 3, primeFactors := [2, 13, 181] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 107, 2760313] }, .lucas { root := 10, primeFactors := [2, 3, 115013] }, .lucas { root := 2, primeFactors := [2, 28753] }, .lucas { root := 10, primeFactors := [2, 3, 599] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 17, 149, 311] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 13, 17, 3881] }, .lucas { root := 13, primeFactors := [2, 5, 97] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 17800957] }, .lucas { root := 2, primeFactors := [2, 3, 494471] }, .lucas { root := 41, primeFactors := [2, 5, 197, 251] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1201, 42331] }, .lucas { root := 11, primeFactors := [2, 3, 5] }, .lucas { root := 3, primeFactors := [2, 3, 5, 17, 83] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 43, primeFactors := [2, 3, 5, 1283, 1997] }, .lucas { root := 2, primeFactors := [2, 641] }, .lucas { root := 2, primeFactors := [2, 499] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 239, 257, 1009] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 1567, 9059] }, .lucas { root := 3, primeFactors := [2, 3, 29] }, .lucas { root := 2, primeFactors := [2, 7, 647] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 83, 1895909] }, .lucas { root := 2, primeFactors := [2, 7, 17, 569] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 569, 185789] }, .lucas { root := 2, primeFactors := [2, 46447] }, .lucas { root := 3, primeFactors := [2, 3, 7741] }, .lucas { root := 7, primeFactors := [2, 3, 5, 43] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 11, 242093] }, .lucas { root := 2, primeFactors := [2, 29, 2087] }, .lucas { root := 5, primeFactors := [2, 7, 149] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 19, 242093] }, .lucas { root := 2, primeFactors := [2, 29, 2087] }, .lucas { root := 5, primeFactors := [2, 7, 149] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1153, 281357] }, .lucas { root := 5, primeFactors := [2, 3] }, .lucas { root := 2, primeFactors := [2, 31, 2269] }, .lucas { root := 2, primeFactors := [2, 3, 7] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 7, 19, 41, 11987] }, .lucas { root := 2, primeFactors := [2, 13, 461] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 107, 109, 941] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 271, 27197] }, .lucas { root := 2, primeFactors := [2, 13, 523] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 1484837] }, .lucas { root := 2, primeFactors := [2, 229, 1621] }, .lucas { root := 2, primeFactors := [2, 3, 5] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 30591751] }, .lucas { root := 3, primeFactors := [2, 3, 5, 7, 5827] }, .lucas { root := 2, primeFactors := [2, 3, 971] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 3701, 15263] }, .lucas { root := 2, primeFactors := [2, 5, 37] }, .lucas { root := 5, primeFactors := [2, 13, 587] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 17, 202823] }, .lucas { root := 5, primeFactors := [2, 101411] }, .lucas { root := 2, primeFactors := [2, 5, 10141] }, .lucas { root := 2, primeFactors := [2, 3, 5, 13] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 131, 263, 1663] }, .lucas { root := 3, primeFactors := [2, 3, 277] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 11, 733, 1789] }, .lucas { root := 6, primeFactors := [2, 3, 149] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 21788369] }, .lucas { root := 3, primeFactors := [2, 7, 227, 857] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 351034829] }, .lucas { root := 2, primeFactors := [2, 87758707] }, .lucas { root := 2, primeFactors := [2, 3, 7, 31, 9629] }, .lucas { root := 2, primeFactors := [2, 29, 83] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7, 631171] }, .lucas { root := 3, primeFactors := [2, 3, 5, 7013] }, .lucas { root := 2, primeFactors := [2, 1753] }, .lucas { root := 7, primeFactors := [2, 3, 73] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 177938347] }, .lucas { root := 2, primeFactors := [2, 3, 29656391] }, .lucas { root := 14, primeFactors := [2, 5, 137, 21647] }, .lucas { root := 5, primeFactors := [2, 79, 137] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 43, 2777501] }, .lucas { root := 2, primeFactors := [2, 5, 11, 101] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 7072913] }, .lucas { root := 3, primeFactors := [2, 7, 11, 5741] }, .lucas { root := 2, primeFactors := [2, 5, 7, 41] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 17, 21361147] }, .lucas { root := 2, primeFactors := [2, 3, 17, 97, 127] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 61, 332933] }, .lucas { root := 2, primeFactors := [2, 83233] }, .lucas { root := 7, primeFactors := [2, 3, 17] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 37, primeFactors := [2, 3, 79, 194083] }, .lucas { root := 7, primeFactors := [2, 3, 7, 4621] }, .lucas { root := 2, primeFactors := [2, 3, 5, 7, 11] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 7, 4409551] }, .lucas { root := 12, primeFactors := [2, 3, 5, 41, 239] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 37, 227, 44389] }, .lucas { root := 2, primeFactors := [2, 3, 137] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 47, 443551] }, .lucas { root := 11, primeFactors := [2, 3, 5, 2957] }, .lucas { root := 2, primeFactors := [2, 739] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 157, 240551] }, .lucas { root := 19, primeFactors := [2, 5, 17, 283] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 380086001] }, .lucas { root := 6, primeFactors := [2, 5, 7, 17, 1597] }, .lucas { root := 11, primeFactors := [2, 3, 7, 19] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 9562673] }, .lucas { root := 3, primeFactors := [2, 7, 85381] }, .lucas { root := 6, primeFactors := [2, 3, 5, 1423] }, .lucas { root := 3, primeFactors := [2, 3, 79] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 23, 191, 87623] }, .lucas { root := 5, primeFactors := [2, 193, 227] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 223, 173699] }, .lucas { root := 2, primeFactors := [2, 7, 19, 653] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 11, 11811203] }, .lucas { root := 2, primeFactors := [2, 13, 454277] }, .lucas { root := 2, primeFactors := [2, 337] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 14525579] }, .lucas { root := 2, primeFactors := [2, 29, 250441] }, .lucas { root := 19, primeFactors := [2, 3, 5, 2087] }, .lucas { root := 5, primeFactors := [2, 7, 149] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2161, 91303] }, .lucas { root := 23, primeFactors := [2, 3, 5] }, .lucas { root := 3, primeFactors := [2, 3, 15217] }, .lucas { root := 10, primeFactors := [2, 3, 317] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 132344141] }, .lucas { root := 2, primeFactors := [2, 5, 491, 13477] }, .lucas { root := 2, primeFactors := [2, 3, 1123] }, .lucas { root := 2, primeFactors := [2, 3, 11, 17] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 199726669] }, .lucas { root := 2, primeFactors := [2, 3, 233, 7937] }, .lucas { root := 3, primeFactors := [2, 31] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 1913687] }, .lucas { root := 5, primeFactors := [2, 956843] }, .lucas { root := 2, primeFactors := [2, 478421] }, .lucas { root := 2, primeFactors := [2, 5, 19, 1259] }, .lucas { root := 2, primeFactors := [2, 17, 37] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 31099631] }, .lucas { root := 29, primeFactors := [2, 5, 17, 61, 2999] }, .lucas { root := 17, primeFactors := [2, 1499] }, .lucas { root := 2, primeFactors := [2, 7, 107] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 827, 491797] }, .lucas { root := 5, primeFactors := [2, 3, 19, 719] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 2411, 5303] }, .lucas { root := 6, primeFactors := [2, 5, 241] }, .lucas { root := 5, primeFactors := [2, 11, 241] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 83, 397, 1249] }, .lucas { root := 7, primeFactors := [2, 3, 13] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 37, 860663] }, .lucas { root := 5, primeFactors := [2, 11, 19, 29, 71] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 8007689] }, .lucas { root := 3, primeFactors := [2, 13, 37, 2081] }, .lucas { root := 3, primeFactors := [2, 5, 13] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 29, primeFactors := [2, 3, 83, 89, 18899] }, .lucas { root := 2, primeFactors := [2, 11, 859] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 3329, 42179] }, .lucas { root := 3, primeFactors := [2, 13] }, .lucas { root := 2, primeFactors := [2, 21089] }, .lucas { root := 3, primeFactors := [2, 659] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 1237, 28541] }, .lucas { root := 2, primeFactors := [2, 3, 103] }, .lucas { root := 2, primeFactors := [2, 5, 1427] }, .lucas { root := 2, primeFactors := [2, 23, 31] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 2434763] }, .lucas { root := 2, primeFactors := [2, 11, 10061] }, .lucas { root := 3, primeFactors := [2, 5, 503] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 19, 71, 2521] }, .lucas { root := 17, primeFactors := [2, 3, 5, 7] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 43, 125269] }, .lucas { root := 2, primeFactors := [2, 3, 11, 13, 73] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 53, 67, 24407] }, .lucas { root := 5, primeFactors := [2, 12203] }, .lucas { root := 2, primeFactors := [2, 6101] }, .lucas { root := 2, primeFactors := [2, 5, 61] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 72627869] }, .lucas { root := 2, primeFactors := [2, 18156967] }, .lucas { root := 3, primeFactors := [2, 3, 641, 4721] }, .lucas { root := 6, primeFactors := [2, 5, 59] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 12171893] }, .lucas { root := 2, primeFactors := [2, 107, 28439] }, .lucas { root := 11, primeFactors := [2, 59, 241] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 31, 394811] }, .lucas { root := 2, primeFactors := [2, 5, 13, 3037] }, .lucas { root := 2, primeFactors := [2, 3, 11, 23] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 6329] }, .lucas { root := 3, primeFactors := [2, 7, 113] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 31, 957959] }, .lucas { root := 7, primeFactors := [2, 461, 1039] }, .lucas { root := 3, primeFactors := [2, 3, 173] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 2111, 212161] }, .lucas { root := 7, primeFactors := [2, 5, 211] }, .lucas { root := 7, primeFactors := [2, 3, 5, 13, 17] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 5, 93811] }, .lucas { root := 2, primeFactors := [2, 3, 5, 53, 59] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 73, 31321] }, .lucas { root := 7, primeFactors := [2, 3, 5, 29] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 29, 1743811] }, .lucas { root := 3, primeFactors := [2, 3, 5, 37, 1571] }, .lucas { root := 2, primeFactors := [2, 5, 157] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 2118313] }, .lucas { root := 10, primeFactors := [2, 3, 7, 467] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 47, 31069] }, .lucas { root := 2, primeFactors := [2, 3, 863] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 37, 739, 1879] }, .lucas { root := 6, primeFactors := [2, 3, 313] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 38734867] }, .lucas { root := 3, primeFactors := [2, 3, 131, 16427] }, .lucas { root := 2, primeFactors := [2, 43, 191] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 29, 1033, 1733] }, .lucas { root := 5, primeFactors := [2, 3, 43] }, .lucas { root := 2, primeFactors := [2, 433] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 19, 2083, 11867] }, .lucas { root := 2, primeFactors := [2, 3, 347] }, .lucas { root := 2, primeFactors := [2, 17, 349] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 443, 532823] }, .lucas { root := 5, primeFactors := [2, 266411] }, .lucas { root := 10, primeFactors := [2, 5, 26641] }, .lucas { root := 7, primeFactors := [2, 3, 5, 37] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 4745021] }, .lucas { root := 2, primeFactors := [2, 5, 7, 33893] }, .lucas { root := 2, primeFactors := [2, 37, 229] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 13, 36686387] }, .lucas { root := 2, primeFactors := [2, 11, 67, 24889] }, .lucas { root := 11, primeFactors := [2, 3, 17, 61] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 13, 41, 32119] }, .lucas { root := 3, primeFactors := [2, 3, 53, 101] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 48176489] }, .lucas { root := 3, primeFactors := [2, 6022061] }, .lucas { root := 2, primeFactors := [2, 5, 11, 31, 883] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 67, 3613327] }, .lucas { root := 3, primeFactors := [2, 3, 602221] }, .lucas { root := 6, primeFactors := [2, 3, 5, 10037] }, .lucas { root := 2, primeFactors := [2, 13, 193] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 13, 173293] }, .lucas { root := 14, primeFactors := [2, 3, 7, 2063] }, .lucas { root := 5, primeFactors := [2, 1031] }, .lucas { root := 14, primeFactors := [2, 5, 103] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 197, 24337] }, .lucas { root := 5, primeFactors := [2, 3, 13] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 37, 126499] }, .lucas { root := 7, primeFactors := [2, 3, 29, 727] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 164623183] }, .lucas { root := 3, primeFactors := [2, 3, 19, 1444063] }, .lucas { root := 3, primeFactors := [2, 3, 240677] }, .lucas { root := 2, primeFactors := [2, 60169] }, .lucas { root := 11, primeFactors := [2, 3, 23, 109] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 165430157] }, .lucas { root := 2, primeFactors := [2, 263, 157253] }, .lucas { root := 2, primeFactors := [2, 39313] }, .lucas { root := 10, primeFactors := [2, 3, 7, 13] }]), by decide⟩
  refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
  · refine ⟨by primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 1667, 27197] }, .lucas { root := 2, primeFactors := [2, 7, 17] }, .lucas { root := 2, primeFactors := [2, 13, 523] }]), by decide⟩
  intro p hp
  simp at hp

lemma memSmin : 999983 ∈ Slist := by decide

lemma memSmax : 5818457 ∈ Slist := by decide

lemma memA3 : 3 ∈ Alist := by decide

lemma memAmax : 997422779 ∈ Alist := by decide

end Conjectures.Cuts.Task20b5659b31c04bbd09e1afb6_aux
open Conjectures.Cuts.Task20b5659b31c04bbd09e1afb6_aux

theorem Conjectures.Cuts.Task20b5659b31c04bbd09e1afb6 :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (1000000 : ℕ) ≤ x2 → x2 ≤ (10 : ℕ) ^ (9 : ℕ) → (1 : ℕ) + ⌊x1 * Real.log ↑x2 ^ (2 : ℕ)⌋₊ ≤ {x5 ∈ Finset.Ioc x2 ⌊↑x2 + (123 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ | (0 : ℕ) < {x6 ∈ Finset.range (x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Odd x6 ∧ Nat.Prime (x5 - x6) ∧ Odd (x5 - x6)}.card}.card := by
  refine ⟨1 / 1000, by norm_num, ?_⟩
  intro x2 hx2lo hx2hi
  have hloglb : (13.8155 : ℝ) ≤ Real.log (x2 : ℝ) := by
    have h1 : ((10 : ℝ) ^ 6) ≤ (x2 : ℝ) := by exact_mod_cast hx2lo
    have h2 : Real.log ((10 : ℝ) ^ 6) ≤ Real.log (x2 : ℝ) := Real.log_le_log (by positivity) h1
    have h3 : Real.log ((10 : ℝ) ^ 6) = 6 * Real.log (10 : ℝ) := by
      rw [Real.log_pow]; norm_num
    have h4 : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := Real.log_ten_eq
    have h5 := Real.log_two_gt_d9
    have h6 := Real.log_five_gt_d9
    linarith
  have hL : (23400 : ℝ) ≤ 123 * Real.log (x2 : ℝ) ^ (2 : ℕ) := by
    have hsq : (13.8155 : ℝ) ^ (2 : ℕ) ≤ Real.log (x2 : ℝ) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hloglb 2
    nlinarith
  have hfl : ⌊(1 / 1000 : ℝ) * Real.log (x2 : ℝ) ^ (2 : ℕ)⌋₊ = 0 := by
    refine Nat.floor_eq_zero.mpr ?_
    have hub : Real.log (x2 : ℝ) ≤ (20.7945 : ℝ) := by
      have h1 : (x2 : ℝ) ≤ (2 : ℝ) ^ 30 := by
        have hA : (x2 : ℝ) ≤ ((10 : ℕ) ^ (9 : ℕ) : ℝ) := by exact_mod_cast hx2hi
        have hB : ((10 : ℕ) ^ (9 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 30 := by norm_num
        linarith
      have h2 := Real.log_le_log (by positivity) h1
      have h3 : Real.log ((2 : ℝ) ^ 30) = 30 * Real.log 2 := by rw [Real.log_pow]; norm_num
      have h4 := Real.log_two_lt_d9
      linarith
    have hlogpos : 0 ≤ Real.log (x2 : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x2))
    have hsq : Real.log (x2 : ℝ) ^ (2 : ℕ) ≤ (20.7945 : ℝ) ^ (2 : ℕ) :=
      pow_le_pow_left₀ hlogpos hub 2
    nlinarith
  rw [hfl, Nat.add_zero]
  -- the two nets produce a Goldbach number in the window
  obtain ⟨a, haA, ha1, ha2⟩ :=
    cover 4841874 (x2 + 23400 - 999983) Alist chainA ⟨3, memA3, by omega⟩ ⟨997422779, memAmax, by omega⟩
  obtain ⟨s, hsS, hs1, hs2⟩ :=
    cover 23400 (x2 + 23400 - a) Slist chainS ⟨999983, memSmin, by omega⟩ ⟨5818457, memSmax, by omega⟩
  have ha1' : 1 ≤ a := (primeA a haA).1.pos
  have hs1' : 1 ≤ s := (primeS s hsS).1.pos
  have hn1 : x2 < s + a := by omega
  have hn2 : s + a ≤ x2 + 23400 := by omega
  have hnle : s + a ≤ ⌊(x2 : ℝ) + 123 * Real.log (x2 : ℝ) ^ (2 : ℕ)⌋₊ := by
    refine Nat.le_floor ?_
    have hcast : ((s + a : ℕ) : ℝ) ≤ (x2 : ℝ) + 23400 := by exact_mod_cast hn2
    linarith
  have hmem : s + a ∈ Finset.Ioc x2 ⌊(x2 : ℝ) + 123 * Real.log (x2 : ℝ) ^ (2 : ℕ)⌋₊ :=
    Finset.mem_Ioc.mpr ⟨hn1, hnle⟩
  have hrep : (0 : ℕ) < {x6 ∈ Finset.range (s + a + (1 : ℕ)) | Nat.Prime x6 ∧ Odd x6 ∧
      Nat.Prime (s + a - x6) ∧ Odd (s + a - x6)}.card := by
    have hsub : s + a - s = a := by omega
    refine Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      (primeS s hsS).1, (primeS s hsS).1.odd_of_ne_two (primeS s hsS).2, ?_, ?_⟩⟩
    · rw [hsub]; exact (primeA a haA).1
    · rw [hsub]; exact (primeA a haA).1.odd_of_ne_two (primeA a haA).2
  have hout : s + a ∈ {x5 ∈ Finset.Ioc x2 ⌊(x2 : ℝ) + 123 * Real.log (x2 : ℝ) ^ (2 : ℕ)⌋₊ |
      (0 : ℕ) < {x6 ∈ Finset.range (x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Odd x6 ∧
        Nat.Prime (x5 - x6) ∧ Odd (x5 - x6)}.card} :=
    Finset.mem_filter.mpr ⟨hmem, hrep⟩
  have hcard : 0 < {x5 ∈ Finset.Ioc x2 ⌊(x2 : ℝ) + 123 * Real.log (x2 : ℝ) ^ (2 : ℕ)⌋₊ |
      (0 : ℕ) < {x6 ∈ Finset.range (x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Odd x6 ∧
        Nat.Prime (x5 - x6) ∧ Odd (x5 - x6)}.card}.card := Finset.card_pos.mpr ⟨s + a, hout⟩
  omega
