import GBLinnikSelbergCellData
import GBLinnikMajorAnalyticCompactRowsQ
import GBLinnikMajorAnalyticCompactRemainingNumeric
import GBLinnikTableWitness

open Finset
namespace GBLinnikEnergyRowData
open GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikMajorAnalyticCompactRowScale

def smallEuler (ps : List ℕ) : ℚ := (ps.map fun p => 1+1/((p:ℚ)-2)).prod

def rawSU (s : ℕ) (ps : List ℕ) : ℚ :=
  (1321/2000:ℚ)*smallEuler ps*(1+1/2047:ℚ)^(s/11)
def SUint : Array ℕ := #[
  660500000,
  1321000000,
  792600000,
  1761333334,
  683275863,
  1585200000,
  665784000,
  1878755556,
  803763381,
  1518390805,
  700247775,
  2306871857,
  660822668,
  1364711632,
  825837169,
  1887044633,
  660822668,
  1702918662,
  660822668,
  2077446248,
  801717162,
  1403237252,
  675837615,
  2472166089,
  685466237,
  1322290985,
  804548881,
  1904938900,
  664610689,
  1841671057,
  661145493,
  1887966492,
  841118534,
  1322936950,
  699748360,
  2574067053,
  664461545,
  1322936950,
  804070770,
  2218108257,
  661468475,
  1644147698,
  663010360,
  1877552768,
  840030019,
  1352996192,
  661791616,
  2514178045,
  667085949,
  1530870432,
  802012810,
  1812114175,
  661791616,
  1705415610,
  726636535,
  2034914203,
  794537897,
  1354524249,
  662114914,
  2800267036,
  662114914,
  1324229828,
  814598801,
  1893693667,
  684946463,
  1713134136,
  662438370,
  1781458803,
  812591068,
  1600976533,
  662438370,
  2767608946,
  663954248,
  1331621445,
  829699338,
  1778183795,
  707921215,
  1611286279,
  662761985,
  2231161267,
  806515992,
  1341888462,
  666778724,
  2509054589,
  685615846,
  1328613768,
  799482784,
  2012356221,
  663085757,
  1986425841,
  669125746,
  1816987037,
  795702908,
  1330890985,
  689580152,
  2532283526,
  663085757,
  1369385297,
  859810951,
  2119814749,
  663409687,
  1613219399,
  663409687,
  1937647755,
  850345180,
  1339455749,
  663409687,
  2581621170,
  663409687,
  1621072830,
  800084516,
  2047889108,
  663733776,
  1595760642,
  701879396,
  1810448057,
  819063226,
  1327467552,
  671866615,
  3006782824,
  704646742,
  1328116046,
  796869628,
  1770821395,
  688485907,
  1772292654,
  664058023,
  1899251092,
  798727133,
  1538404045,
  666602307,
  2505471197,
  669697488,
  1328764857,
  846453621,
  1905799308,
  664382429,
  1641849015,
]

def SU (s : ℕ) : ℚ := (SUint[s-1]!:ℚ)/10^9
def TU (s : ℕ) : ℚ := lagCapRat 500 s

def lagGood (i : LagItem) : Prop :=
  0≤SU i.1 ∧ 0≤TU i.1 ∧ rawSU i.1 i.2.1≤SU i.1 ∧ SU i.1+TU i.1≤4
instance (i : LagItem) : Decidable (lagGood i) := by unfold lagGood; infer_instance
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lag_checked (i : LagItem) (hi : i∈lagItems) : lagGood i := by
  have h : ∀ i∈lagItems, lagGood i := by decide +kernel
  exact h i hi

def diag (lo hi q : ℕ) : ℚ :=
  let u := (ButheGridLog.logUpper hi 1:ℚ)/10^10
  let v := (ButheGridLog.logLower (q+1) 1:ℚ)/10^10
  (u-v)/2+12*u/(lo.sqrt:ℚ)

def radiusTerm (K lo : ℕ) : ℚ := (640/9:ℚ)*((2:ℚ)^K/(lo:ℚ))^2/(K-2:ℕ)

def wInt (K i : ℕ) : ℕ :=
  if i=0 ∨ i+1=K then 1 else if i=1 ∨ i+2=K then 2 else 3

def dwInt (K : ℕ) : ℕ := 9*(K-2)^2

/-- Closed Fejer coefficients for K≥5 and 0<s<K. -/
def cwInt (K s : ℕ) : ℕ :=
  if s=1 then 2*(9*(K-1)-20) else
    if s+4≤K then 2*(9*(K-s)-18) else
      if s+3=K then 20 else if s+2=K then 8 else 2

def cwZeroInt (K : ℕ) : ℕ := 9*K-26

def lowerQ (L : ℕ) (r : Row) : ℕ := if L<96 then r.Q else r.lo.sqrt.sqrt

def energy (L lo hi q : ℕ) (c : ℚ) : ℚ :=
  diag lo hi q*(cwZeroInt L:ℚ)/dwInt L + radiusTerm L lo +
    ((∑ s ∈ Ico 1 L, (cwInt L s:ℚ)*((c-1)*SU s+TU s)) / dwInt L)

def rows : List ((ℕ × Row) × GBLinnikSelbergCellData.Cell × GBLinnikTableArithmetic.Record) :=
  GBLinnikMajorAnalyticCompactRowScale.rows.zip (GBLinnikSelbergCellData.cells.zip manuscriptTable)

abbrev RowItem := (ℕ × Row) × GBLinnikSelbergCellData.Cell × GBLinnikTableArithmetic.Record

def rowGood (x : RowItem) : Prop :=
  let L := x.1.1; let r := x.1.2; let c := x.2.1; let b := x.2.2
  70≤L ∧ L≤139 ∧ 500≤lowerQ L r ∧ c.slab=L ∧ c.lo=r.lo ∧ c.hi=r.hi ∧
  b.cell.L=L ∧ b.cell.lo=r.lo ∧ b.cell.hi=r.hi ∧
  1≤c.cap ∧ 0≤diag r.lo r.hi (lowerQ L r) ∧
  energy L r.lo r.hi (lowerQ L r) c.cap+14/100 ≤ b.energy

instance (x : RowItem) : Decidable (rowGood x) := by unfold rowGood; infer_instance
