import MatrixInequalities.Q4SchurEngine

/-!
# Exact All-`n` Sextic Jordan-Split `c₃* = (73 - 13√13)/54` Closure & `23/48` Dual Wall 

Certifies the exact Jordan-split sextic NC-SOS constant and unsplit dual ceiling:
1. `sextic_jordan_exact_c3star_inequality`: Exact all-`n` closure of the `0.968%` gap
   `23/48 → c₃* = (73 - 13√13)/54` via `5` rank-revealing `ℚ(t)` (`3 t⁴ + t² - 1 = 0`)
   Jordan-split Gram blocks (`17` squares total, denominators `≤ 2880`).
2. `sextic_unsplit_23_48_dual_ceiling`: Exact rational dual pseudo-moment
   `y* = (1, 5/12, 0, 0, 5/24, 0, 25/144, 5/24)` proving `23/48` is the exact ceiling of
   the unsplit degree-6 NC-SOS cone (`coneA`).
-/

open scoped Matrix BigOperators ComplexOrder

universe u

namespace MatrixInequalities
namespace SexticC3CertData

def tLo : ℤ := 6589829632931832
def tHi : ℤ := 6589829632931833
def tD : ℤ := 10000000000000000
def x3_3 : List (ℤ × List Sym3) := [(1, [.A, .A, .A]), (-1, [.A, .M, .M]), (-1, [.A, .P, .P]), (-1, [.M, .A, .M]), (1, [.M, .A, .P]), (-1, [.M, .M, .A]), (1, [.P, .A, .M]), (-1, [.P, .A, .P]), (-1, [.P, .P, .A])]
def y3_3 : List (ℤ × List Sym3) := [(-1, [.A, .A, .M]), (1, [.A, .A, .P]), (-1, [.A, .M, .A]), (1, [.A, .P, .A]), (-1, [.M, .A, .A]), (1, [.M, .M, .M]), (1, [.P, .A, .A]), (-1, [.P, .P, .P])]

def blk0_B : List (List (ℤ × List Sym3)) := [[(1, [.M, .A, .M]), (1, [.P, .A, .P])], [(1, [.A, .M, .M]), (1, [.A, .P, .P]), (1, [.M, .M, .A]), (1, [.P, .P, .A])], [(1, [.M, .A, .P]), (1, [.P, .A, .M])], [(1, [.A, .M, .A]), (1, [.A, .P, .A])], [(1, [.A, .A, .A])], [(1, [.A, .A, .M]), (1, [.A, .A, .P]), (1, [.M, .A, .A]), (1, [.P, .A, .A])], [(1, [.M, .M, .M]), (1, [.P, .P, .P])]]
def blk0_X : List (List Q4Int) := [
  [⟨6192, 864, -2304, -5184⟩, ⟨-6327, 7200, -5472, 8532⟩, ⟨5364, 864, -6912, -5184⟩, ⟨4410, -8604, 4680, -8640⟩, ⟨13248, -18054, 9234, -13680⟩, ⟨4842, -3294, -1152, -6624⟩, ⟨0, -2718, 0, -1242⟩],
  [⟨-6327, 7200, -5472, 8532⟩, ⟨2700, -432, 1152, 2592⟩, ⟨-5913, 3168, -3168, 8532⟩, ⟨1080, 0, 0, 0⟩, ⟨-4128, 3888, -1947, 1116⟩, ⟨-4770, 3294, 576, 6624⟩, ⟨-2016, 1359, 0, 621⟩],
  [⟨5364, 864, -6912, -5184⟩, ⟨-5913, 3168, -3168, 8532⟩, ⟨4536, 864, -2304, -5184⟩, ⟨-6966, 8604, -4680, 8640⟩, ⟨4416, -4950, -510, 2448⟩, ⟨3978, -2610, -504, -6624⟩, ⟨0, 1890, 0, -1242⟩],
  [⟨4410, -8604, 4680, -8640⟩, ⟨1080, 0, 0, 0⟩, ⟨-6966, 8604, -4680, 8640⟩, ⟨-7200, 2736, 13032, 3168⟩, ⟨-1368, 13152, -7308, -17958⟩, ⟨-4416, 5373, -399, 2808⟩, ⟨8604, -10368, 8640, -17064⟩],
  [⟨13248, -18054, 9234, -13680⟩, ⟨-4128, 3888, -1947, 1116⟩, ⟨4416, -4950, -510, 2448⟩, ⟨-1368, 13152, -7308, -17958⟩, ⟨-320, 0, 4160, 0⟩, ⟨-96, -6576, 3021, 11661⟩, ⟨6552, -9288, 8064, -13248⟩],
  [⟨4842, -3294, -1152, -6624⟩, ⟨-4770, 3294, 576, 6624⟩, ⟨3978, -2610, -504, -6624⟩, ⟨-4416, 5373, -399, 2808⟩, ⟨-96, -6576, 3021, 11661⟩, ⟨4392, -1368, -6516, -1584⟩, ⟨342, -108, 0, -1296⟩],
  [⟨0, -2718, 0, -1242⟩, ⟨-2016, 1359, 0, 621⟩, ⟨0, 1890, 0, -1242⟩, ⟨8604, -10368, 8640, -17064⟩, ⟨6552, -9288, 8064, -13248⟩, ⟨342, -108, 0, -1296⟩, ⟨2304, 0, 0, 0⟩]
]
def blk0_gs : List ℤ := [27, 432, 1296, 3, 1]
def blk1_B : List (List (ℤ × List Sym3)) := [[(1, [.A, .M, .M]), (1, [.A, .P, .P]), (-1, [.M, .M, .A]), (-1, [.P, .P, .A])], [(1, [.A, .A, .M]), (1, [.A, .A, .P]), (-1, [.M, .A, .A]), (-1, [.P, .A, .A])]]
def blk1_X : List (List Q4Int) := [
  [⟨19, 0, 0, 0⟩, ⟨-13, 0, 0, 0⟩],
  [⟨-13, 0, 0, 0⟩, ⟨11, 0, 0, 0⟩]
]
def blk1_gs : List ℤ := [360, 1]
def blk2_B : List (List (ℤ × List Sym3)) := [[(1, [.A, .M, .A]), (-1, [.A, .P, .A])], [(1, [.A, .M, .M]), (-1, [.A, .P, .P]), (1, [.M, .M, .A]), (-1, [.P, .P, .A])], [(1, [.M, .M, .M]), (-1, [.P, .P, .P])], [(1, [.M, .A, .M]), (-1, [.P, .A, .P])], [(1, [.A, .A, .M]), (-1, [.A, .A, .P]), (1, [.M, .A, .A]), (-1, [.P, .A, .A])]]
def blk2_X : List (List Q4Int) := [
  [⟨1376, 0, 178, 216⟩, ⟨-36, 0, 0, 0⟩, ⟨531, -672, 384, 0⟩, ⟨-408, 0, 0, 0⟩, ⟨-128, 240, -403, 672⟩],
  [⟨-36, 0, 0, 0⟩, ⟨60, 0, 0, 0⟩, ⟨-12, 0, 0, 0⟩, ⟨12, 0, 0, 0⟩, ⟨0, -66, 12, 0⟩],
  [⟨531, -672, 384, 0⟩, ⟨-12, 0, 0, 0⟩, ⟨96, 0, 0, 0⟩, ⟨-84, 0, 0, 0⟩, ⟨0, 54, -96, 0⟩],
  [⟨-408, 0, 0, 0⟩, ⟨12, 0, 0, 0⟩, ⟨-84, 0, 0, 0⟩, ⟨156, 0, 0, 0⟩, ⟨0, -90, 84, 0⟩],
  [⟨-128, 240, -403, 672⟩, ⟨0, -66, 12, 0⟩, ⟨0, 54, -96, 0⟩, ⟨0, -90, 84, 0⟩, ⟨32, 0, 79, -108⟩]
]
def blk2_gs : List ℤ := [9, 24, 5184, 1]
def blk3_B : List (List (ℤ × List Sym3)) := [[(1, [.A, .M, .M]), (-1, [.A, .P, .P]), (-1, [.M, .M, .A]), (1, [.P, .P, .A])], [(1, [.M, .A, .P]), (-1, [.P, .A, .M])], [(1, [.A, .A, .M]), (-1, [.A, .A, .P]), (-1, [.M, .A, .A]), (1, [.P, .A, .A])]]
def blk3_X : List (List Q4Int) := [
  [⟨13, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, -13, 0, 0⟩],
  [⟨0, 0, 0, 0⟩, ⟨4, 0, 0, 0⟩, ⟨0, 2, 0, 0⟩],
  [⟨0, -13, 0, 0⟩, ⟨0, 2, 0, 0⟩, ⟨0, 0, 14, 0⟩]
]
def blk3_gs : List ℤ := [117, 1]
def blk4_B : List (List (ℤ × List Sym3)) := [[(1, [.M, .A])], [(1, [.A, .P])], [(1, [.P, .A])], [(1, [.P, .P])], [(1, [.A, .A])]]
def blk4_Bm : List (List (ℤ × List Sym3)) := [[(1, [.P, .A])], [(1, [.A, .M])], [(1, [.M, .A])], [(1, [.M, .M])], [(1, [.A, .A])]]
def blk4_X : List (List Q4Int) := [
  [⟨753, 1434, -780, 1440⟩, ⟨-240, 0, 0, 0⟩, ⟨213, -1434, 780, -1440⟩, ⟨294, 0, 0, 0⟩, ⟨0, -243, -294, 0⟩],
  [⟨-240, 0, 0, 0⟩, ⟨810, 0, 0, 0⟩, ⟨-312, 0, 0, 0⟩, ⟨-744, 0, 0, 0⟩, ⟨0, -534, 744, 0⟩],
  [⟨213, -1434, 780, -1440⟩, ⟨-312, 0, 0, 0⟩, ⟨-327, 1434, -780, 1440⟩, ⟨300, 0, 0, 0⟩, ⟨0, 369, -300, 0⟩],
  [⟨294, 0, 0, 0⟩, ⟨-744, 0, 0, 0⟩, ⟨300, 0, 0, 0⟩, ⟨780, 0, 0, 0⟩, ⟨0, 447, -780, 0⟩],
  [⟨0, -243, -294, 0⟩, ⟨0, -534, 744, 0⟩, ⟨0, 369, -300, 0⟩, ⟨0, 447, -780, 0⟩, ⟨260, 0, 211, -894⟩]
]
def blk4_gs : List ℤ := [9, 54, 1620, 1]

def r3Residual : List (List Sym3 × Q4Int) :=
  let a0 := addPolyPairQ4 (Q4Int.ofInt 2880) none x3_3 x3_3 []
  let a1 := addPolyPairQ4 (Q4Int.ofInt 2880) none y3_3 y3_3 a0
  let a2 := assocAddQ4 [.A, .A, .A, .A, .A, .A] ⟨-3200, 0, 4160, 0⟩ a1
  let a3 := addGramBlockQ4 (-1) none blk0_X blk0_B a2
  let a4 := addGramBlockQ4 (-72) none blk1_X blk1_B a3
  let a5 := addGramBlockQ4 (-6) none blk2_X blk2_B a4
  let a6 := addGramBlockQ4 (-72) none blk3_X blk3_B a5
  let a7 := addGramBlockQ4 (-12) (some .P) blk4_X blk4_B a6
  let a8 := addGramBlockQ4 (-12) (some .M) blk4_X blk4_Bm a7
  a8

set_option maxRecDepth 16384 in
lemma r3Residual_zero : r3Residual.all (fun kv => kv.2.isZero) = true := by decide
lemma blk0_gs_pos : blk0_gs.all (fun g => decide (0 < g)) = true := by decide
def blk0_M1 : List (List Q4Int) := [
  [⟨-21352491, 39303360, -36180864, 54553608⟩, ⟨-1960812, -3174336, -6883200, 13417488⟩, ⟨26713602, -38108556, 30741048, -49865976⟩, ⟨47350776, -79270614, 71634786, -99495144⟩, ⟨5857722, -18105606, 17081640, -6470712⟩, ⟨-1587168, -4422006, 6708744, -2941218⟩],
  [⟨-1960812, -3174336, -6883200, 13417488⟩, ⟨-4947120, -5308416, 21196800, 7962624⟩, ⟨-22405752, 26410320, -7371360, 27267840⟩, ⟨-10253568, 13999752, -266136, 9693504⟩, ⟨-1596600, -3510936, 10467072, -1968768⟩, ⟨-2654208, 8124840, 3981312, -7420680⟩],
  [⟨26713602, -38108556, 30741048, -49865976⟩, ⟨-22405752, 26410320, -7371360, 27267840⟩, ⟨-41531724, 29537424, 4849200, 72210240⟩, ⟨-64008720, 116071284, -57343428, 41219448⟩, ⟨-25192428, 30396636, -10208280, 32852592⟩, ⟨13205160, -14888556, 13633920, -33608628⟩],
  [⟨47350776, -79270614, 71634786, -99495144⟩, ⟨-10253568, 13999752, -266136, 9693504⟩, ⟨-64008720, 116071284, -57343428, 41219448⟩, ⟨-117655652, 185035968, -143673256, 208038024⟩, ⟨-28964160, 30404820, -34626024, 84372036⟩, ⟨6999876, -5259852, 4846752, -15380352⟩],
  [⟨5857722, -18105606, 17081640, -6470712⟩, ⟨-1596600, -3510936, 10467072, -1968768⟩, ⟨-25192428, 30396636, -10208280, 32852592⟩, ⟨-28964160, 30404820, -34626024, 84372036⟩, ⟨-121164, 11537352, -19705836, 4704768⟩, ⟨-1755468, 4435236, -984384, -2394900⟩],
  [⟨-1587168, -4422006, 6708744, -2941218⟩, ⟨-2654208, 8124840, 3981312, -7420680⟩, ⟨13205160, -14888556, 13633920, -33608628⟩, ⟨6999876, -5259852, 4846752, -15380352⟩, ⟨-1755468, 4435236, -984384, -2394900⟩, ⟨4062420, 663552, -3710340, -3981312⟩]
]
def blk0_M2 : List (List Q4Int) := [
  [⟨-3369239058960, 5363614942560, -3562973624448, 5066458270848⟩, ⟨29287105369596, -44776618683336, 41107293883584, -61582239436896⟩, ⟨18814606964160, -28697306523876, 24408460712568, -36699607036944⟩, ⟨-1139309134668, 2461395032784, -4041241182792, 4350696084432⟩, ⟨2681807471280, -3466106341704, 2533229135424, -5053858588440⟩],
  [⟨29287105369596, -44776618683336, 41107293883584, -61582239436896⟩, ⟨-3029812558128, 255391344144, 5587895267640, 1713769671600⟩, ⟨8958417744948, -8369507361312, 9995080018746, -27290125691442⟩, ⟨15963366532536, -24247997238717, 22975717980753, -34848158395014⟩, ⟨-22388309341668, 35197199626590, -30791119718448, 43930658054394⟩],
  [⟨18814606964160, -28697306523876, 24408460712568, -36699607036944⟩, ⟨8958417744948, -8369507361312, 9995080018746, -27290125691442⟩, ⟨20074255232324, -29964142963224, 27486237066604, -42766125173028⟩, ⟨16619463781962, -29002795950888, 24617574666255, -28670550359049⟩, ⟨-14348653261938, 21611533838364, -18349803518472, 28221910446240⟩],
  [⟨-1139309134668, 2461395032784, -4041241182792, 4350696084432⟩, ⟨15963366532536, -24247997238717, 22975717980753, -34848158395014⟩, ⟨16619463781962, -29002795950888, 24617574666255, -28670550359049⟩, ⟨5794598695104, -7924866037416, 2341834686828, -5484495884040⟩, ⟨1230697516392, -2590275158730, 2175348042216, -1708963702002⟩],
  [⟨2681807471280, -3466106341704, 2533229135424, -5053858588440⟩, ⟨-22388309341668, 35197199626590, -30791119718448, 43930658054394⟩, ⟨-14348653261938, 21611533838364, -18349803518472, 28221910446240⟩, ⟨1230697516392, -2590275158730, 2175348042216, -1708963702002⟩, ⟨-1733053170852, 2607518303352, -2526929294220, 4022711206920⟩]
]
def blk0_M3 : List (List Q4Int) := [
  [⟨-19665443101969218850055241, 29865960140678674677798732, -25669217102632799250525276, 38897949866908174341739632⟩, ⟨-12922392046834616005869448, 19530357745124935968418263, -16691280472682578685774234, 25511282795801836269411990⟩, ⟨67542678422141440818489, -126143810580739993077525, 78967153415481490556643, -65386863202163162065644⟩, ⟨0, 0, 0, 0⟩],
  [⟨-12922392046834616005869448, 19530357745124935968418263, -16691280472682578685774234, 25511282795801836269411990⟩, ⟨-9085541118582158924075328, 13770014698478551299091360, -11814853629249159395620569, 17968577406899619199448600⟩, ⟨-423811325821967646610956, 685018501353191175638817, -638648467108520256837183, 872670279972320251406997⟩, ⟨0, 0, 0, 0⟩],
  [⟨67542678422141440818489, -126143810580739993077525, 78967153415481490556643, -65386863202163162065644⟩, ⟨-423811325821967646610956, 685018501353191175638817, -638648467108520256837183, 872670279972320251406997⟩, ⟨-376280589887666308228653, 594301801755613948262832, -475818716693900870981820, 668410420334033050949256⟩, ⟨0, 0, 0, 0⟩],
  [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩]
]
def blk0_M4 : List (List Q4Int) := [
  [⟨119474900672318753698596169328401490723884666379600, -181332856739481630403899404984456523233567347705512, 155690366743329731155137025018664640218443081849564, -236187405293939796548882750295141745266042339862032⟩, ⟨90666428369740815201949702492228261616783673852756, -137582633707824242426866597173533065471163874114582, 118093702646969898274441375147570872633021169931016, -179212351008478130547894253992602236085826999569400⟩, ⟨0, 0, 0, 0⟩],
  [⟨90666428369740815201949702492228261616783673852756, -137582633707824242426866597173533065471163874114582, 118093702646969898274441375147570872633021169931016, -179212351008478130547894253992602236085826999569400⟩, ⟨68791316853912121213433298586766532735581937057291, -104380065508355356738195538819899567124902421891886, 89606175504239065273947126996301118042913499784700, -135999642554611222802924553738342392425175510779134⟩, ⟨0, 0, 0, 0⟩],
  [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩]
]

private def q4HeadPos (tLo tHi tD : ℤ) : List (List Q4Int) → Bool
  | (a :: _) :: _ => a.isPosOn tLo tHi tD
  | _ => false

private def q4Step1 (g : ℤ) : List (List Q4Int) → Option (List (List Q4Int))
  | (a :: row) :: rest => q4SchurRows g a row row rest
  | _ => none

private lemma q4SchurPSD_step {tLo tHi tD g : ℤ} {gs : List ℤ} {X Y : List (List Q4Int)}
    (hp : q4HeadPos tLo tHi tD X = true) (hs : q4Step1 g X = some Y) :
    q4SchurPSD tLo tHi tD (g :: gs) X = q4SchurPSD tLo tHi tD gs Y := by
  rcases X with _ | ⟨_ | ⟨a, row⟩, rest⟩
  · simp [q4HeadPos] at hp
  · simp [q4HeadPos] at hp
  · simp only [q4HeadPos] at hp
    simp only [q4Step1] at hs
    simp only [q4SchurPSD, hp, ↓reduceIte, hs]

private lemma blk0_p0 : q4HeadPos tLo tHi tD blk0_X = true := by decide
private lemma blk0_p1 : q4HeadPos tLo tHi tD blk0_M1 = true := by decide
private lemma blk0_p2 : q4HeadPos tLo tHi tD blk0_M2 = true := by decide
private lemma blk0_p3 : q4HeadPos tLo tHi tD blk0_M3 = true := by decide
private lemma blk0_step0 : q4Step1 27 blk0_X = some blk0_M1 := by decide
private lemma blk0_step1 : q4Step1 432 blk0_M1 = some blk0_M2 := by decide
private lemma blk0_step2 : q4Step1 1296 blk0_M2 = some blk0_M3 := by decide
private lemma blk0_step3 : q4Step1 3 blk0_M3 = some blk0_M4 := by decide
private lemma blk0_step4 : q4SchurPSD tLo tHi tD [1] blk0_M4 = true := by decide

lemma blk0_psd : q4SchurPSD tLo tHi tD blk0_gs blk0_X = true := by
  unfold blk0_gs
  rw [q4SchurPSD_step blk0_p0 blk0_step0,
      q4SchurPSD_step blk0_p1 blk0_step1,
      q4SchurPSD_step blk0_p2 blk0_step2,
      q4SchurPSD_step blk0_p3 blk0_step3]
  exact blk0_step4
lemma blk1_gs_pos : blk1_gs.all (fun g => decide (0 < g)) = true := by decide
lemma blk1_psd : q4SchurPSD tLo tHi tD blk1_gs blk1_X = true := by decide
lemma blk2_gs_pos : blk2_gs.all (fun g => decide (0 < g)) = true := by decide
lemma blk2_psd : q4SchurPSD tLo tHi tD blk2_gs blk2_X = true := by decide
lemma blk3_gs_pos : blk3_gs.all (fun g => decide (0 < g)) = true := by decide
lemma blk3_psd : q4SchurPSD tLo tHi tD blk3_gs blk3_X = true := by decide
lemma blk4_gs_pos : blk4_gs.all (fun g => decide (0 < g)) = true := by decide
lemma blk4_psd : q4SchurPSD tLo tHi tD blk4_gs blk4_X = true := by decide

end SexticC3CertData

/-! ## Section 3: Main Sextic Theorems (`c₃*` Exact Closure & `23/48` Dual Wall) -/

section SexticMain

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma V3_sym3_decomp {A P M : Matrix n n ℂ} (hPM : P * M = 0) (hMP : M * P = 0) :
    let V := A + Complex.I • (P - M)
    V * V * V = evalPoly3 A P M SexticC3CertData.x3_3 + Complex.I • evalPoly3 A P M SexticC3CertData.y3_3 := by
  intro V
  have hV2 : V * V = (A * A - P * P - M * M) + Complex.I • (A * P - A * M + P * A - M * A) := by
    simp only [V, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, hPM, hMP, sub_zero, zero_sub]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring_nf; simp [Complex.I_sq]; ring
  rw [hV2]
  have hX : (A * A - P * P - M * M) * A - (A * P - A * M + P * A - M * A) * (P - M) =
      evalPoly3 A P M SexticC3CertData.x3_3 := by
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
      hPM, hMP, Matrix.mul_zero, SexticC3CertData.x3_3, evalPoly3, matWord3, evalSym3,
      Matrix.mul_one, add_zero]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    norm_num; ring
  have hY : (A * A - P * P - M * M) * (P - M) + (A * P - A * M + P * A - M * A) * A =
      evalPoly3 A P M SexticC3CertData.y3_3 := by
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
      hPM, hMP, Matrix.mul_zero, SexticC3CertData.y3_3, evalPoly3, matWord3, evalSym3,
      Matrix.mul_one, add_zero]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    norm_num; ring
  rw [← hX, ← hY]
  simp only [V, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring_nf; simp [Complex.I_sq]; ring

private lemma x3_3_herm {A P M : Matrix n n ℂ} (hA : Aᴴ = A) (hP : Pᴴ = P) (hM : Mᴴ = M) :
    (evalPoly3 A P M SexticC3CertData.x3_3)ᴴ = evalPoly3 A P M SexticC3CertData.x3_3 := by
  simp only [SexticC3CertData.x3_3, evalPoly3, matWord3, evalSym3, Matrix.mul_one, add_zero,
    Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hA, hP, hM,
    Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  norm_num; ring

private lemma y3_3_herm {A P M : Matrix n n ℂ} (hA : Aᴴ = A) (hP : Pᴴ = P) (hM : Mᴴ = M) :
    (evalPoly3 A P M SexticC3CertData.y3_3)ᴴ = evalPoly3 A P M SexticC3CertData.y3_3 := by
  simp only [SexticC3CertData.y3_3, evalPoly3, matWord3, evalSym3, Matrix.mul_one, add_zero,
    Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hA, hP, hM,
    Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  norm_num; ring

/-- **Exact Sextic Jordan-Split NC-SOS Bound (`c₃* = (73 - 13√13) / 54`):**
For EVERY finite `n`, EVERY PSD `A ≥ 0`, and EVERY Hermitian `B`,
`((73 - 13 √13) / 54) * Re tr(A⁶) ≤ ‖(A + i B)³‖_F²`. -/
theorem sextic_jordan_exact_c3star_inequality {n : Type u} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.IsHermitian) :
    let A3 := A * A * A
    let V := A + Complex.I • B
    ((73 - 13 * Real.sqrt 13) / 54 : ℝ) * ((A3 * A3).trace).re ≤ frobSq (V * V * V) := by
  intro A3 V
  obtain ⟨P, M, hP, hM, hPM_sub, hPM, hMP⟩ := hermitian_jordan_split hB
  let R := psdSqrt hA
  let SP := psdSqrt hP
  let SM := psdSqrt hM
  have hRh : Rᴴ = R := (psdSqrt_isHermitian hA).eq
  have hSPh : SPᴴ = SP := (psdSqrt_isHermitian hP).eq
  have hSMh : SMᴴ = SM := (psdSqrt_isHermitian hM).eq
  have hR2 : R * R = A := psdSqrt_mul_self hA
  have hSP2 : SP * SP = P := psdSqrt_mul_self hP
  have hSM2 : SM * SM = M := psdSqrt_mul_self hM
  have hAh : Aᴴ = A := hA.isHermitian.eq
  have hPh : Pᴴ = P := hP.isHermitian.eq
  have hMh : Mᴴ = M := hM.isHermitian.eq
  let t : ℝ := Real.sqrt ((Real.sqrt 13 - 1) / 6)
  have hs13_lo : (36055512754639892 / 10000000000000000 : ℝ) < Real.sqrt 13 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs13_hi : Real.sqrt 13 < (36055512754639893 / 10000000000000000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have ht2 : t ^ 2 = (Real.sqrt 13 - 1) / 6 := Real.sq_sqrt (by linarith)
  have ht : 3 * t ^ 4 + t ^ 2 - 1 = 0 := by
    have h4 : t ^ 4 = ((Real.sqrt 13 - 1) / 6) ^ 2 := by
      calc t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = ((Real.sqrt 13 - 1) / 6) ^ 2 := by rw [ht2]
    nlinarith [h13, ht2, h4]
  have ht_lo : (SexticC3CertData.tLo : ℝ) ≤ (SexticC3CertData.tD : ℝ) * t := by
    have hlt : (6589829632931832 / 10000000000000000 : ℝ) < t := by
      dsimp only [t]; rw [Real.lt_sqrt (by norm_num)]; linarith
    dsimp only [SexticC3CertData.tLo, SexticC3CertData.tD]; push_cast; linarith
  have ht_hi : (SexticC3CertData.tD : ℝ) * t ≤ (SexticC3CertData.tHi : ℝ) := by
    have hlt : t < (6589829632931833 / 10000000000000000 : ℝ) := by
      dsimp only [t]; rw [Real.sqrt_lt' (by norm_num)]; linarith
    dsimp only [SexticC3CertData.tHi, SexticC3CertData.tD]; push_cast; linarith
  have hD_pos : (0 : ℝ) < (SexticC3CertData.tD : ℝ) := by
    dsimp only [SexticC3CertData.tD]; norm_num
  have hLo0 : (0 : ℝ) ≤ (SexticC3CertData.tLo : ℝ) := by
    dsimp only [SexticC3CertData.tLo]; norm_num
  have hc3_eq : ((73 - 13 * Real.sqrt 13) / 54 : ℝ) = (10 / 9 : ℝ) + (-13 / 9 : ℝ) * t ^ 2 := by
    linarith [ht2]
  have hVeq : V = A + Complex.I • (P - M) := by dsimp only [V]; rw [hPM_sub]
  have hfrob : frobSq (V * V * V) =
      reTrMul (evalPoly3 A P M SexticC3CertData.x3_3) (evalPoly3 A P M SexticC3CertData.x3_3) +
      reTrMul (evalPoly3 A P M SexticC3CertData.y3_3) (evalPoly3 A P M SexticC3CertData.y3_3) := by
    rw [hVeq, V3_sym3_decomp hPM hMP, frobSq_herm_add_I (x3_3_herm hAh hPh hMh) (y3_3_herm hAh hPh hMh)]
    rfl
  have hzero : evalAssocQ4 t (trWord3 A P M) SexticC3CertData.r3Residual = 0 :=
    evalAssocQ4_zero_of_all_zero t (trWord3 A P M) _ SexticC3CertData.r3Residual_zero
  unfold SexticC3CertData.r3Residual at hzero
  have hS2P : ∀ sQ : Sym3, some Sym3.P = some sQ → SP * SP = evalSym3 A P M sQ := by
    rintro _ ⟨⟩; exact hSP2
  have hS2M : ∀ sQ : Sym3, some Sym3.M = some sQ → SM * SM = evalSym3 A P M sQ := by
    rintro _ ⟨⟩; exact hSM2
  have hS2N : ∀ sQ : Sym3, (none : Option Sym3) = some sQ → SP * SP = evalSym3 A P M sQ := by
    intro _ h; cases h
  rw [evalAssocQ4_addGramBlockQ4 hRh hSMh hR2 hAh hPh hMh hPM hMP _ _ hS2M,
      evalAssocQ4_addGramBlockQ4 hRh hSPh hR2 hAh hPh hMh hPM hMP _ _ hS2P,
      evalAssocQ4_addGramBlockQ4 hRh hSPh hR2 hAh hPh hMh hPM hMP _ _ hS2N,
      evalAssocQ4_addGramBlockQ4 hRh hSPh hR2 hAh hPh hMh hPM hMP _ _ hS2N,
      evalAssocQ4_addGramBlockQ4 hRh hSPh hR2 hAh hPh hMh hPM hMP _ _ hS2N,
      evalAssocQ4_addGramBlockQ4 hRh hSPh hR2 hAh hPh hMh hPM hMP _ _ hS2N,
      evalAssocQ4_assocAddQ4,
      evalAssocQ4_addPolyPairQ4 hRh hSPh hR2 hAh hPh hMh hPM hMP _ _ hS2N,
      evalAssocQ4_addPolyPairQ4 hRh hSPh hR2 hAh hPh hMh hPM hMP _ _ hS2N] at hzero
  simp only [evalAssocQ4, Q4Int.eval, Q4Int.ofInt] at hzero
  have hA6 : ((A3 * A3).trace).re = trWord3 A P M [.A, .A, .A, .A, .A, .A] := by
    simp [trWord3, matWord3, evalSym3, A3, Matrix.mul_assoc]
  have hpsd0 := q4SchurPSD_gram_nonneg ht hD_pos hLo0 ht_lo ht_hi _ _
    (SexticC3CertData.blk0_B.map (fun p => evalPoly3 A P M p)) SexticC3CertData.blk0_gs_pos SexticC3CertData.blk0_psd
  have hpsd1 := q4SchurPSD_gram_nonneg ht hD_pos hLo0 ht_lo ht_hi _ _
    (SexticC3CertData.blk1_B.map (fun p => evalPoly3 A P M p)) SexticC3CertData.blk1_gs_pos SexticC3CertData.blk1_psd
  have hpsd2 := q4SchurPSD_gram_nonneg ht hD_pos hLo0 ht_lo ht_hi _ _
    (SexticC3CertData.blk2_B.map (fun p => evalPoly3 A P M p)) SexticC3CertData.blk2_gs_pos SexticC3CertData.blk2_psd
  have hpsd3 := q4SchurPSD_gram_nonneg ht hD_pos hLo0 ht_lo ht_hi _ _
    (SexticC3CertData.blk3_B.map (fun p => evalPoly3 A P M p)) SexticC3CertData.blk3_gs_pos SexticC3CertData.blk3_psd
  have hpsd4P := q4SchurPSD_gram_nonneg ht hD_pos hLo0 ht_lo ht_hi _ _
    (SexticC3CertData.blk4_B.map (fun p => R * evalPoly3 A P M p * SP)) SexticC3CertData.blk4_gs_pos SexticC3CertData.blk4_psd
  have hpsd4M := q4SchurPSD_gram_nonneg ht hD_pos hLo0 ht_lo ht_hi _ _
    (SexticC3CertData.blk4_Bm.map (fun p => R * evalPoly3 A P M p * SM)) SexticC3CertData.blk4_gs_pos SexticC3CertData.blk4_psd
  push_cast at hzero
  ring_nf at hzero
  rw [hc3_eq, hA6, hfrob]
  linarith

/-- **Unsplit Degree-6 Dual Pseudo-Moment Ceiling (`23/48`):**
The rational pseudo-moment `y* = (1, 5/12, 0, 0, 5/24, 0, 25/144, 5/24)` attains
`y* · obj = 23/48` while all four unsplit `coneA` moment blocks (`S_00e`, `S_00o`, `S_11e`, `S_11o`)
are positive semidefinite, proving NO unsplit degree-6 NC-SOS can ever beat `23/48`. -/
theorem sextic_unsplit_23_48_dual_ceiling :
    let tA6 : ℝ := 1
    let tA4B2 : ℝ := 5 / 12
    let tA3BAB : ℝ := 0
    let tA2BA2B : ℝ := 0
    let tA2B4 : ℝ := 5 / 24
    let tAB3AB : ℝ := 0
    let tAB2AB2 : ℝ := 25 / 144
    let tB6 : ℝ := 5 / 24
    (tA6 - 2 * tA4B2 + 2 * tA3BAB + 3 * tA2BA2B + 3 * tAB2AB2 - 2 * tA2B4 + 2 * tAB3AB + tB6 = 23 / 48)
    ∧ (∀ v0 v1 v2 v3 : ℝ,
        tA6 * v0 ^ 2 + 2 * tA4B2 * v0 * (v1 + v3) + 2 * tA3BAB * v0 * v2
        + tA2B4 * (v1 ^ 2 + v3 ^ 2) + 2 * tAB2AB2 * v1 * v3
        + 2 * tAB3AB * v2 * (v1 + v3) + tAB2AB2 * v2 ^ 2 ≥ 0)
    ∧ (∀ u0 u1 u2 u3 : ℝ,
        tA4B2 * (u0 ^ 2 + u2 ^ 2) + 2 * tA2BA2B * u0 * u2
        + 2 * tA3BAB * u1 * (u0 + u2) + tA2BA2B * u1 ^ 2
        + 2 * tA2B4 * u3 * (u0 + u2) + 2 * tAB3AB * u1 * u3 + tB6 * u3 ^ 2 ≥ 0)
    ∧ (∀ w0 w1 : ℝ, tA6 * w0 ^ 2 + 2 * tA4B2 * w0 * w1 + tAB2AB2 * w1 ^ 2 ≥ 0)
    ∧ (∀ z0 z1 : ℝ, tA3BAB * (z0 ^ 2 + z1 ^ 2) + 2 * tA2BA2B * z0 * z1 ≥ 0) := by
  intro tA6 tA4B2 tA3BAB tA2BA2B tA2B4 tAB3AB tAB2AB2 tB6
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · intro v0 v1 v2 v3
    have h : tA6 * v0 ^ 2 + 2 * tA4B2 * v0 * (v1 + v3) + 2 * tA3BAB * v0 * v2
        + tA2B4 * (v1 ^ 2 + v3 ^ 2) + 2 * tAB2AB2 * v1 * v3
        + 2 * tAB3AB * v2 * (v1 + v3) + tAB2AB2 * v2 ^ 2
      = (v0 + (5 / 12 : ℝ) * (v1 + v3)) ^ 2 + (5 / 144 : ℝ) * (v1 ^ 2 + v3 ^ 2)
        + (25 / 144 : ℝ) * v2 ^ 2 := by ring
    rw [h]; positivity
  · intro u0 u1 u2 u3
    have h : tA4B2 * (u0 ^ 2 + u2 ^ 2) + 2 * tA2BA2B * u0 * u2
        + 2 * tA3BAB * u1 * (u0 + u2) + tA2BA2B * u1 ^ 2
        + 2 * tA2B4 * u3 * (u0 + u2) + 2 * tAB3AB * u1 * u3 + tB6 * u3 ^ 2
      = (5 / 12 : ℝ) * ((u0 + (1 / 2 : ℝ) * u3) ^ 2 + (u2 + (1 / 2 : ℝ) * u3) ^ 2) := by ring
    rw [h]; positivity
  · intro w0 w1
    have h : tA6 * w0 ^ 2 + 2 * tA4B2 * w0 * w1 + tAB2AB2 * w1 ^ 2
      = (w0 + (5 / 12 : ℝ) * w1) ^ 2 := by ring
    rw [h]; positivity
  · intro z0 z1; norm_num

/-- **Formal Weak-Duality Impossibility for Unsplit Degree-6 NC-SOS (`c ≤ 23 / 48`):**
For ANY `c : ℝ` and ANY finite lists of real coefficient vectors across the four complete
unsplit degree-3 bases:
- `vs` on `(A³, A B², B A B, B² A)` (even-in-`B` degree-3 words),
- `us` on `(A² B, A B A, B A², B³)` (odd-in-`B` degree-3 words),
- `ws` on `(R A² R, R B² R)` (`R`-weighted even-in-`B` degree-2 words, `A = R²`),
- `zs` on `(R A B R, R B A R)` (`R`-weighted odd-in-`B` degree-2 words),
if their formal cyclic degree-6 trace word expansion matches the eight cyclic word coefficients
of `‖(A + i B)³‖_F² - c Re tr(A⁶)`, then `c ≤ 23 / 48`. -/
theorem sextic_unsplit_23_48_sos_impossibility (c : ℝ)
    (vs : List (ℝ × ℝ × ℝ × ℝ)) (us : List (ℝ × ℝ × ℝ × ℝ))
    (ws : List (ℝ × ℝ)) (zs : List (ℝ × ℝ))
    (hA6 : (vs.map fun v => v.1 ^ 2).sum + (ws.map fun w => w.1 ^ 2).sum = 1 - c)
    (hA4B2 : (vs.map fun v => 2 * v.1 * (v.2.1 + v.2.2.2)).sum +
        (us.map fun u => u.1 ^ 2 + u.2.2.1 ^ 2).sum +
        (ws.map fun w => 2 * w.1 * w.2).sum = -2)
    (hA3BAB : (vs.map fun v => 2 * v.1 * v.2.2.1).sum +
        (us.map fun u => 2 * u.2.1 * (u.1 + u.2.2.1)).sum +
        (zs.map fun z => z.1 ^ 2 + z.2 ^ 2).sum = 2)
    (hA2BA2B : (us.map fun u => 2 * u.1 * u.2.2.1 + u.2.1 ^ 2).sum +
        (zs.map fun z => 2 * z.1 * z.2).sum = 3)
    (hAB2AB2 : (vs.map fun v => 2 * v.2.1 * v.2.2.2 + v.2.2.1 ^ 2).sum +
        (ws.map fun w => w.2 ^ 2).sum = 3)
    (hA2B4 : (vs.map fun v => v.2.1 ^ 2 + v.2.2.2 ^ 2).sum +
        (us.map fun u => 2 * u.2.2.2 * (u.1 + u.2.2.1)).sum = -2)
    (hAB3AB : (vs.map fun v => 2 * v.2.2.1 * (v.2.1 + v.2.2.2)).sum +
        (us.map fun u => 2 * u.2.1 * u.2.2.2).sum = 2)
    (hB6 : (us.map fun u => u.2.2.2 ^ 2).sum = 1) :
    c ≤ 23 / 48 := by
  have _ : True := by
    have _ := hA3BAB
    have _ := hA2BA2B
    have _ := hAB3AB
    trivial
  have hlist_nonneg : ∀ {α : Type} (l : List α) (f : α → ℝ),
      (∀ x ∈ l, 0 ≤ f x) → 0 ≤ (l.map f).sum := by
    intro α l f hf
    induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_nonneg (hf hd (by simp)) (ih fun x hx => hf x (by simp [hx]))
  have hv_sum : 0 ≤ (vs.map fun v =>
      v.1 ^ 2 + (5 / 12 : ℝ) * (2 * v.1 * (v.2.1 + v.2.2.2))
      + (25 / 144 : ℝ) * (2 * v.2.1 * v.2.2.2 + v.2.2.1 ^ 2)
      + (5 / 24 : ℝ) * (v.2.1 ^ 2 + v.2.2.2 ^ 2)).sum := by
    refine hlist_nonneg vs _ fun v _ => ?_
    have hq : v.1 ^ 2 + (5 / 12 : ℝ) * (2 * v.1 * (v.2.1 + v.2.2.2))
        + (25 / 144 : ℝ) * (2 * v.2.1 * v.2.2.2 + v.2.2.1 ^ 2)
        + (5 / 24 : ℝ) * (v.2.1 ^ 2 + v.2.2.2 ^ 2) =
      (v.1 + (5 / 12 : ℝ) * (v.2.1 + v.2.2.2)) ^ 2 + (5 / 144 : ℝ) * (v.2.1 ^ 2 + v.2.2.2 ^ 2)
        + (25 / 144 : ℝ) * v.2.2.1 ^ 2 := by ring
    rw [hq]; positivity
  have hu_sum : 0 ≤ (us.map fun u =>
      (5 / 12 : ℝ) * (u.1 ^ 2 + u.2.2.1 ^ 2)
      + (5 / 24 : ℝ) * (2 * u.2.2.2 * (u.1 + u.2.2.1))
      + (5 / 24 : ℝ) * u.2.2.2 ^ 2).sum := by
    refine hlist_nonneg us _ fun u _ => ?_
    have hq : (5 / 12 : ℝ) * (u.1 ^ 2 + u.2.2.1 ^ 2)
        + (5 / 24 : ℝ) * (2 * u.2.2.2 * (u.1 + u.2.2.1))
        + (5 / 24 : ℝ) * u.2.2.2 ^ 2 =
      (5 / 12 : ℝ) * ((u.1 + (1 / 2 : ℝ) * u.2.2.2) ^ 2 + (u.2.2.1 + (1 / 2 : ℝ) * u.2.2.2) ^ 2) := by
      ring
    rw [hq]; positivity
  have hw_sum : 0 ≤ (ws.map fun w =>
      w.1 ^ 2 + (5 / 12 : ℝ) * (2 * w.1 * w.2) + (25 / 144 : ℝ) * w.2 ^ 2).sum := by
    refine hlist_nonneg ws _ fun w _ => ?_
    have hq : w.1 ^ 2 + (5 / 12 : ℝ) * (2 * w.1 * w.2) + (25 / 144 : ℝ) * w.2 ^ 2 =
      (w.1 + (5 / 12 : ℝ) * w.2) ^ 2 := by ring
    rw [hq]; positivity
  have hmap_add : ∀ {α : Type} (l : List α) (f g : α → ℝ),
      (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
    intro α l f g
    induction l with
    | nil => simp
    | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hmap_mul : ∀ {α : Type} (l : List α) (k : ℝ) (f : α → ℝ),
      (l.map fun x => k * f x).sum = k * (l.map f).sum := by
    intro α l k f
    induction l with
    | nil => simp
    | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hv_lin : (vs.map fun v =>
      v.1 ^ 2 + (5 / 12 : ℝ) * (2 * v.1 * (v.2.1 + v.2.2.2))
      + (25 / 144 : ℝ) * (2 * v.2.1 * v.2.2.2 + v.2.2.1 ^ 2)
      + (5 / 24 : ℝ) * (v.2.1 ^ 2 + v.2.2.2 ^ 2)).sum =
      (vs.map fun v => v.1 ^ 2).sum
      + (5 / 12 : ℝ) * (vs.map fun v => 2 * v.1 * (v.2.1 + v.2.2.2)).sum
      + (25 / 144 : ℝ) * (vs.map fun v => 2 * v.2.1 * v.2.2.2 + v.2.2.1 ^ 2).sum
      + (5 / 24 : ℝ) * (vs.map fun v => v.2.1 ^ 2 + v.2.2.2 ^ 2).sum := by
    rw [hmap_add, hmap_add, hmap_add, hmap_mul, hmap_mul, hmap_mul]
  have hu_lin : (us.map fun u =>
      (5 / 12 : ℝ) * (u.1 ^ 2 + u.2.2.1 ^ 2)
      + (5 / 24 : ℝ) * (2 * u.2.2.2 * (u.1 + u.2.2.1))
      + (5 / 24 : ℝ) * u.2.2.2 ^ 2).sum =
      (5 / 12 : ℝ) * (us.map fun u => u.1 ^ 2 + u.2.2.1 ^ 2).sum
      + (5 / 24 : ℝ) * (us.map fun u => 2 * u.2.2.2 * (u.1 + u.2.2.1)).sum
      + (5 / 24 : ℝ) * (us.map fun u => u.2.2.2 ^ 2).sum := by
    rw [hmap_add, hmap_add, hmap_mul, hmap_mul, hmap_mul]
  have hw_lin : (ws.map fun w =>
      w.1 ^ 2 + (5 / 12 : ℝ) * (2 * w.1 * w.2) + (25 / 144 : ℝ) * w.2 ^ 2).sum =
      (ws.map fun w => w.1 ^ 2).sum
      + (5 / 12 : ℝ) * (ws.map fun w => 2 * w.1 * w.2).sum
      + (25 / 144 : ℝ) * (ws.map fun w => w.2 ^ 2).sum := by
    rw [hmap_add, hmap_add, hmap_mul, hmap_mul]
  linarith [hv_sum, hu_sum, hw_sum, hv_lin, hu_lin, hw_lin, hA6, hA4B2, hAB2AB2, hA2B4, hB6]

end SexticMain

/-! ## Concrete Non-Vacuity Witnesses -/

example : ((73 - 13 * Real.sqrt 13) / 54 : ℝ) *
    (((1 : Matrix (Fin 2) (Fin 2) ℂ) * 1 * 1 * (1 * 1 * 1)).trace).re ≤
    frobSq ((1 + Complex.I • (0 : Matrix (Fin 2) (Fin 2) ℂ)) *
      (1 + Complex.I • 0) * (1 + Complex.I • 0)) :=
  sextic_jordan_exact_c3star_inequality Matrix.PosSemidef.one Matrix.isHermitian_zero

example : (1 : ℝ) - 2 * (5 / 12) + 2 * 0 + 3 * 0 + 3 * (25 / 144) - 2 * (5 / 24) + 2 * 0 + 5 / 24 = 23 / 48 :=
  sextic_unsplit_23_48_dual_ceiling.1

end MatrixInequalities

