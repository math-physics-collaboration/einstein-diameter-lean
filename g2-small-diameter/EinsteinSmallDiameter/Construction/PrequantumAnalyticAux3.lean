import EinsteinSmallDiameter.Construction.PrequantumAnalyticAux0
import EinsteinSmallDiameter.Construction.PrequantumPL
import EinsteinSmallDiameter.Construction.PrequantumCert

/-!
# Auxiliary facts for `PrequantumAnalytic`: the disc periods of `dy² ∧ dy⁴` and `dy³ ∧ dy⁵`

`etaSum l i k` is the sum over the triangles of `l` of the projected signed areas in the coordinates `(i, k)`;
`etaSum_disc j` states that for the relator disc `D_j` it is `L24 j` (`i,k = 2,4`) and `L35 j` (`3,5`).
One lemma per disc, by exact rational arithmetic on the explicit vertices (`discTris_j`).
-/

open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction

namespace EinsteinSmallDiameter.Construction.PrequantumCert

/-- The area-form of the pair `(x, y)` in the coordinates `i, k`. -/
noncomputable def wIK (i k : Fin 6) (x y : H) : ℝ := (1 / 2) * (toE6 x i * toE6 y k - toE6 x k * toE6 y i)

theorem wIK_neg (i k : Fin 6) (x y : H) : wIK i k y x = - wIK i k x y := by unfold wIK; ring

/-- The sum over the triangles `(p, q, r)` of `l` of `w(q,r) - w(p,r) + w(p,q)`. -/
noncomputable def etaSum (l : List (H × H × H)) (i k : Fin 6) : ℝ :=
  (l.map fun T => wIK i k T.2.1 T.2.2 - wIK i k T.1 T.2.2 + wIK i k T.1 T.2.1).sum

theorem etaSum_disc_0 : etaSum (discTris 0) 1 3 = (L24 0 : ℝ) ∧ etaSum (discTris 0) 2 4 = (L35 0 : ℝ) := by
  rw [discTris_0]
  constructor
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c1, toE6_c3, ptC2]
    norm_num [L24]
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c2, toE6_c4, ptC2]
    norm_num [L35]

theorem etaSum_disc_1 : etaSum (discTris 1) 1 3 = (L24 1 : ℝ) ∧ etaSum (discTris 1) 2 4 = (L35 1 : ℝ) := by
  rw [discTris_1]
  constructor
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c1, toE6_c3, ptC2]
    norm_num [L24]
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c2, toE6_c4, ptC2]
    norm_num [L35]

theorem etaSum_disc_2 : etaSum (discTris 2) 1 3 = (L24 2 : ℝ) ∧ etaSum (discTris 2) 2 4 = (L35 2 : ℝ) := by
  rw [discTris_2]
  constructor
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c1, toE6_c3, ptC2]
    norm_num [L24]
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c2, toE6_c4, ptC2]
    norm_num [L35]

theorem etaSum_disc_3 : etaSum (discTris 3) 1 3 = (L24 3 : ℝ) ∧ etaSum (discTris 3) 2 4 = (L35 3 : ℝ) := by
  rw [discTris_3]
  constructor
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c1, toE6_c3, ptC2]
    norm_num [L24]
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c2, toE6_c4, ptC2]
    norm_num [L35]

theorem etaSum_disc_4 : etaSum (discTris 4) 1 3 = (L24 4 : ℝ) ∧ etaSum (discTris 4) 2 4 = (L35 4 : ℝ) := by
  rw [discTris_4]
  constructor
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c1, toE6_c3, ptC2]
    norm_num [L24]
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c2, toE6_c4, ptC2]
    norm_num [L35]

theorem etaSum_disc_5 : etaSum (discTris 5) 1 3 = (L24 5 : ℝ) ∧ etaSum (discTris 5) 2 4 = (L35 5 : ℝ) := by
  rw [discTris_5]
  constructor
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c1, toE6_c3, ptC2]
    norm_num [L24]
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c2, toE6_c4, ptC2]
    norm_num [L35]

theorem etaSum_disc_6 : etaSum (discTris 6) 1 3 = (L24 6 : ℝ) ∧ etaSum (discTris 6) 2 4 = (L35 6 : ℝ) := by
  rw [discTris_6]
  constructor
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c1, toE6_c3, ptC2]
    norm_num [L24]
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c2, toE6_c4, ptC2]
    norm_num [L35]

theorem etaSum_disc_7 : etaSum (discTris 7) 1 3 = (L24 7 : ℝ) ∧ etaSum (discTris 7) 2 4 = (L35 7 : ℝ) := by
  rw [discTris_7]
  constructor
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c1, toE6_c3, ptC2]
    norm_num [L24]
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c2, toE6_c4, ptC2]
    norm_num [L35]

theorem etaSum_disc_8 : etaSum (discTris 8) 1 3 = (L24 8 : ℝ) ∧ etaSum (discTris 8) 2 4 = (L35 8 : ℝ) := by
  rw [discTris_8]
  constructor
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c1, toE6_c3, ptC2]
    norm_num [L24]
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c2, toE6_c4, ptC2]
    norm_num [L35]

theorem etaSum_disc_9 : etaSum (discTris 9) 1 3 = (L24 9 : ℝ) ∧ etaSum (discTris 9) 2 4 = (L35 9 : ℝ) := by
  rw [discTris_9]
  constructor
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c1, toE6_c3, ptC2]
    norm_num [L24]
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c2, toE6_c4, ptC2]
    norm_num [L35]

theorem etaSum_disc_10 : etaSum (discTris 10) 1 3 = (L24 10 : ℝ) ∧ etaSum (discTris 10) 2 4 = (L35 10 : ℝ) := by
  rw [discTris_10]
  constructor
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c1, toE6_c3, ptC2]
    norm_num [L24]
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c2, toE6_c4, ptC2]
    norm_num [L35]

theorem etaSum_disc_11 : etaSum (discTris 11) 1 3 = (L24 11 : ℝ) ∧ etaSum (discTris 11) 2 4 = (L35 11 : ℝ) := by
  rw [discTris_11]
  constructor
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c1, toE6_c3, ptC2]
    norm_num [L24]
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c2, toE6_c4, ptC2]
    norm_num [L35]

theorem etaSum_disc_12 : etaSum (discTris 12) 1 3 = (L24 12 : ℝ) ∧ etaSum (discTris 12) 2 4 = (L35 12 : ℝ) := by
  rw [discTris_12]
  constructor
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c1, toE6_c3, ptC2]
    norm_num [L24]
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c2, toE6_c4, ptC2]
    norm_num [L35]

theorem etaSum_disc_13 : etaSum (discTris 13) 1 3 = (L24 13 : ℝ) ∧ etaSum (discTris 13) 2 4 = (L35 13 : ℝ) := by
  rw [discTris_13]
  constructor
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c1, toE6_c3, ptC2]
    norm_num [L24]
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c2, toE6_c4, ptC2]
    norm_num [L35]

theorem etaSum_disc_14 : etaSum (discTris 14) 1 3 = (L24 14 : ℝ) ∧ etaSum (discTris 14) 2 4 = (L35 14 : ℝ) := by
  rw [discTris_14]
  constructor
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c1, toE6_c3, ptC2]
    norm_num [L24]
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c2, toE6_c4, ptC2]
    norm_num [L35]

theorem etaSum_disc_15 : etaSum (discTris 15) 1 3 = (L24 15 : ℝ) ∧ etaSum (discTris 15) 2 4 = (L35 15 : ℝ) := by
  rw [discTris_15]
  constructor
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c1, toE6_c3, ptC2]
    norm_num [L24]
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c2, toE6_c4, ptC2]
    norm_num [L35]

theorem etaSum_disc_16 : etaSum (discTris 16) 1 3 = (L24 16 : ℝ) ∧ etaSum (discTris 16) 2 4 = (L35 16 : ℝ) := by
  rw [discTris_16]
  constructor
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c1, toE6_c3, ptC2]
    norm_num [L24]
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c2, toE6_c4, ptC2]
    norm_num [L35]

theorem etaSum_disc_17 : etaSum (discTris 17) 1 3 = (L24 17 : ℝ) ∧ etaSum (discTris 17) 2 4 = (L35 17 : ℝ) := by
  rw [discTris_17]
  constructor
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c1, toE6_c3, ptC2]
    norm_num [L24]
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c2, toE6_c4, ptC2]
    norm_num [L35]

theorem etaSum_disc_18 : etaSum (discTris 18) 1 3 = (L24 18 : ℝ) ∧ etaSum (discTris 18) 2 4 = (L35 18 : ℝ) := by
  rw [discTris_18]
  constructor
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c1, toE6_c3, ptC2]
    norm_num [L24]
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c2, toE6_c4, ptC2]
    norm_num [L35]

theorem etaSum_disc_19 : etaSum (discTris 19) 1 3 = (L24 19 : ℝ) ∧ etaSum (discTris 19) 2 4 = (L35 19 : ℝ) := by
  rw [discTris_19]
  constructor
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c1, toE6_c3, ptC2]
    norm_num [L24]
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c2, toE6_c4, ptC2]
    norm_num [L35]

theorem etaSum_disc_20 : etaSum (discTris 20) 1 3 = (L24 20 : ℝ) ∧ etaSum (discTris 20) 2 4 = (L35 20 : ℝ) := by
  rw [discTris_20]
  constructor
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c1, toE6_c3, ptC2]
    norm_num [L24]
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c2, toE6_c4, ptC2]
    norm_num [L35]

theorem etaSum_disc_21 : etaSum (discTris 21) 1 3 = (L24 21 : ℝ) ∧ etaSum (discTris 21) 2 4 = (L35 21 : ℝ) := by
  rw [discTris_21]
  constructor
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c1, toE6_c3, ptC2]
    norm_num [L24]
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c2, toE6_c4, ptC2]
    norm_num [L35]

theorem etaSum_disc_22 : etaSum (discTris 22) 1 3 = (L24 22 : ℝ) ∧ etaSum (discTris 22) 2 4 = (L35 22 : ℝ) := by
  rw [discTris_22]
  constructor
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c1, toE6_c3, ptC2]
    norm_num [L24]
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c2, toE6_c4, ptC2]
    norm_num [L35]

theorem etaSum_disc_23 : etaSum (discTris 23) 1 3 = (L24 23 : ℝ) ∧ etaSum (discTris 23) 2 4 = (L35 23 : ℝ) := by
  rw [discTris_23]
  constructor
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c1, toE6_c3, ptC2]
    norm_num [L24]
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c2, toE6_c4, ptC2]
    norm_num [L35]

theorem etaSum_disc_24 : etaSum (discTris 24) 1 3 = (L24 24 : ℝ) ∧ etaSum (discTris 24) 2 4 = (L35 24 : ℝ) := by
  rw [discTris_24]
  constructor
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c1, toE6_c3, ptC2]
    norm_num [L24]
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c2, toE6_c4, ptC2]
    norm_num [L35]

theorem etaSum_disc_25 : etaSum (discTris 25) 1 3 = (L24 25 : ℝ) ∧ etaSum (discTris 25) 2 4 = (L35 25 : ℝ) := by
  rw [discTris_25]
  constructor
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c1, toE6_c3, ptC2]
    norm_num [L24]
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c2, toE6_c4, ptC2]
    norm_num [L35]

theorem etaSum_disc_26 : etaSum (discTris 26) 1 3 = (L24 26 : ℝ) ∧ etaSum (discTris 26) 2 4 = (L35 26 : ℝ) := by
  rw [discTris_26]
  constructor
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c1, toE6_c3, ptC2]
    norm_num [L24]
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c2, toE6_c4, ptC2]
    norm_num [L35]

theorem etaSum_disc_27 : etaSum (discTris 27) 1 3 = (L24 27 : ℝ) ∧ etaSum (discTris 27) 2 4 = (L35 27 : ℝ) := by
  rw [discTris_27]
  constructor
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c1, toE6_c3, ptC2]
    norm_num [L24]
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c2, toE6_c4, ptC2]
    norm_num [L35]

theorem etaSum_disc_28 : etaSum (discTris 28) 1 3 = (L24 28 : ℝ) ∧ etaSum (discTris 28) 2 4 = (L35 28 : ℝ) := by
  rw [discTris_28]
  constructor
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c1, toE6_c3, ptC2]
    norm_num [L24]
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c2, toE6_c4, ptC2]
    norm_num [L35]

theorem etaSum_disc_29 : etaSum (discTris 29) 1 3 = (L24 29 : ℝ) ∧ etaSum (discTris 29) 2 4 = (L35 29 : ℝ) := by
  rw [discTris_29]
  constructor
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c1, toE6_c3, ptC2]
    norm_num [L24]
  · simp only [etaSum, wIK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, toE6_c2, toE6_c4, ptC2]
    norm_num [L35]

theorem etaSum_disc (j : Fin 30) :
    etaSum (discTris j) 1 3 = (L24 j : ℝ) ∧ etaSum (discTris j) 2 4 = (L35 j : ℝ) := by
  fin_cases j
  · exact etaSum_disc_0
  · exact etaSum_disc_1
  · exact etaSum_disc_2
  · exact etaSum_disc_3
  · exact etaSum_disc_4
  · exact etaSum_disc_5
  · exact etaSum_disc_6
  · exact etaSum_disc_7
  · exact etaSum_disc_8
  · exact etaSum_disc_9
  · exact etaSum_disc_10
  · exact etaSum_disc_11
  · exact etaSum_disc_12
  · exact etaSum_disc_13
  · exact etaSum_disc_14
  · exact etaSum_disc_15
  · exact etaSum_disc_16
  · exact etaSum_disc_17
  · exact etaSum_disc_18
  · exact etaSum_disc_19
  · exact etaSum_disc_20
  · exact etaSum_disc_21
  · exact etaSum_disc_22
  · exact etaSum_disc_23
  · exact etaSum_disc_24
  · exact etaSum_disc_25
  · exact etaSum_disc_26
  · exact etaSum_disc_27
  · exact etaSum_disc_28
  · exact etaSum_disc_29

end EinsteinSmallDiameter.Construction.PrequantumCert
