import EinsteinSmallDiameter.Construction.PrequantumDoubleQ

/-!
# Local form of the doubling relation (helpers for `dbl_theta` of `PrequantumDoubleQ.lean`)

`dq_local`: near a pair `(z, z')` of compatible points, the doubled partner of `(w, w')` can be written as
`w + (K - ψ(base w) - fib w') • ev` with `ψ = ψD` (sum of two line integrals, `g_s ψ` = the moving part of the
filling), with explicit derivative of `ψ` at the centre.
-/

open scoped ContDiff Manifold Topology

namespace EinsteinSmallDiameter.Construction.PrequantumCert

open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction

theorem engineD_C_move (o p' w0 w p m : H) :
    (engineD_C o p' w p m).SameBd
      (engineD_C o p' w0 p m ++ [(1, p', sigma w, sigma w0), (1, sigma p, sigma w0, sigma w)]) := by
  intro x y
  simp only [engineD_C, List.cons_append, List.nil_append, engineA_edgeCoeff_cons, engineA_edgeCoeff_nil]
  linear_combination engineA_e_swap (sigma w) (sigma p) x y - engineA_e_swap (sigma w0) (sigma p) x y
    - engineA_e_swap (sigma w) (sigma w0) x y

namespace EngineAData

variable (D : EngineAData) (M : E6 →L[ℝ] E6) (b0 : E6)

noncomputable def ψD (i k : ℕ) (y0 y : E6) : ℝ :=
  (1 / D.gs) * (engineA_lineInt (D.A i) y0 y + engineA_lineInt (D.A k) (M y0 + b0) (M y + b0))

theorem ψD_contDiffOn (i j : ℕ) {y0 : E6} (h : y0 ∈ D.BG M b0 i j) :
    ContDiffOn ℝ ∞ (D.ψD M b0 i j y0) (D.BG M b0 i j) := by
  have h1 : ContDiffOn ℝ ∞ (engineA_lineInt (D.A i) y0) (Metric.ball (D.b i) (D.r i)) :=
    engineA_lineInt_contDiffOn ((convex_ball _ _).starConvex h.1) Metric.isOpen_ball (D.A_contDiffOn i)
  have h2 : ContDiffOn ℝ ∞ (engineA_lineInt (D.A j) (M y0 + b0)) (Metric.ball (D.b j) (D.r j)) :=
    engineA_lineInt_contDiffOn ((convex_ball _ _).starConvex h.2) Metric.isOpen_ball (D.A_contDiffOn j)
  have h3 : ContDiffOn ℝ ∞ (fun y => engineA_lineInt (D.A j) (M y0 + b0) (M y + b0)) (D.BG M b0 i j) :=
    h2.comp ((M.contDiff.add contDiff_const).contDiffOn) (fun y (hy : y ∈ D.BG M b0 i j) => hy.2)
  exact contDiffOn_const.mul ((h1.mono (fun y (hy : y ∈ D.BG M b0 i j) => hy.1)).add h3)

theorem ψD_fderiv (i j : ℕ) {y0 : E6} (h : y0 ∈ D.BG M b0 i j) (u : E6) :
    fderiv ℝ (D.ψD M b0 i j y0) y0 u =
      (1 / D.gs) * (D.A i y0 ![u] + D.A j (M y0 + b0) ![M u]) := by
  have h1 : y0 ∈ Metric.ball (D.b i) (D.r i) := h.1
  have h2 : M y0 + b0 ∈ Metric.ball (D.b j) (D.r j) := h.2
  have hci : ContDiffOn ℝ ∞ (engineA_lineInt (D.A i) y0) (Metric.ball (D.b i) (D.r i)) :=
    engineA_lineInt_contDiffOn ((convex_ball (D.b i) (D.r i)).starConvex h1) Metric.isOpen_ball (D.A_contDiffOn i)
  have hcj : ContDiffOn ℝ ∞ (engineA_lineInt (D.A j) (M y0 + b0)) (Metric.ball (D.b j) (D.r j)) :=
    engineA_lineInt_contDiffOn ((convex_ball (D.b j) (D.r j)).starConvex h2) Metric.isOpen_ball (D.A_contDiffOn j)
  have hi : DifferentiableAt ℝ (engineA_lineInt (D.A i) y0) y0 :=
    (hci.contDiffAt (Metric.isOpen_ball.mem_nhds h1)).differentiableAt (by simp)
  have hj : DifferentiableAt ℝ (engineA_lineInt (D.A j) (M y0 + b0)) (M y0 + b0) :=
    (hcj.contDiffAt (Metric.isOpen_ball.mem_nhds h2)).differentiableAt (by simp)
  have e1 := engineA_lineInt_fderiv_center ((convex_ball (D.b i) (D.r i)).starConvex h1) Metric.isOpen_ball
    (D.A_contDiffOn i) h1 u
  have e2 := engineA_lineInt_fderiv_center ((convex_ball (D.b j) (D.r j)).starConvex h2) Metric.isOpen_ball
    (D.A_contDiffOn j) h2 (M u)
  have hG : HasFDerivAt (fun y => M y + b0) M y0 := M.hasFDerivAt.add_const b0
  have hj' := hj.hasFDerivAt.comp y0 hG
  have hh : HasFDerivAt (D.ψD M b0 i j y0)
      ((1 / D.gs) • (fderiv ℝ (engineA_lineInt (D.A i) y0) y0 +
        (fderiv ℝ (engineA_lineInt (D.A j) (M y0 + b0)) (M y0 + b0)).comp M)) y0 :=
    (hi.hasFDerivAt.add hj').const_mul (1 / D.gs)
  rw [hh.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul]
  rw [e1, e2]

theorem dq_local (hF2 : FormEquivariant D.F) (m : ℕ) (hm : toE6 (sigma D.o) ∈ Metric.ball (D.b m) (D.r m))
    {z z' : E7} (hz : z ∈ D.Qset) (hz' : z' ∈ D.Qset)
    (hc : toE6.symm (D.base z') = sigma (toE6.symm (D.base z))) :
    ∃ (M : E6 →L[ℝ] E6) (b0 : E6) (K : ℝ),
      (∀ y : E6, toE6 (sigma (toE6.symm y)) = M y + b0) ∧
      ContDiffAt ℝ ∞ (D.ψD M b0 (D.idx z) (D.idx z') (D.base z)) (D.base z) ∧
      (∀ u, fderiv ℝ (D.ψD M b0 (D.idx z) (D.idx z') (D.base z)) (D.base z) u =
        (1 / D.gs) * (D.A (D.idx z) (D.base z) ![u] + D.A (D.idx z') (D.base z') ![M u])) ∧
      ∀ w w' : E7, w ∈ D.W (D.idx z) → w' ∈ D.W (D.idx z') →
        toE6.symm (D.base w') = sigma (toE6.symm (D.base w)) →
        D.RelD m w w' (w + (K - D.ψD M b0 (D.idx z) (D.idx z') (D.base z) (D.baseL (D.idx z) w) - D.fib w') •
          engineA_ev) := by
  obtain ⟨M, b0, hz0, -⟩ := actPihat_mfderiv sigmaHat
  have hG : ∀ y : E6, toE6 (sigma (toE6.symm y)) = M y + b0 := fun y => by
    have := hz0 (toE6.symm y)
    rwa [toE6.apply_symm_apply] at this
  obtain ⟨zL0, -, -, -, -, S0, hS0, hbd0, -⟩ := D.relD_exists m hm hz hz' hc
  have hzW := D.mem_W_idx hz
  have hz'W := D.mem_W_idx hz'
  set i := D.idx z with hi
  set k := D.idx z' with hk
  have hbz' : D.base z' = M (D.base z) + b0 := by
    have := congrArg toE6 hc
    rwa [toE6.apply_symm_apply, hG] at this
  have hyB : D.base z ∈ D.BG M b0 i k :=
    ⟨D.base_mem hz, by show M (D.base z) + b0 ∈ Metric.ball (D.b k) (D.r k); rw [← hbz']; exact D.base_mem hz'⟩
  refine ⟨M, b0, plInt D.F S0 / D.gs, hG, (D.ψD_contDiffOn M b0 i k hyB).contDiffAt
    ((D.isOpen_BG M b0 i k).mem_nhds hyB), fun u => ?_, ?_⟩
  · rw [D.ψD_fderiv M b0 i k hyB, hbz']
  intro w w' hw hw' hcw
  have hwi := D.idx_eq hw
  have hwk := D.idx_eq hw'
  have hbw : D.base w = D.baseL i w := D.base_eq_baseL hw
  have hbw' : D.base w' = M (D.baseL i w) + b0 := by
    have := congrArg toE6 hcw
    rwa [toE6.apply_symm_apply, hG, hbw] at this
  have hwi' : D.baseL i w ∈ Metric.ball (D.b i) (D.r i) := hw
  have hwk' : M (D.baseL i w) + b0 ∈ Metric.ball (D.b k) (D.r k) := by
    rw [← hbw']; have := D.base_mem (Set.mem_iUnion.mpr ⟨k, hw'⟩); rwa [hwk] at this
  have hy0i : D.base z ∈ Metric.ball (D.b i) (D.r i) := D.base_mem hz
  have hy0k : M (D.base z) + b0 ∈ Metric.ball (D.b k) (D.r k) := by
    rw [← hbz']; exact D.base_mem hz'
  have hci : toE6 (D.pt i) ∈ Metric.ball (D.b i) (D.r i) := by simp [pt, (D.hr i).1]
  have hck : toE6 (D.pt k) ∈ Metric.ball (D.b k) (D.r k) := by simp [pt, (D.hr k).1]
  have t1 := engineA_triSet_sub_Hcirc (D.hball i) hci
    (show toE6 (toE6.symm (D.base z)) ∈ _ by simpa using hy0i)
    (show toE6 (toE6.symm (D.baseL i w)) ∈ _ by simpa using hwi')
  have t2 := engineA_triSet_sub_Hcirc (D.hball k) hck
    (show toE6 (sigma (toE6.symm (D.baseL i w))) ∈ _ by rw [hG]; exact hwk')
    (show toE6 (sigma (toE6.symm (D.base z))) ∈ _ by rw [hG]; exact hy0k)
  have hM1 : Chain2.InHcirc [(1, sigma (D.pt i), sigma (toE6.symm (D.base z)), sigma (toE6.symm (D.baseL i w)))] := by
    have := dq_sigC_inH (S := [(1, D.pt i, toE6.symm (D.base z), toE6.symm (D.baseL i w))])
      (by intro T hT; simp only [List.mem_singleton] at hT; subst hT; exact t1)
    simpa [dq_sigC] using this
  have hM : Chain2.InHcirc [(1, D.pt k, sigma (toE6.symm (D.baseL i w)), sigma (toE6.symm (D.base z))),
      (1, sigma (D.pt i), sigma (toE6.symm (D.base z)), sigma (toE6.symm (D.baseL i w)))] := by
    intro T hT
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl
    · exact t2
    · exact hM1 _ (by simp)
  have hg : D.gs ≠ 0 := D.hgs.ne'
  refine ⟨hcw, by rw [base_add_ev], by rw [idx_add_ev], S0 ++ [(1, D.pt k, sigma (toE6.symm (D.baseL i w)),
    sigma (toE6.symm (D.base z))), (1, sigma (D.pt i), sigma (toE6.symm (D.base z)),
    sigma (toE6.symm (D.baseL i w)))], inHcirc_append hS0 hM, ?_, 0, ?_⟩
  · rw [hwi, hwk, hbw]
    exact engineA_sameBd_trans (engineA_sameBd_append hbd0 (engineA_sameBd_refl _))
      (engineA_sameBd_symm (engineD_C_move D.o (D.pt k) (toE6.symm (D.base z)) (toE6.symm (D.baseL i w))
        (D.pt i) (D.pt m)))
  · have e1 := engineA_triInt_eq D.F t2
    have e2 := engineA_triInt_eq D.F t1
    have hpi : toE6 (D.pt i) = D.b i := by simp [pt]
    have hpk : toE6 (D.pt k) = D.b k := by simp [pt]
    rw [hpk, hG, hG] at e1
    rw [hpi, toE6.apply_symm_apply, toE6.apply_symm_apply] at e2
    have e3 := dq_triInt_sigma hF2 (D.pt i) (toE6.symm (D.base z)) (toE6.symm (D.baseL i w))
    have e4 := engineA_lineInt_symm (D.A k) (M (D.baseL i w) + b0) (M (D.base z) + b0)
    have e5 : plInt D.F [(1, D.pt k, sigma (toE6.symm (D.baseL i w)), sigma (toE6.symm (D.base z))),
        (1, sigma (D.pt i), sigma (toE6.symm (D.base z)), sigma (toE6.symm (D.baseL i w)))] =
        engineA_lineInt (D.A k) (M (D.baseL i w) + b0) (M (D.base z) + b0) -
          engineA_lineInt (D.A i) (D.base z) (D.baseL i w) := by
      simp only [plInt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      have e1' : triInt D.F (D.pt k) (sigma (toE6.symm (D.baseL i w))) (sigma (toE6.symm (D.base z))) =
          engineA_lineInt (D.A k) (M (D.baseL i w) + b0) (M (D.base z) + b0) := e1
      have e2' : triInt D.F (D.pt i) (toE6.symm (D.base z)) (toE6.symm (D.baseL i w)) =
          engineA_lineInt (D.A i) (D.base z) (D.baseL i w) := e2
      rw [e3, e1', e2']; ring
    rw [engineA_plInt_append, e5, D.fib_add_ev]
    unfold ψD
    push_cast
    rw [e4]
    field_simp
    ring

end EngineAData
end EinsteinSmallDiameter.Construction.PrequantumCert
