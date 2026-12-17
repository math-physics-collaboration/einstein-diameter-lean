import EinsteinSmallDiameter.Construction.PrequantumLiftAux0

/-!
# The twisted deck lemma (helpers for `deckG_flat` of `PrequantumLift.lean`)

The analogue of `deck_flat` (`PrequantumEngineADeck.lean`) for the twisted relation `RelG`: the deck map
`φ_G w = e(G(base_i w) + τ_j, fib w + c + ψ_G(base_i w))` with `G = toE6 ∘ g ∘ toE6.symm` affine and
`ψ_G(y) = (1/g_s)(L(A_i; y₀, y) − L(A_j; G y₀, G y))` (a primitive of `g^*A_j` is `y ↦ L(A_j; G y₀, G y)`).
-/

open scoped ContDiff Manifold Topology

namespace EinsteinSmallDiameter.Construction.PrequantumCert

open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction

/-- Move of the middle point in the twisted cone: `Cg(y) ≡ Cg(y₀) + g•T(p, y, y₀) + T(q, g y₀, g y)`. -/
theorem engineL_Cg_move (o : H) (g : Equiv.Perm H) (p y0 y q : H) :
    (engineL_Cg o g p y q).SameBd
      (engineL_Cg o g p y0 q ++ [(1, g p, g y, g y0), (1, q, g y0, g y)]) := by
  intro x z
  simp only [engineL_Cg, List.cons_append, List.nil_append, engineA_edgeCoeff_cons, engineA_edgeCoeff_nil]
  linear_combination (-1) * engineA_e_swap (g y) (g y0) x z + engineA_e_swap q (g y) x z - engineA_e_swap q (g y0) x z

theorem engineL_e67_eq' {u : E7} {x : E6} {t : ℝ} (h1 : engineA_fstL u = x) (h2 : engineA_sndL u = t) :
    u = engineA_e67 (x, t) := by
  apply engineA_e67.symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]
  show (engineA_fstL u, engineA_sndL u) = (x, t)
  rw [h1, h2]

namespace EngineAData

variable (D : EngineAData) (M : E6 →L[ℝ] E6) (b0 : E6)

/-- The twisted transition phase `ψ_G(y) = (1/g_s)(L(A_i; y₀, y) − L(A_j; G y₀, G y))`, `G y = M y + b₀`. -/
noncomputable def ψG (i j : ℕ) (y0 y : E6) : ℝ :=
  (1 / D.gs) * (engineA_lineInt (D.A i) y0 y - engineA_lineInt (D.A j) (M y0 + b0) (M y + b0))

/-- The domain `{y ∈ B_i : G y ∈ B_j}`. -/
noncomputable def BG (i j : ℕ) : Set E6 :=
  Metric.ball (D.b i) (D.r i) ∩ ((fun y => M y + b0) ⁻¹' Metric.ball (D.b j) (D.r j))

theorem isOpen_BG (i j : ℕ) : IsOpen (D.BG M b0 i j) :=
  Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage ((M.continuous).add continuous_const))

theorem convex_BG (i j : ℕ) : Convex ℝ (D.BG M b0 i j) := by
  have hM : Convex ℝ ((fun y => M y + b0) ⁻¹' Metric.ball (D.b j) (D.r j)) := by
    intro y hy y' hy' a c ha hc hac
    have := (convex_ball (D.b j) (D.r j)) hy hy' ha hc hac
    have e : M (a • y + c • y') + b0 = a • (M y + b0) + c • (M y' + b0) := by
      simp only [map_add, map_smul, smul_add]
      have : b0 = (a + c) • b0 := by rw [hac, one_smul]
      conv_lhs => rw [this]
      rw [add_smul]; abel
    show M (a • y + c • y') + b0 ∈ Metric.ball (D.b j) (D.r j)
    rw [e]; exact this
  exact (convex_ball _ _).inter hM

theorem ψG_contDiffOn (i j : ℕ) {y0 : E6} (h : y0 ∈ D.BG M b0 i j) :
    ContDiffOn ℝ ∞ (D.ψG M b0 i j y0) (D.BG M b0 i j) := by
  have h1 : ContDiffOn ℝ ∞ (engineA_lineInt (D.A i) y0) (Metric.ball (D.b i) (D.r i)) :=
    engineA_lineInt_contDiffOn ((convex_ball _ _).starConvex h.1) Metric.isOpen_ball (D.A_contDiffOn i)
  have h2 : ContDiffOn ℝ ∞ (engineA_lineInt (D.A j) (M y0 + b0)) (Metric.ball (D.b j) (D.r j)) :=
    engineA_lineInt_contDiffOn ((convex_ball _ _).starConvex h.2) Metric.isOpen_ball (D.A_contDiffOn j)
  have h3 : ContDiffOn ℝ ∞ (fun y => engineA_lineInt (D.A j) (M y0 + b0) (M y + b0)) (D.BG M b0 i j) :=
    h2.comp ((M.contDiff.add contDiff_const).contDiffOn) (fun y (hy : y ∈ D.BG M b0 i j) => hy.2)
  exact contDiffOn_const.mul ((h1.mono (fun y (hy : y ∈ D.BG M b0 i j) => hy.1)).sub h3)

theorem ψG_self (i j : ℕ) (y0 : E6) : D.ψG M b0 i j y0 y0 = 0 := by
  simp [ψG, engineA_lineInt_self]

theorem ψG_fderiv (i j : ℕ) {y0 : E6} (h : y0 ∈ D.BG M b0 i j) (u : E6) :
    fderiv ℝ (D.ψG M b0 i j y0) y0 u =
      (1 / D.gs) * (D.A i y0 ![u] - D.A j (M y0 + b0) ![M u]) := by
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
  have hh : HasFDerivAt (D.ψG M b0 i j y0)
      ((1 / D.gs) • (fderiv ℝ (engineA_lineInt (D.A i) y0) y0 -
        (fderiv ℝ (engineA_lineInt (D.A j) (M y0 + b0)) (M y0 + b0)).comp M)) y0 :=
    (hi.hasFDerivAt.sub hj').const_mul (1 / D.gs)
  rw [hh.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul]
  rw [e1, e2]


/-- The twisted deck map `φ_G w = e(G(base_i w) + τ_j, fib w + c + ψ_G(base_i w))`. -/
noncomputable def φG (i j : ℕ) (y0 : E6) (c : ℝ) (w : E7) : E7 :=
  engineA_e67 (M (D.baseL i w) + b0 + D.τ j, engineA_sndL w + c + D.ψG M b0 i j y0 (D.baseL i w))

theorem fstL_φG (i j : ℕ) (y0 : E6) (c : ℝ) (w : E7) :
    engineA_fstL (D.φG M b0 i j y0 c w) = M (D.baseL i w) + b0 + D.τ j := by
  simp [φG, fstL_e67]

theorem sndL_φG (i j : ℕ) (y0 : E6) (c : ℝ) (w : E7) :
    engineA_sndL (D.φG M b0 i j y0 c w) = engineA_sndL w + c + D.ψG M b0 i j y0 (D.baseL i w) := by
  simp [φG, sndL_e67]

theorem baseL_φG (i j : ℕ) (y0 : E6) (c : ℝ) (w : E7) :
    D.baseL j (D.φG M b0 i j y0 c w) = M (D.baseL i w) + b0 := by
  simp only [baseL, fstL_φG]; abel

theorem φG_mem_W {i j : ℕ} {y0 : E6} {c : ℝ} {w : E7} (h : M (D.baseL i w) + b0 ∈ Metric.ball (D.b j) (D.r j)) :
    D.φG M b0 i j y0 c w ∈ D.W j := by
  show D.baseL j (D.φG M b0 i j y0 c w) ∈ Metric.ball (D.b j) (D.r j)
  rw [D.baseL_φG]; exact h

theorem φG_self {z z' : E7} {i j : ℕ} (hz : z ∈ D.W i) (hz' : z' ∈ D.W j)
    (hb : D.base z' = M (D.base z) + b0) :
    D.φG M b0 i j (D.base z) (D.fib z' - D.fib z) z = z' := by
  have hi := D.idx_eq hz
  have hj := D.idx_eq hz'
  have hbz : D.base z = D.baseL i z := D.base_eq_baseL hz
  have hbz' : D.base z' = D.baseL j z' := D.base_eq_baseL hz'
  have hψ : D.ψG M b0 i j (D.base z) (D.baseL i z) = 0 := by
    rw [← hbz]; exact D.ψG_self M b0 _ _ _
  unfold φG
  symm
  apply engineL_e67_eq'
  · have : engineA_fstL z' = D.baseL j z' + D.τ j := by simp [baseL]
    rw [this, ← hbz', hb, hbz]
  · rw [hψ]; simp only [fib]; ring

theorem φG_contDiffAt {i j : ℕ} {y0 : E6} (c : ℝ) (hy : y0 ∈ D.BG M b0 i j) {z : E7}
    (hz : D.baseL i z ∈ D.BG M b0 i j) : ContDiffAt ℝ ∞ (D.φG M b0 i j y0 c) z := by
  have hψ : ContDiffAt ℝ ∞ (D.ψG M b0 i j y0) (D.baseL i z) :=
    (D.ψG_contDiffOn M b0 i j hy).contDiffAt ((D.isOpen_BG M b0 i j).mem_nhds hz)
  unfold φG
  refine engineA_e67.contDiff.contDiffAt.comp z (ContDiffAt.prodMk ?_ ?_)
  · exact (((M.contDiff.contDiffAt).comp z (D.baseL_contDiff i).contDiffAt).add contDiffAt_const).add contDiffAt_const
  · exact ((engineA_sndL.contDiff.contDiffAt.add contDiffAt_const).add (hψ.comp z (D.baseL_contDiff i).contDiffAt))

theorem φG_fderiv {i j : ℕ} {y0 : E6} (c : ℝ) (hy : y0 ∈ D.BG M b0 i j) {z : E7}
    (hz : D.baseL i z = y0) (v : E7) :
    fderiv ℝ (D.φG M b0 i j y0 c) z v = engineA_e67 (M (engineA_fstL v),
      engineA_sndL v + (1 / D.gs) * (D.A i y0 ![engineA_fstL v] - D.A j (M y0 + b0) ![M (engineA_fstL v)])) := by
  have hψ : ContDiffAt ℝ ∞ (D.ψG M b0 i j y0) (D.baseL i z) :=
    (D.ψG_contDiffOn M b0 i j hy).contDiffAt ((D.isOpen_BG M b0 i j).mem_nhds (hz ▸ hy))
  have hb : HasFDerivAt (D.baseL i) engineA_fstL z := D.hasFDerivAt_baseL i z
  have h1 : HasFDerivAt (fun w => M (D.baseL i w) + b0 + D.τ j) (M.comp engineA_fstL) z :=
    ((M.hasFDerivAt.comp z hb).add_const b0).add_const (D.τ j)
  have h2 : HasFDerivAt (fun w => engineA_sndL w + c + D.ψG M b0 i j y0 (D.baseL i w))
      (engineA_sndL + (fderiv ℝ (D.ψG M b0 i j y0) (D.baseL i z)).comp engineA_fstL) z :=
    (engineA_sndL.hasFDerivAt.add_const c).add ((hψ.differentiableAt (by simp)).hasFDerivAt.comp z hb)
  have h3 := engineA_e67.hasFDerivAt.comp z (h1.prodMk h2)
  have h4 : HasFDerivAt (D.φG M b0 i j y0 c) _ z := h3
  rw [h4.fderiv]
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply]
  rw [hz, D.ψG_fderiv M b0 i j hy]
  rfl

/-- The twisted deck map respects the twisted relation. -/
theorem relG_φG {g : Equiv.Perm H} (hg : g ∈ Pi) (hinv : FormPiInvariant D.F)
    (hG : ∀ y : E6, toE6 (g (toE6.symm y)) = M y + b0)
    {z z' : E7} {i j : ℕ} (hz : z ∈ D.W i) (hz' : z' ∈ D.W j) (h : D.RelG g z z')
    {w : E7} (hw : w ∈ D.W i) (hwB : D.baseL i w ∈ D.BG M b0 i j) :
    D.RelG g w (D.φG M b0 i j (D.base z) (D.fib z' - D.fib z) w) := by
  obtain ⟨hb, S, hS, hbd, n, hn⟩ := h
  have hi := D.idx_eq hz
  have hj := D.idx_eq hz'
  have hwj : D.φG M b0 i j (D.base z) (D.fib z' - D.fib z) w ∈ D.W j := D.φG_mem_W M b0 hwB.2
  have hiw : D.idx w = i := D.idx_eq hw
  have hjw := D.idx_eq hwj
  have hbw : D.base w = D.baseL i w := D.base_eq_baseL hw
  have hbφ : D.base (D.φG M b0 i j (D.base z) (D.fib z' - D.fib z) w) = M (D.baseL i w) + b0 := by
    rw [D.base_eq_baseL hwj, D.baseL_φG]
  have hbz' : D.base z' = M (D.base z) + b0 := by
    have := congrArg toE6 hb
    rw [toE6.apply_symm_apply, hG] at this
    exact this
  have hy0i : D.base z ∈ Metric.ball (D.b i) (D.r i) := by
    have := D.base_mem (Set.mem_iUnion.mpr ⟨i, hz⟩); rwa [hi] at this
  have hci : toE6 (D.pt i) ∈ Metric.ball (D.b i) (D.r i) := by simp [pt, (D.hr i).1]
  have hcj : toE6 (D.pt j) ∈ Metric.ball (D.b j) (D.r j) := by simp [pt, (D.hr j).1]
  have hyi : toE6 (toE6.symm (D.baseL i w)) ∈ Metric.ball (D.b i) (D.r i) := by simpa using hwB.1
  have hy0i' : toE6 (toE6.symm (D.base z)) ∈ Metric.ball (D.b i) (D.r i) := by simpa using hy0i
  have hy0j : M (D.base z) + b0 ∈ Metric.ball (D.b j) (D.r j) := by
    rw [← hbz']
    have := D.base_mem (Set.mem_iUnion.mpr ⟨j, hz'⟩); rwa [hj] at this
  have t1 := engineA_triSet_sub_Hcirc (D.hball i) hci hyi hy0i'
  have hgy : toE6 (g (toE6.symm (D.baseL i w))) = M (D.baseL i w) + b0 := hG _
  have hgy0 : toE6 (g (toE6.symm (D.base z))) = M (D.base z) + b0 := hG _
  have t2 := engineA_triSet_sub_Hcirc (D.hball j) hcj
    (show toE6 (g (toE6.symm (D.base z))) ∈ _ by rw [hgy0]; exact hy0j)
    (show toE6 (g (toE6.symm (D.baseL i w))) ∈ _ by rw [hgy]; exact hwB.2)
  have hM1 : Chain2.InHcirc [(1, g (D.pt i), g (toE6.symm (D.baseL i w)), g (toE6.symm (D.base z)))] := by
    have := engineL_inHcirc_act hg (S := [(1, D.pt i, toE6.symm (D.baseL i w), toE6.symm (D.base z))])
      (by intro T hT; simp only [List.mem_singleton] at hT; subst hT; exact t1)
    simpa [Chain2.act] using this
  have hM : Chain2.InHcirc [(1, g (D.pt i), g (toE6.symm (D.baseL i w)), g (toE6.symm (D.base z))),
      (1, D.pt j, g (toE6.symm (D.base z)), g (toE6.symm (D.baseL i w)))] := by
    intro T hT
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl
    · exact hM1 _ (by simp)
    · exact t2
  rw [hi, hj] at hbd
  refine ⟨by rw [hbw, hbφ, ← hgy, toE6.symm_apply_apply], S ++ [(1, g (D.pt i), g (toE6.symm (D.baseL i w)),
      g (toE6.symm (D.base z))), (1, D.pt j, g (toE6.symm (D.base z)), g (toE6.symm (D.baseL i w)))],
    inHcirc_append hS hM, ?_, n, ?_⟩
  · rw [hiw, hjw, hbw]
    refine engineA_sameBd_trans (engineA_sameBd_append hbd (engineA_sameBd_refl _))
      (engineA_sameBd_symm ?_)
    have := engineL_Cg_move D.o g (D.pt i) (toE6.symm (D.base z)) (toE6.symm (D.baseL i w)) (D.pt j)
    exact this
  · have e1 := engineA_triInt_eq D.F t1
    have e2 := engineA_triInt_eq D.F t2
    simp only [toE6.apply_symm_apply] at e1 e2
    have hpi : toE6 (D.pt i) = D.b i := by simp [pt]
    have hpj : toE6 (D.pt j) = D.b j := by simp [pt]
    rw [hpi] at e1
    rw [hpj, hgy0, hgy] at e2
    have e3 := engineA_lineInt_symm (D.A i) (D.baseL i w) (D.base z)
    have e0 := triInt_act hinv hg (D.pt i) (toE6.symm (D.baseL i w)) (toE6.symm (D.base z))
    have e4 : plInt D.F [(1, g (D.pt i), g (toE6.symm (D.baseL i w)), g (toE6.symm (D.base z))),
        (1, D.pt j, g (toE6.symm (D.base z)), g (toE6.symm (D.baseL i w)))] =
        - engineA_lineInt (D.A i) (D.base z) (D.baseL i w) +
          engineA_lineInt (D.A j) (M (D.base z) + b0) (M (D.baseL i w) + b0) := by
      simp only [plInt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [e0]
      have e1' : triInt D.F (D.pt i) (toE6.symm (D.baseL i w)) (toE6.symm (D.base z)) =
          engineA_lineInt (D.A i) (D.baseL i w) (D.base z) := e1
      have e2' : triInt D.F (D.pt j) (g (toE6.symm (D.base z))) (g (toE6.symm (D.baseL i w))) =
          engineA_lineInt (D.A j) (M (D.base z) + b0) (M (D.baseL i w) + b0) := e2
      rw [e1', e2', e3]
      simp
    rw [engineA_plInt_append, e4]
    have hs := D.sndL_φG M b0 i j (D.base z) (D.fib z' - D.fib z) w
    have hf : D.fib (D.φG M b0 i j (D.base z) (D.fib z' - D.fib z) w) - D.fib w =
        (D.fib z' - D.fib z) + D.ψG M b0 i j (D.base z) (D.baseL i w) := by
      have h1 : D.fib (D.φG M b0 i j (D.base z) (D.fib z' - D.fib z) w) =
          engineA_sndL (D.φG M b0 i j (D.base z) (D.fib z' - D.fib z) w) := rfl
      have h2 : D.fib w = engineA_sndL w := rfl
      rw [h1, h2, hs]; ring
    unfold ψG at hf
    linear_combination hf + hn

/-- **Twisted deck lemma (flat)** (proof of `deckG_flat` of `PrequantumLift.lean`). -/
theorem deckG_flat_aux (hinv : FormPiInvariant D.F) {g : Equiv.Perm H} (hg : g ∈ Pi) {z z' : E7}
    (hz : z ∈ D.Qset) (hz' : z' ∈ D.Qset) (h : D.RelG g z z') :
    ∃ φ : E7 → E7, ContDiffAt ℝ ∞ φ z ∧ φ z = z' ∧
      (∀ᶠ w in 𝓝 z, w ∈ D.Qset ∧ φ w ∈ D.Qset ∧ D.RelG g w (φ w)) ∧
      ∀ v : E7, D.θ0 z' ![fderiv ℝ φ z v] = D.θ0 z ![v] := by
  obtain ⟨M, b0, hz0, -⟩ := actPihat_mfderiv ⟨g, Pi_le_Pihat hg⟩
  have hG : ∀ y : E6, toE6 (g (toE6.symm y)) = M y + b0 := fun y => by
    have := hz0 (toE6.symm y)
    rwa [toE6.apply_symm_apply] at this
  have hzW := D.mem_W_idx hz
  have hz'W := D.mem_W_idx hz'
  set i := D.idx z with hi
  set j := D.idx z' with hj
  have hbz : D.base z = D.baseL i z := D.base_eq_baseL hzW
  have hbz' : D.base z' = M (D.base z) + b0 := by
    have := congrArg toE6 h.1
    rw [toE6.apply_symm_apply, hG] at this
    exact this
  have hyB : D.base z ∈ D.BG M b0 i j :=
    ⟨D.base_mem hz, by show M (D.base z) + b0 ∈ Metric.ball (D.b j) (D.r j); rw [← hbz']; exact D.base_mem hz'⟩
  refine ⟨D.φG M b0 i j (D.base z) (D.fib z' - D.fib z),
    D.φG_contDiffAt M b0 _ hyB (by rw [← hbz]; exact hyB), D.φG_self M b0 hzW hz'W hbz', ?_, ?_⟩
  · have hN : {w : E7 | w ∈ D.W i ∧ D.baseL i w ∈ D.BG M b0 i j} ∈ 𝓝 z := by
      refine ((D.isOpen_W i).inter ((D.isOpen_BG M b0 i j).preimage
        (engineA_fstL.continuous.sub continuous_const))).mem_nhds ⟨hzW, ?_⟩
      show D.baseL i z ∈ D.BG M b0 i j
      rw [← hbz]; exact hyB
    filter_upwards [hN] with w hw
    exact ⟨Set.mem_iUnion.mpr ⟨i, hw.1⟩, Set.mem_iUnion.mpr ⟨j, D.φG_mem_W M b0 hw.2.2⟩,
      D.relG_φG M b0 hg hinv hG hzW hz'W h hw.1 hw.2⟩
  · intro v
    rw [D.φG_fderiv M b0 _ hyB hbz.symm v, D.θ0_apply z', D.θ0_apply z, hbz']
    simp only [fstL_e67, sndL_e67]
    have hg0 : D.gs ≠ 0 := D.hgs.ne'
    field_simp
    ring

end EngineAData
end EinsteinSmallDiameter.Construction.PrequantumCert
