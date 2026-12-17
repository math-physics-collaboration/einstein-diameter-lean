import EinsteinSmallDiameter.Construction.PrequantumEngineATot

/-!
# Lemma A, the connection form on `Q` and the deck maps

`θ0 z = g_s · d(phase) + A_{b_i}(base z) ∘ d(base)` on piece `i` (a flat 1-form on `E7`), the vertical translations
`z ↦ z + t·e(0,1)` (which become the circle action), the flat curvature identity `dθ0 = ω(base) ∘ (d base, d base)`
and the deck lemma: identified points are related by local smooth maps preserving `θ0`.
-/

open scoped ContDiff Manifold Topology

namespace EinsteinSmallDiameter.Construction.PrequantumCert

open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction

theorem engineA_fstL_ev : engineA_fstL engineA_ev = 0 := by
  simp [engineA_fstL, engineA_ev]

theorem engineA_sndL_ev : engineA_sndL engineA_ev = 1 := by
  simp [engineA_sndL, engineA_ev]

theorem engineA_fstL_add_ev (z : E7) (t : ℝ) : engineA_fstL (z + t • engineA_ev) = engineA_fstL z := by
  simp [map_add, map_smul, engineA_fstL_ev]

/-- Auxiliary lemma for the deck lemma `deck_flat` (line integrals, `engineA_lineInt`). -/
theorem engineA_lineInt_contDiffOn {α : E6 → E6 [⋀^Fin 1]→L[ℝ] ℝ} {s : Set E6} {x0 : E6}
    (hs : StarConvex ℝ x0 s) (hso : IsOpen s) (hα : ContDiffOn ℝ ∞ α s) :
    ContDiffOn ℝ ∞ (engineA_lineInt α x0) s :=
  (ContinuousAlternatingMap.apply ℝ E6 ℝ (![] : Fin 0 → E6)).contDiff.comp_contDiffOn
    (hs.contDiffOn_poincareHomotopy hso hα)

/-- Auxiliary lemma for the deck lemma `deck_flat` (line integrals, `engineA_lineInt`). -/
theorem engineA_lineInt_self (α : E6 → E6 [⋀^Fin 1]→L[ℝ] ℝ) (x0 : E6) : engineA_lineInt α x0 x0 = 0 := by
  simp [engineA_lineInt]

/-- Auxiliary lemma for the deck lemma `deck_flat` (line integrals, `engineA_lineInt`). -/
theorem engineA_lineInt_fderiv_center {α : E6 → E6 [⋀^Fin 1]→L[ℝ] ℝ} {s : Set E6} {x0 : E6}
    (hs : StarConvex ℝ x0 s) (hso : IsOpen s) (hα : ContDiffOn ℝ ∞ α s) (hx0 : x0 ∈ s) (u : E6) :
    fderiv ℝ (engineA_lineInt α x0) x0 u = α x0 ![u] := by
  have hK : ContDiffOn ℝ ∞ (TauCeti.poincareHomotopy x0 α) s := hs.contDiffOn_poincareHomotopy hso hα
  have hKd : DifferentiableAt ℝ (TauCeti.poincareHomotopy x0 α) x0 :=
    (hK.contDiffAt (hso.mem_nhds hx0)).differentiableAt (by simp)
  have h := hs.extDeriv_poincareHomotopy_add_poincareHomotopy_extDeriv hso (hα.of_le (by simp)) hx0
  rw [TauCeti.poincareHomotopy_self, add_zero] at h
  have h2 : extDeriv (TauCeti.poincareHomotopy x0 α) x0 ![u] =
      fderiv ℝ (TauCeti.poincareHomotopy x0 α) x0 u ![] := TauCeti.extDeriv_apply_fin_one x0 u
  rw [h] at h2
  have h3 : HasFDerivAt (engineA_lineInt α x0)
      ((ContinuousAlternatingMap.apply ℝ E6 ℝ (![] : Fin 0 → E6)).comp
        (fderiv ℝ (TauCeti.poincareHomotopy x0 α) x0)) x0 :=
    (ContinuousAlternatingMap.apply ℝ E6 ℝ (![] : Fin 0 → E6)).hasFDerivAt.comp x0 hKd.hasFDerivAt
  rw [h3.fderiv]
  simpa using h2.symm


namespace EngineAData

variable (D : EngineAData)

/-- The radial primitive of `F'` centred at the centre of piece `i`. -/
noncomputable def A (i : ℕ) : E6 → E6 [⋀^Fin 1]→L[ℝ] ℝ := engineA_prim D.F (D.b i)

/-- **The connection form on `Q`** (flat): `θ0 z = g_s · d(phase) + A_{b_i}(base z) ∘ d(base)`, `i = idx z`. -/
noncomputable def θ0 (z : E7) : E7 [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1)
    (D.gs • engineA_sndL + ((ContinuousAlternatingMap.ofSubsingleton ℝ E6 ℝ (0 : Fin 1)).symm
      (D.A (D.idx z) (D.base z))).comp engineA_fstL)

theorem W_add_ev (i : ℕ) (z : E7) (t : ℝ) : z + t • engineA_ev ∈ D.W i ↔ z ∈ D.W i := by
  simp only [W, Set.mem_setOf_eq, engineA_fstL_add_ev]

theorem idx_add_ev (z : E7) (t : ℝ) : D.idx (z + t • engineA_ev) = D.idx z := by
  by_cases h : ∃ i, z ∈ D.W i
  · obtain ⟨i, hi⟩ := h
    rw [D.idx_eq hi, D.idx_eq ((D.W_add_ev i z t).2 hi)]
  · have h' : ¬ ∃ i, z + t • engineA_ev ∈ D.W i := fun ⟨i, hi⟩ => h ⟨i, (D.W_add_ev i z t).1 hi⟩
    rw [idx, dif_neg h', idx, dif_neg h]

theorem Qset_add_ev (z : E7) (t : ℝ) : z + t • engineA_ev ∈ D.Qset ↔ z ∈ D.Qset := by
  simp only [Qset, Set.mem_iUnion, W_add_ev]

theorem base_add_ev (z : E7) (t : ℝ) : D.base (z + t • engineA_ev) = D.base z := by
  simp only [base, idx_add_ev, engineA_fstL_add_ev]

theorem fib_add_ev (z : E7) (t : ℝ) : D.fib (z + t • engineA_ev) = D.fib z + t := by
  simp [fib, map_add, map_smul, engineA_sndL_ev]

theorem θ0_add_ev (z : E7) (t : ℝ) : D.θ0 (z + t • engineA_ev) = D.θ0 z := by
  simp only [θ0, idx_add_ev, base_add_ev]

/-- `θ0` takes the value `g_s` on the vertical vector. -/
theorem θ0_ev (z : E7) : D.θ0 z ![engineA_ev] = D.gs := by
  simp [θ0, engineA_sndL_ev, engineA_fstL_ev]
  exact (D.A (D.idx z) (D.base z)).map_zero

/-- The relation is invariant under simultaneous vertical translation. -/
theorem rel_add_ev {z z' : E7} (t : ℝ) (h : D.Rel z z') :
    D.Rel (z + t • engineA_ev) (z' + t • engineA_ev) := by
  obtain ⟨hb, S, hS, hbd, n, hn⟩ := h
  refine ⟨by rw [base_add_ev, base_add_ev, hb], S, hS, ?_, n, ?_⟩
  · rw [idx_add_ev, idx_add_ev, base_add_ev]; exact hbd
  · rw [fib_add_ev, fib_add_ev]; linarith

/-- Translating by a multiple of `2π` stays in the class. -/
theorem rel_add_two_pi (z : E7) (n : ℤ) : D.Rel z (z + (2 * Real.pi * n) • engineA_ev) := by
  refine ⟨(D.base_add_ev z _).symm, [], fun T hT => by simp at hT, ?_, n, ?_⟩
  · intro x y
    rw [engineA_edgeCoeff_nil, idx_add_ev, engineA_C_self_closed]
  · rw [fib_add_ev, plInt_nil]; ring

/-- constant part of `θ0` on a piece. -/
noncomputable def θ0c : E7 [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1) (D.gs • engineA_sndL)

/-- the local base coordinate of piece `i` -/
noncomputable def baseL (i : ℕ) (z : E7) : E6 := engineA_fstL z - D.τ i

/-- the local expression of `θ0` on piece `i`. -/
noncomputable def θ0loc (i : ℕ) (z : E7) : E7 [⋀^Fin 1]→L[ℝ] ℝ :=
  D.θ0c + (D.A i (D.baseL i z)).compContinuousLinearMap engineA_fstL

theorem θ0_eq_of_mem {i : ℕ} {z : E7} (hz : z ∈ D.W i) : D.θ0 z = D.θ0loc i z := by
  have h1 : D.idx z = i := D.idx_eq hz
  have h2 : D.base z = D.baseL i z := by rw [base, h1]; rfl
  ext v
  simp [θ0, θ0loc, θ0c, h1, h2]
  congr 1
  funext x
  rw [Subsingleton.elim x 0]
  rfl

theorem θ0_eventuallyEq {i : ℕ} {z : E7} (hz : z ∈ D.W i) : D.θ0 =ᶠ[𝓝 z] D.θ0loc i :=
  Filter.eventually_of_mem ((D.isOpen_W i).mem_nhds hz) fun _ hw => D.θ0_eq_of_mem hw

theorem A_contDiffOn (i : ℕ) : ContDiffOn ℝ ∞ (D.A i) (Metric.ball (D.b i) (D.r i)) :=
  (convex_ball (D.b i) (D.r i)).starConvex (Metric.mem_ball_self (D.hr i).1) |>.contDiffOn_poincareHomotopy
    Metric.isOpen_ball ((engineA_flat_contDiffOn D.F).mono (D.hball i))

theorem baseL_contDiff (i : ℕ) : ContDiff ℝ ∞ (D.baseL i) :=
  engineA_fstL.contDiff.sub contDiff_const

theorem θ0loc_contDiffAt {i : ℕ} {z : E7} (hz : z ∈ D.W i) : ContDiffAt ℝ ∞ (D.θ0loc i) z := by
  have hA : ContDiffAt ℝ ∞ (D.A i) (D.baseL i z) :=
    (D.A_contDiffOn i).contDiffAt (Metric.isOpen_ball.mem_nhds hz)
  have := (ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin 1) (F := ℝ)
    engineA_fstL).contDiff.contDiffAt.comp z (hA.comp z (D.baseL_contDiff i).contDiffAt)
  exact contDiffAt_const.add this

theorem hasFDerivAt_baseL (i : ℕ) (z : E7) : HasFDerivAt (D.baseL i) engineA_fstL z :=
  engineA_fstL.hasFDerivAt.sub_const _


/-- **Lemma (smoothness of `θ0`).** `θ0` is `C^∞` on `Q`.

Proof plan: on the open piece `W i`, `idx = i` (`idx_eq`), so `θ0 = ofSubsingleton (g_s • sndL + (ofSubsingleton.symm
(A_{b_i} (fstL z − τ_i))).comp fstL)`; `A_{b_i}` is `C^∞` on the ball (`StarConvex.contDiffOn_poincareHomotopy`
with `engineA_flat_contDiffOn`, the ball is convex, open and inside `U6`), composition with the affine map
`z ↦ fstL z − τ_i` and with the continuous linear (equivalence) maps `ofSubsingleton`, `.comp fstL`
(`ContinuousLinearMap.compL`-type bounded bilinear maps) is `C^∞`; `ContDiffOn` is local
(`contDiffOn_of_locally_contDiffOn`). -/
theorem θ0_contDiffOn : ContDiffOn ℝ ∞ D.θ0 D.Qset := by
  intro z hz
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
  exact (((D.θ0loc_contDiffAt hi).congr_of_eventuallyEq (D.θ0_eventuallyEq hi))).contDiffWithinAt


/-- **Lemma (flat curvature).** On `Q`, `dθ0 = ω(base) ∘ (d base, d base)` where `ω = engineA_flat F'`.

Proof plan: near `z ∈ W i`, `θ0` equals `ofSubsingleton (g_s • sndL) + (A_{b_i} ∘ a_i).compContinuousLinearMap fstL`
with `a_i(z) = fstL z − τ_i` affine (`Filter.EventuallyEq.extDeriv_eq`); the first term is constant (`extDeriv` of a
constant is `0`); the second is the pull-back of `A_{b_i}` by an affine map with linear part `fstL`, whose `extDeriv`
is `(extDeriv A_{b_i} (base z)).compContinuousLinearMap fstL` (chain rule `fderiv_comp`,
`extDeriv_apply`, `ContinuousAlternatingMap.alternatizeUncurryFin` naturality; Tau Ceti may have
`extDeriv_pullback`/`extDeriv_compContinuousLinearMap`); finally `extDeriv A_{b_i} = ω` on the ball
(`StarConvex.extDeriv_poincareHomotopy` with `engineA_flat_closed D.hclosed`). -/
theorem extDeriv_θ0 {z : E7} (hz : z ∈ D.Qset) :
    extDeriv D.θ0 z = (engineA_flat D.F (D.base z)).compContinuousLinearMap engineA_fstL := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
  have hb : D.base z = D.baseL i z := by rw [base, D.idx_eq hi]; rfl
  rw [(D.θ0_eventuallyEq hi).extDeriv_eq, hb]
  have hmem : D.baseL i z ∈ Metric.ball (D.b i) (D.r i) := hi
  have hAd : DifferentiableAt ℝ (D.A i) (D.baseL i z) :=
    ((D.A_contDiffOn i).contDiffAt (Metric.isOpen_ball.mem_nhds hmem)).differentiableAt (by simp)
  have hp := extDeriv_pullback (r := ∞) hAd
    (D.baseL_contDiff i).contDiffAt (by simp)
  have hfd : fderiv ℝ (D.baseL i) = fun _ => engineA_fstL := funext fun x => (D.hasFDerivAt_baseL i x).fderiv
  simp only [hfd] at hp
  have hc : extDeriv (D.A i) (D.baseL i z) = engineA_flat D.F (D.baseL i z) := by
    refine (convex_ball (D.b i) (D.r i)).starConvex (Metric.mem_ball_self (D.hr i).1) |>.extDeriv_poincareHomotopy
      Metric.isOpen_ball (((engineA_flat_contDiffOn D.F).mono (D.hball i)).of_le (by simp)) ?_ hmem
    exact fun y hy => engineA_flat_closed D.hclosed y (D.hball i hy)
  have hd1 : DifferentiableAt ℝ (fun _ : E7 => D.θ0c) z := differentiableAt_const _
  have hd2 : DifferentiableAt ℝ
      (fun w => (D.A i (D.baseL i w)).compContinuousLinearMap engineA_fstL) z :=
    (ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin 1) (F := ℝ)
      engineA_fstL).differentiableAt.comp z (hAd.comp z (D.hasFDerivAt_baseL i z).differentiableAt)
  have h0 : extDeriv (fun _ : E7 => D.θ0c) z = 0 := by
    ext v
    simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  show extDeriv (fun w => D.θ0c + (D.A i (D.baseL i w)).compContinuousLinearMap engineA_fstL) z = _
  rw [extDeriv_fun_add hd1 hd2, h0, zero_add, hp, hc]

/-- The overlap of two balls. -/
noncomputable def Bij (i j : ℕ) : Set E6 := Metric.ball (D.b i) (D.r i) ∩ Metric.ball (D.b j) (D.r j)

/-- Auxiliary lemma/definition for the deck lemma `deck_flat`. -/
theorem isOpen_Bij (i j : ℕ) : IsOpen (D.Bij i j) := Metric.isOpen_ball.inter Metric.isOpen_ball

/-- Auxiliary lemma/definition for the deck lemma `deck_flat`. -/
theorem starConvex_Bij {i j : ℕ} {y0 : E6} (h : y0 ∈ D.Bij i j) : StarConvex ℝ y0 (D.Bij i j) :=
  ((convex_ball _ _).inter (convex_ball _ _)).starConvex h

/-- The transition phase `ψ(y) = (1/g_s)(L(A_i; y₀, y) − L(A_j; y₀, y))`. -/
noncomputable def ψ (i j : ℕ) (y0 y : E6) : ℝ :=
  (1 / D.gs) * (engineA_lineInt (D.A i) y0 y - engineA_lineInt (D.A j) y0 y)

/-- Auxiliary lemma/definition for the deck lemma `deck_flat`. -/
theorem lineInt_A_contDiffOn (i j : ℕ) {y0 : E6} (h : y0 ∈ D.Bij i j) (k : ℕ) (hk : k = i ∨ k = j) :
    ContDiffOn ℝ ∞ (engineA_lineInt (D.A k) y0) (D.Bij i j) := by
  refine engineA_lineInt_contDiffOn (D.starConvex_Bij h) (D.isOpen_Bij i j) ?_
  rcases hk with rfl | rfl
  · exact (D.A_contDiffOn k).mono Set.inter_subset_left
  · exact (D.A_contDiffOn k).mono Set.inter_subset_right

/-- Auxiliary lemma/definition for the deck lemma `deck_flat`. -/
theorem ψ_contDiffOn (i j : ℕ) {y0 : E6} (h : y0 ∈ D.Bij i j) :
    ContDiffOn ℝ ∞ (D.ψ i j y0) (D.Bij i j) :=
  contDiffOn_const.mul ((D.lineInt_A_contDiffOn i j h i (Or.inl rfl)).sub
    (D.lineInt_A_contDiffOn i j h j (Or.inr rfl)))

/-- Auxiliary lemma/definition for the deck lemma `deck_flat`. -/
theorem ψ_self (i j : ℕ) (y0 : E6) : D.ψ i j y0 y0 = 0 := by
  simp [ψ, engineA_lineInt_self]

/-- Auxiliary lemma/definition for the deck lemma `deck_flat`. -/
theorem ψ_fderiv (i j : ℕ) {y0 : E6} (h : y0 ∈ D.Bij i j) (u : E6) :
    fderiv ℝ (D.ψ i j y0) y0 u =
      (1 / D.gs) * (D.A i y0 ![u] - D.A j y0 ![u]) := by
  have hd : ∀ k, (k = i ∨ k = j) → DifferentiableAt ℝ (engineA_lineInt (D.A k) y0) y0 := fun k hk =>
    ((D.lineInt_A_contDiffOn i j h k hk).contDiffAt ((D.isOpen_Bij i j).mem_nhds h)).differentiableAt (by simp)
  have hAi : ContDiffOn ℝ ∞ (D.A i) (D.Bij i j) := (D.A_contDiffOn i).mono Set.inter_subset_left
  have hAj : ContDiffOn ℝ ∞ (D.A j) (D.Bij i j) := (D.A_contDiffOn j).mono Set.inter_subset_right
  have e1 := engineA_lineInt_fderiv_center (D.starConvex_Bij h) (D.isOpen_Bij i j) hAi h u
  have e2 := engineA_lineInt_fderiv_center (D.starConvex_Bij h) (D.isOpen_Bij i j) hAj h u
  unfold ψ
  have hh : HasFDerivAt (fun y => 1 / D.gs * (engineA_lineInt (D.A i) y0 y - engineA_lineInt (D.A j) y0 y))
      ((1 / D.gs) • (fderiv ℝ (engineA_lineInt (D.A i) y0) y0 - fderiv ℝ (engineA_lineInt (D.A j) y0) y0)) y0 :=
    (((hd i (Or.inl rfl)).hasFDerivAt.sub (hd j (Or.inr rfl)).hasFDerivAt).const_mul (1 / D.gs))
  rw [hh.fderiv]
  simp [e1, e2]

/-- Auxiliary lemma/definition for the deck lemma `deck_flat`. -/
theorem θ0_apply (z u : E7) :
    D.θ0 z ![u] = D.gs * engineA_sndL u + D.A (D.idx z) (D.base z) ![engineA_fstL u] := by
  simp [θ0]
  congr 1
  funext x
  rw [Subsingleton.elim x 0]
  rfl


/-- The deck map. -/
noncomputable def φ (i j : ℕ) (y0 : E6) (c : ℝ) (w : E7) : E7 :=
  w + engineA_e67 (D.τ j - D.τ i, c + D.ψ i j y0 (D.baseL i w))

/-- Auxiliary lemma/definition for the deck lemma `deck_flat`. -/
theorem fstL_e67 (p : E6 × ℝ) : engineA_fstL (engineA_e67 p) = p.1 := by
  simp [engineA_fstL]

/-- Auxiliary lemma/definition for the deck lemma `deck_flat`. -/
theorem sndL_e67 (p : E6 × ℝ) : engineA_sndL (engineA_e67 p) = p.2 := by
  simp [engineA_sndL]

/-- Auxiliary lemma/definition for the deck lemma `deck_flat`. -/
theorem fstL_φ (i j : ℕ) (y0 : E6) (c : ℝ) (w : E7) :
    engineA_fstL (D.φ i j y0 c w) = engineA_fstL w + (D.τ j - D.τ i) := by
  simp [φ, fstL_e67]

/-- Auxiliary lemma/definition for the deck lemma `deck_flat`. -/
theorem sndL_φ (i j : ℕ) (y0 : E6) (c : ℝ) (w : E7) :
    engineA_sndL (D.φ i j y0 c w) = engineA_sndL w + (c + D.ψ i j y0 (D.baseL i w)) := by
  simp [φ, sndL_e67]

/-- Auxiliary lemma/definition for the deck lemma `deck_flat`. -/
theorem baseL_φ (i j : ℕ) (y0 : E6) (c : ℝ) (w : E7) :
    D.baseL j (D.φ i j y0 c w) = D.baseL i w := by
  simp only [baseL, fstL_φ]; abel

/-- Auxiliary lemma/definition for the deck lemma `deck_flat`. -/
theorem φ_mem_W {i j : ℕ} {y0 : E6} {c : ℝ} {w : E7} (h : D.baseL i w ∈ Metric.ball (D.b j) (D.r j)) :
    D.φ i j y0 c w ∈ D.W j := by
  show D.baseL j (D.φ i j y0 c w) ∈ Metric.ball (D.b j) (D.r j)
  rw [D.baseL_φ]; exact h

/-- Auxiliary lemma/definition for the deck lemma `deck_flat`. -/
theorem e67_eq {z z' : E7} {x : E6} {t : ℝ} (h1 : engineA_fstL z' = engineA_fstL z + x)
    (h2 : engineA_sndL z' = engineA_sndL z + t) : z' = z + engineA_e67 (x, t) := by
  apply engineA_e67.symm.injective
  have e : ∀ u : E7, engineA_e67.symm u = (engineA_fstL u, engineA_sndL u) := fun u => rfl
  rw [map_add, e, e, ContinuousLinearEquiv.symm_apply_apply, h1, h2]
  rfl

/-- Auxiliary lemma/definition for the deck lemma `deck_flat`. -/
theorem φ_self {z z' : E7} {i j : ℕ} (hz : z ∈ D.W i) (hz' : z' ∈ D.W j)
    (hb : D.base z = D.base z') :
    D.φ i j (D.base z) (D.fib z' - D.fib z) z = z' := by
  have hi := D.idx_eq hz
  have hj := D.idx_eq hz'
  have hb' : D.baseL i z = D.baseL j z' := by
    have := hb; simp only [base, hi, hj] at this; exact this
  have hψ : D.ψ i j (D.base z) (D.baseL i z) = 0 := by
    have : D.base z = D.baseL i z := by simp only [base, hi]; rfl
    rw [this]; exact D.ψ_self _ _ _
  unfold φ
  symm
  apply e67_eq
  · have : engineA_fstL z' = D.baseL j z' + D.τ j := by simp [baseL]
    have h2 : engineA_fstL z = D.baseL i z + D.τ i := by simp [baseL]
    rw [this, ← hb', h2]; abel
  · rw [hψ]; simp [fib]


/-- Auxiliary lemma/definition for the deck lemma `deck_flat`. -/
theorem φ_contDiffAt {i j : ℕ} {y0 : E6} (c : ℝ) (hy : y0 ∈ D.Bij i j) {z : E7}
    (hz : D.baseL i z ∈ D.Bij i j) : ContDiffAt ℝ ∞ (D.φ i j y0 c) z := by
  have hψ : ContDiffAt ℝ ∞ (D.ψ i j y0) (D.baseL i z) :=
    (D.ψ_contDiffOn i j hy).contDiffAt ((D.isOpen_Bij i j).mem_nhds hz)
  unfold φ
  exact contDiffAt_id.add (engineA_e67.contDiff.contDiffAt.comp z
    (contDiffAt_const.prodMk (contDiffAt_const.add (hψ.comp z (D.baseL_contDiff i).contDiffAt))))

/-- Auxiliary lemma/definition for the deck lemma `deck_flat`. -/
theorem φ_fderiv {i j : ℕ} {y0 : E6} (c : ℝ) (hy : y0 ∈ D.Bij i j) {z : E7}
    (hz : D.baseL i z = y0) (v : E7) :
    fderiv ℝ (D.φ i j y0 c) z v =
      v + engineA_e67 (0, (1 / D.gs) * (D.A i y0 ![engineA_fstL v] - D.A j y0 ![engineA_fstL v])) := by
  have hψ : ContDiffAt ℝ ∞ (D.ψ i j y0) (D.baseL i z) :=
    (D.ψ_contDiffOn i j hy).contDiffAt ((D.isOpen_Bij i j).mem_nhds (hz ▸ hy))
  have h1 : HasFDerivAt (fun w => D.ψ i j y0 (D.baseL i w))
      ((fderiv ℝ (D.ψ i j y0) (D.baseL i z)).comp engineA_fstL) z :=
    (hψ.differentiableAt (by simp)).hasFDerivAt.comp z (D.hasFDerivAt_baseL i z)
  have h2 := (hasFDerivAt_const (D.τ j - D.τ i) z).prodMk (h1.const_add c)
  have h3 := (hasFDerivAt_id z).add (engineA_e67.hasFDerivAt.comp z h2)
  have h4 : HasFDerivAt (D.φ i j y0 c) _ z := h3
  rw [h4.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.coe_comp',
    Function.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.zero_apply]
  rw [hz, D.ψ_fderiv i j hy]
  rfl


/-- On a piece, `base` is the local base coordinate. -/
theorem base_eq_baseL {i : ℕ} {z : E7} (hz : z ∈ D.W i) : D.base z = D.baseL i z := by
  rw [base, D.idx_eq hz]; rfl

/-- Auxiliary lemma/definition for the deck lemma `deck_flat`. -/
theorem rel_φ {z z' : E7} {i j : ℕ} (hz : z ∈ D.W i) (hz' : z' ∈ D.W j) (h : D.Rel z z')
    {w : E7} (hw : w ∈ D.W i) (hwB : D.baseL i w ∈ D.Bij i j) :
    D.Rel w (D.φ i j (D.base z) (D.fib z' - D.fib z) w) := by
  obtain ⟨hb, S, hS, hbd, n, hn⟩ := h
  have hi := D.idx_eq hz
  have hj := D.idx_eq hz'
  have hwj : D.φ i j (D.base z) (D.fib z' - D.fib z) w ∈ D.W j := D.φ_mem_W hwB.2
  have hiw : D.idx w = i := D.idx_eq hw
  have hjw := D.idx_eq hwj
  have hbw : D.base w = D.baseL i w := D.base_eq_baseL hw
  have hbφ : D.base (D.φ i j (D.base z) (D.fib z' - D.fib z) w) = D.baseL i w := by
    rw [D.base_eq_baseL hwj, D.baseL_φ]
  have hy0i : D.base z ∈ Metric.ball (D.b i) (D.r i) := by
    have := D.base_mem (Set.mem_iUnion.mpr ⟨i, hz⟩); rwa [hi] at this
  have hy0j : D.base z ∈ Metric.ball (D.b j) (D.r j) := by
    have := D.base_mem (Set.mem_iUnion.mpr ⟨j, hz'⟩); rwa [hj, ← hb] at this
  have hci : toE6 (D.pt i) ∈ Metric.ball (D.b i) (D.r i) := by simp [pt, (D.hr i).1]
  have hcj : toE6 (D.pt j) ∈ Metric.ball (D.b j) (D.r j) := by simp [pt, (D.hr j).1]
  have hyi : toE6 (toE6.symm (D.baseL i w)) ∈ Metric.ball (D.b i) (D.r i) := by simpa using hwB.1
  have hyj : toE6 (toE6.symm (D.baseL i w)) ∈ Metric.ball (D.b j) (D.r j) := by simpa using hwB.2
  have hy0i' : toE6 (toE6.symm (D.base z)) ∈ Metric.ball (D.b i) (D.r i) := by simpa using hy0i
  have hy0j' : toE6 (toE6.symm (D.base z)) ∈ Metric.ball (D.b j) (D.r j) := by simpa using hy0j
  have t1 := engineA_triSet_sub_Hcirc (D.hball i) hci hyi hy0i'
  have t2 := engineA_triSet_sub_Hcirc (D.hball j) hcj hy0j' hyj
  have hM : Chain2.InHcirc [(1, D.pt i, toE6.symm (D.baseL i w), toE6.symm (D.base z)),
      (1, D.pt j, toE6.symm (D.base z), toE6.symm (D.baseL i w))] := by
    intro T hT
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl
    · exact t1
    · exact t2
  rw [hi, hj] at hbd
  refine ⟨by rw [hbw, hbφ], S ++ [(1, D.pt i, toE6.symm (D.baseL i w), toE6.symm (D.base z)),
      (1, D.pt j, toE6.symm (D.base z), toE6.symm (D.baseL i w))], inHcirc_append hS hM, ?_, n, ?_⟩
  · rw [hiw, hjw, hbw]
    exact engineA_sameBd_trans (engineA_sameBd_append hbd (engineA_sameBd_refl _))
      (engineA_sameBd_symm (engineA_C_move D.o (D.pt i) (toE6.symm (D.base z)) (toE6.symm (D.baseL i w)) (D.pt j)))
  · have e1 := engineA_triInt_eq D.F t1
    have e2 := engineA_triInt_eq D.F t2
    simp only [toE6.apply_symm_apply] at e1 e2
    have hpi : toE6 (D.pt i) = D.b i := by simp [pt]
    have hpj : toE6 (D.pt j) = D.b j := by simp [pt]
    rw [hpi] at e1
    rw [hpj] at e2
    have e3 := engineA_lineInt_symm (D.A i) (D.baseL i w) (D.base z)
    have e4 : plInt D.F [(1, D.pt i, toE6.symm (D.baseL i w), toE6.symm (D.base z)),
        (1, D.pt j, toE6.symm (D.base z), toE6.symm (D.baseL i w))] =
        - engineA_lineInt (D.A i) (D.base z) (D.baseL i w) + engineA_lineInt (D.A j) (D.base z) (D.baseL i w) := by
      simp only [plInt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      have e1' : triInt D.F (D.pt i) (toE6.symm (D.baseL i w)) (toE6.symm (D.base z)) =
          engineA_lineInt (D.A i) (D.baseL i w) (D.base z) := e1
      have e2' : triInt D.F (D.pt j) (toE6.symm (D.base z)) (toE6.symm (D.baseL i w)) =
          engineA_lineInt (D.A j) (D.base z) (D.baseL i w) := e2
      rw [e1', e2', e3]
      simp
    rw [engineA_plInt_append, e4]
    have hs := D.sndL_φ i j (D.base z) (D.fib z' - D.fib z) w
    have hf : D.fib (D.φ i j (D.base z) (D.fib z' - D.fib z) w) - D.fib w =
        (D.fib z' - D.fib z) + D.ψ i j (D.base z) (D.baseL i w) := by
      have h1 : D.fib (D.φ i j (D.base z) (D.fib z' - D.fib z) w) =
          engineA_sndL (D.φ i j (D.base z) (D.fib z' - D.fib z) w) := rfl
      have h2 : D.fib w = engineA_sndL w := rfl
      rw [h1, h2, hs]; ring
    unfold ψ at hf
    linear_combination hf + hn



/-- **Lemma (deck lemma, flat).** Identified points of `Q` are related by a map that is smooth near the
first, maps it to the second, maps a neighbourhood into `Q` compatibly with the relation, and preserves `θ0` at the
point.

Proof plan: `i = idx z`, `j = idx z'`, `y₀ = base z = base z'`, `S` the filling of `Rel z z'`.
`ψ(y) = (1/g_s)(engineA_lineInt (D.A i) y₀ y − engineA_lineInt (D.A j) y₀ y)` (`C^∞` on the open convex set
`B_i ∩ B_j` by `StarConvex.contDiffOn_poincareHomotopy`, degree `0`, applied to the `C^∞` forms `A_i`, `A_j`),
`φ w = w + e(τ_j − τ_i, fib z' − fib z + ψ(base_i w))` with `base_i w = fstL w − τ_i`, so `φ z = z'` (`ψ(y₀) = 0`,
`poincareHomotopy_self`). For `w` near `z`: `w ∈ W i` and `base_i w ∈ B_i ∩ B_j`, so `φ w ∈ W j`,
`base (φ w) = base w = y`; the chain `S ++ [(1, b_i, y, y₀), (1, b_j, y₀, y)]` lies in `H°`
(`engineA_triSet_sub_Hcirc`, balls convex) and has the boundary of `C_ij(y)` (`engineA_C_move`); its integral is
`plInt S + L(A_i; y, y₀) + L(A_j; y₀, y)` (`engineA_triInt_eq`, `engineA_plInt_append`) `= plInt S − g_s ψ(y)`
(`engineA_lineInt_symm`), so the phase condition is that of `Rel z z'`. Invariance at `z`:
`Dφ_z v = v + e(0, Dψ(y₀)(fstL v))` and `g_s Dψ(y₀) = A_i(y₀) − A_j(y₀)`
(`StarConvex.extDeriv_poincareHomotopy_add_poincareHomotopy_extDeriv` at the centre, `poincareHomotopy_self`). -/
theorem deck_flat {z z' : E7} (hz : z ∈ D.Qset) (hz' : z' ∈ D.Qset) (h : D.Rel z z') :
    ∃ φ : E7 → E7, ContDiffAt ℝ ∞ φ z ∧ φ z = z' ∧
      (∀ᶠ w in 𝓝 z, w ∈ D.Qset ∧ φ w ∈ D.Qset ∧ D.Rel w (φ w)) ∧
      ∀ v : E7, D.θ0 z' ![fderiv ℝ φ z v] = D.θ0 z ![v] := by

  have hzW := D.mem_W_idx hz
  have hz'W := D.mem_W_idx hz'
  have hb := h.1
  set i := D.idx z with hi
  set j := D.idx z' with hj
  have hbz : D.base z = D.baseL i z := by simp only [base]; rfl
  have hyB : D.base z ∈ D.Bij i j :=
    ⟨D.base_mem hz, by rw [hb]; exact D.base_mem hz'⟩
  refine ⟨D.φ i j (D.base z) (D.fib z' - D.fib z), D.φ_contDiffAt _ hyB (by rw [← hbz]; exact hyB), D.φ_self hzW hz'W hb, ?_, ?_⟩
  · have hN : {w : E7 | w ∈ D.W i ∧ D.baseL i w ∈ D.Bij i j} ∈ 𝓝 z := by
      refine ((D.isOpen_W i).inter ((D.isOpen_Bij i j).preimage
        (engineA_fstL.continuous.sub continuous_const))).mem_nhds ⟨hzW, ?_⟩
      show D.baseL i z ∈ D.Bij i j
      rw [← hbz]; exact hyB
    filter_upwards [hN] with w hw
    exact ⟨Set.mem_iUnion.mpr ⟨i, hw.1⟩, Set.mem_iUnion.mpr ⟨j, D.φ_mem_W hw.2.2⟩,
      D.rel_φ hzW hz'W h hw.1 hw.2⟩
  · intro v
    rw [D.φ_fderiv _ hyB hbz.symm v, D.θ0_apply z', D.θ0_apply z, ← hb]
    simp only [map_add, fstL_e67, sndL_e67, add_zero]
    have hg : D.gs ≠ 0 := D.hgs.ne'
    field_simp
    ring

end EngineAData

end EinsteinSmallDiameter.Construction.PrequantumCert
