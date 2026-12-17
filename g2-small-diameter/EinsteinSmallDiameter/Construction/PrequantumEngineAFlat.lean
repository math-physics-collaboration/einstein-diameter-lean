import EinsteinSmallDiameter.Construction.PrequantumEngineA
import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
import EinsteinSmallDiameter.Construction.PrequantumEngineAFlatAux

/-!
# Lemma A, flat analysis

The closed 2-form `F'` on `H°` read in the global chart `toE6` of `H` (`engineA_flat`), its radial (Poincaré)
primitives `A_c = K_c ω` (`engineA_prim`, Tau Ceti `poincareHomotopy`), line integrals of 1-forms along segments
(`engineA_lineInt`, the degree-one Poincaré operator evaluated on the empty tuple), and the identity
"integral over a triangle with apex `c` = line integral of `A_c` along the opposite edge" (`engineA_triInt_eq`).
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter.Construction.PrequantumCert

open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction

/-- `H°` in the coordinates `toE6`: the open set `U6 = toE6 (H°) ⊆ E6`. -/
def engineA_U6 : Set E6 := toE6.symm ⁻¹' Hcirc

theorem engineA_isOpen_U6 : IsOpen engineA_U6 :=
  isClosed_planeSet.isOpen_compl.preimage continuous_toE6_symm

open Classical in
/-- The coefficient field of a 2-form `G` on `H°` in the global chart: `ω z = G (toE6⁻¹ z)` on `U6`, `0` outside. -/
noncomputable def engineA_flat (G : Form2) (z : E6) : E6 [⋀^Fin 2]→L[ℝ] ℝ :=
  if h : toE6.symm z ∈ Hcirc then (G.val ⟨toE6.symm z, h⟩ : E6 [⋀^Fin 2]→L[ℝ] ℝ) else 0

/-- `formAt` is the flat coefficient field evaluated at the chart point. -/
theorem engineA_formAt_eq (G : Form2) (y : H) (u v : E6) :
    formAt G y u v = engineA_flat G (toE6 y) ![u, v] := by
  classical
  have e : engineA_flat G (toE6 y) =
      (if h : y ∈ Hcirc then (G.val ⟨y, h⟩ : E6 [⋀^Fin 2]→L[ℝ] ℝ) else 0) := rfl
  rw [e]
  unfold formAt
  by_cases h1 : y ∈ Hcirc
  · simp [h1]; rfl
  · simp [h1]

/-- Helper: the coordinate expression of `G` at `y ∈ H°` equals the flat coefficient field near `toE6 y`. -/
theorem engineA_inChartAt_eventuallyEq (G : Form2) {z : E6} (hz : z ∈ engineA_U6) :
    TauCeti.RoughForm.inChartAt (G.val : TauCeti.RoughForm 𝓘(ℝ, E6) HcircOpens ℝ 2) (⟨toE6.symm z, hz⟩ : HcircOpens) =ᶠ[nhds z] engineA_flat G := by
  set y : HcircOpens := ⟨toE6.symm z, hz⟩ with hy
  have hyz : extChartAt 𝓘(ℝ, E6) y y = z := by
    rw [extChartOpens]; simp [hy]
  have ht := extChartAt_target_mem_nhds (I := 𝓘(ℝ, E6)) y
  rw [hyz] at ht
  filter_upwards [ht] with w hw
  ext v
  rw [inChartAt_opens (G.val : TauCeti.RoughForm 𝓘(ℝ, E6) HcircOpens ℝ 2) y hw v]
  have hb := extChartOpens_symm y w hw
  have hmem : toE6.symm w ∈ Hcirc := by
    have : toE6.symm w = ((extChartAt 𝓘(ℝ, E6) y).symm w).1 := by
      apply toE6.injective; rw [hb]; simp
    rw [this]; exact ((extChartAt 𝓘(ℝ, E6) y).symm w).2
  have e : engineA_flat G w = (G.val ⟨toE6.symm w, hmem⟩ : E6 [⋀^Fin 2]→L[ℝ] ℝ) := by
    unfold engineA_flat; exact dif_pos hmem
  rw [e]
  have e2 : (extChartAt 𝓘(ℝ, E6) y).symm w = (⟨toE6.symm w, hmem⟩ : HcircOpens) :=
    Subtype.ext (by apply toE6.injective; rw [hb]; simp)
  rw [e2]
  rfl

/-- **Lemma (A2, smoothness).** The flat coefficient field of a smooth 2-form on `H°` is `C^∞` on `U6`.

Proof plan: for `z ∈ U6` and `y = ⟨toE6.symm z, _⟩ : HcircOpens`, the extended chart of `HcircOpens` at `y` is
`toE6 ∘ val` (`extChartOpens`, `extChartOpens_symm` in `PrequantumAnalyticAux0`), its inverse has derivative the
identity (`mfderivWithin_range_extChartAt_symm`, as in `Coframe.inChartAt_toE6`), so
`G.val.inChartAt y =ᶠ[𝓝 z] engineA_flat G`; conclude from `TauCeti.isSmoothForm_def` /
`RoughForm.contDiffWithinAt_range_inChartAt_of_contMDiffAt` applied to `G.isSmoothForm` (range of the model is
`univ`), and `ContDiffAt.contDiffWithinAt`, `ContDiffOn` from pointwise `ContDiffAt` on the open set `U6`. -/
theorem engineA_flat_contDiffOn (G : Form2) : ContDiffOn ℝ ∞ (engineA_flat G) engineA_U6 := by
  intro z hz
  have h1 := TauCeti.RoughForm.contDiffWithinAt_range_inChartAt_of_contMDiffAt
    (G.val : TauCeti.RoughForm 𝓘(ℝ, E6) HcircOpens ℝ 2)
    (x := (⟨toE6.symm z, hz⟩ : HcircOpens)) ((TauCeti.isSmoothForm_def _ _).1 G.isSmoothForm).contMDiffAt
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h1
  have hyz : extChartAt 𝓘(ℝ, E6) (⟨toE6.symm z, hz⟩ : HcircOpens) ⟨toE6.symm z, hz⟩ = z := by
    rw [extChartOpens]; simp
  rw [hyz] at h1
  exact ((h1.congr_of_eventuallyEq (engineA_inChartAt_eventuallyEq G hz).symm).contDiffWithinAt)

/-- **Lemma (A2, closedness).** If `G` is closed then its flat coefficient field has vanishing exterior derivative on
`U6`.

Proof plan: `TauCeti.mextDeriv_eq_extDeriv_inChartAt` (as in `Coframe.mextDeriv_toE6`) at `y = ⟨toE6.symm z, _⟩`,
the eventual equality `G.val.inChartAt y =ᶠ[𝓝 z] engineA_flat G` of the previous lemma
(`Filter.EventuallyEq.extDeriv_eq`), and `mextDerivₗ G = 0` evaluated at `y` (`mextDerivₗ` has underlying rough
form `mextDeriv G.val`). -/
theorem engineA_flat_closed {G : Form2} (hG : TauCeti.mextDerivₗ 𝓘(ℝ, E6) 2 G = 0) :
    ∀ z ∈ engineA_U6, extDeriv (engineA_flat G) z = 0 := by
  intro z hz
  set y : HcircOpens := ⟨toE6.symm z, hz⟩ with hy
  have hyz : extChartAt 𝓘(ℝ, E6) y y = z := by
    rw [extChartOpens]; simp [hy]
  have h0 : TauCeti.mextDeriv (G.val : TauCeti.RoughForm 𝓘(ℝ, E6) HcircOpens ℝ 2) y = 0 := by
    have := congrArg (fun F : TauCeti.SmoothForm 𝓘(ℝ, E6) HcircOpens ℝ (2 + 1) =>
      (F.val : TauCeti.RoughForm 𝓘(ℝ, E6) HcircOpens ℝ (2 + 1)) y) hG
    simpa using this
  rw [TauCeti.mextDeriv_eq_extDeriv_inChartAt, hyz] at h0
  exact ((engineA_inChartAt_eventuallyEq G hz).extDeriv_eq).symm.trans h0

/-- The radial (Poincaré) primitive of `G` centred at `c`:
`A_c(x)(v) = ∫₀¹ t ω(c + t(x − c))(x − c, v) dt` (Tau Ceti `poincareHomotopy`). -/
noncomputable def engineA_prim (G : Form2) (c : E6) : E6 → E6 [⋀^Fin 1]→L[ℝ] ℝ :=
  TauCeti.poincareHomotopy c (engineA_flat G)

/-- The line integral `∫_{[p,q]} α = ∫₀¹ α(p + t(q − p))(q − p) dt` of a flat 1-form (the degree-one Poincaré operator
centred at `p`, evaluated at `q` on the empty tuple). -/
noncomputable def engineA_lineInt (α : E6 → E6 [⋀^Fin 1]→L[ℝ] ℝ) (p q : E6) : ℝ :=
  TauCeti.poincareHomotopy p α q ![]

/-- **Lemma (AN1, reversal).** `∫_{[p,q]} α = −∫_{[q,p]} α`.

Proof plan: unfold `poincareHomotopy_apply` (degree `0`: `t ^ 0 = 1`); `lineMap q p t = lineMap p q (1 − t)`
(`AffineMap.lineMap_apply_one_sub`); substitution `intervalIntegral.integral_comp_sub_left` (no integrability
needed); `curryLeft` is linear in the vector, so `curryLeft (p − q) = −curryLeft (q − p)`
(`ContinuousAlternatingMap.curryLeft` / `map_neg` of `curryLeftLinearMap`); `intervalIntegral.integral_neg`; then
evaluate at `![]` (`ContinuousAlternatingMap.neg_apply`). -/
theorem engineA_lineInt_symm (α : E6 → E6 [⋀^Fin 1]→L[ℝ] ℝ) (p q : E6) :
    engineA_lineInt α p q = - engineA_lineInt α q p := by
  unfold engineA_lineInt
  simp only [TauCeti.poincareHomotopy_apply, pow_zero, one_smul]
  have key : ∫ t in (0:ℝ)..1, (α (AffineMap.lineMap q p t)).curryLeft (p - q) =
      -∫ t in (0:ℝ)..1, (α (AffineMap.lineMap p q t)).curryLeft (q - p) := by
    have h1 : ∀ t : ℝ, (α (AffineMap.lineMap q p t)).curryLeft (p - q) =
        -(α (AffineMap.lineMap p q (1 - t))).curryLeft (q - p) := by
      intro t
      rw [← AffineMap.lineMap_apply_one_sub, ← neg_sub q p, map_neg]
    simp_rw [h1]
    rw [intervalIntegral.integral_neg]
    congr 1
    have := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ => (α (AffineMap.lineMap p q t)).curryLeft (q - p)) (a := 0) (b := 1) 1
    simpa using this
  rw [key, ContinuousAlternatingMap.neg_apply, neg_neg]

/-- The affine combination `affComb` in the chart `toE6`. -/
theorem engineA_toE6_affComb (p q r : H) (s t : ℝ) :
    toE6 (affComb p q r s t) = toE6 p + s • (toE6 q - toE6 p) + t • (toE6 r - toE6 p) := by
  ext i
  fin_cases i <;> rfl

/-- **Lemma (AN2, triangle = line integral of the radial primitive).** If the triangle `T(c, q, r)` lies in
`H°`, the integral of `G` over it equals the line integral of the radial primitive centred at `c` along `[q, r]`:
`triInt G c q r = ∫_{[q,r]} A_c`.

Proof plan: put `ω = engineA_flat G` (continuous on the compact triangle by `engineA_flat_contDiffOn`), and rewrite
the integrand of `triInt` with `engineA_formAt_eq`, `engineA_toE6_affComb`. The map `Φ(τ, u) = (τ(1−u), τu)` is
injective on `(0,1) ×ˢ (0,1)` with image the open standard triangle (which differs from `stdTri` by a null set) and
`|det DΦ| = τ` (`Matrix.det_fin_two` via `LinearMap.toMatrix` in the basis `Basis.finTwoProd`);
`MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`. At `Φ(τ,u)` the point is `c + τ(x_u − c)` with
`x_u = q + u(r − q)`, and `ω(·)![q−c, r−c] = ω(·)![x_u − c, r − q]` (alternating and bilinear). Fubini
(`MeasureTheory.integral_prod`, continuous integrand on `[0,1]²`) and `intervalIntegral.integral_of_le` turn the
result into `∫₀¹ (∫₀¹ τ ω(lineMap c x_u τ)![x_u − c, r − q] dτ) du`, which is `engineA_lineInt` of
`engineA_prim G (toE6 c)` after `poincareHomotopy_apply` twice and pulling the evaluation through the inner
integral (`ContinuousAlternatingMap.integral_apply`-type lemma, integrable continuous integrand). -/
theorem engineA_triInt_eq (G : Form2) {c q r : H} (h : triSet c q r ⊆ Hcirc) :
    triInt G c q r = engineA_lineInt (engineA_prim G (toE6 c)) (toE6 q) (toE6 r) := by
  have hU : EinsteinSmallDiameter.Construction.EngineAFlatPure.triE (toE6 c) (toE6 q) (toE6 r) ⊆
      engineA_U6 := by
    rintro x ⟨s, t, hs, ht, hst, rfl⟩
    have hm : affComb c q r s t ∈ Hcirc := h ⟨s, t, hs, ht, hst, rfl⟩
    have e := engineA_toE6_affComb c q r s t
    show toE6.symm _ ∈ Hcirc
    rw [← e]; simpa using hm
  have hcont : ContinuousOn (engineA_flat G) (EinsteinSmallDiameter.Construction.EngineAFlatPure.triE
      (toE6 c) (toE6 q) (toE6 r)) :=
    ((engineA_flat_contDiffOn G).continuousOn).mono hU
  have key := EinsteinSmallDiameter.Construction.EngineAFlatPure.pure_tri_eq (engineA_flat G)
    (toE6 c) (toE6 q) (toE6 r) hcont
  unfold triInt engineA_lineInt engineA_prim
  have hset : stdTri = EinsteinSmallDiameter.Construction.EngineAFlatPure.triClosed := rfl
  rw [hset]
  simp only [engineA_formAt_eq, engineA_toE6_affComb]
  exact key

end EinsteinSmallDiameter.Construction.PrequantumCert
