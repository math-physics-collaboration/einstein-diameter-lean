import EinsteinSmallDiameter.Approx.AtlasModelsTransArrCore
import EinsteinSmallDiameter.Approx.AtlasModelsArrCtx

/-!
# Array-chart transitions, part 1: the `o`-frame algebra

The array chart at `v` is, on its unsquashed ball, `Φ_v y = bulkChartUp(c_v, s, afVec F y)` (`traPhi`), with
`π(c_v) = arrPt v = Φ_F(o · exp(X + s v))`. Pulled back by `Φ_F⁻¹` it is a flow chart of the bulkHigh type centred
at the meeting point `o`, at the model coordinate `ξ + v` (`ξ = arrXi fr s = X/s`), because `Φ_F` commutes with the
left-invariant flows through `afVec` (`tra_phi_cf`; needs `L₂ = L₃`):
`Φ_F⁻¹ π(Φ_v y) = E_o((ξ + v) ⋆ y)` with `E_o(z) = o · exp(s z)` (`tra_base_cf`).
A deck element `h` inducing `g` (`h ∘ arrPt = arrPt ∘ g`) acts on `E_o` by `E_o(ξ + z) ↦ E_o(ξ + g z)`, so the base
transition between `Φ_v` and `h • Φ_w` is the AFFINE map
`traAff x = w + (−(ξ+w)) ⋆ (ξ + g((ξ+v) ⋆ (x − v) − ξ)) + κ e₀` (`tra_aff_base`, exact; `κ` a free circle constant).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

/-! ### `afVec` -/

/-- The embedding `ℝ⁶ → ℝ⁷` with circle component `0`. -/
noncomputable def traEmb (W : E6) : E7 := E7.ofFun ![0, W 0, W 1, W 2, W 3, W 4, W 5]

theorem tra_v16_emb (W : E6) : v16 (traEmb W) = W := by
  ext j
  fin_cases j <;> simp [traEmb, trh_v16_coord]

/-- `afVec` on the coframe offsets `ℝ⁶`. -/
noncomputable def traAf6 (F : Fam) (W : E6) : E6 := v16 (afVec F (traEmb W))

theorem tra_afVec_coord0 (F : Fam) (y : E7) : E7.coord 0 (afVec F y) = E7.coord 0 y := by
  cases F <;> simp [afVec]

/-- `afVec F` acts on the horizontal part only: `v16 (afVec F y) = traAf6 F (v16 y)`. -/
theorem tra_v16_afVec (F : Fam) (y : E7) : v16 (afVec F y) = traAf6 F (v16 y) := by
  ext j
  fin_cases j <;> cases F <;> simp [afVec, traAf6, traEmb, trh_v16_coord]

theorem tra_afVec_add (F : Fam) (y z : E7) : afVec F (y + z) = afVec F y + afVec F z := by
  ext i
  fin_cases i <;> cases F <;> simp [afVec] <;> ring

theorem tra_afVec_smul (F : Fam) (c : ℝ) (y : E7) : afVec F (c • y) = c • afVec F y := by
  ext i
  fin_cases i <;> cases F <;> simp [afVec] <;> ring

theorem tra_afVec_e0 (F : Fam) : afVec F (E7.e 0) = E7.e 0 := by
  ext i
  fin_cases i <;> cases F <;> simp [afVec]

theorem tra_af6_smul (F : Fam) (c : ℝ) (W : E6) : traAf6 F (c • W) = c • traAf6 F W := by
  ext j
  fin_cases j <;> cases F <;> simp [afVec, traAf6, traEmb, trh_v16_coord]

/-- `afVec F` as a continuous linear map. -/
noncomputable def traAfL (F : Fam) : E7 →L[ℝ] E7 :=
  LinearMap.toContinuousLinearMap
    { toFun := afVec F
      map_add' := tra_afVec_add F
      map_smul' := tra_afVec_smul F }

theorem tra_afL_apply (F : Fam) (y : E7) : traAfL F y = afVec F y := rfl

/-- `afVec F` is an isometry. -/
theorem tra_afVec_norm (F : Fam) (y : E7) : ‖afVec F y‖ = ‖y‖ := by
  have h : ‖afVec F y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [E7.norm_sq_eq, E7.norm_sq_eq]
    cases F <;> simp [afVec, Fin.sum_univ_succ] <;> ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-! ### `Φ_F` and the left-invariant flows (check E) -/

theorem tra_af6_F0 (W : E6) : traAf6 Fam.F0 W = W := by
  ext j; fin_cases j <;> simp [traAf6, afVec, traEmb, trh_v16_coord]

theorem tra_af6_F3 (W : E6) : traAf6 Fam.F3 W = WithLp.toLp 2 ![W 0, W 3, W 4, -W 1, -W 2, W 5] := by
  ext j; fin_cases j <;> simp [traAf6, afVec, traEmb, trh_v16_coord]

theorem tra_af6_F1 (W : E6) : traAf6 Fam.F1 W = WithLp.toLp 2 ![W 5, W 3, -W 2, -W 1, -W 4, -W 0] := by
  ext j; fin_cases j <;> simp [traAf6, afVec, traEmb, trh_v16_coord]

theorem tra_af6_F2 (W : E6) : traAf6 Fam.F2 W = WithLp.toLp 2 ![W 5, W 1, W 4, W 3, -W 2, -W 0] := by
  ext j; fin_cases j <;> simp [traAf6, afVec, traEmb, trh_v16_coord]

theorem tra_toE6_eq (y : H) : toE6 y = WithLp.toLp 2 ![y.y1, y.y2, y.y3, y.y4, y.y5, y.y6] := rfl
theorem tra_toE6_symm (z : E6) : toE6.symm z = ⟨z 0, z 1, z 2, z 3, z 4, z 5⟩ := rfl

/-- **A1 (check E).** `Φ_F(u · exp W) = Φ_F(u) · exp(afVec F W)` in the closed form of the base curves,
for `L₂ = L₃`. -/
theorem tra_phi_cf (P : Params) (h23 : P.L2 = P.L3) (F : Fam) (W u : E6) :
    toE6 (Nil.Phi F (toE6.symm (abxCFt P W u 1))) = abxCFt P (traAf6 F W) (toE6 (Nil.Phi F (toE6.symm u))) 1 := by
  have h2 := P.L2_pos.ne'
  have hT := P.LT_pos.ne'
  cases F with
  | F0 => rw [tra_af6_F0]; rfl
  | F1 =>
    rw [tra_af6_F1, show Nil.Phi Fam.F1 = Phi1 from rfl, Phi1_apply, Phi1_apply, tra_toE6_symm, tra_toE6_symm,
      tra_toE6_eq, tra_toE6_eq]
    ext i
    fin_cases i
    all_goals simp only [abxCFt, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, PiLp.toLp_apply]
    all_goals (simp only [h23] at h2 ⊢; field_simp; ring_nf)
  | F2 =>
    rw [tra_af6_F2, show Nil.Phi Fam.F2 = Phi2 from rfl, Phi2_apply, Phi2_apply, tra_toE6_symm, tra_toE6_symm,
      tra_toE6_eq, tra_toE6_eq]
    ext i
    fin_cases i
    all_goals simp only [abxCFt, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, PiLp.toLp_apply]
    all_goals (simp only [h23] at h2 ⊢; field_simp; ring_nf)
  | F3 =>
    rw [tra_af6_F3, show Nil.Phi Fam.F3 = Phi3 from rfl, Phi3_apply, Phi3_apply, tra_toE6_symm, tra_toE6_symm,
      tra_toE6_eq, tra_toE6_eq]
    ext i
    fin_cases i
    all_goals simp only [abxCFt, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, PiLp.toLp_apply]
    all_goals (simp only [h23] at h2 ⊢; field_simp; ring_nf)

/-! ### The array chart in offset coordinates -/

/-- **The unsquashed array chart at `v`** in offset coordinates: `y ↦ bulkChartUp(c_v, s, afVec F y)`
(`arrPsi v p = bulkMap (traPhi v (p − v))` for `‖p − v‖ ≤ 13/10 rad v`, `tra_psi_eq`). -/
noncomputable def traPhi (I : ConstructionInput) (p₀ : BulkCover I.D) (fr : ArrFrame) (s : ℝ) (v : E7) :
    E7 → BulkCover I.D := fun y => bulkChartUp I (arrCentre I p₀ fr s v) s (afVec fr.F y)

/-- The circle coordinate of `traPhi` is a rotation. -/
theorem tra_phi_rot (I : ConstructionInput) (p₀ : BulkCover I.D) (fr : ArrFrame) (s : ℝ) (v y : E7) (t : ℝ) :
    traPhi I p₀ fr s v (y + t • E7.e 0) = rotB I (s * t / I.P.gs) (traPhi I p₀ fr s v y) := by
  unfold traPhi
  rw [tra_afVec_add, tra_afVec_smul, tra_afVec_e0, tra_chartUp_rot]

/-- On the unsquashed ball the array chart is `bulkMap ∘ traPhi`. -/
theorem tra_psi_eq (I : ConstructionInput) (p₀ : BulkCover I.D) (fr : ArrFrame) (s : ℝ) (m : FlatModel) (R : ℝ)
    {v p : E7} (hv : v ∈ m.Adm R) (hr : 0 < m.rad v) (hp : ‖p - v‖ ≤ 13 / 10 * m.rad v) :
    arrPsi I p₀ fr s m R v p = bulkMap I (traPhi I p₀ fr s v (p - v)) := by
  unfold arrPsi traPhi
  rw [if_pos hv, acpt_sqBall_eq (by positivity) hp]

theorem tra_inv_apply (σ : Equiv.Perm H) (x : H) : σ⁻¹ (σ x) = x := by simp

/-- `X + s z_H = s (ξ + z)_H` for `s ≠ 0`, `ξ = arrXi fr s`. -/
theorem tra_xi_v16 (fr : ArrFrame) {s : ℝ} (hs : s ≠ 0) (z : E7) :
    fr.X + s • v16 z = s • v16 (arrXi fr s + z) := by
  ext j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, trh_v16_coord, map_add, arrXi, E7.coord_ofFun,
    Fin.cons_succ]
  field_simp

/-- `arrPt` in the closed form of the base curves at `o`. -/
theorem tra_arrPt_cf (P : Params) (fr : ArrFrame) {s : ℝ} (hs : s ≠ 0) (z : E7) :
    arrPt P fr s z = Nil.Phi fr.F (toE6.symm (abxCFt P (s • v16 (arrXi fr s + z)) (toE6 fr.o) 1)) := by
  unfold arrPt hExpAt
  rw [tra_xi_v16 fr hs]

/-- **A2.** Base identity of the array chart in the `o`-frame: if `c_v` lifts `arrPt v` and the flow of
`afVec F y` from `c_v` exists up to time `1`, then `Φ_F⁻¹ π(Φ_v y) = E_o((ξ + v) ⋆ y)` in the closed form
`cf(s y_H, cf(s(ξ + v)_H, o, 1), 1)`. -/
theorem tra_base_cf (I : ConstructionInput) (h23 : I.P.L2 = I.P.L3) (p₀ : BulkCover I.D) (fr : ArrFrame) {s : ℝ}
    (hs : s ≠ 0) (v y : E7) (hlift : bulkProj I.D (arrCentre I p₀ fr s v) = arrPt I.P fr s v)
    (hdom : ((1 : ℝ), arrCentre I p₀ fr s v) ∈ TauCeti.flowDomain (hVec I (s • v16 (afVec fr.F y)))) :
    toE6 ((Nil.Phi fr.F)⁻¹ (bulkProj I.D (traPhi I p₀ fr s v y))) =
      abxCFt I.P (s • v16 y) (abxCFt I.P (s • v16 (arrXi fr s + v)) (toE6 fr.o) 1) 1 := by
  set z : H := toE6.symm (abxCFt I.P (s • v16 (arrXi fr s + v)) (toE6 fr.o) 1) with hz
  have h1 : toE6 (bulkProj I.D (traPhi I p₀ fr s v y)) =
      toE6 (Nil.Phi fr.F (toE6.symm (abxCFt I.P (s • v16 y) (toE6 z) 1))) := by
    unfold traPhi
    rw [abx_chartUp_base I _ s _ hdom, hlift, tra_arrPt_cf I.P fr hs, ← hz,
      tra_phi_cf I.P h23 fr.F (s • v16 y) (toE6 z), Equiv.symm_apply_apply]
    unfold abxBase
    rw [tra_v16_afVec, ← tra_af6_smul]
  have h2 := toE6.injective h1
  rw [h2, tra_inv_apply, Equiv.apply_symm_apply, hz, Equiv.apply_symm_apply]

/-! ### The base transition -/

/-- **The base transition** from the array chart at `v` composed with a deck element inducing `g` to the chart at
`w` (circle constant `κ`): `x ↦ w + (−(ξ + w)) ⋆ (ξ + g((ξ + v) ⋆ (x − v) − ξ)) + κ e₀`. -/
noncomputable def traAff (P : Params) (s : ℝ) (ξ : E7) (g : AllowedMap) (κ : ℝ) (v w x : E7) : E7 :=
  trhStar P s (-(ξ + w)) (ξ + g.toFun (trhStar P s (ξ + v) (x - v) - ξ)) + w + κ • E7.e 0

/-- The (constant) derivative of `traAff`. -/
noncomputable def traAffL (P : Params) (s : ℝ) (ξ : E7) (g : AllowedMap) (v w : E7) : E7 →L[ℝ] E7 :=
  (ContinuousLinearMap.id ℝ E7 + s • trhB P (-(ξ + w))) ∘L
    (g.A.toContinuousLinearEquiv.toContinuousLinearMap ∘L (ContinuousLinearMap.id ℝ E7 + s • trhB P (ξ + v)))

/-- `traAff` has derivative `traAffL` everywhere. -/
theorem tra_aff_hasFDerivAt (P : Params) (s : ℝ) (ξ : E7) (g : AllowedMap) (κ : ℝ) (v w x : E7) :
    HasFDerivAt (traAff P s ξ g κ v w) (traAffL P s ξ g v w) x := by
  have hv : HasFDerivAt (fun y : E7 => trhStar P s (ξ + v) (y - v) - ξ)
      (ContinuousLinearMap.id ℝ E7 + s • trhB P (ξ + v)) x := by
    have := (trh_star_hasFDerivAt P s (ξ + v) (x - v)).comp x ((hasFDerivAt_id x).sub_const v)
    exact (this.congr_fderiv (ContinuousLinearMap.comp_id _)).sub_const ξ
  have hg : HasFDerivAt (fun y : E7 => ξ + g.toFun (trhStar P s (ξ + v) (y - v) - ξ))
      (g.A.toContinuousLinearEquiv.toContinuousLinearMap ∘L (ContinuousLinearMap.id ℝ E7 + s • trhB P (ξ + v))) x := by
    have h1 := (g.A.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
      (x := trhStar P s (ξ + v) (x - v) - ξ)).comp x hv
    exact (h1.add_const g.b).const_add ξ
  have hw := (trh_star_hasFDerivAt P s (-(ξ + w)) _).comp x hg
  have := (hw.add_const w).add_const (κ • E7.e 0)
  unfold traAff traAffL
  exact this

theorem tra_aff_contDiff (P : Params) (s : ℝ) (ξ : E7) (g : AllowedMap) (κ : ℝ) (v w : E7) {n : WithTop ℕ∞} :
    ContDiff ℝ n (traAff P s ξ g κ v w) := by
  have hst : ∀ a : E7, ContDiff ℝ n (trhStar P s a) := fun a => by
    unfold trhStar
    exact (contDiff_const.add contDiff_id).add ((trhB P a).contDiff.const_smul s)
  have hgc : ContDiff ℝ n g.toFun := by
    unfold AllowedMap.toFun
    exact g.A.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.add contDiff_const
  unfold traAff
  exact (((hst _).comp (contDiff_const.add (hgc.comp (((hst _).comp (contDiff_id.sub contDiff_const)).sub
    contDiff_const)))).add contDiff_const).add contDiff_const

/-- Circle coordinate of `traAffL` for a sign-matrix `g`: `(traAffL ζ)⁰ = ε₀ ζ⁰`. -/
theorem tra_affL_coord0 (P : Params) (s : ℝ) (ξ : E7) (g : AllowedMap) (ε : Fin 7 → Bool) (hg : g.A = signIso ε)
    (v w ζ : E7) : E7.coord 0 (traAffL P s ξ g v w ζ) = GroupAux.sgn ε 0 * E7.coord 0 ζ := by
  simp only [traAffL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smul_apply, E7.coord_add, E7.coord_smul, trh_B_coord]
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe] at *
  rw [hg, GroupAux.coord_signIso]
  simp [trh_B_coord]

/-- `v16 (a ⋆ (x + κ e₀)) = v16 (a ⋆ x)` (scaled). -/
theorem tra_v16_star_e0 (P : Params) (s : ℝ) (a x : E7) (κ : ℝ) :
    s • v16 (trhStar P s a (x + κ • E7.e 0)) = s • v16 (trhStar P s a x) := by
  have h : v16 (x + κ • E7.e 0) = v16 x := by
    ext j
    simp [trh_v16_coord, Fin.succ_ne_zero]
  rw [trh_v16_star, trh_v16_star, h]

/-- **A3 (base identity of the transition, pure algebra).** If `ĥ(E(ξ + z)) = E(ξ + g z)` for all `z`
(`E(z) = cf(s z_H, u, 1)`), then `E(ξ + w)·exp(s(traAff x − w)) = ĥ(E(ξ + v)·exp(s(x − v)))`. -/
theorem tra_aff_base (P : Params) (s : ℝ) (hH : H → H) (ξ : E7) (g : AllowedMap) (κ : ℝ) (u : E6)
    (hdeck : ∀ z : E7, toE6 (hH (toE6.symm (abxCFt P (s • v16 (ξ + z)) u 1))) =
      abxCFt P (s • v16 (ξ + g.toFun z)) u 1) (v w x : E7) :
    abxCFt P (s • v16 (traAff P s ξ g κ v w x - w)) (abxCFt P (s • v16 (ξ + w)) u 1) 1 =
      toE6 (hH (toE6.symm (abxCFt P (s • v16 (x - v)) (abxCFt P (s • v16 (ξ + v)) u 1) 1))) := by
  rw [trh_E_star, trh_E_star]
  have e1 : traAff P s ξ g κ v w x - w =
      trhStar P s (-(ξ + w)) (ξ + g.toFun (trhStar P s (ξ + v) (x - v) - ξ)) + κ • E7.e 0 := by
    unfold traAff; abel
  rw [e1, tra_v16_star_e0, trh_star_inv]
  have e2 : trhStar P s (ξ + v) (x - v) = ξ + (trhStar P s (ξ + v) (x - v) - ξ) := by abel
  rw [e2, hdeck]
  congr 2
  abel_nf

/-- **A4.** The deck relation of `arrAllowed` in the `o`-frame: `ĥ = Φ_F⁻¹ ∘ h ∘ Φ_F` maps `E_o(ξ + z)` to
`E_o(ξ + g z)`. -/
theorem tra_deck_hat (P : Params) (fr : ArrFrame) {s : ℝ} (hs : s ≠ 0) (h : Equiv.Perm H) (g : AllowedMap)
    (hh : ∀ z : E7, h (arrPt P fr s z) = arrPt P fr s (g.toFun z)) (z : E7) :
    toE6 (((Nil.Phi fr.F)⁻¹ * h * Nil.Phi fr.F) (toE6.symm (abxCFt P (s • v16 (arrXi fr s + z)) (toE6 fr.o) 1))) =
      abxCFt P (s • v16 (arrXi fr s + g.toFun z)) (toE6 fr.o) 1 := by
  have e := hh z
  rw [tra_arrPt_cf P fr hs, tra_arrPt_cf P fr hs] at e
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  rw [e, tra_inv_apply, Equiv.apply_symm_apply]

/-- **A5.** The BASE relation needed by `tra_core` for the array charts: for a deck element `h` inducing
`g`, lifted centres and flow domains at time `1`, `π(Φ_w(traAff x − w)) = π(h • Φ_v(x − v))`. -/
theorem tra_base_rel (I : ConstructionInput) (h23 : I.P.L2 = I.P.L3) (p₀ : BulkCover I.D) (fr : ArrFrame) {s : ℝ}
    (hs : s ≠ 0) (h : Pihat) (g : AllowedMap)
    (hh : ∀ z : E7, (h.1 : Equiv.Perm H) (arrPt I.P fr s z) = arrPt I.P fr s (g.toFun z)) (κ : ℝ) (v w x : E7)
    (hlv : bulkProj I.D (arrCentre I p₀ fr s v) = arrPt I.P fr s v)
    (hlw : bulkProj I.D (arrCentre I p₀ fr s w) = arrPt I.P fr s w)
    (hdv : ((1 : ℝ), arrCentre I p₀ fr s v) ∈ TauCeti.flowDomain (hVec I (s • v16 (afVec fr.F (x - v)))))
    (hdw : ((1 : ℝ), arrCentre I p₀ fr s w) ∈
      TauCeti.flowDomain (hVec I (s • v16 (afVec fr.F (traAff I.P s (arrXi fr s) g κ v w x - w))))) :
    bulkProj I.D (traPhi I p₀ fr s w (traAff I.P s (arrXi fr s) g κ v w x - w)) =
      bulkProj I.D (h • traPhi I p₀ fr s v (x - v)) := by
  have hproj_smul : ∀ z : BulkCover I.D, bulkProj I.D (h • z) = (h.1 : Equiv.Perm H) (bulkProj I.D z) := by
    intro z
    show ((I.D.proj (I.D.lift h z.1) : HcircOpens) : H) = _
    rw [I.D.proj_lift]
    rfl
  rw [hproj_smul]
  apply (Nil.Phi fr.F)⁻¹.injective
  apply toE6.injective
  rw [tra_base_cf I h23 p₀ fr hs w _ hlw hdw]
  have e : (Nil.Phi fr.F)⁻¹ ((h.1 : Equiv.Perm H) (bulkProj I.D (traPhi I p₀ fr s v (x - v)))) =
      ((Nil.Phi fr.F)⁻¹ * (h.1 : Equiv.Perm H) * Nil.Phi fr.F)
        (toE6.symm (toE6 ((Nil.Phi fr.F)⁻¹ (bulkProj I.D (traPhi I p₀ fr s v (x - v)))))) := by
    simp
  rw [e, tra_base_cf I h23 p₀ fr hs v _ hlv hdv]
  exact tra_aff_base I.P s _ (arrXi fr s) g κ (toE6 fr.o) (tra_deck_hat I.P fr hs _ g hh) v w x

end Approx
end EinsteinSmallDiameter
