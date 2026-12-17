import EinsteinSmallDiameter.Existence.SolvInstOpsAux4
import EinsteinSmallDiameter.Existence.SolvInstOpsAux5
import EinsteinSmallDiameter.Existence.PackageFieldsAux

/-!
# Derivations of `solvOps_B`, `solvOps_gauge`, `solvOps_gaugeT`, `solvOps_a`

Derived from the generic layer `SolvInstOpsAux.lean`/`SolvInstOpsAux2.lean` (and the bridge lemma
`memSobolev_ofSection`).
Pointwise coefficients (`sdoRatB44`, `sdoGaugeL1`, ...) and their smoothness are in
`SolvInstOpsAux5.lean`. Here: additivity of `smH` (`smH_add`), the smooth data (`dφ`, `ψ`, `dψ`, `T₁`),
and the four derivations (`pt` + `d`, composed and summed).
-/

open scoped Manifold ContDiff
open Bundle TauCeti

set_option warn.classDefReducibility false

namespace EinsteinSmallDiameter
namespace Existence
namespace SolvOpsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

open CoreStep1Aux3

/-- `smH` is additive on smooth forms. -/
theorem smH_add (D : SevenManifold) {k : ℕ} (s : ℝ) (u v : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (hu : TauCeti.IsSmoothForm 𝓘₇ ∞ u) (hv : TauCeti.IsSmoothForm 𝓘₇ ∞ v) :
    smH D k s (fun x => u x + v x) = smH D k s u + smH D k s v := by
  have hu' := memSobolev_ofSection D u hu s
  have hv' := memSobolev_ofSection D v hv s
  have h3 := memSobolev_ofSection D (fun x => u x + v x) (hu.add hv) s
  unfold smH
  rw [dif_pos hu', dif_pos hv', dif_pos h3]
  apply (formSCP D k).toDistribution_injective s
  rw [map_add, (formSCP D k).toDistribution_ofMemSobolev, (formSCP D k).toDistribution_ofMemSobolev,
    (formSCP D k).toDistribution_ofMemSobolev]
  exact BundleDistribution.ofSection_add (smF_locInt _ ((mem_SmF_iff u).2 hu))
    (smF_locInt _ ((mem_SmF_iff v).2 hv))

/-- `smH` commutes with scalars. -/
theorem smH_smul (D : SevenManifold) {k : ℕ} (s : ℝ) (c : ℝ) (u : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (hu : TauCeti.IsSmoothForm 𝓘₇ ∞ u) :
    smH D k s (fun x => c • u x) = c • smH D k s u := by
  have hu' := memSobolev_ofSection D u hu s
  have h3 := memSobolev_ofSection D (fun x => c • u x) (hu.smul c) s
  unfold smH
  rw [dif_pos hu', dif_pos h3]
  apply (formSCP D k).toDistribution_injective s
  rw [map_smul, (formSCP D k).toDistribution_ofMemSobolev, (formSCP D k).toDistribution_ofMemSobolev]
  exact BundleDistribution.ofSection_smul _ c


variable (D : G2Datum)

/-- `dφ` is smooth. -/
theorem sdo_dφ_smooth : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv D.φ) :=
  isSmoothForm_mextDeriv' (D := D.toSevenManifold) D.smooth

/-- `ψ = Θ(φ)` is smooth. -/
theorem sdo_ψ_smooth : TauCeti.IsSmoothForm 𝓘₇ ∞ D.ψ :=
  isSmoothForm_Theta D.φ D.smooth D.positive

/-- `dψ` is smooth. -/
theorem sdo_dψ_smooth : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv D.ψ) :=
  isSmoothForm_mextDeriv' (D := D.toSevenManifold) (sdo_ψ_smooth D)

/-- `T₁ = dφ - τ₀ ψ` is smooth. -/
theorem sdo_T₁_smooth : TauCeti.IsSmoothForm 𝓘₇ ∞ D.T₁ := by
  have h := (sdo_dφ_smooth D).add ((sdo_ψ_smooth D).smul (-D.τ₀))
  have e : D.T₁ = TauCeti.mextDeriv D.φ + (-D.τ₀) • D.ψ := by
    funext x
    simp only [G2Datum.T₁, G2Datum.ψ, Pi.add_apply, Pi.smul_apply, sub_eq_add_neg, neg_smul]
    rfl
  rw [e]; exact h

/-! ### `B` -/

/-- `f ↦ τ₀⁻¹ topRatio(ι_Z dφ ∧ f)` as a bundle map `Λ⁴ → Λ¹`. -/
noncomputable def sdoB1 (x : D.M) :
    FormBundle D.toSevenManifold 4 x →L[ℝ] FormBundle D.toSevenManifold 1 x :=
  D.τ₀⁻¹ • sdoRatB44 (D.φ x) (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x)

/-- `g ↦ -τ₀⁻¹ topRatio(ι_Z φ ∧ g)` as a bundle map `Λ⁵ → Λ¹`. -/
noncomputable def sdoB2 (x : D.M) :
    FormBundle D.toSevenManifold 5 x →L[ℝ] FormBundle D.toSevenManifold 1 x :=
  (-D.τ₀⁻¹) • sdoRatB35 (D.φ x) (D.φ x)

theorem sdoB1_smooth : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 4, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
    TauCeti.IsSmoothForm 𝓘₇ ∞
      (show TauCeti.RoughForm 𝓘₇ D.M ℝ 1 from fun x => sdoB1 D x (w x)) := by
  intro w hw
  have h := (sdo_isSmoothForm_basisForm sdoF44 sdoF44_add_Z sdoF44_smul_Z
    (fun w hw a b B Z => sdoF44_nat hw a b B Z) sdoF44_smooth D.φ (TauCeti.mextDeriv D.φ) w
    D.smooth (sdo_dφ_smooth D) hw D.positive).smul D.τ₀⁻¹
  exact h

theorem sdoB2_smooth : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 5, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
    TauCeti.IsSmoothForm 𝓘₇ ∞
      (show TauCeti.RoughForm 𝓘₇ D.M ℝ 1 from fun x => sdoB2 D x (w x)) := by
  intro w hw
  have h := (sdo_isSmoothForm_basisForm sdoF35 sdoF35_add_Z sdoF35_smul_Z
    (fun w hw a b B Z => sdoF35_nat hw a b B Z) sdoF35_smooth D.φ D.φ w
    D.smooth D.smooth hw D.positive).smul (-D.τ₀⁻¹)
  exact h

/-! ### Raw identities of `noetherForm`, `aForm` against the bundle maps

The bodies of `noetherForm`/`aForm` are valued in the fibre type and contain auxiliary proof constants,
which makes every `Eq`/`rfl`/`exact` against a retyped copy kernel-fatal. Recipe: `unfold`, `simp only` with
lemmas whose patterns have metavariables for the whole `Z`-dependent subterms (`sdo_trAdd`, ...,
`sdo_basisForm_add/neg/smul/sub`), `rw` of the right-hand side by a lemma stated in the same shape
(`noe_rhs`, from `Alt`-typed statements), and a generic module identity (`sdo_alg1`, `sdo_alg2`). -/

/-- The fibre type of `k`-forms of the datum, as it occurs in `noetherForm`/`aForm`. -/
abbrev SdoFib (D : G2Datum) (x : D.M) (k : ℕ) :=
  TangentSpace 𝓘₇ x [⋀^Fin k]→L[ℝ] Bundle.Trivial D.M ℝ x

theorem sdo_trAdd (D : G2Datum) (x : D.M) (a b : Alt 7) :
    topRatio (D.φ x) (a + b) = topRatio (D.φ x) a + topRatio (D.φ x) b := by
  simp [topRatio, add_div]

theorem sdo_trNeg (D : G2Datum) (x : D.M) (a : Alt 7) :
    topRatio (D.φ x) (-a) = -topRatio (D.φ x) a := by
  simp [topRatio, neg_div]

theorem sdo_trSub (D : G2Datum) (x : D.M) (a b : Alt 7) :
    topRatio (D.φ x) (a - b) = topRatio (D.φ x) a - topRatio (D.φ x) b := by
  simp [topRatio, sub_div]

theorem sdo_trSmul (D : G2Datum) (x : D.M) (c : ℝ) (a : Alt 7) :
    topRatio (D.φ x) (c • a) = c * topRatio (D.φ x) a := by
  simp [topRatio, mul_div_assoc]

theorem sdo_basisForm_sub (f g : E7 → ℝ) :
    basisForm (fun Z => f Z - g Z) = basisForm f - basisForm g := by
  have : (fun Z => f Z - g Z) = fun Z => f Z + -g Z := funext fun Z => sub_eq_add_neg _ _
  rw [this, sdo_basisForm_add, sdo_basisForm_neg, sub_eq_add_neg]

theorem raw35 (w : Alt 3) (a : Alt 2) (b : Alt 5) :
    topRatio w (ContinuousAlternatingMap.wedge a b : Alt 7) = topRatio w (sdoW35 a b) := by
  unfold topRatio
  rw [sdoW35_raw_apply]

theorem raw44 (w : Alt 3) (a : Alt 3) (b : Alt 4) :
    topRatio w (ContinuousAlternatingMap.wedge a b : Alt 7) = topRatio w (sdoW44 a b) := by
  unfold topRatio
  rw [sdoW44_raw_apply]

theorem sdo_fun35 (w a : Alt 3) (b : Alt 5) : sdoF35 w a b =
    fun Z => topRatio w (ContinuousAlternatingMap.wedge (a.curryLeft Z) b) := by
  funext Z
  simp only [sdoF35, sdoCLL_apply]
  exact (raw35 w _ b).symm

theorem sdo_fun44 (w : Alt 3) (a b : Alt 4) : sdoF44 w a b =
    fun Z => topRatio w (ContinuousAlternatingMap.wedge (a.curryLeft Z) b) := by
  funext Z
  simp only [sdoF44, sdoCLL_apply]
  exact (raw44 w _ b).symm

theorem rat35_raw (w a : Alt 3) (b : Alt 5) : sdoRatB35 w a b =
    basisForm (fun Z => topRatio w (ContinuousAlternatingMap.wedge (a.curryLeft Z) b)) := by
  rw [sdoRatB35_apply, sdo_fun35]

theorem rat44_raw (w : Alt 3) (a b : Alt 4) : sdoRatB44 w a b =
    basisForm (fun Z => topRatio w (ContinuousAlternatingMap.wedge (a.curryLeft Z) b)) := by
  rw [sdoRatB44_apply, sdo_fun44]

theorem rat35A_raw (w a : Alt 3) (b : Alt 5) : sdoRatA35 w b a =
    basisForm (fun Z => topRatio w (ContinuousAlternatingMap.wedge (a.curryLeft Z) b)) := by
  rw [sdoRatA35_apply, sdo_fun35]

theorem rat44A_raw (w : Alt 3) (a b : Alt 4) : sdoRatA44 w b a =
    basisForm (fun Z => topRatio w (ContinuousAlternatingMap.wedge (a.curryLeft Z) b)) := by
  rw [sdoRatA44_apply, sdo_fun44]

theorem sdo_alg1 {V : Type*} [AddCommGroup V] [Module ℝ V] (τ : ℝ) (a b : V) :
    τ • (-a + b) = τ • b + (-τ) • a := by
  rw [smul_add, smul_neg, neg_smul, add_comm]

theorem sdo_alg2 {V : Type*} [AddCommGroup V] [Module ℝ V] (τ : ℝ) (a b : V) :
    -(τ • a) - b = (-τ) • a + -b := by
  rw [neg_smul, sub_eq_add_neg]

theorem noe_rhs_alt (τ : ℝ) (w a : Alt 3) (dd f : Alt 4) (df : Alt 5) :
    (τ⁻¹ • sdoRatB44 w dd) f + ((-τ⁻¹) • sdoRatB35 w a) df =
      τ⁻¹ • basisForm (fun Z => topRatio w (ContinuousAlternatingMap.wedge (dd.curryLeft Z) f)) +
      (-τ⁻¹) • basisForm (fun Z => topRatio w (ContinuousAlternatingMap.wedge (a.curryLeft Z) df)) := by
  simp only [ContinuousLinearMap.smul_apply, rat44_raw, rat35_raw]

set_option maxRecDepth 200000 in
theorem noe_rhs (D : G2Datum) (f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) (df : TauCeti.RoughForm 𝓘₇ D.M ℝ 5)
    (x : D.M) :
    @Eq (SdoFib D x 1) (sdoB1 D x (f x) + sdoB2 D x (df x))
      (D.τ₀⁻¹ • basisForm (fun Z => topRatio (D.φ x)
        (ContinuousAlternatingMap.wedge ((atPoint (k := 4) (TauCeti.mextDeriv D.φ) x).curryLeft Z)
          (atPoint (k := 4) f x))) +
        (-D.τ₀⁻¹) • basisForm (fun Z => topRatio (D.φ x)
        (ContinuousAlternatingMap.wedge ((D.φ x).curryLeft Z) (atPoint (k := 5) df x)))) := by
  simp only [sdoB1, sdoB2]
  exact noe_rhs_alt D.τ₀ (D.φ x) (D.φ x) (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x) (f x) (df x)


set_option maxRecDepth 200000 in
/-- **Proved (was a lemma; see the recipe above).** `noetherForm φ τ₀ f df = τ₀⁻¹ • B44 f - τ₀⁻¹ • B35 df` pointwise,
where `B44 = sdoRatB44 φ dφ`, `B35 = sdoRatB35 φ φ` are the bundle maps of `SolvInstOpsAux5.lean`.
Proof plan (all ingredients proved in `Aux5`): unfold `noetherForm`, `topRatio w (-X + Y) =
-topRatio w X + topRatio w Y` (`sdo_topRatio_raw_negadd`, proved for variables of type `Alt k`),
`sdo_basisForm_add/neg`, `sdoRatB44_apply`, `sdoRatB35_apply`. Blocked only by a Lean elaboration
problem: the unifier times out (`isDefEq`, even at 2 000 000 heartbeats) when matching the unfolded
body of `noetherForm` (forms valued in `Trivial D.M ℝ x`, tangent space `TangentSpace 𝓘₇ x`) with the
`Alt`-valued statements; the `Alt`-valued identity itself is proved (`sdo_noether_pt` in `Aux5`). -/
theorem sdo_noether_eq (f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) (df : TauCeti.RoughForm 𝓘₇ D.M ℝ 5)
    (x : D.M) :
    noetherForm D.φ D.τ₀ f df x = sdoB1 D x (f x) + sdoB2 D x (df x) := by
  unfold noetherForm
  simp only [sdo_trAdd D x, sdo_trNeg D x, sdo_basisForm_add, sdo_basisForm_neg]
  rw [noe_rhs D f df x]
  exact sdo_alg1 D.τ₀⁻¹ _ _

/-- The statement of `solvOps_B`. -/
theorem solvOps_B_derived : ∃ B : HF D.toSevenManifold 4 0 × HF D.toSevenManifold 5 0 →L[ℝ]
    HF D.toSevenManifold 1 0, ∀ f, TauCeti.IsSmoothForm 𝓘₇ ∞ f →
      B (smH _ 4 0 f, smH _ 5 0 (TauCeti.mextDeriv f)) =
        smH _ 1 0 (noetherForm D.φ D.τ₀ f (TauCeti.mextDeriv f)) := by
  have hA1 := smoothHom_form (sdoB1 D) (sdoB1_smooth D)
  have hA2 := smoothHom_form (sdoB2 D) (sdoB2_smooth D)
  have hw1 := isWeakOp_pt hA1
  have hw2 := isWeakOp_pt hA2
  obtain ⟨T1, hT1⟩ := exists_clm_form hw1 (s := 0) (s' := 0) (by norm_num)
  obtain ⟨T2, hT2⟩ := exists_clm_form hw2 (s := 0) (s' := 0) (by norm_num)
  refine ⟨T1.coprod T2, fun f hf => ?_⟩
  have hdf := isSmoothForm_mextDeriv' (D := D.toSevenManifold) hf
  rw [ContinuousLinearMap.coprod_apply, hT1 f hf, hT2 _ hdf]
  rw [← smH_add D.toSevenManifold 0 _ _ (sdoB1_smooth D f hf) (sdoB2_smooth D _ hdf)]
  exact congrArg (smH D.toSevenManifold 1 0)
    (funext fun x => (sdo_noether_eq D f (TauCeti.mextDeriv f) x).symm)


/-! ### The gauge operator `𝔤*` -/

/-- `ζ ↦ 𝖳_φ ζ` as a bundle map `Λ³ → Λ³`. -/
noncomputable def opTL (x : D.M) :
    FormBundle D.toSevenManifold 3 x →L[ℝ] FormBundle D.toSevenManifold 3 x :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun β => opTφ (D.φ x) β
       map_add' := slv_opTφ_add (D.φ x)
       map_smul' := slv_opTφ_smul (D.φ x) } : Alt 3 →ₗ[ℝ] Alt 3)

/-- `𝖳_φ` maps smooth 3-forms to smooth 3-forms. -/
theorem isSmoothForm_opTL (w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) :
    TauCeti.IsSmoothForm 𝓘₇ ∞
      (show TauCeti.RoughForm 𝓘₇ D.M ℝ 3 from fun x => opTL D x (w x)) := by
  have hUo : IsOpen {p : Alt 3 × Alt 3 | IsPositive p.1} :=
    isOpen_setOf_isPositive.preimage continuous_fst
  exact chna_isSmoothForm_comp_natural (fun a b => opTφ a b) _ hUo
    (csn_contDiffOn_opTφ.mono (fun p hp => ⟨hp, trivial⟩)) (fun p hp B => isPositive_pullAlt hp B)
    (fun p hp B => csn_opTφ_pullAlt hp B p.2) D.φ w D.smooth hw (fun x => D.positive x)

/-- `ζ ↦ ⟨ι_Z dφ, ζ⟩_φ` as a bundle map `Λ³ → Λ¹`. -/
noncomputable def sdoG1 (x : D.M) :
    FormBundle D.toSevenManifold 3 x →L[ℝ] FormBundle D.toSevenManifold 1 x :=
  sdoGaugeL1 (D.φ x) (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x)

/-- `c ↦ ⟨ι_Z φ, -⋆c⟩_φ` as a bundle map `Λ⁵ → Λ¹`. -/
noncomputable def sdoG2 (x : D.M) :
    FormBundle D.toSevenManifold 5 x →L[ℝ] FormBundle D.toSevenManifold 1 x :=
  sdoGaugeL2 (D.φ x) (D.φ x)

theorem sdoG1_smooth : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
    TauCeti.IsSmoothForm 𝓘₇ ∞
      (show TauCeti.RoughForm 𝓘₇ D.M ℝ 1 from fun x => sdoG1 D x (w x)) := fun w hw =>
  sdo_isSmoothForm_basisForm sdoFG1 sdoFG1_add_Z sdoFG1_smul_Z
    (fun w hw a b B Z => sdoFG1_nat hw a b B Z) sdoFG1_smooth D.φ (TauCeti.mextDeriv D.φ) w
    D.smooth (sdo_dφ_smooth D) hw D.positive

theorem sdoG2_smooth : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 5, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
    TauCeti.IsSmoothForm 𝓘₇ ∞
      (show TauCeti.RoughForm 𝓘₇ D.M ℝ 1 from fun x => sdoG2 D x (w x)) := fun w hw =>
  sdo_isSmoothForm_basisForm sdoFG2 sdoFG2_add_Z sdoFG2_smul_Z
    (fun w hw a b B Z => sdoFG2_nat hw a b B Z) sdoFG2_smooth D.φ D.φ w
    D.smooth D.smooth hw D.positive

theorem sdo_gauge_pt (w a : Alt 3) (c : Alt 5) (d : Alt 4) (ζ : Alt 3) :
    sdoGaugeL2 w a c + sdoGaugeL1 w d ζ =
      basisForm (fun Z => sdoFG2 w a c Z + sdoFG1 w d ζ Z) := by
  rw [sdo_basisForm_add]
  rfl

/-- `ζ ↦ 𝔤*_φ ζ` has a weak form of order `1`:
`pt(G₁) + pt(G₂) ∘ d ∘ pt(⋆)`. -/
theorem isWeakOp_gauge (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) :
    IsWeakOp 7 (FormFibre 3) (FormFibre 1) (SmF D.toSevenManifold 3) (SmF D.toSevenManifold 1)
      (1 : ℝ) (fun w => gaugeForm1 D.φ w) := by
  have h1 := isWeakOp_pt (smoothHom_form (sdoG1 D) (sdoG1_smooth D))
  have hs := isWeakOp_pt (smoothHom_form (starL D) (isSmoothForm_starL D))
  have hd := isWeakOp_d (D := D.toSevenManifold) o (k := 4) (by norm_num)
  have h2 := isWeakOp_pt (smoothHom_form (sdoG2 D) (sdoG2_smooth D))
  have hc := (hs.comp hd).comp h2
  have hc' := hc.mono (r' := (1 : ℝ)) (by norm_num)
  have h1' := h1.mono (r' := (1 : ℝ)) (by norm_num)
  have hsum := IsWeakOp.add smF_locInt smF_add hc' h1'
  refine hsum.congr fun w _ => ?_
  funext x
  exact (sdo_gauge_pt (D.φ x) (D.φ x) _ _ _).trans rfl

/-- The statement of `solvOps_gauge`. -/
theorem solvOps_gauge_derived : ∃ g : HF D.toSevenManifold 3 1 →L[ℝ] HF D.toSevenManifold 1 0,
    ∀ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w → g (smH _ 3 1 w) = smH _ 1 0 (gaugeForm1 D.φ w) := by
  obtain ⟨o, -⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  obtain ⟨T, hT⟩ := exists_clm_form (isWeakOp_gauge D o) (s := 1) (s' := 0) (by norm_num)
  exact ⟨T, fun w hw => hT w hw⟩

/-- The statement of `solvOps_gaugeT`. -/
theorem solvOps_gaugeT_derived : ∃ g : HF D.toSevenManifold 3 1 →L[ℝ] HF D.toSevenManifold 1 0,
    ∀ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      g (smH _ 3 1 w) = smH _ 1 0 (gaugeForm1 D.φ (opTForm D.φ w)) := by
  obtain ⟨o, -⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  have hT := isWeakOp_pt (smoothHom_form (opTL D) (isSmoothForm_opTL D))
  have hc := hT.comp (isWeakOp_gauge D o)
  have hc' : IsWeakOp 7 (FormFibre 3) (FormFibre 1) (SmF D.toSevenManifold 3) (SmF D.toSevenManifold 1)
      (1 : ℝ) (fun w => gaugeForm1 D.φ (opTForm D.φ w)) := by
    have := hc.mono (r' := (1 : ℝ)) (by norm_num)
    refine this.congr fun w _ => ?_
    rfl
  obtain ⟨T, hT'⟩ := exists_clm_form hc' (s := 1) (s' := 0) (by norm_num)
  exact ⟨T, fun w hw => hT' w hw⟩


/-! ### `𝔞` -/

/-- `η ↦ -τ₀ topRatio(ι_Z η ∧ dψ)` as a bundle map `Λ³ → Λ¹`. -/
noncomputable def sdoA1 (x : D.M) :
    FormBundle D.toSevenManifold 3 x →L[ℝ] FormBundle D.toSevenManifold 1 x :=
  (-D.τ₀) • sdoRatA35 (D.φ x) (atPoint (k := 5) (TauCeti.mextDeriv D.ψ) x)

/-- `g ↦ -topRatio(ι_Z g ∧ T₁)` as a bundle map `Λ⁴ → Λ¹`. -/
noncomputable def sdoA2 (x : D.M) :
    FormBundle D.toSevenManifold 4 x →L[ℝ] FormBundle D.toSevenManifold 1 x :=
  -(sdoRatA44 (D.φ x) (D.T₁ x))

theorem sdoA1_smooth : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
    TauCeti.IsSmoothForm 𝓘₇ ∞
      (show TauCeti.RoughForm 𝓘₇ D.M ℝ 1 from fun x => sdoA1 D x (w x)) := by
  intro w hw
  have h := (sdo_isSmoothForm_basisForm sdoF35 sdoF35_add_Z sdoF35_smul_Z
    (fun w hw a b B Z => sdoF35_nat hw a b B Z) sdoF35_smooth D.φ w (TauCeti.mextDeriv D.ψ)
    D.smooth hw (sdo_dψ_smooth D) D.positive).smul (-D.τ₀)
  exact h

theorem sdoA2_smooth : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 4, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
    TauCeti.IsSmoothForm 𝓘₇ ∞
      (show TauCeti.RoughForm 𝓘₇ D.M ℝ 1 from fun x => sdoA2 D x (w x)) := by
  intro w hw
  have h := (sdo_isSmoothForm_basisForm sdoF44 sdoF44_add_Z sdoF44_smul_Z
    (fun w hw a b B Z => sdoF44_nat hw a b B Z) sdoF44_smooth D.φ w D.T₁
    D.smooth hw (sdo_T₁_smooth D) D.positive).neg
  exact h

theorem a_rhs_alt (τ : ℝ) (w η : Alt 3) (b5 : Alt 5) (dη T : Alt 4) :
    ((-τ) • sdoRatA35 w b5) η + (-(sdoRatA44 w T)) dη =
      basisForm (fun Z => -(τ * topRatio w (ContinuousAlternatingMap.wedge (η.curryLeft Z) b5)) -
        topRatio w (ContinuousAlternatingMap.wedge (dη.curryLeft Z) T)) := by
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, rat35A_raw, rat44A_raw]
  have : (fun Z => -(τ * topRatio w (ContinuousAlternatingMap.wedge (η.curryLeft Z) b5)) -
        topRatio w (ContinuousAlternatingMap.wedge (dη.curryLeft Z) T)) =
      fun Z => (-τ) * topRatio w (ContinuousAlternatingMap.wedge (η.curryLeft Z) b5) +
        -(topRatio w (ContinuousAlternatingMap.wedge (dη.curryLeft Z) T)) := by
    funext Z; ring
  rw [this, sdo_basisForm_add, sdo_basisForm_smul, sdo_basisForm_neg]

set_option maxRecDepth 200000 in
theorem a_rhs (D : G2Datum) (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (x : D.M) :
    @Eq (SdoFib D x 1)
      (sdoA1 D x (η x) + sdoA2 D x (atPoint (k := 4) (TauCeti.mextDeriv η) x))
      (basisForm (fun Z => -(D.τ₀ * topRatio (D.φ x)
        (ContinuousAlternatingMap.wedge ((η x).curryLeft Z)
          (atPoint (k := 5) (TauCeti.mextDeriv D.ψ) x))) -
        topRatio (D.φ x)
        (ContinuousAlternatingMap.wedge ((atPoint (k := 4) (TauCeti.mextDeriv η) x).curryLeft Z)
          (D.T₁ x)))) := by
  simp only [sdoA1, sdoA2]
  exact a_rhs_alt D.τ₀ (D.φ x) (η x) (atPoint (k := 5) (TauCeti.mextDeriv D.ψ) x)
    (atPoint (k := 4) (TauCeti.mextDeriv η) x) (D.T₁ x)

set_option maxRecDepth 200000 in
/-- **Proved (was a lemma; see the recipe above).** `aForm D η = A₁ η + A₂ (dη)` pointwise, with
`A₁ = -τ₀ sdoRatA35 φ dψ`, `A₂ = -sdoRatA44 φ T₁`. The `Alt`-valued identity is proved
(`sdo_a_pt` in `Aux5`); same elaboration obstacle as `sdo_noether_eq`. -/
theorem sdo_aForm_eq (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (x : D.M) :
    aForm D η x = sdoA1 D x (η x) + sdoA2 D x (atPoint (k := 4) (TauCeti.mextDeriv η) x) := by
  unfold aForm
  simp only [sdo_trSub D x, sdo_trNeg D x, sdo_trSmul D x]
  rw [a_rhs D η x]

/-- `η ↦ 𝔞(η)` has a weak form of order `1`:
`pt(A₁) + pt(A₂) ∘ d`. -/
theorem isWeakOp_a (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) :
    IsWeakOp 7 (FormFibre 3) (FormFibre 1) (SmF D.toSevenManifold 3) (SmF D.toSevenManifold 1)
      (1 : ℝ) (fun w => aForm D w) := by
  have h1 := isWeakOp_pt (smoothHom_form (sdoA1 D) (sdoA1_smooth D))
  have hd := isWeakOp_d (D := D.toSevenManifold) o (k := 3) (by norm_num)
  have h2 := isWeakOp_pt (smoothHom_form (sdoA2 D) (sdoA2_smooth D))
  have hc := hd.comp h2
  have hc' := hc.mono (r' := (1 : ℝ)) (by norm_num)
  have h1' := h1.mono (r' := (1 : ℝ)) (by norm_num)
  have hsum := IsWeakOp.add smF_locInt smF_add h1' hc'
  refine hsum.congr fun w _ => ?_
  funext x
  exact (sdo_aForm_eq D w x).symm

/-- The statement of `solvOps_a`. -/
theorem solvOps_a_derived : ∃ a : HF D.toSevenManifold 3 1 →L[ℝ] HF D.toSevenManifold 1 0,
    ∀ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w → a (smH _ 3 1 w) = smH _ 1 0 (aForm D w) := by
  obtain ⟨o, -⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  obtain ⟨T, hT⟩ := exists_clm_form (isWeakOp_a D o) (s := 1) (s' := 0) (by norm_num)
  exact ⟨T, fun w hw => hT w hw⟩

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
