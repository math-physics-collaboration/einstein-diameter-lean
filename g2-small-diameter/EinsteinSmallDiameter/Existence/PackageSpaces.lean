import EinsteinSmallDiameter.Existence.LocalScaled
import EinsteinSmallDiameter.Existence.CoreLiouville
import EinsteinSmallDiameter.Existence.WeakExtDeriv
import EinsteinSmallDiameter.Models.Hypotheses
import EinsteinSmallDiameter.Existence.SpacesIntegrals
import EinsteinSmallDiameter.Existence.AtlasSmoothFinite

/-!
# The Banach spaces on a datum, and the remaining operators

Vocabulary for the concrete analytic package:
* `basisForm`: a 1-form from its values on the basis (as `gaugeForm`);
* `diracForm φ V u`: the 1-form `Z ↦ 𝔻_φ(V,u)(Z)` (`(ι_Zψ)∧μ(V,u) = 𝔻(Z) vol`);
* `noetherForm φ τ₀ f df`: the 1-form `Z ↦ τ₀⁻¹ B_φ(f)(Z)/vol`,
  `B_φ(f)(Z) = -(ι_Zφ)∧df + (ι_Z dφ)∧f` (the Noether identity; `df` the weak derivative);
* `PiK`, `piK4`, `intU`: `Π_K η = (∫⟨η,κ_a⟩dμ)_a`, `|τ₀|⁻¹π_K(f) = |τ₀|⁻¹(∫κ_a∧f/vol dμ)_a`,
  `∫u dμ` for `μ = normVol`.
* `Spaces`: the Banach spaces `X` (slice, `C^{1,α}_δ`), `V` (`𝔙`), `Y` (graph norm with weak `d`
  and the `π_K` term), `W` (1-forms, `C^{0,α}_{δ;1}`), as a structure recording their defining
  properties. Lemma `exists_spaces`: they exist (subtypes of finite norm; completeness from
  `HasWeakExtDerivOn.of_tendstoLocallyUniformlyOn` and Hölder completeness).

`exists_spaces` is proved from the lemmas of `SpacesLeaves.lean` and `SpacesIntegrals.lean`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set MeasureTheory

namespace EinsteinSmallDiameter
namespace Existence

open Models Assembly

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- The 1-form with values `f (eᵢ)` on the standard basis. -/
noncomputable def basisForm (f : E7 → ℝ) : Alt 1 :=
  ∑ i, f (E7.e i) • ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1) (E7.coord i)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]

/-- `𝔻_φ(V,u)` as a 1-form: `Z ↦ ((ι_Zψ) ∧ μ_φ(V,u)) / vol_φ`. -/
noncomputable def diracForm (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (V : (x : M) → TangentSpace 𝓘₇ x)
    (u : M → ℝ) : TauCeti.RoughForm 𝓘₇ M ℝ 1 :=
  fun x => basisForm fun Z => topRatio (φ x)
    (ContinuousAlternatingMap.wedge ((Theta (φ x)).curryLeft Z) (atPoint (k := 4) (muGen φ V u) x))

/-- `τ₀⁻¹ B_φ(f)/vol` as a 1-form, `B_φ(f)(Z) = -(ι_Zφ)∧df + (ι_Z dφ)∧f` (the Noether identity), with `df`
supplied (the weak derivative). -/
noncomputable def noetherForm (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (τ₀ : ℝ)
    (f : TauCeti.RoughForm 𝓘₇ M ℝ 4) (df : TauCeti.RoughForm 𝓘₇ M ℝ 5) :
    TauCeti.RoughForm 𝓘₇ M ℝ 1 :=
  fun x => τ₀⁻¹ • basisForm fun Z => topRatio (φ x)
    (-(ContinuousAlternatingMap.wedge ((φ x).curryLeft Z) (atPoint (k := 5) df x) : Alt 7) +
      (ContinuousAlternatingMap.wedge ((atPoint (k := 4) (TauCeti.mextDeriv φ) x).curryLeft Z)
        (atPoint (k := 4) f x) : Alt 7))

-- `G2Datum.PiK`, `G2Datum.piK4`, `G2Datum.intU` are defined in `SpacesIntegrals.lean`.

/-- **The spaces of one member**, Route A slice, weight `δ`,
in the atlas `A`. -/
structure Spaces (D : G2Datum) {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α) (δ : ℝ)
    (κ : Fin 7 → TauCeti.RoughForm 𝓘₇ D.M ℝ 3) where
  X : Type
  V : Type
  Y : Type
  W : Type
  [nX : NormedAddCommGroup X] [sX : NormedSpace ℝ X] [cX : CompleteSpace X]
  [nV : NormedAddCommGroup V] [sV : NormedSpace ℝ V] [cV : CompleteSpace V]
  [nY : NormedAddCommGroup Y] [sY : NormedSpace ℝ Y]
  [nW : NormedAddCommGroup W] [sW : NormedSpace ℝ W]
  toForm : X →ₗ[ℝ] TauCeti.RoughForm 𝓘₇ D.M ℝ 3
  toVF : V →ₗ[ℝ] ((x : D.M) → TangentSpace 𝓘₇ x)
  toFn : V →ₗ[ℝ] (D.M → ℝ)
  toForm4 : Y →ₗ[ℝ] TauCeti.RoughForm 𝓘₇ D.M ℝ 4
  dY : Y →ₗ[ℝ] TauCeti.RoughForm 𝓘₇ D.M ℝ 5
  toForm1 : W →ₗ[ℝ] TauCeti.RoughForm 𝓘₇ D.M ℝ 1
  πK : Y →L[ℝ] EuclideanSpace ℝ (Fin 7)
  /-- `X = {η ∈ C^{1,α}_δ : 𝔤*(𝖳η) = 0}`, norm `‖η‖_{C^{1,α}_δ}`. -/
  normX : ∀ η, ‖η‖ = (A.weightedNorm 1 δ 0 (toForm η)).toReal
  finX : ∀ η, A.weightedNorm 1 δ 0 (toForm η) ≠ ⊤
  c1X : ∀ η, TauCeti.IsSmoothForm 𝓘₇ 1 (toForm η)
  sliceX : ∀ η, GaugeCondT D.φ (toForm η)
  memX : ∀ η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3, TauCeti.IsSmoothForm 𝓘₇ ∞ η → GaugeCondT D.φ η →
    ∃ x, toForm x = η
  /-- `𝔙`: pairs `(V,u)` in `C^{1,α}_δ` with `d*V♭ = 0`, `∫u = 0`. -/
  normV : ∀ v, ‖v‖ = (A.weightedNorm 1 δ 0 (flatφ D.φ (toVF v)) +
    A.weightedNorm 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ (toFn v))).toReal
  admV : ∀ v, (∀ x, codiff1 D.φ (flatφ D.φ (toVF v)) x = 0) ∧ D.intU (toFn v) = 0
  memV : ∀ (V' : (x : D.M) → TangentSpace 𝓘₇ x) (u' : D.M → ℝ),
    ContMDiff 𝓘₇ (𝓘(ℝ, E7).prod 𝓘(ℝ, E7)) ∞ (fun x => (⟨x, V' x⟩ : TangentBundle 𝓘₇ D.M)) →
    ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u' → (∀ x, codiff1 D.φ (flatφ D.φ V') x = 0) → D.intU u' = 0 →
    ∃ v, toVF v = V' ∧ toFn v = u'
  /-- `Y`: `‖f‖ = ‖f‖_{C^{0,α}_{δ;1}} + |τ₀|⁻¹‖df‖_{C^{0,α}_{δ;1}} + |τ₀|⁻¹|π_K f|` (the `Y,K` norm). -/
  normY : ∀ f, ‖f‖ = (A.weightedNorm 0 δ 1 (toForm4 f)).toReal +
    |D.τ₀|⁻¹ * (A.weightedNorm 0 δ 1 (dY f)).toReal + ‖πK f‖
  weakY : ∀ f, A.HasWeakExtDeriv (toForm4 f) (dY f)
  πK_eq : ∀ f, πK f = D.piK4 κ (toForm4 f)
  inj4 : Function.Injective toForm4
  memY : ∀ f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4, TauCeti.IsSmoothForm 𝓘₇ ∞ f → ∃ y, toForm4 y = f
  /-- `W`: 1-forms with `‖·‖_{C^{0,α}_{δ;1}}`. -/
  normW : ∀ w, ‖w‖ = (A.weightedNorm 0 δ 1 (toForm1 w)).toReal
  inj1 : Function.Injective toForm1
  /-- Finiteness of the `Y`-norm components (the norms above use `toReal`, which turns `⊤` into `0`;
  needed so that `‖f‖_Y` really dominates the weighted norms, e.g. in `hcor_of_ED`). -/
  finY : ∀ f, A.weightedNorm 0 δ 1 (toForm4 f) ≠ ⊤ ∧ A.weightedNorm 0 δ 1 (dY f) ≠ ⊤
  /-- Finiteness of the `V`-norm components (as `finY`; needed by `thm_Eg` in `hEg_of_Eg`). -/
  finV : ∀ v, A.weightedNorm 1 δ 0 (flatφ D.φ (toVF v)) ≠ ⊤ ∧
    A.weightedNorm 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ (toFn v)) ≠ ⊤
  /-- Finiteness of the `W`-norm (as `finY`). -/
  finW : ∀ w, A.weightedNorm 0 δ 1 (toForm1 w) ≠ ⊤
  /-- `C¹` regularity of elements of `V` (hypothesis of `thm_Eg`). -/
  c1V : ∀ v, TauCeti.IsSmoothForm 𝓘₇ 1 (flatφ D.φ (toVF v)) ∧
    ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 (toFn v)
  /-- Every pair `(f, df)` of finite weighted norm with `df` the weak derivative of `f` lies in `Y`
  (not only smooth ones): needed to define `P`, `μ`, `N` as maps into `Y`. -/
  memY' : ∀ (f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) (df : TauCeti.RoughForm 𝓘₇ D.M ℝ 5),
    A.weightedNorm 0 δ 1 f ≠ ⊤ → A.weightedNorm 0 δ 1 df ≠ ⊤ → A.HasWeakExtDeriv f df →
    ∃ y, toForm4 y = f ∧ dY y = df
  /-- Every 1-form of finite weighted norm lies in `W` (needed to define `B`, `𝔻` into `W`). -/
  memW' : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 1, A.weightedNorm 0 δ 1 w ≠ ⊤ → ∃ x, toForm1 x = w

attribute [instance] Spaces.nX Spaces.sX Spaces.cX Spaces.nV Spaces.sV Spaces.cV Spaces.nY
  Spaces.sY Spaces.nW Spaces.sW

/-- **The spaces exist** (proved from the lemmas of `SpacesLeaves.lean` and
`SpacesIntegrals.lean`). `X`, `𝔙`, `Y`, `W` are `ESub S N`
for the submodules `subX`, `subV`, `subY`, `sub0` of forms of finite weighted norm
(`SpacesBuild.lean`), normed by `(N ·).toReal`; completeness of `X`, `𝔙` from
`exists_limit_one` (`SpacesComplete.lean`); `Y` = pairs `(f, h)` with the weak relation. -/
theorem exists_spaces (D : G2Datum) {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α) (hA : A.SmoothFinite)
    (hc₀ : 0 < c₀) (hα : 0 < α) (hα1 : α < 1) (δ : ℝ) (κ : Fin 7 → TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hκ : ∀ a, TauCeti.IsSmoothForm 𝓘₇ ∞ (κ a)) :
    Nonempty (Spaces D A δ κ) := by
  obtain ⟨Cπ, hCπ, hπb⟩ := D.piK4_bound' A hc₀ δ κ hκ
  obtain ⟨CI, hCI, hIb⟩ := D.intU_bound' A hc₀ δ
  have hc : 0 < |D.τ₀|⁻¹ := inv_pos.2 (abs_pos.2 D.τ₀_ne)
  -- the four submodules and norms
  set SX := A.subX δ
  set NX := A.weightedNorm 1 δ 0 (k := 3)
  set SW := A.sub0 1 δ 1
  set NW := A.weightedNorm 0 δ 1 (k := 1)
  set SY := A.subY hα δ
  set NY := A.NY δ |D.τ₀|⁻¹ (D.piK4 κ)
  have hIadd := D.intU_add'
  set SV := A.subV δ D.intU hIadd D.intU_smul'
  set NV := A.NV δ
  have fX : Fact (ENormOn SX NX) := ⟨A.enormOn_subX hc₀ δ⟩
  have fW : Fact (ENormOn SW NW) := ⟨A.enormOn_sub0 hc₀ 1 δ 1⟩
  have fY : Fact (ENormOn SY NY) := ⟨A.enormOn_subY hc₀ hα δ _ hc _
    (D.piK4_add' A hc₀ hα δ κ hκ) (D.piK4_smul' κ)⟩
  have fV : Fact (ENormOn SV NV) := ⟨A.enormOn_subV hc₀ δ _ hIadd D.intU_smul'⟩
  have cX : CompleteSpace (ESub SX NX) := ESub.completeSpace (A.complete_subX hc₀ δ)
  have cV : CompleteSpace (ESub SV NV) := ESub.completeSpace
    (A.complete_subV hc₀ δ _ hIadd D.intU_smul' CI hCI (fun u hu => hIb u hu))
  have hπb' : ∀ y : ESub SY NY, ‖D.piK4 κ (ESub.val SY NY y).1‖ ≤ ‖y‖ := by
    intro y
    rw [ESub.norm_def]
    have hfin := ESub.N_ne_top (S := SY) (N := NY) y
    rw [← toReal_enorm]
    exact ENNReal.toReal_mono hfin le_add_self
  let πK : ESub SY NY →L[ℝ] EuclideanSpace ℝ (Fin 7) :=
    LinearMap.mkContinuous
      { toFun := fun y => D.piK4 κ (ESub.val SY NY y).1
        map_add' := fun y z => by
          simp only [map_add, Prod.fst_add]
          exact D.piK4_add' A hc₀ hα δ κ hκ _ _ (ESub.val_mem SY NY y).1 (ESub.val_mem SY NY z).1
        map_smul' := fun c y => by
          simp only [map_smul, Prod.smul_fst, RingHom.id_apply]
          exact D.piK4_smul' κ c _ }
      1 (fun y => by simpa using hπb' y)
  have hweak_smooth : ∀ f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4, TauCeti.IsSmoothForm 𝓘₇ ∞ f →
      A.HasWeakExtDeriv f (TauCeti.mextDeriv f) := by
    intro f hf x
    have e : chartReading (A.chart x) (TauCeti.mextDeriv f) = extDeriv (chartReading (A.chart x) f) :=
      funext fun p => chartReading_mextDeriv (A.chart x) ((A.smooth x).of_le (by simp)) f
        (hf.of_le (by simp)) p
    rw [e]
    exact hasWeakExtDerivOn_extDeriv isOpen_ball
      (contDiff_chartReading (A.chart x) (A.smooth x) f (hf.of_le (by simp))).contDiffOn
  exact ⟨{
    X := ESub SX NX
    V := ESub SV NV
    Y := ESub SY NY
    W := ESub SW NW
    toForm := ESub.val SX NX
    toVF := (LinearMap.fst ℝ _ _).comp (ESub.val SV NV)
    toFn := (LinearMap.snd ℝ _ _).comp (ESub.val SV NV)
    toForm4 := (LinearMap.fst ℝ _ _).comp (ESub.val SY NY)
    dY := (LinearMap.snd ℝ _ _).comp (ESub.val SY NY)
    toForm1 := ESub.val SW NW
    πK := πK
    normX := fun η => ESub.norm_def η
    finX := fun η => ESub.N_ne_top η
    c1X := fun η => (ESub.val_mem SX NX η).1
    sliceX := fun η => (ESub.val_mem SX NX η).2.2
    memX := fun η hη hg => ⟨ESub.mk SX NX η ⟨hη.of_le (by simp),
      hA 3 1 le_rfl δ 0 η hη, hg⟩, rfl⟩
    normV := fun v => ESub.norm_def v
    admV := fun v => ⟨(ESub.val_mem SV NV v).2.2.2.2.1, (ESub.val_mem SV NV v).2.2.2.2.2⟩
    memV := fun V' u' hV hu hcod hint => by
      have hfl := isSmoothForm_flatφ D V' hV
      have hu' : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.RoughForm.ofFunction 𝓘₇ u') :=
        (TauCeti.isSmoothForm_ofFunction_iff (I := 𝓘₇)).2 hu
      exact ⟨ESub.mk SV NV (V', u') ⟨hfl.of_le (by simp), hu.of_le (by simp),
        hA _ 1 le_rfl δ 0 _ hfl,
        hA _ 1 le_rfl δ 0 _ hu', hcod, hint⟩, rfl, rfl⟩
    normY := fun y => by
      have hy := ESub.val_mem SY NY y
      rw [ESub.norm_def]
      show (A.weightedNorm 0 δ 1 (ESub.val SY NY y).1 + ENNReal.ofReal |D.τ₀|⁻¹ *
        A.weightedNorm 0 δ 1 (ESub.val SY NY y).2 + ‖D.piK4 κ (ESub.val SY NY y).1‖ₑ).toReal = _
      rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hy.1, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        hy.2.1⟩) enorm_ne_top, ENNReal.toReal_add hy.1 (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        hy.2.1), ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, toReal_enorm]
      rfl
    weakY := fun y => (ESub.val_mem SY NY y).2.2
    πK_eq := fun y => rfl
    inj4 := fun y z h => by
      have hy := ESub.val_mem SY NY y
      have hz := ESub.val_mem SY NY z
      have h' : (ESub.val SY NY y).1 = (ESub.val SY NY z).1 := h
      have hz2 : A.HasWeakExtDeriv (ESub.val SY NY y).1 (ESub.val SY NY z).2 := h' ▸ hz.2.2
      exact ESub.val_injective SY NY (Prod.ext h'
        (A.hasWeakExtDeriv_unique hc₀ hα δ 1 hy.2.1 hz.2.1 hy.2.2 hz2))
    memY := fun f hf => ⟨ESub.mk SY NY (f, TauCeti.mextDeriv f)
      ⟨hA 4 0 (by norm_num) δ 1 f hf,
        hA 5 0 (by norm_num) δ 1 _
          (TauCeti.isSmoothForm_mextDeriv hf (by simp)), hweak_smooth f hf⟩, rfl⟩
    normW := fun w => ESub.norm_def w
    inj1 := ESub.val_injective SW NW
    finY := fun y => ⟨(ESub.val_mem SY NY y).1, (ESub.val_mem SY NY y).2.1⟩
    finV := fun v => ⟨(ESub.val_mem SV NV v).2.2.1, (ESub.val_mem SV NV v).2.2.2.1⟩
    finW := fun w => ESub.N_ne_top w
    c1V := fun v => ⟨(ESub.val_mem SV NV v).1, (ESub.val_mem SV NV v).2.1⟩
    memY' := fun f df hf hdf hw => ⟨ESub.mk SY NY (f, df) ⟨hf, hdf, hw⟩, rfl, rfl⟩
    memW' := fun w hw => ⟨ESub.mk SW NW w hw, rfl⟩ }⟩

end Existence
end EinsteinSmallDiameter
