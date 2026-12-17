import EinsteinSmallDiameter.Existence.SolvCore
import EinsteinSmallDiameter.Existence.SolvIndex
import EinsteinSmallDiameter.Existence.SolvSmooth
import EinsteinSmallDiameter.Existence.AdmPair

/-!
# Layer 0: from the Hilbert-space data of one member to `SolvSmooth` (assembly)

`SolvInstData D` collects, for one datum `D`, exactly what the abstract layer (`SolvCore.lean`,
`SolvIndex.lean`) needs, on the slice `𝔤*η = 0` (where the compressed operator is
maximal), plus the transfer to the Route A slice `𝔤*(𝖳η) = 0` and the links to forms on `M`.
Its fields are produced from Sobolev spaces of forms in `SolvInstAssemble.lean`.

Proved here:
* `isFredholm_index_nonneg_homotopy_zero`: Steps 1, 2 and 4 without injectivity: `𝔏₀` (slice `𝔤*η = 0`)
  is Fredholm with `index ≥ 0`;
* `SolvInstData.solvSmooth`: with the injectivity hypothesis `InjOnSmooth D` (I1,
  supplied by the a priori estimate), `SolvSmooth D (GaugeCondT D.φ) (AdmPair D)` holds, in exactly the
  form consumed by `existence_main` (`PackageFields.lean`).
-/

open scoped RealInnerProductSpace Manifold ContDiff
open ContinuousLinearMap Set

set_option linter.unusedSectionVars false

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

namespace Solv

variable {X V Y G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Proved (Steps 1, 2, 4 without injectivity).** Under the hypotheses of
`surjective_homotopy_zero` minus injectivity, `𝔏₀` is Fredholm with `index ≥ 0`. -/
theorem isFredholm_index_nonneg_homotopy_zero (P R : X →L[ℝ] Y) (μ : V →L[ℝ] Y)
    (K : ℝ → X × V →L[ℝ] G) (hK : ∀ t, IsCompactOperator (K t)) (C : ℝ → ℝ)
    (hest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, ‖z‖ ≤ C t * ‖homotopy P R μ t z‖ + ‖K t z‖)
    (β : Y →L[ℝ] V) (hβμ : ∀ v, β (μ v) = v) (hβA : ∀ x, β ((P - R) x) = 0)
    (hA : ((P - R).codRestrict (LinearMap.ker (β : Y →ₗ[ℝ] V)) hβA).IsFredholm)
    (hAind : 0 ≤ ((P - R).codRestrict (LinearMap.ker (β : Y →ₗ[ℝ] V)) hβA).index) :
    (homotopy P R μ 0).IsFredholm ∧ 0 ≤ (homotopy P R μ 0).index := by
  obtain ⟨hF, hI⟩ := isFredholm_coprod_neg_of_split (P - R) μ β hβμ hβA hA
  have hF1 : (homotopy P R μ 1).IsFredholm := by rw [homotopy_one]; exact hF
  have hcont := (continuous_homotopy P R μ).continuousOn (s := Icc (0 : ℝ) 1)
  have hker : ∀ t ∈ Icc (0 : ℝ) 1, FiniteDimensional ℝ (homotopy P R μ t).ker :=
    fun t ht => finiteDimensional_ker_of_compact_estimate _ (hK t) (hest t ht)
  have hrange : ∀ t ∈ Icc (0 : ℝ) 1, IsClosed ((homotopy P R μ t).range : Set Y) :=
    fun t ht => isClosed_range_of_compact_estimate _ (hK t) (hest t ht)
  have hFall : ∀ t ∈ Icc (0 : ℝ) 1, (homotopy P R μ t).IsFredholm := fun t ht =>
    ContinuousOn.isFredholm_of_isPreconnected hcont hker hrange isPreconnected_Icc
      (right_mem_Icc.2 zero_le_one) hF1 ht
  refine ⟨hFall 0 (left_mem_Icc.2 zero_le_one), ?_⟩
  rw [ContinuousOn.index_eq_of_isPreconnected hcont hFall isPreconnected_Icc
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one), homotopy_one, hI]
  exact hAind

end Solv

/-- **(I1).** Smooth kernel elements of `𝔏` on the Route A slice vanish: if
`η, V, u` are smooth, `𝔤*(𝖳η) = 0`, `(V,u)` admissible and `P_φη - μ_φ(V,u) = 0`, then all vanish.
Supplied by the a priori estimate (`SolvInstInj.lean`). -/
def InjOnSmooth (D : G2Datum) : Prop :=
  ∀ (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ),
    TauCeti.IsSmoothForm 𝓘₇ ∞ η →
    ContMDiff 𝓘₇ (𝓘(ℝ, E7).prod 𝓘(ℝ, E7)) ∞ (fun x => (⟨x, V x⟩ : TangentBundle 𝓘₇ D.M)) →
    ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u → GaugeCondT D.φ η → AdmPair D V u → D.P η - D.μ V u = 0 →
    η = 0 ∧ V = 0 ∧ u = 0

/-- **The Hilbert-space data of one member**. Slice `𝔤*η = 0`: `X` (`H¹`
3-forms with `𝔤*η = 0`), `V` (`H¹` admissible pairs), `Y = {f ∈ L²(Λ⁴) : df ∈ L²}` (Hilbert),
`E = {η ∈ 𝒮² : dη ∈ L²}`, `Hs = 𝒮²` (Hilbert); Route A slice `XT`; compact targets in `G`. -/
structure SolvInstData (D : G2Datum) where
  X : Type
  XT : Type
  V : Type
  Y : Type
  E : Type
  Hs : Type
  G : Type
  GA : Type
  [nX : NormedAddCommGroup X] [sX : NormedSpace ℝ X] [cX : CompleteSpace X]
  [nXT : NormedAddCommGroup XT] [sXT : NormedSpace ℝ XT] [cXT : CompleteSpace XT]
  [nV : NormedAddCommGroup V] [sV : NormedSpace ℝ V] [cV : CompleteSpace V]
  [nY : NormedAddCommGroup Y] [iY : InnerProductSpace ℝ Y] [cY : CompleteSpace Y]
  [nE : NormedAddCommGroup E] [sE : NormedSpace ℝ E] [cE : CompleteSpace E]
  [nHs : NormedAddCommGroup Hs] [iHs : InnerProductSpace ℝ Hs] [cHs : CompleteSpace Hs]
  [nG : NormedAddCommGroup G] [sG : NormedSpace ℝ G]
  [nGA : NormedAddCommGroup GA] [sGA : NormedSpace ℝ GA]
  /-- `P_φ`, `𝖱 = ⋆𝔤G𝔞`, `μ_φ` on the slice `𝔤*η = 0`. -/
  P : X →L[ℝ] Y
  R : X →L[ℝ] Y
  μ : V →L[ℝ] Y
  /-- Step 1: compact-remainder estimate for each `𝔏_t`. -/
  K : ℝ → X × V →L[ℝ] G
  hK : ∀ t, IsCompactOperator (K t)
  C : ℝ → ℝ
  hest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, ‖z‖ ≤ C t * ‖Solv.homotopy P R μ t z‖ + ‖K t z‖
  /-- Step 2: `β = (τ₀𝔻⁽¹⁾)⁻¹ ∘ B_φ`. -/
  β : Y →L[ℝ] V
  hβμ : ∀ v, β (μ v) = v
  hβA : ∀ x, β ((P - R) x) = 0
  /-- Step 3: the compressed operator `A = Π⋆P` on `E`. -/
  ι : E →L[ℝ] Hs
  hι : Function.Injective ι
  A : E →L[ℝ] Hs
  KA : E →L[ℝ] GA
  hKA : IsCompactOperator KA
  CA : ℝ
  hestA : ∀ x, ‖x‖ ≤ CA * ‖A x‖ + ‖KA x‖
  hmax : ∀ z h : Hs, (∀ x : E, ⟪z, A x⟫ = ⟪h, ι x⟫) → ∃ y : E, ι y = z ∧ A y = h
  i : X →L[ℝ] E
  j : LinearMap.ker (β : Y →ₗ[ℝ] V) →L[ℝ] Hs
  hcomm : ∀ x, A (i x) = j ((P - R).codRestrict (LinearMap.ker (β : Y →ₗ[ℝ] V)) hβA x)
  hi : Function.Injective i
  hj : Function.Injective j
  hjd : DenseRange j
  hreg : ∀ x y, A x = j y → ∃ x', i x' = x
  /-- The slice change `Π_𝖳 : X ≃ XT` and `P` on the Route A slice. -/
  PT : XT →L[ℝ] Y
  Φ : X ≃L[ℝ] XT
  KT : X × V →L[ℝ] Y
  hKT : IsCompactOperator KT
  hconj : ∀ z : X × V, PT (Φ z.1) - μ z.2 = Solv.homotopy P R μ 0 z - KT z
  /-- Links to forms on `M` (Route A slice), as *representation relations* (an element of a
  Sobolev space is represented by a form when their distributions agree; only smooth
  representatives are ever used). -/
  repX : XT → TauCeti.RoughForm 𝓘₇ D.M ℝ 3 → Prop
  repV : V → ((x : D.M) → TangentSpace 𝓘₇ x) → (D.M → ℝ) → Prop
  repY : Y → TauCeti.RoughForm 𝓘₇ D.M ℝ 4 → Prop
  rep_eq : ∀ x v η Vf u, repX x η → repV v Vf u → repY (PT x - μ v) (D.P η - D.μ Vf u)
  repY_inj : ∀ y f f', repY y f → repY y f' → f = f'
  repY_zero : repY 0 0
  memY : ∀ f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4, TauCeti.IsSmoothForm 𝓘₇ ∞ f → ∃ y, repY y f
  /-- Regularity: solutions with smooth right-hand side are smooth, in the slice and
  admissible. -/
  smooth_sol : ∀ x v f, repY (PT x - μ v) f → TauCeti.IsSmoothForm 𝓘₇ ∞ f →
    ∃ (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (Vf : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ),
      TauCeti.IsSmoothForm 𝓘₇ ∞ η ∧
      ContMDiff 𝓘₇ (𝓘(ℝ, E7).prod 𝓘(ℝ, E7)) ∞ (fun y => (⟨y, Vf y⟩ : TangentBundle 𝓘₇ D.M)) ∧
      ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u ∧ GaugeCondT D.φ η ∧ AdmPair D Vf u ∧ repX x η ∧ repV v Vf u
  repX_zero : ∀ x, repX x 0 → x = 0
  repV_zero : ∀ v, repV v 0 0 → v = 0

attribute [instance] SolvInstData.nX SolvInstData.sX SolvInstData.cX SolvInstData.nXT
  SolvInstData.sXT SolvInstData.cXT SolvInstData.nV SolvInstData.sV SolvInstData.cV
  SolvInstData.nY SolvInstData.iY SolvInstData.cY SolvInstData.nE SolvInstData.sE
  SolvInstData.cE SolvInstData.nHs SolvInstData.iHs SolvInstData.cHs SolvInstData.nG
  SolvInstData.sG SolvInstData.nGA SolvInstData.sGA

namespace SolvInstData

variable {D : G2Datum} (S : SolvInstData D)

/-- `𝔏` on the Route A slice. -/
noncomputable def LT : S.XT × S.V →L[ℝ] S.Y := S.PT.coprod (-S.μ)

/-- `𝔏` on the Route A slice is Fredholm with `index ≥ 0` (Steps 1-4 on the
slice `𝔤*η = 0`, then the compact-perturbation transfer). -/
theorem isFredholm_LT : S.LT.IsFredholm ∧ 0 ≤ S.LT.index := by
  obtain ⟨hAF, hAI⟩ := Solv.isFredholm_index_nonneg_of_maximal_regularity S.ι S.hι S.A S.KA
    S.hKA S.hestA S.hmax _ S.i S.j S.hcomm S.hi S.hj S.hjd S.hreg
  obtain ⟨hF0, hI0⟩ := Solv.isFredholm_index_nonneg_homotopy_zero S.P S.R S.μ S.K S.hK S.C
    S.hest S.β S.hβμ S.hβA hAF hAI
  refine Solv.isFredholm_index_nonneg_of_compact_conj hF0 hI0 S.LT
    (S.Φ.prodCongr (ContinuousLinearEquiv.refl ℝ S.V)) S.KT S.hKT fun z => ?_
  simp only [LT, ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply,
    coprod_apply, neg_apply, ← sub_eq_add_neg]
  exact S.hconj z

/-- With (I1), `𝔏` on the Route A slice is injective. -/
theorem injective_LT (hI : InjOnSmooth D) : Function.Injective S.LT := by
  refine (injective_iff_map_eq_zero S.LT).mpr ?_
  rintro ⟨x, v⟩ h
  have h' : S.PT x - S.μ v = 0 := by
    simpa [LT, sub_eq_add_neg] using h
  have h0 : S.repY (S.PT x - S.μ v) 0 := by rw [h']; exact S.repY_zero
  obtain ⟨η, Vf, u, hη, hV, hu, hsl, had, hx, hv⟩ := S.smooth_sol x v 0 h0
    (TauCeti.IsSmoothForm.zero (I := 𝓘₇) (M := D.M) (F := ℝ) (k := 4) ∞)
  have heq : D.P η - D.μ Vf u = 0 := S.repY_inj _ _ _ (S.rep_eq x v η Vf u hx hv) h0
  obtain ⟨h1, h2, h3⟩ := hI η Vf u hη hV hu hsl had heq
  subst h1 h2 h3
  have hx0 : x = 0 := S.repX_zero x hx
  have hv0 : v = 0 := S.repV_zero v hv
  simp [hx0, hv0]

/-- **Proved. `SolvSmooth` from the data and (I1)**, in the form consumed by `existence_main`. -/
theorem solvSmooth (S : SolvInstData D) (hI : InjOnSmooth D) :
    SolvSmooth D (GaugeCondT D.φ) (AdmPair D) := by
  intro f hf
  obtain ⟨y, hy⟩ := SolvInstData.memY S f hf
  obtain ⟨hF, hind⟩ := S.isFredholm_LT
  obtain ⟨⟨x, v⟩, hxv⟩ := Solv.surjective_of_index_nonneg hF hind (S.injective_LT hI) y
  have h' : S.PT x - S.μ v = y := by simpa [LT, sub_eq_add_neg] using hxv
  obtain ⟨η, Vf, u, hη, hV, hu, hsl, had, hx, hv⟩ := S.smooth_sol x v f (by rw [h']; exact hy) hf
  refine ⟨η, Vf, u, hη, hV, hu, hsl, had, ?_⟩
  have := S.rep_eq x v η Vf u hx hv
  rw [h'] at this
  exact S.repY_inj _ _ _ this hy

end SolvInstData

end Existence
end EinsteinSmallDiameter
