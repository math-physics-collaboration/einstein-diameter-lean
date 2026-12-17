import EinsteinSmallDiameter.AHBuild.Space
import EinsteinSmallDiameter.AHBuild.FieldsP5Aux1
import EinsteinSmallDiameter.AHBuild.FieldsF3Aux1
import EinsteinSmallDiameter.AHBuild.FieldsPAux1
import EinsteinSmallDiameter.AHBuild.FieldsF9Aux1
import EinsteinSmallDiameter.AHBuild.FieldsP1Aux1
import EinsteinSmallDiameter.AHBuild.FieldsF6Aux1
import EinsteinSmallDiameter.AHBuild.FieldsP7Aux1
import EinsteinSmallDiameter.AHBuild.FieldsF7Aux1
import EinsteinSmallDiameter.AHBuild.FieldsF0Aux1
import EinsteinSmallDiameter.AHBuild.FieldsP8Aux2
import TauCeti.Geometry.Manifold.Orientation.OpenSubset

/-!
# L7, blocks F and P: the action, the radial function, the parametrization, the orientation

Definitions (`rotY`, `rY`, `paramY`, `orientY`) and the remaining fields of
`AHL2.AtiyahHitchinGeometry`, each with its route.
-/

open scoped ContDiff Manifold
open Bundle EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Construction.AHEndModel
  EinsteinSmallDiameter.AHClassical TopologicalSpace

namespace EinsteinSmallDiameter.AHBuild

/-! ### Membership lemmas (needed by the definitions) -/

/-- **Lemma F0a.** Rotations preserve `Yset`. Route: `Sinv y ∈ S⁴ ∖ {pole}`; `A S Aᵀ ∈ S⁴` with the same
determinant (`det_mul`, `det A = 1`), hence `≠ pole` (`det pole = −1/(3√6)` is excluded) and
`Sinv (stereo (A S Aᵀ)) = A S Aᵀ` (lemma G-stereo: `Sinv ∘ stereo = id` on `S⁴ ∖ {pole}`). -/
theorem rotE4_mem (A : SO3) {y : E4} (hy : y ∈ Yset) : rotE4 A y ∈ Yset := by
  exact FieldsF0Aux1.rotE4_mem A hy

/-- **Lemma F0b.** `paramE4 z ∈ Yset` for `|z|² > π`. Route: `PhiZ z = R Λ Rᵀ` with `R ∈ SO(3)`
(`AHClassical.Rz_mem`), `det = λ₁λ₂λ₃ > −1/(3√6)` because `k₁ < 1` (test (4)); `Sinv ∘ stereo = id`. -/
theorem paramE4_mem {z : C2} (hz : Real.pi < sqNorm z) : paramE4 z ∈ Yset := by
  exact FieldsF0Aux1.paramE4_mem hz

/-- **Lemma F0c.** The base point `stereo Λ(0)` (a bolt point) lies in `Yset`. -/
theorem base_mem : stereo (LamK1 0) ∈ Yset := by
  exact FieldsF0Aux1.base_mem

/-! ### Definitions of the fields -/

/-- The action of `SO(3)` on `AHY`: `y ↦ stereo(A Sinv(y) Aᵀ)`. -/
noncomputable def rotY (A : SO3) (y : AHY) : AHY :=
  show ↥Yset from ⟨rotE4 A (toE4 y), rotE4_mem A (show ↥Yset from y).2⟩

/-- The radial function `r = 2(1 + √μ) K(μ)` (`= |z|²` on principal orbits, `= π` on the bolt). -/
noncomputable def rY (y : AHY) : ℝ := rOfMu (muOfS (Sinv (toE4 y)))

/-- A bolt point of `AHY` (value of `paramY` outside `{|z|² > π}`). -/
noncomputable def basePt : AHY := show ↥Yset from ⟨stereo (LamK1 0), base_mem⟩

/-- The parametrization of the principal orbits: `z ↦ stereo(R(z) Λ R(z)ᵀ)` on `{|z|² > π}`. -/
noncomputable def paramY (z : C2) : AHY := by
  classical
  exact if h : Real.pi < sqNorm z then show ↥Yset from ⟨paramE4 z, paramE4_mem h⟩ else basePt

/-- The standard orientation of `E4`. -/
noncomputable def oE4 : Orientation ℝ E4 (Fin 4) :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation

/-- `card (Fin 4) = dim E4`. -/
theorem card_fin_four_eq_finrank : Fintype.card (Fin 4) = Module.finrank ℝ E4 := by
  rw [Fintype.card_fin]
  exact (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm

/-- The orientation of `AHY`: the standard orientation of `E4` restricted to the open set `Yset`. -/
noncomputable def orientY : TauCeti.Manifold.Orientation 𝓘(ℝ, E4) AHY (Fin 4) :=
  (TauCeti.Manifold.Orientation.model (I := 𝓘(ℝ, E4)) oE4 card_fin_four_eq_finrank).restrict Yset

/-! ### The action (Q1) -/

/-- **Lemma F1.** `rot 1 = id`. Route: `Sinv` lands in `S⁴ ∖ {pole}` and `stereo ∘ Sinv = id`. -/
theorem rot_one (y : AHY) : rotY 1 y = y := by
  exact Subtype.ext (FieldsF0Aux1.rotE4_one (toE4 y))

/-- **Lemma F2.** `rot (AB) = rot A ∘ rot B`. Route: `Sinv ∘ stereo = id` on `S⁴ ∖ {pole}`, associativity. -/
theorem rot_mul (A B : SO3) (y : AHY) : rotY (A * B) y = rotY A (rotY B y) := by
  exact Subtype.ext (FieldsF0Aux1.rotE4_mul A B (show ↥Yset from y).2)

/-- **Lemma F3.** Joint continuity. Route: `stereo`, `Sinv`, matrix product continuous; subtype. -/
theorem rot_continuous : Continuous fun p : SO3 × AHY ↦ rotY p.1 p.2 := by
  exact FieldsF3.continuous_rot_aux (fun p : SO3 × AHY ↦ rotY p.1 p.2)
    (fun p ↦ FieldsF3.rotE4_eq p.1 (toE4 p.2))

/-- **Lemma F4.** Each rotation is smooth. Route: `TauCeti.ContMDiff.subtypeVal_comp_iff`,
`contMDiffAt_subtype_iff`, `ContDiffAt` of the rational map `rotE4 A` at points of `Yset`
(denominator `1 − tr(S pole) ≠ 0` since `S ≠ pole`). -/
theorem rot_smooth (A : SO3) : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ (rotY A) := by
  exact FieldsF3.contMDiff_rot_fixed A (rotY A) (fun y ↦ FieldsF3.rotE4_eq A (toE4 y))

/-- **Lemma F5.** The rotations about the axes act smoothly jointly in `(s, y)`. Route as F4, with
`rotSO3 j s` smooth in `s` (`Real.contDiff_cos`, `Real.contDiff_sin`). -/
theorem rot_gen_smooth (j : Fin 3) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E4)) 𝓘(ℝ, E4) ∞ (fun p : ℝ × AHY ↦ rotY (rotSO3 j p.1) p.2) := by
  exact FieldsF3.contMDiff_rot_joint (rotSO3 j) (FieldsF3.contDiff_ofSO3_rotSO3 j)
    (fun p : ℝ × AHY ↦ rotY (rotSO3 j p.1) p.2)
    (fun p ↦ FieldsF3.rotE4_eq (rotSO3 j p.1) (toE4 p.2))

/-- **Lemma F6.** Each rotation is an isometry of the Riemannian distance. Route: `rotY A` preserves the
metric tensor (chain rule: `dSinv ∘ d(rotE4 A) = (X ↦ A X Aᵀ) ∘ dSinv`, and `Gform` is `O(3)`-equivariant,
lemma G-eqv), so it is a `TauCeti.IsLocalRiemannianIsometry`; `riemannianEDist_le` for `rotY A` and
`rotY A⁻¹` gives equality; `IsRiemannianManifold.out` turns it into `Isometry`. -/
theorem rot_isometry (A : SO3) : Isometry (rotY A) := by
  exact FieldsF6Aux1.rot_isometry_of A A⁻¹ (rotY A) (rotY A⁻¹) (fun _ => rfl) (fun _ => rfl)
    (rot_smooth A) (rot_smooth A⁻¹) (fun y => by rw [← rot_mul, inv_mul_cancel, rot_one])

/-! ### The radial function -/

/-- **Lemma F7.** `r` is continuous. Route: `rOfMu` continuous on `[0,1)` (`√`, `Kmu` continuous),
`muOfS ∘ Sinv` continuous on `Yset` (M1a). -/
theorem r_continuous : Continuous rY := by
  exact FieldsF7.r_continuous'

/-- **Lemma F8.** `r ≥ 0`. Route: `μ ≥ 0` on `Yset` and `Kmu > 0`. -/
theorem r_nonneg (y : AHY) : 0 ≤ rY y := by
  exact FieldsF7.rE4_nonneg (show ↥Yset from y).2

/-- **Lemma F9.** `r` is proper. Route: `{r ≤ R} = {μ ≤ μ_R}` (`rOfMu` strictly increasing, `→ ∞` as
`μ → 1`: `t = 2(1+k₁)K(k₁)` and `ellipticK_tendsto_one`) `= Sinv⁻¹{S ∈ S⁴ : det S ≥ d_R}` with
`d_R > −1/(3√6)`; `stereo` maps the compact set `{S ∈ S⁴ : det S ≥ d_R}` continuously onto it. -/
theorem r_tendsto : Filter.Tendsto rY (Filter.cocompact AHY) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro R
  obtain ⟨K, hK, hKY, hmem⟩ := FieldsF9Aux1.sublevel_in_compact R
  have hc : IsCompact {y : AHY | toE4 y ∈ K} := by
    have hc' : IsCompact {y : ↥Yset | y.val ∈ K} := by
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
      have himg : Subtype.val '' {y : ↥Yset | y.val ∈ K} = K := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact hy
        · intro hx
          exact ⟨⟨x, hKY hx⟩, hx, rfl⟩
      rw [himg]
      exact hK
    exact hc'
  refine Filter.mem_cocompact.mpr ⟨{y : AHY | toE4 y ∈ K}, hc, ?_⟩
  intro y hy
  show R ≤ rY y
  by_contra hcon
  have hle : rY y ≤ R := (not_le.mp hcon).le
  exact hy (hmem (toE4 y) (show ↥Yset from y).2 hle)

/-- **Lemma F10.** `r` is invariant. Route: `μ` depends on `det`, and `det (A S Aᵀ) = det S`. -/
theorem r_rot (A : SO3) (y : AHY) : rY (rotY A y) = rY y := by
  exact FieldsF7.rE4_rot A (show ↥Yset from y).2

/-! ### The parametrization (Q2) -/

/-- **Lemma P1.** `param` is smooth on `{|z|² > π}`. Route: on that open set `paramY` agrees with the
codomain restriction of `paramE4 = stereo ∘ PhiZ`, which is `C^∞` (`kOf` smooth: `AHClassical`
`kOfB_contDiffOn`; `k₁` smooth since `k < 1`; `Rz` smooth: `ModelDbAux5.cd_Rz`). -/
theorem param_smooth : ContMDiffOn 𝓘(ℝ, C2) 𝓘(ℝ, E4) ∞ paramY {z | Real.pi < sqNorm z} := by
  exact FieldsP1Aux1.contMDiffOn_of paramY (fun w hw => congrArg toE4 (dif_pos hw : paramY w = _))

/-- **Lemma P2.** `param` is a local diffeomorphism on `{|z|² > π}`. Route:
`TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq` with `e` built from `mfderiv paramY z`, which is injective
(its pullback metric is `classicalMetric`, positive definite: lemma P8 and the positivity of `a², b², c²`)
between spaces of dimension 4 (`LinearEquiv.ofInjectiveEndo`-style). -/
theorem param_localDiffeo :
    IsLocalDiffeomorphOn 𝓘(ℝ, C2) 𝓘(ℝ, E4) ∞ paramY {z | Real.pi < sqNorm z} := by
  exact FieldsP1Aux1.isLocalDiffeomorphOn_of paramY
    (fun w hw => congrArg toE4 (dif_pos hw : paramY w = _))

/-- **Lemma P3.** `r ∘ param = |z|²`. Route: `muOfS (PhiZ z) = k₁²` (`det Λ = λ₁(λ₁² − ½)`, uniqueness of
`lamTopOfDet`) and `rOfMu (k₁²) = 2(1 + k₁) K(k₁) = 2K(k) = |z|²` (Tau Ceti
`legendreK_two_mul_sqrt_div_one_add`, `2√k₁/(1+k₁) = k`, bridge `Kmu (k₁²) = ellipticK k₁ = legendreK k₁`). -/
theorem r_param (z : C2) (hz : Real.pi < sqNorm z) : rY (paramY z) = sqNorm z := by
  have hp : toE4 (paramY z) = paramE4 z := by
    have h1 : paramY z = (⟨paramE4 z, paramE4_mem hz⟩ : ↥Yset) := by
      unfold paramY
      exact dif_pos hz
    rw [h1]
    rfl
  unfold rY
  rw [hp]
  exact FieldsPAux1.rOfMu_paramE4 hz

/-- **Lemma P4.** `param` covers `{r > π}`. Route: `S = Sinv y` symmetric with distinct eigenvalues;
`Matrix.IsHermitian.spectral_theorem` gives `S = U D Uᵀ`, `D` a permutation of `Λ(k₁)` with
`k₁ = √μ(S)` (char. polynomial); `Q = ±U·perm ∈ SO(3)`; `Q = R(z₀)` with `|z₀| = 1`
(`Quaternion.unitaryToSpecialOrthogonalGroup_surjective` and the explicit identification of `Rz` with
`Quaternion.rotationMatrix`); `z = √t z₀` with `t = r y`. -/
theorem param_surj (y : AHY) (hy : Real.pi < rY y) :
    ∃ z, Real.pi < sqNorm z ∧ paramY z = y := by
  exact FieldsP4Aux1.param_surj_of paramY rY
    (fun w hw => congrArg toE4 (dif_pos hw : paramY w = _)) (fun _ => rfl) y hy

/-- **Lemma P5.** The fibres of `param` are the `Q₈` orbits. Route: `stereo` injective on `S⁴ ∖ {pole}`;
equal `|z|²` (P3); `R(z')ᵀR(z)` commutes with `Λ` (distinct diagonal) ⇒ diagonal `±1` (`D₂`);
`Rz(iz) = Rz(z)·diag(−1,−1,1)`, `Rz(Jz) = Rz(z)·diag(−1,1,−1)`, `Rz z = Rz z' ∧ |z| = |z'| ⇒ z' = ±z`
(test (6)). -/
theorem param_eq_iff (z z' : C2) (hz : Real.pi < sqNorm z) (hz' : Real.pi < sqNorm z') :
    paramY z = paramY z' ↔ Q8Rel z z' := by
  exact FieldsP5Aux1.param_eq_iff_of paramY
    (fun w hw => congrArg toE4 (dif_pos hw : paramY w = _)) z z' hz hz'

/-- **Lemma P6.** Equivariance. Route: `AHClassical.ModelD7Aux1.Rz_L` (`Rz (L z) = A * Rz z`) and
`sqNorm (L z) = sqNorm z`, so `PhiZ (L z) = A (PhiZ z) Aᵀ`; then `rotE4 A (paramE4 z) = paramE4 (L z)`
by `Sinv ∘ stereo = id`. -/
theorem param_rot (L : C2 →L[ℝ] C2) (A : SO3) (hL : ∀ z, sqNorm (L z) = sqNorm z)
    (hi : ∀ z, L (Complex.I • z) = Complex.I • L z) (hJ : ∀ z, L (Jq z) = Jq (L z))
    (hx : ∀ z, xh (L z) = Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℝ) (xh z))
    (z : C2) (hz : Real.pi < sqNorm z) : paramY (L z) = rotY A (paramY z) := by
  have hLz : Real.pi < sqNorm (L z) := by rw [hL z]; exact hz
  have hp : ∀ w : C2, Real.pi < sqNorm w → toE4 (paramY w) = paramE4 w := by
    intro w hw
    have h1 : paramY w = (⟨paramE4 w, paramE4_mem hw⟩ : ↥Yset) := by
      unfold paramY
      exact dif_pos hw
    rw [h1]
    rfl
  have hinj : ∀ a b : AHY, toE4 a = toE4 b → a = b := fun a b h => Subtype.ext h
  apply hinj
  have hrot : toE4 (rotY A (paramY z)) = rotE4 A (toE4 (paramY z)) := rfl
  rw [hrot, hp z hz, hp (L z) hLz]
  exact FieldsPAux1.rotE4_paramE4 L A hL hi hJ hx z hz

/-- **Lemma P7.** The principal orbits are dense. Route: a bolt point is `stereo(Q Λ(0) Qᵀ)` (spectral
theorem); `stereo(Q Λ(ε) Qᵀ) → stereo(Q Λ(0) Qᵀ)` as `ε → 0⁺`, and these are principal. -/
theorem principal_dense : Dense {y : AHY | Real.pi < rY y} := by
  exact FieldsP7Aux1.principal_dense_of rY (fun _ => rfl)

/-- **Lemma P8 (the metric).** `param^* g = classicalMetric`. Route (test (4), error `1e−23`):
`pullMetric paramY z a b = Gform (PhiZ z) (dPhiZ e_a) (dPhiZ e_b)` (chain rule through `Subtype.val`,
`TauCeti.Manifold.mfderiv_subtype_val`, `Sinv ∘ stereo = id` near `PhiZ z`, bilinearity of `Gform`);
`dPhiZ w = R(Λ' dt(w) + [[σ(w)]ₓ, Λ])Rᵀ` (`Rzᵀ dRz = [σ]ₓ`, test (6)); `Gform` is equivariant;
at diagonal `Λ` the value is `(c_ν/2 + c₈n²)(2n' dt)² + 2c_ν(2nσ₁)² + (c₃+nc₆)((λ₁−λ₂)σ₃)² +
(c₃−nc₆)((λ₁−λ₃)σ₂)²`, and the coefficient identities (Landen: Tau Ceti
`legendreK_two_mul_sqrt_div_one_add`, `legendreEc_two_mul_sqrt_div_one_add`; `K − E = μD`,
`E − (1−μ)K = μB`, `dk₁/dt = (1−k₁)/(2(K₁ − k₁D₁))`) turn it into
`(b²/t²)dt² + a²σ₁² + b²σ₂² + c²σ₃²` (test (2)). -/
theorem metric_eq (k : ℝ) (hk0 : 0 < k) (hk1 : k < 1) (z : C2) (hz : sqNorm z = 2 * ellipticK k)
    (a b : Fin 4) :
    pullMetric paramY z a b = classicalMetric (ellipticE k) (1 - k ^ 2) z (basis a) (basis b) := by
  exact FieldsP8Aux2.metric_eq_of paramY (fun w hw => congrArg toE4 (dif_pos hw : paramY w = _))
    k hk0 hk1 z hz a b

end EinsteinSmallDiameter.AHBuild
