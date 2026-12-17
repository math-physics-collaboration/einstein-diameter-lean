import EinsteinSmallDiameter.Approx.ExtGammaSkel
import EinsteinSmallDiameter.Approx.PointRefLoc
import EinsteinSmallDiameter.Approx.Forms
import EinsteinSmallDiameter.Approx.Curvature

/-!
# Definitions for `extGamma_refReading` in the unwrapped end chart

* `ghChartW`, `ghReadW`, `EndReadU`: the unwrapped end chart as a map into `W = E3 × ℂ²` (`endChartU = endCore ∘ ghChartW`)
  and the bound on the scaled reading of a `W`-form in it.
* `PullsTo Γ ΓW lo`: `endCore^*Γ = ΓW` on `{R₁ < |z|², lo ≤ g_s|z|²} ∩ endCore⁻¹(CoreCover)`; `endCorePull`, `basicPull`.
* the bundle side in the product chart `NX = E3 × E3 ∋ (n, X)` of the base plane of `Fm`: `chartFE`, `nxPullB` (pull-back of
  forms on `H` written in the coordinates `E6`), `baseJ0`, `baseV`, `lamNX`, `thetaLinNX`, `wA`, and
  `phiExtNX Fm Ah = (Ah − θ_lin)∧J₀ + Σ_F (c_F − w_F) V_F` (the splitting; `Ah` the regular connection, extended beyond the tube by
  `A_ext = K(G_ext)`, the radial gauge lemma), the frame-normalised pull-back `nxFramed`.
* `endCut`, `endGammaCore = γ_A + m̃g_s⁴β_Ψ + K(φ_ext)` (`β_Ψ` absorbs `m̃g_s⁴(endPsiP − endPsiL)`), `endGammaW`
  (cut off below `g_s|z|² = r_c/4`), invariance predicates `EndInv`, `Q8Inv`, `CoreLiftInv`, the maps `nxSigma`,
  `coreActNX`, and `aCoreN`, `lam123W`.
-/

open scoped ContDiff Manifold ENNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models

local notation "𝓘₇" => 𝓘(ℝ, E7)

namespace EndDefs

/-! ### The unwrapped end chart in `W` and its readings -/

/-- The unwrapped end chart as a map into `W`: `v ↦ (n₀ + chartT v, ghF (wProj v))`; `endChartU = endCore ∘ ghChartW`. -/
noncomputable def ghChartW (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) (v : E7) : W :=
  (n₀ + chartT P n₀ s v, ghF P north x₀ ψ₀ s (wProj v))

/-- The scaled reading `v ↦ s⁻ᵏ (fo ∘ chart)(v) ∘ D chart(v)` of a `W`-form in the unwrapped end chart. -/
noncomputable def ghReadW (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) {k : ℕ} (fo : EndRough k)
    (v : E7) : Alt k :=
  s⁻¹ ^ k • (fo (ghChartW P n₀ north x₀ ψ₀ s v)).compContinuousLinearMap
    (fderiv ℝ (ghChartW P n₀ north x₀ ψ₀ s) v)

/-- **Reading bound in the unwrapped end chart**: the scaled reading is `C^j` on the unit ball with norm `≤ e`. -/
def EndReadU (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) {k : ℕ} (fo : EndRough k) (j : ℕ)
    (e : ℝ) : Prop :=
  ContDiffOn ℝ j (ghReadW P n₀ north x₀ ψ₀ s fo) (ball 0 1) ∧
    holderENormOn j 0 (ball 0 1) (ghReadW P n₀ north x₀ ψ₀ s fo) ≤ ENNReal.ofReal e

/-- `endCore^*Γ = ΓW` at the points `w` of `W` over the core cover with `R₁ < |z|²` and `lo ≤ g_s|z|²`. -/
def PullsTo (P : Params) (AH : AtiyahHitchinData) {k : ℕ} (Γ : TauCeti.RoughForm 𝓘₇ (CoreCover P AH) ℝ k)
    (ΓW : EndRough k) (lo : ℝ) : Prop :=
  ∀ (w : W) (h : endCore AH w ∈ coreCoverOpens P AH), AH.R₁ < sqNorm w.2 → lo ≤ P.gs * sqNorm w.2 →
    ((Γ ⟨endCore AH w, h⟩ : Alt k)).compContinuousLinearMap (mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore AH) w) = ΓW w

/-- The pull-back to `W` of a form on `ℝ³ × Y` through `endCore`. -/
noncomputable def endCorePull (AH : AtiyahHitchinData) {k : ℕ} (om : TauCeti.RoughForm 𝓘₇ (E3 × AH.Y) ℝ k) :
    EndRough k := fun w ↦
  ((om (endCore AH w) : Alt k)).compContinuousLinearMap (mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore AH) w)

/-- The pull-back to `W` of a form on `NX` through `(n, z) ↦ (n, g_s Xt z)` ("basic" forms). -/
noncomputable def basicPull (P : Params) {k : ℕ} (om : NX → NX [⋀^Fin k]→L[ℝ] ℝ) : EndRough k := fun w ↦
  (om (endXmap P w)).compContinuousLinearMap (fderiv ℝ (endXmap P) w)

/-! ### Frame-normalised coordinates on `NX` -/

/-- Linear part of the frame-normalised chart of `NX` at `n₀`: `(u, X) ↦ (nMulL n₀ (Λ⁻¹u), X)`. -/
noncomputable def nxFrameL (P : Params) (n₀ : E3) : NX →L[ℝ] NX :=
  ((nMulL n₀).comp (lamScale P 1)).prodMap (ContinuousLinearMap.id ℝ E3)

/-- The frame-normalised chart of `NX` at `n₀`: `(u, X) ↦ (nMul n₀ (Λ⁻¹u), X)` (`λ`-unit coordinates `u`). -/
noncomputable def nxPt (P : Params) (n₀ : E3) (p : NX) : NX := (n₀ + nMulL n₀ (lamScale P 1 p.1), p.2)

/-- A form on `NX` in the frame-normalised chart at `n₀` (its jets measure `|∇^kom|` in the frame `λ, dX`). -/
noncomputable def nxFramed (P : Params) (n₀ : E3) {k : ℕ} (om : NX → NX [⋀^Fin k]→L[ℝ] ℝ) (p : NX) :
    NX [⋀^Fin k]→L[ℝ] ℝ :=
  (om (nxPt P n₀ p)).compContinuousLinearMap (nxFrameL P n₀)

/-! ### Forms of the bundle side in the product chart `NX` of the base plane of `Fm` -/

/-- The product chart `(n, X) ↦ Φ_F(Ψ(n, X))` in the coordinates `E6` of `H`. -/
noncomputable def chartFE (P : Params) (Fm : Fam) (p : NX) : E6 := toE6 (chartF P Fm p.1 p.2)

/-- Pull-back to `NX` of a field of `k`-covectors on `H` (written in the coordinates `E6`) through `chartF`. -/
noncomputable def nxPullB (P : Params) (Fm : Fam) {k : ℕ} (om : H → E6 [⋀^Fin k]→L[ℝ] ℝ) (p : NX) :
    NX [⋀^Fin k]→L[ℝ] ℝ :=
  (om (chartF P Fm p.1 p.2)).compContinuousLinearMap (fderiv ℝ (chartFE P Fm) p)

/-- The coframe 1-form `e^{a+1}` of `H` (`eLin`) as an alternating 1-form. -/
noncomputable def baseE (P : Params) (a : Fin 6) (y : H) : E6 [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ E6 ℝ (0 : Fin 1) (Curv.eLin P y a)

/-- `e^{abc}` on `H`. -/
noncomputable def baseE3 (P : Params) (a b c : Fin 6) (y : H) : E6 [⋀^Fin 3]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.wedge (k := 1) (l := 2) (baseE P a y)
    (ContinuousAlternatingMap.wedge (k := 1) (l := 1) (baseE P b y) (baseE P c y))

/-- `J₀ = −e¹⁶ − e²⁴ + e³⁵` on `H`. -/
noncomputable def baseJ0 (P : Params) (y : H) : E6 [⋀^Fin 2]→L[ℝ] ℝ :=
  -ContinuousAlternatingMap.wedge (k := 1) (l := 1) (baseE P 0 y) (baseE P 5 y) -
    ContinuousAlternatingMap.wedge (k := 1) (l := 1) (baseE P 1 y) (baseE P 3 y) +
    ContinuousAlternatingMap.wedge (k := 1) (l := 1) (baseE P 2 y) (baseE P 4 y)

/-- The calibrating 3-form `V_F` of the family `F` on `H`, as in `phiAdd`: `e¹²³, e¹⁴⁵, e³⁴⁶, e²⁵⁶`. -/
noncomputable def baseV (P : Params) (F : Fam) (y : H) : E6 [⋀^Fin 3]→L[ℝ] ℝ :=
  match F with
  | Fam.F0 => baseE3 P 0 1 2 y
  | Fam.F3 => baseE3 P 0 3 4 y
  | Fam.F1 => baseE3 P 2 3 5 y
  | Fam.F2 => baseE3 P 1 4 5 y

/-- The linear functional `λⁱ` of `N` at `n` on `E3` (`λ¹ = L_T(dn¹ − n²dn³)`, `λ² = L₂dn²`, `λ³ = L₃dn³`). -/
noncomputable def lamCoef (P : Params) (i : Fin 3) (n : E3) : E3 →L[ℝ] ℝ :=
  match i with
  | 0 => P.LT • ((EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ) - n 1 • (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ))
  | 1 => P.L2 • (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ)
  | 2 => P.L3 • (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ)

/-- `λⁱ` as a 1-form on `NX` at `(n, X)`. -/
noncomputable def lamNX (P : Params) (i : Fin 3) (p : NX) : NX [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) ((lamCoef P i p.1).comp (ContinuousLinearMap.fst ℝ E3 E3))

/-- `θ_lin = m̃(−5X⁶λ¹ + 3X⁴λ² − 3X⁵λ³)` on `NX` (`(X⁴, X⁵, X⁶) = (X 0, X 1, X 2)`). -/
noncomputable def thetaLinNX (P : Params) (p : NX) : NX [⋀^Fin 1]→L[ℝ] ℝ :=
  Scales.mt P • ((-5 * p.2 2) • lamNX P 0 p + (3 * p.2 0) • lamNX P 1 p - (3 * p.2 1) • lamNX P 2 p)

/-- The model weights of `φ_A` near the base plane of `Fm`: `1` on `V_{Fm}`, `V = 1 − 2g_s/|X|` on the other three. -/
noncomputable def wA (P : Params) (Fm F : Fam) (X : E3) : ℝ :=
  if F = Fm then 1 else 1 - 2 * P.gs / ‖X‖

/-- **`φ_ext` of the splitting** near the base plane of `Fm`, for a regular connection 1-form `Ah` on `NX`:
`φ_ext = (Ah − θ_lin)∧J₀ + Σ_F (c_F − w_F)V_F` (`J₀`, `V_F`, `c_F` pulled back by `chartF`). On the tube, with `Ah = A_F`,
`lift^*φ_add = φ_A + φ_ext` (`split_identity`); `φ_ext` is smooth across the plane (`phiExt_smooth`). -/
noncomputable def phiExtNX (P : Params) (Fm : Fam) (Ah : NX → (NX →L[ℝ] ℝ)) (p : NX) : NX [⋀^Fin 3]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.wedge (k := 1) (l := 2)
      (ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (Ah p) - thetaLinNX P p)
      (nxPullB P Fm (baseJ0 P) p) +
    ((cF P Fam.F0 (chartF P Fm p.1 p.2) - wA P Fm Fam.F0 p.2) • nxPullB P Fm (baseV P Fam.F0) p +
      (cF P Fam.F3 (chartF P Fm p.1 p.2) - wA P Fm Fam.F3 p.2) • nxPullB P Fm (baseV P Fam.F3) p +
      (cF P Fam.F1 (chartF P Fm p.1 p.2) - wA P Fm Fam.F1 p.2) • nxPullB P Fm (baseV P Fam.F1) p +
      (cF P Fam.F2 (chartF P Fm p.1 p.2) - wA P Fm Fam.F2 p.2) • nxPullB P Fm (baseV P Fam.F2) p)

/-- `a_F(n) = c_F(Φ_F(n, 0)) − 1` (the coefficient `aCore` as a function of `n`). -/
noncomputable def aCoreN (I : ConstructionInput) (F : Fam) (n : E3) : ℝ :=
  cF I.P F (Phi F ⟨n 0, n 1, n 2, 0, 0, 0⟩) - 1

/-- `λ¹²³` on `W`. -/
noncomputable def lam123W (P : Params) (n : E3) : EndForm 3 := w3 (lamEnd P 0 n) (lamEnd P 1 n) (lamEnd P 2 n)

/-- `λ¹²³` on `NX`. -/
noncomputable def lam123NX (P : Params) (p : NX) : NX [⋀^Fin 3]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.wedge (k := 1) (l := 2) (lamNX P 0 p)
    (ContinuousAlternatingMap.wedge (k := 1) (l := 1) (lamNX P 1 p) (lamNX P 2 p))

/-! ### `Γ` on `W` -/

/-- The cut-off `χ(8g_s|z|²/r_c − 1)`: `0` for `g_s|z|² ≤ r_c/8`, `1` for `g_s|z|² ≥ r_c/4`. -/
noncomputable def endCut (P : Params) (z : C2) : ℝ :=
  Real.smoothTransition (8 * P.gs * sqNorm z / Scales.rc P - 1)

/-- **`Γ` on `W`, uncut**: `γ_A + m̃g_s⁴β_Ψ + K(φ_ext)` (with `Ψ = −ξ₀^♭∧W₀` the matching needs the
primitive `β_Ψ` of `endPsiP − endPsiL`). -/
noncomputable def endGammaCore (P : Params) (φe : NX → NX [⋀^Fin 3]→L[ℝ] ℝ) : EndRough 2 := fun w ↦
  endGammaA P w.1 w.2 + (Scales.mt P * P.gs ^ 4) • endBetaPsi w.2 + basicPull P (endRadialK φe) w

/-- **`Γ` on `W`**, cut off below `g_s|z|² = r_c/4` (so that it descends to the whole core cover). -/
noncomputable def endGammaW (P : Params) (φe : NX → NX [⋀^Fin 3]→L[ℝ] ℝ) : EndRough 2 := fun w ↦
  endCut P w.2 • endGammaCore P φe w

/-! ### Invariance -/

/-- `fo` is invariant under the map `T` of `W`. -/
def EndInv {k : ℕ} (fo : EndRough k) (T : W → W) : Prop :=
  ∀ w, (fo (T w)).compContinuousLinearMap (fderiv ℝ T w) = fo w

/-- Invariance under `Q₈ = ⟨i, J⟩` acting on `ℂ²` (the deck group of `endMap`). -/
def Q8Inv {k : ℕ} (fo : EndRough k) : Prop :=
  EndInv fo (fun w ↦ (w.1, Complex.I • w.2)) ∧ EndInv fo (fun w ↦ (w.1, Jq w.2))

/-- Invariance under the lifts `(n, z) ↦ (coreN g n, L z)` of the action of `coreGroup` (`L ∈ SU(2)` covering `ρ(g)`,
the hypotheses of `endMap_rot`). -/
def CoreLiftInv {k : ℕ} (fo : EndRough k) : Prop :=
  ∀ (g : coreGroup) (L : C2 →L[ℝ] C2), (∀ z, sqNorm (L z) = sqNorm z) →
    (∀ z, L (Complex.I • z) = Complex.I • L z) → (∀ z, L (Jq z) = Jq (L z)) →
    (∀ z, xh (L z) = Matrix.mulVec ((rho g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) (xh z)) →
    EndInv fo (fun w ↦ (coreN g.1 w.1, L w.2))

/-- The reflection `σ(n, X) = (n, −X)` of `NX`. -/
noncomputable def nxSigma (p : NX) : NX := (p.1, -p.2)

/-- `x ↦ Xt`-coordinates: `(x₀, x₁, x₂) ↦ (x₁, −x₂, x₀)` (`Xt = (x₂, −x₃, x₁)` in one-based indexing). -/
noncomputable def xtOf (x : Fin 3 → ℝ) : E3 := WithLp.toLp 2 ![x 1, -x 2, x 0]

/-- Inverse of `xtOf`. -/
noncomputable def xOfXt (X : E3) : Fin 3 → ℝ := ![X 2, X 0, -X 1]

/-- The action of `g ∈ coreGroup` on `NX`: `(n, X) ↦ (coreN g n, Xt(ρ(g)·x))`. -/
noncomputable def coreActNX (g : coreGroup) (p : NX) : NX :=
  (coreN g.1 p.1, xtOf (Matrix.mulVec ((rho g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ) (xOfXt p.2)))

/-- `om` is invariant under the map `T` of `NX` on the set `U`. -/
def NXInv {k : ℕ} (om : NX → NX [⋀^Fin k]→L[ℝ] ℝ) (T : NX → NX) (U : Set NX) : Prop :=
  ∀ p ∈ U, (om (T p)).compContinuousLinearMap (fderiv ℝ T p) = om p

end EndDefs
end Approx
end EinsteinSmallDiameter
