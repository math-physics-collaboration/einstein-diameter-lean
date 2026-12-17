import EinsteinSmallDiameter.Approx.ExtGammaDefsU
import EinsteinSmallDiameter.Approx.ExtGammaLeavesAux1
import EinsteinSmallDiameter.Approx.ExtGammaLeavesAux3
import EinsteinSmallDiameter.Approx.ExtGammaLeavesAux2
import EinsteinSmallDiameter.Approx.ExtGammaLeavesAux4
import EinsteinSmallDiameter.Approx.ExtGammaLeavesAux6
import EinsteinSmallDiameter.Approx.ExtGammaCoreAux1
import EinsteinSmallDiameter.Approx.ExtGammaCoreAux2
import EinsteinSmallDiameter.Approx.ExtGammaCoreAux3
import EinsteinSmallDiameter.Approx.ExtGammaCoreAux5
import EinsteinSmallDiameter.Approx.ExtGammaCoreAux6
import EinsteinSmallDiameter.Approx.ExtGammaCoreAux12
import EinsteinSmallDiameter.Approx.ExtGammaMatchAux39
import EinsteinSmallDiameter.Approx.EndRadialKAux1
import EinsteinSmallDiameter.Approx.Gauge8ExtSkel
import EinsteinSmallDiameter.Approx.ExtGammaExtAux4
import EinsteinSmallDiameter.Approx.ExtGammaExtAux8
import EinsteinSmallDiameter.Approx.ExtGammaAssemblyAux7
import EinsteinSmallDiameter.Approx.ExtGammaExtJetAux5
import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesSkel

/-!
# Lemmas of `extGamma_refReading`

Every statement here comes with its plan; `ExtGammaMain.lean` proves `extGamma_refReading` from them.
Groups: `R` charts/region, `G` gauge, `S`/`E` split and the external-part lemma, `K` radial homotopy,
`B` basic readings, `M` matching (Taub–NUT algebra), `C` closeness `Y ↔ TN`, `D` descent, `I` invariance, `A` assembly.
Scales: `r = g_s|x₀|` (centre radius), `ε = g_s/L_T`, `m̃r_c = πε/40`, `|τ₀|r_c = πε/20`, `r_c = L_T/8`, `r₁ = 2r_c`.
-/

open scoped ContDiff Manifold ENNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models
open EndDefs

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- End-chart centres of the joining shell: `GHPt … (2r_c)` and `r_c/2 ≤ g_s|x₀|`. -/
def ShellGH (I : ConstructionInput) (north : Bool) (x₀ : E3) (s : ℝ) : Prop :=
  GHPt I.P I.AH north x₀ s (2 * Scales.rc I.P) ∧ Scales.rc I.P / 2 ≤ I.P.gs * ‖x₀‖

/-- The curvature `I.F` of the bundle as a field of 2-covectors on `H` (`0` on the planes, where it is not defined). -/
noncomputable def curvE (I : ConstructionInput) (y : H) : E6 [⋀^Fin 2]→L[ℝ] ℝ := by
  classical
  exact if h : y ∈ HcircOpens then (I.F.val ⟨y, h⟩ : E6 [⋀^Fin 2]→L[ℝ] ℝ) else 0

/-! ### R: the unwrapped chart, regions, generic reading calculus -/

/-- **R1.** `ghZ` lands at radius `|x|` over the point `x`: `sqNorm (ghZ n x ψ) = |x|`, `x(ghZ n x ψ) = x`, where the
section is defined. Plan: `|e^{iψ/4}| = 1`; `ghHopf` formulas (`xh` of the north section: `z₁z̄₂ = (x⁰ − ix¹)/2`, `|z₁|² − |z₂|² = x²`). -/
theorem ghZ_spec (north : Bool) (x : E3) (ψ : ℝ) (h : if north then 0 < ‖x‖ + x 2 else 0 < ‖x‖ - x 2) :
    sqNorm (ghZ north x ψ) = ‖x‖ ∧ ghX0 (ghZ north x ψ) = x :=
  ghZ_spec_U north x ψ h

/-- **R2.** On the unit ball of an end chart, `7|x₀|/8 ≤ |z|² ≤ 9|x₀|/8` (`κ = s/(8g_s) ≤ |x₀|/8`, `ghZ_spec`, the Dirac
string is avoided: `|x| ± x³ ≥ 3|x₀|/4`). -/
theorem gh_ball (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) (v : E7) (hv : v ∈ ball (0 : E7) 1) :
    7 / 8 * ‖x₀‖ ≤ sqNorm (ghF P north x₀ ψ₀ s (wProj v)) ∧ sqNorm (ghF P north x₀ ψ₀ s (wProj v)) ≤ 9 / 8 * ‖x₀‖ :=
  gh_ball_U P AH north x₀ ψ₀ s hi h v hv

/-- **R3 (the `E3 × Y` ↔ `W` bridge).** Through `endChartU = endCore ∘ ghChartW` the reading of a
form `Γ` of the core cover equals the `W`-reading of any `ΓW` it pulls back to. Plan: `endChartU P AH n₀ … = endCore AH ∘ ghChartW …`
(`funext`, `rfl`); `chartReading` of `extJ Γ` at `y` with `endChartU y ∈ CoreCover` is `Γ⟨_, h⟩ ∘ mfderiv endChartU y`
(`extJ_val`); chain rule `mfderiv_comp` (`endCore` smooth near `ghChartW y`: `R₁ < |z|²` by `gh_ball`, `endMap_contMDiffAt'`;
`ghChartW` smooth on the ball, `mfderiv_eq_fderiv`); then `PullsTo` with `AH.r_endMap`. -/
theorem bridge_read (P : Params) (AH : AtiyahHitchinData) {k : ℕ} (Γ : TauCeti.RoughForm 𝓘₇ (CoreCover P AH) ℝ k)
    (ΓW : EndRough k) (lo : ℝ) (hP : PullsTo P AH Γ ΓW lo) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (hG : GHPt P AH north x₀ s hi) (y : E7) (hy : y ∈ ball (0 : E7) 1)
    (h : endChartU P AH n₀ north x₀ ψ₀ s y ∈ coreCoverOpens P AH)
    (hlo : lo ≤ P.gs * AH.r (endChartU P AH n₀ north x₀ ψ₀ s y).2) :
    chartReading (endChartU P AH n₀ north x₀ ψ₀ s) (extJ (coreCoverOpens P AH) Γ) y =
      (ΓW (ghChartW P n₀ north x₀ ψ₀ s y)).compContinuousLinearMap (fderiv ℝ (ghChartW P n₀ north x₀ ψ₀ s) y) :=
  bridge_read_X1 P AH Γ ΓW lo hP n₀ north x₀ ψ₀ s hi hG y hy h hlo (by
    have := (gh_ball P AH north x₀ ψ₀ s hi hG y hy).1
    have h2 := hG.2.1
    have := AH.two_lt_R₁
    linarith)

/-- **R4.** `EndReadU` only depends on the values of the form on the image of the unit ball. -/
theorem endReadU_congr (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) {k : ℕ} (fo fo' : EndRough k)
    (j : ℕ) (e : ℝ) (h : ∀ v ∈ ball (0 : E7) 1, fo (ghChartW P n₀ north x₀ ψ₀ s v) = fo' (ghChartW P n₀ north x₀ ψ₀ s v))
    (hR : EndReadU P n₀ north x₀ ψ₀ s fo j e) : EndReadU P n₀ north x₀ ψ₀ s fo' j e :=
  endReadU_congr_X1 P n₀ north x₀ ψ₀ s fo fo' j e h hR

/-- **R6.** `extDeriv` only depends on the germ (`Filter.EventuallyEq.fderiv_eq`). -/
theorem extDeriv_congr_nhds {k : ℕ} (fo fo' : EndRough k) (w : W) (h : fo =ᶠ[nhds w] fo') :
    extDeriv fo w = extDeriv fo' w :=
  extDeriv_congr_nhds_X1 fo fo' w h

/-- **R7.** `endCut = 1` on `{g_s|z|² ≥ r_c/4}` (`Real.smoothTransition.one_of_one_le`). -/
theorem endCut_one (P : Params) (z : C2) (h : Scales.rc P / 4 ≤ P.gs * sqNorm z) : endCut P z = 1 :=
  endCut_one_X1 P z h

/-! ### G: the gauge (the radial gauge lemma), coordinated with `Gauge8.lean` -/

/-- **The extended regular connection** `Ah` near the base plane of `Fm` (the radial gauge lemma: `θ = θ_A + A_ext`,
`A_ext = K(G_ext)` on the WIDE tube `|X| < 3L_T/8`, where `G_ext` is smooth: `CurvatureMonopoleAux6.contDiffAt_GlocP`).
`Ah = θ_lin + A_ext` agrees with `NearPlaneData'.A` on the tube `|X| < r₁` and extends it with the same bounds;
the chart balls of the shell reach `|X| ≤ 9r₁/8 = 9L_T/32`. -/
structure GaugeExt (I : ConstructionInput) (Fm : Fam) (C : ℝ) (Ah : NX → (NX →L[ℝ] ℝ)) : Prop where
  smooth : ContDiffOn ℝ ∞ Ah {p : NX | ‖p.2‖ < 3 * I.P.LT / 8}
  eqA : ∀ p : NX, ‖p.2‖ < I.P.r1 → Ah p = I.N.A Fm p
  odd : ∀ p : NX, (Ah (nxSigma p)).comp (fderiv ℝ nxSigma p) = -Ah p
  equiv : ∀ (g : coreGroup) (p : NX), ‖p.2‖ < 3 * I.P.LT / 8 →
    (Ah (coreActNX g p)).comp (fderiv ℝ (coreActNX g) p) = Ah p
  /-- `|∇^kAh| ≤ C m̃ L_T^{1−k}` in the frame `(λ, dX)`, `k ≤ 5`, on the chart region (order `0` on the tube:
  `Gauge8.gauge8_bound`). -/
  jets : ∀ (n₀ : E3) (k : ℕ), k ≤ 5 → ∀ p : NX, ‖p.1‖ ≤ I.P.LT → ‖p.2‖ ≤ 9 * I.P.LT / 32 →
    ‖iteratedFDeriv ℝ k (nxFramed I.P n₀
      (fun q ↦ ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (Ah q))) p‖ ≤
      C * Scales.mt I.P * I.P.LT ^ (1 - (k : ℤ))
  /-- `d(lift^*θ̃) = lift^*π^*F`: `dAh = chartF^*F − g_s dθ_model` on the punctured wide tube (in `W`). -/
  curv : ∀ w : W, 0 < sqNorm w.2 → I.P.gs * sqNorm w.2 < 3 * I.P.LT / 8 →
    extDeriv (endAform I.P Ah) w =
      basicPull I.P (nxPullB I.P Fm (curvE I)) w - I.P.gs • extDeriv (fun w' : W ↦ endTheta w'.2) w

/-- **G1.** The extended gauge exists, with constants uniform along the family.
Plan: `Ah := θ_lin + K(G_ext)`, `G_ext := chartF^*(GlocP − om-correction) − dθ_lin` (`curvAt_eq_GlocP`, `HasPaperCurvature`);
`eqA` from `Gauge8.gauge8_K` (radial gauge `A_radial`, `A(n,0)(u,0) = 0` from `lift_sigma`, `dA = G` on the tube from
`EqPrequantumDatum.dθ` + `lift_theta`); `odd`/`equiv` from the invariance of `G_ext` and `K` (`endRadialK_inv`);
`jets` from `C⁵` frame bounds of `G_ext` (`|∇^kG_ext| ≤ Cm̃L_T^{−k}`: Green-function bounds of `greenR1` to order 6, the other
families at distance `≥ L_T/8` on the wide tube, `phi_inv_notMem_wideP`) and `endRadialK_framed_jets`; `curv` from
`endRadialK_homotopy_on`. Sub-lemmas: `gauge8_G_jets`, `gauge8_dA`, `gauge8_odd`. -/
theorem exists_gaugeExt {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ N, N₀ ≤ N → ∀ Fm : Fam, ∃ Ah, GaugeExt (Is N) Fm C Ah :=
  let ⟨C, N₀, hC, h⟩ := GaugeExtX.gaugeExt_main hI hF
  ⟨C, N₀, hC, fun N hN Fm ↦ let ⟨Ah, h1, h2, h3, h4, h5, h6⟩ := h N hN Fm; ⟨Ah, ⟨h1, h2, h3, h4, h5, h6⟩⟩⟩

/-! ### S, E: the split identity and the external-part lemma -/

/-- **S1 (the splitting).** On the tube, `endCore^*om = φ_A + φ_ext`: by `LiftsPhiAdd` and `nu_lift`,
`endCore^*om = lift^*φ_add` near each point; `lift^*θ̃ = g_sθ + endAform A` (`lift_theta`), `lift^*eᵃ = (chartF∘endXmap)^*eᵃ`
(`lift_proj`, `coframeCover = proj^*eLin`), `Φ_F^*J₀ = J₀`, `Φ_F^*V_{F'} = V_{π_F F'}` (the affine transport lemma, needs `L₂ = L₃`;
for `Fm ≠ F0` use the coordinate formulas `Phi3_apply`, …), `(chartF∘endXmap)^*eᵃ = endE a` (the product-frame lemma, exact), `A = Ah` (`eqA`); then `φ_add − φ_A = (A − θ_lin)∧J₀ + Σ(c_F − w_F)V_F` is pure algebra. -/
theorem split_identity {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ (Fm : Fam) (C : ℝ) (Ah : NX → (NX →L[ℝ] ℝ)), GaugeExt (Is N) Fm C Ah →
      ∀ om : TauCeti.RoughForm 𝓘₇ (CoreCover (Is N).P (Is N).AH) ℝ 3,
      LiftsPhiAdd (Is N) Fm (Scales.rc (Is N).P / 2) om →
      PullsTo (Is N).P (Is N).AH om (fun w ↦ endPhiA (Is N).P w.1 w.2 + basicPull (Is N).P (phiExtNX (Is N).P Fm Ah) w)
        (Scales.rc (Is N).P / 2) :=
  ⟨0, fun N _ Fm C Ah hG om hom ↦ ExtX4.split_identity_X4 (Is N) (hI.L2_eq_L3 N) Fm Ah hG.eqA om hom⟩

/-- **E1 (the splitting: `φ_ext` is smooth across the plane).** `c_F − w_F` is smooth on the wide tube (for `F ≠ Fm`,
`h_{Fm} − h^s = h^reg` by `hσ_eq_reg`/`hbarReg_contDiff`; the other families are regular there, `phi_inv_notMem_wideP`),
`Ah` smooth (`GaugeExt.smooth`), pull-backs by the polynomial `chartFE` smooth. -/
theorem phiExt_smooth {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (Cg : ℝ) : ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ (Fm : Fam) (Ah : NX → (NX →L[ℝ] ℝ)), GaugeExt (Is N) Fm Cg Ah →
      ContDiffOn ℝ ∞ (phiExtNX (Is N).P Fm Ah) {p : NX | ‖p.2‖ < 3 * (Is N).P.LT / 8} :=
  ⟨0, fun N _ Fm Ah hG ↦ ExtX4.phiExt_smooth_X4 (Is N).P (hI.L2_eq_L3 N) Fm Ah hG.smooth⟩

/-- **E2 (the external-part lemma, first bound).** `|∇^kφ_ext| ≤ C ε log(1/ε) L_T^{−k}`, `k ≤ 4`, frame-normalised, on the chart
region (`|A_ext| ≤ Cm̃L_T ≤ Cε`, `GaugeExt.jets`; `|a_F|`-type bounds `cF_near_one`, `bt_cF_bound` at distance `≥ L_T/8`). -/
theorem phiExt_jets {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (Cg : ℝ) : ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ N, N₀ ≤ N → ∀ (Fm : Fam) (Ah : NX → (NX →L[ℝ] ℝ)),
      GaugeExt (Is N) Fm Cg Ah → ∀ (n₀ : E3) (k : ℕ), k ≤ 4 → ∀ p : NX, ‖p.1‖ ≤ (Is N).P.LT →
      ‖p.2‖ ≤ 9 * (Is N).P.LT / 32 →
      ‖iteratedFDeriv ℝ k (nxFramed (Is N).P n₀ (phiExtNX (Is N).P Fm Ah)) p‖ ≤
        C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) * (Is N).P.LT ^ (-(k : ℤ)) :=
  let ⟨C, hC, h⟩ := ExtJet.phiExt_jets_core Cg
  ⟨C, 0, hC, fun N _ Fm Ah hG n₀ k hk p h1 h2 ↦
    h (Is N).P (hI.L2_eq_L3 N) (hI.gs_eq N) Fm Ah hG.smooth hG.jets n₀ k hk p h1 h2⟩

/-- **E3 (the external-part lemma, the `O(m̃)` cancellation).** `|∇^k dφ_ext| ≤ C m̃ ε log(1/ε) L_T^{−k}`, `k ≤ 3`: `dφ_ext =
(G_ext∧J₀ + Σda_F∧V_F) − A_ext∧dJ₀ + Σa_F dV_F` (`GaugeExt.curv`), the bracket's `O(m̃)` terms cancel by
`(*^F_⊥u)∧J₀ = u∧χ_F` — the same identity as in `bt_*` (bulk torsion), applied to the regular potentials. -/
theorem phiExt_d_jets {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (Cg : ℝ) : ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ N, N₀ ≤ N → ∀ (Fm : Fam) (Ah : NX → (NX →L[ℝ] ℝ)),
      GaugeExt (Is N) Fm Cg Ah → ∀ (n₀ : E3) (k : ℕ), k ≤ 3 → ∀ p : NX, ‖p.1‖ ≤ (Is N).P.LT →
      ‖p.2‖ ≤ 9 * (Is N).P.LT / 32 →
      ‖iteratedFDeriv ℝ k (nxFramed (Is N).P n₀ (fun q ↦ extDeriv (phiExtNX (Is N).P Fm Ah) q)) p‖ ≤
        C * Scales.mt (Is N).P * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) *
          (Is N).P.LT ^ (-(k : ℤ)) :=
  let ⟨C, N₀, hC, h⟩ := DJet.phiExt_d_jets_main hI hF Cg
  ⟨C, N₀, hC, fun N hN Fm Ah hG ↦ h N hN Fm Ah hG.smooth hG.jets hG.curv⟩

/-- **E4 (the external-part lemma: `ι₀^*φ_ext = a_σ|_P λ¹²³`).** At `X = 0`: `dX` vanishes on `E3 × 0`, so `J₀|_{X=0}` and
`V_F|_{X=0}` (`F ≠ Fm`) restrict to `0` (the product-frame lemma), `Φ_{Fm}^*V_{Fm} = e¹²³ = λ¹²³`, and `c_{Fm} − 1 = aCoreN`. -/
theorem phiExt_iota0 (I : ConstructionInput) (Fm : Fam) (Ah : NX → (NX →L[ℝ] ℝ)) (n : E3) :
    (phiExtNX I.P Fm Ah (n, 0)).compContinuousLinearMap (ContinuousLinearMap.inl ℝ E3 E3) =
      aCoreN I Fm n • (lam123NX I.P (n, 0)).compContinuousLinearMap (ContinuousLinearMap.inl ℝ E3 E3) :=
  ExtX4.phiExt_iota0_X4 I Fm Ah n

/-- **E5.** `φ_ext` is invariant under `σ` and under `coreGroup` on the wide tube (`GaugeExt.odd`, `equiv`;
`hF_invariant`, `Φ_F`-transport of `J₀`, `V_F`; `σ^*J₀ = J₀` since `σ` flips `e⁴, e⁵, e⁶`, `σ^*θ_lin = −θ_lin`). -/
theorem phiExt_inv {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (Cg : ℝ) : ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ (Fm : Fam) (Ah : NX → (NX →L[ℝ] ℝ)), GaugeExt (Is N) Fm Cg Ah →
      NXInv (phiExtNX (Is N).P Fm Ah) nxSigma {p : NX | ‖p.2‖ < 3 * (Is N).P.LT / 8} ∧
      ∀ g : coreGroup, NXInv (phiExtNX (Is N).P Fm Ah) (coreActNX g) {p : NX | ‖p.2‖ < 3 * (Is N).P.LT / 8} :=
  ⟨0, fun N _ Fm Ah hG ↦ ExtX4.phiExt_inv_X4 (Is N).P (hI.L2_eq_L3 N) Fm Ah hG.odd hG.equiv⟩

/-! ### K: the radial homotopy operator (generic) -/

/-- **K1.** Local homotopy formula `om − π^*ι₀^*om = dKom + Kdom` at `q` for `om` of class `C²` on `{|X| < ρ}`
(`ExtGammaSkel.endRadialK_homotopy` is the global version; same proof: differentiate under `∫₀¹`,
`hasFDerivAt_integral_of_dominated_loc_of_deriv_le`, Euler identity along `m_s`). -/
theorem endRadialK_homotopy_on {k : ℕ} (om : NX → NX [⋀^Fin (k + 1)]→L[ℝ] ℝ) (ρ : ℝ)
    (hom : ContDiffOn ℝ 2 om {p : NX | ‖p.2‖ < ρ}) (q : NX) (hq : ‖q.2‖ < ρ) :
    om q - (om (q.1, 0)).compContinuousLinearMap (mDil 0) =
      extDeriv (endRadialK om) q + endRadialK (extDeriv om) q :=
  endRadialK_homotopy_on_X1 om ρ hom q hq

/-- **K2.** Framed jets of `Kom`: if `|∇^iom| ≤ B L^{−i}` (`i ≤ j`) on `{|u| ≤ L, |X| ≤ ρ}`, `0 < ρ ≤ L`, then
`|∇^i Kom| ≤ C_j B L^{1−i}` there (`K` acts in `X` only, so it commutes with `nxFramed`; differentiate under the integral:
`D^i_X` of `om(n,sX)((0,X), s·)` is `s^i D^iom` times `|X|`, or one derivative hits the slot `(0, X)`). -/
theorem endRadialK_framed_jets (j : ℕ) : ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ (P : Params) (n₀ : E3) {k : ℕ}
    (om : NX → NX [⋀^Fin (k + 1)]→L[ℝ] ℝ) (B L ρ : ℝ), 0 < ρ → ρ ≤ L →
    ContDiffOn ℝ j om {p : NX | ‖p.2‖ < 4 * ρ / 3} →
    (∀ i ≤ j, ∀ p : NX, ‖p.1‖ ≤ L → ‖p.2‖ ≤ ρ → ‖iteratedFDeriv ℝ i (nxFramed P n₀ om) p‖ ≤ B * L ^ (-(i : ℤ))) →
    ∀ i ≤ j, ∀ p : NX, ‖p.1‖ ≤ L → ‖p.2‖ ≤ ρ →
      ‖iteratedFDeriv ℝ i (nxFramed P n₀ (endRadialK om)) p‖ ≤ Cj * B * L ^ (1 - (i : ℤ)) :=
  endRadialK_framed_jets_X5 j

/-- **K4.** Naturality: `d(basicPull om) = basicPull (dom)` (pull-back by the smooth map `endXmap` commutes with `d`;
Mathlib `extDeriv` of a pull-back). -/
theorem basicPull_extDeriv (P : Params) {k : ℕ} (om : NX → NX [⋀^Fin k]→L[ℝ] ℝ) (w : W) (ρ : ℝ)
    (hom : ContDiffOn ℝ 2 om {p : NX | ‖p.2‖ < ρ}) (hw : P.gs * sqNorm w.2 < ρ) :
    extDeriv (basicPull P om) w = basicPull P (extDeriv om) w :=
  basicPull_extDeriv_X1 P om w ρ hom hw

/-! ### B: readings of basic forms -/

/-- **B1 (generic).** In the unwrapped end chart the map to `NX` is affine in frame-normalised coordinates:
`endXmap ∘ ghChartW = nxPt n₀ ∘ (v ↦ (s tProj v, g_s xtOf x₀ + (s/8) xtOf (ghX3 (wProj v))))` (`Xt (ghZ x ψ) = xtOf x` by `ghZ_spec`;
`nMulL n₀ (lamScale s u) = nMulL n₀ (lamScale 1 (su))`). So the reading of `basicPull om` is `om̂(affine v)∘L` with `‖L‖ ≤ 1`,
`om̂ = nxFramed om`, and its `C^j` norm is `≤ C_j sup_{i ≤ j} s^i|D^iom̂|` over the image (`Phi1RRAux.alt_jb_of_coords`,
`ShellReduceAux7.holder_of_jets`). -/
theorem basicPull_read (j k : ℕ) : ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (n₀ : E3)
    (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ) (om : NX → NX [⋀^Fin k]→L[ℝ] ℝ) (B : ℝ),
    GHPt P AH north x₀ s hi →
    ContDiffOn ℝ j (nxFramed P n₀ om) {p : NX | ‖p.1‖ < 2 * s ∧ ‖p.2 - P.gs • xtOf (fun i ↦ x₀ i)‖ < s / 4} →
    (∀ i ≤ j, ∀ p : NX, ‖p.1‖ ≤ s → ‖p.2 - P.gs • xtOf (fun i ↦ x₀ i)‖ ≤ s / 8 →
      s ^ i * ‖iteratedFDeriv ℝ i (nxFramed P n₀ om) p‖ ≤ B) →
    EndReadU P n₀ north x₀ ψ₀ s (basicPull P om) j (Cj * B) := by
  obtain ⟨Cj, h0, h⟩ := basicPull_read_X1 j k
  refine ⟨Cj, h0, fun P AH n₀ north x₀ ψ₀ s hi om B hG hC hB ↦ ?_⟩
  refine h P AH n₀ north x₀ ψ₀ s hi om B hG (fun v hv ↦ ?_) hC hB
  have hw : ‖wProj v‖ < 1 := (prc_wProj_norm_le v).trans_lt (by simpa using hv)
  exact (ghZ_spec north _ _ (ghx_region_X1 P AH north x₀ s hi hG (wProj v) hw)).2

/-! ### M: the Taub–NUT matching (explicit algebra in the unwrapped chart) -/

/-- **M1.** With the symmetric `Ψ` (`endPsiP`):
`D_A = φ_A − φ_prod^TN − m̃φ₁^TN(Ψ_P) − dγ_A` has reading `≤ C(m̃g_s + m̃²r²)`, `r = g_s|x₀|`. The unwrapped chart has metric `≍ 1`, so the bound transfers.
Proof: exact polynomial identity in `(X, λ, θ)` (`m̃`-expansion terminates at order 3), then readings of
polynomial-coefficient forms (`θ = dψ + α(x)`, `|D^kα| ≤ C|x|^{−1−k}`). -/
theorem endMatchA_readU : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → Scales.mt P * (P.gs * ‖x₀‖) ≤ 1 →
    EndReadU P n₀ north x₀ ψ₀ s (k := 3)
      (fun w ↦ endPhiA P w.1 w.2 - endPhiTN P w.1 w.2 - Scales.mt P • endPhi1With P endPsiP w.1 w.2 -
        extDeriv (fun w' : W ↦ endGammaA P w'.1 w'.2) w) 3
      (C * (Scales.mt P * P.gs + Scales.mt P ^ 2 * (P.gs * ‖x₀‖) ^ 2)) :=
  EGM9.endMatchA_readU_X2

/-- **M2.** `|γ_A| ≲ m̃r²` with three derivatives (`Z` quadratic in `X`, `φ_prod^TN` reads `≍ 1`). -/
theorem endGammaA_readU : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → Scales.mt P * (P.gs * ‖x₀‖) ≤ 1 →
    EndReadU P n₀ north x₀ ψ₀ s (k := 2) (fun w ↦ endGammaA P w.1 w.2) 3
      (C * Scales.mt P * (P.gs * ‖x₀‖) ^ 2) :=
  EGM9.endGammaA_readU_X2

/-- **M3.** `|dγ_A| ≲ m̃r` with three derivatives. -/
theorem dEndGammaA_readU : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → Scales.mt P * (P.gs * ‖x₀‖) ≤ 1 →
    EndReadU P n₀ north x₀ ψ₀ s (k := 3) (fun w ↦ extDeriv (fun w' : W ↦ endGammaA P w'.1 w'.2) w) 3
      (C * Scales.mt P * (P.gs * ‖x₀‖)) :=
  EGM9.dEndGammaA_readU_X2

/-- **M4.** `|m̃g_s⁴β_Ψ| ≲ m̃r²` (reading
`= m̃g_s²|β_Ψ|/64·…`). -/
theorem endBetaPsi_readU : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi →
    EndReadU P n₀ north x₀ ψ₀ s (k := 2) (fun w ↦ (Scales.mt P * P.gs ^ 4) • endBetaPsi w.2) 3
      (C * Scales.mt P * (P.gs * ‖x₀‖) ^ 2) :=
  EGM9.endBetaPsi_readU_X2

/-- **M5.** `|m̃g_s⁴dβ_Ψ| = |m̃g_s⁴(Ψ_P − Ψ_L)| ≲ m̃r` (`endPsiDiff_exact`). -/
theorem dEndBetaPsi_readU : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi →
    EndReadU P n₀ north x₀ ψ₀ s (k := 3) (fun w ↦ extDeriv (fun w' : W ↦ (Scales.mt P * P.gs ^ 4) • endBetaPsi w'.2) w) 3
      (C * Scales.mt P * (P.gs * ‖x₀‖)) :=
  EGM9.dEndBetaPsi_readU_X2

/-! ### C, T: the core structure in `W` -/

/-- **C1 (`φ₁ − φ₁^TN` exponentially small).** On the shell (`|z|² ≥ 7/(128ε)`), the `W`-reading of
`m̃(φ₁^TN(Ψ_L) − endCore^*φ₁)` is `≤ |τ₀|r_cε` for `N ≥ N₀`: `ξ_j(endMap z) = d endMap(X_j z)` (`xi_endMap`), so `μ`, `Ψ_L` in
`W` are the model expressions with `g_TN, W^TN` replaced by `pullMetric`, `pullW`; `metric_close`, `triple_close`
(`C_k e^{−c|z|²}`), `symB_*` weights and the chain rule through `ghF` (`|D^kghF| ≤ Cκ^k|x|^{1/2−k}`) give
`≤ poly(1/ε)e^{−c/(16ε)}`, `≤ (π/20)ε²` for large `N` (as `matching_refReading`). -/
theorem phi1_TN_close {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ), ShellGH (Is N) north x₀ s →
      EndReadU (Is N).P n₀ north x₀ ψ₀ s (k := 3)
        (fun w ↦ Scales.mt (Is N).P • (endPhi1With (Is N).P endPsiL w.1 w.2 -
          endCorePull (Is N).AH (phi1X (Is N).P (Is N).AH) w)) 3
        (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * Scales.ε (Is N).P) := by
  obtain ⟨N₀, h⟩ := phi1_TN_close_X3 hI hY
  exact ⟨N₀, fun N hN n₀ north x₀ ψ₀ s hs ↦ h N hN n₀ north x₀ ψ₀ s hs.1 hs.2⟩

/-- **T1.** `φ_core^TN` pulls back to `φ_prod^TN + m̃ endCore^*φ₁ + a_Fλ¹²³` on `{|z|² > 2R₁}`: `IsTNTriple` (exact
`W^TN` there), `phi1_eq_X`, `aCore` depends on `n` only (`aCoreN`), `lam` pulls back to `lamEnd`. -/
theorem phiCoreTN_pullsTo (I : ConstructionInput) (WT : Fin 3 → TauCeti.RoughForm 𝓘(ℝ, E4) I.AH.Y ℝ 2)
    (hWT : IsTNTriple I.AH WT) (F : Fam) :
    PullsTo I.P I.AH (phiCoreTN I WT F)
      (fun w ↦ endPhiTN I.P w.1 w.2 + Scales.mt I.P • endCorePull I.AH (phi1X I.P I.AH) w +
        aCoreN I F w.1 • lam123W I.P w.1) (3 * I.P.gs * I.AH.R₁) :=
  X3d.phiCoreTN_pullsTo_X3 I WT hWT F

/-- **T2.** The shell residual pulls back to the combination of the pull-backs. -/
theorem pullsTo_D (I : ConstructionInput) (om φc : TauCeti.RoughForm 𝓘₇ (CoreCover I.P I.AH) ℝ 3)
    (Γ : TauCeti.RoughForm 𝓘₇ (CoreCover I.P I.AH) ℝ 2) (A B Cd : EndRough 3) (lo : ℝ)
    (hA : PullsTo I.P I.AH om A lo) (hB : PullsTo I.P I.AH φc B lo)
    (hC : PullsTo I.P I.AH (fun q ↦ atPoint (k := 3) (TauCeti.mextDeriv Γ) q) Cd lo) :
    PullsTo I.P I.AH (fun q ↦ (atPoint om q - atPoint φc q - atPoint (k := 3) (TauCeti.mextDeriv Γ) q : Alt 3))
      (fun w ↦ A w - B w - Cd w) lo :=
  pullsTo_D_X3 I om φc Γ A B Cd lo hA hB hC

/-! ### D, I: descent of `Γ` -/

/-- **D1 (descent of a `Q₈`- and `coreGroup`-invariant form).** A smooth `W`-form vanishing below
`g_s|z|² = r_c/8` (inside the end when `16g_sR₁ < r_c`), `Q₈`-invariant and invariant under the lifts of `coreGroup`, is the
pull-back of a smooth `coreGroup`-invariant form `Γ` on the core cover; `dΓ` pulls back to `dΓW`. Plan: as
`ShellSplit.exists_WTNY` (`ShellWT.exists_WTNY'`): `endMap` is a local diffeomorphism whose fibres are the `Q₈`-orbits
(`endMap_eq_iff`), define `Γ` through local inverses (well defined by `Q8Inv`), `0` where `g_s r_Y ≤ r_c/8`; invariance from
`CoreLiftInv` and the existence of `SU(2)` lifts of the diagonal rotations (`endMap_rot`, `rhoMat`); `dΓ` by naturality of
`mextDeriv` under local diffeomorphisms. -/
theorem exists_descent (I : ConstructionInput) (hfar : 16 * I.P.gs * I.AH.R₁ < Scales.rc I.P)
    (hr1 : I.P.r1 = 2 * Scales.rc I.P) (ΓW : EndRough 2)
    (hs : ContDiffOn ℝ ∞ ΓW {w : W | I.P.gs * sqNorm w.2 < 3 * I.P.r1 / 2})
    (h0 : ∀ w : W, I.P.gs * sqNorm w.2 ≤ Scales.rc I.P / 8 → ΓW w = 0) (hQ : Q8Inv ΓW) (hC : CoreLiftInv ΓW) :
    ∃ Γ : TauCeti.RoughForm 𝓘₇ (CoreCover I.P I.AH) ℝ 2,
      TauCeti.IsSmoothForm 𝓘₇ ∞ Γ ∧
      (∀ (g : coreGroup) (q : CoreCover I.P I.AH),
        atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (fun q' : CoreCover I.P I.AH ↦ g • q') Γ) q = atPoint Γ q) ∧
      PullsTo I.P I.AH Γ ΓW 0 ∧
      PullsTo I.P I.AH (fun q ↦ atPoint (k := 3) (TauCeti.mextDeriv Γ) q) (fun w ↦ extDeriv ΓW w) 0 :=
  x3_exists_descent I hfar hr1 ΓW hs h0 hQ hC

/-- **I1.** `Γ_W` is smooth on `{g_s|z|² < 3r₁/2}`. The hypothesis `32 g_s < r_c` is needed (otherwise `V = 0`
inside the support of the cut-off); it follows from
`16 g_sR₁ < r_c`, `R₁ > 2`. Proof: `X3c.endGammaW_smooth'_X3` (`ExtGammaCoreAux5.lean`). -/
theorem endGammaW_smooth' (P : Params) (hr1 : P.r1 = P.LT / 4) (hfar : 32 * P.gs < Scales.rc P)
    (φe : NX → NX [⋀^Fin 3]→L[ℝ] ℝ) (hφ : ContDiffOn ℝ ∞ φe {p : NX | ‖p.2‖ < 3 * P.LT / 8}) :
    ContDiffOn ℝ ∞ (endGammaW P φe) {w : W | P.gs * sqNorm w.2 < 3 * P.r1 / 2} :=
  X3c.endGammaW_smooth'_X3 P hr1 hfar φe hφ

/-- **I2.** `Γ_W = 0` below `g_s|z|² = r_c/8` (`Real.smoothTransition.zero_of_nonpos`). -/
theorem endGammaW_zero (P : Params) (φe : NX → NX [⋀^Fin 3]→L[ℝ] ℝ) (w : W)
    (h : P.gs * sqNorm w.2 ≤ Scales.rc P / 8) : endGammaW P φe w = 0 :=
  endGammaW_zero_X3 P φe w h

/-- **I3.** `Q₈`-invariance of `Γ_W` on `{g_s|z|² < 3r₁/2}` (a statement with a global conclusion is false:
`φe` is only constrained for `|X| < 3L_T/8`). Proof: `X3b.endGammaW_Q8'_X3` (`ExtGammaCoreAux3.lean`). -/
theorem endGammaW_Q8' (P : Params) (hr1 : P.r1 = P.LT / 4) (φe : NX → NX [⋀^Fin 3]→L[ℝ] ℝ)
    (hc : ContinuousOn φe {p : NX | ‖p.2‖ < 3 * P.LT / 8})
    (hσ : NXInv φe nxSigma {p : NX | ‖p.2‖ < 3 * P.LT / 8}) : Q8InvOn (endGammaW P φe) P :=
  X3b.endGammaW_Q8'_X3 P hr1 φe hc hσ

/-- **I4.** Invariance of `Γ_W` under the lifts of `coreGroup` on `{g_s|z|² < 3r₁/2}`. Proof:
`X3b.endGammaW_core'_X3`. -/
theorem endGammaW_core' (P : Params) (hr1 : P.r1 = P.LT / 4) (φe : NX → NX [⋀^Fin 3]→L[ℝ] ℝ)
    (hc : ContinuousOn φe {p : NX | ‖p.2‖ < 3 * P.LT / 8})
    (hcore : ∀ g : coreGroup, NXInv φe (coreActNX g) {p : NX | ‖p.2‖ < 3 * P.LT / 8}) :
    CoreLiftInvOn (endGammaW P φe) P :=
  X3b.endGammaW_core'_X3 P hr1 φe hc hcore

/-! ### N: family facts -/

/-- **N1.** Along the family the shell is far out in the end: `64 g_s R₁ < r_c` for `N ≥ N₀` (`R₁` fixed by `hY`,
`g_s/r_c = 8ε → 0`: `ε = 3/(2π(N+N₁))` from `FamilyScales`), and `m̃·2r_c ≤ 1`. -/
theorem fam_shell_far {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → 64 * (Is N).P.gs * (Is N).AH.R₁ < Scales.rc (Is N).P ∧
      Scales.mt (Is N).P * (2 * Scales.rc (Is N).P) ≤ 1 :=
  fam_shell_far_X1 hI hY

/-! ### A: assembly of the three `W`-bounds -/

/-- **A1.** Reading of the uncut `Γ_W` on shell centres: `≤ r_c·C ε log(1/ε)`. From `endGammaA_readU`,
`endBetaPsi_readU` (`m̃r² ≤ 4m̃r_c·r_c ≤ r_c·ε`), and `basicPull_read` + `endRadialK_framed_jets` + `phiExt_jets`
(`L = L_T = 8r_c`, `ρ = 9L_T/32`; `s^i·C B L_T^{1−i} ≤ C B L_T`), `endReadU_add`; `ε ≤ ε log(1/ε)·(1/log(32π/5))`. -/
theorem gammaCore_readU {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hY : ∀ N, (Is N).AH = (Is 0).AH) (Cg : ℝ) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ N, N₀ ≤ N → ∀ (Fm : Fam) (Ah : NX → (NX →L[ℝ] ℝ)), GaugeExt (Is N) Fm Cg Ah →
      ∀ (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ), ShellGH (Is N) north x₀ s →
      EndReadU (Is N).P n₀ north x₀ ψ₀ s (endGammaCore (Is N).P (phiExtNX (Is N).P Fm Ah)) 3
        (Scales.rc (Is N).P * (C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P))) := by
  obtain ⟨C₁, C₂, h₁, h₂, hmain⟩ := X6.gammaCore_univ_X6
  obtain ⟨Ce, Ne, hCe, hje⟩ := phiExt_jets hI hF Cg
  obtain ⟨N₁, hN₁⟩ := fam_shell_far hI hY
  obtain ⟨N₂, hN₂⟩ := X6.fam_eps_X6 hI
  exact ⟨C₁ + C₂ * Ce, max (max Ne N₁) N₂, by positivity, fun N hN Fm Ah hG n₀ north x₀ ψ₀ s hs ↦
    hmain (Is N).P (Is N).AH (hI.gs_eq N) (hN₂ N (by omega)) (hN₁ N (by omega)).2 Ce hCe (phiExtNX (Is N).P Fm Ah)
      (ExtX4.phiExt_smooth_X4 (Is N).P (hI.L2_eq_L3 N) Fm Ah hG.smooth)
      (fun n₀ k hk p h1 h2 ↦ hje N (by omega) Fm Ah hG n₀ k hk p h1 h2) n₀ north x₀ ψ₀ s hs.1⟩

/-- **A2.** Reading of `dΓ_W`: `≤ C ε log(1/ε)`. `dγ_A` (`dEndGammaA_readU`), `m̃g_s⁴dβ_Ψ` (`dEndBetaPsi_readU`),
`d basicPull(Kφ_ext) = basicPull(dKφ_ext)` (`basicPull_extDeriv`) `= basicPull(φ_ext − π^*ι₀^*φ_ext − Kdφ_ext)`
(`endRadialK_homotopy_on`), readings by `basicPull_read` with `phiExt_jets`, `phiExt_iota0` (`|a_F| ≤ Cε log`), `phiExt_d_jets` +
`endRadialK_framed_jets`. -/
theorem dGammaCore_readU {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hY : ∀ N, (Is N).AH = (Is 0).AH) (Cg : ℝ) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ N, N₀ ≤ N → ∀ (Fm : Fam) (Ah : NX → (NX →L[ℝ] ℝ)), GaugeExt (Is N) Fm Cg Ah →
      ∀ (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ), ShellGH (Is N) north x₀ s →
      EndReadU (Is N).P n₀ north x₀ ψ₀ s (k := 3)
        (fun w ↦ extDeriv (endGammaCore (Is N).P (phiExtNX (Is N).P Fm Ah)) w) 3
        (C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) := by
  obtain ⟨C₁, C₂, C₃, h₁, h₂, h₃, hmain⟩ := X6.dGammaCore_univ_X6
  obtain ⟨Ce, Ne, hCe, hje⟩ := phiExt_jets hI hF Cg
  obtain ⟨Cd, Nd, hCd, hjd⟩ := phiExt_d_jets hI hF Cg
  obtain ⟨N₁, hN₁⟩ := fam_shell_far hI hY
  obtain ⟨N₂, hN₂⟩ := X6.fam_eps_X6 hI
  exact ⟨C₁ + C₂ * Ce + C₃ * Cd, max (max (max Ne Nd) N₁) N₂, by positivity,
    fun N hN Fm Ah hG n₀ north x₀ ψ₀ s hs ↦
    hmain (Is N).P (Is N).AH (hI.gs_eq N) (hN₂ N (by omega)) (hN₁ N (by omega)).2 Ce Cd hCe hCd
      (phiExtNX (Is N).P Fm Ah) (ExtX4.phiExt_smooth_X4 (Is N).P (hI.L2_eq_L3 N) Fm Ah hG.smooth)
      (fun n₀ k hk p h1 h2 ↦ hje N (by omega) Fm Ah hG n₀ k hk p h1 h2)
      (fun n₀ k hk p h1 h2 ↦ hjd N (by omega) Fm Ah hG n₀ k hk p h1 h2) n₀ north x₀ ψ₀ s hs.1⟩

/-- **A3.** Reading of the shell residual in `W`: `≤ |τ₀|r_c·C ε log(1/ε)`. Decomposition (cut `= 1` on the chart):
`[φ_A − φ_prod^TN − m̃φ₁^TN(Ψ_P) − dγ_A]` (`endMatchA_readU`: `m̃g_s = πε²/5`, `(m̃r)² ≤ (πε/20)²`)
`+ m̃[φ₁^TN(Ψ_P) − φ₁^TN(Ψ_L) − g_s⁴dβ_Ψ]` (`= 0`: `endPsiDiff_exact`, `endPhi1With` linear in `Ψ`)
`+ m̃[φ₁^TN(Ψ_L) − endCore^*φ₁]` (`phi1_TN_close`)
`+ [basicPull φ_ext − a_Fλ¹²³ − d basicPull(Kφ_ext)] = basicPull(K dφ_ext)` (`endRadialK_homotopy_on`, `phiExt_iota0`,
`basicPull_extDeriv`; `|X|·m̃ε log ≤ 2r_c m̃ ε log = (π/20)ε·ε log`). -/
theorem DW_readU {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hY : ∀ N, (Is N).AH = (Is 0).AH) (Cg : ℝ) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ N, N₀ ≤ N → ∀ (Fm : Fam) (Ah : NX → (NX →L[ℝ] ℝ)), GaugeExt (Is N) Fm Cg Ah →
      ∀ (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ), ShellGH (Is N) north x₀ s →
      EndReadU (Is N).P n₀ north x₀ ψ₀ s (k := 3)
        (fun w ↦ (endPhiA (Is N).P w.1 w.2 + basicPull (Is N).P (phiExtNX (Is N).P Fm Ah) w) -
          (endPhiTN (Is N).P w.1 w.2 + Scales.mt (Is N).P • endCorePull (Is N).AH (phi1X (Is N).P (Is N).AH) w +
            aCoreN (Is N) Fm w.1 • lam123W (Is N).P w.1) -
          extDeriv (endGammaCore (Is N).P (phiExtNX (Is N).P Fm Ah)) w) 3
        (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P *
          (C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P))) := by
  obtain ⟨C₁, C₂, h₁, h₂, hmain⟩ := X6.DW_univ_X6
  obtain ⟨Cd, Nd, hCd, hjd⟩ := phiExt_d_jets hI hF Cg
  obtain ⟨N₁, hN₁⟩ := fam_shell_far hI hY
  obtain ⟨N₂, hN₂⟩ := X6.fam_eps_X6 hI
  obtain ⟨N₃, h3⟩ := phi1_TN_close hI hY
  exact ⟨C₁ + C₂ * Cd, max (max (max Nd N₁) N₂) N₃, by positivity, fun N hN Fm Ah hG n₀ north x₀ ψ₀ s hs ↦
    hmain (Is N).P (Is N).AH (hI.gs_eq N) (hN₂ N (by omega)) (hN₁ N (by omega)).2 Cd hCd
      (phiExtNX (Is N).P Fm Ah) (ExtX4.phiExt_smooth_X4 (Is N).P (hI.L2_eq_L3 N) Fm Ah hG.smooth)
      (fun n₀ k hk p h1 h2 ↦ hjd N (by omega) Fm Ah hG n₀ k hk p h1 h2) (aCoreN (Is N) Fm)
      (phiExt_iota0 (Is N) Fm Ah) n₀ north x₀ ψ₀ s hs.1 (h3 N (by omega) n₀ north x₀ ψ₀ s hs)⟩

end Approx
end EinsteinSmallDiameter
