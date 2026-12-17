import EinsteinSmallDiameter.Approx.AtlasModelsArrNear1
import EinsteinSmallDiameter.Approx.AtlasModelsTransArrAlg
import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN2d
import EinsteinSmallDiameter.Approx.ExtGammaDefsU
import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN1a
import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN1b
import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN6b
import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN3g
import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN3m
import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN4Main
import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN5d

/-!
# Array near-plane analysis, file 2: the lemmas

Lemmas for `arrN_local` (`AtlasModelsArrReadingAux3`), of R1 `tra_theta_close` and of the near part of T2
`tra_reading_c3`. Each lemma has its plan.

## The route (differences from the sub-plan (N-a)…(N-g))
1. **Compare with `φ₀^b`, not with `φ_add`.** In the near part the reading is split as
   `s⁻³(Φ∘T)^*φ_prod − φ₀ = [s⁻³ arrUp^*φ₀^b − φ₀] + (s'/s)³ (DT)^*G_E(T)` with
   `G_E = s'⁻³(Φ^*φ_prod − Λ^*φ₀^b)` on the unit ball of the end chart (`Λ` = the lift of the end chart to the bulk cover,
   `arrUp = h • Λ ∘ T`, `φ₀^b` is `Π̂`-invariant: `phiStd0_pihat_inv`). The deck element is absorbed by the
   invariance: NO sign matrix `S_h` and no question whether it preserves `φ₀`.
   The deviation `c_F − 1 ≍ g_s/r` of `φ_add` near the planes never appears: in the end chart it is the term
   `(1 − V)(e¹⁴⁵ + e³⁴⁶ + e²⁵⁶)`, `1 − V = 2g_s/|X|`, of `φ₀^b − φ_A` (the conventions are those of
   `split_identity_X4`: `lift^*φ_add = φ_A + basicPull φ_ext`).
2. **(N-e) is an instance of the shell's end matching.** `G_E` is bounded by `C(1/|x₀| + m̃L_T + ε)` from
   `φ_prod − φ_TN` (AH4, exponentially small, `≤ C/|x₀|`), `φ_TN − φ_A = −m̃φ₁^TN − dγ_A − D_A` (`endMatchA_readU_X2`,
   `phi1` end readings), `φ₀^b − φ_A − ...` (algebra of `split_identity_X4` with `c_F := 1`, gauge jets `gaugeA_jets`).
3. **(N-f) is the bulk `θ̃`-reading with a near-plane curvature bound**: the proof of `hiB_theta_close` is generic in
   the jets of `FF ∘ abxBase` (`abk_G_identity` + radial integration `abt_beta_jets`); only `hiB_FF_jets` must be replaced
   by a bound valid down to `rmin ≥ 4R`: `|∇ʲ FF| ≲ g_s r^{-2-j} + (m̃ + E/ϱ) ϱ^{-j}`, which on the tube of the nearest
   plane is `chartF^*F = g_s dθ_model + dA_F` (`gaugeExt_main`, last clause; `gaugeA_jets`).
4. **The boundary `rmin → 2r_c = r₁`.** The core cover is `{g_s r_Y < r₁}` and `r₁ = 2r_c` (`hI.r1_eq`), so a near point
   with `rmin` just below `2r_c` lies in an end chart only if the whole image of the chart stays below `r₁`. The squash
   `sqBall 1` (image radius up to `2`) cannot do this uniformly; `arrNSq ε` (identity on the closed unit ball, image in
   `B(0, 1 + ε)`, `ε` depending on the point) can, and the constants only see the unit ball. The point `T p` may lie close
   to the unit sphere; nothing needs it deeper (the jets of `T` are only needed on a small `U ∋ p`).
5. **Scales.** `s' := min(s, g_s|x_p|/2)` (`x_p` the end coordinate of the point), centre `x₀` on the ray of `x_p` with
   `|x_p − x₀| ≤ τ·ghκ(s')`, `τ < 1`. Then `s' ≍ s·rad v` both ways (`rad v = min(1, dist(v,L)/2)`), `λ = s/s' ≍ 1/rad v
   ≤ 2Cg Rm` and `|x₀|⁻¹ ≤ Cg Rm g_s/s`. Budget: the transported
   end error is `λʲ(1/|x₀| + m̃L_T + ε) ≤ C(g_s Rm³/s + hiErr)` for `j ≤ 2`, the bulk part `≤ C(hiErr + g_s/(s rad^{1+j}))`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNear

open Construction Existence Nil Models AHEndModel EndDefs

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-- **Near-plane frame at `p`** of a bulk-cover chart `Ψup` (all data of (N-a), (N-b) of the old plan): the end chart `Φ`
(globally smooth into the core cover, equal to the unwrapped end chart on the unit ball, centre `GHPt … (2r_c)` with
`2s' ≤ g_s|x₀|`), its lift `Λ` to the bulk cover on the unit ball (`(Λ w).1 = lift F (ghChartW w)`, `coreMap ∘ Φ = bulkMap ∘ Λ`),
and the transition `T` on an open `U ∋ p` with `T(U) ⊆ B(0,1)` and `Ψup = h • Λ ∘ T` on `U` (`h` a deck element). -/
def ArrNFrame (I : ConstructionInput) (Ψup : E7 → BulkCover I.D) (p : E7) (Fm : Fam) (n₀ : E3) (north : Bool)
    (x₀ : E3) (ψ₀ s' : ℝ) (Φ : E7 → CoreCover I.P I.AH) (Λ : E7 → BulkCover I.D) (h : Pihat) (T : E7 → E7)
    (U : Set E7) : Prop :=
  ContMDiff 𝓘₇ 𝓘₇ ∞ Φ ∧ (∀ w ∈ ball (0 : E7) 1, (Φ w).1 = endChartU I.P I.AH n₀ north x₀ ψ₀ s' w) ∧
    GHPt I.P I.AH north x₀ s' (2 * Scales.rc I.P) ∧ 2 * s' ≤ I.P.gs * ‖x₀‖ ∧
    ContMDiffOn 𝓘₇ 𝓘₇ ∞ Λ (ball 0 1) ∧
    (∀ w ∈ ball (0 : E7) 1, (Λ w).1 = I.N.lift Fm (ghChartW I.P n₀ north x₀ ψ₀ s' w)) ∧
    (∀ w ∈ ball (0 : E7) 1, coreMap I Fm (Φ w) = bulkMap I (Λ w)) ∧
    IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ T U ∧ (∀ q ∈ U, T q ∈ ball (0 : E7) 1) ∧
    ∀ q ∈ U, Ψup q = h • Λ (T q)

/-- **(N-a) `RefPhi` and the `close3` domain clause of the near-plane end charts**.
Test: `Φ q ∈ CoreCover` gives `g_s r_Y < r₁ = 2r_c` (`hI.r1_eq`); on the unit ball `r_Y(Φ q) = |z|² ∈ [7|x₀|/8, 9|x₀|/8]`
(`ghZ_spec`, `ghκ(s') ≤ |x₀|/8`), so `g_s r_Y ≥ (7/8)·2s' ≥ s'`. Plan: copy of the last part of `CrudeW4.crC_endRef'`
(`AtlasModelsCoreReadingCrudeAuxW4`): `phiProd_eq_X`, `chartReading_val`, the germ of `Subtype.val ∘ Φ` at `q ∈ B(0,1)` is
`endChartU` (the hypothesis), then `Phi1RefReading.phiProdX_refPhi_end` (needs `∀ N, (Is N).AH = (Is 0).AH`, from `hY`). -/
theorem arrN_chartRef (hI : FamilyScales Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ (N : ℕ) (Φ : E7 → CoreCover (Is N).P (Is N).AH) (n₀ : E3) (north : Bool) (x₀ : E3)
      (ψ₀ s' : ℝ), ContMDiff 𝓘₇ 𝓘₇ ∞ Φ → GHPt (Is N).P (Is N).AH north x₀ s' (2 * Scales.rc (Is N).P) →
      2 * s' ≤ (Is N).P.gs * ‖x₀‖ →
      (∀ w ∈ ball (0 : E7) 1, (Φ w).1 = endChartU (Is N).P (Is N).AH n₀ north x₀ ψ₀ s' w) →
      (∀ q ∈ ball (0 : E7) 1, (Is N).P.gs * (Is N).AH.r (Φ q).1.2 ≤ 2 * Scales.rc (Is N).P ∧
        s' ≤ max (Is N).P.gs ((Is N).P.gs * (Is N).AH.r (Φ q).1.2)) ∧
      RefPhi (phiProd (Is N).P (Is N).AH) Φ s' A₀ := by
  exact arrN_chartRef_aux hI Yc hY

/-- **(N-b) Existence of the near-plane frame**. Tail form, `Cg` before the family.
Construction (module docstring, item 5): the base point of `arrUp v p` lies within `r_p = rmin < 2r_c = r₁` of exactly one
plane (`ArrFrameAt`, far arrays `≥ L_b/4`), of family `Fm`; `coreMap_onto`-type surjectivity / `NearPlaneData'.nu_lift`
give `(n_p, z_p)` with `coreMap Fm (n_p, endMap z_p) = bulkMap(arrUp v p)`, `g_s|z_p|² = r_p ≥ 24R` (margin
`50RRm ≤ s`, `r_p ≥ 0.49 s/Rm`). `x_p = ghX0 z_p`, `north := (0 ≤ x_p 2)`, `s' := min(s, g_s|x_p|/2)`, `x₀ := (1 − τκ/|x_p|)x_p`
(`κ = ghκ s'`, `τ ∈ [0,1)` with `g_s(|x_p| + (1 − τ)κ) < r₁`, `τ = 0` unless `r_p` is within `g_sκ` of `r₁`), `ψ₀` the
fibre angle of `z_p`, `n₀ = n_p`, `ε := (r₁/g_s − |x₀| − κ)/(2κ)`; `Φ := toCoreCover ∘ endChartU(…) ∘ arrNSq ε`
(`arrNSq_eq`, `arrNSq_norm_lt`; image radius `< |x₀| + (1+ε)κ < r₁/g_s`); `Λ` from `aek_Phi_exists` (tube `R₁ < |z|²`,
`R < g_s|z|²`) composed with `arrNSq ε` (`Λ` only matters on the unit ball); `h ∈ Π̂` with `arrUp v p = h • Λ(T₀)`,
`T₀ = (0, 0, −τ e_rad)` (`bulkMap_eq_iff`); `T := Λ⁻¹ ∘ (h⁻¹ •) ∘ arrUp v` near `p` by the inverse function theorem
(`Λ` is a local diffeomorphism: `endChartU_props`, `aek_mfderiv_Phi`, `NearPlaneData'.lift_smooth` and the invertibility of
`D lift` on the tube), `U` a small open ball around `p`.
Scales: `s' ≤ s`; `s·rad v ≤ Cg s'` and `s' ≤ Cg s rad v` (`r_p ≍ s·dist(v,L)` from `arrG_rmin`, `rad v = min(1, dist/2)`);
`s ≤ Cg Rm s'` and `s ≤ Cg Rm g_s|x₀|` (`dist(v, L) ≥ 1/Rm`). The precise form in which
`bulkMap_eq_iff` produces the deck element and the local invertibility of `Λ` need care. -/
theorem arrN_frame (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cg : ℝ), 1 ≤ Cg ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ p ∈ ball v ((arrM hI Sf k p₀ fr).rad v),
        rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D
            (arrUp (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) (arrM hI Sf k p₀ fr) v p)) < 2 * Scales.rc (Is (k + Sf.N₀)).P →
        ∃ (Fm : Fam) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s' : ℝ)
          (Φ : E7 → CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) (Λ : E7 → BulkCover (Is (k + Sf.N₀)).D)
          (h : Pihat) (T : E7 → E7) (U : Set E7),
          ArrNFrame (Is (k + Sf.N₀)) (arrUp (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) (arrM hI Sf k p₀ fr) v) p
            Fm n₀ north x₀ ψ₀ s' Φ Λ h T U ∧
          s' ≤ hiS hI Sf k p₀ ∧ hiS hI Sf k p₀ * (arrM hI Sf k p₀ fr).rad v ≤ Cg * s' ∧
          s' ≤ Cg * (hiS hI Sf k p₀ * (arrM hI Sf k p₀ fr).rad v) ∧ hiS hI Sf k p₀ ≤ Cg * Rm * s' ∧
          hiS hI Sf k p₀ ≤ Cg * Rm * ((Is (k + Sf.N₀)).P.gs * ‖x₀‖) := by
  exact N2a.arrN_frame_main hI C K Kt Cp

/-- **(N-e) End matching**. For late members, on the unit
ball of a near-plane end chart, `G_E = s'⁻³(Φ^*φ_prod − Λ^*φ₀^b)` is `C³` with jets `≤ Ce(1/|x₀| + m̃L_T + ε)`.
Plan. (1) Germs: on `B(0,1)`, `chartReading Φ φ_prod = ghReadW`-reading of `endCorePull φ_prodX` (`phiProd_eq_X`,
`chartReading_val`, `endChartU = endCore ∘ ghChartW`), and `chartReading Λ φ₀^b = ghReadW` of the `W`-form
`liftPull φ₀^b` (`aek_mfderiv_Phi`). (2) ALGEBRA (copy of `ExtX4.split_identity_X4`/`phiAdd_lift_eval`/`bridge_vec`
with `c_F := 1`): `liftPull φ₀^b = endPhiA + basicPull φ_ext⁰` on the tube, `φ_ext⁰ = (A_F − θ_lin)∧J₀ +
Σ_F (1 − w_F)V_F` (`wA`: `1 − w_F = 2g_s/|X|` for `F ≠ Fm`, `0` for `F = Fm`). (3) ESTIMATES, each as an `EndReadU … 3`
bound, summed by `endReadU_add`: `endCorePull φ_prodX − endPhiTN` (AH4 `triple_close`, `metric_close`: `≤ C e^{-c|x₀|}
≤ C/|x₀|`; template `Phi1RefReadingEnd7`, `ExtGammaCore*`), `endPhiTN − endPhiA + m̃ φ₁^TN + dγ_A = −D_A`
(`endMatchA_readU_X2`: `≤ C(m̃g_s + m̃²(g_s|x₀|)²) ≤ C m̃L_T`), `m̃ φ₁^TN` (`≤ Cε`, the end `φ₁` reading of
`Phi1RefReading`), `dγ_A` (`≤ C m̃ L_T`, `endGammaA`: `|Z| ≲ |X|²/L_T`), `basicPull φ_ext⁰` (`gaugeA_jets` for `A_F`,
`θ_lin = O(m̃|X|)`, `aek_basicPull_read`; the `2g_s/|X|` part `≤ C/|x₀|` with bounded jets: `Vfun`-type bounds of
`CrudeW4.jb_Vfun_chartW4`). All for centres `GHPt … (2r_c)` (no lower radius beyond `2R₁ < |x₀|`).
Test of the claim (1 − V): `φ₀^b − φ_A − (A_F − θ_lin)∧J₀ = (1 − V)(e¹⁴⁵ + e³⁴⁶ + e²⁵⁶)` in the end coframe, size `2/|z|²`;
the own family's triple is `e¹²³` with weight `1` on both sides (`wA Fm Fm = 1`). -/
theorem arrN_GE (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ (Ce : ℝ) (N₀ : ℕ), 0 ≤ Ce ∧ ∀ N, N₀ ≤ N → ∀ (Fm : Fam) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s' : ℝ)
      (Φ : E7 → CoreCover (Is N).P (Is N).AH) (Λ : E7 → BulkCover (Is N).D),
      ContMDiff 𝓘₇ 𝓘₇ ∞ Φ → GHPt (Is N).P (Is N).AH north x₀ s' (2 * Scales.rc (Is N).P) →
      2 * s' ≤ (Is N).P.gs * ‖x₀‖ →
      (∀ w ∈ ball (0 : E7) 1, (Φ w).1 = endChartU (Is N).P (Is N).AH n₀ north x₀ ψ₀ s' w) →
      ContMDiffOn 𝓘₇ 𝓘₇ ∞ Λ (ball 0 1) →
      (∀ w ∈ ball (0 : E7) 1, (Λ w).1 = (Is N).N.lift Fm (ghChartW (Is N).P n₀ north x₀ ψ₀ s' w)) →
      ContDiffOn ℝ 3 (fun w => s'⁻¹ ^ 3 • (chartReading Φ (phiProd (Is N).P (Is N).AH) w -
          chartReading Λ (phiStd0 (Is N)) w)) (ball 0 1) ∧
      ∀ w ∈ ball (0 : E7) 1, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun w => s'⁻¹ ^ 3 •
          (chartReading Φ (phiProd (Is N).P (Is N).AH) w - chartReading Λ (phiStd0 (Is N)) w)) w‖ ≤
        Ce * (1 / ‖x₀‖ + Scales.mt (Is N).P * (Is N).P.LT + Scales.ε (Is N).P) := by
  exact ArrNearN4.arrN_GE' hI hF Yc hY

/-- **(N-f) The `θ̃`-reading of the unsquashed array charts with three derivatives** (this is
also R1 `tra_theta_close` with `j ≤ 1`). On `B(0, 13/10 rad v)`:
`‖Dʲ(s⁻¹ traPhi_v^*θ̃ − dv⁰)‖ ≤ Kθ (hiErr + g_s/(s·rad^{1+j}))`, `j ≤ 3`.
Test: radial gauge `e(y) = s⁻¹∫₀¹ t ι_y G(ty) dt`, `G = s²(FF ∘ base)` read through `abxLam`; ball points are at true distance
`r ≥ 0.35 s·dist(v,L)` (`rad ≤ dist/2`, `arrG_rmin`) and `|y| ≤ 0.65 dist`: near-plane part `s^{1+j}|y| g_s r^{-2-j}
≤ C g_s/(s dist^{1+j}) ≤ C g_s/(s rad^{1+j})` (for `dist ≥ 2`, `rad = 1`); far part `K R³(m̃s + ER)` with `R ≍ 1/rad ≤ 2Rm`,
`≤ 36K hiErr` (`hiC_num`).
Plan: (a) `traPhi v = bulkChartUp(c_v, s, ·) ∘ traAfL F`, `traAfL F` an isometry fixing `dx⁰` (`tra_afVec_coord0`); flows and
smoothness from `tra_geo`/`arrG_chart`, base identity `abx_chartUp_base`; (b) copy the proof of `hiB_theta_close`
(`hiB_chart_theta`, `abk_G_identity`, `abt_beta_jets`) with `hiB_FF_jets` replaced by the lemma
(c) `arrN_FF_jets` (in an auxiliary file): for `q` with `R' := 4R ≤ rmin(base q)`,
`‖Dʲ_q (FF ∘ abxBase ρ u)(q)‖ ≤ K((m̃ + E/ϱ_q) + g_s/rmin_q²)·(ρ/min(rmin_q, ϱ_q))ʲ`, `j ≤ 4`: where `rmin ≥ L_T/64` it is
`hiB_FF_jets`/`abx_FF_chart_jets3`; on the tube `rmin < r₁` of the nearest plane, `FF` in the coordinates `(n, X)` is
`chartF^*F = g_s dθ_model + dA_F` (`GaugeExtX.gaugeExt_main`, last clause; `gaugeA_jets`, `k ≤ 5`), `dθ_model` the explicit
monopole (`|∇ʲ| ≤ C|X|^{-2-j}`), converted to the frame of `FF` (`FF_eq`, `frameExp`) by the polynomial map `chartF`. -/
theorem arrN_theta (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Kθ : ℝ), 0 ≤ Kθ ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm,
        ContDiffOn ℝ 4 (traErr (Is (k + Sf.N₀)) (traPhi (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) v) (hiS hI Sf k p₀))
          (ball 0 (13 / 10 * (arrM hI Sf k p₀ fr).rad v)) ∧
        ∀ y ∈ ball (0 : E7) (13 / 10 * (arrM hI Sf k p₀ fr).rad v), ∀ j ≤ 3,
          ‖iteratedFDeriv ℝ j (traErr (Is (k + Sf.N₀)) (traPhi (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) v)
            (hiS hI Sf k p₀)) y‖ ≤
            Kθ * (hiErr Sf k + (Is (k + Sf.N₀)).P.gs /
              (hiS hI Sf k p₀ * (arrM hI Sf k p₀ fr).rad v ^ (j + 1))) := by
  exact ArrNearN5.arrN_theta' hI hF Yc hY C K Kt Cp

/-- **(N-c)+(N-d) Jets of the transition `T`** (proved in
`AtlasModelsArrNearAuxN3a–g.lean` from `arrN_theta` and the end-coframe bound `N3.n3_end` (`…AuxN3m.lean`);
placed AFTER `arrN_theta`, whose conclusion it uses). For every `Cg` there is `Cn` (before the
family) such that for every near-plane frame with `s' ≤ Cg s rad v` the jets of `T` of orders `1..4` are `≤ Cn (s/s')ʲ` on a
smaller open `U' ∋ p`, and `(s'/s) DT` has inverse `≤ Cn`.
Plan: coframe identity. With `Θ_b = s⁻¹ arrUp^*(θ̃, e)` and `Θ_e = s'⁻¹ Λ^*(θ̃, e)` (`E7 →L E7`-valued),
`Ψup = h • Λ ∘ T` and `h^*θ̃ = ±θ̃`, `h^*eᵃ = ±e^{π a}` (`lift_theta`, `deck` action on `eᵃ`, `EtaSigns`) give
`Θ_b = S_h Θ_e(T) (s'/s) DT` on `U` (`S_h` a constant signed permutation; only its NORM `1` is used here). Hence
`DT = (s/s') Θ_e(T)⁻¹ S_h⁻¹ Θ_b`. Bounds: `Θ_e` has jets `≤ C` and inverse `≤ C` on the unit ball (`aek_readU_theta`,
`aek_readU_coframe`, `end_metric_lowerG`; their centre hypothesis `AEndPt` has `g_s|x₀| ≤ 7r_c/4` — redo with the margin of
the frame, the gauge jets `gaugeA_jets` hold on all of `{|X| < r₁}`); `Θ_b`: `e`-rows exact affine (`hiB_e_affine`),
`θ`-row `dv⁰ + 𝔞` with `𝔞(e₀) = 0` (curvature is basic) and jets `≤ Kθ (hiErr + g_s/(s rad^{1+j}))` (`arrN_theta`), so
`‖DʲΘ_b‖ ≤ C rad^{-j} ≤ C (Cg λ)ʲ`, `‖Θ_b⁻¹‖ ≤ C` (block triangular). Differentiate the identity three times (Faà di Bruno
for `Θ_e ∘ T`, `‖DT‖ ≤ Cλ`); `U'` = a ball around `p` inside `U` on which these hold. -/
theorem arrN_Tjets (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) (Cg : ℝ) :
    ∃ (N₁ : ℕ) (Cn : ℝ), 1 ≤ Cn ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ p ∈ ball v ((arrM hI Sf k p₀ fr).rad v),
      ∀ (Fm : Fam) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s' : ℝ)
        (Φ : E7 → CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) (Λ : E7 → BulkCover (Is (k + Sf.N₀)).D)
        (h : Pihat) (T : E7 → E7) (U : Set E7),
        ArrNFrame (Is (k + Sf.N₀)) (arrUp (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) (arrM hI Sf k p₀ fr) v) p
          Fm n₀ north x₀ ψ₀ s' Φ Λ h T U →
        s' ≤ hiS hI Sf k p₀ → s' ≤ Cg * (hiS hI Sf k p₀ * (arrM hI Sf k p₀ fr).rad v) →
        ∃ U' ⊆ U, IsOpen U' ∧ p ∈ U' ∧
          (∀ q ∈ U', ∀ j, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j T q‖ ≤ Cn * (hiS hI Sf k p₀ / s') ^ j) ∧
          ∀ q ∈ U', ∀ w : E7, ‖w‖ ≤ Cn * (s' / hiS hI Sf k p₀) * ‖fderiv ℝ T q w‖ := by
  exact N3.n3_main hI C K Kt Cp Cg
    (N3.n3_src hI C K Kt Cp (arrN_theta hI hF Yc hY C K Kt Cp)) (N3.n3_end hI hF Yc hY)

/-- **(N-f′) The `φ₀^b`-reading of the array chart at chart points**.
`‖Dʲ(s⁻³ arrUp_v^*φ₀^b − φ₀)(p)‖ ≤ Kp · arrErr3`, `j ≤ 2`, `p ∈ B(v, rad v)`.
Plan: on `B(v, rad v)` `arrUp v q = traPhi v (q − v)` (`acpt_sqBall_eq`, `13/10 > 1`); the reading of `φ₀^b` through a
`bulkChartUp` chart is the algebraic expression of `hiC_read_phi`/`hiC_comp_small` (`AtlasModelsBulkHighReadingAuxC*`) in
`a = (s⁻¹abxLam, θ-reading)` with all `c_F := 1` (so no `c_F` jets are needed): `θ`-row from `arrN_theta`, `e`-rows exact
affine (`hiB_e_affine`, `hiB_e_close`: `C m̃ s`); `traAfL F` preserves `φ₀` (`pullAlt (traAfL F) stdPhi = stdPhi`
for all four families, `fin_cases` over the 35 triples); finally
`g_s/(s rad^{1+j}) ≤ 8 g_s Rm³/s` (`rad v ≥ 1/(2Rm)` from `Adm`), `hiErr ≤ arrErr3`. -/
theorem arrN_phiStd0 (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Kp : ℝ), 0 ≤ Kp ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ p ∈ ball v ((arrM hI Sf k p₀ fr).rad v), ∀ j ≤ 2,
        ‖iteratedFDeriv ℝ j (fun q ↦ (hiS hI Sf k p₀)⁻¹ ^ 3 • chartReading
            (arrUp (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) (arrM hI Sf k p₀ fr) v) (phiStd0 (Is (k + Sf.N₀))) q -
            stdPhi) p‖ ≤ Kp * arrErr3 hI Sf k p₀ Rm := by
  exact n6_phiStd0 hI C K Kt Cp (arrN_theta hI hF Yc hY C K Kt Cp)

/-- **Arithmetic of the transported end error**. `Rm²(m̃L_T + ε) ≤ Kq hiErr` for `1 ≤ Rm ≤ hiRX`.
Test: `m̃L_T = f²/2` (`f = L_T/L_b = famRatio`), `Rm² ≤ f^{-1/8}`: `f^{15/8}/2 ≤ f^{1/4}`; `ε ≤ E = ε log(1/ε)` for
`ε ≤ 1/e` and `E·Rm⁴ ≤ 36 hiErr` (`hiC_num`, `R := Rm`, with `ρ := s` any admissible scale, e.g. from `ArrHyp`). Plan:
`hiC_num`, `bt_eps_small`, `famRatio`/`hiRX`/`hiErr` unfolded (`Real.rpow` algebra as in `AtlasModelsArrScalesAux*`). -/
theorem arrN_num (hI : FamilyScales Is) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Kq : ℝ), 0 ≤ Kq ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
        Rm ^ 2 * (Scales.mt (Is (k + Sf.N₀)).P * (Is (k + Sf.N₀)).P.LT + Scales.ε (Is (k + Sf.N₀)).P) ≤
          Kq * hiErr Sf k := by
  exact arrN_num_aux hI C K Kt Cp

end ArrNear
end Approx
end EinsteinSmallDiameter
