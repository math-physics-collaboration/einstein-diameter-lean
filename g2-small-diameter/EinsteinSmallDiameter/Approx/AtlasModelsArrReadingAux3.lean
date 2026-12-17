import EinsteinSmallDiameter.Approx.AtlasModelsArrWeightAux2
import EinsteinSmallDiameter.Approx.AtlasEndRawAux15
import EinsteinSmallDiameter.Approx.AtlasModelsArrNear3

/-!
# Array readings, NEAR part: the local factorisation through the core cover

At a point `p` of a chart ball with `rmin(Ψ_v p) < 2r_c` the bulk machinery does not apply (`φ_app ≠ φ_add` there, and below
`rmin = L_T/64` not even the bulk readings of `θ̃`, `c_F` are small: the monopole curvature `g_s/r²` is not `≤ E/ϱ`). The only
control of `φ_app` is `ApproxSolution.close3`, in core-cover charts at a scale `s' ≤ g_s r_Y` whose unit ball stays in
`{g_s r_Y ≤ 2r_c}`. Scales: `r := rmin(Ψ_v p) ≥ (1 − δ) s d/2 ≥ 0.49 s/Rm ≥ 24 R` (`d = dist(v, L) ≥ 1/Rm`, `s ≥ 50 R Rm`), local
scale `s' ≍ r`, so `s/s' ≤ Cn Rm`; each `t`-derivative transferred from `s'` to `s` costs `s/s'`.
* `ArrCoreFac` — a local factorisation `Ψ = coreMap F ∘ Φ ∘ T` near `p` through a globally smooth core chart `Φ` with the
  `close3` hypotheses at scale `s'` and the `RefPhi` bounds of `φ_prod` with constant `A`.
* `arrN_local` (to be split as in its docstring) — existence of such a factorisation with uniform `A`, `Cn`,
  jets of `T` of order `1..4` bounded by `Cn (s/s')ʲ` on `U`, and the closeness of the `φ_prod` reading at `p`:
  `‖Dʲ(s⁻³(Φ∘T)^*φ_prod − φ₀)(p)‖ ≤ Cn · arrErr3`, `j ≤ 2` (`arrErr3 = hiErr + g_s Rm³/s`, `AtlasModelsArrReadingAux1`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- **Local core factorisation** of a chart `Ψ : ℝ⁷ → M` near `p`: `Φ : ℝ⁷ → CoreCover` globally smooth, its unit ball in
`{g_s r_Y ≤ 2r_c}` with `s' ≤ max(g_s, g_s r_Y)` (the `close3` domain clause), `RefPhi` of `φ_prod` at scale `s'` with
constant `A`, an open `U ∋ p`, `T` smooth on `U` with `T(U) ⊆ B(0, 1)` and `Ψ = coreMap F ∘ Φ ∘ T` on `U`. -/
def ArrCoreFac (I : ConstructionInput) (Ψ : E7 → I.sevenManifold.M) (p : E7) (s' A : ℝ) (Fm : Fam)
    (Φ : E7 → CoreCover I.P I.AH) (T : E7 → E7) (U : Set E7) : Prop :=
  0 < s' ∧ ContMDiff 𝓘₇ 𝓘₇ ∞ Φ ∧
    (∀ q ∈ ball (0 : E7) 1, I.P.gs * I.AH.r (Φ q).1.2 ≤ 2 * Scales.rc I.P ∧
      s' ≤ max I.P.gs (I.P.gs * I.AH.r (Φ q).1.2)) ∧
    RefPhi (phiProd I.P I.AH) Φ s' A ∧
    IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ T U ∧ (∀ q ∈ U, T q ∈ ball (0 : E7) 1) ∧
    ∀ q ∈ U, Ψ q = coreMap I Fm (Φ (T q))

/-- **The near-plane factorisation .** Tail form, constants `A`, `Cn` before the family.
At every point `p` of an array chart ball with `rmin(arrUp v p) < 2r_c` there are a local scale `s' ∈ [s/(Cn Rm), s]`, a
local core factorisation of `Ψ_v` near `p` (`ArrCoreFac`, constant `A`) with jets `‖DʲT‖ ≤ Cn (s/s')ʲ` (`1 ≤ j ≤ 4`) on `U`,
and the reading of `φ_prod` through `Φ ∘ T` is `Cn · arrErr3`-close to `φ₀` at `p` in `C²`.

Plan (each item ≲ 300 lines):
* (N-a) CHART. `Φ` = the unwrapped end chart `endChartU P AH n₀ north x₀ ψ₀ s'` made globally smooth (compose with the
  diffeomorphism `y ↦ y/√(1 + 4‖y‖²)` of `ℝ⁷` onto `B(0, 1/2)`, or reuse the squash of `coreEndPsi`), centred RADIALLY INWARD of
  the point (`g_s|x₀| = min(r, 2r_c·16/17)`-type choice so that the unit ball lies in `{g_s|x| < 2r_c}` and still contains the
  point: `|x − x₀| ≤ κ = s'/(8g_s)`), `s' = r/16`; `GHPtG … (2r_c)`; `A` from `phiProdX_end_mainG` + the bounded jets of the
  smoothing diffeomorphism (`RefPhi` survives an invertible `C³`-bounded reparametrisation; `close3`'s positivity/metric
  clauses from `csAux_isPositive_pullAlt`, `read_metric_half`).
* (N-b) FACTOR. `coreMap F (n, endMap z) = bulkMap (lift F (n, z))` (`NearPlaneData'.nu_lift`, `coreMap_bulkMap`, needs
  `R < g_s|z|²`, true: `g_s|z|² ≥ (7/8) g_s|x₀| ≥ 20R`); `bulkMap(arrUp v q) = bulkMap(Λ(T q))` with `Λ = lift F ∘ (n, ghF)`;
  `T := Λ⁻¹ ∘ h⁻¹ ∘ arrUp v` locally, `h ∈ Π̂` the deck element with `arrUp v p = h·Λ(q₀)` (`vbulk_eq_iff`), `Λ` a local
  diffeomorphism (`endChartU_props`: invertible differential; `aek_Phi_exists`/`aek_mfderiv_Phi` for the lift).
* (N-c) COFRAME IDENTITY. With `Θ_b = s⁻¹ (arrUp v)^*(θ̃, e)` and `Θ_e = s'⁻¹ Λ^*(θ̃, e)` (as `E7 →L E7`):
  `Θ_b = S_h · Θ_e(T) · (s'/s) DT` on `U`, `S_h` the constant signed permutation of `h` (`lift_θ`, `deck` action on `eᵃ`),
  which preserves `φ₀`.
* (N-d) T-JETS from (N-c): `DT = (s/s') Θ_e(T)⁻¹ S_h⁻¹ Θ_b`; `Θ_e` is `C³`-bounded with bounded inverse (`aek_readU_theta`,
  `aek_readU_coframe`, metric lower bound of the end chart `end_metric_lowerG`), `Θ_b` is `C³`-bounded (e-part exact affine
  `hiB_e_affine`; θ-part from (N-f)); differentiate the identity three times.
* (N-e) END MATCHING (explicit, end chart only): `‖s'⁻³ endChartU^*φ_prod − pullAlt(Θ_e, φ₀)‖_{C³(B(0,1))} ≤ C(g_s/(g_s|x₀|)
  + m̃ L_T + e^{-c|x₀|})`: `reading_phiProdX_endG` (`PhiS` form), `AH.triple_close` (AH4), Gibbons–Hawking triple of the
  Taub–NUT end (`V = 1 − 2/|x|`: deviation `2g_s/r`), `lift_theta` (`θ̃ = g_sθ_model + A`, `gauge8_bound`, `gaugeA_jets`),
  `lift_proj` + `chartF` (coframe `eᵃ` vs `λⁱ`, `g_s dxᵃ` up to `m̃`-terms), index/sign convention `psiPerm`, `psiSign`.
* (N-f) BULK θ̃ NEAR THE PLANES: jets `≤ 3` of `s⁻¹(arrUp v)^*θ̃ − dv⁰` at `p` are `≤ C(hiErr + g_s Rm³/s)`: radial-gauge identity
  `abk_G_identity` (generic) with the near-plane curvature bound `|∇ʲ FF| ≤ C(g_s/r^{2+j} + m̃ L_T^{−j})`
  (`chartF^*F = dA − 2g_sΩ_mono`, `gaugeA_jets`, explicit monopole `Ω`), integrated along the ray from `c_v`
  (points of the ray have `r ≥ s d/2`): `s^{1+j}·g_s/(s d)^{2+j}·rad ≤ C g_s Rm^{1+j}/s`.
* (N-g) ASSEMBLY of the closeness: `s⁻³(Φ∘T)^*φ_prod = pullAlt((s'/s)DT, endReading∘T)`; by (N-e) `= pullAlt(Θ_b',
  φ₀) + transported error` with `Θ_b' = Θ_e(T)(s'/s)DT = S_h⁻¹Θ_b` (N-c); `pullAlt(S_h⁻¹Θ_b, φ₀) = pullAlt(Θ_b, φ₀)` and
  `Θ_b = id + O(hiErr + g_s Rm³/s)` in `C²` (N-f, `hiB_e_affine`); the transported error costs `(s/s')² ≤ Cn² Rm²` times
  `C g_s/r ≤ C g_s Rm/s`: total `≤ C g_s Rm³/s`. -/
theorem arrN_local (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (A Cn : ℝ), 0 < A ∧ 1 ≤ Cn ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ p ∈ ball v ((arrM hI Sf k p₀ fr).rad v),
        rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D
            (arrUp (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) (arrM hI Sf k p₀ fr) v p)) < 2 * Scales.rc (Is (k + Sf.N₀)).P →
        ∃ (s' : ℝ) (Fm : Fam) (Φ : E7 → CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) (T : E7 → E7) (U : Set E7),
          ArrCoreFac (Is (k + Sf.N₀)) ((arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v) p s' A Fm Φ T U ∧
          s' ≤ hiS hI Sf k p₀ ∧ hiS hI Sf k p₀ ≤ Cn * Rm * s' ∧
          (∀ q ∈ U, ∀ j, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j T q‖ ≤ Cn * (hiS hI Sf k p₀ / s') ^ j) ∧
          ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (fun q ↦ (hiS hI Sf k p₀)⁻¹ ^ 3 •
              chartReading (fun q' ↦ Φ (T q')) (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) q - stdPhi) p‖ ≤
            Cn * arrErr3 hI Sf k p₀ Rm := by
  exact ArrNear.arrN_local' hI hF Yc hY C K Kt Cp

end Approx
end EinsteinSmallDiameter
