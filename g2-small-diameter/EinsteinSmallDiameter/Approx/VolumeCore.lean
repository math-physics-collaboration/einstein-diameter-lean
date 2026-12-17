import EinsteinSmallDiameter.Approx.VolumeBulk
import EinsteinSmallDiameter.Existence.CoreY
import EinsteinSmallDiameter.Approx.VolumeCoreAux1
import EinsteinSmallDiameter.Approx.VolumeCoreAux2
import EinsteinSmallDiameter.Approx.VolumeCoreAux9

/-!
# Volume of core regions, one member

On the core cover `E3 × Y` the product metric is
`g_prod = Σ(λⁱ)² + g_s²g_Y` (`prod_inner_eq`), with `|det λ| = L_TL₂L₃` (`λ¹ = L_T(dn¹ − n²dn³)`, `λ² = L₂dn²`,
`λ³ = L₃dn³`). Hence, if `coreMap^*g_app ≤ A·g_prod` on `A × B`,
`vol_{g_app}(coreMap F(A × B)) ≤ √A⁷·L_TL₂L₃g_s⁴·Leb(A)·vol_{g_Y}(B)` (`coreVol_upper`). No injectivity of `coreMap`
modulo `coreGroup` is needed (upper bound, `vg_image_le_lintegral`).
-/

open MeasureTheory Set Filter Bundle
open scoped ENNReal Manifold Topology ContDiff

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- The metric of `φ_prod` is the product metric:
`g_prod(e37(u,w), e37(u,w)) = Σᵢ λⁱ(e37(u,w))² + g_s²|w|²_{g_Y}`.
Proof plan: as `DiamPartsAux2.dpa_prod_inner` (which is the case `u = 0`): `φ_prod = pullAlt (dpaM ∘ adaptedMap) stdPhi`
(`dpa_phiProd_eq`, `phiN_eq_pullAlt_adaptedMap`), `Assembly.formInner_frame`, and the coordinates of
`adaptedMap Y q.1 (dpaM (e37 (u, w)))`: the first three are `λⁱ(e37(u,w))` (`lam`, `lamN`), the last four the
coordinates of `g_s w` in the orthonormal `adaptedBasis` (`dpa_xi_norm`). Needs `Y.ah = AH` as in `dpa_prod_inner'`:
state for `AH` and `subst`. -/
theorem prod_inner_eq (P : Params) (Y : CoreY) (q : CoreCover P Y.ah) (u : E3) (w : TangentSpace 𝓘₄ q.1.2) :
    Assembly.formInner (atPoint (phiProd P Y.ah) q) (e37 (u, w)) (e37 (u, w)) =
      ∑ i : Fin 3, (lam P Y.ah i q ![e37 (u, w)]) ^ 2 + P.gs ^ 2 * ‖w‖ ^ 2 := by
  exact vca_prod_inner_eq P Y q u w


/-- **`core_param_cover` with a `CoreY`.** The statement of `core_param_cover` has no `Y : CoreY`, but the product metric
(`prod_inner_eq`: the adapted frame of `Existence/CoreFrame.lean`) lives on `CoreY`; so the parametrisation is proved here for
`Y : CoreY` with `Y.ah = I.AH` (`hY`). Proof: `vca_cover_generic` (`VolumeCoreAux9.lean`); `CoreCover` is nonempty by
`ConstructionInput.overlap_nonempty`. -/
theorem core_param_cover' (I : ConstructionInput) (Y : CoreY) (hY : Y.ah = I.AH) (A : Set E3)
    (hA : MeasurableSet A) (B : Set I.AH.Y) (hB : MeasurableSet B) :
    ∃ (f : ℕ → E7 → CoreCover I.P I.AH) (S : ℕ → Set E7),
      (∀ n, MeasurableSet (S n)) ∧
      {q : CoreCover I.P I.AH | q.1.1 ∈ A ∧ q.1.2 ∈ B} ⊆ ⋃ n, f n '' S n ∧
      (∀ n, ∀ x ∈ S n, (f n x).1.1 ∈ A ∧ (f n x).1.2 ∈ B ∧ ContMDiffAt 𝓘₇ 𝓘₇ ∞ (f n) x ∧
        ∃ V ∈ 𝓝 x, InjOn (f n) V) ∧
      (∑' n, ∫⁻ x in S n, ENNReal.ofReal (Real.sqrt (Matrix.of fun i j : Fin 7 ↦
          Assembly.formInner (atPoint (phiProd I.P I.AH) (f n x))
            (mfderiv 𝓘₇ 𝓘₇ (f n) x (E7.e i)) (mfderiv 𝓘₇ 𝓘₇ (f n) x (E7.e j))).det)) ≤
        ENNReal.ofReal (I.P.LT * I.P.L2 * I.P.L3 * I.P.gs ^ 4) * volume A *
          TauCeti.riemannianVolume 𝓘₄ I.AH.Y B := by
  obtain ⟨y, -, hy⟩ := I.overlap_nonempty
  exact vca_cover_generic I.P I.AH Y hY ⟨y, hy⟩ A hA B hB

variable {I : ConstructionInput} {K : ℝ → ℝ}


/-- **`coreVol_upper` with a `CoreY`** (`hY : Y.ah = I.AH`): the proof of `coreVol_upper` with `core_param_cover'`; this is the
version to use. -/
theorem coreVol_upper' (S : ApproxSolution I (l4Inputs I) K) (hgs : I.P.gs < I.P.LT)
    (hLb : I.P.LT < Scales.Lb I.P) (hτ : Scales.τ₀ I.P ≠ 0) (Y : CoreY) (hY : Y.ah = I.AH) (F : Fam)
    (A : Set E3) (hA : MeasurableSet A)
    (B : Set I.AH.Y) (hB : MeasurableSet B) (Acst : ℝ) (hAcst : 0 ≤ Acst)
    (hcmp : ∀ q : CoreCover I.P I.AH, q.1.1 ∈ A → q.1.2 ∈ B → ∀ w : E7,
      Assembly.formInner (atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap I F) S.φ) q) w w ≤
        Acst * Assembly.formInner (atPoint (phiProd I.P I.AH) q) w w) :
    rvol (S.datum hgs hLb hτ) {z | z.ofWithMetric ∈ coreMap I F '' {q | q.1.1 ∈ A ∧ q.1.2 ∈ B}} ≤
      ENNReal.ofReal (Real.sqrt Acst ^ 7 * (I.P.LT * I.P.L2 * I.P.L3 * I.P.gs ^ 4)) * volume A *
        TauCeti.riemannianVolume 𝓘₄ I.AH.Y B :=
  vca_coreVol_upper S hgs hLb hτ F A B Acst hAcst hcmp (core_param_cover' I Y hY A hA B hB)

end Approx
end EinsteinSmallDiameter
