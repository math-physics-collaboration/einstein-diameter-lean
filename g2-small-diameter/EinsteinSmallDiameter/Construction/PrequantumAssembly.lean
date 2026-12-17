import EinsteinSmallDiameter.Construction.Assembly
import EinsteinSmallDiameter.Construction.PrequantumMain
import EinsteinSmallDiameter.Construction.NearPlaneDoubled0
import EinsteinSmallDiameter.Construction.NearPlaneDoubled3
import EinsteinSmallDiameter.Construction.NearPlaneHard1
import EinsteinSmallDiameter.Construction.NearPlaneHard2

/-!
# From the doubled bulk bundle to `ConstructionInput`

The doubled bulk bundle of `exists_bulkDatum` (`DoubledBulk`, `PrequantumDoubling.lean`, with its connection
identity `dbl_theta`) together with the Atiyah–Hitchin package (which contains the end clause AH4) gives the
near-plane identifications with their overlap formula (`NearPlaneData'`, `NearPlane.lean`) and hence a
`ConstructionInput` (`Assembly.lean`).

The one hypothesis on the curvature is `ProductMonopole` (its monopole singularity is `−2g_s X_P^*Ω` in the
product-chart coordinates of each base plane, up to a smooth form); `ChargeForm` (F3) allows any transverse chart
and does not imply it. The curvature form `F` satisfies it (curvature lemma, (ii); Lean: `Approx/CurvatureMonopole.lean`).
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter.Construction.PrequantumCert

open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction AHEndModel

/-- **Lemma.** Subtracting the constant-coefficient forms `η²⁴, η³⁵` keeps the product-monopole form
(`G' = G − 2(α dy²∧dy⁴ + β dy³∧dy⁵)` is smooth). -/
theorem productMonopole_sub_eta {P : Params} {F ω₂₄ ω₃₅ : Form2} (hF : ProductMonopole P F)
    (h24 : IsEta24 ω₂₄) (h35 : IsEta35 ω₃₅) (α β : ℝ) :
    ProductMonopole P (F - (2 : ℝ) • (α • ω₂₄ + β • ω₃₅)) := by
  intro Fm
  obtain ⟨G, hG, hGF⟩ := hF Fm
  by_cases hne : Nonempty HcircOpens
  · obtain ⟨y0⟩ := hne
    refine ⟨fun x => G x - (2:ℝ) • (α • ω₂₄.altAt y0 + β • ω₃₅.altAt y0), ?_, ?_⟩
    · exact hG.sub contDiff_const
    · intro y hy hr u v
      have e24 : ω₂₄.altAt ⟨y, hy⟩ = ω₂₄.altAt y0 := by
        ext w; exact (h24 _ w).trans (h24 _ w).symm
      have e35 : ω₃₅.altAt ⟨y, hy⟩ = ω₃₅.altAt y0 := by
        ext w; exact (h35 _ w).trans (h35 _ w).symm
      have := hGF y hy hr u v
      have h3 : (F - (2 : ℝ) • (α • ω₂₄ + β • ω₃₅)).val ⟨y, hy⟩ ![u, v] =
          F.val ⟨y, hy⟩ ![u, v] - 2 * (α * ω₂₄.altAt ⟨y, hy⟩ ![u, v] + β * ω₃₅.altAt ⟨y, hy⟩ ![u, v]) := rfl
      rw [h3, e24, e35, this]
      simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.add_apply, smul_eq_mul]
      ring
  · exact ⟨fun _ => 0, contDiff_const, fun y hy => absurd ⟨⟨y, hy⟩⟩ hne⟩


/-- **The near-plane identification.** The near-plane identification with its overlap formula and
connection clause exists for the doubled bundle.

Proof plan, for each family `F` (base plane `P_F`, `T = ℝ³ × {0 < |X| < r₁}`):
(1) model bundle over `T`: points `(n, z)` of `ℝ³ × (ℂ² ∖ 0)/μ₄` over `chartF(n, g_s X(z))` with connection
`g_s θ_model + A⁰`, `A⁰ := K(G')`, `G'` the smooth extension of `chartF^*F' + 2g_s X^*Ω` (`hmono`; `ι₀^*G' = 0`
because `G'` is odd under `X ↦ −X`, so `dK G' = G'`); curvature `chartF^*F'` (`dθ_model = −2X^*Ω`, by direct computation);
(2) `T` is simply connected, so `prequantum_unique` (with `Ψ^*θ₂ = θ₁`) gives a connection-preserving bundle
isomorphism onto `D|_T`; `lift F = Ψ ∘ (model point)`; `lift_theta` with `A = A⁰`, `A_radial` since `ι_E ∘ K = 0`;
(3) reflection: `σ̂ ∘ Ψ ∘ J⁻¹` is another connection-preserving isomorphism, `= rot_c ∘ Ψ`; replace `Ψ` by
`rot_{c/2} ∘ Ψ` (fibre reversal turns `c` into `0`);
(4) **the sign `χ = +1`** for `π ∈ Π_σ` both `lift(coreN π n, L_π z)` and
`D.lift π (lift(n, z))` (`L_π ∈ SU(2)` covering `rho π`) are connection-preserving charts (`w(π) = +1`), so they
differ by a constant rotation `c_π`; rotating `lift` does not change `c_π`, and step (3) forces `2c_π = 0`, so
`χ(π) = e^{ic_π} = ±1` is an invariant of the bulk's lifts, and `ν_invariant` holds iff `χ ≡ 1`. For the doubled
bundle `χ = χ_L² = 1`: by `dbl_pi`, `dbl_sigma` and `dbl_theta` (`dbl^*θ = pr₁^*θ₂ − pr₂^*θ₂`) the charts of
`D = DB.D` are `dbl(Ψ₂, Ψ₂ ∘ σ)` of charts `Ψ₂` of `D₂`, whose constants enter twice with opposite signs
(`chi_sq_eq_one`). For a general `BulkDatum` this step fails, which is why `NearPlaneData'` is constructed here
and never assumed;
(5) `ν F (n, endMap z) := [lift F (n, z)]` is well defined (`endMap_eq_iff`: `i ↦ rot_{2π}`, `J ↦ σ̂`), and the
fields of `NearPlaneData` follow (`r_endMap`, `Xpl ∘ chartF = id`, `endMap_localDiffeo`, tube disjointness).

Proved from the lemmas of `NearPlaneDoubled1/2/3.lean` (`exists_modelConnection`,
`exists_preChart_of_connection`, `chart_sigma_fix`, `lift_pi_of_sigma`, `form_closed_of_datum`, `exists_nu`, `nu_*`). -/
theorem nearPlaneData'_of_doubled (P : Params) (AH : AtiyahHitchinData) (hR : P.gs * AH.R₁ < P.R)
    {F₀ δ : Form2} (hF : ChargeForm P.gs F₀) (hδ : FormEquivariant δ)
    (hmono : ProductMonopole P (F₀ - (2 : ℝ) • δ))
    (DB : DoubledBulk P ((1 / 2 : ℝ) • F₀ - δ) (F₀ - (2 : ℝ) • δ)) :
    Nonempty (NearPlaneData' (AH := AH) DB.D) := by
  have hcl := form_closed_of_datum DB.D
  have heq : FormEquivariant (F₀ - (2 : ℝ) • δ) := by
    have := formEquivariant_lin hF.equivariant hδ 1 (-2)
    have e : (1 : ℝ) • F₀ + (-2 : ℝ) • δ = F₀ - (2 : ℝ) • δ := by module
    rwa [e] at this
  have hhalf : F₀ - (2 : ℝ) • δ = (2 : ℝ) • ((1 / 2 : ℝ) • F₀ - δ) := by module
  choose A hA1 hA2 hA3 hA4 using fun Fm => exists_modelConnection P hcl heq hmono Fm
  obtain ⟨C0, hC0⟩ := exists_preChart_of_connection' P DB.D A hA1 hA2 hA3
  obtain ⟨C1, hC1, hσ⟩ := chart_sigma_fix P DB.D C0 (fun Fm n X w hX => by rw [hC0]; exact hA4 Fm n X w hX)
  have hπ := lift_pi_of_sigma' P DB hhalf hcl heq hmono C1 hσ
    (fun Fm n X w hX => by rw [hC1, hC0]; exact hA4 Fm n X w hX)
    (fun Fm => by rw [hC1, hC0]; exact hA3 Fm)
  exact nearPlaneData'_of_chartSystem hR DB.D ⟨C1, hσ, hπ⟩


/-- **The input of the construction exists** (route R-c): given the Atiyah–Hitchin package (with its end), a
curvature form `F` with the hypotheses F1–F3 and the product-monopole form, parameters with `g_s R₁ < R`, and the
forms `η²⁴, η³⁵`, there are `|a|, |b| ≤ 1/8` and a `ConstructionInput` with curvature
`F − 4πg_s(a η²⁴ + b η³⁵)`. Assembled from `exists_bulkDatum` and `nearPlaneData'_of_doubled`. -/
theorem exists_constructionInput' (P : Params) (AH : AtiyahHitchinData) (hR : P.gs * AH.R₁ < P.R)
    (F : Form2) (hF : ChargeForm P.gs F) (hmono : ProductMonopole P F)
    (ω₂₄ ω₃₅ : Form2) (h24 : IsEta24 ω₂₄) (h35 : IsEta35 ω₃₅) :
    ∃ a b : ℝ, |a| ≤ 1 / 8 ∧ |b| ≤ 1 / 8 ∧ ∃ I : ConstructionInput, I.P = P ∧ I.AH = AH ∧
      I.F = F - (2 : ℝ) • ((2 * Real.pi * P.gs * a) • ω₂₄ + (2 * Real.pi * P.gs * b) • ω₃₅) := by
  obtain ⟨a, b, ha, hb, ⟨DB⟩⟩ := exists_bulkDatum P F hF ω₂₄ ω₃₅ h24 h35
  have hδ := (halfForm_props hF.closed hF.equivariant h24 h35
    (2 * Real.pi * P.gs * a) (2 * Real.pi * P.gs * b)).2.2
  obtain ⟨N⟩ := nearPlaneData'_of_doubled P AH hR hF hδ
    (productMonopole_sub_eta hmono h24 h35 _ _) DB
  exact ⟨a, b, ha, hb, ⟨P, AH, _, DB.D, N, hR⟩, rfl, rfl, rfl⟩

end EinsteinSmallDiameter.Construction.PrequantumCert
