import EinsteinSmallDiameter.Approx.AtlasEndKernelAux3
import EinsteinSmallDiameter.Approx.AtlasEndAux2

/-!
# Core end kernel clause, auxiliary 5: the `W`-valued family map and the lift `Φ`

`aendW I c₀ B (q, v) = (aendN, ghZ north aendX aendΨ)`: the family `coreEndPsi` factors as `coreMap ∘ toCoreCover ∘ (id × endMap) ∘ aendW`.
On a valid piece `aendW` is smooth in `v`, lies in the punctured tube over the end with `R₁ < |z|²`, `R < g_s|z|²`, so
`aek_Phi_exists` gives the lift `Φ : ℝ⁷ → BulkCover` with `coreEndPsi q v = bulkMap (Φ v)`; on `‖v‖ ≤ c₀` over a parameter,
`aendW` is the raw chart `ghChartW`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models EndDefs

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- The `W`-valued map of the core end family. -/
noncomputable def aendW (I : ConstructionInput) (c₀ : ℝ) (B : CoreEndPiece I) (p : E8 × E7) : E3 × C2 :=
  (aendN I c₀ B p, ghZ B.north (aendX I c₀ B p) (aendΨ I c₀ B p))

theorem aendW_contDiff {I : ConstructionInput} {c₀ : ℝ} {B : CoreEndPiece I} (hB : CoreEndPieceOK I c₀ B) (q : E8) :
    ContDiff ℝ ∞ (fun v : E7 => aendW I c₀ B (q, v)) := by
  have hv : ContDiff ℝ ∞ (fun v : E7 => ((q, v) : E8 × E7)) := contDiff_const.prodMk contDiff_id
  have h1 : ContDiff ℝ ∞ (fun v : E7 => aendN I c₀ B (q, v)) := (aend_contDiff_N I c₀ B).comp hv
  have h2 : ContDiff ℝ ∞ (fun v : E7 => ghZ B.north (aendX I c₀ B (q, v)) (aendΨ I c₀ B (q, v))) := by
    rw [contDiff_iff_contDiffAt]
    intro v
    exact ghZ_contDiffAt_X1 B.north _ _ v ((aend_contDiff_X I c₀ B).comp hv).contDiffAt
      ((aend_contDiff_Ψ I c₀ B).comp hv).contDiffAt (aend_dirac hB (q, v))
  exact h1.prodMk h2

theorem aendW_sq {I : ConstructionInput} {c₀ : ℝ} {B : CoreEndPiece I} (hB : CoreEndPieceOK I c₀ B) (p : E8 × E7) :
    sqNorm (aendW I c₀ B p).2 = ‖aendX I c₀ B p‖ := aend_sqNorm hB p

theorem aendW_R1 {I : ConstructionInput} {c₀ : ℝ} {B : CoreEndPiece I} (hB : CoreEndPieceOK I c₀ B) (p : E8 × E7) :
    I.AH.R₁ < sqNorm (aendW I c₀ B p).2 := aend_R1 hB p

theorem aendW_R {I : ConstructionInput} {c₀ : ℝ} {B : CoreEndPiece I} (hB : CoreEndPieceOK I c₀ B) (p : E8 × E7) :
    I.P.R < I.P.gs * sqNorm (aendW I c₀ B p).2 := by
  have hB' := hB
  obtain ⟨-, -, -, -, -, -, -, hx, -⟩ := hB'
  have h := (hx _ (aend_X_mem hB p)).2.1
  rw [aendW_sq hB]
  have := I.P.R_pos
  linarith

theorem aendW_tube {I : ConstructionInput} {c₀ : ℝ} {B : CoreEndPiece I} (hB : CoreEndPieceOK I c₀ B) (p : E8 × E7) :
    aendW I c₀ B p ∈ tubeDom I.P := by
  have hrc : 0 < Scales.rc I.P := by unfold Scales.rc; exact div_pos I.P.LT_pos (by norm_num)
  have hB' := hB
  obtain ⟨-, -, -, -, -, -, hr, -, hreg⟩ := hB'
  have hR1 := I.AH.two_lt_R₁
  have h1 := aendW_R1 hB p
  refine ⟨by linarith, ?_⟩
  rw [aendW_sq hB]
  rcases hreg with h | h
  · linarith [h _ (aend_X_mem hB p)]
  · linarith [(h _ (aend_X_mem hB p)).2]

theorem aendP_eq_W (I : ConstructionInput) (c₀ : ℝ) (B : CoreEndPiece I) (p : E8 × E7) :
    aendP I c₀ B p = ((aendW I c₀ B p).1, I.AH.endMap (aendW I c₀ B p).2) := rfl

/-- The lift of the core end family into the bulk cover. -/
theorem aek_Phi_family {I : ConstructionInput} {c₀ : ℝ} {B : CoreEndPiece I} (hB : CoreEndPieceOK I c₀ B) (q : E8) :
    ∃ Φ : E7 → BulkCover I.D, ContMDiff 𝓘₇ 𝓘₇ ∞ Φ ∧
      (∀ v, (Φ v).1 = I.N.lift B.F (aendW I c₀ B (q, v))) ∧
      ∀ v, coreEndPsi I c₀ B q v = bulkMap I (Φ v) := by
  have hf := aendF_val hB
  obtain ⟨Φ, h1, h2, h3⟩ := aek_Phi_exists I B.F (fun v => aendF I c₀ B (q, v)) (fun v => aendW I c₀ B (q, v))
    (aendW_contDiff hB q) (fun v => by rw [hf]; rfl) (fun v => by rw [hf]; rfl) (fun v => aendW_tube hB (q, v))
    (fun v => aendW_R1 hB (q, v)) (fun v => aendW_R hB (q, v))
  exact ⟨Φ, h1, h2, fun v => h3 v⟩

/-- On `‖v‖ ≤ c₀` over a parameter of the piece, the `W`-valued map is the raw end chart `ghChartW`. -/
theorem aendW_eq_chart {I : ConstructionInput} {c₀ : ℝ} {B : CoreEndPiece I} (hB : CoreEndPieceOK I c₀ B) {q : E8}
    (hq : q ∈ coreEndKp I c₀ B) {v : E7} (hv : ‖v‖ ≤ c₀) :
    aendW I c₀ B (q, v) = ghChartW I.P (B.nc + q03 q) B.north (B.xc + q36 q) (q 6) (q 7) v := by
  obtain ⟨hc, hδn, hδx, hs1, hlt, hs12, -⟩ := hB
  obtain ⟨a, b, c, d, -⟩ := hq
  have e1 : sqBall c₀ v = v := acpt_sqBall_eq hc hv
  have e2 : sqBall B.δn (q03 q) = q03 q := acpt_sqBall_eq hδn a
  have e3 : sqBall B.δx (q36 q) = q36 q := acpt_sqBall_eq hδx b
  have e4 : sqIcc 0 (2 * Real.pi) (q 6) = q 6 := acpt_sqIcc_eq (by positivity) c
  have e5 : sqIcc B.s₁ B.s₂ (q 7) = q 7 := acpt_sqIcc_eq hlt d
  unfold aendW aendN aendX aendΨ aendS ghChartW ghF
  simp only [e1, e2, e3, e4, e5]

end Approx
end EinsteinSmallDiameter
