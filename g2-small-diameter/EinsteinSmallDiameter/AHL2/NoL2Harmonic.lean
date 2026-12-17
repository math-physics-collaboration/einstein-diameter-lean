import EinsteinSmallDiameter.AHL2.InvarianceLeaves

/-!
# AH5 from the other clauses: there is no non-zero `L²` harmonic two-form on `Y`

This file assembles the named lemmas of `GroupLeaves`, `AlgebraLeaves`, `GeomLeaves`, `CutoffLeaves`,
`AnalysisLeaves`, `InvarianceLeaves`.

Route (Steps 1–4, with Step 1 done infinitesimally):
1. `L_{ξ_j} β = 0` for the three generators (`AnalysisLeaves.lie_eq_zero`: a cut-off `L²` argument for the
   coclosed exact form `L_{ξ_j} β = d ι_{ξ_j} β`), hence `β` is invariant under the rotations about the axes
   (`AnalysisLeaves.flow_invariant`);
2. invariance of `param^* β` under the explicit lifts `Ls j s` and under `Q₈` (`InvarianceLeaves.Pform_Ls`,
   `Pform_Q8`);
3. the stabiliser `D₂` kills `param^* β` at the slice points (`Pform_slice`), the lifts move the slice to
   every point (`Pform_zero`), so `β = 0` on `{r > π}` (`beta_eq_zero_principal`);
4. density of `{r > π}` (`eq_of_principal`, as `AHClassical.TransferE13Aux1.eq_of_principal'`).
-/

open scoped ContDiff Manifold
open Bundle

namespace EinsteinSmallDiameter.AHL2

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel

local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- Two smooth forms on `Y` that agree at every principal point are equal (`principal_dense`; the proof of
`AHClassical.TransferE13Aux1.eq_of_principal'`, for `G`). -/
theorem eq_of_principal (G : AtiyahHitchinGeometry) {k : ℕ} (α β : TauCeti.RoughForm 𝓘₄ G.Y ℝ k)
    (hα : TauCeti.IsSmoothForm 𝓘₄ ∞ α) (hβ : TauCeti.IsSmoothForm 𝓘₄ ∞ β)
    (h : ∀ y, Real.pi < G.r y → α y = β y) : α = β := by
  have := TauCeti.SmoothBundleForm.eq_of_forall_mem_dense (I := 𝓘₄) (V := Bundle.Trivial G.Y ℝ)
    G.principal_dense (φ := ⟨α, hα.mem_smoothBundleForms⟩) (ψ := ⟨β, hβ.mem_smoothBundleForms⟩)
    (fun y hy ↦ h y hy)
  exact congrArg Subtype.val this

/-- **AH5.** On the Atiyah–Hitchin manifold, a smooth two-form that is closed, coclosed and
square-integrable is zero. The statement is verbatim the field `noL2Harmonic` of
`AHClassical.AtiyahHitchinClassical` (with the Borel σ-algebra of `AHL2/Defs.lean`). -/
theorem noL2Harmonic (G : AtiyahHitchinGeometry) :
    ∀ β : TauCeti.SmoothForm 𝓘(ℝ, E4) G.Y ℝ 2,
      TauCeti.mextDerivₗ 𝓘(ℝ, E4) 2 β = 0 →
      TauCeti.SmoothForm.codifferential G.orientation (show 1 + 1 + 2 = 4 by norm_num) β = 0 →
      (letI : IsContinuousRiemannianBundle E4 (fun y : G.Y ↦ TangentSpace 𝓘(ℝ, E4) y) :=
        IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E4)) (n := ∞);
        MeasureTheory.Integrable
          (fun y ↦ TauCeti.alternatingFormInner (TangentSpace 𝓘(ℝ, E4) y) 2 (β.val y) (β.val y))
          (TauCeti.riemannianVolume 𝓘(ℝ, E4) G.Y)) →
      β = 0 := by
  intro β hd hδ hL2
  -- Step 1: `L_{ξ_j} β = 0` and invariance under the rotations about the axes.
  have hpb := AnalysisLeaves.hasDerivAt_pullback_flow G
  have hvol := AnalysisLeaves.flow_vol_eventually G hpb
  have hstar := AnalysisLeaves.lie_hodgeStar G hpb hvol
  have hcod := AnalysisLeaves.codiff_lieForm G hstar
  have hen := AnalysisLeaves.energy_bound G hcod (AnalysisLeaves.lieForm_eq_d_interior G)
    (AnalysisLeaves.green_cutoff G)
  have hlie : ∀ j, TauCeti.mlieDerivForm (gen G j) β.val = 0 := fun j ↦
    AnalysisLeaves.lie_eq_zero G (AnalysisLeaves.l2_tail G) hen
      (AnalysisLeaves.eq_zero_of_cutoff_energy G) j β hd hδ hL2
  have hinv : ∀ (j : Fin 3) (s : ℝ), TauCeti.mpullback 𝓘₄ 𝓘₄ (flow G j s) β.val = β.val :=
    fun j s ↦ AnalysisLeaves.flow_invariant G hpb j β (hlie j) s
  -- Steps 2–3: the pulled-back form vanishes on `{|z|² > π}`, so `β` vanishes on `{r > π}`.
  have hLs := InvarianceLeaves.Pform_Ls G β hinv
  have hQ8 := fun {z : C2} (hz : Real.pi < sqNorm z) ↦ InvarianceLeaves.Pform_Q8 G β hz
  have hslice : ∀ {t : ℝ}, Real.pi < t → Pform G β (zSlice t) = 0 :=
    fun ht ↦ InvarianceLeaves.Pform_slice G β hLs hQ8 ht
  have hprin : ∀ {y : G.Y}, Real.pi < G.r y → β.val y = 0 := fun hy ↦
    InvarianceLeaves.beta_eq_zero_principal G β
      (fun z hz ↦ InvarianceLeaves.Pform_zero G β hLs hslice hz) hy
  -- Step 4: density.
  apply Subtype.ext
  refine eq_of_principal G β.val (0 : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2).val β.isSmoothForm
    (TauCeti.SmoothForm.isSmoothForm 0) (fun y hy ↦ ?_)
  rw [hprin hy]
  rfl

end EinsteinSmallDiameter.AHL2
