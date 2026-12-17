import EinsteinSmallDiameter.AHBuild.Metric
import EinsteinSmallDiameter.AHBuild.SpaceS2Aux2
import EinsteinSmallDiameter.AHBuild.FieldsP1Aux1
import EinsteinSmallDiameter.AHBuild.FieldsP4Aux1
import EinsteinSmallDiameter.AHBuild.FieldsP7Aux1
import EinsteinSmallDiameter.AHBuild.FieldsP8Aux1
import EinsteinSmallDiameter.AHBuild.FieldsF9Aux1

/-!
# The principal parametrization on `E4` (facts used by `Space.lean`)

The six `E4`-level facts on `paramE4` used in the proofs of the lemmas S1
(`SpaceS1Aux1.connectedSpace_AHY`) and S2 (`SpaceS2Aux3.completeSpace_AHY`), proved from the lemmas
P1/P2, P4, P7, P8 and F9. This file does not import `AHBuild.Space` (directly or not): the topology
of `AHY` used here is the subtype topology of `↥Yset`.
-/

open scoped ContDiff Topology
open Filter EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Construction.AHEndModel
  EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.AHBuild.SpaceS2Aux2

namespace EinsteinSmallDiameter.AHBuild.PrincipalE4

/-- `paramE4` is continuous on `{|z|² > π}` (from `C^∞`, P1 on `E4`). -/
theorem hcont : ContinuousOn paramE4 {z | Real.pi < sqNorm z} := fun _ hz =>
  (FieldsP8Aux1.contDiffAt_paramE4 hz).continuousAt.continuousWithinAt

/-- `paramE4` is differentiable on `{|z|² > π}`. -/
theorem hdiff : ∀ z, Real.pi < sqNorm z → DifferentiableAt ℝ paramE4 z := fun _ hz =>
  (FieldsP8Aux1.contDiffAt_paramE4 hz).differentiableAt (by simp)

/-- The differential of `paramE4` is surjective on `{|z|² > π}` (injective, P2, between spaces of
dimension 4). -/
theorem hD : ∀ z, Real.pi < sqNorm z → Function.Surjective (fderiv ℝ paramE4 z) := fun _ hz =>
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank FieldsP1Aux1.finrank_C2_E4
    (f := (fderiv ℝ paramE4 _ : C2 →ₗ[ℝ] E4))).mp (FieldsP1Aux1.fderiv_paramE4_injective hz)

/-- `paramE4` pulls `gField` back to `gT` (P8 on `E4`, with `k = kOf |z|²`). -/
theorem hmet : ∀ z, Real.pi < sqNorm z → ∀ w,
    gField (paramE4 z) (fderiv ℝ paramE4 z w) (fderiv ℝ paramE4 z w) = gT z w w := by
  intro z hz w
  obtain ⟨hk0, hk1, hK⟩ := ellBridge_kOf_spec hz
  rw [FieldsP8Aux1.gField_paramE4_eq (kOf (sqNorm z)) hk0 hk1 z hK.symm w w]
  unfold gT Eof qOf
  rfl

/-- `paramE4` covers the principal part `{r > π}` of `Yset` (P4 on `E4`). -/
theorem hsurj : ∀ y ∈ Yset, Real.pi < rE4 y → ∃ z, Real.pi < sqNorm z ∧ paramE4 z = y :=
  fun _ hy hr => FieldsP4Aux1.paramE4_surj hy hr

/-- The principal part is dense (P7 on `E4`). -/
theorem hdense : Dense {y : AHY | Real.pi < rE4 (toE4 y)} :=
  FieldsP7Aux1.principal_dense_of (fun y => rE4 (toE4 y)) (fun _ => rfl)

/-- `r` is proper (F9 on `E4`; the topology of `AHY` is the subtype topology). -/
theorem hprop : Tendsto (fun y : AHY => rE4 (toE4 y)) (cocompact AHY) atTop := by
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
  show R ≤ rE4 (toE4 y)
  by_contra hcon
  have hle : rE4 (toE4 y) ≤ R := (not_le.mp hcon).le
  exact hy (hmem (toE4 y) (show ↥Yset from y).2 hle)

end EinsteinSmallDiameter.AHBuild.PrincipalE4
