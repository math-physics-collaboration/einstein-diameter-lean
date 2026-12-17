import EinsteinSmallDiameter.G2Export.Correction
import EinsteinSmallDiameter.AHL2.Final

/-!
# L8: the chain of final theorems, with the G₂-structure kept

Each theorem is a copy of the `Target` version with
`TargetG2` as conclusion; only the first link changes (`exists_closedNearlyParallelG2_of_correction`
in place of `Assembly.exists_closedEinstein_of_correction`).

| here | copy of |
|---|---|
| `targetG2_of_parts` | `Assembly.target_of_parts` (`Assembly/Reduction.lean`) |
| `targetG2_of_inputs` | `Approx.target_of_inputs` (`Approx/Top.lean`) |
| `targetG2_of_namedHypotheses` | `Approx.target_of_namedHypotheses` (`Approx/Final.lean`) |
| `targetG2_of_classical` | `AHClassical.target_of_classical` (`AHClassical/Final.lean`) |
| `targetG2_of_geometry` | `AHL2.target_of_geometry` (`AHL2/Final.lean`) |
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter

namespace EinsteinSmallDiameter
namespace G2Export

open Existence Assembly

/-- **Node A9 with the G₂-structure.** The outputs of the three parts imply `TargetG2`. -/
theorem targetG2_of_parts (A : ApproxFamily) (E : ExistenceOutput A) : TargetG2 := by
  intro ε hε
  obtain ⟨δ, hδ, hcomp⟩ := exists_formInner_add_le
  obtain ⟨C, hC⟩ := A.diam
  have h1 : ∀ᶠ N in atTop, E.e N ≤ δ := E.e_tendsto.eventually (Iic_mem_nhds hδ)
  have h2 : ∀ᶠ N in atTop, |(A.D N).τ₀| * (A.D N).Lb * (|C| + 1) < ε := by
    have h := A.τ₀_Lb.mul_const (|C| + 1)
    rw [zero_mul] at h
    exact h.eventually (Iio_mem_nhds hε)
  obtain ⟨N, hN1, hN2, hcorr⟩ := (h1.and (h2.and E.correction)).exists
  obtain ⟨X, hX⟩ := exists_closedNearlyParallelG2_of_correction (A.D N) hcomp hN1 hcorr (hC N)
  refine ⟨X, hX.trans_lt (lt_of_le_of_lt ?_ hN2)⟩
  have hτL : 0 ≤ |(A.D N).τ₀| * (A.D N).Lb :=
    mul_nonneg (abs_nonneg _) (G2Datum.Lb_pos _).le
  have hC0 : 0 ≤ |C| := abs_nonneg C
  nlinarith

open Construction Approx in
/-- `TargetG2` from L3's construction inputs and L2's theorem (copy of `Approx.target_of_inputs`). -/
theorem targetG2_of_inputs {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) : TargetG2 := by
  obtain ⟨C, K, Kt, Cp, hSf⟩ := exists_solFamilyT_ge hI hF (fun N ↦ (hY N).trans (hY 0).symm)
  obtain ⟨N₁, hN₁⟩ := exists_bulkTail hI hF Yc hY C K Kt Cp
  obtain ⟨Sf, hC, hK, hN, hT, hT4⟩ := hSf N₁
  obtain ⟨H⟩ := fam_L2Hyps3 hI hF Yc hY Sf hT (hN₁ Sf hC hK hT4 hN)
  obtain ⟨e, he, hcorr⟩ := l2Theorem _ _ _ H
  exact targetG2_of_parts (approxFamily hI hF Sf Yc hY) ⟨e, he, hcorr⟩

open Construction Approx in
/-- `TargetG2` from the Atiyah–Hitchin package (copy of `Approx.target_of_namedHypotheses`). -/
theorem targetG2_of_namedHypotheses (AH : AtiyahHitchinData) : TargetG2 := by
  obtain ⟨Is, hI, hF, hAH⟩ := exists_family AH
  exact targetG2_of_inputs hI hF (AHEndFacts.coreYOfEnd AH) hAH

/-- `TargetG2` from the classical package (copy of `AHClassical.target_of_classical`). -/
theorem targetG2_of_classical (Q : AHClassical.AtiyahHitchinClassical) : TargetG2 :=
  targetG2_of_namedHypotheses Q.toData

/-- `TargetG2` from the geometry package (copy of `AHL2.target_of_geometry`). -/
theorem targetG2_of_geometry (G : AHL2.AtiyahHitchinGeometry) : TargetG2 :=
  targetG2_of_classical G.toClassical

end G2Export
end EinsteinSmallDiameter
