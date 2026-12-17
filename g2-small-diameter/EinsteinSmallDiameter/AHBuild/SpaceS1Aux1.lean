import EinsteinSmallDiameter.AHBuild.SpaceS2Aux2
import EinsteinSmallDiameter.AHClassical.TransferE3Aux1

/-!
# Lemma S1: `AHY` is connected

The image of the connected set `{z ∈ ℂ² : |z|² > π}` under the continuous map `paramE4` (into `Yset`)
contains the principal set `{r > π}` (surjectivity), which is dense; the closure of a connected set is
connected. The facts on `paramE4` (continuity, surjectivity) and the density are hypotheses stated on
`E4` (they are lemmas of `Fields.lean`, which comes after `Space.lean`).
-/

open scoped Topology
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Construction.AHEndModel
  EinsteinSmallDiameter.AHBuild.SpaceS2Aux2

namespace EinsteinSmallDiameter.AHBuild.SpaceS1Aux1

/-- The principal set of `ℂ²`, as a type. -/
abbrev Uz : Set C2 := {z | Real.pi < sqNorm z}

/-- `paramE4` as a map from the principal set of `ℂ²` to `AHY`. -/
noncomputable def paramU (z : Uz) : AHY := show ↥Yset from ⟨paramE4 z.1, paramE4_mem' z.2⟩

theorem paramU_continuous (hcont : ContinuousOn paramE4 Uz) : Continuous paramU := by
  have h : Continuous (fun z : Uz => (⟨paramE4 z.1, paramE4_mem' z.2⟩ : ↥Yset)) :=
    (hcont.domRestrict).subtype_mk _
  exact h

/-- **Lemma S1 (from the E4-level facts).** -/
theorem connectedSpace_AHY (hcont : ContinuousOn paramE4 {z | Real.pi < sqNorm z})
    (hsurj : ∀ y ∈ Yset, Real.pi < rE4 y → ∃ z, Real.pi < sqNorm z ∧ paramE4 z = y)
    (hdense : Dense {y : AHY | Real.pi < rE4 (toE4 y)}) : ConnectedSpace AHY := by
  have hU : IsPreconnected Uz := EinsteinSmallDiameter.AHClassical.TransferE3Aux1.U_isPreconnected
  have z0 : Uz := ⟨((2 : ℂ), (0 : ℂ)), by
    show Real.pi < Complex.normSq 2 + Complex.normSq 0
    rw [Complex.normSq_zero, add_zero, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.normSq_ofReal]
    linarith [Real.pi_lt_d2]⟩
  have : ConnectedSpace Uz := Subtype.connectedSpace ⟨⟨z0.1, z0.2⟩, hU⟩
  have : Nonempty AHY := ⟨paramU z0⟩
  have hR : IsConnected (Set.range paramU) := isConnected_range (paramU_continuous hcont)
  have hsub : {y : AHY | Real.pi < rE4 (toE4 y)} ⊆ Set.range paramU := by
    intro y hy
    obtain ⟨z, hz, hzy⟩ := hsurj (toE4 y) (show ↥Yset from y).2 hy
    refine ⟨⟨z, hz⟩, ?_⟩
    apply Subtype.ext
    exact hzy
  have hcl : closure (Set.range paramU) = Set.univ := (hdense.mono hsub).closure_eq
  have hc := hR.closure
  rw [hcl] at hc
  exact connectedSpace_iff_univ.2 hc

end EinsteinSmallDiameter.AHBuild.SpaceS1Aux1
