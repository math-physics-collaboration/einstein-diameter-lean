import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAux0
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAux1
import EinsteinSmallDiameter.Approx.AtlasEndRawAux17
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAux6

/-!
# AtlasModelsCoreReadingCrudeAuxW5a: `crC_endApp` from `crC_endRef` (as a hypothesis)

`crC_endApp'` is the lemma CA2 with the output of the lemma CR3a `crC_endRef` as an explicit hypothesis `hRef`
(so that this file does not import `…CrudeAux2`, which will import it). Template: `coreEnd_raw_late'` with `c₀ = 1/2`
(the ball `B(0, 2c₀)` is the unit ball) and `appRaw_generic`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace CrudeW5

open Construction Existence Nil Models Construction.AHEndModel Phi1RR2 Assembly

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-- Smallness of `|C| ε log(1/ε)` for late members, uniformly in the family. -/
theorem crW5_late (hI : FamilyScales Is) (C : ℝ) {thr : ℝ} (hthr : 0 < thr) :
    ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → |C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)| < thr := by
  have h1 := endRaw_xlog_tendsto C (abr_eps_tendsto hI)
  have h2 := (Metric.tendsto_nhds.1 h1) thr hthr
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 h2
  refine ⟨N₁, fun N hN => ?_⟩
  have := hN₁ N hN
  rwa [Real.dist_eq, sub_zero] at this

set_option maxHeartbeats 1000000 in
theorem crC_endApp' (hI : FamilyScales Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ)
    (hRef : ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ (I : ConstructionInput), I.AH = Yc.ah →
      ∀ (d : CoreCover I.P I.AH) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ se : ℝ), CrEndPt I north x₀ se →
        ContMDiff 𝓘₇ 𝓘₇ ∞ (crEnd I d n₀ north x₀ ψ₀ se) ∧
        (∀ v, I.P.gs * I.AH.r (crEnd I d n₀ north x₀ ψ₀ se v).1.2 ≤ 2 * Scales.rc I.P ∧
          se ≤ I.P.gs * I.AH.r (crEnd I d n₀ north x₀ ψ₀ se v).1.2) ∧
        RefPhi (phiProd I.P I.AH) (crEnd I d n₀ north x₀ ψ₀ se) se A₀) :
    ∃ (N₁ : ℕ) (B : ℝ), 0 < B ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (F : Fam) (d : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) (n₀ : E3) (north : Bool) (x₀ : E3)
        (ψ₀ se : ℝ), CrEndPt (Is (k + Sf.N₀)) north x₀ se →
        ContMDiff 𝓘₇ 𝓘₇ ∞ (fun v => Sf.coreMapD hI k F (crEnd (Is (k + Sf.N₀)) d n₀ north x₀ ψ₀ se v)) ∧
        ContDiffOn ℝ 3 (fun v => se⁻¹ ^ 3 • chartReading
          (fun v => Sf.coreMapD hI k F (crEnd (Is (k + Sf.N₀)) d n₀ north x₀ ψ₀ se v))
          (Sf.datum hI k).φ v) (ball 0 1) ∧
        (∀ j ≤ 3, ∀ v ∈ ball (0 : E7) 1, ‖iteratedFDeriv ℝ j (fun v => se⁻¹ ^ 3 • chartReading
          (fun v => Sf.coreMapD hI k F (crEnd (Is (k + Sf.N₀)) d n₀ north x₀ ψ₀ se v))
          (Sf.datum hI k).φ v) v‖ ≤ B) ∧
        (∀ v ∈ ball (0 : E7) 1, IsPositive (se⁻¹ ^ 3 • chartReading
          (fun v => Sf.coreMapD hI k F (crEnd (Is (k + Sf.N₀)) d n₀ north x₀ ψ₀ se v)) (Sf.datum hI k).φ v) ∧
          ∀ w : E7, B⁻¹ * ‖w‖ ^ 2 ≤ ‖frame (se⁻¹ ^ 3 • chartReading
            (fun v => Sf.coreMapD hI k F (crEnd (Is (k + Sf.N₀)) d n₀ north x₀ ψ₀ se v))
            (Sf.datum hI k).φ v) w‖ ^ 2) := by
  obtain ⟨A₀, hA₀, hRef⟩ := hRef
  obtain ⟨δ, hδ0, hg0⟩ := ShellBoundsDiamAux.exists_formInner_add_two_sided
  have hg : ∀ w η : Alt 3, IsPositive w → formNorm w η ≤ δ → IsPositive (w + η) ∧ ∀ v : E7,
      (1 / 2) * formInner w v v ≤ formInner (w + η) v v :=
    fun w η hw hη => ⟨(hg0 w η hw hη).1, fun v => ((hg0 w η hw hη).2 v).1⟩
  -- lateness
  set Mc : ℝ := |K A₀| + 1 with hMc
  have hMc0 : 0 < Mc := by positivity
  have hthr : 0 < min δ (1 / Mc) := lt_min hδ0 (by positivity)
  obtain ⟨N₁, hN₁⟩ := crW5_late hI C hthr
  refine ⟨N₁, 2 * A₀ + 1, by positivity, fun Sf hT k F d n₀ north x₀ ψ₀ se hEP => ?_⟩
  obtain ⟨hSC, hSK, -, hNN⟩ := hT
  have herr : |(Sf.S k).err| < min δ (1 / Mc) := by
    rw [Sf.err_eq k, hSC]; exact hN₁ _ (by omega)
  have hδ' : (Sf.S k).err ≤ δ := (le_abs_self _).trans (herr.le.trans (min_le_left _ _))
  have hlate : Sf.K A₀ * (Sf.S k).err * (2 * (1 / 2 : ℝ))⁻¹ ^ 3 ≤ 1 := by
    have h1 : |(Sf.S k).err| ≤ 1 / Mc := herr.le.trans (min_le_right _ _)
    have e : (2 * (1 / 2 : ℝ))⁻¹ ^ 3 = 1 := by norm_num
    rw [e, mul_one]
    have h2 : Sf.K A₀ * (Sf.S k).err ≤ |Sf.K A₀| * |(Sf.S k).err| := by
      have := le_abs_self (Sf.K A₀ * (Sf.S k).err)
      rwa [abs_mul] at this
    refine h2.trans ?_
    have hK : Sf.K A₀ = K A₀ := by rw [hSK]
    have h3 : |Sf.K A₀| ≤ Mc := by rw [hK, hMc]; linarith
    calc |Sf.K A₀| * |(Sf.S k).err| ≤ Mc * (1 / Mc) := by
          gcongr
      _ = 1 := by field_simp
  obtain ⟨hΦ, hreg0, hRefA⟩ := hRef (Is (k + Sf.N₀)) (hY _) d n₀ north x₀ ψ₀ se hEP
  have hse0 : 0 < se := hEP.1
  set Φ := crEnd (Is (k + Sf.N₀)) d n₀ north x₀ ψ₀ se with hΦdef
  have e1 : (2 * (1 / 2 : ℝ)) = 1 := by norm_num
  have hreg : ∀ p ∈ ball (0 : E7) (2 * (1 / 2 : ℝ)),
      (IK Sf k).P.gs * (IK Sf k).AH.r (Φ p).1.2 ≤ 2 * Scales.rc (IK Sf k).P ∧
      2 * (1 / 2 : ℝ) * se ≤ max (IK Sf k).P.gs ((IK Sf k).P.gs * (IK Sf k).AH.r (Φ p).1.2) := by
    intro p _
    refine ⟨(hreg0 p).1, ?_⟩
    rw [e1, one_mul]
    exact (hreg0 p).2.trans (le_max_right _ _)
  obtain ⟨hC1, hH1, hP1⟩ := hRefA
  have hC : ContDiffOn ℝ 3 (fun p => se⁻¹ ^ 3 • chartReading Φ (phiProd (IK Sf k).P (IK Sf k).AH) p)
      (ball 0 (2 * (1 / 2 : ℝ))) := by rw [e1]; exact hC1
  have hH : holderENormOn 3 0 (ball 0 (2 * (1 / 2 : ℝ))) (fun p => se⁻¹ ^ 3 •
      chartReading Φ (phiProd (IK Sf k).P (IK Sf k).AH) p) ≤ ENNReal.ofReal A₀ := by rw [e1]; exact hH1
  have hM : ∀ p ∈ ball (0 : E7) (2 * (1 / 2 : ℝ)), ∀ v : E7, A₀⁻¹ * ‖v‖ ^ 2 ≤
      ‖frame (se⁻¹ ^ 3 • chartReading Φ (phiProd (IK Sf k).P (IK Sf k).AH) p) v‖ ^ 2 := by
    intro p hp; rw [e1] at hp; exact (hP1 p hp).2
  have hP : ∀ p ∈ ball (0 : E7) (2 * (1 / 2 : ℝ)),
      IsPositive (se⁻¹ ^ 3 • chartReading Φ (phiProd (IK Sf k).P (IK Sf k).AH) p) := by
    intro p hp; rw [e1] at hp; exact (hP1 p hp).1
  obtain ⟨hcd, hhd, hpm, -⟩ := appRaw_generic Sf k (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hA₀ hse0 hg hδ'
    hlate F Φ hΦ hreg hC hH hM hP
    (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap (IK Sf k) F) (Sf.S k).φ) rfl
  rw [e1] at hcd hhd hpm
  have hf0 : ContMDiff 𝓘₇ 𝓘₇ ∞ (Sf.coreMapD hI k F) := coreMap_smooth _ F
  have hread_app : ∀ p, se⁻¹ ^ 3 • chartReading (fun w => Sf.coreMapD hI k F (Φ w))
      (Sf.datum hI k).φ p = se⁻¹ ^ 3 • chartReading Φ
        (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap (IK Sf k) F) (Sf.S k).φ) p := by
    intro p
    have := apa_reading_comp (Sf.datum hI k).toSevenManifold (Sf.coreMapD hI k F) hf0 Φ hΦ (Sf.datum hI k).φ p
    exact congrArg (fun z => se⁻¹ ^ 3 • z) this
  have e : (fun p => se⁻¹ ^ 3 • chartReading (fun w => Sf.coreMapD hI k F (Φ w)) (Sf.datum hI k).φ p) =
      fun p => se⁻¹ ^ 3 • chartReading Φ
        (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap (IK Sf k) F) (Sf.S k).φ) p := funext hread_app
  refine ⟨hf0.comp hΦ, ?_, ?_, ?_⟩
  · rw [e]; exact hcd
  · intro j hj v hv
    rw [e]
    have := AtlasCpt16.jets_of_holder (by positivity) hhd j hj v hv
    linarith
  · intro v hv
    rw [hread_app v]
    obtain ⟨hpos, hmet⟩ := hpm v hv
    refine ⟨hpos, fun w => le_trans ?_ (hmet w)⟩
    gcongr
    linarith

end CrudeW5
end Approx
end EinsteinSmallDiameter
