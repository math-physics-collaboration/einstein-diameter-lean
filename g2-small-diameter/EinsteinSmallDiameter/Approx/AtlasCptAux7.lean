import EinsteinSmallDiameter.Approx.AtlasCptAux6
import EinsteinSmallDiameter.Approx.Phi1RefReadingAux12

/-!
# Core compact pieces: the readings of `W` in a general chart are smooth, hence `C³`-bounded on compact balls
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Phi1RR2

local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- The reading of the triple `Wᵢ` in an arbitrary chart `f : E4 → Y` (the definition of `cptWRead`, for general `f`). -/
noncomputable def cptWReadG (AH : AtiyahHitchinData) (f : E4 → AH.Y) (i : Fin 3) (z : E4) : Fin 4 → Fin 4 → ℝ :=
  fun a b ↦ (AH.W i).val (f z) ![mfderiv 𝓘₄ 𝓘₄ f z (basisE4 a), mfderiv 𝓘₄ 𝓘₄ f z (basisE4 b)]

theorem cptWRead_eq_G (I : ConstructionInput) (B : CoreCptPiece I) (i : Fin 3) :
    cptWRead I B i = cptWReadG I.AH (cptChartY I B) i := rfl

/-- The pull-back `f^* om` as a function `E4 → Alt k`. -/
noncomputable def acptPb (AH : AtiyahHitchinData) (f : E4 → AH.Y) {k : ℕ} (om : TauCeti.RoughForm 𝓘₄ AH.Y ℝ k)
    (z : E4) : E4 [⋀^Fin k]→L[ℝ] ℝ :=
  TauCeti.mpullback 𝓘₄ 𝓘₄ f om z

/-- The pull-back of a smooth form of `Y` by a chart smooth on an open set is smooth there. -/
theorem acpt_pullback_contDiffOn (AH : AtiyahHitchinData) (f : E4 → AH.Y) {U : Set E4} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘₄ 𝓘₄ ∞ f U) {k : ℕ} {om : TauCeti.RoughForm 𝓘₄ AH.Y ℝ k}
    (hom : TauCeti.IsSmoothForm 𝓘₄ ∞ om) :
    ContDiffOn ℝ ∞ (acptPb AH f om) U := by
  intro b hb
  have hf' : ContMDiffAt 𝓘₄ 𝓘₄ ∞ f b := hf.contMDiffAt (hU.mem_nhds hb)
  have hω := (TauCeti.isSmoothForm_def (I := 𝓘₄) (n := ∞) om).mp hom (f b)
  have h := ContMDiffAt.mpullback_form (I := 𝓘₄) (I' := 𝓘₄) (m := ∞) (n := ∞) (f := f)
    (x := b) hω hf' (by simp)
  have h2 := TauCeti.RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace
    (φ := TauCeti.mpullback 𝓘₄ 𝓘₄ f om) (s := Set.univ) (x := b) h.contMDiffWithinAt
  exact (h2.contDiffAt Filter.univ_mem).contDiffWithinAt

theorem acpt_wread_contDiffOn (AH : AtiyahHitchinData) (f : E4 → AH.Y) {U : Set E4} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘₄ 𝓘₄ ∞ f U) (i : Fin 3) :
    ContDiffOn ℝ ∞ (cptWReadG AH f i) U := by
  have hω := acpt_pullback_contDiffOn AH f hU hf (AH.W i).isSmoothForm
  have hev : ∀ v : Fin 2 → E4, ContDiffOn ℝ ∞
      (fun z ↦ (acptPb AH f (AH.W i).val z) v) U := fun v => by
    have : ContDiff ℝ ∞ (fun T : E4 [⋀^Fin 2]→L[ℝ] ℝ => T v) :=
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E4) ℝ v).comp
        (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ)).contDiff
    exact this.comp_contDiffOn hω
  refine contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => ?_
  refine (hev ![basisE4 a, basisE4 b]).congr fun z _ => ?_
  show (AH.W i).val (f z) ![mfderiv 𝓘₄ 𝓘₄ f z (basisE4 a), mfderiv 𝓘₄ 𝓘₄ f z (basisE4 b)] =
    (TauCeti.mpullback 𝓘₄ 𝓘₄ f (AH.W i).val z) (show Fin 2 → TangentSpace 𝓘₄ z from ![basisE4 a, basisE4 b])
  rw [TauCeti.mpullback_apply]
  congr 1
  funext j
  fin_cases j <;> rfl

/-- `C³` bound of the readings of `W` on a compact ball inside the open set where the chart is smooth. -/
theorem acpt_wread_bound (AH : AtiyahHitchinData) (f : E4 → AH.Y) {U : Set E4} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘₄ 𝓘₄ ∞ f U) {ρ : ℝ} (hρ : closedBall (0 : E4) ρ ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : Fin 3, ∀ z ∈ closedBall (0 : E4) ρ, ∀ j ≤ 3,
      ‖iteratedFDeriv ℝ j (cptWReadG AH f i) z‖ ≤ C := by
  have h3 : ((3 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.2 (by exact_mod_cast le_top)
  have hb : ∀ i : Fin 3, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ closedBall (0 : E4) ρ, ∀ j ≤ 3,
      ‖iteratedFDeriv ℝ j (cptWReadG AH f i) z‖ ≤ C := fun i =>
    ShellReduceAux.exists_jet_bound (n := 3) hU ((acpt_wread_contDiffOn AH f hU hf i).of_le h3)
      (isCompact_closedBall _ _) hρ
  choose C hC0 hC using hb
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC0 i, fun i z hz j hj => ?_⟩
  exact (hC i z hz j hj).trans (Finset.single_le_sum (f := C) (fun l _ => hC0 l) (Finset.mem_univ i))

end Approx
end EinsteinSmallDiameter
