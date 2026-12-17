import EinsteinSmallDiameter.Approx.ShellBoundsLeavesDefs
import EinsteinSmallDiameter.Approx.Phi1RefReading
import EinsteinSmallDiameter.Approx.PointRefCharts

/-!
# Aux0 of `ShellBoundsLeavesTube`: geometry of the end reference chart, co-restriction to an open set
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- A chart `Ψ`, smooth on the unit ball with image in an open set `U₀`, co-restricts to a chart into `U₀`
(smooth on the ball, agreeing with `Ψ` there). -/
theorem sbluA_codRestrict {Z : Type} [TopologicalSpace Z] [ChartedSpace E7 Z] [IsManifold 𝓘₇ ∞ Z]
    (U₀ : TopologicalSpace.Opens Z) (Ψ : E7 → Z) (hΨ : ContMDiffOn 𝓘₇ 𝓘₇ ∞ Ψ (ball 0 1))
    (hmem : ∀ v ∈ ball (0 : E7) 1, Ψ v ∈ U₀) (q0 : U₀) :
    ∃ Ψc : E7 → U₀, ContMDiffOn 𝓘₇ 𝓘₇ ∞ Ψc (ball 0 1) ∧ ∀ v ∈ ball (0 : E7) 1, (Ψc v : Z) = Ψ v := by
  classical
  refine ⟨fun v ↦ if h : Ψ v ∈ U₀ then ⟨Ψ v, h⟩ else q0, ?_, fun v hv ↦ by simp [dif_pos (hmem v hv)]⟩
  set Ψc : E7 → U₀ := fun v ↦ if h : Ψ v ∈ U₀ then ⟨Ψ v, h⟩ else q0 with hΨc
  have hΨc' : ∀ v ∈ ball (0 : E7) 1, (Ψc v : Z) = Ψ v := fun v hv ↦ by simp [hΨc, dif_pos (hmem v hv)]
  intro v hv
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hi := TauCeti.isLocalDiffeomorph_subtype_val (I := 𝓘₇) (n := ∞) (U := U₀) (Ψc v)
  have hΨv : ContMDiffAt 𝓘₇ 𝓘₇ ∞ Ψ v := hΨ.contMDiffAt (isOpen_ball.mem_nhds hv)
  have hL : ContMDiffAt 𝓘₇ 𝓘₇ ∞ hi.localInverse (Ψ v) := by
    have := hi.contMDiffAt_localInverse
    rwa [hΨc' v hv] at this
  have hcomp : ContMDiffAt 𝓘₇ 𝓘₇ ∞ (hi.localInverse ∘ Ψ) v := hL.comp v hΨv
  refine hcomp.congr_of_eventuallyEq ?_
  have hev := hi.localInverse_eventuallyEq_right
  have hcont : Filter.Tendsto Ψ (nhds v) (nhds ((Ψc v : Z))) := by
    rw [hΨc' v hv]; exact hΨv.continuousAt
  filter_upwards [hcont.eventually hev, isOpen_ball.mem_nhds hv] with x hx hxb
  apply Subtype.ext
  have h1 : ((hi.localInverse (Ψ x) : U₀) : Z) = Ψ x := hx
  show (Ψc x : Z) = ((hi.localInverse (Ψ x) : U₀) : Z)
  rw [h1, hΨc' x hxb]

/-- Radius in the end reference chart: for a centre `q` with `2R₁ < r_Y(q)`, `0 < s ≤ g_s r_Y(q)`, the points of the unit ball
have `r_Y ∈ [7r_Y(q)/8, 9r_Y(q)/8]` (and `R₁ < r_Y`). -/
theorem sbluA_radius (P : Params) (AH : AtiyahHitchinData) (q : E3 × AH.Y) {s : ℝ} (hs : 0 < s)
    (h : 2 * AH.R₁ < AH.r q.2) (hsle : s ≤ P.gs * AH.r q.2) :
    ∀ v ∈ ball (0 : E7) 1, AH.R₁ < AH.r (refChart' P AH q s v).2 ∧
      7 / 8 * AH.r q.2 ≤ AH.r (refChart' P AH q s v).2 ∧ AH.r (refChart' P AH q s v).2 ≤ 9 / 8 * AH.r q.2 := by
  intro v hv
  have hg1 : P.gs ≤ P.gs * AH.r q.2 := by
    have := AH.two_lt_R₁
    nlinarith [P.gs_pos]
  obtain ⟨nb, x₀, ψ₀, hz, hG, hx, -⟩ := refChart'_endU P AH q hs h
    (hsle.trans (le_max_right _ _)) (le_refl (P.gs * AH.r q.2))
  have hG' : GHPt P AH nb x₀ s (P.gs * ‖x₀‖) := by
    obtain ⟨a, b, c, d, e⟩ := hG
    exact ⟨a, b, c, le_rfl, e⟩
  obtain ⟨h1, h2⟩ := u1_gh_ball P AH nb x₀ ψ₀ s _ hG' v hv
  have h3 := u1_end_R1 P AH nb x₀ ψ₀ s _ hG' v hv
  have e : (refChart' P AH q s v).2 = AH.endMap (ghF P nb x₀ ψ₀ s (wProj v)) := by
    rw [hz]; rfl
  rw [e, AH.r_endMap _ h3, ← hx]
  exact ⟨h3, h1, h2⟩

/-- `IsLocalDiffeomorphAt` is stable under eventual equality. -/
theorem sbluA_ild_congr {M N : Type} [TopologicalSpace M] [ChartedSpace E7 M] [TopologicalSpace N] [ChartedSpace E7 N]
    {f g : M → N} {x : M} (hf : IsLocalDiffeomorphAt 𝓘₇ 𝓘₇ ∞ f x) (h : g =ᶠ[nhds x] f) :
    IsLocalDiffeomorphAt 𝓘₇ 𝓘₇ ∞ g x := by
  obtain ⟨Φ, hx, hΦ⟩ := hf
  obtain ⟨t, hts, hto, hxt⟩ := mem_nhds_iff.1 h
  refine ⟨Φ.restrOpen t hto, ?_, fun y hy ↦ ?_⟩
  · rw [PartialDiffeomorph.restrOpen_source]; exact ⟨hx, hxt⟩
  · rw [PartialDiffeomorph.restrOpen_source] at hy
    rw [PartialDiffeomorph.coe_restrOpen]
    exact (hts hy.2 : g y = f y).trans (hΦ hy.1)

/-- `chartReading` only depends on the germ of the chart. -/
theorem sbluA_reading_congr {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] {k : ℕ}
    {Φ Ψ : E7 → M} {y : E7} (h : Φ =ᶠ[nhds y] Ψ) (u : TauCeti.RoughForm 𝓘₇ M ℝ k) :
    chartReading Φ u y = chartReading Ψ u y := by
  unfold chartReading
  rw [h.mfderiv_eq, h.self_of_nhds]
  rfl

/-- Reading through `val ∘ Φ` of an extended form equals the reading through `Φ` of its restriction (at a point of
differentiability). -/
theorem sbluA_reading_val {Z : Type} [TopologicalSpace Z] [ChartedSpace E7 Z] [IsManifold 𝓘₇ ∞ Z]
    (U₀ : TopologicalSpace.Opens Z) {k : ℕ} (φh : TauCeti.RoughForm 𝓘₇ Z ℝ k) (Φ : E7 → U₀) (y : E7)
    (hΦ : MDifferentiableAt 𝓘₇ 𝓘₇ Φ y) :
    chartReading (Subtype.val ∘ Φ) φh y = chartReading Φ (fun q : U₀ ↦ φh q.1) y := by
  unfold chartReading
  have h1 : MDifferentiableAt 𝓘₇ 𝓘₇ (Subtype.val : U₀ → Z) (Φ y) :=
    (contMDiff_subtypeVal (I := 𝓘₇) (n := ∞) (U := U₀)).mdifferentiableAt (by simp)
  have h3 : mfderiv 𝓘₇ 𝓘₇ (Subtype.val ∘ Φ) y = mfderiv 𝓘₇ 𝓘₇ Φ y := by
    rw [mfderiv_comp y h1 hΦ]
    ext v
    exact TauCeti.Manifold.mfderiv_subtype_val_apply (I := 𝓘₇) (Φ y) _
  rw [h3]
  rfl

end Approx
end EinsteinSmallDiameter
