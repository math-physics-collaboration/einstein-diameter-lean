import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN4Alg
import EinsteinSmallDiameter.Approx.Phi1RefReading

/-!
# `arrN_GE`: the two readings as `W`-readings

* `n4_read_prod`: `s⁻³ chartReading Φ φ_prod = ghReadW (endCorePull φ_prodX)` on the unit ball, for every `Φ` into the core
  cover that equals the unwrapped end chart there (germ argument of `CrudeW4.crw4_read`, then `X3e.bridge_amb`).
* `n4_read_std`: `s⁻³ chartReading Λ φ₀^b = ghReadW (φ_A + basicPull φ_ext⁰)` on the unit ball, for every `Λ` into the bulk
  cover, smooth on the ball and equal to `lift Fm ∘ ghChartW` there (local chain rule as `aek_mfderiv_Phi`, then
  `n4_lift_split`).
-/

open scoped ContDiff Manifold Topology
open Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNearN4

open Construction Existence Nil AHEndModel Models EndDefs ArrNear

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem n4_chartReading_core (P : Params) (AH : AtiyahHitchinData) (Φ : E7 → CoreCover P AH)
    (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ)
    (hΦe : ∀ w ∈ ball (0 : E7) 1, (Φ w).1 = endChartU P AH n₀ north x₀ ψ₀ s w) {p : E7} (hp : p ∈ ball (0 : E7) 1) :
    chartReading Φ (phiProd P AH) p = chartReading (endChartU P AH n₀ north x₀ ψ₀ s) (phiProdX P AH) p := by
  have h1 : phiProd P AH = fun q : CoreCover P AH => phiProdX P AH q.1 := funext (phiProd_eq_X _ _)
  rw [h1, ← chartReading_val (coreCoverOpens P AH) _ _ hΦ p]
  have hev : (Subtype.val ∘ Φ) =ᶠ[𝓝 p] endChartU P AH n₀ north x₀ ψ₀ s := by
    filter_upwards [isOpen_ball.mem_nhds hp] with y hy
    exact hΦe y hy
  unfold chartReading
  rw [hev.mfderiv_eq]
  have hp' := hev.eq_of_nhds
  rw [hp']
  rfl

/-- **Reading of `φ_prod`.** -/
theorem n4_read_prod (P : Params) (AH : AtiyahHitchinData) (Φ : E7 → CoreCover P AH)
    (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (hG : GHPt P AH north x₀ s hi)
    (hΦe : ∀ w ∈ ball (0 : E7) 1, (Φ w).1 = endChartU P AH n₀ north x₀ ψ₀ s w) {p : E7} (hp : p ∈ ball (0 : E7) 1) :
    s⁻¹ ^ 3 • chartReading Φ (phiProd P AH) p =
      ghReadW P n₀ north x₀ ψ₀ s (fun w : W ↦ endCorePull AH (phiProdX P AH) w) p := by
  rw [n4_chartReading_core P AH Φ hΦ n₀ north x₀ ψ₀ s hΦe hp, X3e.bridge_amb P AH n₀ north x₀ ψ₀ s hi hG _ hp]

/-- Local chain rule for a lift `Λ` (copy of `aek_mfderiv_Phi` with a germ hypothesis). -/
theorem n4_mfderiv_lift (I : ConstructionInput) (Fm : Fam) (g : E7 → E3 × C2) (v : E7)
    (hgd : DifferentiableAt ℝ g v) (ht : g v ∈ tubeDom I.P) (Λ : E7 → BulkCover I.D)
    (hΛd : MDifferentiableAt 𝓘₇ 𝓘₇ Λ v) (hev : ∀ᶠ w in 𝓝 v, (Λ w).1 = I.N.lift Fm (g w)) (ξ : E7) :
    mfderiv 𝓘₇ 𝓘₇ Λ v ξ = mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ (I.N.lift Fm) (g v) (fderiv ℝ g v ξ) := by
  have hval : (Subtype.val : BulkCover I.D → I.D.P) ∘ Λ =ᶠ[𝓝 v] (I.N.lift Fm) ∘ g := hev
  have hlift : MDifferentiableAt 𝓘(ℝ, E3 × C2) 𝓘₇ (I.N.lift Fm) (g v) :=
    ((I.N.lift_smooth Fm).contMDiffAt ((PcbPlus.isOpen_tubeDom I.P).mem_nhds ht)).mdifferentiableAt (by simp)
  have hwd : MDifferentiableAt 𝓘₇ 𝓘(ℝ, E3 × C2) g v := hgd.mdifferentiableAt
  have hvd : MDifferentiableAt 𝓘₇ 𝓘₇ (Subtype.val : BulkCover I.D → I.D.P) (Λ v) :=
    ((contMDiff_subtypeVal (n := ∞)).mdifferentiable (by simp)) _
  have h1 := mfderiv_comp (I := 𝓘₇) (I' := 𝓘₇) (I'' := 𝓘₇) v hvd hΛd
  have h2 := mfderiv_comp (I := 𝓘₇) (I' := 𝓘(ℝ, E3 × C2)) (I'' := 𝓘₇) v hlift hwd
  have e : mfderiv 𝓘₇ 𝓘₇ ((Subtype.val : BulkCover I.D → I.D.P) ∘ Λ) v =
      mfderiv 𝓘₇ 𝓘₇ ((I.N.lift Fm) ∘ g) v := hval.mfderiv_eq
  have h3 : ((mfderiv 𝓘₇ 𝓘₇ (Subtype.val : BulkCover I.D → I.D.P) (Λ v)).comp (mfderiv 𝓘₇ 𝓘₇ Λ v)) ξ =
      ((mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ (I.N.lift Fm) (g v)).comp (mfderiv 𝓘₇ 𝓘(ℝ, E3 × C2) g v)) ξ := by
    rw [← h1, ← h2, e]; rfl
  have h3' : (mfderiv 𝓘₇ 𝓘₇ (Subtype.val : BulkCover I.D → I.D.P) (Λ v)) ((mfderiv 𝓘₇ 𝓘₇ Λ v) ξ) =
      (mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ (I.N.lift Fm) (g v)) ((mfderiv 𝓘₇ 𝓘(ℝ, E3 × C2) g v) ξ) := h3
  have h4 := TauCeti.Manifold.mfderiv_subtype_val_apply (I := 𝓘₇) (U := bulkCoverOpens I.D) (Λ v)
    (mfderiv 𝓘₇ 𝓘₇ Λ v ξ)
  rw [h4] at h3'
  rw [h3', mfderiv_eq_fderiv]; rfl

/-- **Reading of `φ₀^b`.** -/
theorem n4_read_std (I : ConstructionInput) (Fm : Fam) (Ah : NX → (NX →L[ℝ] ℝ))
    (hAh : ∀ p : NX, ‖p.2‖ < I.P.r1 → Ah p = I.N.A Fm p) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (hG : GHPt I.P I.AH north x₀ s hi) (Λ : E7 → BulkCover I.D) (hΛ : ContMDiffOn 𝓘₇ 𝓘₇ ∞ Λ (ball 0 1))
    (hΛl : ∀ w ∈ ball (0 : E7) 1, (Λ w).1 = I.N.lift Fm (ghChartW I.P n₀ north x₀ ψ₀ s w))
    (ht : ∀ w ∈ ball (0 : E7) 1, ghChartW I.P n₀ north x₀ ψ₀ s w ∈ tubeDom I.P)
    {p : E7} (hp : p ∈ ball (0 : E7) 1) :
    s⁻¹ ^ 3 • chartReading Λ (phiStd0 I) p =
      ghReadW I.P n₀ north x₀ ψ₀ s (fun w : W ↦ endPhiA I.P w.1 w.2 + basicPull I.P (phiExt0NX I.P Fm Ah) w) p := by
  have hΛd : MDifferentiableAt 𝓘₇ 𝓘₇ Λ p :=
    ((hΛ p hp).contMDiffAt (isOpen_ball.mem_nhds hp)).mdifferentiableAt (by simp)
  have hev : ∀ᶠ w in 𝓝 p, (Λ w).1 = I.N.lift Fm (ghChartW I.P n₀ north x₀ ψ₀ s w) := by
    filter_upwards [isOpen_ball.mem_nhds hp] with y hy
    exact hΛl y hy
  have hD : mfderiv 𝓘₇ 𝓘₇ Λ p = (mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ (I.N.lift Fm) (ghChartW I.P n₀ north x₀ ψ₀ s p)).comp
      (fderiv ℝ (ghChartW I.P n₀ north x₀ ψ₀ s) p) := by
    ext1 ξ
    exact n4_mfderiv_lift I Fm _ p (ghChartW_diffAt_X1 I.P I.AH n₀ north x₀ ψ₀ s hi hG p hp) (ht p hp) Λ hΛd hev ξ
  have hsplit := n4_lift_split I Fm Ah hAh (ghChartW I.P n₀ north x₀ ψ₀ s p) (ht p hp) (Λ p) (hΛl p hp)
  unfold chartReading ghReadW
  rw [hD]
  beta_reduce
  rw [← hsplit]
  rfl

end ArrNearN4
end Approx
end EinsteinSmallDiameter
