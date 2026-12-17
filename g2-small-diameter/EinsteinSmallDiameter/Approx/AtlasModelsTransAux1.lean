import EinsteinSmallDiameter.Approx.AtlasTransLiftAux3
import EinsteinSmallDiameter.Approx.AtlasTransGenericAux4

/-!
# Path lifting of a non-raw chart through a raw chart, part 1 (generalises `AtlasTransLiftAux1`)

The first chart `Φ` is an arbitrary smooth map on a ball `B(p, Rb)` whose reading `s⁻³Φ^*φ` is positive, bounded by `A` with metric
`≥ A⁻¹` there (`s` arbitrary, NOT `ρ(Φ p)`); the second chart is a raw chart at `z = Φ p`. A lift `η` (`raw ∘ η = Φ`) has speed
`≤ (1 + A⁵)·s/ρ(z)`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- **Derivative bound of a lift** (non-raw first chart). -/
theorem atm_dbound {c₀ A : ℝ} (hA : 0 < A) {D : G2Datum} {z : D.M} {Φz raw Φ : E7 → D.M} {s : ℝ} (hs : 0 < s)
    (hy : RawChart D c₀ A z Φz raw) {q : E7}
    (hpos : IsPositive (s⁻¹ ^ 3 • chartReading Φ D.φ q))
    (hup : ‖s⁻¹ ^ 3 • chartReading Φ D.φ q‖ ≤ A)
    (hlow : ∀ v : E7, A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading Φ D.φ q) v‖ ^ 2)
    {η : E7 → E7} (hηq : η q ∈ ball (0 : E7) (2 * c₀))
    (hev : Φ =ᶠ[𝓝 q] raw ∘ η) (hd : DifferentiableAt ℝ η q) (v : E7) :
    ‖fderiv ℝ η q v‖ ≤ (1 + A ^ 5) * (s / D.ρ z) * ‖v‖ := by
  have hρy : 0 < D.ρ z := csAux_rho_pos D z
  set t : ℝ := D.ρ z / s with htdef
  have ht0 : 0 < t := by positivity
  have hryd : MDifferentiableAt 𝓘₇ 𝓘₇ raw (η q) :=
    (hy.smooth.contMDiffAt (isOpen_ball.mem_nhds hηq)).mdifferentiableAt (by simp)
  have hch := chartReading_chain D.φ q hev hryd hd
  set B := fderiv ℝ η q with hB
  obtain ⟨hposy, hlowy⟩ := hy.pos (η q) hηq
  set wy : Alt 3 := (D.ρ z)⁻¹ ^ 3 • chartReading raw D.φ (η q) with hwy
  have hωx : s⁻¹ ^ 3 • chartReading Φ D.φ q = pullAlt (B : E7 →L[ℝ] E7) (t ^ 3 • wy) := by
    rw [hch, hwy, atg_pull_smul, atg_pull_smul, smul_smul]
    congr 1
    rw [htdef]
    field_simp
  have hwpos : IsPositive (t ^ 3 • wy) := csAux_isPositive_smul hposy ht0.ne'
  have hinj : Function.Injective B :=
    ShellReduceAux5.pullAlt_pos_inj (T := (B : E7 →L[ℝ] E7)) (W := t ^ 3 • wy) (hωx ▸ hpos)
  have hgram := ShellReduceAux5.formInner_pull_inj hwpos hinj v v
  rw [← hωx] at hgram
  rw [Assembly.formInner_apply, Assembly.formInner_apply, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at hgram
  have hscale := apa_frame_smul hposy ht0 (B v)
  have hupv := AtlasPartsAux5.apa5_frame_upper hpos hA hup hlow v
  have hlo := hlowy (B v)
  rw [hscale] at hgram
  rw [hgram, mul_pow] at hupv
  have h1 : t ^ 2 * (A⁻¹ * ‖B v‖ ^ 2) ≤ A ^ 4 * ‖v‖ ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_left hlo (by positivity)) hupv
  have hBsq : t ^ 2 * ‖B v‖ ^ 2 ≤ A ^ 5 * ‖v‖ ^ 2 := by
    have h5 : t ^ 2 * ‖B v‖ ^ 2 = A * (t ^ 2 * (A⁻¹ * ‖B v‖ ^ 2)) := by field_simp
    rw [h5]
    calc A * (t ^ 2 * (A⁻¹ * ‖B v‖ ^ 2)) ≤ A * (A ^ 4 * ‖v‖ ^ 2) := by gcongr
      _ = A ^ 5 * ‖v‖ ^ 2 := by ring
  have hK : A ^ 5 ≤ (1 + A ^ 5) ^ 2 := by nlinarith [pow_pos hA 5]
  have h2 : (t * ‖B v‖) ^ 2 ≤ ((1 + A ^ 5) * ‖v‖) ^ 2 := by
    calc (t * ‖B v‖) ^ 2 = t ^ 2 * ‖B v‖ ^ 2 := by ring
      _ ≤ A ^ 5 * ‖v‖ ^ 2 := hBsq
      _ ≤ (1 + A ^ 5) ^ 2 * ‖v‖ ^ 2 := by gcongr
      _ = _ := by ring
  have h3 : t * ‖B v‖ ≤ (1 + A ^ 5) * ‖v‖ :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h2
  have hst : s / D.ρ z = t⁻¹ := by rw [htdef, inv_div]
  rw [hst]
  have : ‖B v‖ = t⁻¹ * (t * ‖B v‖) := by field_simp
  rw [this]
  calc t⁻¹ * (t * ‖B v‖) ≤ t⁻¹ * ((1 + A ^ 5) * ‖v‖) := by gcongr
    _ = _ := by ring

/-- The setting of the lift. -/
structure AtmSetup (c₀ A : ℝ) (D : G2Datum) (z : D.M) (Φz raw Φ : E7 → D.M) (p : E7) (s Rb : ℝ) : Prop where
  hc : 0 < c₀
  hA : 0 < A
  hs : 0 < s
  hRb : 0 < Rb
  hy : RawChart D c₀ A z Φz raw
  hΦ : ContMDiffOn 𝓘₇ 𝓘₇ ∞ Φ (ball p Rb)
  hΦp : Φ p = z
  hpos : ∀ q ∈ ball p Rb, IsPositive (s⁻¹ ^ 3 • chartReading Φ D.φ q)
  hup : ∀ q ∈ ball p Rb, ‖s⁻¹ ^ 3 • chartReading Φ D.φ q‖ ≤ A
  hlow : ∀ q ∈ ball p Rb, ∀ v : E7, A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading Φ D.φ q) v‖ ^ 2

/-- Speed of the lift: `K ℓ`, `ℓ = s/ρ(z)`. -/
noncomputable def atmS (A : ℝ) (D : G2Datum) (z : D.M) (s : ℝ) : ℝ := (1 + A ^ 5) * (s / D.ρ z)

/-- Radius of the lift. -/
noncomputable def atmR (c₀ A : ℝ) (D : G2Datum) (z : D.M) (s Rb : ℝ) : ℝ :=
  min (Rb / 2) (c₀ / (4 * atmS A D z s))

theorem atmS_pos {A : ℝ} (hA : 0 < A) (D : G2Datum) (z : D.M) {s : ℝ} (hs : 0 < s) : 0 < atmS A D z s := by
  have := csAux_rho_pos D z
  unfold atmS; positivity

theorem atmR_pos {c₀ A : ℝ} {D : G2Datum} {z : D.M} {Φz raw Φ : E7 → D.M} {p : E7} {s Rb : ℝ}
    (S : AtmSetup c₀ A D z Φz raw Φ p s Rb) : 0 < atmR c₀ A D z s Rb := by
  have := atmS_pos S.hA D z S.hs
  have := S.hRb; have := S.hc
  unfold atmR; positivity

theorem atmR_lt {c₀ A : ℝ} {D : G2Datum} {z : D.M} {Φz raw Φ : E7 → D.M} {p : E7} {s Rb : ℝ}
    (S : AtmSetup c₀ A D z Φz raw Φ p s Rb) : atmR c₀ A D z s Rb < Rb := by
  have := S.hRb
  unfold atmR
  exact lt_of_le_of_lt (min_le_left _ _) (by linarith)

theorem atmS_mul_R {c₀ A : ℝ} {D : G2Datum} {z : D.M} {Φz raw Φ : E7 → D.M} {p : E7} {s Rb : ℝ}
    (S : AtmSetup c₀ A D z Φz raw Φ p s Rb) : atmS A D z s * atmR c₀ A D z s Rb ≤ c₀ / 4 := by
  have h := atmS_pos S.hA D z S.hs
  unfold atmR
  calc atmS A D z s * min (Rb / 2) (c₀ / (4 * atmS A D z s)) ≤ atmS A D z s * (c₀ / (4 * atmS A D z s)) := by
        gcongr; exact min_le_right _ _
    _ = c₀ / 4 := by field_simp

/-- A lift is `atmS`-Lipschitz from `p`. -/
theorem atm_bound {c₀ A : ℝ} {D : G2Datum} {z : D.M} {Φz raw Φ : E7 → D.M} {p : E7} {s Rb : ℝ}
    (S : AtmSetup c₀ A D z Φz raw Φ p s Rb) {ρ : ℝ} (hρ : 0 < ρ) (hsub : ρ ≤ Rb) {η : E7 → E7}
    (hL : AtlLift c₀ Φ raw p ρ η) : ∀ q ∈ ball p ρ, ‖η q‖ ≤ atmS A D z s * ‖q - p‖ := by
  have hK0 : 0 ≤ atmS A D z s := (atmS_pos S.hA D z S.hs).le
  have hd : ∀ w ∈ ball p ρ, DifferentiableAt ℝ η w := fun w hw =>
    (hL.1.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by simp)
  have hb : ∀ w ∈ ball p ρ, ‖fderiv ℝ η w‖ ≤ atmS A D z s := by
    intro w hw
    have hwR : w ∈ ball p Rb := ball_subset_ball hsub hw
    refine ContinuousLinearMap.opNorm_le_bound _ hK0 fun v => ?_
    refine atm_dbound S.hA S.hs S.hy (S.hpos w hwR) (S.hup w hwR) (S.hlow w hwR) (hL.2.1 w hw).1 ?_ (hd w hw) v
    filter_upwards [isOpen_ball.mem_nhds hw] with w' hw'
    exact (hL.2.1 w' hw').2.symm
  intro q hq
  have := (convex_ball p ρ).norm_image_sub_le_of_norm_fderiv_le hd hb (mem_ball_self hρ) hq
  rwa [hL.2.2, sub_zero] at this

/-- Local inverse of `raw` composed with `Φ`. -/
theorem atm_locinv {c₀ A : ℝ} {D : G2Datum} {z : D.M} {Φz raw Φ : E7 → D.M} {p : E7} {s Rb : ℝ}
    (S : AtmSetup c₀ A D z Φz raw Φ p s Rb)
    {l w₀ : E7} (hl : l ∈ ball (0 : E7) (2 * c₀)) (hw₀ : w₀ ∈ ball p Rb) (hlz : Φ w₀ = raw l) :
    ∃ V ∈ 𝓝 l, V ⊆ ball (0 : E7) (2 * c₀) ∧ Set.InjOn raw V ∧ ∃ δ > 0, ball w₀ δ ⊆ ball p Rb ∧
      ∃ ν : E7 → E7, ContDiffOn ℝ ∞ ν (ball w₀ δ) ∧ ν w₀ = l ∧ ∀ w ∈ ball w₀ δ, ν w ∈ V ∧ raw (ν w) = Φ w := by
  have hld := atl_ld S.hy hl
  set L := hld.localInverse with hL
  have hrxc : ContinuousOn Φ (ball p Rb) := S.hΦ.continuousOn
  set N1 : Set E7 := ball p Rb ∩ Φ ⁻¹' L.source with hN1
  have hN1o : IsOpen N1 := hrxc.isOpen_inter_preimage isOpen_ball L.open_source
  have hsm : ContMDiffOn 𝓘₇ 𝓘₇ ∞ (fun w => L (Φ w)) N1 :=
    ContMDiffOn.comp (hld.contMDiffOn_localInverse) (S.hΦ.mono Set.inter_subset_left)
      (fun w hw => hw.2)
  have hνc : ContinuousOn (fun w => L (Φ w)) N1 := hsm.continuousOn
  set N : Set E7 := N1 ∩ (fun w => L (Φ w)) ⁻¹' ball (0 : E7) (2 * c₀) with hN
  have hNo : IsOpen N := hνc.isOpen_inter_preimage hN1o isOpen_ball
  have hlsrc : raw l ∈ L.source := hld.localInverse_mem_source
  have hνz : L (Φ w₀) = l := by rw [hlz]; exact hld.localInverse_left_inv hld.localInverse_mem_target
  have hzN : w₀ ∈ N := ⟨⟨hw₀, by rw [Set.mem_preimage, hlz]; exact hlsrc⟩, by
    show L (Φ w₀) ∈ ball (0 : E7) (2 * c₀); rw [hνz]; exact hl⟩
  obtain ⟨δ, hδ, hδN⟩ := Metric.isOpen_iff.1 hNo w₀ hzN
  have hVo : IsOpen (L.target ∩ ball (0 : E7) (2 * c₀)) := L.open_target.inter isOpen_ball
  refine ⟨L.target ∩ ball (0 : E7) (2 * c₀),
    hVo.mem_nhds ⟨hld.localInverse_mem_target, hl⟩, Set.inter_subset_right, ?_, δ, hδ,
    fun w hw => (hδN hw).1.1, fun w => L (Φ w), ?_, hνz, ?_⟩
  · intro w1 h1 w2 h2 h
    rw [← hld.localInverse_left_inv h1.1, ← hld.localInverse_left_inv h2.1, h]
  · exact (contMDiffOn_iff_contDiffOn.1 hsm).mono fun w hw => (hδN hw).1
  · intro w hw
    have hwN := hδN hw
    exact ⟨⟨L.map_source hwN.1.2, hwN.2⟩, hld.localInverse_right_inv hwN.1.2⟩

end Approx
end EinsteinSmallDiameter
