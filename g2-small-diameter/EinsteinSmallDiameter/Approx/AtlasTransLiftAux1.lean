import EinsteinSmallDiameter.Approx.AtlasTransGenericAux3
import EinsteinSmallDiameter.Approx.AtlasPartsAux5
import EinsteinSmallDiameter.Approx.ShellReduceAux5

/-!
# Path lifting through a raw chart, part 1 (R3; lemma `raw_lift`)

Generic ingredients: gluing of local smooth lifts, uniqueness of lifts on connected sets (local injectivity of `ry`),
local inverses of `ry` composed with `rx`, and the derivative bound `‖Dη‖ ≤ 1 + 4A⁵` of a lift `η` (`ry ∘ η = rx`) from the
metric bounds of the two raw charts.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- Gluing of pairwise compatible local smooth maps. -/
theorem atl_glue {ι : Type*} (U : ι → Set E7) (hU : ∀ i, IsOpen (U i)) (ν : ι → E7 → E7)
    (hν : ∀ i, ContDiffOn ℝ ∞ (ν i) (U i)) (hag : ∀ i j z, z ∈ U i → z ∈ U j → ν i z = ν j z) :
    ∃ η : E7 → E7, ContDiffOn ℝ ∞ η (⋃ i, U i) ∧ ∀ i, ∀ z ∈ U i, η z = ν i z := by
  classical
  have key : ∀ i, ∀ z ∈ U i,
      (fun z => if h : ∃ i, z ∈ U i then ν h.choose z else 0) z = ν i z := by
    intro i z hz
    have h : ∃ i, z ∈ U i := ⟨i, hz⟩
    simp only [dif_pos h]
    exact hag _ _ z h.choose_spec hz
  refine ⟨fun z => if h : ∃ i, z ∈ U i then ν h.choose z else 0, ?_, key⟩
  refine contDiffOn_of_locally_contDiffOn fun z hz => ?_
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hz
  refine ⟨U i, hU i, hi, ?_⟩
  exact ((hν i).congr (fun w hw => key i w hw)).mono Set.inter_subset_right

/-- `ry` is a local diffeomorphism at every point of `B(0, 2c₀)`. -/
theorem atl_ld {c₀ A : ℝ} {D : G2Datum} {y : D.M} {Φy ry : E7 → D.M} (hy : RawChart D c₀ A y Φy ry)
    {l : E7} (hl : l ∈ ball (0 : E7) (2 * c₀)) : IsLocalDiffeomorphAt 𝓘₇ 𝓘₇ ∞ ry l := by
  obtain ⟨eL, heL⟩ := hy.isInvertible l hl
  exact TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq (s := ball (0 : E7) (2 * c₀)) hy.smooth isOpen_ball hl
    BoundarylessManifold.isInteriorPoint (by simp) (e := eL) heL

/-- Local injectivity of `ry` on `B(0, 2c₀)`. -/
theorem atl_locinj {c₀ A : ℝ} {D : G2Datum} {y : D.M} {Φy ry : E7 → D.M} (hy : RawChart D c₀ A y Φy ry)
    {l : E7} (hl : l ∈ ball (0 : E7) (2 * c₀)) : ∃ V ∈ 𝓝 l, Set.InjOn ry V := by
  have hld := atl_ld hy hl
  refine ⟨hld.localInverse.target, hld.localInverse.open_target.mem_nhds hld.localInverse_mem_target, ?_⟩
  intro w1 h1 w2 h2 h
  rw [← hld.localInverse_left_inv h1, ← hld.localInverse_left_inv h2, h]

/-- Uniqueness of lifts through `ry` on a connected open set. -/
theorem atl_uniq {c₀ A : ℝ} {D : G2Datum} {y : D.M} {Φy ry : E7 → D.M} (hy : RawChart D c₀ A y Φy ry)
    {U : Set E7} (hUo : IsOpen U) (hUc : IsPreconnected U) {η₁ η₂ : E7 → E7}
    (c1 : ContinuousOn η₁ U) (c2 : ContinuousOn η₂ U)
    (m1 : ∀ z ∈ U, η₁ z ∈ ball (0 : E7) (2 * c₀)) (m2 : ∀ z ∈ U, η₂ z ∈ ball (0 : E7) (2 * c₀))
    (he : ∀ z ∈ U, ry (η₁ z) = ry (η₂ z)) {z₀ : E7} (hz₀ : z₀ ∈ U) (h0 : η₁ z₀ = η₂ z₀) :
    ∀ z ∈ U, η₁ z = η₂ z := by
  have hloc : ∀ z ∈ U, η₁ z = η₂ z → {w | w ∈ U ∧ η₁ w = η₂ w} ∈ 𝓝 z := by
    intro z hz hzz
    obtain ⟨V, hV, hinj⟩ := atl_locinj hy (m1 z hz)
    have h1 : ∀ᶠ w in 𝓝 z, η₁ w ∈ V := (c1.continuousAt (hUo.mem_nhds hz)).eventually hV
    have h2 : ∀ᶠ w in 𝓝 z, η₂ w ∈ V := by
      have hV' : V ∈ 𝓝 (η₂ z) := by rw [← hzz]; exact hV
      exact (c2.continuousAt (hUo.mem_nhds hz)).eventually hV'
    filter_upwards [hUo.mem_nhds hz, h1, h2] with w hw a b
    exact ⟨hw, hinj a b (he w hw)⟩
  have huo : IsOpen {w | w ∈ U ∧ η₁ w = η₂ w} :=
    isOpen_iff_mem_nhds.2 fun z hz => hloc z hz.1 hz.2
  have hcl : closure {w | w ∈ U ∧ η₁ w = η₂ w} ∩ U ⊆ {w | w ∈ U ∧ η₁ w = η₂ w} := by
    rintro z ⟨hzc, hzU⟩
    refine ⟨hzU, ?_⟩
    have hf := mem_closure_iff_frequently.1 hzc
    exact tendsto_nhds_unique_of_frequently_eq (c1.continuousAt (hUo.mem_nhds hzU))
      (c2.continuousAt (hUo.mem_nhds hzU)) (hf.mono fun w hw => hw.2)
  intro z hz
  exact (hUc.subset_of_closure_inter_subset huo ⟨z₀, hz₀, hz₀, h0⟩ hcl hz).2

/-- Local inverse of `ry` composed with `rx`: for `rx z = ry l`, a smooth local lift `ν` with `ν z = l` valued in a
set `V` on which `ry` is injective. -/
theorem atl_locinv {c₀ A : ℝ} {D : G2Datum} {x y : D.M} {Φx Φy rx ry : E7 → D.M}
    (hx : RawChart D c₀ A x Φx rx) (hy : RawChart D c₀ A y Φy ry)
    {l z : E7} (hl : l ∈ ball (0 : E7) (2 * c₀)) (hz : z ∈ ball (0 : E7) (2 * c₀)) (hlz : rx z = ry l) :
    ∃ V ∈ 𝓝 l, V ⊆ ball (0 : E7) (2 * c₀) ∧ Set.InjOn ry V ∧ ∃ δ > 0, ball z δ ⊆ ball (0 : E7) (2 * c₀) ∧
      ∃ ν : E7 → E7, ContDiffOn ℝ ∞ ν (ball z δ) ∧ ν z = l ∧ ∀ w ∈ ball z δ, ν w ∈ V ∧ ry (ν w) = rx w := by
  have hld := atl_ld hy hl
  set L := hld.localInverse with hL
  have hrxc : ContinuousOn rx (ball (0 : E7) (2 * c₀)) := hx.smooth.continuousOn
  set N1 : Set E7 := ball (0 : E7) (2 * c₀) ∩ rx ⁻¹' L.source with hN1
  have hN1o : IsOpen N1 := hrxc.isOpen_inter_preimage isOpen_ball L.open_source
  have hsm : ContMDiffOn 𝓘₇ 𝓘₇ ∞ (fun w => L (rx w)) N1 :=
    ContMDiffOn.comp (hld.contMDiffOn_localInverse) (hx.smooth.mono Set.inter_subset_left)
      (fun w hw => hw.2)
  have hνc : ContinuousOn (fun w => L (rx w)) N1 := hsm.continuousOn
  set N : Set E7 := N1 ∩ (fun w => L (rx w)) ⁻¹' ball (0 : E7) (2 * c₀) with hN
  have hNo : IsOpen N := hνc.isOpen_inter_preimage hN1o isOpen_ball
  have hlsrc : ry l ∈ L.source := hld.localInverse_mem_source
  have hνz : L (rx z) = l := by rw [hlz]; exact hld.localInverse_left_inv hld.localInverse_mem_target
  have hzN : z ∈ N := ⟨⟨hz, by rw [Set.mem_preimage, hlz]; exact hlsrc⟩, by show L (rx z) ∈ ball (0 : E7) (2 * c₀); rw [hνz]; exact hl⟩
  obtain ⟨δ, hδ, hδN⟩ := Metric.isOpen_iff.1 hNo z hzN
  have hVo : IsOpen (L.target ∩ ball (0 : E7) (2 * c₀)) := L.open_target.inter isOpen_ball
  refine ⟨L.target ∩ ball (0 : E7) (2 * c₀),
    hVo.mem_nhds ⟨hld.localInverse_mem_target, hl⟩, Set.inter_subset_right, ?_, δ, hδ,
    fun w hw => (hδN hw).1.1, fun w => L (rx w), ?_, hνz, ?_⟩
  · intro w1 h1 w2 h2 h
    rw [← hld.localInverse_left_inv h1.1, ← hld.localInverse_left_inv h2.1, h]
  · exact (contMDiffOn_iff_contDiffOn.1 hsm).mono fun w hw => (hδN hw).1
  · intro w hw
    have hwN := hδN hw
    exact ⟨⟨L.map_source hwN.1.2, hwN.2⟩, hld.localInverse_right_inv hwN.1.2⟩

/-- Norm bound of the scaled reading of a raw chart. -/
theorem atl_wn {c₀ A : ℝ} (hA : 0 < A) {D : G2Datum} {x : D.M} {Φ raw : E7 → D.M}
    (h : RawChart D c₀ A x Φ raw) {p : E7} (hp2 : p ∈ ball (0 : E7) (2 * c₀)) :
    ‖(D.ρ x)⁻¹ ^ 3 • chartReading raw D.φ p‖ ≤ A := by
  have h1 := (AtlasPartsAux4.apa4_it_le 3 0 (s := ball (0 : E7) (2 * c₀))
    (fun p ↦ (D.ρ x)⁻¹ ^ 3 • chartReading raw D.φ p) (j := 0) (by norm_num) hp2).trans h.bound
  rw [enorm_iteratedFDeriv_zero', ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hA.le] at h1
  exact h1

/-- **Derivative bound of a lift**: if `rx = ry ∘ η` near `q`, then `‖Dη(q) v‖ ≤ (1 + 4A⁵)‖v‖`. -/
theorem atl_dbound {c₀ A : ℝ} (hA : 0 < A) {D : G2Datum} {x y : D.M} {Φx Φy rx ry : E7 → D.M}
    (hx : RawChart D c₀ A x Φx rx) (hy : RawChart D c₀ A y Φy ry)
    (hρ1 : D.ρ x / 2 ≤ D.ρ y) (hρ2 : D.ρ y ≤ 2 * D.ρ x)
    {η : E7 → E7} {q : E7} (hq : q ∈ ball (0 : E7) (2 * c₀)) (hηq : η q ∈ ball (0 : E7) (2 * c₀))
    (hev : rx =ᶠ[𝓝 q] ry ∘ η) (hd : DifferentiableAt ℝ η q) (v : E7) :
    ‖fderiv ℝ η q v‖ ≤ (1 + 4 * A ^ 5) * ‖v‖ := by
  have hρx : 0 < D.ρ x := csAux_rho_pos D x
  have hρy : 0 < D.ρ y := csAux_rho_pos D y
  set t : ℝ := D.ρ y / D.ρ x with htdef
  have ht1 : 1 / 2 ≤ t := by rw [htdef, le_div_iff₀ hρx]; linarith
  have ht0 : 0 < t := by linarith
  have hryd : MDifferentiableAt 𝓘₇ 𝓘₇ ry (η q) :=
    (hy.smooth.contMDiffAt (isOpen_ball.mem_nhds hηq)).mdifferentiableAt (by simp)
  have hch := chartReading_chain D.φ q hev hryd hd
  set B := fderiv ℝ η q with hB
  obtain ⟨hposx, hlowx⟩ := hx.pos q hq
  obtain ⟨hposy, hlowy⟩ := hy.pos (η q) hηq
  set wy : Alt 3 := (D.ρ y)⁻¹ ^ 3 • chartReading ry D.φ (η q) with hwy
  have hωx : (D.ρ x)⁻¹ ^ 3 • chartReading rx D.φ q = pullAlt (B : E7 →L[ℝ] E7) (t ^ 3 • wy) := by
    rw [hch, hwy, atg_pull_smul, atg_pull_smul, smul_smul]
    congr 1
    rw [htdef]
    field_simp
  have hwpos : IsPositive (t ^ 3 • wy) := csAux_isPositive_smul hposy ht0.ne'
  have hinj : Function.Injective B :=
    ShellReduceAux5.pullAlt_pos_inj (T := (B : E7 →L[ℝ] E7)) (W := t ^ 3 • wy) (hωx ▸ hposx)
  have hgram := ShellReduceAux5.formInner_pull_inj hwpos hinj v v
  rw [← hωx] at hgram
  rw [Assembly.formInner_apply, Assembly.formInner_apply, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at hgram
  have hscale := apa_frame_smul hposy ht0 (B v)
  have hup := AtlasPartsAux5.apa5_frame_upper hposx hA (atl_wn hA hx hq) hlowx v
  have hlo := hlowy (B v)
  rw [hscale] at hgram
  rw [hgram, mul_pow] at hup
  have hBsq : ‖B v‖ ^ 2 ≤ 4 * A ^ 5 * ‖v‖ ^ 2 := by
    have h1 : t ^ 2 * (A⁻¹ * ‖B v‖ ^ 2) ≤ A ^ 4 * ‖v‖ ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_left hlo (by positivity)) hup
    have h2 : (1 / 4 : ℝ) ≤ t ^ 2 := by nlinarith
    have h3 : 0 ≤ A⁻¹ * ‖B v‖ ^ 2 := by positivity
    have h4 : (1 / 4 : ℝ) * (A⁻¹ * ‖B v‖ ^ 2) ≤ A ^ 4 * ‖v‖ ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_right h2 h3) h1
    have h5 : ‖B v‖ ^ 2 = A * (A⁻¹ * ‖B v‖ ^ 2) := by field_simp
    rw [h5]
    have h6 : A⁻¹ * ‖B v‖ ^ 2 ≤ 4 * (A ^ 4 * ‖v‖ ^ 2) := by linarith
    calc A * (A⁻¹ * ‖B v‖ ^ 2) ≤ A * (4 * (A ^ 4 * ‖v‖ ^ 2)) := by gcongr
      _ = 4 * A ^ 5 * ‖v‖ ^ 2 := by ring
  have hK : 4 * A ^ 5 ≤ (1 + 4 * A ^ 5) ^ 2 := by nlinarith [pow_pos hA 5]
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (two_ne_zero)]
  calc ‖B v‖ ^ 2 ≤ 4 * A ^ 5 * ‖v‖ ^ 2 := hBsq
    _ ≤ (1 + 4 * A ^ 5) ^ 2 * ‖v‖ ^ 2 := by gcongr
    _ = _ := by ring

/-- A lift of `rx` through `ry` on the ball `B(p', ρ)`, valued in `B(0, 2c₀)`, vanishing at `p'`. -/
def AtlLift {N : Type*} (c₀ : ℝ) (rx ry : E7 → N) (p' : E7) (ρ : ℝ) (η : E7 → E7) : Prop :=
  ContDiffOn ℝ ∞ η (ball p' ρ) ∧ (∀ q ∈ ball p' ρ, η q ∈ ball (0 : E7) (2 * c₀) ∧ ry (η q) = rx q) ∧ η p' = 0

/-- A lift is `(1 + 4A⁵)`-Lipschitz from `p'`. -/
theorem atl_bound {c₀ A : ℝ} (hA : 0 < A) {D : G2Datum} {x y : D.M} {Φx Φy rx ry : E7 → D.M}
    (hx : RawChart D c₀ A x Φx rx) (hy : RawChart D c₀ A y Φy ry)
    (hρ1 : D.ρ x / 2 ≤ D.ρ y) (hρ2 : D.ρ y ≤ 2 * D.ρ x)
    {p' : E7} {ρ : ℝ} (hρ : 0 < ρ) (hsub : ball p' ρ ⊆ ball (0 : E7) (2 * c₀)) {η : E7 → E7}
    (hL : AtlLift c₀ rx ry p' ρ η) : ∀ q ∈ ball p' ρ, ‖η q‖ ≤ (1 + 4 * A ^ 5) * ‖q - p'‖ := by
  have hK0 : 0 ≤ 1 + 4 * A ^ 5 := by positivity
  have hd : ∀ z ∈ ball p' ρ, DifferentiableAt ℝ η z := fun z hz =>
    (hL.1.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  have hb : ∀ z ∈ ball p' ρ, ‖fderiv ℝ η z‖ ≤ 1 + 4 * A ^ 5 := by
    intro z hz
    refine ContinuousLinearMap.opNorm_le_bound _ hK0 fun v => ?_
    refine atl_dbound hA hx hy hρ1 hρ2 (hsub hz) (hL.2.1 z hz).1 ?_ (hd z hz) v
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (hL.2.1 w hw).2.symm
  intro q hq
  have := (convex_ball p' ρ).norm_image_sub_le_of_norm_fderiv_le hd hb (mem_ball_self hρ) hq
  rwa [hL.2.2, sub_zero] at this

end Approx
end EinsteinSmallDiameter
