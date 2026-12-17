import EinsteinSmallDiameter.Approx.ShellBoundsLeavesCutAux8
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesCutAux9

/-!
# The `ω_ρ`-part of `RefReading` in the reference charts `refChart'`

`OmGood P AH ρ Ψ s e`: the scaled reading of `ω_ρ` in `Ψ` is `C³` on the unit ball with `holderENormOn 3 0 ≤ e`.
* `omGood_end`: end centres (from `sblcx_end_reading`);
* `omGood_cpt`: compact centres, where `ω_ρ` vanishes on the image of the chart (`sblcx_cpt_bound`).
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace SblcAux

open Construction Existence Nil AHEndModel Models
open ShellReduceAux Phi1RR2

local notation "𝓘₇" => 𝓘(ℝ, E7)

def OmGood (P : Params) (AH : AtiyahHitchinData) (ρ : ℝ) (Ψ : E7 → E3 × AH.Y) (s e : ℝ) : Prop :=
  ContDiffOn ℝ 3 (fun y ↦ s⁻¹ ^ 1 • chartReading Ψ (sbcOmh P AH ρ) y) (ball 0 1) ∧
  holderENormOn 3 0 (ball 0 1) (fun y ↦ s⁻¹ ^ 1 • chartReading Ψ (sbcOmh P AH ρ) y) ≤ ENNReal.ofReal e

theorem omGood_of_JB {P : Params} {AH : AtiyahHitchinData} {ρ : ℝ} {Ψ : E7 → E3 × AH.Y} {s e₀ : ℝ} (he₀ : 0 ≤ e₀)
    (h : JB 3 (ball (0 : E7) 1) (fun y ↦ s⁻¹ ^ 1 • chartReading Ψ (sbcOmh P AH ρ) y) e₀) :
    OmGood P AH ρ Ψ s (((3 : ℕ) + 3 : ℝ) * e₀) :=
  ⟨h.1, ShellReduceAux7.holder_of_jets he₀ (fun i hi x hx ↦ h.2 i hi x hx)⟩

theorem omGood_end (e₀ : ℝ) (he₀ : 0 ≤ e₀)
    (hend : ∀ (P : Params) (AH : AtiyahHitchinData) (ρ : ℝ), 0 < ρ →
      ∀ (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ), GHPt P AH north x₀ s (2 * ρ) →
      JB 3 (ball (0 : E7) 1)
        (fun v ↦ s⁻¹ ^ 1 • chartReading (endChartU P AH n₀ north x₀ ψ₀ s) (sbcOmh P AH ρ) v) e₀)
    (P : Params) (AH : AtiyahHitchinData) {ρ : ℝ} (hρ : 0 < ρ) (q : E3 × AH.Y) {s : ℝ} (hs : 0 < s)
    (h2 : 2 * AH.R₁ < AH.r q.2) (hsle : s ≤ max P.gs (P.gs * AH.r q.2)) (hhi : P.gs * AH.r q.2 ≤ 2 * ρ) :
    OmGood P AH ρ (refChart' P AH q s) s (((3 : ℕ) + 3 : ℝ) * e₀) := by
  obtain ⟨north, x₀, ψ₀, hch, hG, -, -⟩ := refChart'_endU P AH q hs h2 hsle hhi
  rw [hch]
  exact omGood_of_JB he₀ (hend P AH ρ hρ q.1 north x₀ ψ₀ s hG)

theorem omGood_cpt (e₀ : ℝ) (he₀ : 0 ≤ e₀) (P : Params) (AH : AtiyahHitchinData) {ρ : ℝ} (hρ : 0 < ρ)
    (q : E3 × AH.Y) {s : ℝ} (R : ℝ) (hR : ∀ v ∈ ball (0 : E7) 1, AH.r (refChart' P AH q s v).2 ≤ R)
    (hgR : P.gs * R ≤ ρ / 16) :
    OmGood P AH ρ (refChart' P AH q s) s (((3 : ℕ) + 3 : ℝ) * e₀) := by
  have hz : ∀ v ∈ ball (0 : E7) 1,
      s⁻¹ ^ 1 • chartReading (refChart' P AH q s) (sbcOmh P AH ρ) v = 0 := by
    intro v hv
    have h1 : sbcFS P AH (refChart' P AH q s v) / ρ ≤ 1 / 16 := by
      rw [div_le_iff₀ hρ]
      show P.gs * AH.r (refChart' P AH q s v).2 ≤ 1 / 16 * ρ
      have := mul_le_mul_of_nonneg_left (hR v hv) P.gs_pos.le
      linarith
    have h0 : chartReading (refChart' P AH q s) (sbcOmh P AH ρ) v = 0 := by
      unfold chartReading sbcOmh
      rw [T_zero h1, zero_smul]
      ext m
      rfl
    rw [h0, smul_zero]
  have hJB : JB 3 (ball (0 : E7) 1)
      (fun y ↦ s⁻¹ ^ 1 • chartReading (refChart' P AH q s) (sbcOmh P AH ρ) y) e₀ := by
    have h0 : JB 3 (ball (0 : E7) 1) (fun _ : E7 ↦ (0 : Alt 1)) 0 := by
      simpa using JB.const (n := 3) (ball (0 : E7) 1) (0 : Alt 1)
    refine (h0.congr isOpen_ball (fun v hv ↦ (hz v hv).symm)).mono le_rfl he₀
  exact omGood_of_JB he₀ hJB

end SblcAux
end Approx
end EinsteinSmallDiameter
