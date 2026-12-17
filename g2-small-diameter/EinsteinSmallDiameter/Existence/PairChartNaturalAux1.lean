import EinsteinSmallDiameter.Existence.PairChartDefs
import EinsteinSmallDiameter.Existence.ChartSystemAuxNat2
import EinsteinSmallDiameter.Existence.SpacesIntegralsAux

/-!
# Helpers of `PairChartNatural.lean` (1): pointwise algebra

Naturality under `pullAlt S`, `S ∈ GL(7)`, of `pcFlat`, `pcSharp` (`pcSharp (S^*w) (S^*v) = S⁻¹ pcSharp w v`),
of the interior product, of the wedge product, and of the ratio form `Z ↦ topRatio_w(ι_Zψ ∧ μ)`;
linearity of that ratio form in `Z`; `basisForm` of a linear function.
Pitfall recorded here: `Alt 7` versus `Alt (3 + 4)` (and `Alt 4` versus `Alt (3 + 1)`) comparisons inside
`exact`/`rw`/`simp` can exhaust memory, so wedge and interior products are wrapped in the defs `pcnW`, `pcnEv`
and the statements are transported once, from lemmas stated in `Alt (k + l)`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology RealInnerProductSpace
open Bundle Filter Set Metric

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- value of `pcFlat`. -/
theorem pcn_pcFlat_apply (w : Alt 3) (X : E7) (v : Fin 1 → E7) :
    pcFlat w X v = ⟪(frame w : E7 ≃L[ℝ] E7) X, (frame w : E7 ≃L[ℝ] E7) (v 0)⟫ := by
  simp [pcFlat]

/-- the frames of `w` give the same metric. -/
theorem pcn_frame_inner (A : E7 ≃L[ℝ] E7) (X Z : E7) :
    ⟪(frame (pullAlt (A : E7 →L[ℝ] E7) stdPhi) : E7 ≃L[ℝ] E7) X,
      (frame (pullAlt (A : E7 →L[ℝ] E7) stdPhi) : E7 ≃L[ℝ] E7) Z⟫ = ⟪A X, A Z⟫ := by
  obtain ⟨U, hU, hF⟩ := csn_frame_rel A
  have h1 : ∀ v, (frame (pullAlt (A : E7 →L[ℝ] E7) stdPhi) : E7 ≃L[ℝ] E7) v = U (A v) := by
    intro v
    have := congrArg (fun L : E7 →L[ℝ] E7 => L v) hF
    simpa using this
  rw [h1, h1]
  let D : E7 ≃ₗᵢ[ℝ] E7 := { U.toLinearEquiv with norm_map' := norm_apply_of_pullAlt_phi0 U hU }
  exact D.inner_map_map _ _

theorem pcn_pcFlat_pullAlt {w : Alt 3} (hw : IsPositive w) (S : E7 ≃L[ℝ] E7) (X : E7) :
    pcFlat (pullAlt (S : E7 →L[ℝ] E7) w) (S.symm X) = pullAlt (S : E7 →L[ℝ] E7) (pcFlat w X) := by
  obtain ⟨A, rfl⟩ := hw
  have e1 : pullAlt (S : E7 →L[ℝ] E7) (pullAlt (A : E7 →L[ℝ] E7) stdPhi) =
      pullAlt ((S.trans A : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) stdPhi := by
    rw [← pullAlt_comp]; rfl
  rw [e1]
  ext v
  rw [pcn_pcFlat_apply, pcn_frame_inner]
  show _ = pcFlat (pullAlt (A : E7 →L[ℝ] E7) stdPhi) X (fun i => S (v i))
  rw [pcn_pcFlat_apply, pcn_frame_inner]
  simp

theorem pcn_pcSharp_pullAlt {w : Alt 3} (hw : IsPositive w) (S : E7 ≃L[ℝ] E7) (v : Alt 1) :
    pcSharp (pullAlt (S : E7 →L[ℝ] E7) w) (pullAlt (S : E7 →L[ℝ] E7) v) =
      S.symm (pcSharp w v) := by
  have h1 : pullAlt (S : E7 →L[ℝ] E7) v =
      pcFlat (pullAlt (S : E7 →L[ℝ] E7) w) (S.symm (pcSharp w v)) := by
    rw [pcn_pcFlat_pullAlt hw, pcFlat_pcSharp]
  rw [h1, pcSharp_pcFlat]

/-- interior product of a pulled-back 4-form. -/
theorem pcn_curryLeft_pullAlt4 (S : E7 ≃L[ℝ] E7) (ψ : Alt 4) (X : E7) :
    (pullAlt (S : E7 →L[ℝ] E7) ψ).curryLeft (S.symm X) = pullAlt (S : E7 →L[ℝ] E7) (ψ.curryLeft X) := by
  ext v
  simp [pullAlt]


noncomputable def pcnW (a : Alt 3) (b : Alt 4) : Alt 7 := ContinuousAlternatingMap.wedge a b

theorem pcnW_add_left (a a' : Alt 3) (b : Alt 4) : pcnW (a + a') b = pcnW a b + pcnW a' b := by
  ext v; simp [pcnW]

theorem pcnW_smul_left (c : ℝ) (a : Alt 3) (b : Alt 4) : pcnW (c • a) b = c • pcnW a b := by
  ext v; simp [pcnW]

theorem pcnW_smul_right (c : ℝ) (a : Alt 3) (b : Alt 4) : pcnW a (c • b) = c • pcnW a b := by
  ext v; simp [pcnW]

theorem pcn_pullAlt_wedge {k l : ℕ} (B : E7 →L[ℝ] E7) (x : Alt k) (y : Alt l) :
    pullAlt B (ContinuousAlternatingMap.wedge x y : Alt (k + l)) =
      ContinuousAlternatingMap.wedge (pullAlt B x) (pullAlt B y) :=
  (ContinuousAlternatingMap.wedge_compContinuousLinearMap B x y).symm

theorem pcnW_pullAlt (S : E7 →L[ℝ] E7) (a : Alt 3) (b : Alt 4) :
    pullAlt S (pcnW a b) = pcnW (pullAlt S a) (pullAlt S b) :=
  pcn_pullAlt_wedge (k := 3) (l := 4) S a b

noncomputable def pcnF (w : Alt 3) (ψ : Alt 4) (μ : Alt 4) (Z : E7) : ℝ :=
  topRatio w (pcnW (ψ.curryLeft Z) μ)

theorem pcn_topRatio_add (w : Alt 3) (a b : Alt 7) :
    topRatio w (a + b) = topRatio w a + topRatio w b := by
  simp [topRatio, add_div]

theorem pcn_topRatio_smul (w : Alt 3) (c : ℝ) (a : Alt 7) :
    topRatio w (c • a) = c * topRatio w a := by
  simp [topRatio, mul_div_assoc]

theorem pcnF_add (w : Alt 3) (ψ μ : Alt 4) (X Y : E7) :
    pcnF w ψ μ (X + Y) = pcnF w ψ μ X + pcnF w ψ μ Y := by
  unfold pcnF
  rw [map_add, pcnW_add_left, pcn_topRatio_add]

theorem pcnF_smul (w : Alt 3) (ψ μ : Alt 4) (c : ℝ) (X : E7) :
    pcnF w ψ μ (c • X) = c * pcnF w ψ μ X := by
  unfold pcnF
  rw [map_smul, pcnW_smul_left, pcn_topRatio_smul]

theorem pcnF_smul_right (w : Alt 3) (ψ μ : Alt 4) (c : ℝ) (X : E7) :
    pcnF w ψ (c • μ) X = c * pcnF w ψ μ X := by
  unfold pcnF
  rw [pcnW_smul_right, pcn_topRatio_smul]

theorem pcnF_pullAlt {w : Alt 3} (hw : IsPositive w) (S : E7 ≃L[ℝ] E7) (ψ μ : Alt 4) (Z : E7) :
    pcnF (pullAlt (S : E7 →L[ℝ] E7) w) (pullAlt (S : E7 →L[ℝ] E7) ψ) (pullAlt (S : E7 →L[ℝ] E7) μ) Z =
      pcnF w ψ μ (S Z) := by
  unfold pcnF
  have h1 : (pullAlt (S : E7 →L[ℝ] E7) ψ).curryLeft Z = pullAlt (S : E7 →L[ℝ] E7) (ψ.curryLeft (S Z)) := by
    have := pcn_curryLeft_pullAlt4 S ψ (S Z)
    rwa [ContinuousLinearEquiv.symm_apply_apply] at this
  rw [h1, ← pcnW_pullAlt]
  exact sia_topRatio_natural hw S _

/-- `basisForm` of a linear function is that function (copy of `sdo_basisForm_apply`). -/
theorem pcn_basisForm_apply (f : E7 → ℝ) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsm : ∀ (c : ℝ) x, f (c • x) = c * f x) (v : Fin 1 → E7) : basisForm f v = f (v 0) := by
  let fl : E7 →ₗ[ℝ] ℝ := ⟨⟨f, hadd⟩, hsm⟩
  have h1 : f (v 0) = fl (v 0) := rfl
  rw [h1]
  conv_rhs => rw [E7.eq_sum_e (v 0)]
  rw [map_sum]
  simp only [basisForm, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  show _ = E7.coord i (v 0) * f (E7.e i)
  simp [ContinuousAlternatingMap.ofSubsingleton_apply_apply, mul_comm]


end Existence
end EinsteinSmallDiameter
