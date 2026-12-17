import EinsteinSmallDiameter.Approx.AtlasModelsArrCtx
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighWeightAux2
import EinsteinSmallDiameter.Approx.AtlasModelsArrGeomAux1
import EinsteinSmallDiameter.Approx.AtlasModelsArrGeomAux4

/-!
# Array geometry: planes, radius and base points in the array coordinates

Shared by the four analytic array lemmas (`arr_smooth`, `arr_base`, `arr_weight`, `arr_reading`).
Coordinates: `arrPt w = Φ_F(o · exp(X + s w_H))`; both arrays are EXACT coordinate 3-planes in `w`; the coordinates `1, 6` of `H` are central.
* `arrG_sqBall_norm`: the squash never lemmas `B(0, 37/26 · r)` (`√2 < 37/26`); with the array squash radius
  `13/10 · rad v` the chart offsets stay in `B(0, 37/20 · rad v)` (the lossy library bound `3/2 · r` is not enough: it lemmas
  only `0.025 · dist(v, L)` to the planes, i.e. `rmin ≥ 0.95 R`).
* `arrG_centre`: the chart centre lies over `arrPt v` as soon as `arrPt v` is outside `{rmin ≤ R}`.
* `arrG_flow_base`: the base curve of the chart flow is again an array point, up to a CENTRAL shift of
  size `O(L_T/L₂²)·|X_nc + s v|·|u|` (BCH in the 2-step nilpotent `H`).
* `arrG_rmin`: the radius of an array point in the window `‖w‖ ≤ Rm + 3` is `s · dist(w, L)` up to a
  RELATIVE error `Cg (L_T/L_b)^{1/2}` (an additive error would swamp `R = R₁g_s` near the planes).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- **Sharp reach of the squash**: `‖sqBall r x‖ ≤ 37/26 · r` (`sqBall r x = 0` for `‖x‖ ≥ √2 r`, `≤ ‖x‖` always). -/
theorem arrG_sqBall_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℝ} (hr : 0 < r) (x : E) :
    ‖sqBall r x‖ ≤ 37 / 26 * r := by
  unfold sqBall
  by_cases h : 2 ≤ ‖x‖ ^ 2 / r ^ 2
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul, norm_zero]; positivity
  · push_neg at h
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    have h1 : Real.smoothTransition (2 - ‖x‖ ^ 2 / r ^ 2) ≤ 1 := Real.smoothTransition.le_one _
    have hx2 : ‖x‖ ^ 2 < 2 * r ^ 2 := by
      rw [div_lt_iff₀ (by positivity)] at h; linarith
    have hx : ‖x‖ < 37 / 26 * r := by
      nlinarith [norm_nonneg x, sq_nonneg (‖x‖ - 37 / 26 * r)]
    calc Real.smoothTransition (2 - ‖x‖ ^ 2 / r ^ 2) * ‖x‖ ≤ 1 * ‖x‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg x)
      _ ≤ 37 / 26 * r := by linarith

/-- **Centre of the array chart**: if `π(p₀) = arrPt 0` and `R < rmin(arrPt v)`, then `π(c_v) = arrPt v`
(`v = 0`: `c_0 = p₀`; `v ≠ 0`: `bulkLift` finds a lift (`whx_lift`) and `rotB` does not move base points). -/
theorem arrG_centre (I : ConstructionInput) (p₀ : BulkCover I.D) (fr : ArrFrame) (s : ℝ) (v : E7)
    (h0 : bulkProj I.D p₀ = arrPt I.P fr s 0)
    (hR : I.P.R < rmin I.P.L2 I.P.L3 I.P.LT (arrPt I.P fr s v)) :
    bulkProj I.D (arrCentre I p₀ fr s v) = arrPt I.P fr s v := by
  unfold arrCentre
  by_cases hv : v = 0
  · subst hv; simp [h0]
  · rw [if_neg hv, abx_proj_rotB]
    have hex : ∃ c : BulkCover I.D, bulkProj I.D c = arrPt I.P fr s v := whx_lift I _ hR
    unfold bulkLift
    rw [dif_pos hex]
    exact hex.choose_spec

/-- **Base curve of the array chart flow.** For every `v, u` and time `t`, the closed-form base
curve of the flow of `hVec(s · v16(afVec F u))` started over `arrPt v` is the array point `arrPt(v + t u + e)` with a
correction `e` in the central coordinates `1, 6` only, of size `≤ 4 L_T/L₂² · (Σ_{i=1..4} |Xⁱ| + s‖v‖) · |t|‖u‖`.
Proof plan: `abxCFt P (t w) y 1 = abxCFt P w y t` (closed form), `hExpAt (Φ_F y) (A_F w) = Φ_F (hExpAt y w)` with
`A_F ∘ v16 = v16 ∘ afVec F` (needs `L₂ = L₃`; prove family by family from `Nil/Transport`), and BCH
`hExpAt (hExpAt o a) b = hExpAt o (a + b + ½[a, b])` (group law of `H`: `(a*y)₁ = a₁+y₁+a₂y₃+a₄y₅`, `(a*y)₆ = a₆+y₆+a₂y₅+a₃y₄`
in label units, coframe units `L = (L_T, L₂, L₃, L₂, L₃, L_T)`), `e := (2s)⁻¹ [X + s v_H, s t u_H]` put in coordinates `1, 6` of `E7`;
each bracket component is a sum of four products `aᵢbⱼ` with factor `L_T/(L₂L₃)`. -/
theorem arrG_flow_base (P : Params) (hP : P.L2 = P.L3) (fr : ArrFrame) {s : ℝ} (hs : 0 < s) (v u : E7) (t : ℝ) :
    ∃ e : E7, ‖e‖ ≤ 4 * (P.LT / P.L2 ^ 2) * (|fr.X 1| + |fr.X 2| + |fr.X 3| + |fr.X 4| + s * ‖v‖) * (|t| * ‖u‖) ∧
      toE6.symm (abxCFt P (s • v16 (afVec fr.F u)) (toE6 (arrPt P fr s v)) t) = arrPt P fr s (v + t • u + e) := by
  exact arrGA_flow_base P hP fr hs v u t

/-- **Radius of array points.** Tail form: in the window `‖w‖ ≤ Rm + 3`, the radius of `arrPt w` is
`s · dist(w, L)` up to the relative factor `1 ± Cg (L_T/L_b)^{1/2}`, `L` the deleted set of the array model.
Proof plan: (a) every plane of `L` is a plane of the construction (own plane `j` is
`PlaneIdx ⟨F, a₀, b₀, c₀ + 2j⟩`, partner plane `j` the `σθ₃`-plane over `(a₀ + a₁, b₀ + b₁)` with label `c₀ + 2j + 1`, both through
`Φ_F`; transverse coordinates `Xpl` of `Construction/Tubes`), and for such a plane `d_P ≤ r_P ≤ sinh(m̃ d_P)/m̃`
(the radius–distance relation) where `d_P` is the left-invariant distance, which is the Euclidean distance of the exponential
coordinates `X + s w` to the coordinate plane up to the factor `1 ± C m̃ (|X_nc| + s‖w‖)` (`|X²|, |X³| ≤ L₂` by the frame,
`|X⁴|, |X⁵| ≤ 2s`, `s(Rm + 3) ≤ L_b/8`): relative error `≤ C L_T/L_b`; (b) every other plane of the construction is at true
distance `≥ L_b/2` from `arrPt w` (other arrays of the four families: base spacing `2L₂`, `2L₃`), while `s · dist(w, L) ≤ s(Rm + 5) ≤ L_b/4`, so `rmin` is attained in `L`;
(c) the tail `Cg (L_T/L_b)^{1/2} ≤ 1/2` (first conjunct; `famRatio → 0` along the family). The `1/2`-power lemmas slack over the `L_T/L_b · Rm` actually needed. -/
theorem arrG_rmin (hI : FamilyScales Is) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cg : ℝ), 0 ≤ Cg ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      Cg * famRatio Sf k ^ (1 / 2 : ℝ) ≤ 1 / 2 ∧ ∀ w : E7, ‖w‖ ≤ Rm + 3 →
        (1 - Cg * famRatio Sf k ^ (1 / 2 : ℝ)) * (hiS hI Sf k p₀ * infDist w (arrM hI Sf k p₀ fr).L) ≤
            rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
              (arrPt (Is (k + Sf.N₀)).P fr (hiS hI Sf k p₀) w) ∧
          rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
              (arrPt (Is (k + Sf.N₀)).P fr (hiS hI Sf k p₀) w) ≤
            (1 + Cg * famRatio Sf k ^ (1 / 2 : ℝ)) * (hiS hI Sf k p₀ * infDist w (arrM hI Sf k p₀ fr).L) := by
  exact arrGD_rmin hI C K Kt Cp

end Approx
end EinsteinSmallDiameter
