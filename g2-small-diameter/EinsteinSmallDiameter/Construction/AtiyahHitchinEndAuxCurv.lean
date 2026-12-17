import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxCurvDef
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxCurvY
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxCurvAsm
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxCurvBound
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxCurvClose
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxCurvMFinal
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Einstein

/-!
# Curvature bound `curv_le_of_end` (`|Rm| ≤ C r⁻³` in the Riemannian norms)

Route chosen: the full coordinate computation (Christoffel symbols and Riemann tensor of a metric given by
coefficient functions in the real coordinates of `ℂ²`), pulled back through the local diffeomorphism
`endMap`; no symmetry argument is used (a symmetry route needs the `SU(2)×U(1)` structure of `g_TN` and a
Cartan-frame computation inside Lean, which the library does not support; the exact model value is `|Rm|² = 96/(t-2)⁶`).
Sub-lemmas:
* `pullMetric_smooth` (in `AuxBarrier`): the coefficients are `C^∞`.
* `curv_endMap_eq_coordRm` (C1): `R^Y(df e_i, df e_j) df e_k = ∑_l coordRiem P z l k i j · df e_l`.
* `coordRm_model` (C2): in the model, `|R_G(x,y)w|_G ≤ C t⁻³ |x|_G|y|_G|w|_G` (`t ≥ 4`). Computed per-entry
  using the frame
  `e_k` with `T e_k = unit` of `AuxJac` to keep entries polynomial in `t⁻¹, x_j`.
* `coordRiem_close` (C3): `|coordRiem P - coordRiem G| ≤ C (2t)^N e^{-ct}` entrywise, from `metric_close` at
  orders `0,1,2` (inverse metric entries `≤ t`).
* `coordRm_bound` (C4): the two combine (norms `|x|_P ≥ (4/√t)|x|_E`, `≤ 2√t |x|_E`).
* `curv_le_end` (C5): the statement of the lemma, from C1, C4, surjectivity of `df` (`endMap_localDiffeo`),
  `endMap_surj`, `r_endMap`.
-/

open scoped ContDiff ComplexConjugate Matrix Manifold
open Bundle

namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

variable (AH : AtiyahHitchinData)

noncomputable local instance : IsContinuousRiemannianBundle E4 (fun y : AH.Y ↦ TangentSpace 𝓘(ℝ, E4) y) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E4)) (n := ∞)

/-- C1 (in `AtiyahHitchinEndAuxCurvY.lean`). Curvature of `Y` at `endMap z` on the coordinate frame `df e_i`. -/
theorem curv_endMap_eq_coordRm (z : C2) (hz : AH.R₁ < sqNorm z) (i j k : Fin 4) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E4) AH.Y).curvatureTensor (AH.endMap z)
        (mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (basis i)) (mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (basis j))
        (mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (basis k)) =
      ∑ l, coordRiem (pullMetric AH.endMap) z l k i j •
        mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (basis l) :=
  curv_endMap_eq_coordRm_aux AH z hz i j k

/-- C2 (in `AtiyahHitchinEndAuxCurvMFinal.lean`). Model curvature bound in the model norm: `GTN` has the closed form
`4(t-2) I + (8/(t-2) - 4) n nᵀ`, is invariant under the unitary maps commuting with `i`, whose action is transitive on spheres;
at `(s,0)` the 24 independent components are explicit and `|Rm|² = 96/(t-2)⁶`. -/
theorem coordRm_model : ∃ C : ℝ, ∀ z : C2, 4 ≤ sqNorm z → ∀ x y w : Fin 4 → ℝ,
    Real.sqrt (normSqP GTN z (coordRm GTN z x y w)) ≤
      C * sqNorm z ^ (-3 : ℝ) * Real.sqrt (normSqP GTN z x) * Real.sqrt (normSqP GTN z y) *
        Real.sqrt (normSqP GTN z w) :=
  coordRm_model_aux

/-- C3 (in `AtiyahHitchinEndAuxCurvClose.lean`; closeness only for `t > T`, `T > R₁`, `T ≥ 4`, as for
`coordLap_close`; a uniform bound down to `t = R₁` is not available since nothing controls `P⁻¹` there). Entrywise closeness
of the Riemann components (`metric_close` at orders `0,1,2`). -/
theorem coordRiem_close : ∃ (C : ℝ) (N : ℕ) (T : ℝ), AH.R₁ < T ∧ 4 ≤ T ∧ ∀ z : C2, T < sqNorm z → ∀ l k i j,
    |coordRiem (pullMetric AH.endMap) z l k i j - coordRiem GTN z l k i j| ≤
      C * (2 * sqNorm z) ^ N * Real.exp (-AH.c * sqNorm z) :=
  coordRiem_close_aux AH

/-- C4 (from C2 and C3, in `AtiyahHitchinEndAuxCurvBound.lean`). The coordinate curvature bound for the pulled-back metric. -/
theorem coordRm_bound : ∃ R₀ Crm : ℝ, ∀ z : C2, R₀ ≤ sqNorm z → ∀ x y w : Fin 4 → ℝ,
    Real.sqrt (normSqP (pullMetric AH.endMap) z (coordRm (pullMetric AH.endMap) z x y w)) ≤
      Crm * sqNorm z ^ (-3 : ℝ) * Real.sqrt (normSqP (pullMetric AH.endMap) z x) *
        Real.sqrt (normSqP (pullMetric AH.endMap) z y) * Real.sqrt (normSqP (pullMetric AH.endMap) z w) :=
  coordRm_bound_of AH coordRm_model (coordRiem_close AH)

/-- C5 (from C4, in `AtiyahHitchinEndAuxCurvAsm.lean`; statement of `curv_le_of_end`). -/
theorem curv_le_end : ∃ R₀ Crm : ℝ, ∀ y, R₀ ≤ AH.r y → ∀ u v w : TangentSpace 𝓘(ℝ, E4) y,
    ‖(CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E4) AH.Y).curvatureTensor y u v w‖ ≤
      Crm * AH.r y ^ (-3 : ℝ) * ‖u‖ * ‖v‖ * ‖w‖ :=
  curv_le_end_of AH (coordRm_bound AH)

end EinsteinSmallDiameter.Construction.AHEndAux
