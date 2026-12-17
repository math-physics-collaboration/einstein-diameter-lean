import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxCurvY
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxCurvDef

open scoped ContDiff ComplexConjugate Matrix Manifold
open Bundle TopologicalSpace

/-!
# Assembly of `curv_le_end` from the coordinate bound (helper file for `curv_le_of_end`)

`curv_le_end_of`: if `|coordRm P z x y w|_P ≤ Crm t^{-3} |x|_P |y|_P |w|_P` (`P = pullMetric endMap`, `t ≥ R₀`), then
`|R(u,v)w| ≤ Crm r^{-3} |u||v||w|` on `Y`: every tangent vector is `d endMap` of a vector `vecC x` (`df_surj`),
`R(df vecC x, df vecC y)(df vecC w) = df vecC (coordRm P z x y w)` (trilinearity and `curv_endMap_eq_coordRm_aux`), and
`‖df vecC c‖ = √(normSqP P z c)` (`norm_df_vecC`).
-/

noncomputable section
namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

/-- The vector of `ℂ²` with coordinates `c`. -/
def vecC (c : Fin 4 → ℝ) : C2 := ∑ a, c a • basis a

theorem vecC_ucoord (ξ : C2) : vecC (fun a => ucoord a ξ) = ξ := by
  unfold vecC
  conv_rhs => rw [expand_basis ξ]
  simp only [ucoordCLM_apply]

/-- Trilinear expansion (instances left generic). -/
theorem trilin_expand {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T : X →ₗ[ℝ] X →ₗ[ℝ] X →ₗ[ℝ] X) (a b d : Fin 4 → X) (x y w : Fin 4 → ℝ) :
    T (∑ i, x i • a i) (∑ j, y j • b j) (∑ k, w k • d k) =
      ∑ i, ∑ j, ∑ k, (x i * y j * w k) • T (a i) (b j) (d k) := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul]
  have hc : ∀ i j k : Fin 4, w k * (y j * x i) = x i * y j * w k := fun i j k => by ring
  simp only [hc]
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => Finset.sum_comm) ?_
  exact Finset.sum_comm

/-- `normSqP` in the order `c a * c b * P`. -/
theorem normSqP_eq (P : C2 → Fin 4 → Fin 4 → ℝ) (z : C2) (c : Fin 4 → ℝ) :
    normSqP P z c = ∑ a, ∑ b, c a * c b * P z a b := by
  unfold normSqP
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

variable (AH : AtiyahHitchinData)

noncomputable local instance : IsContinuousRiemannianBundle E4 (fun y : AH.Y ↦ TangentSpace 𝓘(ℝ, E4) y) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E4)) (n := ∞)

/-- The norm of `df` of the vector with coordinates `c` is the `P`-norm of `c`. -/
theorem norm_df_vecC (z : C2) (c : Fin 4 → ℝ) :
    ‖mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (vecC c)‖ =
      Real.sqrt (normSqP (pullMetric AH.endMap) z c) := by
  have h1 : mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (vecC c) =
      ∑ a, c a • mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (basis a) := clm_expand _ _ _
  rw [norm_eq_sqrt_real_inner, h1, inner_sum_gen (W := TangentSpace 𝓘(ℝ, E4) (AH.endMap z))
    (fun a => mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (basis a)) c c, normSqP_eq]
  rfl

/-- `d endMap` is onto. -/
theorem df_surj (z : C2) (hz : AH.R₁ < sqNorm z) (u : TangentSpace 𝓘(ℝ, E4) (AH.endMap z)) :
    ∃ ξ : C2, mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z ξ = u := by
  obtain ⟨e, he⟩ := endS_mfderiv_invertible AH ⟨z, hz⟩
  refine ⟨(e.symm u : C2), ?_⟩
  have := mfderiv_endS_apply AH ⟨z, hz⟩ (e.symm u)
  rw [← this, ← he]
  exact e.apply_symm_apply u


set_option maxHeartbeats 800000 in
/-- C5 from C4. -/
theorem curv_le_end_of
    (hC4 : ∃ R₀ Crm : ℝ, ∀ z : C2, R₀ ≤ sqNorm z → ∀ x y w : Fin 4 → ℝ,
      Real.sqrt (normSqP (pullMetric AH.endMap) z (coordRm (pullMetric AH.endMap) z x y w)) ≤
        Crm * sqNorm z ^ (-3 : ℝ) * Real.sqrt (normSqP (pullMetric AH.endMap) z x) *
          Real.sqrt (normSqP (pullMetric AH.endMap) z y) * Real.sqrt (normSqP (pullMetric AH.endMap) z w)) :
    ∃ R₀ Crm : ℝ, ∀ y, R₀ ≤ AH.r y → ∀ u v w : TangentSpace 𝓘(ℝ, E4) y,
      ‖(CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E4) AH.Y).curvatureTensor y u v w‖ ≤
        Crm * AH.r y ^ (-3 : ℝ) * ‖u‖ * ‖v‖ * ‖w‖ := by
  obtain ⟨R0, Crm, h⟩ := hC4
  refine ⟨max R0 (AH.R₁ + 1), Crm, fun y hy u v w => ?_⟩
  have hy1 : AH.R₁ < AH.r y := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hy)
  obtain ⟨z, hz, rfl⟩ := AH.endMap_surj y hy1
  rw [AH.r_endMap z hz] at hy ⊢
  obtain ⟨ξu, rfl⟩ := df_surj AH z hz u
  obtain ⟨ξv, rfl⟩ := df_surj AH z hz v
  obtain ⟨ξw, rfl⟩ := df_surj AH z hz w
  obtain ⟨x, rfl⟩ : ∃ x, ξu = vecC x := ⟨_, (vecC_ucoord ξu).symm⟩
  obtain ⟨y', rfl⟩ : ∃ x, ξv = vecC x := ⟨_, (vecC_ucoord ξv).symm⟩
  obtain ⟨w', rfl⟩ : ∃ x, ξw = vecC x := ⟨_, (vecC_ucoord ξw).symm⟩
  have hR : (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E4) AH.Y).curvatureTensor (AH.endMap z)
      (mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (vecC x))
      (mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (vecC y'))
      (mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (vecC w')) =
      mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (vecC (coordRm (pullMetric AH.endMap) z x y' w')) := by
    have ex (c : Fin 4 → ℝ) : mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (vecC c) =
        ∑ a, c a • mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (basis a) := clm_expand _ _ _
    have key := trilin_expand ((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E4) AH.Y).curvatureTensor
      (AH.endMap z)) (fun a => mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (basis a))
      (fun a => mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (basis a))
      (fun a => mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (basis a)) x y' w'
    rw [ex x, ex y', ex w', ex (coordRm (pullMetric AH.endMap) z x y' w')]
    refine key.trans ?_
    simp only [curv_endMap_eq_coordRm_aux AH z hz, Finset.smul_sum, smul_smul]
    simp only [coordRm, Finset.sum_smul]
    symm
    refine Eq.trans Finset.sum_comm (Finset.sum_congr rfl fun i _ => ?_)
    refine Eq.trans Finset.sum_comm (Finset.sum_congr rfl fun j _ => ?_)
    refine Eq.trans Finset.sum_comm (Finset.sum_congr rfl fun k _ => ?_)
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    ring
  rw [hR, norm_df_vecC, norm_df_vecC, norm_df_vecC, norm_df_vecC]
  exact h z (le_trans (le_max_left _ _) hy) x y' w'

end EinsteinSmallDiameter.Construction.AHEndAux
