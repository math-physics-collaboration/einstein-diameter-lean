import EinsteinSmallDiameter.Existence.CoreBochner1Aux2
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann

/-!
# Bochner inequality for 1-forms on a Ricci-flat 4-manifold (stage iii)
-/

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle Filter CovariantDerivative
set_option linter.unusedSectionVars false

namespace EinsteinSmallDiameter
namespace Existence
namespace Bochner1Aux
open Construction Form4 AsdAux

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold 𝓘(ℝ, E4) ∞ M]
  [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E4) ∞ E4 (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x)]

/-- A `1`-form at a point is `⟪v, ·⟫` for a vector. -/
theorem exists_dual1' {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (f : V [⋀^Fin 1]→L[ℝ] ℝ) :
    ∃ v : V, TauCeti.alternatingFormEquiv V 1 (exteriorPower.ιMulti ℝ 1 ![v]) = f ∧
      ∀ x, f ![x] = ⟪v, x⟫_ℝ := by
  obtain ⟨φ, hφ⟩ := (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1)).surjective f
  refine ⟨(InnerProductSpace.toDual ℝ V).symm φ, ?_, ?_⟩
  · ext x
    rw [TauCeti.alternatingFormEquiv_ιMulti_apply]
    simp [← hφ]
  · intro x
    simp [← hφ]

/-- Inner product of `1`-forms in an orthonormal basis. -/
theorem inner1_eq_sum' {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (a c : V [⋀^Fin 1]→L[ℝ] ℝ) :
    TauCeti.alternatingFormInner V 1 a c = ∑ i, a ![b i] * c ![b i] := by
  obtain ⟨u, hu, hu'⟩ := exists_dual1' a
  obtain ⟨w, hw, hw'⟩ := exists_dual1' c
  have h1 : TauCeti.alternatingFormInner V 1 a c = ⟪u, w⟫_ℝ := by
    rw [← hu, ← hw, TauCeti.alternatingFormInner_alternatingFormEquiv, exteriorPower.inner_ιMulti_ιMulti]
    simp
  rw [h1]
  simp only [hu', hw']
  rw [← b.sum_inner_mul_inner u w]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (b i) w]

/-- Ricci term: if `Ric = 0` at `x`, then `Σ_a (∇²_{a,d}γ(a) - ∇²_{d,a}γ(a)) = 0`. -/
theorem ricci_term (γ : TauCeti.SmoothForm 𝓘₄ M ℝ 1) (x : M)
    (hric : (leviCivitaConnection 𝓘₄ M).ricciTensor x = 0)
    (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ x)) (d : Fin 4) :
    ∑ a, (sec1 γ x (b a) (b d) (b a) - sec1 γ x (b d) (b a) (b a)) = 0 := by
  obtain ⟨φ, hφ⟩ := (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘₄ x) ℝ (0 : Fin 1)).surjective (γ.val x)
  have hg : ∀ v, γ.val x ![v] = φ v := by intro v; simp [← hφ]
  have hcov := isMetricCompatible_leviCivitaConnection (I := 𝓘₄) (M := M)
  have h1 : ∀ a, sec1 γ x (b a) (b d) (b a) - sec1 γ x (b d) (b a) (b a) =
      -φ ((leviCivitaConnection 𝓘₄ M).curvatureTensor x (b a) (b d) (b a)) := by
    intro a
    have := secondCov_sub_swap_apply γ x (b a) (b d) ![b a]
    unfold sec1
    rw [this]
    have hu : Function.update ![b a] 0
        ((leviCivitaConnection 𝓘₄ M).curvatureTensor x (b a) (b d) (b a)) =
        ![(leviCivitaConnection 𝓘₄ M).curvatureTensor x (b a) (b d) (b a)] := by
      funext i; fin_cases i; simp
    simp [hu, hg]
  simp only [h1, Finset.sum_neg_distrib]
  have h2 : ∀ v, φ v = ∑ e, ⟪b e, v⟫_ℝ * φ (b e) := by
    intro v
    conv_lhs => rw [← b.sum_repr' v]
    rw [map_sum]
    simp
  rw [Finset.sum_congr rfl fun a _ => h2 _, Finset.sum_comm, neg_eq_zero]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [← Finset.sum_mul]
  have h3 : ∀ a, ⟪b e, (leviCivitaConnection 𝓘₄ M).curvatureTensor x (b a) (b d) (b a)⟫_ℝ =
      -⟪b a, (leviCivitaConnection 𝓘₄ M).curvatureTensor x (b a) (b d) (b e)⟫_ℝ := by
    intro a
    rw [real_inner_comm, hcov.inner_curvatureTensor_eq_neg, real_inner_comm]
  simp only [h3, Finset.sum_neg_distrib]
  have h4 := (leviCivitaConnection 𝓘₄ M).ricciTensor_eq_sum_inner x b (b d) (b e)
  rw [hric] at h4
  simp at h4
  rw [← h4]
  simp

/-- A `Fin 4`-indexed orthonormal basis of every tangent space. -/
noncomputable def onb4 (o : TauCeti.Manifold.Orientation 𝓘₄ M (Fin 4)) (y : M) :
    OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ y) :=
  (stdOrthonormalBasis ℝ (TangentSpace 𝓘₄ y)).reindex (finCongr (o.fact_finrank_tangentSpace y).out)

/-- **Bochner inequality for `1`-forms on a Ricci-flat 4-manifold**:
`-2⟨Δ^Hγ, γ⟩ ≤ Δ|γ|²`. -/
theorem hodgeBochner_gen (o : TauCeti.Manifold.Orientation 𝓘₄ M (Fin 4))
    (hric : ∀ y, (leviCivitaConnection 𝓘₄ M).ricciTensor y = 0)
    (γ : TauCeti.SmoothForm 𝓘₄ M ℝ 1) (y : M) :
    -2 * TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 1
        ((TauCeti.SmoothForm.hodgeLaplacian o (show 1 + 3 = 4 by norm_num) γ).val y) (γ.val y) ≤
      TauCeti.Manifold.laplaceBeltrami 𝓘₄
        (fun z => TauCeti.alternatingFormInner (TangentSpace 𝓘₄ z) 1 (γ.val z) (γ.val z)) y := by
  set F : M → ℝ := fun z => TauCeti.alternatingFormInner (TangentSpace 𝓘₄ z) 1 (γ.val z) (γ.val z)
    with hFdef
  have hF : ∀ z, ∃ b' : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ z), F z = frameSq1 γ z b' :=
    fun z => ⟨onb4 o z, (frameSq1_eq_inner γ z _).symm⟩
  have hFs : ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ F :=
    TauCeti.IsSmoothForm.contMDiff_alternatingFormInner (I := 𝓘₄) (n := ∞) γ.property γ.property
  set b := onb4 o y with hb
  have hL := laplace_gen1 γ hF hFs y b
  have hlap : ∀ d, (TauCeti.SmoothForm.hodgeLaplacian o (show 1 + 3 = 4 by norm_num) γ).val y ![b d] =
      -∑ c, sec1 γ y (b c) (b c) (b d) := by
    intro d
    rw [hodgeLap_frame, ricci_term γ y (hric y) b d, add_zero]
  rw [hL, inner1_eq_sum' b]
  simp only [hlap]
  have h0 : 0 ≤ ∑ c, ∑ a, (covForm γ.val y (b c) ![b a]) ^ 2 :=
    Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun a _ => sq_nonneg _
  have key : ∑ d, -2 * ((-∑ c, sec1 γ y (b c) (b c) (b d)) * γ.val y ![b d]) =
      2 * ∑ a, γ.val y ![b a] * ∑ c, sec1 γ y (b c) (b c) (b a) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [Finset.mul_sum, key]
  linarith [h0]

end Bochner1Aux
end Existence
end EinsteinSmallDiameter
