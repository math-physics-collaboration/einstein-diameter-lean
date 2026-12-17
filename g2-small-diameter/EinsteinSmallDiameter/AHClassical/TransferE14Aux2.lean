import EinsteinSmallDiameter.AHClassical.ToDataDefs
import EinsteinSmallDiameter.AHClassical.TransferE14Aux1
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# Lemma E14: the handedness `I₀I₁ = −I₂` extends from the principal set to `Y`

Near `y₀`, take the coordinate frame `frm Q y₀` of the tangent trivialization at `y₀` (smooth on its base set
`U`). With `G = (⟨f_i, f_j⟩)` and `A_k = (W_k(f_i, f_j))`, both continuous on `U` (`gram_contOn`, `form_contOn`),
the matrix `hand = A₁ · adj G · A₀ + det G · A₂` is continuous on `U` (`hand_contOn`); by the linear algebra of
`TransferE14Aux1` (with E15, `Iop_spec_aux`) it vanishes exactly where the handedness holds. It vanishes on the
dense subset `U ∩ {r > π}`, hence at `y₀`.
-/

open scoped ContDiff Manifold
open Bundle

namespace EinsteinSmallDiameter.AHClassical.TransferE14Aux2

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (Q : AtiyahHitchinClassical)

/-- The tangent trivialization at `y₀`. -/
noncomputable abbrev triv (y₀ : Q.Y) := trivializationAt E4 (TangentSpace 𝓘₄ : Q.Y → Type) y₀

/-- The local coordinate frame near `y₀`. -/
noncomputable def frm (y₀ : Q.Y) : Fin (Module.finrank ℝ E4) → (y : Q.Y) → TangentSpace 𝓘₄ y :=
  (triv Q y₀).localFrame (Module.finBasis ℝ E4)

theorem frm_smooth (y₀ : Q.Y) (i : Fin (Module.finrank ℝ E4)) :
    ContMDiffOn 𝓘₄ 𝓘(ℝ, E4).tangent ∞ (fun y ↦ TotalSpace.mk' E4 y (frm Q y₀ i y)) (triv Q y₀).baseSet :=
  (triv Q y₀).contMDiffOn_localFrame_baseSet ∞ _ i

theorem gram_contOn (y₀ : Q.Y) (i j : Fin (Module.finrank ℝ E4)) :
    ContinuousOn (fun y ↦ @inner ℝ (TangentSpace 𝓘₄ y) _ (frm Q y₀ i y) (frm Q y₀ j y))
      (triv Q y₀).baseSet :=
  ((frm_smooth Q y₀ i).inner_bundle (frm_smooth Q y₀ j)).continuousOn

theorem form_contOn (y₀ : Q.Y) (om : TauCeti.SmoothForm 𝓘₄ Q.Y ℝ 2) (i j : Fin (Module.finrank ℝ E4)) :
    ContinuousOn (fun y ↦ om.val y ![frm Q y₀ i y, frm Q y₀ j y]) (triv Q y₀).baseSet := by
  intro y hy
  have hU := ((frm_smooth Q y₀ i) y hy).contMDiffAt ((triv Q y₀).open_baseSet.mem_nhds hy)
  have hW := ((frm_smooth Q y₀ j) y hy).contMDiffAt ((triv Q y₀).open_baseSet.mem_nhds hy)
  have h := TauCeti.SmoothBundleForm.contMDiffAt_eval₂ (n := ∞) (b := id) om hU hW
  have hc := ((continuous_snd.comp (Bundle.Trivial.homeomorphProd Q.Y ℝ).continuous).continuousAt).comp
    h.continuousAt
  exact hc.continuousWithinAt

open TransferE14Aux1 in
/-- The inverse-free handedness matrix of the triple in the frame `frm Q y₀` at `y`. -/
noncomputable def hand (y₀ y : Q.Y) : Matrix (Fin (Module.finrank ℝ E4)) (Fin (Module.finrank ℝ E4)) ℝ :=
  handMat (Matrix.of fun i j ↦ @inner ℝ (TangentSpace 𝓘₄ y) _ (frm Q y₀ i y) (frm Q y₀ j y))
    (Matrix.of fun i j ↦ (Wcl Q 0).val y ![frm Q y₀ i y, frm Q y₀ j y])
    (Matrix.of fun i j ↦ (Wcl Q 1).val y ![frm Q y₀ i y, frm Q y₀ j y])
    (Matrix.of fun i j ↦ (Wcl Q 2).val y ![frm Q y₀ i y, frm Q y₀ j y])

theorem hand_contOn (y₀ : Q.Y) : ContinuousOn (hand Q y₀) (triv Q y₀).baseSet := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hG : Continuous fun p : (triv Q y₀).baseSet ↦ (Matrix.of fun i j ↦
      @inner ℝ (TangentSpace 𝓘₄ (p : Q.Y)) _ (frm Q y₀ i p) (frm Q y₀ j p)) :=
    continuous_matrix fun i j ↦ (gram_contOn Q y₀ i j).domRestrict
  have hA : ∀ k : Fin 3, Continuous fun p : (triv Q y₀).baseSet ↦ (Matrix.of fun i j ↦
      (Wcl Q k).val p ![frm Q y₀ i p, frm Q y₀ j p]) :=
    fun k ↦ continuous_matrix fun i j ↦ (form_contOn Q y₀ (Wcl Q k) i j).domRestrict
  exact (((hA 1).matrix_mul hG.matrix_adjugate).matrix_mul (hA 0)).add (hG.matrix_det.smul (hA 2))

open TransferE14Aux1 in
/-- At a point of the trivialization's base set, `hand` is `handMat` of the basis `basisAt` and the operators
`Iop W_k` (given lemma E15). -/
theorem hand_eq
    (hspec : ∀ {y : Q.Y} (β : TangentSpace 𝓘₄ y [⋀^Fin 2]→L[ℝ] ℝ) (u v : TangentSpace 𝓘₄ y),
      β ![u, v] = @inner ℝ (TangentSpace 𝓘₄ y) _ (Iop Q β u) v)
    (y₀ y : Q.Y) (hy : y ∈ (triv Q y₀).baseSet) :
    hand Q y₀ y = handMat (Matrix.gram ℝ ⇑((triv Q y₀).basisAt (Module.finBasis ℝ E4) hy))
      (opMat (Iop Q ((Wcl Q 0).val y)) ⇑((triv Q y₀).basisAt (Module.finBasis ℝ E4) hy))
      (opMat (Iop Q ((Wcl Q 1).val y)) ⇑((triv Q y₀).basisAt (Module.finBasis ℝ E4) hy))
      (opMat (Iop Q ((Wcl Q 2).val y)) ⇑((triv Q y₀).basisAt (Module.finBasis ℝ E4) hy)) := by
  unfold hand
  congr 1 <;> ext i j <;>
    simp only [Matrix.of_apply, Matrix.gram_apply, opMat, frm,
      Bundle.Trivialization.localFrame_apply_of_mem_baseSet _ _ hy, hspec]

open TransferE14Aux1 in
/-- **E14**, from lemma E15 (`hspec`): the handedness at the principal points extends to `Y`. -/
theorem I_quat_of_principal'
    (hspec : ∀ {y : Q.Y} (β : TangentSpace 𝓘₄ y [⋀^Fin 2]→L[ℝ] ℝ) (u v : TangentSpace 𝓘₄ y),
      β ![u, v] = @inner ℝ (TangentSpace 𝓘₄ y) _ (Iop Q β u) v)
    (h : ∀ y, Real.pi < Q.r y →
      (Iop Q ((Wcl Q 0).val y)).comp (Iop Q ((Wcl Q 1).val y)) = -Iop Q ((Wcl Q 2).val y)) :
    ∀ y, (Iop Q ((Wcl Q 0).val y)).comp (Iop Q ((Wcl Q 1).val y)) = -Iop Q ((Wcl Q 2).val y) := by
  intro y₀
  have hy₀ : y₀ ∈ (triv Q y₀).baseSet := FiberBundle.mem_baseSet_trivializationAt' y₀
  have hzero : Set.EqOn (hand Q y₀) 0 (triv Q y₀).baseSet := by
    refine Set.EqOn.of_subset_closure (s := (triv Q y₀).baseSet ∩ {y | Real.pi < Q.r y}) ?_
      (hand_contOn Q y₀) continuousOn_const Set.inter_subset_left
      (Q.principal_dense.open_subset_closure_inter (triv Q y₀).open_baseSet)
    rintro y ⟨hyU, hyP⟩
    rw [hand_eq Q hspec y₀ y hyU]
    exact handMat_eq_zero _ _ _ _ (h y hyP)
  have h0 := hzero hy₀
  rw [hand_eq Q hspec y₀ y₀ hy₀] at h0
  exact comp_eq_neg_of_handMat _ _ _ _ h0

/-- Lemma E15 for this file's use: `β(u, v) = ⟨Iop β u, v⟩` (expand `v` in the orthonormal basis). -/
theorem Iop_spec_aux {y : Q.Y} (β : TangentSpace 𝓘₄ y [⋀^Fin 2]→L[ℝ] ℝ) (u v : TangentSpace 𝓘₄ y) :
    β ![u, v] = @inner ℝ (TangentSpace 𝓘₄ y) _ (Iop Q β u) v := by
  set e := stdOrthonormalBasis ℝ (TangentSpace 𝓘₄ y)
  have hlin : ∀ w, β ![u, w] = (β.toContinuousMultilinearMap.toContinuousLinearMap ![u, 0] 1) w := by
    intro w
    simp only [ContinuousMultilinearMap.toContinuousLinearMap_apply]
    exact congrArg (fun m ↦ β m) (by funext i; fin_cases i <;> rfl)
  have hlin0 : ∀ w, (β.toContinuousMultilinearMap.toContinuousLinearMap ![0, w] 0) u = β ![u, w] := by
    intro w
    simp only [ContinuousMultilinearMap.toContinuousLinearMap_apply]
    exact congrArg (fun m ↦ β m) (by funext i; fin_cases i <;> rfl)
  unfold Iop
  rw [ContinuousLinearMap.sum_apply, sum_inner]
  conv_lhs => rw [← e.sum_repr' v, hlin, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, real_inner_smul_left, map_smul, smul_eq_mul, ← hlin, hlin0,
    mul_comm]

/-- **E14**, self-contained (E15 proved above as `Iop_spec_aux`). -/
theorem I_quat_of_principal''
    (h : ∀ y, Real.pi < Q.r y →
      (Iop Q ((Wcl Q 0).val y)).comp (Iop Q ((Wcl Q 1).val y)) = -Iop Q ((Wcl Q 2).val y)) :
    ∀ y, (Iop Q ((Wcl Q 0).val y)).comp (Iop Q ((Wcl Q 1).val y)) = -Iop Q ((Wcl Q 2).val y) :=
  I_quat_of_principal' Q (fun β u v ↦ Iop_spec_aux Q β u v) h

end EinsteinSmallDiameter.AHClassical.TransferE14Aux2
