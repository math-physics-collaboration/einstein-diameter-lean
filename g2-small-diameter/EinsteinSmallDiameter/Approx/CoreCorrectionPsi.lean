import EinsteinSmallDiameter.Construction.AtiyahHitchinEndCoreY
import EinsteinSmallDiameter.Construction.AHRicciFlat
import EinsteinSmallDiameter.Approx.CoreCorrectionAux
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ExteriorDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Dual
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Wedge
import TauCeti.Analysis.InnerProductSpace.Comass

/-!
# Decomposition of `exists_Psi` (the core-structure lemma, (Y3))

`exists_Psi'` is the statement of `Approx.exists_Psi` (`CoreCorrectionParts.lean`), with `formNormY`
unfolded (so that this file does not import `CoreCorrectionParts`; there
`exists_Psi := exists_Psi' AH` closes the lemma, `formNormY` being a definition).

Key simplification: for the Killing field `ξ = ξ₀` and the self-dual `W = W₁`, `⋆ι_ξW = −ξ^♭∧W`, so
`Ψ = ⋆(ι_ξW)` is `Ψ = −ξ^♭ ∧ W₁`; no Hodge star is needed. Then `dΨ = −dξ^♭∧W₁ = −2 vol_Y = −W₁∧W₁`
(`dW₁ = 0`).

Sub-lemmas (all in `PsiParts`):
* `xiFlat_smooth`   — `ξ^♭ = ⟨ξ₀, ·⟩` is a smooth 1-form;
* `xiFlat_d`        — `dξ^♭(u,v) = 2⟨∇_uξ₀, v⟩` (Killing, torsion-free);
* `xiFlat_dwedge`   — `dξ^♭ ∧ W₁ = 2 vol_Y` (algebra from `xi0_derivation`, adapted frame);
* `W_opNorm_le`     — `‖W_i‖ ≤ 1`;
* `xi_growth`       — `|ξ₀| ≤ C(1 + r)`.
-/

open scoped ContDiff Manifold InnerProductSpace
open Bundle

namespace EinsteinSmallDiameter
namespace Approx
namespace PsiParts

open Construction AHEndFacts

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (AH : AtiyahHitchinData)

/-- `ξ₀^♭ = ⟨ξ₀, ·⟩`, the metric dual 1-form of the generator of the rotations about the first axis. -/
noncomputable def xiFlat : TauCeti.RoughForm 𝓘₄ AH.Y ℝ 1 := fun y ↦
  ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘₄ y) ℝ (0 : Fin 1) (innerSL ℝ (xi AH 0 y))

/-- **Lemma.** `ξ₀^♭` is a smooth 1-form (`xi_smooth`, smooth metric). -/
theorem xiFlat_smooth : TauCeti.IsSmoothForm 𝓘₄ ∞ (xiFlat AH) := by
  refine (TauCeti.isSmoothForm_ofSubsingleton_iff (F := ℝ)
    (α := fun y => innerSL ℝ (xi AH 0 y))).2 ?_
  intro x
  exact ContMDiffWithinAt.innerSL_bundle (I := 𝓘₄) (F := E4) (V := fun x : AH.Y ↦ TangentSpace 𝓘₄ x) (xi_smooth AH 0 x)

/-- **Lemma.** `dξ₀^♭(u,v) = 2⟨∇_uξ₀, v⟩`: `dα(u,v) = (∇_uα)(v) − (∇_vα)(u)` for the torsion-free
Levi-Civita connection, `∇_u(ξ^♭) = (∇_uξ)^♭` by metric compatibility, and `∇ξ` skew (`xi_killing`). -/
theorem xiFlat_d (y : AH.Y) (u v : TangentSpace 𝓘₄ y) :
    TauCeti.mextDeriv (xiFlat AH) y ![u, v] =
      2 * @inner ℝ (TangentSpace 𝓘₄ y) _ (nablaXi AH 0 y u) v := by
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection (M := AH.Y) 𝓘₄
  have ht := CovariantDerivative.torsion_leviCivitaConnection_eq_zero (M := AH.Y) 𝓘₄
  have hsm : MDifferentiableAt 𝓘₄ (𝓘(ℝ, E4).prod 𝓘(ℝ, E4 →L[ℝ] ℝ))
      (fun y : AH.Y => (TotalSpace.mk' (E4 →L[ℝ] ℝ) (E := fun x : AH.Y => TangentSpace 𝓘₄ x →L[ℝ] ℝ) y (innerSL ℝ (xi AH 0 y)))) y :=
    (ContMDiffWithinAt.innerSL_bundle (I := 𝓘₄) (F := E4) (V := fun x : AH.Y ↦ TangentSpace 𝓘₄ x)
      (xi_smooth AH 0 y)).mdifferentiableWithinAt (by simp)
  have h := CovariantDerivative.mextDeriv_ofSubsingleton_of_torsion_eq_zero
    (CovariantDerivative.leviCivitaConnection 𝓘₄ AH.Y) (x := y) (α := fun y => innerSL ℝ (xi AH 0 y)) (congrFun ht y) hsm u v
  have hxs : MDifferentiableAt 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, E4)) (fun y : AH.Y => TotalSpace.mk' E4 (E := fun x : AH.Y => TangentSpace 𝓘₄ x) y (xi AH 0 y)) y := ((xi_smooth AH 0 y).mdifferentiableAt (by simp))
  unfold xiFlat
  rw [h, hcov.hom_trivial_innerSL hxs u, hcov.hom_trivial_innerSL hxs v]
  have hk := xi_killing AH 0 y u v
  simp only [innerSL_apply_apply]
  unfold nablaXi at hk ⊢
  linarith [real_inner_comm (CovariantDerivative.leviCivitaConnection 𝓘₄ AH.Y (xi AH 0) y v) u]

/-- A form of top degree is determined by its value on an orthonormal basis. -/
theorem alt_eq_of_basis_psi {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
    (F : OrthonormalBasis (Fin n) ℝ V) (a b : V [⋀^Fin n]→L[ℝ] ℝ)
    (h : a (fun k => F k) = b (fun k => F k)) : a = b := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  have h1 := a.toAlternatingMap.eq_smul_basis_det F.toBasis
  have h2 := b.toAlternatingMap.eq_smul_basis_det F.toBasis
  have hb : (⇑F.toBasis) = fun k => F k := by funext k; simp
  rw [hb] at h1 h2
  rw [h1, h2]
  have : a.toAlternatingMap (fun k => F k) = b.toAlternatingMap (fun k => F k) := h
  rw [this]

/-- The wedge of two rough 2-forms on a 4-frame, in the six components. -/
theorem wedge22_rough (φ ψ : TauCeti.RoughForm 𝓘₄ AH.Y ℝ 2) (y : AH.Y)
    (b : Fin 4 → TangentSpace 𝓘₄ y) :
    (φ.wedge ψ) y (fun k : Fin (2 + 2) => b k) =
      φ y ![b 0, b 1] * ψ y ![b 2, b 3] + φ y ![b 2, b 3] * ψ y ![b 0, b 1] -
        φ y ![b 0, b 2] * ψ y ![b 1, b 3] - φ y ![b 1, b 3] * ψ y ![b 0, b 2] +
        φ y ![b 0, b 3] * ψ y ![b 1, b 2] + φ y ![b 1, b 2] * ψ y ![b 0, b 3] := by
  rw [TauCeti.RoughForm.wedge_apply]
  have c1 : ∀ σ : Equiv.Perm (Fin (2 + 2)),
      (fun k : Fin 2 => b (σ (Fin.castAdd 2 k))) = ![b (σ 0), b (σ 1)] := by
    intro σ; funext k; fin_cases k <;> rfl
  have c2 : ∀ σ : Equiv.Perm (Fin (2 + 2)),
      (fun k : Fin 2 => b (σ (Fin.natAdd 2 k))) = ![b (σ 2), b (σ 3)] := by
    intro σ; funext k; fin_cases k <;> rfl
  simp only [c1, c2]
  have := Construction.AHRicciFlatAux1.wedge22_sum (φ y) (ψ y) b
  simp only [Units.smul_def, zsmul_eq_mul] at this ⊢
  rw [smul_eq_mul, Nat.factorial, Nat.factorial]
  rw [this]
  push_cast
  ring


/-- **Lemma (the constant `2` of (Y3)).** `dξ₀^♭ ∧ W₁ = 2 vol_Y` (`= W₁∧W₁`): in the adapted frame
`F` (`W₀(F₀,F₁) = 1`, `W₀(F₂,F₃) = −1`, ...) the identity reduces to `⟨BF₀,F₁⟩ − ⟨BF₂,F₃⟩ = 1` for the skew
`B = ∇ξ₀`, which follows from `xi0_derivation` (`[I₁, B] = I₂`; `tr(I₀B) = −2`). -/
theorem xiFlat_dwedge (y : AH.Y) :
    TauCeti.RoughForm.wedge (TauCeti.mextDeriv (xiFlat AH)) (AH.W 0).val y =
      (2 : ℝ) • TauCeti.riemannianVolumeForm AH.orientation y := by
  obtain ⟨F, hF⟩ := AHRicciFlat.adapted_frame AH y
  have w : ∀ i a b, (AH.W i).val y ![F a, F b] = Existence.CoreRicciFlatAux.Jstd i a b := hF
  refine alt_eq_of_basis_psi F _ _ ?_
  -- the volume form on the frame
  have hvol : TauCeti.riemannianVolumeForm AH.orientation y (fun k : Fin 4 => F k) = -1 := by
    have e := wedge22_rough AH (AH.W 0).val (AH.W 0).val y F
    have e2 : (TauCeti.RoughForm.wedge (AH.W 0).val (AH.W 0).val) y = (TauCeti.SmoothForm.wedge (AH.W 0) (AH.W 0)).val y := by
      rw [← TauCeti.SmoothForm.coe_wedge]
    rw [e2, AH.W_wedge 0 0 y] at e
    simp only [ite_true, ContinuousAlternatingMap.smul_apply, smul_eq_mul] at e
    generalize TauCeti.riemannianVolumeForm AH.orientation y (fun k : Fin (2 + 2) => F k) = vF at e ⊢
    simp only [w, Existence.CoreRicciFlatAux.Jstd] at e
    simp at e
    linarith
  -- the key relation  ⟨B F0, F1⟩ - ⟨B F2, F3⟩ = 1
  set B := nablaXi AH 0 y with hB
  have hI : ∀ a, AH.I 1 y (F a) = ∑ i, Existence.CoreRicciFlatAux.Jstd 1 a i • F i := by
    intro a
    conv_lhs => rw [← F.sum_repr' (AH.I 1 y (F a))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm, ← AH.W_eq_inner, w]
  have hI0 : AH.I 1 y (F 0) = F 2 := by
    rw [hI]; simp [Fin.sum_univ_four, Existence.CoreRicciFlatAux.Jstd]
  have hI3 : AH.I 1 y (F 3) = -F 1 := by
    rw [hI]; simp [Fin.sum_univ_four, Existence.CoreRicciFlatAux.Jstd]
  have hskew := (AHRicciFlat.quat_facts AH y).1 1
  have hk := xi_killing AH 0 y (F 2) (F 3)
  have hd := xi0_derivation AH y (F 0) (F 3)
  have w23 : (AH.W 2).val y ![F 0, F 3] = 1 := by
    have := w 2 0 3; simpa [Existence.CoreRicciFlatAux.Jstd] using this
  rw [w23, AH.W_eq_inner, AH.W_eq_inner, hI0, hskew (B (F 0)) (F 3), hI3] at hd
  simp only [inner_neg_left, neg_neg] at hd
  -- evaluate the left side
  have e := wedge22_rough AH (TauCeti.mextDeriv (xiFlat AH)) (AH.W 0).val y F
  have a01 := xiFlat_d AH y (F 0) (F 1)
  have a23 := xiFlat_d AH y (F 2) (F 3)
  rw [show (fun k : Fin 4 => F k) = (fun k : Fin (2 + 2) => F k) from rfl, e]
  simp only [w, Existence.CoreRicciFlatAux.Jstd]
  simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] at *
  rw [a01, a23, ContinuousAlternatingMap.smul_apply, hvol]
  have hc := real_inner_comm (F 1) (B (F 0))
  rw [← hB] at a01 a23 hk hd ⊢
  simp only [smul_eq_mul]
  linarith

/-- **Lemma.** The operator norm of `W_i` at a point is at most `1`: `|W_i(u,v)| = |⟨I_i u, v⟩| ≤ |u||v|`
(`I_isometry`). -/
theorem W_opNorm_le (i : Fin 3) (y : AH.Y) : ‖(AH.W i).val y‖ ≤ 1 := by
  refine ContinuousAlternatingMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  have hv : v = ![v 0, v 1] := by ext k; fin_cases k <;> rfl
  rw [hv]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  rw [AH.W_eq_inner i y]
  calc ‖@inner ℝ (TangentSpace 𝓘₄ y) _ (AH.I i y (v 0)) (v 1)‖
      ≤ ‖AH.I i y (v 0)‖ * ‖v 1‖ := norm_inner_le_norm _ _
    _ = ‖v 0‖ * ‖v 1‖ := by rw [I_isometry AH i y]

/-- **(Y3) growth; proved here from `CoreCorrectionAux.xi_growth`.** `|ξ₀|_{g_Y} ≤ C(1 + r)`: on `{r ≤ R}` compactness, on the end
`ξ₀(endMap z) = d endMap (Z z)` for the generator `Z` of `SU(2)` (`endMap_rot`), `metric_close` at order `0`,
and `g_TN(Zz, Zz) ≤ C|z|⁴`. -/
theorem xi_growth : ∃ C : ℝ, ∀ y : AH.Y, ‖xi AH 0 y‖ ≤ C * (1 + AH.r y) := by
  obtain ⟨C, _, h⟩ := CoreCorrectionAux.xi_growth AH
  exact ⟨C, fun y => h 0 y⟩

end PsiParts

/-- **`exists_Psi` from its parts** (statement of `Approx.exists_Psi`, with `formNormY` unfolded). -/
theorem exists_Psi' (AH : Construction.AtiyahHitchinData) :
    ∃ (C : ℝ) (Ψ : TauCeti.RoughForm 𝓘(ℝ, Construction.E4) AH.Y ℝ 3),
      TauCeti.IsSmoothForm 𝓘(ℝ, Construction.E4) ∞ Ψ ∧
      (∀ y, TauCeti.mextDeriv Ψ y = -(TauCeti.SmoothForm.wedge (AH.W 0) (AH.W 0)).val y) ∧
      ∀ y, Real.sqrt (TauCeti.alternatingFormInner (TangentSpace 𝓘(ℝ, Construction.E4) y) 3 (Ψ y) (Ψ y)) ≤
        C * (1 + AH.r y) := by
  obtain ⟨Cξ, hCξ⟩ := PsiParts.xi_growth AH
  refine ⟨2 * Cξ, -(TauCeti.RoughForm.wedge (PsiParts.xiFlat AH) (AH.W 0).val), ?_, ?_, ?_⟩
  · exact ((PsiParts.xiFlat_smooth AH).wedge (AH.W 0).isSmoothForm).neg
  · intro y
    have hc : TauCeti.mextDeriv (AH.W 0).val = 0 := by
      have := congrArg (fun β => β.val) (AH.W_closed 0)
      exact this
    have hW : TauCeti.RoughForm.wedge (AH.W 0).val (AH.W 0).val y =
        (TauCeti.SmoothForm.wedge (AH.W 0) (AH.W 0)).val y := by
      rw [← TauCeti.SmoothForm.coe_wedge]
    apply ContinuousAlternatingMap.ext; intro v
    rw [TauCeti.mextDeriv_neg]
    simp only [Pi.neg_apply, ContinuousAlternatingMap.neg_apply]
    have hmd := TauCeti.mextDeriv_wedge (x := y) ((PsiParts.xiFlat_smooth AH).contMDiff.mdifferentiableAt (by simp))
      ((AH.W 0).mdifferentiableAt y) v
    rw [hmd, hc, PsiParts.xiFlat_dwedge AH y]
    rw [AH.W_wedge 0 0 y]
    simp [TauCeti.RoughForm.wedge_zero_right]
  · intro y
    have hw : (TauCeti.RoughForm.wedge (PsiParts.xiFlat AH) (AH.W 0).val) y =
        ContinuousAlternatingMap.wedge (PsiParts.xiFlat AH y) ((AH.W 0).val y) := by
      rw [TauCeti.RoughForm.wedge_def, TauCeti.RoughForm.wedgeWith_apply',
        ← ContinuousAlternatingMap.wedge_def]
    set a := (TauCeti.RoughForm.wedge (PsiParts.xiFlat AH) (AH.W 0).val) y with ha
    have hneg : TauCeti.alternatingFormInner (TangentSpace 𝓘(ℝ, Construction.E4) y) 3
        ((-(TauCeti.RoughForm.wedge (PsiParts.xiFlat AH) (AH.W 0).val)) y)
        ((-(TauCeti.RoughForm.wedge (PsiParts.xiFlat AH) (AH.W 0).val)) y) =
        TauCeti.alternatingFormInner (TangentSpace 𝓘(ℝ, Construction.E4) y) 3 a a := by
      simp [ha]
    rw [hneg]
    have h1 := ContinuousAlternatingMap.sqrt_alternatingFormInner_self_le (E := TangentSpace 𝓘(ℝ, Construction.E4) y) (k := 3) a
    have h2 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Construction.E4) y) = 4 := by
      show Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4; simp
    rw [h2] at h1
    have h3 : √((Nat.choose 4 3 : ℕ) : ℝ) = 2 := by
      rw [show ((Nat.choose 4 3 : ℕ) : ℝ) = 2 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [h3] at h1
    have h4 : ‖a‖ ≤ ‖Construction.AHEndFacts.xi AH 0 y‖ := by
      rw [hw]
      refine (ContinuousAlternatingMap.norm_wedge_le_norm_mul_norm _ _).trans ?_
      have e1 : ‖PsiParts.xiFlat AH y‖ = ‖Construction.AHEndFacts.xi AH 0 y‖ := by
        unfold PsiParts.xiFlat
        rw [ContinuousAlternatingMap.norm_ofSubsingleton (ι := Fin 1) 0]
        exact innerSL_apply_norm ℝ _
      have e2 := PsiParts.W_opNorm_le AH 0 y
      rw [e1]
      nlinarith [norm_nonneg (Construction.AHEndFacts.xi AH 0 y), norm_nonneg ((AH.W 0).val y)]
    have h5 := hCξ y
    nlinarith

end Approx
end EinsteinSmallDiameter
