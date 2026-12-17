import EinsteinSmallDiameter.AHClassical.ToDataDefs
import EinsteinSmallDiameter.AHClassical.ModelLeaves
import EinsteinSmallDiameter.AHClassical.TransferEbAux1
import EinsteinSmallDiameter.AHClassical.TransferE14Aux2
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
import EinsteinSmallDiameter.Construction.AHRicciFlatAux1

/-!
# Lemmas E10 and E11 at principal points

Both are finite linear algebra in the orthonormal frame `frameY Q z`. The sibling lemmas E2 (`frame_inner`),
E3 (`vol_frame`) and E7 (`W_frame`) are hypotheses.
-/

open scoped ContDiff Manifold
open Bundle

namespace EinsteinSmallDiameter.AHClassical.TransferEbAux2

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel TransferEbAux1

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (Q : AtiyahHitchinClassical)

/-- A top form is determined by its value on an orthonormal basis. -/
theorem alt_eq_of_basis {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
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
theorem wedge22 (φ ψ : TauCeti.RoughForm 𝓘₄ Q.Y ℝ 2) (y : Q.Y)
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

/-- The frame at a principal parameter as an orthonormal basis of the tangent space. -/
noncomputable def frameON (z : C2)
    (hon : Orthonormal ℝ (frameY Q z)) : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ (Q.param z)) :=
  (basisOfOrthonormalOfCardEqFinrank hon (by change 4 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)); simp)).toOrthonormalBasis (by simpa using hon)

theorem frameON_coe (z : C2) (hon : Orthonormal ℝ (frameY Q z)) :
    (fun k => frameON Q z hon k) = frameY Q z := by
  funext k; simp [frameON]

theorem orthonormal_of (z : C2)
    (h : ∀ a b : Fin 4, @inner ℝ (TangentSpace 𝓘₄ (Q.param z)) _ (frameY Q z a) (frameY Q z b) =
      if a = b then 1 else 0) : Orthonormal ℝ (frameY Q z) := by
  rw [orthonormal_iff_ite]; exact h


/-- The sibling lemma E7 (`W_frame`), as a hypothesis. -/
def HypE7 : Prop := ∀ {z : C2}, Real.pi < sqNorm z → ∀ (i : Fin 3) (a b : Fin 4),
  (Wcl Q i).val (Q.param z) ![frameY Q z a, frameY Q z b] = WT i z (fT a z) (fT b z)

/-- The sibling lemma E2 (`frame_inner`), as a hypothesis. -/
def HypE2 : Prop := ∀ {z : C2}, Real.pi < sqNorm z → ∀ a b : Fin 4,
  @inner ℝ (TangentSpace 𝓘₄ (Q.param z)) _ (frameY Q z a) (frameY Q z b) = if a = b then 1 else 0

/-- The sibling lemma E3 (`vol_frame`), as a hypothesis. -/
def HypE3 : Prop := ∀ {z : C2}, Real.pi < sqNorm z →
  TauCeti.riemannianVolumeForm (orient Q) (Q.param z) (frameY Q z) = -1

/-- The matrix of `W_i` in the orthonormal basis `frameON`. -/
theorem W_on_basis (h7 : HypE7 Q) {z : C2} (hz : Real.pi < sqNorm z) (hon : Orthonormal ℝ (frameY Q z))
    (i : Fin 3) (a b : Fin 4) :
    (Wcl Q i).val (Q.param z) ![frameON Q z hon a, frameON Q z hon b] = Bm (Rz z) i a b := by
  have e : ∀ a, frameON Q z hon a = frameY Q z a := fun a ↦ congrFun (frameON_coe Q z hon) a
  rw [e, e, h7 hz, ModelLeaves.frame_WT hz]
  rfl

/-- **E10**, from E2, E3, E7. -/
theorem W_wedge_principal' (h2 : HypE2 Q) (h3 : HypE3 Q) (h7 : HypE7 Q) (i j : Fin 3) {y : Q.Y}
    (hy : Real.pi < Q.r y) :
    (TauCeti.SmoothForm.wedge (Wcl Q i) (Wcl Q j)).val y =
      (if i = j then (2 : ℝ) else 0) • TauCeti.riemannianVolumeForm (orient Q) y := by
  obtain ⟨z, hz, rfl⟩ := Q.param_surj y hy
  have hon := orthonormal_of Q z (h2 hz)
  have hR := ModelLeaves.Rz_mem (z := z) (lt_trans Real.pi_pos hz)
  refine alt_eq_of_basis (frameON Q z hon) _ _ ?_
  have hv : TauCeti.riemannianVolumeForm (orient Q) (Q.param z) (fun k => frameON Q z hon k) = -1 := by
    rw [frameON_coe]; exact h3 hz
  have hw : (TauCeti.SmoothForm.wedge (Wcl Q i) (Wcl Q j)).val (Q.param z) =
      (TauCeti.RoughForm.wedge (Wcl Q i).val (Wcl Q j).val) (Q.param z) := by
    rw [← TauCeti.SmoothForm.coe_wedge]
  rw [hw]
  rw [show (fun k => frameON Q z hon k) = (fun k : Fin (2 + 2) => frameON Q z hon k) from rfl,
    wedge22 Q _ _ (Q.param z) (fun k => frameON Q z hon k)]
  simp only [W_on_basis Q h7 hz hon]
  rw [wedge_alg hR i j, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have hv' : TauCeti.riemannianVolumeForm (orient Q) (Q.param z)
      (fun k : Fin (2 + 2) => frameON Q z hon k) = -1 := hv
  rw [hv']
  split_ifs <;> norm_num

/-- `Iop β` on the orthonormal basis. -/
theorem Iop_basis (F : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ y)) (β : TangentSpace 𝓘₄ y [⋀^Fin 2]→L[ℝ] ℝ)
    (a : Fin 4) : Iop Q β (F a) = ∑ b, β ![F a, F b] • F b := by
  conv_lhs => rw [← F.sum_repr' (Iop Q β (F a))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [real_inner_comm, ← TransferE14Aux2.Iop_spec_aux Q β]

/-- **E11**, from E2, E7. -/
theorem I_quat_principal' (h2 : HypE2 Q) (h7 : HypE7 Q) {y : Q.Y} (hy : Real.pi < Q.r y) :
    (Iop Q ((Wcl Q 0).val y)).comp (Iop Q ((Wcl Q 1).val y)) = -Iop Q ((Wcl Q 2).val y) := by
  obtain ⟨z, hz, rfl⟩ := Q.param_surj y hy
  have hon := orthonormal_of Q z (h2 hz)
  have hR := ModelLeaves.Rz_mem (z := z) (lt_trans Real.pi_pos hz)
  set F := frameON Q z hon with hF
  have hI : ∀ i a, Iop Q ((Wcl Q i).val (Q.param z)) (F a) = ∑ b, Bm (Rz z) i a b • F b := by
    intro i a
    rw [Iop_basis Q F]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [W_on_basis Q h7 hz hon]
  apply ContinuousLinearMap.coe_injective
  refine F.toBasis.ext fun a ↦ ?_
  have hFa : F.toBasis a = F a := by simp
  simp only [hFa, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply,
    ContinuousLinearMap.coe_neg, Pi.neg_apply, LinearMap.coe_comp, LinearMap.neg_apply]
  rw [hI 1 a, hI 2 a, map_sum]
  simp only [map_smul, hI 0]
  simp only [Finset.smul_sum, smul_smul, ← Finset.sum_neg_distrib, neg_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.sum_smul, quat_alg hR a c, neg_smul]

end EinsteinSmallDiameter.AHClassical.TransferEbAux2
