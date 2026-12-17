import EinsteinSmallDiameter.AHClassical.ToDataDefs
import EinsteinSmallDiameter.AHClassical.ModelLeaves
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import EinsteinSmallDiameter.AHClassical.TransferEaAux1
import EinsteinSmallDiameter.AHClassical.TransferEaAux2
import EinsteinSmallDiameter.AHClassical.TransferEaAux3
import EinsteinSmallDiameter.AHClassical.TransferEaAux4
import EinsteinSmallDiameter.AHClassical.TransferE13Aux1
import EinsteinSmallDiameter.AHClassical.TransferE14Aux2
import EinsteinSmallDiameter.AHClassical.TransferEbAux2
import EinsteinSmallDiameter.AHClassical.TransferE3Aux2
import EinsteinSmallDiameter.AHClassical.TransferE6Aux1
import EinsteinSmallDiameter.AHClassical.TransferE9Aux1
import EinsteinSmallDiameter.AHClassical.TransferE5Aux1
import EinsteinSmallDiameter.AHClassical.TransferEcAux3
import EinsteinSmallDiameter.AHClassical.TransferEcAux4
import EinsteinSmallDiameter.AHClassical.TransferE12Aux1

/-!
# Lemmas of block E: from the explicit geometry on `ℂ²` to `Y`

Principal points `y` (`π < r y`) are `y = param z` (`param_surj`), and `d(param)_z` is an isometry from
`(ℂ², gT)` onto `T_y Y` (`metric_eq`, `param_localDiffeo`). So every pointwise identity at `y` is an identity
between the explicit objects of block D, transported by `d(param)_z`. The frame `frameY Q z` (the image of
the orthonormal frame `fT` of block D) is orthonormal (E2) and negatively oriented for `orient Q` (E3).
Identities that are closed conditions extend from the dense principal set to `Y` (E13, E14).
-/

open scoped ContDiff Manifold
open Bundle

namespace EinsteinSmallDiameter.AHClassical.TransferLeaves

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (Q : AtiyahHitchinClassical)

/-- **E1.** On the principal set the pulled-back metric is the classical metric `gT`
(`metric_eq` at `k = k(t)`, lemma B1). -/
theorem pullMetric_eq {z : C2} (hz : Real.pi < sqNorm z) : pullMetric Q.param z = gTmat z := by
  obtain ⟨hk0, hk1, hK⟩ := CoeffLeaves.kOf_spec hz
  funext a b
  exact Q.metric_eq (kOf (sqNorm z)) hk0 hk1 z hK.symm a b

/-- **Lemma E0.** `ξ_j^♭` is a smooth one-form. Copy and adapt `AHXiAux2.xi_smooth'` (from `rot_gen_smooth`) and
`Approx.PsiParts.xiFlat_smooth` (`Approx/CoreCorrectionPsi.lean`) to the classical package. -/
theorem xiFlatR_smooth (j : Fin 3) : TauCeti.IsSmoothForm 𝓘₄ ∞ (xiFlatR Q j) := by
  exact TransferEaAux2.xiFlatR_smooth Q j

/-- **Lemma E2.** The frame `frameY Q z` is orthonormal in `T_{param z} Y`: bilinear extension of
`pullMetric_eq` from the basis to all vectors (`mfderiv` is linear) and lemma D3. -/
theorem frame_inner {z : C2} (hz : Real.pi < sqNorm z) (a b : Fin 4) :
    @inner ℝ (TangentSpace 𝓘₄ (Q.param z)) _ (frameY Q z a) (frameY Q z b) = if a = b then 1 else 0 := by
  exact TransferEaAux4.frame_inner Q (fun hz => pullMetric_eq Q hz)
    (fun hz a b => ModelLeaves.frame_orthonormal hz a b) hz a b

/-- **Lemma E3 (the orientation sign).** `vol_{orient Q}(frameY Q z) = −1` for every `z` with `|z|² > π`.
Route: the value is `±1` (E2, `TauCeti.abs_riemannianVolumeForm_apply_orthonormal`), continuous in `z`
(`TauCeti.isSmoothForm_riemannianVolumeForm`, `param` smooth, `fT` continuous) on the connected set
`{|z|² > π}`, hence constant; at `z₀` it is `−1` by the definition of `orient`
(`TauCeti.riemannianVolumeForm_neg`).
The (C3) orientation is the complex orientation of `ℂ²`. -/
theorem vol_frame {z : C2} (hz : Real.pi < sqNorm z) :
    TauCeti.riemannianVolumeForm (orient Q) (Q.param z) (frameY Q z) = -1 := by
  exact TransferE3Aux2.vol_frame' (frame_inner Q) hz

/-- **Lemma E4.** The generator at a principal point is the image of `Xgen j z`: differentiate
`param (L_s z) = rot (rotSO3 j s) (param z)` (`param_rot` with the lift of D9) at `s = 0` (D9'). -/
theorem gen_param {z : C2} (hz : Real.pi < sqNorm z) (j : Fin 3) :
    gen Q j (Q.param z) = mfderiv 𝓘(ℝ, C2) 𝓘₄ Q.param z (Xgen j z) := by
  exact TransferEaAux3.gen_param Q ModelLeaves.Ls_spec ModelLeaves.hasDerivAt_Ls hz j

/-- **Lemma E5.** `dξ_j^♭` in the frame is the explicit `dξ̃_j^♭`: near `z`, `param^*(ξ_j^♭) = ξ̃_j^♭` (E4 at nearby
points, `pullMetric_eq`); pull-back commutes with `d` (`TauCeti.mpullback_mextDeriv_at`); on the model space
`ℂ²` the exterior derivative of a `C¹` one-form is `dα(v, w) = ∂_v α(w) − ∂_w α(v)` (D6' for the regularity). -/
theorem dxiFlat_frame {z : C2} (hz : Real.pi < sqNorm z) (j : Fin 3) (a b : Fin 4) :
    TauCeti.mextDeriv (xiFlatR Q j) (Q.param z) ![frameY Q z a, frameY Q z b] =
      dxiT j z (fT a z) (fT b z) := by
  exact TransferE5Aux1.dxiFlat_frame' Q j (xiFlatR_smooth Q j) (fun hz' => pullMetric_eq Q hz')
    (fun hz' => gen_param Q hz' j) hz a b

/-- **Lemma E6 (Hodge star in an orthonormal frame, generic).** If `F` is an orthonormal frame of `T_y Y` with
`vol_o(F) = s`, then `⋆β(F_a, F_b) = s · β(F_c, F_d)` for `(a, b, c, d)` an even permutation of `(0, 1, 2, 3)`.
(So for `s = 1`, `⋆e^{01} = e^{23}`.) Route: `TauCeti.formHodgeStar` on an orthonormal basis. -/
theorem hodgeStar_frame (o : TauCeti.Manifold.Orientation 𝓘₄ Q.Y (Fin 4)) (y : Q.Y)
    (F : Fin 4 → TangentSpace 𝓘₄ y) (hF : Orthonormal ℝ F) (s : ℝ)
    (hs : TauCeti.riemannianVolumeForm o y F = s) (β : TauCeti.RoughForm 𝓘₄ Q.Y ℝ 2) :
    (TauCeti.RoughForm.hodgeStar (k := 2) (l := 2) o rfl β) y ![F 0, F 1] = s * β y ![F 2, F 3] ∧
    (TauCeti.RoughForm.hodgeStar (k := 2) (l := 2) o rfl β) y ![F 0, F 2] = s * β y ![F 3, F 1] ∧
    (TauCeti.RoughForm.hodgeStar (k := 2) (l := 2) o rfl β) y ![F 0, F 3] = s * β y ![F 1, F 2] ∧
    (TauCeti.RoughForm.hodgeStar (k := 2) (l := 2) o rfl β) y ![F 2, F 3] = s * β y ![F 0, F 1] ∧
    (TauCeti.RoughForm.hodgeStar (k := 2) (l := 2) o rfl β) y ![F 3, F 1] = s * β y ![F 0, F 2] ∧
    (TauCeti.RoughForm.hodgeStar (k := 2) (l := 2) o rfl β) y ![F 1, F 2] = s * β y ![F 0, F 3] := by
  exact TransferE6Aux1.hodgeStar_frame' Q o y F hF s hs β

/-- **Lemma E7 (the key identification).** `W_i = selfDualPart(dξ_i^♭)` in the frame is the explicit triple:
`W_i(F_a, F_b) = W̃_i(f_a, f_b)`. From E5 (values of `dξ^♭`: `∑ R M`, lemma D5), E6 with `s = −1` (E2, E3), the
algebra `(M_l + ⋆M_l)/2 = S_l` and D4 (`W̃ = ∑ R S`). -/
theorem W_frame {z : C2} (hz : Real.pi < sqNorm z) (i : Fin 3) (a b : Fin 4) :
    (Wcl Q i).val (Q.param z) ![frameY Q z a, frameY Q z b] = WT i z (fT a z) (fT b z) := by
  exact TransferEcAux3.W_frame_of Q (xiFlatR_smooth Q) (fun hz' a b => frame_inner Q hz' a b)
    (fun hz' => vol_frame Q hz') (fun hz' j a b => dxiFlat_frame Q hz' j a b) hz i a b

/-- **Lemma E8.** The pulled-back triple is the explicit triple on `{|z|² > π}`: E7 and bilinearity (the frame
`fT` is a basis of `ℂ²` by D3). -/
theorem pullW_eq {z : C2} (hz : Real.pi < sqNorm z) (i : Fin 3) : pullW (Wcl Q i) Q.param z = WTmat i z := by
  exact TransferEcAux4.pullW_eq_of Q (fun hz' i a b => W_frame Q hz' i a b) hz i

/-- **Lemma E9.** `W_i` is closed at principal points: near `z`, `param^* W_i = W̃_i` (E8), pull-back commutes
with `d` (`TauCeti.mpullback_mextDeriv_at`), `dW̃_i = 0` (D6), and `d(param)_z` is onto. -/
theorem W_closed_principal (i : Fin 3) {y : Q.Y} (hy : Real.pi < Q.r y) :
    TauCeti.mextDeriv (Wcl Q i).val y = 0 := by
  exact TransferE9Aux1.W_closed_principal' Q (fun hz i ↦ pullW_eq Q hz i) i hy

/-- **Lemma E10.** `W_i ∧ W_j = 2δ_ij vol` at principal points: in the frame (E7, D4) `W_i = ∑_l R_il S_l`,
`(S_l ∧ S_m)(F) = −2δ_lm`, `R ∈ SO(3)` (D1), `vol(F) = −1` (E3); a top form is determined by its value on a
basis (`Approx.PsiParts.alt_eq_of_basis_psi`, `wedge22_rough` in `Approx/CoreCorrectionPsi.lean`). -/
theorem W_wedge_principal (i j : Fin 3) {y : Q.Y} (hy : Real.pi < Q.r y) :
    (TauCeti.SmoothForm.wedge (Wcl Q i) (Wcl Q j)).val y =
      (if i = j then (2 : ℝ) else 0) • TauCeti.riemannianVolumeForm (orient Q) y := by
  exact TransferEbAux2.W_wedge_principal' Q (fun hz a b ↦ frame_inner Q hz a b) (fun hz ↦ vol_frame Q hz)
    (fun hz i a b ↦ W_frame Q hz i a b) i j hy

/-- **Lemma E11.** Handedness at principal points: `I₀ I₁ = −I₂` for `I_i = Iop W_i`. In the orthonormal frame
`F` (E2) `I_i` has the matrix `(∑_l R_il S_l)ᵀ`; `S₁S₂ = …` and `R ∈ SO(3)` (D1, `det R = 1` is used). -/
theorem I_quat_principal {y : Q.Y} (hy : Real.pi < Q.r y) :
    (Iop Q ((Wcl Q 0).val y)).comp (Iop Q ((Wcl Q 1).val y)) = -Iop Q ((Wcl Q 2).val y) := by
  exact TransferEbAux2.I_quat_principal' Q (fun hz a b ↦ frame_inner Q hz a b)
    (fun hz i a b ↦ W_frame Q hz i a b) hy

/-- **Lemma E12.** The rotation law at principal points, `(rot A)^* W_k = ∑_l A_kl W_l`: with the lift `L` of `A`
(D8), `rot A ∘ param = param ∘ L` near `z` (`param_rot`), so `d(rot A) ∘ d(param)_z = d(param)_{Lz} ∘ L`;
then E8 and D7. -/
theorem W_rot_principal (A : SO3) (k : Fin 3) {y : Q.Y} (hy : Real.pi < Q.r y) :
    (TauCeti.SmoothForm.mpullback (Q.rot A) (Q.rot_smooth A) (Wcl Q k)).val y =
      (∑ l, (A : Matrix (Fin 3) (Fin 3) ℝ) k l • Wcl Q l).val y := by
  exact TransferE12Aux1.W_rot_principal' Q (fun hz i ↦ pullW_eq Q hz i) A k hy

/-- **Lemma E13 (density, generic).** Two smooth forms that agree on the principal set agree everywhere
(`principal_dense`; smooth forms are continuous sections, the total space is Hausdorff). -/
theorem eq_of_principal {k : ℕ} (α β : TauCeti.RoughForm 𝓘₄ Q.Y ℝ k) (hα : TauCeti.IsSmoothForm 𝓘₄ ∞ α)
    (hβ : TauCeti.IsSmoothForm 𝓘₄ ∞ β) (h : ∀ y, Real.pi < Q.r y → α y = β y) : α = β := by
  exact TransferE13Aux1.eq_of_principal' Q α β hα hβ h

/-- **Lemma E14 (density for the handedness).** If `I₀I₁ = −I₂` holds at the principal points, it holds
everywhere. Route: `Iop` of a smooth two-form is a continuous section of `End(TY)` (in a chart:
`G⁻¹ W` with continuous `G`, `W`); or: `I₀I₁ = −I₂` iff `⟨I₁u, I₀v⟩ = W₂(u, v)` for all `u, v`, and
`⟨I₁u, I₀v⟩ = ∑_b W₁(u, F_b) W₀(v, F_b)` in a local continuous orthonormal frame. -/
theorem I_quat_of_principal
    (h : ∀ y, Real.pi < Q.r y →
      (Iop Q ((Wcl Q 0).val y)).comp (Iop Q ((Wcl Q 1).val y)) = -Iop Q ((Wcl Q 2).val y)) :
    ∀ y, (Iop Q ((Wcl Q 0).val y)).comp (Iop Q ((Wcl Q 1).val y)) = -Iop Q ((Wcl Q 2).val y) := by
  exact TransferE14Aux2.I_quat_of_principal'' Q h

/-- **Lemma E15 (linear algebra).** `β(u, v) = ⟨Iop β u, v⟩` (expand `v` in the orthonormal basis). -/
theorem Iop_spec {y : Q.Y} (β : TangentSpace 𝓘₄ y [⋀^Fin 2]→L[ℝ] ℝ) (u v : TangentSpace 𝓘₄ y) :
    β ![u, v] = @inner ℝ (TangentSpace 𝓘₄ y) _ (Iop Q β u) v := by
  exact TransferEaAux1.Iop_spec Q β u v

end EinsteinSmallDiameter.AHClassical.TransferLeaves
