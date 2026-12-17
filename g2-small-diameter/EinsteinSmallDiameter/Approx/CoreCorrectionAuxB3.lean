import EinsteinSmallDiameter.Approx.CoreCorrectionAuxB
import EinsteinSmallDiameter.Approx.CoreCorrectionAux
import EinsteinSmallDiameter.Approx.CoreCorrectionAuxB2
import EinsteinSmallDiameter.Construction.AtiyahHitchinXiAux2

/-!
# Helpers for `xiFlat_rot_diag`: conjugation of axis rotations by diagonal `SO(3)` elements, `d(rot h) ξ_j`.
-/

open scoped ContDiff Manifold
open Bundle

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence

theorem cc_diag_signs (h : SO3) (d : Fin 3 → ℝ)
    (hd : (h : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal d) :
    (d 0 = 1 ∨ d 0 = -1) ∧ (d 1 = 1 ∨ d 1 = -1) ∧ (d 2 = 1 ∨ d 2 = -1) ∧ d 0 * d 1 * d 2 = 1 := by
  have hm := h.2
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff] at hm
  obtain ⟨ho, hdet⟩ := hm
  rw [hd] at ho hdet
  rw [Matrix.det_diagonal, Fin.prod_univ_three] at hdet
  have sq : ∀ i, d i * d i = 1 := by
    intro i
    have := congrFun (congrFun ho i) i
    simpa [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose] using this
  have pm : ∀ i, d i = 1 ∨ d i = -1 := fun i => by
    have := sq i
    have : (d i - 1) * (d i + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h1 | h1
    · left; linarith
    · right; linarith
  exact ⟨pm 0, pm 1, pm 2, hdet⟩

theorem cc_conj_rot (h : SO3) (d : Fin 3 → ℝ)
    (hd : (h : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal d) (j : Fin 3) (s : ℝ) :
    h * rotSO3 j s = rotSO3 j (d j * s) * h := by
  obtain ⟨p0, p1, p2, pd⟩ := cc_diag_signs h d hd
  apply Subtype.ext
  show (h : Matrix (Fin 3) (Fin 3) ℝ) * rotAxis j s = rotAxis j (d j * s) * (h : Matrix (Fin 3) (Fin 3) ℝ)
  rw [hd]
  rcases p0 with a | a <;> rcases p1 with b | b <;> rcases p2 with c | c <;>
    first
    | (exfalso; norm_num [a, b, c] at pd; done)
    | (fin_cases j <;> ext x y <;> fin_cases x <;> fin_cases y <;>
      simp [rotAxis, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_three, a, b, c])

variable (AH : AtiyahHitchinData)

theorem cc_gamma_mdiff (j : Fin 3) (y : AH.Y) (s : ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E4) (fun s : ℝ ↦ AH.rot (rotSO3 j s) y) s := by
  have h := (AH.rot_gen_smooth j).mdifferentiable (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E4)) (fun s : ℝ ↦ (s, y)) s :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  exact (h (s, y)).comp s h2

theorem cc_mfderiv_rot_xi (h : SO3) (d : Fin 3 → ℝ)
    (hd : (h : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal d) (j : Fin 3) (y : AH.Y) :
    mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (AH.rot h) y (AHEndFacts.xi AH j y) =
      d j • AHEndFacts.xi AH j (AH.rot h y) := by
  have hF := cc_gamma_mdiff AH j
  have e0 : AH.rot (rotSO3 j 0) y = y := by rw [AHXiAux2.rotSO3_zero, AH.rot_one]
  have e0' : AH.rot (rotSO3 j 0) (AH.rot h y) = AH.rot h y := by rw [AHXiAux2.rotSO3_zero, AH.rot_one]
  have hfun : (fun s : ℝ ↦ AH.rot h (AH.rot (rotSO3 j s) y)) =
      (fun s : ℝ ↦ AH.rot (rotSO3 j s) (AH.rot h y)) ∘ (fun s : ℝ ↦ d j * s) := by
    funext s
    simp only [Function.comp, ← AH.rot_mul, cc_conj_rot h d hd j s]
  have hrot : MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ, E4) (AH.rot h) (AH.rot (rotSO3 j 0) y) :=
    ((AH.rot_smooth h).mdifferentiable (by simp)) _
  have hlin : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ ↦ d j * s) 0 :=
    ((contDiff_const.mul contDiff_id : ContDiff ℝ ∞ (fun s : ℝ ↦ d j * s)).contMDiff.mdifferentiable (by simp)) _
  have hF' : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E4) (fun s : ℝ ↦ AH.rot (rotSO3 j s) (AH.rot h y)) ((fun s : ℝ ↦ d j * s) 0) :=
    cc_gamma_mdiff AH j _ _
  have L := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E4)) (I'' := 𝓘(ℝ, E4)) (0 : ℝ)
    (g := AH.rot h) (f := fun s : ℝ ↦ AH.rot (rotSO3 j s) y) hrot (hF y 0)
  have R := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, E4)) (0 : ℝ)
    (g := fun s : ℝ ↦ AH.rot (rotSO3 j s) (AH.rot h y)) (f := fun s : ℝ ↦ d j * s) hF' hlin
  have hl : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ ↦ d j * s) 0 = d j • ContinuousLinearMap.id ℝ ℝ := by
    have h1 : HasFDerivAt (fun s : ℝ ↦ d j * s) (d j • ContinuousLinearMap.id ℝ ℝ) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul (d j)).hasFDerivAt
      exact this.congr_fderiv (by ext; simp)
    exact h1.hasMFDerivAt.mfderiv
  have key : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E4) (fun s : ℝ ↦ AH.rot h (AH.rot (rotSO3 j s) y)) 0 =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E4) ((fun s : ℝ ↦ AH.rot (rotSO3 j s) (AH.rot h y)) ∘ (fun s : ℝ ↦ d j * s)) 0 := by
    rw [hfun]
  rw [show (fun s : ℝ ↦ AH.rot h (AH.rot (rotSO3 j s) y)) = AH.rot h ∘ (fun s : ℝ ↦ AH.rot (rotSO3 j s) y) from rfl,
    L, R, hl] at key
  have k1 := DFunLike.congr_fun key (1 : ℝ)
  rw [mul_zero] at k1
  have k3 : mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (AH.rot h) (AH.rot (rotSO3 j 0) y)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E4) (fun s : ℝ ↦ AH.rot (rotSO3 j s) y) 0 (1 : ℝ)) =
      d j • mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E4) (fun s : ℝ ↦ AH.rot (rotSO3 j s) (AH.rot h y)) 0 (1 : ℝ) := by
    have k1' : mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (AH.rot h) (AH.rot (rotSO3 j 0) y)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E4) (fun s : ℝ ↦ AH.rot (rotSO3 j s) y) 0 (1 : ℝ)) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E4) (fun s : ℝ ↦ AH.rot (rotSO3 j s) (AH.rot h y)) 0 (d j • (1 : ℝ)) := k1
    exact k1'.trans ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E4) (fun s : ℝ ↦ AH.rot (rotSO3 j s) (AH.rot h y)) 0).map_smul (d j) (1 : ℝ))
  unfold AHEndFacts.xi
  rw [e0] at k3
  exact k3

theorem cc_inner_mfderiv_rot (A : SO3) (y : AH.Y) (a b : TangentSpace 𝓘(ℝ, E4) y) :
    inner ℝ (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (AH.rot A) y a) (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (AH.rot A) y b) =
      inner ℝ a b := by
  let L : TangentSpace 𝓘(ℝ, E4) y →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E4) (AH.rot A y) :=
    { toLinearMap := (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (AH.rot A) y).toLinearMap
      norm_map' := fun u => Isometry.norm_mfderiv (I := 𝓘(ℝ, E4)) (J := 𝓘(ℝ, E4)) (AH.rot_isometry A) y u }
  exact L.inner_map_map a b

theorem xiFlat_rot_diag' (h : SO3) (d : Fin 3 → ℝ) (hd : (h : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal d)
    (j : Fin 3) (y : AH.Y) (v : TangentSpace 𝓘(ℝ, E4) y) :
    inner ℝ (AHEndFacts.xi AH j (AH.rot h y)) (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (AH.rot h) y v) =
      d j * inner ℝ (AHEndFacts.xi AH j y) v := by
  obtain ⟨p0, p1, p2, pd⟩ := cc_diag_signs h d hd
  have hj : d j * d j = 1 := by
    have : ∀ i, (d i = 1 ∨ d i = -1) → d i * d i = 1 := fun i hi => by
      rcases hi with hi | hi <;> rw [hi] <;> norm_num
    fin_cases j
    exacts [this 0 p0, this 1 p1, this 2 p2]
  have key := cc_mfderiv_rot_xi AH h d hd j y
  have hx : AHEndFacts.xi AH j (AH.rot h y) = d j • mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (AH.rot h) y (AHEndFacts.xi AH j y) := by
    rw [key, smul_smul, hj, one_smul]
  rw [hx, real_inner_smul_left, cc_inner_mfderiv_rot]


theorem cc_W_rot_apply (h : SO3) (d : Fin 3 → ℝ) (hd : (h : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal d)
    (k : Fin 3) (y : AH.Y) (a b : TangentSpace 𝓘(ℝ, E4) y) :
    (AH.W k).val (AH.rot h y) ![mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (AH.rot h) y a,
      mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (AH.rot h) y b] = d k * (AH.W k).val y ![a, b] := by
  have hW := congrArg (fun β => β.val y) (AH.W_rot h k)
  have e1 := TauCeti.mpullback_apply_pair (I := 𝓘(ℝ, E4)) (I' := 𝓘(ℝ, E4)) (AH.rot h) (AH.W k).val y a b
  simp only [TauCeti.SmoothForm.coe_mpullback] at hW
  rw [← e1, hW]
  rw [hd] at *
  fin_cases k <;> simp [Fin.sum_univ_three, Matrix.diagonal_apply]

theorem cc_alt2_smul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (om : E [⋀^Fin 2]→L[ℝ] ℝ) (c : ℝ) (x b : E) : om ![c • x, b] = c * om ![x, b] := by
  have := om.map_update_smul ![x, b] 0 c x
  have e1 : (Function.update ![x, b] 0 (c • x)) = ![c • x, b] := by
    funext i; fin_cases i <;> simp
  have e2 : (Function.update ![x, b] 0 x) = ![x, b] := by
    funext i; fin_cases i <;> simp
  rw [e1, e2] at this
  simpa using this

theorem cc_xi_rot (h : SO3) (d : Fin 3 → ℝ) (hd : (h : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal d)
    (j : Fin 3) (y : AH.Y) :
    AHEndFacts.xi AH j (AH.rot h y) = d j • mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (AH.rot h) y (AHEndFacts.xi AH j y) := by
  obtain ⟨p0, p1, p2, pd⟩ := cc_diag_signs h d hd
  have hj : d j * d j = 1 := by
    have : ∀ i, (d i = 1 ∨ d i = -1) → d i * d i = 1 := fun i hi => by
      rcases hi with hi | hi <;> rw [hi] <;> norm_num
    fin_cases j
    exacts [this 0 p0, this 1 p1, this 2 p2]
  rw [cc_mfderiv_rot_xi AH h d hd j y, smul_smul, hj, one_smul]

theorem cc_aForm_rot (h : SO3) (d : Fin 3 → ℝ) (hd : (h : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal d)
    (j k : Fin 3) (y : AH.Y) (v : TangentSpace 𝓘(ℝ, E4) y) :
    (CoreCorrectionAux.aForm AH j k).val (AH.rot h y) ![mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (AH.rot h) y v] =
      d j * d k * (CoreCorrectionAux.aForm AH j k).val y ![v] := by
  have a1 : ∀ (z : AH.Y) (w : TangentSpace 𝓘(ℝ, E4) z),
      (CoreCorrectionAux.aForm AH j k).val z ![w] = (AH.W k).val z ![AHEndFacts.xi AH j z, w] := by
    intro z w
    show (AH.W k).val z (Matrix.vecCons (AHEndFacts.xi AH j z) ![w]) = _
    rfl
  rw [a1, a1, cc_xi_rot AH h d hd j y]
  erw [cc_alt2_smul_left, cc_W_rot_apply AH h d hd k y]
  ring

theorem cc_diag_prod (h : SO3) (d : Fin 3 → ℝ) (hd : (h : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal d)
    (i : Fin 3) : d (i + 1) * d (i + 2) = d i := by
  obtain ⟨p0, p1, p2, pd⟩ := cc_diag_signs h d hd
  fin_cases i <;> simp <;>
  rcases p0 with a | a <;> rcases p1 with b | b <;> rcases p2 with c | c <;>
    first | (exfalso; norm_num [a, b, c] at pd; done) | (norm_num [a, b, c]; done) | simp [a, b, c]

theorem cc_muForm_rot (h : SO3) (d : Fin 3 → ℝ) (hd : (h : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal d)
    (i : Fin 3) (y : AH.Y) (v : TangentSpace 𝓘(ℝ, E4) y) :
    (CoreCorrectionAux.muForm AH i).val (AH.rot h y) ![mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (AH.rot h) y v] =
      d i * (CoreCorrectionAux.muForm AH i).val y ![v] := by
  have e : ∀ z : AH.Y, (CoreCorrectionAux.muForm AH i).val z =
      (1 / 2 : ℝ) • ((CoreCorrectionAux.aForm AH (i + 1) (i + 2)).val z -
        (CoreCorrectionAux.aForm AH (i + 2) (i + 1)).val z) := fun z => rfl
  rw [e, e]
  have p := cc_diag_prod h d hd i
  have a1 := cc_aForm_rot AH h d hd (i + 1) (i + 2) y v
  have a2 := cc_aForm_rot AH h d hd (i + 2) (i + 1) y v
  erw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply, a1, a2]
  erw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply]
  simp only [smul_eq_mul]
  rw [← p]; ring

theorem cc_rhoMat_diag (g : coreGroup) :
    ((rho g : SO3) : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal (fun i => rhoMat g.1 i i) := by
  show rhoMat g.1 = _
  ext a b; fin_cases a <;> fin_cases b <;> simp [rhoMat, Matrix.diagonal_apply]

theorem cc_muForm_hom (g : coreGroup) (i : Fin 3) (y : AH.Y) :
    ((CoreCorrectionAux.muForm AH i).val (AH.rot (rho g) y)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (AH.rot (rho g)) y) = rhoMat g.1 i i • (CoreCorrectionAux.muForm AH i).val y := by
  ext v
  have hv : v = ![v 0] := by funext j; fin_cases j; rfl
  rw [hv]
  have := cc_muForm_rot AH (rho g) _ (cc_rhoMat_diag g) i y (v 0)
  have e : (fun j : Fin 1 => mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (AH.rot (rho g)) y (![v 0] j)) =
      ![mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (AH.rot (rho g)) y (v 0)] := by
    funext j; fin_cases j; rfl
  refine (congrArg ((CoreCorrectionAux.muForm AH i).val (AH.rot (rho g) y)) e).trans (this.trans ?_)
  rfl

theorem cc_w12_comp (A : E7 [⋀^Fin 1]→L[ℝ] ℝ) (B : E7 [⋀^Fin 2]→L[ℝ] ℝ) (L : E7 →L[ℝ] E7) (w : Fin 3 → E7) :
    w12 A B (⇑L ∘ w) = w12 (A.compContinuousLinearMap L) (B.compContinuousLinearMap L) w := by
  unfold w12
  rw [ContinuousAlternatingMap.wedge_compContinuousLinearMap]
  rfl

theorem cc_w11_comp (A B : E7 [⋀^Fin 1]→L[ℝ] ℝ) (L : E7 →L[ℝ] E7) :
    (w11 A B).compContinuousLinearMap L = w11 (A.compContinuousLinearMap L) (B.compContinuousLinearMap L) := by
  unfold w11
  rw [ContinuousAlternatingMap.wedge_compContinuousLinearMap]

/-- the pointwise expression of `φ₁` -/
noncomputable def cc_phi1Alt (gs : ℝ) (Y1 Y2 : E7 [⋀^Fin 1]→L[ℝ] ℝ) (Ψ : E7 [⋀^Fin 3]→L[ℝ] ℝ)
    (l0 l1 l2 : E7 [⋀^Fin 1]→L[ℝ] ℝ) : E7 [⋀^Fin 3]→L[ℝ] ℝ :=
  (-2 * gs ^ 2) • w12 Y1 (w11 l2 l0) + (-2 * gs ^ 2) • w12 Y2 (w11 l0 l1) + gs ^ 4 • Ψ

theorem cc_phi1Alt_comp (gs : ℝ) (Y1 Y2 : E7 [⋀^Fin 1]→L[ℝ] ℝ) (Ψ : E7 [⋀^Fin 3]→L[ℝ] ℝ)
    (l0 l1 l2 : E7 [⋀^Fin 1]→L[ℝ] ℝ) (L : E7 →L[ℝ] E7) :
    (cc_phi1Alt gs Y1 Y2 Ψ l0 l1 l2).compContinuousLinearMap L =
      cc_phi1Alt gs (Y1.compContinuousLinearMap L) (Y2.compContinuousLinearMap L)
        (Ψ.compContinuousLinearMap L) (l0.compContinuousLinearMap L) (l1.compContinuousLinearMap L)
        (l2.compContinuousLinearMap L) := by
  ext w
  unfold cc_phi1Alt
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply]
  rw [cc_w12_comp, cc_w12_comp, cc_w11_comp, cc_w11_comp]

theorem cc_phi1Alt_smul (gs : ℝ) (Y1 Y2 : E7 [⋀^Fin 1]→L[ℝ] ℝ) (Ψ : E7 [⋀^Fin 3]→L[ℝ] ℝ)
    (l0 l1 l2 : E7 [⋀^Fin 1]→L[ℝ] ℝ) (c1 c2 c3 t0 t1 t2 : ℝ)
    (h1 : c1 * (t2 * t0) = 1) (h2 : c2 * (t0 * t1) = 1) (h3 : c3 = 1) :
    cc_phi1Alt gs (c1 • Y1) (c2 • Y2) (c3 • Ψ) (t0 • l0) (t1 • l1) (t2 • l2) =
      cc_phi1Alt gs Y1 Y2 Ψ l0 l1 l2 := by
  unfold cc_phi1Alt w12 w11
  simp only [ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_smul_right, smul_smul]
  have e1 : c1 * (t2 * t0) = 1 := h1
  have e2 : c2 * (t0 * t1) = 1 := h2
  rw [h3]
  have s1 : -2 * gs ^ 2 * (t0 * t2 * c1) = -2 * gs ^ 2 := by
    rw [show t0 * t2 * c1 = c1 * (t2 * t0) by ring, e1, mul_one]
  have s2 : -2 * gs ^ 2 * (t1 * t0 * c2) = -2 * gs ^ 2 := by
    rw [show t1 * t0 * c2 = c2 * (t0 * t1) by ring, e2, mul_one]
  rw [s1, s2, mul_one]


end Approx
end EinsteinSmallDiameter
