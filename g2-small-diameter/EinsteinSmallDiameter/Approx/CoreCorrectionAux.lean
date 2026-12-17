import EinsteinSmallDiameter.Construction.AtiyahHitchin
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndCoreY
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxDist
import EinsteinSmallDiameter.Construction.AtiyahHitchinXiAux2
import EinsteinSmallDiameter.Construction.AtiyahHitchinXiAux1
import TauCeti.Geometry.Manifold.DifferentialForm.Flow
import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Analysis.InnerProductSpace.Comass

open scoped ContDiff Manifold Topology ComplexConjugate
open Filter Set Bundle

/-!
# Helpers for `exists_mu`

Lifts of the rotations to `SU(2)` acting on `ℂ²`, the growth `|ξ_j| ≤ C(1+r)` of the Killing fields from the
end model, the Lie derivative `L_{ξ_j}W_k = ε_{jkl}W_l` (derivative of `W_rot` along the flow), and
`μ_i = ½(ι_{ξ_{i+1}}W_{i+2} − ι_{ξ_{i+2}}W_{i+1})` with `dμ_i = W_i` (Cartan).
-/

namespace EinsteinSmallDiameter
namespace Approx
namespace CoreCorrectionAux
open Construction AHEndModel AHEndFacts

local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- the real-linear map `z ↦ (a z₁ + b z₂, e z₁ + f z₂)` of `ℂ²`. -/
noncomputable def matL (a b e f : ℂ) : C2 →L[ℝ] C2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => (a * z.1 + b * z.2, e * z.1 + f * z.2)
      map_add' := fun z w => by
        refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
      map_smul' := fun c z => by
        refine Prod.ext ?_ ?_ <;> simp <;> ring }

/-- Helper for `exists_mu` (the core-structure lemma, (Y3)). -/
theorem matL_apply (a b e f : ℂ) (z : C2) :
    matL a b e f z = (a * z.1 + b * z.2, e * z.1 + f * z.2) := rfl

/-- the `SU(2)` element for axis `j` with half-angle cosine and sine `c`, `d`. -/
noncomputable def UL (j : Fin 3) (c d : ℝ) : C2 →L[ℝ] C2 :=
  match j with
  | 0 => matL c (Complex.I * d) (Complex.I * d) c
  | 1 => matL c d (-d) c
  | 2 => matL (c + Complex.I * d) 0 0 (c - Complex.I * d)

/-- the lift of the rotation about axis `j` by angle `s` to `SU(2)` acting on `ℂ²`. -/
noncomputable def liftL (j : Fin 3) (s : ℝ) : C2 →L[ℝ] C2 := UL j (Real.cos (s / 2)) (Real.sin (s / 2))

/-- Helper for `exists_mu` (the core-structure lemma, (Y3)). -/
theorem liftL_zero (j : Fin 3) (z : C2) : liftL j 0 z = z := by
  fin_cases j <;> simp [liftL, UL, matL_apply]

/-- Helper for `exists_mu` (the core-structure lemma, (Y3)). -/
theorem UL_sqNorm (j : Fin 3) (c d : ℝ) (h : c ^ 2 + d ^ 2 = 1) (z : C2) :
    sqNorm (UL j c d z) = sqNorm z := by
  fin_cases j <;> simp [UL, matL_apply, sqNorm, Complex.normSq_apply] <;> nlinarith [h]

/-- Helper for `exists_mu` (the core-structure lemma, (Y3)). -/
theorem liftL_sqNorm (j : Fin 3) (s : ℝ) (z : C2) : sqNorm (liftL j s z) = sqNorm z :=
  UL_sqNorm j _ _ (by have := Real.sin_sq_add_cos_sq (s / 2); linarith) z

/-- Helper for `exists_mu` (the core-structure lemma, (Y3)). -/
theorem UL_I (j : Fin 3) (c d : ℝ) (z : C2) :
    UL j c d (Complex.I • z) = Complex.I • UL j c d z := by
  fin_cases j <;> refine Prod.ext ?_ ?_ <;> simp [UL, matL_apply] <;> ring

/-- Helper for `exists_mu` (the core-structure lemma, (Y3)). -/
theorem UL_J (j : Fin 3) (c d : ℝ) (z : C2) : UL j c d (Jq z) = Jq (UL j c d z) := by
  fin_cases j <;> refine Prod.ext ?_ ?_ <;> simp [UL, matL_apply, Jq, EndModel.J] <;> (try ring1) <;> (try simp) <;> (try (left; ring))

/-- Helper for `exists_mu` (the core-structure lemma, (Y3)). -/
theorem UL_xh (j : Fin 3) (c d : ℝ) (h : c ^ 2 + d ^ 2 = 1) (z : C2) :
    xh (UL j c d z) = Matrix.mulVec (Matrix.of fun a b =>
      if a = j ∧ b = j then 1
      else if a = j ∨ b = j then 0
      else if a = b then c ^ 2 - d ^ 2
      else if a = j + 1 then 2 * d * c else -(2 * d * c)) (xh z) := by
  have hc : c ^ 2 = 1 - d ^ 2 := by linarith
  ext a
  fin_cases j <;> fin_cases a <;>
    simp [UL, matL_apply, xh, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Complex.mul_re, Complex.mul_im, Complex.normSq_apply] <;>
    ring_nf <;> (try simp only [hc]) <;> ring_nf


/-- Helper for `exists_mu` (the core-structure lemma, (Y3)). -/
theorem liftL_xh (j : Fin 3) (s : ℝ) (z : C2) :
    xh (liftL j s z) = Matrix.mulVec (rotAxis j s) (xh z) := by
  have h := Real.sin_sq_add_cos_sq (s / 2)
  have hc : Real.cos s = Real.cos (s / 2) ^ 2 - Real.sin (s / 2) ^ 2 := by
    have := Real.cos_two_mul (s / 2)
    rw [show 2 * (s / 2) = s by ring] at this
    nlinarith [h]
  have hs : Real.sin s = 2 * Real.sin (s / 2) * Real.cos (s / 2) := by
    have := Real.sin_two_mul (s / 2)
    rwa [show 2 * (s / 2) = s by ring] at this
  unfold liftL
  rw [UL_xh j _ _ (by linarith) z]
  congr 1
  ext a b
  simp only [rotAxis, Matrix.of_apply, hc, hs]

/-- the velocity of the lift at `s = 0`, `X_j z`. -/
noncomputable def Xz (j : Fin 3) (z : C2) : C2 :=
  match j with
  | 0 => (Complex.I * z.2 / 2, Complex.I * z.1 / 2)
  | 1 => (z.2 / 2, -z.1 / 2)
  | 2 => (Complex.I * z.1 / 2, -(Complex.I * z.2) / 2)

/-- Helper for `exists_mu` (the core-structure lemma, (Y3)). -/
theorem liftL_hasDerivAt (j : Fin 3) (z : C2) :
    HasDerivAt (fun s : ℝ => liftL j s z) (Xz j z) 0 := by
  have hcos : HasDerivAt (fun s : ℝ => ((Real.cos (s / 2) : ℝ) : ℂ)) 0 0 := by
    have h1 : HasDerivAt (fun s : ℝ => Real.cos (s / 2)) (-(Real.sin ((0:ℝ) / 2)) * (1 / 2)) 0 :=
      ((hasDerivAt_id (0:ℝ)).div_const 2).cos
    have h2 := h1.ofReal_comp
    simpa using h2
  have hsin : HasDerivAt (fun s : ℝ => ((Real.sin (s / 2) : ℝ) : ℂ)) (1 / 2) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => Real.sin (s / 2)) (Real.cos ((0:ℝ) / 2) * (1 / 2)) 0 :=
      ((hasDerivAt_id (0:ℝ)).div_const 2).sin
    have h2 := h1.ofReal_comp
    simpa using h2
  fin_cases j
  · simp only [liftL, UL, matL_apply, Xz]
    refine HasDerivAt.prodMk ?_ ?_
    · convert (hcos.mul_const z.1).add ((hsin.const_mul Complex.I).mul_const z.2) using 1
      simp; ring
    · convert ((hsin.const_mul Complex.I).mul_const z.1).add (hcos.mul_const z.2) using 1
      simp; ring
  · simp only [liftL, UL, matL_apply, Xz]
    refine HasDerivAt.prodMk ?_ ?_
    · convert (hcos.mul_const z.1).add (hsin.mul_const z.2) using 1
      simp; ring
    · convert ((hsin.neg).mul_const z.1).add (hcos.mul_const z.2) using 1
      simp; ring
  · simp only [liftL, UL, matL_apply, Xz]
    refine HasDerivAt.prodMk ?_ ?_
    · convert ((hcos.add (hsin.const_mul Complex.I)).mul_const z.1).add (hasDerivAt_const _ (0:ℂ) |>.mul_const z.2) using 1
      simp; ring
    · convert ((hasDerivAt_const _ (0:ℂ)).mul_const z.1).add ((hcos.sub (hsin.const_mul Complex.I)).mul_const z.2) using 1
      simp; ring


/-- Helper for `exists_mu` (the core-structure lemma, (Y3)). -/
theorem xi_endMap (AH : AtiyahHitchinData) (j : Fin 3) (z : C2) (hz : AH.R₁ < sqNorm z) :
    xi AH j (AH.endMap z) = mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z (Xz j z) := by
  have hfun : (AH.endMap ∘ fun s : ℝ => liftL j s z) = fun s : ℝ => AH.rot (rotSO3 j s) (AH.endMap z) := by
    funext s
    exact AH.endMap_rot (liftL j s) (rotSO3 j s) (fun w => UL_sqNorm j _ _ (by
        have := Real.sin_sq_add_cos_sq (s / 2); linarith) w)
      (fun w => UL_I j _ _ w) (fun w => UL_J j _ _ w) (fun w => liftL_xh j s w) z hz
  have hd1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, C2) (fun s : ℝ => liftL j s z) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Xz j z)) :=
    hasMFDerivAt_iff_hasFDerivAt.2 (liftL_hasDerivAt j z).hasFDerivAt
  have hopen : IsOpen {z : C2 | AH.R₁ < sqNorm z} :=
    isOpen_lt continuous_const AHEndAux.sqNorm_cont
  have hz0 : AH.R₁ < sqNorm (liftL j 0 z) := by rw [liftL_sqNorm]; exact hz
  have hd2 : HasMFDerivAt 𝓘(ℝ, C2) 𝓘₄ AH.endMap (liftL j 0 z)
      (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap (liftL j 0 z)) :=
    (((AH.endMap_smooth).contMDiffAt (hopen.mem_nhds hz0)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hcomp := HasMFDerivAt.comp (0 : ℝ) hd2 hd1
  have h3 := hcomp.mfderiv
  rw [hfun] at h3
  have h4 : xi AH j (AH.endMap z) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘₄ (fun s : ℝ => AH.rot (rotSO3 j s) (AH.endMap z)) 0 (1 : ℝ) := rfl
  have e0 : ∀ p : C2, p = z → (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap p (Xz j z) : E4) =
      (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z (Xz j z) : E4) := by
    rintro p rfl; rfl
  refine (h4.trans ?_).trans (e0 (liftL j 0 z) (liftL_zero j z))
  rw [h3]
  have hsm : ((1 : ℝ →L[ℝ] ℝ).smulRight (Xz j z)) (1 : ℝ) = Xz j z := by simp
  exact congrArg (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap (liftL j 0 z)) hsm


/-- Helper for `exists_mu` (the core-structure lemma, (Y3)). -/
theorem sqNorm_Xz (j : Fin 3) (z : C2) : sqNorm (Xz j z) = sqNorm z / 4 := by
  fin_cases j <;> simp [Xz, sqNorm, Complex.normSq_apply] <;> ring

/-- Helper for `exists_mu` (the core-structure lemma, (Y3)). -/
theorem xi_endMap_norm (AH : AtiyahHitchinData) (j : Fin 3) (z : C2) (hz : AH.R₁ < sqNorm z)
    (hz4 : 4 ≤ sqNorm z) :
    ‖xi AH j (AH.endMap z)‖ ≤ 2 * Real.sqrt (12 + AH.C 0) * (1 + sqNorm z) := by
  rw [xi_endMap AH j z hz]
  have h2 : Xz j z = (1 / 2 : ℝ) • ((2 : ℝ) • Xz j z) := by
    rw [smul_smul]; norm_num
  have hsq : sqNorm ((2 : ℝ) • Xz j z) = sqNorm z := by
    rw [AHEndAux.sqNorm_smul, sqNorm_Xz]; ring
  have hb := AHEndAux.norm_df_z_le AH z ((2 : ℝ) • Xz j z) hz hz4 (by rw [hsq])
  rw [hsq] at hb
  have hlin : mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z (Xz j z) =
      (1 / 2 : ℝ) • mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z ((2 : ℝ) • Xz j z) := by
    exact (congrArg (fun v : C2 => mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap z v) h2).trans (map_smul _ _ _)
  rw [hlin, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  nlinarith [hb]

/-- Helper for `exists_mu` (the core-structure lemma, (Y3)). -/
theorem xi_norm_continuous (AH : AtiyahHitchinData) (j : Fin 3) :
    Continuous fun y : AH.Y => ‖xi AH j y‖ := by
  have h := (AHXiAux2.gen_normSq_smooth AH j).continuous
  have h2 : (fun y : AH.Y => ‖xi AH j y‖) =
      fun y => Real.sqrt (@inner ℝ (TangentSpace 𝓘₄ y) _ (AHXiAux2.gen AH j y) (AHXiAux2.gen AH j y)) := by
    funext y
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rfl
  rw [h2]
  exact h.sqrt


variable (AH : AtiyahHitchinData)
/-- entries of `rotAxis` are differentiable in `s` -/
theorem rotAxis_hasDerivAt (j a b : Fin 3) :
    HasDerivAt (fun s : ℝ => rotAxis j s a b) (deriv (fun s : ℝ => rotAxis j s a b) 0) 0 := by
  have : DifferentiableAt ℝ (fun s : ℝ => rotAxis j s a b) 0 := by
    unfold rotAxis
    simp only [Matrix.of_apply]
    split_ifs <;> fun_prop
  exact this.hasDerivAt

/-- Helper for `exists_mu` (the core-structure lemma, (Y3)). -/
theorem lie_W (j k : Fin 3) (y : AH.Y) :
    TauCeti.mlieDerivForm (xi AH j) (AH.W k).val y =
      ∑ l, deriv (fun s : ℝ => rotAxis j s k l) 0 • (AH.W l).val y := by
  have hid : ∀ᶠ x in 𝓝 y, AH.rot (rotSO3 j 0) x = x := by
    refine Eventually.of_forall fun x => ?_
    rw [AHXiAux2.rotSO3_zero, AH.rot_one]
  have hF := AH.rot_gen_smooth j
  have hsm : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘₄) 𝓘₄ 2
      (fun p : ℝ × AH.Y => AH.rot (rotSO3 j p.1) p.2) (0, y) :=
    (hF.contMDiffAt).of_le (by simp)
  have key : ∀ f : ℝ → AH.Y, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘₄ f 0 →
      HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘₄ f 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv 𝓘(ℝ, ℝ) 𝓘₄ f 0 (1 : ℝ))) := by
    intro f hf
    have h2 := hf.hasMFDerivAt
    have hL : (1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv 𝓘(ℝ, ℝ) 𝓘₄ f 0 (1 : ℝ)) = mfderiv 𝓘(ℝ, ℝ) 𝓘₄ f 0 := by
      refine ContinuousLinearMap.ext fun v => ?_
      have := (mfderiv 𝓘(ℝ, ℝ) 𝓘₄ f 0).map_smul v (1 : ℝ)
      refine this.symm.trans ?_
      congr 1
      exact mul_one v
    rw [hL]; exact h2
  have hvel : ∀ᶠ x in 𝓝 y, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘₄ (fun u : ℝ => AH.rot (rotSO3 j u) x) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (xi AH j (AH.rot (rotSO3 j 0) x))) := by
    refine Eventually.of_forall fun x => ?_
    have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘₄ ∞ (fun u : ℝ => AH.rot (rotSO3 j u) x) :=
      ContMDiff.comp (g := fun p : ℝ × AH.Y => AH.rot (rotSO3 j p.1) p.2) (f := fun u : ℝ => (u, x)) hF
        (contMDiff_id.prodMk (contMDiff_const (c := x)))
    have h2 := key _ (h1.mdifferentiableAt (x := 0) (by simp))
    have e : AH.rot (rotSO3 j 0) x = x := by rw [AHXiAux2.rotSO3_zero, AH.rot_one]
    have efun : (fun s : ℝ => AH.rot (rotSO3 j s) (AH.rot (rotSO3 j 0) x)) =
        fun s : ℝ => AH.rot (rotSO3 j s) x := by simp only [e]
    have hx : xi AH j (AH.rot (rotSO3 j 0) x) =
        mfderiv 𝓘(ℝ, ℝ) 𝓘₄ (fun u : ℝ => AH.rot (rotSO3 j u) x) 0 (1 : ℝ) := by
      unfold xi
      rw [efun]
      rfl
    rw [hx]; exact h2
  have h := TauCeti.hasDerivAt_mpullback_of_eq_id (I := 𝓘₄)
    (ψ := fun s x => AH.rot (rotSO3 j s) x) (V := xi AH j) (t := 0) y hid hsm hvel
    ((AH.W k).mdifferentiableAt y)
  have h' : HasDerivAt (F := E4 [⋀^Fin 2]→L[ℝ] ℝ)
      (fun u : ℝ => TauCeti.mpullback 𝓘₄ 𝓘₄ (AH.rot (rotSO3 j u)) (AH.W k).val y)
      (∑ l, deriv (fun s : ℝ => rotAxis j s k l) 0 • (AH.W l).val y) 0 := by
    have hs : ∀ u : ℝ, TauCeti.mpullback 𝓘₄ 𝓘₄ (AH.rot (rotSO3 j u)) (AH.W k).val y =
        ∑ l, (rotAxis j u k l) • (AH.W l).val y := by
      intro u
      have := congrArg (fun F => F.val y) (AH.W_rot (rotSO3 j u) k)
      simp only [TauCeti.SmoothForm.coe_mpullback] at this
      rw [this]
      simp [Finset.sum_apply]
      rfl
    simp_rw [hs]
    exact HasDerivAt.fun_sum fun l _ => (rotAxis_hasDerivAt j k l).smul_const ((AH.W l).val y : E4 [⋀^Fin 2]→L[ℝ] ℝ)
  exact h.unique h'


/-- `ι_{ξ_j} W_k` as a smooth 1-form. -/
noncomputable def aForm (j k : Fin 3) : TauCeti.SmoothForm 𝓘₄ AH.Y ℝ 1 :=
  ⟨TauCeti.RoughForm.interior (xi AH j) (AH.W k).val,
    (((AH.W k).isSmoothForm).interior (xi_smooth AH j)).mem_smoothBundleForms⟩

/-- `μ_i = ½(ι_{ξ_{i+1}}W_{i+2} - ι_{ξ_{i+2}}W_{i+1})`. -/
noncomputable def muForm (i : Fin 3) : TauCeti.SmoothForm 𝓘₄ AH.Y ℝ 1 :=
  (1 / 2 : ℝ) • (aForm AH (i + 1) (i + 2) - aForm AH (i + 2) (i + 1))

/-- Helper for `exists_mu` (the core-structure lemma, (Y3)). -/
theorem mextDeriv_aForm (j k : Fin 3) (y : AH.Y) :
    TauCeti.mextDeriv (aForm AH j k).val y = TauCeti.mlieDerivForm (xi AH j) (AH.W k).val y := by
  have hc : (AH.W k).IsClosed := by
    rw [TauCeti.SmoothForm.isClosed_def]
    have h := congrArg Subtype.val (AH.W_closed k)
    simpa using h
  have := TauCeti.SmoothForm.mlieDerivForm_eq_mextDeriv_interior (φ := AH.W k)
    (ContMDiff.mdifferentiable (xi_smooth AH j) (by simp)) hc
  show TauCeti.mextDeriv (TauCeti.RoughForm.interior (xi AH j) (AH.W k).val) y = _
  rw [← this]


/-- Helper for `exists_mu` (the core-structure lemma, (Y3)). -/
theorem xi_growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : Fin 3) (y : AH.Y), ‖xi AH j y‖ ≤ C * (1 + AH.r y) := by
  set R : ℝ := max AH.R₁ 4 with hR
  have hcpt : IsCompact {y : AH.Y | AH.r y ≤ R} := by
    have h1 := (AH.r_tendsto).eventually (Filter.eventually_ge_atTop (R + 1))
    obtain ⟨K, hK, hKs⟩ := Filter.mem_cocompact.1 h1
    refine IsCompact.of_isClosed_subset hK (isClosed_le AH.r_continuous continuous_const) ?_
    intro y hy
    by_contra hyK
    have := hKs hyK
    simp only [Set.mem_setOf_eq] at this hy
    linarith
  set f : AH.Y → ℝ := fun y => ‖xi AH 0 y‖ + ‖xi AH 1 y‖ + ‖xi AH 2 y‖ with hf
  have hfc : Continuous f :=
    ((xi_norm_continuous AH 0).add (xi_norm_continuous AH 1)).add (xi_norm_continuous AH 2)
  obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuousOn hfc.continuousOn
  have hj : ∀ (j : Fin 3) (y : AH.Y), ‖xi AH j y‖ ≤ f y := by
    intro j y
    have := norm_nonneg (xi AH 0 y); have := norm_nonneg (xi AH 1 y); have := norm_nonneg (xi AH 2 y)
    fin_cases j <;> simp only [hf] <;> simp <;> linarith
  have hC0 : 0 ≤ AH.C 0 := AHEndAux.C0_nonneg AH
  refine ⟨max (2 * Real.sqrt (12 + AH.C 0)) (max B 0), by positivity, fun j y => ?_⟩
  have hr0 := AH.r_nonneg y
  by_cases hy : AH.r y ≤ R
  · have h1 := hB y hy
    rw [Real.norm_eq_abs] at h1
    have h2 : ‖xi AH j y‖ ≤ max B 0 := (hj j y).trans ((le_abs_self _).trans h1) |>.trans (le_max_left _ _)
    have h3 : max B 0 ≤ max (2 * Real.sqrt (12 + AH.C 0)) (max B 0) := le_max_right _ _
    have h4 : 0 ≤ max (2 * Real.sqrt (12 + AH.C 0)) (max B 0) := (le_max_right _ _).trans' (le_max_right _ _)
    nlinarith
  · push_neg at hy
    obtain ⟨z, hz, hzy⟩ := AH.endMap_surj y (lt_of_le_of_lt (le_max_left _ _) hy)
    have hrz : AH.r y = sqNorm z := by rw [← hzy]; exact AH.r_endMap z hz
    have h4 : 4 ≤ sqNorm z := by rw [← hrz]; exact (le_max_right _ _).trans hy.le
    have := xi_endMap_norm AH j z hz h4
    rw [hzy, ← hrz] at this
    have hm : 2 * Real.sqrt (12 + AH.C 0) ≤ max (2 * Real.sqrt (12 + AH.C 0)) (max B 0) := le_max_left _ _
    nlinarith [mul_le_mul_of_nonneg_right hm (by linarith : (0:ℝ) ≤ 1 + AH.r y)]


/-- Helper for `exists_mu` (the core-structure lemma, (Y3)). -/
theorem mextDeriv_muForm (i : Fin 3) (y : AH.Y) :
    TauCeti.mextDeriv (muForm AH i).val y = (AH.W i).val y := by
  have h : TauCeti.mextDerivₗ 𝓘₄ 1 (muForm AH i) = (1 / 2 : ℝ) •
      (TauCeti.mextDerivₗ 𝓘₄ 1 (aForm AH (i + 1) (i + 2)) -
        TauCeti.mextDerivₗ 𝓘₄ 1 (aForm AH (i + 2) (i + 1))) := by
    simp [muForm, map_sub, map_smul]
  have h2 := congrArg (fun F => F.val y) h
  simp only [TauCeti.mextDerivₗ_apply, Submodule.coe_smul, Submodule.coe_sub, Pi.smul_apply,
    Pi.sub_apply] at h2
  rw [h2, mextDeriv_aForm, mextDeriv_aForm, lie_W, lie_W]
  fin_cases i <;> simp [Fin.sum_univ_three, rotAxis] <;> module

/-- Helper for `exists_mu` (the core-structure lemma, (Y3)). -/
theorem norm_aForm_le (j k : Fin 3) (y : AH.Y) : ‖(aForm AH j k).val y‖ ≤ ‖xi AH j y‖ := by
  refine (ContinuousAlternatingMap.opNorm_le_iff (norm_nonneg _)).2 fun m => ?_
  have h1 : (aForm AH j k).val y m = (AH.W k).val y ![xi AH j y, m 0] := by
    show (AH.W k).val y (Matrix.vecCons (xi AH j y) m) = _
    congr 1
    ext i; fin_cases i <;> rfl
  rw [h1]
  have h2 := AH.W_eq_inner k y (xi AH j y) (m 0)
  have h3 : (AH.W k).val y ![xi AH j y, m 0] = @inner ℝ (TangentSpace 𝓘₄ y) _ (AH.I k y (xi AH j y)) (m 0) := h2
  rw [h3, Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [AHXiAux1.I_isometry' AH k y (xi AH j y)]
  simp

/-- Helper for `exists_mu` (the core-structure lemma, (Y3)). -/
theorem exists_mu_aux : ∃ (C : ℝ) (μ : Fin 3 → TauCeti.RoughForm 𝓘₄ AH.Y ℝ 1),
    (∀ i, TauCeti.IsSmoothForm 𝓘₄ ∞ (μ i)) ∧
    (∀ i y, TauCeti.mextDeriv (μ i) y = (AH.W i).val y) ∧
    ∀ i y, Real.sqrt (TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 1 (μ i y) (μ i y)) ≤
      C * (1 + AH.r y) := by
  obtain ⟨C, hC0, hC⟩ := xi_growth AH
  refine ⟨C, fun i => (muForm AH i).val, fun i => (muForm AH i).isSmoothForm,
    fun i y => mextDeriv_muForm AH i y, fun i y => ?_⟩
  rw [ContinuousAlternatingMap.sqrt_alternatingFormInner_self_one]
  have h1 : (muForm AH i).val y = (1 / 2 : ℝ) • ((aForm AH (i + 1) (i + 2)).val y -
      (aForm AH (i + 2) (i + 1)).val y) := rfl
  have key : ∀ (a b : TangentSpace 𝓘₄ y [⋀^Fin 1]→L[ℝ] ℝ), ‖(1 / 2 : ℝ) • (a - b)‖ ≤ (‖a‖ + ‖b‖) / 2 := by
    intro a b
    have h1 := norm_smul_le (1 / 2 : ℝ) (a - b)
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)] at h1
    have := norm_sub_le a b
    linarith
  have h2 := key ((aForm AH (i + 1) (i + 2)).val y) ((aForm AH (i + 2) (i + 1)).val y)
  have h3 := hC (i + 1) y
  have h4 := hC (i + 2) y
  have h5 := norm_aForm_le AH (i + 1) (i + 2) y
  have h6 := norm_aForm_le AH (i + 2) (i + 1) y
  have h7 : ‖(fun i => (muForm AH i).val) i y‖ ≤ (‖(aForm AH (i + 1) (i + 2)).val y‖ +
      ‖(aForm AH (i + 2) (i + 1)).val y‖) / 2 := by
    rw [h1] at *
    exact h2
  linarith

end CoreCorrectionAux
end Approx
end EinsteinSmallDiameter
