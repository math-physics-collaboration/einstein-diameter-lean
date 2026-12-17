import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN4Defs

/-!
# `arrN_GE`: the split identity for `φ₀^b`

`lift^*φ₀^b = φ_A + basicPull φ_ext⁰` at the points of the tube (copy of `ExtX4.phiAdd_lift_eval` and
`ExtX4.split_identity_X4` with every `c_F := 1`).
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNearN4

open Construction Existence Nil AHEndModel AHEndAux PcbPlus EndDefs Models ExtX4 ArrNear

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- `φ₀^b` written as `phiAdd` with every `c_F := 1` (same shape as the definition of `phiAdd`). -/
noncomputable def phiStd0' (I : ConstructionInput) : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ 3 :=
  fun p ↦
    let J0 : Existence.Alt 2 := -w11 (eC 0 p) (eC 5 p) - w11 (eC 1 p) (eC 3 p) + w11 (eC 2 p) (eC 4 p)
    (w12 (Existence.atPoint (thetaCover I.D).val p) J0 +
      e3 0 1 2 p + e3 0 3 4 p + e3 2 3 5 p + e3 1 4 5 p : Existence.Alt 3)

theorem n4_phiStd0'_eq (I : ConstructionInput) : phiStd0' I = phiStd0 I := by
  funext p
  simp only [phiStd0', phiStd0, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, kTh, kE, e3, w12, w11, eC, atPoint]
  have key : ∀ (t : Alt 1) (a b c : Alt 2),
      ContinuousAlternatingMap.wedge t (-a - b + c) = -(ContinuousAlternatingMap.wedge t a) -
        ContinuousAlternatingMap.wedge t b + ContinuousAlternatingMap.wedge t c := by
    intro t a b c
    let f : Alt 2 →+ Alt 3 := AddMonoidHom.mk' (fun x ↦ ContinuousAlternatingMap.wedge t x)
      (ContinuousAlternatingMap.wedge_add_right t)
    have : f (-a - b + c) = -f a - f b + f c := by rw [map_add, map_sub, map_neg]
    exact this
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (key _ _ _ _) rfl) rfl) rfl) rfl

theorem n4_phiStd0_eval_vec (I : ConstructionInput) (p₀ : BulkCover I.D) (v1 v2 v3 : E7) :
    Existence.atPoint (phiStd0 I) p₀ ![v1, v2, v3] =
      (Existence.atPoint (thetaCover I.D).val p₀ ![v1] *
          (-(eC 0 p₀ ![v2] * eC 5 p₀ ![v3] - eC 0 p₀ ![v3] * eC 5 p₀ ![v2]) -
            (eC 1 p₀ ![v2] * eC 3 p₀ ![v3] - eC 1 p₀ ![v3] * eC 3 p₀ ![v2]) +
            (eC 2 p₀ ![v2] * eC 4 p₀ ![v3] - eC 2 p₀ ![v3] * eC 4 p₀ ![v2])) -
        Existence.atPoint (thetaCover I.D).val p₀ ![v2] *
          (-(eC 0 p₀ ![v1] * eC 5 p₀ ![v3] - eC 0 p₀ ![v3] * eC 5 p₀ ![v1]) -
            (eC 1 p₀ ![v1] * eC 3 p₀ ![v3] - eC 1 p₀ ![v3] * eC 3 p₀ ![v1]) +
            (eC 2 p₀ ![v1] * eC 4 p₀ ![v3] - eC 2 p₀ ![v3] * eC 4 p₀ ![v1])) +
        Existence.atPoint (thetaCover I.D).val p₀ ![v3] *
          (-(eC 0 p₀ ![v1] * eC 5 p₀ ![v2] - eC 0 p₀ ![v2] * eC 5 p₀ ![v1]) -
            (eC 1 p₀ ![v1] * eC 3 p₀ ![v2] - eC 1 p₀ ![v2] * eC 3 p₀ ![v1]) +
            (eC 2 p₀ ![v1] * eC 4 p₀ ![v2] - eC 2 p₀ ![v2] * eC 4 p₀ ![v1]))) +
      ((eC 0 p₀ ![v1] * (eC 1 p₀ ![v2] * eC 2 p₀ ![v3] - eC 1 p₀ ![v3] * eC 2 p₀ ![v2]) -
            eC 0 p₀ ![v2] * (eC 1 p₀ ![v1] * eC 2 p₀ ![v3] - eC 1 p₀ ![v3] * eC 2 p₀ ![v1]) +
            eC 0 p₀ ![v3] * (eC 1 p₀ ![v1] * eC 2 p₀ ![v2] - eC 1 p₀ ![v2] * eC 2 p₀ ![v1])) +
        (eC 0 p₀ ![v1] * (eC 3 p₀ ![v2] * eC 4 p₀ ![v3] - eC 3 p₀ ![v3] * eC 4 p₀ ![v2]) -
            eC 0 p₀ ![v2] * (eC 3 p₀ ![v1] * eC 4 p₀ ![v3] - eC 3 p₀ ![v3] * eC 4 p₀ ![v1]) +
            eC 0 p₀ ![v3] * (eC 3 p₀ ![v1] * eC 4 p₀ ![v2] - eC 3 p₀ ![v2] * eC 4 p₀ ![v1])) +
        (eC 2 p₀ ![v1] * (eC 3 p₀ ![v2] * eC 5 p₀ ![v3] - eC 3 p₀ ![v3] * eC 5 p₀ ![v2]) -
            eC 2 p₀ ![v2] * (eC 3 p₀ ![v1] * eC 5 p₀ ![v3] - eC 3 p₀ ![v3] * eC 5 p₀ ![v1]) +
            eC 2 p₀ ![v3] * (eC 3 p₀ ![v1] * eC 5 p₀ ![v2] - eC 3 p₀ ![v2] * eC 5 p₀ ![v1])) +
        (eC 1 p₀ ![v1] * (eC 4 p₀ ![v2] * eC 5 p₀ ![v3] - eC 4 p₀ ![v3] * eC 5 p₀ ![v2]) -
            eC 1 p₀ ![v2] * (eC 4 p₀ ![v1] * eC 5 p₀ ![v3] - eC 4 p₀ ![v3] * eC 5 p₀ ![v1]) +
            eC 1 p₀ ![v3] * (eC 4 p₀ ![v1] * eC 5 p₀ ![v2] - eC 4 p₀ ![v2] * eC 5 p₀ ![v1]))) := by
  rw [← n4_phiStd0'_eq]
  have hphi : Existence.atPoint (phiStd0' I) p₀ =
      (w12 (Existence.atPoint (thetaCover I.D).val p₀)
        (-w11 (eC 0 p₀) (eC 5 p₀) - w11 (eC 1 p₀) (eC 3 p₀) + w11 (eC 2 p₀) (eC 4 p₀)) +
        e3 0 1 2 p₀ + e3 0 3 4 p₀ + e3 2 3 5 p₀ + e3 1 4 5 p₀ : Existence.Alt 3) := rfl
  rw [hphi]
  simp only [ContinuousAlternatingMap.add_apply]
  unfold e3 w12 w11
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.neg_apply,
    wedge12_applyX4, ContinuousAlternatingMap.wedge_apply_one_one]
  ring

theorem n4_phiStd0_lift_eval (I : ConstructionInput) (Fm : Fam) (x₀ : E3 × C2) (hx : x₀ ∈ tubeDom I.P)
    (p₀ : BulkCover I.D) (hp : p₀.1 = I.N.lift Fm x₀) (u1 u2 u3 : E3 × C2) :
    Existence.atPoint (phiStd0 I) p₀ ![mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (I.N.lift Fm) x₀ u1,
      mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (I.N.lift Fm) x₀ u2, mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (I.N.lift Fm) x₀ u3] =
    ((I.P.gs * theta x₀.2 u1.2 + I.N.A Fm (ptX I.P x₀) (udX I.P x₀ u1)) *
        j0v I.P Fm (ptX I.P x₀) (udX I.P x₀ u2) (udX I.P x₀ u3) -
      (I.P.gs * theta x₀.2 u2.2 + I.N.A Fm (ptX I.P x₀) (udX I.P x₀ u2)) *
        j0v I.P Fm (ptX I.P x₀) (udX I.P x₀ u1) (udX I.P x₀ u3) +
      (I.P.gs * theta x₀.2 u3.2 + I.N.A Fm (ptX I.P x₀) (udX I.P x₀ u3)) *
        j0v I.P Fm (ptX I.P x₀) (udX I.P x₀ u1) (udX I.P x₀ u2)) +
    (ExtX4.w3 I.P Fm (ptX I.P x₀) 0 1 2 (udX I.P x₀ u1) (udX I.P x₀ u2) (udX I.P x₀ u3) +
      ExtX4.w3 I.P Fm (ptX I.P x₀) 0 3 4 (udX I.P x₀ u1) (udX I.P x₀ u2) (udX I.P x₀ u3) +
      ExtX4.w3 I.P Fm (ptX I.P x₀) 2 3 5 (udX I.P x₀ u1) (udX I.P x₀ u2) (udX I.P x₀ u3) +
      ExtX4.w3 I.P Fm (ptX I.P x₀) 1 4 5 (udX I.P x₀ u1) (udX I.P x₀ u2) (udX I.P x₀ u3)) := by
  have hb := fun u => bridge_vec I Fm x₀ hx p₀ hp u
  refine (n4_phiStd0_eval_vec I p₀ _ _ _).trans ?_
  simp only [(hb u1).1, (hb u2).1, (hb u3).1, (hb u1).2, (hb u2).2, (hb u3).2, eLin_eq_hv]
  simp only [j0v, ExtX4.w3, ExtX4.w2, ptX, udX]

/-- `phiExt0NX` on three vectors. -/
theorem n4_phiExt0_eval (P : Params) (Fm : Fam) (Ah : NX → (NX →L[ℝ] ℝ)) (p u v w : NX) :
    phiExt0NX P Fm Ah p ![u, v, w] =
      ((Ah p u - thetaLinNX P p ![u]) * j0v P Fm p v w - (Ah p v - thetaLinNX P p ![v]) * j0v P Fm p u w +
        (Ah p w - thetaLinNX P p ![w]) * j0v P Fm p u v) +
      ((1 - wA P Fm Fam.F0 p.2) * ExtX4.w3 P Fm p 0 1 2 u v w +
        (1 - wA P Fm Fam.F3 p.2) * ExtX4.w3 P Fm p 0 3 4 u v w +
        (1 - wA P Fm Fam.F1 p.2) * ExtX4.w3 P Fm p 2 3 5 u v w +
        (1 - wA P Fm Fam.F2 p.2) * ExtX4.w3 P Fm p 1 4 5 u v w) := by
  have e0 : nxPullB P Fm (baseV P Fam.F0) = nxPullB P Fm (baseE3 P 0 1 2) := rfl
  have e3 : nxPullB P Fm (baseV P Fam.F3) = nxPullB P Fm (baseE3 P 0 3 4) := rfl
  have e1 : nxPullB P Fm (baseV P Fam.F1) = nxPullB P Fm (baseE3 P 2 3 5) := rfl
  have e2 : nxPullB P Fm (baseV P Fam.F2) = nxPullB P Fm (baseE3 P 1 4 5) := rfl
  unfold phiExt0NX
  rw [ContinuousAlternatingMap.add_apply, wedge12_applyX4]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, e0, e3, e1, e2,
    pullB_baseE3_apply, pullB_baseJ0_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero]

/-- **The split identity for `φ₀^b`.** At a point `w` of the tube with `p.1 = lift Fm w`, for `Ah = A_F` on `{|X| < r₁}`:
`(φ₀^b)_p ∘ D lift_w = φ_A(w) + (basicPull φ_ext⁰)(w)`. -/
theorem n4_lift_split (I : ConstructionInput) (Fm : Fam) (Ah : NX → (NX →L[ℝ] ℝ))
    (hAh : ∀ p : NX, ‖p.2‖ < I.P.r1 → Ah p = I.N.A Fm p) (w : W) (hw : w ∈ tubeDom I.P)
    (p₀ : BulkCover I.D) (hp : p₀.1 = I.N.lift Fm w) :
    (Existence.atPoint (phiStd0 I) p₀).compContinuousLinearMap (mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ (I.N.lift Fm) w) =
      endPhiA I.P w.1 w.2 + basicPull I.P (phiExt0NX I.P Fm Ah) w := by
  have hz0 : 0 < sqNorm w.2 := hw.1
  have hr1' : I.P.gs * sqNorm w.2 < I.P.r1 := hw.2
  ext v
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : W, v = ![a, b, c] := ⟨v 0, v 1, v 2, by funext i; fin_cases i <;> rfl⟩
  have e1 : ((Existence.atPoint (phiStd0 I) p₀).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ (I.N.lift Fm) w)) ![a, b, c] =
      Existence.atPoint (phiStd0 I) p₀ ![mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ (I.N.lift Fm) w a,
        mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ (I.N.lift Fm) w b, mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ (I.N.lift Fm) w c] := by
    show (Existence.atPoint (phiStd0 I) p₀)
      (fun i => mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ (I.N.lift Fm) w ((![a, b, c] : Fin 3 → W) i)) = _
    congr 1
    funext i
    fin_cases i <;> rfl
  refine e1.trans ?_
  rw [n4_phiStd0_lift_eval I Fm w hw p₀ hp a b c]
  have e3 : basicPull I.P (phiExt0NX I.P Fm Ah) w ![a, b, c] =
      phiExt0NX I.P Fm Ah (ptX I.P w) ![udX I.P w a, udX I.P w b, udX I.P w c] := by
    unfold basicPull
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    show phiExt0NX I.P Fm Ah (endXmap I.P w) _ = _
    congr 1
    funext i
    fin_cases i <;> simp [endXmap_fderiv]
  show _ = (endPhiA I.P w.1 w.2 + basicPull I.P (phiExt0NX I.P Fm Ah) w) ![a, b, c]
  rw [ContinuousAlternatingMap.add_apply, endPhiA_eval, e3, n4_phiExt0_eval]
  have hAh' := hAh (ptX I.P w) (by rw [norm_ptX]; exact hr1')
  have hwA := fun F => wA_ptX I.P Fm F w hz0
  have hVt := V_table I.P Fm (ptX I.P w) (udX I.P w a) (udX I.P w b) (udX I.P w c) (endV w.2)
  simp only [hwA, hAh', j0v_perm I.P Fm (ptX I.P w)]
  simp only [ptX, udX] at hVt ⊢
  linear_combination hVt
