import EinsteinSmallDiameter.Approx.ExtGammaExtAux7

/-!
# `ExtGammaExtAux8`: `split_identity`, assembly

`split_identity_X4`: for a construction input `I` with `L₂ = L₃`, a regular connection `Ah` equal to `I.N.A Fm` on the tube
`‖X‖ < r₁`, and `om` with `LiftsPhiAdd I Fm (r_c/2) om`, `endCore^*om = φ_A + basicPull φ_ext` on
`{R₁ < |z|², r_c/2 ≤ g_s|z|²} ∩ endCore⁻¹(CoreCover)`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Set

namespace EinsteinSmallDiameter
namespace Approx
namespace ExtX4

open Construction Existence Nil AHEndModel AHEndAux PcbPlus EndDefs BulkTorsion
open Models

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem endXmap_fderiv (P : Params) (w a : W) : fderiv ℝ (endXmap P) w a = udX P w a := by
  have : endXmap P = ptMap P := rfl
  rw [this, fderiv_ptMap]
  rfl

theorem norm_ptX (P : Params) (w : W) : ‖(ptX P w).2‖ = P.gs * sqNorm w.2 := by
  show ‖P.gs • Xt w.2‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos P.gs_pos, Xt_norm]

theorem wA_ptX (P : Params) (Fm F : Fam) (w : W) (hz : 0 < sqNorm w.2) :
    wA P Fm F (ptX P w).2 = if F = Fm then 1 else endV w.2 := by
  unfold wA
  rw [norm_ptX]
  have hg := P.gs_pos
  by_cases hF : F = Fm
  · simp [hF]
  · simp only [hF, if_false, endV_eq]
    field_simp

theorem split_identity_X4 (I : ConstructionInput) (h23 : I.P.L2 = I.P.L3) (Fm : Fam)
    (Ah : NX → (NX →L[ℝ] ℝ)) (hAh : ∀ p : NX, ‖p.2‖ < I.P.r1 → Ah p = I.N.A Fm p)
    (om : TauCeti.RoughForm 𝓘₇ (CoreCover I.P I.AH) ℝ 3)
    (hlift : LiftsPhiAdd I Fm (Scales.rc I.P / 2) om) :
    PullsTo I.P I.AH om
      (fun w ↦ endPhiA I.P w.1 w.2 + basicPull I.P (phiExtNX I.P Fm Ah) w) (Scales.rc I.P / 2) := by
  intro w h hR1 hlo
  have hRrc : I.P.R < Scales.rc I.P / 2 := by
    have := I.P.R_lt_LT; unfold Scales.rc; linarith
  have hR2 := I.AH.two_lt_R₁
  have hz0 : 0 < sqNorm w.2 := by linarith
  have hrr : I.AH.r (I.AH.endMap w.2) = sqNorm w.2 := I.AH.r_endMap w.2 hR1
  have hr1' : I.P.gs * sqNorm w.2 < I.P.r1 := by
    have : I.P.gs * I.AH.r (I.AH.endMap w.2) < I.P.r1 := h
    rwa [hrr] at this
  have hR' : I.P.R < I.P.gs * sqNorm w.2 := lt_of_lt_of_le hRrc hlo
  set q : CoreCover I.P I.AH := ⟨endCore I.AH w, h⟩ with hq
  have hqz : q.1.2 = I.AH.endMap w.2 := rfl
  have hlo' : Scales.rc I.P / 2 ≤ I.P.gs * I.AH.r q.1.2 := by
    rw [hqz, hrr]; exact hlo
  obtain ⟨p, hp, hν⟩ := I.N.nu_lift Fm q w.2 hqz hR1 hR'
  obtain ⟨U, hU, hqU, ℓ, hℓ, hℓq, hνU, hom⟩ := hlift q p hlo' hν
  have hx : (q.1.1, w.2) ∈ tubeDom I.P := ⟨hz0, hr1'⟩
  ext v
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : W, v = ![a, b, c] := ⟨v 0, v 1, v 2, by funext i; fin_cases i <;> rfl⟩
  have hcore := split_core I h23 Fm q U ℓ hU hqU hℓ hνU w.2 hqz hR1 hR' hr1' p hp om (hom q hqU) ![a, b, c]
  have hD : ∀ x : W, mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore I.AH) w x =
      e37 (x.1, mfderiv 𝓘(ℝ, C2) 𝓘₄ I.AH.endMap w.2 x.2) := fun x => endProd_mfderiv I.AH w hR1 x
  have e1 : ((om q).compContinuousLinearMap (mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore I.AH) w)) ![a, b, c] =
      (atPoint om q) (fun i => e37 ((![a, b, c] i).1, mfderiv 𝓘(ℝ, C2) 𝓘₄ I.AH.endMap w.2 (![a, b, c] i).2)) := by
    exact congrArg (fun x => (om q) x) (funext fun i => hD _)
  have e2 : phiAdd I p (fun i => mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ (I.N.lift Fm) (q.1.1, w.2) (![a, b, c] i)) =
      Existence.atPoint (phiAdd I) p ![mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ (I.N.lift Fm) (q.1.1, w.2) a,
        mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ (I.N.lift Fm) (q.1.1, w.2) b, mfderiv 𝓘(ℝ, E3 × C2) 𝓘₇ (I.N.lift Fm) (q.1.1, w.2) c] := by
    show Existence.atPoint (phiAdd I) p _ = _
    congr 1
    funext i
    fin_cases i <;> rfl
  refine Eq.trans e1 ?_
  rw [hcore, e2, phiAdd_lift_eval I Fm (q.1.1, w.2) hx p hp a b c]
  have hqw : q.1.1 = w.1 := rfl
  simp only [hqw]
  have e3 : basicPull I.P (phiExtNX I.P Fm Ah) w ![a, b, c] =
      phiExtNX I.P Fm Ah (ptX I.P w) ![udX I.P w a, udX I.P w b, udX I.P w c] := by
    unfold basicPull
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    show phiExtNX I.P Fm Ah (endXmap I.P w) _ = _
    congr 1
    funext i
    fin_cases i <;> simp [endXmap_fderiv]
  show _ = (endPhiA I.P w.1 w.2 + basicPull I.P (phiExtNX I.P Fm Ah) w) ![a, b, c]
  rw [ContinuousAlternatingMap.add_apply, endPhiA_eval, e3, phiExt_eval]
  have hAh' := hAh (ptX I.P w) (by rw [norm_ptX]; exact hr1')
  have hwA := fun F => wA_ptX I.P Fm F w hz0
  have hVt := V_table I.P Fm (ptX I.P w) (udX I.P w a) (udX I.P w b) (udX I.P w c) (endV w.2)
  simp only [hwA, hAh', j0v_perm I.P Fm (ptX I.P w)]
  simp only [ptX, udX] at hVt ⊢
  linear_combination hVt

end ExtX4
end Approx
end EinsteinSmallDiameter
