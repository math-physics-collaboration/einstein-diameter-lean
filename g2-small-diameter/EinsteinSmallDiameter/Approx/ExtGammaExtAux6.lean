import EinsteinSmallDiameter.Approx.ExtGammaExtAux5
import EinsteinSmallDiameter.Approx.ExtGammaExtAux4

/-!
# `ExtGammaExtAux6`: `split_identity`, scalar reduction

* `bridge_vec`: `θ̃(d lift u)` and `e^i(d lift u)` at a lifted point, in end coordinates (the vector form of `PcbPlus.bridge`).
* `phiAdd_lift_eval`: `φ_add` at a lifted point on three vectors `d lift (uᵢ)` as an explicit scalar expression.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Set

namespace EinsteinSmallDiameter
namespace Approx
namespace ExtX4

open Construction Existence Nil AHEndModel AHEndAux PcbPlus EndDefs
open Models

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem bridge_vec (I : ConstructionInput) (Fm : Fam) (x₀ : E3 × C2) (hx : x₀ ∈ tubeDom I.P)
    (p₀ : BulkCover I.D) (hp : p₀.1 = I.N.lift Fm x₀) (u : E3 × C2) :
    (Existence.atPoint (thetaCover I.D).val p₀)
        ![mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (I.N.lift Fm) x₀ u] =
      I.P.gs * theta x₀.2 u.2 + I.N.A Fm (x₀.1, I.P.gs • Xt x₀.2) (u.1, I.P.gs • fderiv ℝ Xt x₀.2 u.2) ∧
    ∀ i : Fin 6, eC i p₀ ![mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (I.N.lift Fm) x₀ u] =
      Curv.eLin I.P (chartF I.P Fm x₀.1 (I.P.gs • Xt x₀.2)) i
        (fderiv ℝ (Construction.PrequantumCert.npd6C I.P Fm) (x₀.1, I.P.gs • Xt x₀.2)
          (u.1, I.P.gs • fderiv ℝ Xt x₀.2 u.2)) := by
  have hnh : tubeDom I.P ∈ nhds x₀ := (isOpen_tubeDom I.P).mem_nhds hx
  have hl : MDifferentiableAt 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (I.N.lift Fm) x₀ :=
    ((I.N.lift_smooth Fm).contMDiffAt hnh).mdifferentiableAt (by simp)
  set v : E7 := mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (I.N.lift Fm) x₀ u with hv
  -- the vector identity
  have hprojd : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E6) I.D.proj (I.N.lift Fm x₀) :=
    (I.D.proj_smooth.mdifferentiable (by simp)) _
  have hchain := mfderiv_comp x₀ hprojd hl
  have hKV1 : ∀ y : I.D.P, y = I.N.lift Fm x₀ →
      mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E6) I.D.proj y v = mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E6) (I.D.proj ∘ I.N.lift Fm) x₀ u := by
    intro y hy; subst hy
    exact (congrArg (fun L => L u) hchain).symm
  have hpm : DifferentiableAt ℝ (fun y : E3 × C2 => toE6 (chartF I.P Fm y.1 (I.P.gs • Xt y.2))) x₀ := by
    have : (fun y : E3 × C2 => toE6 (chartF I.P Fm y.1 (I.P.gs • Xt y.2))) =
        Construction.PrequantumCert.npd6C I.P Fm ∘ ptMap I.P := rfl
    rw [this]
    exact ((BulkTorsion.pcb_npd6C_diff I.P Fm) _).comp x₀ (ptMap_hasFDerivAt I.P x₀).differentiableAt
  obtain ⟨hfm, hff⟩ := mfderiv_toE6_map (fun y : E3 × C2 => chartF I.P Fm y.1 (I.P.gs • Xt y.2)) x₀ hpm
  have hev : (fun y => (((I.D.proj (I.N.lift Fm y) : HcircOpens)) : H)) =ᶠ[nhds x₀]
      fun y : E3 × C2 => chartF I.P Fm y.1 (I.P.gs • Xt y.2) := by
    filter_upwards [hnh] with y hy
    exact I.N.lift_proj Fm y hy
  have hvald : MDifferentiableAt 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E6) (I.D.proj ∘ I.N.lift Fm) x₀ :=
    hprojd.comp x₀ hl
  have hcv : mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E6) (fun y => (((I.D.proj (I.N.lift Fm y) : HcircOpens)) : H)) x₀ u =
      mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E6) (I.D.proj ∘ I.N.lift Fm) x₀ u := by
    have h1 := mfderiv_comp (I := 𝓘(ℝ, E3 × C2)) (I' := 𝓘(ℝ, E6)) (I'' := 𝓘(ℝ, E6)) x₀
      (g := (Subtype.val : HcircOpens → H)) (f := I.D.proj ∘ I.N.lift Fm)
      ((contMDiff_subtypeVal (n := ∞)).mdifferentiableAt (by simp)) hvald
    have h2 := congrArg (fun L => L u) h1
    refine h2.trans ?_
    exact TauCeti.Manifold.mfderiv_subtype_val_apply (I := 𝓘(ℝ, E6)) (U := HcircOpens) _ _
  have hKV2 : mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E6) (I.D.proj ∘ I.N.lift Fm) x₀ u =
      fderiv ℝ (Construction.PrequantumCert.npd6C I.P Fm) (ptMap I.P x₀) (fderiv ℝ (ptMap I.P) x₀ u) := by
    have hf1 := hfm.hasMFDerivAt.congr_of_eventuallyEq hev
    have hf2 := congrArg (fun L => L u) hf1.mfderiv
    have hcast : ∀ (a b : H) (w : TangentSpace 𝓘(ℝ, E6) a), (tangentSpaceCast 𝓘(ℝ, E6) a b) w = w :=
      fun _ _ _ => rfl
    rw [← hcv]
    refine hf2.trans ?_
    show (mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E6) (fun y : E3 × C2 => chartF I.P Fm y.1 (I.P.gs • Xt y.2)) x₀ u) = _
    rw [hff u]
    have : (fun y : E3 × C2 => toE6 (chartF I.P Fm y.1 (I.P.gs • Xt y.2))) =
        Construction.PrequantumCert.npd6C I.P Fm ∘ ptMap I.P := rfl
    rw [this, fderiv_comp x₀ ((BulkTorsion.pcb_npd6C_diff I.P Fm) _) (ptMap_hasFDerivAt I.P x₀).differentiableAt]
    rfl
  have hKV : mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E6) I.D.proj p₀.1 v =
      fderiv ℝ (Construction.PrequantumCert.npd6C I.P Fm) (ptMap I.P x₀) (fderiv ℝ (ptMap I.P) x₀ u) :=
    (hKV1 p₀.1 hp).trans hKV2
  have hbp : bulkProj I.D p₀ = chartF I.P Fm x₀.1 (I.P.gs • Xt x₀.2) := by
    show ((I.D.proj p₀.1 : HcircOpens) : H) = _
    rw [hp]; exact I.N.lift_proj Fm x₀ hx
  have hθ : (Existence.atPoint (thetaCover I.D).val p₀) ![v] =
      I.P.gs * theta x₀.2 u.2 + I.N.A Fm (x₀.1, I.P.gs • Xt x₀.2) (u.1, I.P.gs • fderiv ℝ Xt x₀.2 u.2) := by
    rw [BulkTorsion.bt_theta_apply I.D p₀ v, hp]
    exact I.N.lift_theta Fm x₀ hx u
  have he : ∀ i : Fin 6, eC i p₀ ![v] = Curv.eLin I.P (chartF I.P Fm x₀.1 (I.P.gs • Xt x₀.2)) i
      (fderiv ℝ (Construction.PrequantumCert.npd6C I.P Fm) (ptMap I.P x₀) (fderiv ℝ (ptMap I.P) x₀ u)) := by
    intro i
    rw [BulkTorsion.bt_eC_apply I i p₀ v, hKV, hbp]
    rfl
  refine ⟨hθ, fun i => ?_⟩
  rw [he i, fderiv_ptMap]
  rfl

/-- The point `(n, g_s Xt z)` of `NX` over the point `(n, z)` of `W`, and the vector `(u₁, g_s dXt u₂)`. -/
noncomputable def ptX (P : Params) (x : E3 × C2) : NX := (x.1, P.gs • Xt x.2)

noncomputable def udX (P : Params) (x : E3 × C2) (u : E3 × C2) : NX := (u.1, P.gs • fderiv ℝ Xt x.2 u.2)

theorem eLin_eq_hv (P : Params) (Fm : Fam) (x₀ u : E3 × C2) (i : Fin 6) :
    Curv.eLin P (chartF P Fm x₀.1 (P.gs • Xt x₀.2)) i
      (fderiv ℝ (Construction.PrequantumCert.npd6C P Fm) (x₀.1, P.gs • Xt x₀.2)
        (u.1, P.gs • fderiv ℝ Xt x₀.2 u.2)) = hv P Fm i (ptX P x₀) (udX P x₀ u) :=
  hatE_eq P Fm (ptX P x₀) (udX P x₀ u) i

theorem phiAdd_eval_vec (I : ConstructionInput) (p₀ : BulkCover I.D) (v1 v2 v3 : E7) :
    Existence.atPoint (phiAdd I) p₀ ![v1, v2, v3] =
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
      (cF I.P Fam.F0 (bulkProj I.D p₀) *
          (eC 0 p₀ ![v1] * (eC 1 p₀ ![v2] * eC 2 p₀ ![v3] - eC 1 p₀ ![v3] * eC 2 p₀ ![v2]) -
            eC 0 p₀ ![v2] * (eC 1 p₀ ![v1] * eC 2 p₀ ![v3] - eC 1 p₀ ![v3] * eC 2 p₀ ![v1]) +
            eC 0 p₀ ![v3] * (eC 1 p₀ ![v1] * eC 2 p₀ ![v2] - eC 1 p₀ ![v2] * eC 2 p₀ ![v1])) +
        cF I.P Fam.F3 (bulkProj I.D p₀) *
          (eC 0 p₀ ![v1] * (eC 3 p₀ ![v2] * eC 4 p₀ ![v3] - eC 3 p₀ ![v3] * eC 4 p₀ ![v2]) -
            eC 0 p₀ ![v2] * (eC 3 p₀ ![v1] * eC 4 p₀ ![v3] - eC 3 p₀ ![v3] * eC 4 p₀ ![v1]) +
            eC 0 p₀ ![v3] * (eC 3 p₀ ![v1] * eC 4 p₀ ![v2] - eC 3 p₀ ![v2] * eC 4 p₀ ![v1])) +
        cF I.P Fam.F1 (bulkProj I.D p₀) *
          (eC 2 p₀ ![v1] * (eC 3 p₀ ![v2] * eC 5 p₀ ![v3] - eC 3 p₀ ![v3] * eC 5 p₀ ![v2]) -
            eC 2 p₀ ![v2] * (eC 3 p₀ ![v1] * eC 5 p₀ ![v3] - eC 3 p₀ ![v3] * eC 5 p₀ ![v1]) +
            eC 2 p₀ ![v3] * (eC 3 p₀ ![v1] * eC 5 p₀ ![v2] - eC 3 p₀ ![v2] * eC 5 p₀ ![v1])) +
        cF I.P Fam.F2 (bulkProj I.D p₀) *
          (eC 1 p₀ ![v1] * (eC 4 p₀ ![v2] * eC 5 p₀ ![v3] - eC 4 p₀ ![v3] * eC 5 p₀ ![v2]) -
            eC 1 p₀ ![v2] * (eC 4 p₀ ![v1] * eC 5 p₀ ![v3] - eC 4 p₀ ![v3] * eC 5 p₀ ![v1]) +
            eC 1 p₀ ![v3] * (eC 4 p₀ ![v1] * eC 5 p₀ ![v2] - eC 4 p₀ ![v2] * eC 5 p₀ ![v1]))) := by
  have hphi : Existence.atPoint (phiAdd I) p₀ =
      (w12 (Existence.atPoint (thetaCover I.D).val p₀)
        (-w11 (eC 0 p₀) (eC 5 p₀) - w11 (eC 1 p₀) (eC 3 p₀) + w11 (eC 2 p₀) (eC 4 p₀)) +
        cF I.P Fam.F0 (bulkProj I.D p₀) • e3 0 1 2 p₀ + cF I.P Fam.F3 (bulkProj I.D p₀) • e3 0 3 4 p₀ +
        cF I.P Fam.F1 (bulkProj I.D p₀) • e3 2 3 5 p₀ + cF I.P Fam.F2 (bulkProj I.D p₀) • e3 1 4 5 p₀ :
        Existence.Alt 3) := rfl
  rw [hphi]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  unfold e3 w12 w11
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.neg_apply,
    wedge12_applyX4, ContinuousAlternatingMap.wedge_apply_one_one]
  ring

theorem phiAdd_lift_eval (I : ConstructionInput) (Fm : Fam) (x₀ : E3 × C2) (hx : x₀ ∈ tubeDom I.P)
    (p₀ : BulkCover I.D) (hp : p₀.1 = I.N.lift Fm x₀) (u1 u2 u3 : E3 × C2) :
    Existence.atPoint (phiAdd I) p₀ ![mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (I.N.lift Fm) x₀ u1,
      mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (I.N.lift Fm) x₀ u2, mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (I.N.lift Fm) x₀ u3] =
    ((I.P.gs * theta x₀.2 u1.2 + I.N.A Fm (ptX I.P x₀) (udX I.P x₀ u1)) *
        j0v I.P Fm (ptX I.P x₀) (udX I.P x₀ u2) (udX I.P x₀ u3) -
      (I.P.gs * theta x₀.2 u2.2 + I.N.A Fm (ptX I.P x₀) (udX I.P x₀ u2)) *
        j0v I.P Fm (ptX I.P x₀) (udX I.P x₀ u1) (udX I.P x₀ u3) +
      (I.P.gs * theta x₀.2 u3.2 + I.N.A Fm (ptX I.P x₀) (udX I.P x₀ u3)) *
        j0v I.P Fm (ptX I.P x₀) (udX I.P x₀ u1) (udX I.P x₀ u2)) +
    (cF I.P Fam.F0 (chartF I.P Fm x₀.1 (I.P.gs • Xt x₀.2)) *
        w3 I.P Fm (ptX I.P x₀) 0 1 2 (udX I.P x₀ u1) (udX I.P x₀ u2) (udX I.P x₀ u3) +
      cF I.P Fam.F3 (chartF I.P Fm x₀.1 (I.P.gs • Xt x₀.2)) *
        w3 I.P Fm (ptX I.P x₀) 0 3 4 (udX I.P x₀ u1) (udX I.P x₀ u2) (udX I.P x₀ u3) +
      cF I.P Fam.F1 (chartF I.P Fm x₀.1 (I.P.gs • Xt x₀.2)) *
        w3 I.P Fm (ptX I.P x₀) 2 3 5 (udX I.P x₀ u1) (udX I.P x₀ u2) (udX I.P x₀ u3) +
      cF I.P Fam.F2 (chartF I.P Fm x₀.1 (I.P.gs • Xt x₀.2)) *
        w3 I.P Fm (ptX I.P x₀) 1 4 5 (udX I.P x₀ u1) (udX I.P x₀ u2) (udX I.P x₀ u3)) := by
  have hbp : bulkProj I.D p₀ = chartF I.P Fm x₀.1 (I.P.gs • Xt x₀.2) := by
    show ((I.D.proj p₀.1 : HcircOpens) : H) = _
    rw [hp]; exact I.N.lift_proj Fm x₀ hx
  have hb := fun u => bridge_vec I Fm x₀ hx p₀ hp u
  refine (phiAdd_eval_vec I p₀ _ _ _).trans ?_
  rw [hbp]
  simp only [(hb u1).1, (hb u2).1, (hb u3).1, (hb u1).2, (hb u2).2, (hb u3).2, eLin_eq_hv]
  simp only [j0v, w3, w2, ptX, udX]

end ExtX4
end Approx
end EinsteinSmallDiameter
