import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesDefs

/-!
# `phiExt_d_jets`, helpers of `ExtGammaDJetLeavesComm`: `d` commutes with `nxFramed`, Leibniz rules on `NX`
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX

/-- `nxPt` is the affine map `η ↦ nxPt P n₀ 0 + nxFrameL P n₀ η`. -/
theorem nxPt_eq_add (P : Params) (n₀ : E3) (η : NX) :
    nxPt P n₀ η = nxPt P n₀ 0 + nxFrameL P n₀ η := by
  unfold nxPt nxFrameL
  refine Prod.ext ?_ ?_ <;> simp [add_comm]

theorem nxFramed_extDeriv_aux (P : Params) (n₀ : E3) {k : ℕ} (om : NX → NX [⋀^Fin k]→L[ℝ] ℝ) (ξ : NX)
    (h : DifferentiableAt ℝ om (nxPt P n₀ ξ)) :
    nxFramed P n₀ (fun q => extDeriv om q) ξ = extDeriv (nxFramed P n₀ om) ξ := by
  set x₀ := nxPt P n₀ 0 with hx₀
  set L := nxFrameL P n₀
  have e : nxFramed P n₀ om = fun η => ((fun y => om (x₀ + y)) (L η)).compContinuousLinearMap L := by
    funext η
    unfold nxFramed
    rw [nxPt_eq_add]
  have hd : DifferentiableAt ℝ (fun y => om (x₀ + y)) (L ξ) := by
    have : DifferentiableAt ℝ om (x₀ + L ξ) := by rw [← nxPt_eq_add]; exact h
    exact this.comp (L ξ) ((differentiable_const x₀).add differentiable_id).differentiableAt
  rw [e, L.extDeriv_pullback hd]
  have h2 : extDeriv (fun y => om (x₀ + y)) (L ξ) = extDeriv om (x₀ + L ξ) := by
    have := TauCeti.extDeriv_comp_add_smul x₀ (1 : ℝ) om (L ξ)
    simpa using this
  rw [h2, ← nxPt_eq_add]
  rfl

theorem extDeriv_wedge12_aux (a : NX → NX [⋀^Fin 1]→L[ℝ] ℝ) (J : NX → NX [⋀^Fin 2]→L[ℝ] ℝ) (ξ : NX)
    (ha : DifferentiableAt ℝ a ξ) (hJ : DifferentiableAt ℝ J ξ) :
    (extDeriv (fun η => ContinuousAlternatingMap.wedge (k := 1) (l := 2) (a η) (J η)) ξ :
        NX [⋀^Fin 4]→L[ℝ] ℝ) =
      (ContinuousAlternatingMap.wedge (k := 2) (l := 2) (extDeriv a ξ : NX [⋀^Fin (1 + 1)]→L[ℝ] ℝ) (J ξ) :
          NX [⋀^Fin (2 + 2)]→L[ℝ] ℝ) -
        (ContinuousAlternatingMap.wedge (k := 1) (l := 3) (a ξ) (extDeriv J ξ : NX [⋀^Fin (2 + 1)]→L[ℝ] ℝ) :
          NX [⋀^Fin (1 + 3)]→L[ℝ] ℝ) := by
  ext v
  have h := TauCeti.extDeriv_pairedWedge (k := 1) (l := 2) (ContinuousLinearMap.mul ℝ ℝ) ha hJ v
  simp only [← ContinuousAlternatingMap.wedge_def] at h
  rw [show (extDeriv (fun η => ContinuousAlternatingMap.wedge (k := 1) (l := 2) (a η) (J η)) ξ :
        NX [⋀^Fin 4]→L[ℝ] ℝ) v = _ from h]
  simp only [ContinuousAlternatingMap.sub_apply, pow_one, smul_eq_mul]
  have e1 : ∀ W : NX [⋀^Fin (1 + 1 + 2)]→L[ℝ] ℝ, W (v ∘ Fin.cast (show 1 + 1 + 2 = 1 + 2 + 1 by omega)) = W v :=
    fun W => rfl
  have e2 : ∀ W : NX [⋀^Fin (1 + (2 + 1))]→L[ℝ] ℝ, W (v ∘ Fin.cast (show 1 + (2 + 1) = 1 + 2 + 1 by omega)) = W v :=
    fun W => rfl
  rw [e1, e2]
  ring

theorem extDeriv_smul3_aux (f : NX → ℝ) (V : NX → NX [⋀^Fin 3]→L[ℝ] ℝ) (ξ : NX)
    (hf : DifferentiableAt ℝ f ξ) (hV : DifferentiableAt ℝ V ξ) :
    (extDeriv (fun η => f η • V η) ξ : NX [⋀^Fin 4]→L[ℝ] ℝ) =
      (ContinuousAlternatingMap.wedge (k := 1) (l := 3) (ExtJet.ofS (fderiv ℝ f ξ)) (V ξ) :
          NX [⋀^Fin (1 + 3)]→L[ℝ] ℝ) +
        f ξ • (extDeriv V ξ : NX [⋀^Fin (3 + 1)]→L[ℝ] ℝ) := by
  ext v
  have hc : DifferentiableAt ℝ (fun η => ContinuousAlternatingMap.constOfIsEmpty ℝ NX (Fin 0) (f η)) ξ :=
    ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ NX ℝ (Fin 0)).differentiable.differentiableAt).comp ξ hf
  have h := TauCeti.extDeriv_pairedWedge (k := 0) (l := 3) (ContinuousLinearMap.mul ℝ ℝ) hc hV v
  have e : (fun η => f η • V η) = fun η => ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (ContinuousAlternatingMap.constOfIsEmpty ℝ NX (Fin 0) (f η)) (V η) := by
    funext η
    ext w
    refine Eq.trans ?_ (ContinuousAlternatingMap.pairedWedge_apply_zero_left (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (ContinuousAlternatingMap.constOfIsEmpty ℝ NX (Fin 0) (f η))
      (V η) w).symm
    simp
  rw [e, h, _root_.extDeriv_constOfIsEmpty]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.wedge_def]
  rw [ContinuousAlternatingMap.pairedWedge_apply_zero_left _ _ _ _ (v ∘ Fin.cast (by omega))]
  simp

end DJet
end Approx
end EinsteinSmallDiameter
