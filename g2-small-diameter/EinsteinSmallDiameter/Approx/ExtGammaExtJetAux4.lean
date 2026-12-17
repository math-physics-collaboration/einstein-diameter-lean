import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesFrame
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesPot
import EinsteinSmallDiameter.Approx.ExtGammaExtAux2

/-!
# `ExtGammaExtJetAux4`: `nxFramed φ_ext` as wedges of the coframe, and `c_F − w_F` as a sum of `hRegChart`

* `framed_phiExt` : `nxFramed φ_ext η = (a ∧ Ĵ₀) + Σ_F s_F V̂_F` (explicit, `a = nxFramed (Ah − θ_lin)`).
* `sF_eq` : `c_F∘chartF − w_F = Σ_{F' ≠ F} hRegChart Fm F'` (the `2g_s/|X|` of `w_F` is the one of `hRegChart Fm Fm`).
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace ExtJet

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX

abbrev ofS : (NX →L[ℝ] ℝ) → NX [⋀^Fin 1]→L[ℝ] ℝ := ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1)

theorem comp_comp_wedge {E1 E2 E3' : Type*} [NormedAddCommGroup E1] [NormedSpace ℝ E1] [NormedAddCommGroup E2]
    [NormedSpace ℝ E2] [NormedAddCommGroup E3'] [NormedSpace ℝ E3'] {k l : ℕ} (φ : E1 [⋀^Fin k]→L[ℝ] ℝ)
    (ψ : E1 [⋀^Fin l]→L[ℝ] ℝ) (f : E2 →L[ℝ] E1) (g : E3' →L[ℝ] E2) :
    ((ContinuousAlternatingMap.wedge φ ψ).compContinuousLinearMap f).compContinuousLinearMap g =
      ContinuousAlternatingMap.wedge ((φ.compContinuousLinearMap f).compContinuousLinearMap g)
        ((ψ.compContinuousLinearMap f).compContinuousLinearMap g) := by
  rw [← ContinuousAlternatingMap.wedge_compContinuousLinearMap, ← ContinuousAlternatingMap.wedge_compContinuousLinearMap]

theorem framed_pull_wedge11 (P : Params) (Fm : Fam) (n₀ : E3) (a b : Fin 6) (η : NX) :
    ((ContinuousAlternatingMap.wedge (k := 1) (l := 1) (baseE P a (chartF P Fm (nxPt P n₀ η).1 (nxPt P n₀ η).2))
      (baseE P b (chartF P Fm (nxPt P n₀ η).1 (nxPt P n₀ η).2))).compContinuousLinearMap
        (fderiv ℝ (chartFE P Fm) (nxPt P n₀ η))).compContinuousLinearMap (nxFrameL P n₀) =
      ContinuousAlternatingMap.wedge (k := 1) (l := 1) (ofS (chartCoframe P Fm n₀ a η)) (ofS (chartCoframe P Fm n₀ b η)) := by
  have ha := nxFramed_nxPullB_baseE P Fm n₀ a η
  have hb := nxFramed_nxPullB_baseE P Fm n₀ b η
  unfold nxFramed nxPullB at ha hb
  simp only [ofS]
  rw [← ha, ← hb, comp_comp_wedge]

theorem framed_pull3 (P : Params) (Fm : Fam) (n₀ : E3) (a b c : Fin 6) (η : NX) :
    nxFramed P n₀ (nxPullB P Fm (baseE3 P a b c)) η =
      ContinuousAlternatingMap.wedge (k := 1) (l := 2) (ofS (chartCoframe P Fm n₀ a η))
        (ContinuousAlternatingMap.wedge (k := 1) (l := 1) (ofS (chartCoframe P Fm n₀ b η))
          (ofS (chartCoframe P Fm n₀ c η))) := by
  have ha := nxFramed_nxPullB_baseE P Fm n₀ a η
  have hb := nxFramed_nxPullB_baseE P Fm n₀ b η
  have hc := nxFramed_nxPullB_baseE P Fm n₀ c η
  unfold nxFramed nxPullB at ha hb hc ⊢
  simp only [ofS]
  rw [← ha, ← hb, ← hc]
  unfold baseE3
  rw [comp_comp_wedge, comp_comp_wedge]

theorem framed_pullJ0 (P : Params) (Fm : Fam) (n₀ : E3) (η : NX) :
    nxFramed P n₀ (nxPullB P Fm (baseJ0 P)) η =
      -(ContinuousAlternatingMap.wedge (k := 1) (l := 1) (ofS (chartCoframe P Fm n₀ 0 η)) (ofS (chartCoframe P Fm n₀ 5 η))) -
        ContinuousAlternatingMap.wedge (k := 1) (l := 1) (ofS (chartCoframe P Fm n₀ 1 η)) (ofS (chartCoframe P Fm n₀ 3 η)) +
        ContinuousAlternatingMap.wedge (k := 1) (l := 1) (ofS (chartCoframe P Fm n₀ 2 η)) (ofS (chartCoframe P Fm n₀ 4 η)) := by
  have h05 := framed_pull_wedge11 P Fm n₀ 0 5 η
  have h13 := framed_pull_wedge11 P Fm n₀ 1 3 η
  have h24 := framed_pull_wedge11 P Fm n₀ 2 4 η
  rw [← h05, ← h13, ← h24]
  unfold nxFramed nxPullB baseJ0
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.neg_apply]

theorem framed_phiExt (P : Params) (Fm : Fam) (Ah : NX → (NX →L[ℝ] ℝ)) (n₀ : E3) (η : NX) :
    nxFramed P n₀ (phiExtNX P Fm Ah) η =
      ContinuousAlternatingMap.wedge (k := 1) (l := 2)
        (nxFramed P n₀ (fun p => ofS (Ah p) - thetaLinNX P p) η)
        (-(ContinuousAlternatingMap.wedge (k := 1) (l := 1) (ofS (chartCoframe P Fm n₀ 0 η)) (ofS (chartCoframe P Fm n₀ 5 η))) -
          ContinuousAlternatingMap.wedge (k := 1) (l := 1) (ofS (chartCoframe P Fm n₀ 1 η)) (ofS (chartCoframe P Fm n₀ 3 η)) +
          ContinuousAlternatingMap.wedge (k := 1) (l := 1) (ofS (chartCoframe P Fm n₀ 2 η)) (ofS (chartCoframe P Fm n₀ 4 η))) +
      ((cF P Fam.F0 (chartF P Fm (nxPt P n₀ η).1 (nxPt P n₀ η).2) - wA P Fm Fam.F0 (nxPt P n₀ η).2) •
          ContinuousAlternatingMap.wedge (k := 1) (l := 2) (ofS (chartCoframe P Fm n₀ 0 η))
            (ContinuousAlternatingMap.wedge (k := 1) (l := 1) (ofS (chartCoframe P Fm n₀ 1 η)) (ofS (chartCoframe P Fm n₀ 2 η))) +
        (cF P Fam.F3 (chartF P Fm (nxPt P n₀ η).1 (nxPt P n₀ η).2) - wA P Fm Fam.F3 (nxPt P n₀ η).2) •
          ContinuousAlternatingMap.wedge (k := 1) (l := 2) (ofS (chartCoframe P Fm n₀ 0 η))
            (ContinuousAlternatingMap.wedge (k := 1) (l := 1) (ofS (chartCoframe P Fm n₀ 3 η)) (ofS (chartCoframe P Fm n₀ 4 η))) +
        (cF P Fam.F1 (chartF P Fm (nxPt P n₀ η).1 (nxPt P n₀ η).2) - wA P Fm Fam.F1 (nxPt P n₀ η).2) •
          ContinuousAlternatingMap.wedge (k := 1) (l := 2) (ofS (chartCoframe P Fm n₀ 2 η))
            (ContinuousAlternatingMap.wedge (k := 1) (l := 1) (ofS (chartCoframe P Fm n₀ 3 η)) (ofS (chartCoframe P Fm n₀ 5 η))) +
        (cF P Fam.F2 (chartF P Fm (nxPt P n₀ η).1 (nxPt P n₀ η).2) - wA P Fm Fam.F2 (nxPt P n₀ η).2) •
          ContinuousAlternatingMap.wedge (k := 1) (l := 2) (ofS (chartCoframe P Fm n₀ 1 η))
            (ContinuousAlternatingMap.wedge (k := 1) (l := 1) (ofS (chartCoframe P Fm n₀ 4 η)) (ofS (chartCoframe P Fm n₀ 5 η)))) := by
  have hJ := framed_pullJ0 P Fm n₀ η
  have h0 := framed_pull3 P Fm n₀ 0 1 2 η
  have h3 := framed_pull3 P Fm n₀ 0 3 4 η
  have h1 := framed_pull3 P Fm n₀ 2 3 5 η
  have h2 := framed_pull3 P Fm n₀ 1 4 5 η
  rw [← hJ, ← h0, ← h3, ← h1, ← h2]
  have hw := ContinuousAlternatingMap.wedge_compContinuousLinearMap (nxFrameL P n₀)
    (ofS (Ah (nxPt P n₀ η)) - thetaLinNX P (nxPt P n₀ η)) (nxPullB P Fm (baseJ0 P) (nxPt P n₀ η))
  have e0 : nxPullB P Fm (baseV P Fam.F0) = nxPullB P Fm (baseE3 P 0 1 2) := rfl
  have e3 : nxPullB P Fm (baseV P Fam.F3) = nxPullB P Fm (baseE3 P 0 3 4) := rfl
  have e1 : nxPullB P Fm (baseV P Fam.F1) = nxPullB P Fm (baseE3 P 2 3 5) := rfl
  have e2 : nxPullB P Fm (baseV P Fam.F2) = nxPullB P Fm (baseE3 P 1 4 5) := rfl
  unfold phiExtNX
  simp only [e0, e3, e1, e2]
  unfold nxFramed
  rw [hw]
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply]

/-- `c_F∘chartF − w_F = Σ_{F' ≠ F} hRegChart Fm F'` (pointwise, including the junk value at `X = 0`). -/
theorem sF_eq (P : Params) (Fm F : Fam) (n₀ : E3) (η : NX) :
    cF P F (chartF P Fm (nxPt P n₀ η).1 (nxPt P n₀ η).2) - wA P Fm F (nxPt P n₀ η).2 =
      ∑ F' ∈ ({Fam.F0, Fam.F3, Fam.F1, Fam.F2} : Finset Fam).erase F, hRegChart P Fm F' n₀ η := by
  have h : ∀ F', hRegChart P Fm F' n₀ η = hF P F' (chartF P Fm (nxPt P n₀ η).1 (nxPt P n₀ η).2) +
      (if F' = Fm then 2 * P.gs / ‖η.2‖ else 0) := by
    intro F'
    unfold hRegChart
    rw [JFAux.toE6_symm_psiHat]
  have hn : (nxPt P n₀ η).2 = η.2 := rfl
  simp only [h, hn]
  unfold cF wA
  cases Fm <;> cases F <;> simp [Finset.sum_insert] <;> ring

end ExtJet
end Approx
end EinsteinSmallDiameter
