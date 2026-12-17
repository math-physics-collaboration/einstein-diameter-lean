import EinsteinSmallDiameter.Approx.ExtGammaAssemblyAux2
import EinsteinSmallDiameter.Approx.ExtGammaExtAux2

/-!
# `ExtGammaAssemblyAux3`: the `X = 0` part `π^*ι₀^*ψ` of a form, and the homotopy identity pulled back to `W`

* `om0_X6 ψ q = (ψ (q.1, 0)) ∘ dm₀`; `iota_jets_X6`: its framed jets are those of `ψ` along `X = 0`;
* `basicPull_iota_X6`: `basicPull (π^*ι₀^*φ_ext) = a_F λ¹²³` when `ι₀^*φ_ext = a_F λ¹²³` (`phiExt_iota0`);
* `K_identity_X6`: `basicPull ψ = basicPull (π^*ι₀^*ψ) + d basicPull(Kψ) + basicPull (K dψ)`.
-/

open scoped ContDiff Manifold ENNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace X6

open Construction Existence Nil AHEndModel Models
open EndDefs
open Construction.PrequantumCert

/-- `π^*ι₀^*ψ`: `q ↦ ψ(n, 0) ∘ dm₀`. -/
noncomputable def om0_X6 {k : ℕ} (ψ : NX → NX [⋀^Fin k]→L[ℝ] ℝ) (q : NX) : NX [⋀^Fin k]→L[ℝ] ℝ :=
  (ψ (q.1, 0)).compContinuousLinearMap (mDil 0)

theorem mDil0_apply_X6 (q : NX) : mDil 0 q = (q.1, 0) := by
  rw [EndRadialKAux.mDil_apply, zero_smul]

theorem lamNX_pull_X6 (P : Params) (i : Fin 3) (n : E3) :
    (lamNX P i (n, 0)).compContinuousLinearMap
      ((ContinuousLinearMap.inl ℝ E3 E3).comp (ContinuousLinearMap.fst ℝ E3 C2)) = lamEnd P i n := by
  ext v
  fin_cases i <;> simp [lamNX, lamEnd, lamCoef, dnW, fstForm, ContinuousAlternatingMap.compContinuousLinearMap_apply]

theorem lam123_pull_X6 (P : Params) (n : E3) :
    (lam123NX P (n, 0)).compContinuousLinearMap
      ((ContinuousLinearMap.inl ℝ E3 E3).comp (ContinuousLinearMap.fst ℝ E3 C2)) = lam123W P n := by
  unfold lam123NX lam123W w3
  rw [← ContinuousAlternatingMap.wedge_compContinuousLinearMap, ← ContinuousAlternatingMap.wedge_compContinuousLinearMap,
    lamNX_pull_X6, lamNX_pull_X6, lamNX_pull_X6]

theorem fst_fderiv_endXmap_X6 (P : Params) (w : W) :
    (ContinuousLinearMap.fst ℝ E3 E3).comp (fderiv ℝ (endXmap P) w) = ContinuousLinearMap.fst ℝ E3 C2 := by
  have hd : DifferentiableAt ℝ (endXmap P) w := ((contDiff_endXmap_X1 P).differentiable (by simp)) w
  have h1 : HasFDerivAt (fun w : W => (endXmap P w).1)
      ((ContinuousLinearMap.fst ℝ E3 E3).comp (fderiv ℝ (endXmap P) w)) w :=
    (ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt.comp w hd.hasFDerivAt
  have h2 : HasFDerivAt (fun w : W => (endXmap P w).1) (ContinuousLinearMap.fst ℝ E3 C2) w :=
    hasFDerivAt_fst
  exact h1.unique h2

theorem basicPull_iota_X6 (P : Params) (φe : NX → NX [⋀^Fin 3]→L[ℝ] ℝ) (ac : E3 → ℝ)
    (hι : ∀ n : E3, (φe (n, 0)).compContinuousLinearMap (ContinuousLinearMap.inl ℝ E3 E3) =
      ac n • (lam123NX P (n, 0)).compContinuousLinearMap (ContinuousLinearMap.inl ℝ E3 E3)) (w : W) :
    basicPull P (om0_X6 φe) w = ac w.1 • lam123W P w.1 := by
  unfold basicPull om0_X6
  have h1 : (endXmap P w).1 = w.1 := rfl
  simp only [h1]
  rw [compCLM_comp_X1]
  have hm : (mDil 0).comp (fderiv ℝ (endXmap P) w) =
      (ContinuousLinearMap.inl ℝ E3 E3).comp (ContinuousLinearMap.fst ℝ E3 C2) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply, mDil0_apply_X6]
    have := congrArg (fun L => L v) (fst_fderiv_endXmap_X6 P w)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst'] at this
    simp [this]
  rw [hm, ← compCLM_comp_X1, hι]
  have hs : ∀ (c : ℝ) (a : E3 [⋀^Fin 3]→L[ℝ] ℝ) (L : W →L[ℝ] E3),
      (c • a).compContinuousLinearMap L = c • a.compContinuousLinearMap L := by
    intro c a L; ext x; simp
  rw [hs, compCLM_comp_X1, lam123_pull_X6]

theorem om0_contDiff_X6 {k : ℕ} (ψ : NX → NX [⋀^Fin k]→L[ℝ] ℝ) (ρ : ℝ) (hρ : 0 < ρ) (n : WithTop ℕ∞)
    (hψ : ContDiffOn ℝ n ψ {p : NX | ‖p.2‖ < ρ}) : ContDiff ℝ n (om0_X6 ψ) := by
  have h1 : ContDiffOn ℝ n (ψ ∘ (mDil 0 : NX →L[ℝ] NX)) ((mDil 0 : NX →L[ℝ] NX) ⁻¹' {p : NX | ‖p.2‖ < ρ}) :=
    hψ.comp_continuousLinearMap _
  have hpre : ((mDil 0 : NX →L[ℝ] NX) ⁻¹' {p : NX | ‖p.2‖ < ρ}) = Set.univ := by
    ext q; simp [mDil0_apply_X6, hρ]
  rw [hpre, contDiffOn_univ] at h1
  have h2 := (ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (mDil 0) :
      (NX [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (NX [⋀^Fin k]→L[ℝ] ℝ)).contDiff.comp h1
  have hfun : om0_X6 ψ = fun q => (ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (mDil 0) :
      (NX [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (NX [⋀^Fin k]→L[ℝ] ℝ)) ((ψ ∘ (mDil 0 : NX →L[ℝ] NX)) q) := by
    funext q
    simp [om0_X6, mDil0_apply_X6]
  rw [hfun]
  exact h2

theorem norm_T_le_X6 {k : ℕ} :
    ‖(ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (mDil 0) :
      (NX [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (NX [⋀^Fin k]→L[ℝ] ℝ))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun α => ?_
  rw [ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, one_mul]
  have h1 := ContinuousAlternatingMap.norm_compContinuousLinearMap_le α (mDil 0)
  have h2 : ‖mDil 0‖ ≤ 1 := mDil_norm_le 0 le_rfl zero_le_one
  have h3 : ‖mDil 0‖ ^ Fintype.card (Fin k) ≤ 1 := pow_le_one₀ (norm_nonneg _) h2
  calc _ ≤ ‖α‖ * ‖mDil 0‖ ^ Fintype.card (Fin k) := h1
    _ ≤ ‖α‖ * 1 := by gcongr
    _ = ‖α‖ := mul_one _

/-- Framed jets of `π^*ι₀^*ψ` are bounded by those of `ψ` along `X = 0`. -/
theorem iota_jets_X6 (P : Params) (n₀ : E3) {k : ℕ} (ψ : NX → NX [⋀^Fin k]→L[ℝ] ℝ) (B L ρ : ℝ) (hρ : 0 < ρ)
    (hψ : ContDiffOn ℝ 3 ψ {p : NX | ‖p.2‖ < ρ})
    (hj : ∀ i ≤ 3, ∀ p : NX, ‖p.1‖ ≤ L → ‖p.2‖ ≤ 0 → ‖iteratedFDeriv ℝ i (nxFramed P n₀ ψ) p‖ ≤ B * L ^ (-(i : ℤ))) :
    ∀ i ≤ 3, ∀ p : NX, ‖p.1‖ ≤ L → ‖iteratedFDeriv ℝ i (nxFramed P n₀ (om0_X6 ψ)) p‖ ≤ B * L ^ (-(i : ℤ)) := by
  intro i hi p hp
  set U : Set NX := {p : NX | ‖p.2‖ < ρ} with hU
  have hUo : IsOpen U := isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  set g := nxFramed P n₀ ψ with hg
  have hgc : ContDiffOn ℝ 3 g U := EndRadialKAux.contDiffOn_nxFramed P n₀ ψ hψ
  set T := (ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (mDil 0) :
      (NX [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (NX [⋀^Fin k]→L[ℝ] ℝ)) with hT
  have heq : nxFramed P n₀ (om0_X6 ψ) = T ∘ (g ∘ (mDil 0 : NX →L[ℝ] NX)) := by
    funext q
    simp only [nxFramed, om0_X6, hg, hT, Function.comp_apply, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]
    rw [compCLM_comp_X1, compCLM_comp_X1, ← EndRadialKAux.nxFrameL_comm]
    have : nxPt P n₀ (mDil 0 q) = ((nxPt P n₀ q).1, 0) := by
      rw [mDil0_apply_X6]; rfl
    rw [this]
  have hmem : (mDil 0 : NX →L[ℝ] NX) p ∈ U := by
    show ‖((mDil 0 : NX →L[ℝ] NX) p).2‖ < ρ
    rw [mDil0_apply_X6]; simpa using hρ
  have hfc : ContDiffAt ℝ 3 (g ∘ (mDil 0 : NX →L[ℝ] NX)) p :=
    ContDiffAt.comp p (hgc.contDiffAt (hUo.mem_nhds hmem)) (mDil 0 : NX →L[ℝ] NX).contDiff.contDiffAt
  have hlt : ((i : ℕ) : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hi
  rw [heq]
  refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left T hfc hlt).trans ?_
  have hpre : ((mDil 0 : NX →L[ℝ] NX) ⁻¹' U) = Set.univ := by
    ext q; simp [hU, mDil0_apply_X6, hρ]
  have hud : UniqueDiffOn ℝ ((mDil 0 : NX →L[ℝ] NX) ⁻¹' U) := by rw [hpre]; exact uniqueDiffOn_univ
  have hR := (mDil 0 : NX →L[ℝ] NX).iteratedFDerivWithin_comp_right hgc hUo.uniqueDiffOn hud hmem hlt
  rw [hpre, iteratedFDerivWithin_univ, iteratedFDerivWithin_of_isOpen i hUo hmem] at hR
  rw [hR]
  have h2 : ‖(mDil 0 : NX →L[ℝ] NX)‖ ≤ 1 := mDil_norm_le 0 le_rfl zero_le_one
  have hm := ContinuousMultilinearMap.norm_compContinuousLinearMap_le (iteratedFDeriv ℝ i g ((mDil 0 : NX →L[ℝ] NX) p))
    (fun _ : Fin i => (mDil 0 : NX →L[ℝ] NX))
  have hprod : ∏ _j : Fin i, ‖(mDil 0 : NX →L[ℝ] NX)‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact pow_le_one₀ (norm_nonneg _) h2
  have hb := hj i hi ((mDil 0 : NX →L[ℝ] NX) p) (by
      rw [mDil0_apply_X6]; exact hp) (by rw [mDil0_apply_X6]; simp)
  calc ‖T‖ * ‖(iteratedFDeriv ℝ i g ((mDil 0 : NX →L[ℝ] NX) p)).compContinuousLinearMap fun _ => (mDil 0 : NX →L[ℝ] NX)‖
      ≤ 1 * (‖iteratedFDeriv ℝ i g ((mDil 0 : NX →L[ℝ] NX) p)‖ * 1) := by
        gcongr
        · exact norm_T_le_X6
        · exact hm.trans (by gcongr)
    _ ≤ B * L ^ (-(i : ℤ)) := by linarith

/-- `ψ = π^*ι₀^*ψ + d K ψ + K dψ`, pulled back to `W` (`endRadialK_homotopy_on`, `basicPull_extDeriv`). -/
theorem K_identity_X6 (P : Params) {k : ℕ} (ψ : NX → NX [⋀^Fin (k + 1)]→L[ℝ] ℝ) (ρ : ℝ)
    (hψ : ContDiffOn ℝ ∞ ψ {p : NX | ‖p.2‖ < ρ}) (w : W) (hw : P.gs * sqNorm w.2 < ρ) :
    basicPull P ψ w = basicPull P (om0_X6 ψ) w + extDeriv (basicPull P (endRadialK ψ)) w +
      basicPull P (endRadialK (extDeriv ψ)) w := by
  have hq : ‖(endXmap P w).2‖ < ρ := by
    show ‖P.gs • Xt w.2‖ < ρ
    rw [norm_smul, npd_norm_Xt, Real.norm_of_nonneg P.gs_pos.le]; exact hw
  have hom := endRadialK_homotopy_on_X1 ψ ρ (hψ.of_le (by simp)) (endXmap P w) hq
  have hK : ContDiffOn ℝ 2 (endRadialK ψ) {p : NX | ‖p.2‖ < ρ} :=
    (endRadialK_contDiffOn_X3 ψ ρ hψ).of_le (by simp)
  rw [basicPull_extDeriv_X1 P (endRadialK ψ) w ρ hK hw]
  have hψ' : ψ (endXmap P w) = om0_X6 ψ (endXmap P w) + extDeriv (endRadialK ψ) (endXmap P w) +
      endRadialK (extDeriv ψ) (endXmap P w) := by
    unfold om0_X6
    rw [add_assoc, ← hom]; abel
  have hadd : ∀ (a b : NX [⋀^Fin (k + 1)]→L[ℝ] ℝ) (L : W →L[ℝ] NX), (a + b).compContinuousLinearMap L =
      a.compContinuousLinearMap L + b.compContinuousLinearMap L := by intro a b L; ext x; simp
  unfold basicPull
  rw [hψ', hadd, hadd]

end X6
end Approx
end EinsteinSmallDiameter
