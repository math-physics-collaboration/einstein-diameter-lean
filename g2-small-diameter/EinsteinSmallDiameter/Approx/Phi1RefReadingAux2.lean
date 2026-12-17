import EinsteinSmallDiameter.Approx.Phi1RefReadingBase
import EinsteinSmallDiameter.Approx.Phi1RefReadingAux

/-!
# Phi1RefReadingAux2: the compact-part readings, `Y`-side

* `refChart'_cpt`: for a centre with `r_Y ≤ 2R₁` the reference chart is a `cptChart` of the fixed atlas;
* `ycoef AH i om`: the form `om` of `Y` in the coordinates of the atlas chart `i`, `C^∞` on `ball (atlasC i) (2 atlasρ i)`;
* `reading_YFX_cpt`: reading of `YFX om` in `cptChart … a κ s` is `κᵏ • (ycoef (a + κ wProj p)) ∘ wProj`;
* `ycoef_jb`: its jets on the unit ball are bounded uniformly in `a ∈ ball (atlasC i) (atlasρ i)`, `0 < κ ≤ atlasρ i / 2`.
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem refChart'_cpt (P : Params) (AH : AtiyahHitchinData) (q : E3 × AH.Y) (s : ℝ)
    (h : ¬ 2 * AH.R₁ < AH.r q.2) :
    ∃ i ∈ (atlasOf AH).S, ∃ a ∈ ball (atlasC AH i) (atlasρ AH i), atlasχ AH i a = q.2 ∧
      refChart' P AH q s = cptChart P AH q.1 i a (cptScale P (atlasOf AH) s) s := by
  have hq := (atlasOf AH).cover q.2 (not_lt.1 h)
  refine ⟨hq.choose, hq.choose_spec.1, hq.choose_spec.2.choose, hq.choose_spec.2.choose_spec.1,
    hq.choose_spec.2.choose_spec.2, ?_⟩
  unfold refChart' refChart
  rw [dif_neg h]

/-- the form `om` of `Y` pulled back to the coordinates of the atlas chart at `i`. -/
noncomputable def ycoef (AH : AtiyahHitchinData) (i : AH.Y) {k : ℕ} (om : TauCeti.RoughForm 𝓘₄ AH.Y ℝ k)
    (b : E4) : E4 [⋀^Fin k]→L[ℝ] ℝ :=
  TauCeti.mpullback 𝓘₄ 𝓘₄ (atlasχ AH i) om b

theorem ycoef_contDiffOn (AH : AtiyahHitchinData) (i : AH.Y) {k : ℕ} {om : TauCeti.RoughForm 𝓘₄ AH.Y ℝ k}
    (hom : TauCeti.IsSmoothForm 𝓘₄ ∞ om) :
    ContDiffOn ℝ ∞ (ycoef AH i om) (ball (atlasC AH i) (2 * atlasρ AH i)) := by
  intro b hb
  have hf : ContMDiffAt 𝓘₄ 𝓘₄ ∞ (atlasχ AH i) b :=
    (atlas_smooth AH i).contMDiffAt (isOpen_ball.mem_nhds hb)
  have hω := (TauCeti.isSmoothForm_def (I := 𝓘₄) (n := ∞) om).mp hom (atlasχ AH i b)
  have h := ContMDiffAt.mpullback_form (I := 𝓘₄) (I' := 𝓘₄) (m := ∞) (n := ∞) (f := atlasχ AH i)
    (x := b) hω hf (by simp)
  have h2 := TauCeti.RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace
    (φ := TauCeti.mpullback 𝓘₄ 𝓘₄ (atlasχ AH i) om) (s := Set.univ) (x := b) h.contMDiffWithinAt
  exact (h2.contDiffAt Filter.univ_mem).contDiffWithinAt


theorem cpt_mem (AH : AtiyahHitchinData) (i : AH.Y) {a : E4} (ha : a ∈ ball (atlasC AH i) (atlasρ AH i))
    {κ : ℝ} (hκ : 0 < κ) (hκl : κ ≤ atlasρ AH i / 2) {p : E7} (hp : p ∈ ball (0 : E7) 1) :
    a + κ • wProj p ∈ ball (atlasC AH i) (2 * atlasρ AH i) := by
  have hρ := atlasρ_pos AH i
  have hv1 : ‖p‖ < 1 := by simpa using hp
  have hw : ‖wProj p‖ ≤ 1 := (prc_wProj_norm_le p).trans hv1.le
  rw [mem_ball] at ha ⊢
  have : dist (a + κ • wProj p) a ≤ κ := by
    rw [dist_eq_norm]
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hκ]
    nlinarith
  calc _ ≤ dist _ a + dist a (atlasC AH i) := dist_triangle _ _ _
    _ < 2 * atlasρ AH i := by linarith

theorem comp_scale_aux {k : ℕ} (β : E4 [⋀^Fin k]→L[ℝ] ℝ) (M : E4 →L[ℝ] E4) (κ : ℝ) :
    β.compContinuousLinearMap ((M.comp (κ • ContinuousLinearMap.id ℝ E4)).comp (wProj : E7 →L[ℝ] E4)) =
      κ ^ k • (β.compContinuousLinearMap M).compContinuousLinearMap (wProj : E7 →L[ℝ] E4) := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]
  show β (fun j => M (κ • wProj (v j))) = κ ^ k * β (fun j => M (wProj (v j)))
  simp only [map_smul]
  have h := ContinuousMultilinearMap.map_smul_univ β.toContinuousMultilinearMap
    (fun _ : Fin k => κ) (fun j => M (wProj (v j)))
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact h

theorem reading_YFX_cpt (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (i : AH.Y) {a : E4}
    (ha : a ∈ ball (atlasC AH i) (atlasρ AH i)) {κ s : ℝ} (hκ : 0 < κ) (hκl : κ ≤ atlasρ AH i / 2)
    {k : ℕ} (om : TauCeti.RoughForm 𝓘₄ AH.Y ℝ k) {p : E7} (hp : p ∈ ball (0 : E7) 1) :
    chartReading (cptChart P AH n₀ i a κ s) (YFX AH om) p =
      κ ^ k • (ycoef AH i om (a + κ • wProj p)).compContinuousLinearMap (wProj : E7 →L[ℝ] E4) := by
  have hmem := cpt_mem AH i ha hκ hκl hp
  have hg : ContMDiffAt 𝓘₄ 𝓘₄ ∞ (atlasχ AH i) (a + κ • wProj p) :=
    (atlas_smooth AH i).contMDiffAt (isOpen_ball.mem_nhds hmem)
  have hf : ContMDiffAt 𝓘₄ 𝓘₄ ∞ (affF (atlasχ AH i) a (κ • ContinuousLinearMap.id ℝ E4)) (wProj p) :=
    affF_contMDiffAt _ _ _ _ (by simpa using hg)
  have hr := pr2_reading_YFX AH n₀ (chartT P n₀ s) (affF (atlasχ AH i) a (κ • ContinuousLinearMap.id ℝ E4)) p hf om
  have hA : MDifferentiableAt 𝓘₄ 𝓘₄ (fun w : E4 ↦ a + (κ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) w) (wProj p) :=
    ((contDiffAt_const.add (κ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4).contDiff.contDiffAt).contMDiffAt :
      ContMDiffAt 𝓘₄ 𝓘₄ ∞ (fun w : E4 ↦ a + (κ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) w) (wProj p)).mdifferentiableAt (by simp)
  have hg' : MDifferentiableAt 𝓘₄ 𝓘₄ (atlasχ AH i) (a + (κ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) (wProj p)) := by
    simpa using hg.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (I := 𝓘₄) (I' := 𝓘₄) (I'' := 𝓘₄) (wProj p) hg' hA
  have hAd : mfderiv 𝓘₄ 𝓘₄ (fun w : E4 ↦ a + (κ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) w) (wProj p) =
      (κ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) := by
    rw [mfderiv_eq_fderiv]; exact ((κ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4).hasFDerivAt.const_add a).fderiv
  have hdf : mfderiv 𝓘₄ 𝓘₄ (affF (atlasχ AH i) a (κ • ContinuousLinearMap.id ℝ E4)) (wProj p) =
      (mfderiv 𝓘₄ 𝓘₄ (atlasχ AH i) (a + κ • wProj p)).comp (κ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) := by
    have : affF (atlasχ AH i) a (κ • ContinuousLinearMap.id ℝ E4) =
        (atlasχ AH i) ∘ (fun w : E4 ↦ a + (κ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) w) := rfl
    rw [this, hcomp, hAd]
    rfl
  show chartReading (rawChart AH n₀ (chartT P n₀ s) (affF (atlasχ AH i) a (κ • ContinuousLinearMap.id ℝ E4))) (YFX AH om) p = _
  rw [hr, hdf]
  exact comp_scale_aux (om (affF (atlasχ AH i) a (κ • ContinuousLinearMap.id ℝ E4) (wProj p))) _ κ

theorem jb_clm_ball (L : E7 →L[ℝ] E4) : JB 3 (ball (0 : E7) 1) (fun p ↦ L p) ‖L‖ := by
  have h1 : JB 2 (ball (0 : E7) 1) (_root_.fderiv ℝ (fun p : E7 ↦ L p)) ‖L‖ := by
    have : (_root_.fderiv ℝ (fun p : E7 ↦ L p)) = fun _ ↦ L := funext fun x ↦ L.fderiv
    rw [this]
    exact JB.const _ L
  have h2 := JB.of_fderiv (n := 2) isOpen_ball (f := fun p : E7 ↦ L p) (c := ‖L‖) (c₀ := ‖L‖)
    (L.contDiff.contDiffOn) (fun x hx ↦ by
      have : ‖x‖ < 1 := by simpa using hx
      calc ‖L x‖ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
        _ ≤ ‖L‖ * 1 := by gcongr
        _ = ‖L‖ := mul_one _) h1
  simpa using h2

theorem jb_affine_ball (a : E4) (L : E7 →L[ℝ] E4) :
    JB 3 (ball (0 : E7) 1) (fun p ↦ a + L p) (‖a‖ + ‖L‖) :=
  JB.add isOpen_ball (JB.const _ a) (jb_clm_ball L)

theorem ycoef_jb (AH : AtiyahHitchinData) (i : AH.Y) {k : ℕ} {om : TauCeti.RoughForm 𝓘₄ AH.Y ℝ k}
    (hom : TauCeti.IsSmoothForm 𝓘₄ ∞ om) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ ball (atlasC AH i) (atlasρ AH i), ∀ κ : ℝ, 0 < κ → κ ≤ atlasρ AH i / 2 →
      JB 3 (ball (0 : E7) 1)
        (fun p ↦ (ycoef AH i om (a + κ • wProj p)).compContinuousLinearMap (wProj : E7 →L[ℝ] E4)) C := by
  have hρ := atlasρ_pos AH i
  have h3 : ((3 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.2 (by exact_mod_cast le_top)
  have hsub : closedBall (atlasC AH i) (3 / 2 * atlasρ AH i) ⊆ ball (atlasC AH i) (2 * atlasρ AH i) :=
    closedBall_subset_ball (by linarith)
  obtain ⟨C0, hC0, hC0b⟩ := ShellReduceAux.exists_jet_bound (n := 3) isOpen_ball
    ((ycoef_contDiffOn AH i hom).of_le h3) (isCompact_closedBall _ _) hsub
  set wL : E7 →L[ℝ] E4 := wProj with hwL
  set D : ℝ := ‖atlasC AH i‖ + atlasρ AH i + atlasρ AH i / 2 * ‖wL‖ with hD
  set Lc := ContinuousAlternatingMap.compContinuousLinearMapCLM (F := ℝ) (ι := Fin k) wL with hLc
  refine ⟨‖Lc‖ * ((3 : ℕ).factorial * C0 * (max D 1) ^ 3), by positivity, fun a ha κ hκ hκl ↦ ?_⟩
  have hf : JB 3 (ball (0 : E7) 1) (fun p ↦ a + (κ • wL) p) D := by
    have := jb_affine_ball a (κ • wL)
    refine this.mono le_rfl ?_
    have h1 : ‖a‖ ≤ ‖atlasC AH i‖ + atlasρ AH i := by
      have := (mem_ball_iff_norm.1 ha)
      calc ‖a‖ = ‖(a - atlasC AH i) + atlasC AH i‖ := by rw [sub_add_cancel]
        _ ≤ ‖a - atlasC AH i‖ + ‖atlasC AH i‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    have h2 : ‖κ • wL‖ ≤ atlasρ AH i / 2 * ‖wL‖ := by
      calc ‖κ • wL‖ = κ * ‖wL‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ]
        _ ≤ _ := by gcongr
    linarith
  have hmaps : Set.MapsTo (fun p : E7 ↦ a + (κ • wL) p) (ball (0 : E7) 1)
      (ball (atlasC AH i) (2 * atlasρ AH i)) := fun p hp ↦ cpt_mem AH i ha hκ hκl hp
  have hcomp := JB.comp (n := 3) isOpen_ball isOpen_ball
    ((ycoef_contDiffOn AH i hom).of_le h3) hf hmaps hC0 (C := C0) (fun p hp i' hi' ↦ by
      refine hC0b _ ?_ i' hi'
      have hv1 : ‖p‖ < 1 := by simpa using hp
      have hw : ‖wProj p‖ ≤ 1 := (prc_wProj_norm_le p).trans hv1.le
      rw [mem_closedBall, dist_eq_norm]
      have := (mem_ball_iff_norm.1 ha)
      calc ‖a + κ • wProj p - atlasC AH i‖ = ‖(a - atlasC AH i) + κ • wProj p‖ := by congr 1; abel
        _ ≤ ‖a - atlasC AH i‖ + ‖κ • wProj p‖ := norm_add_le _ _
        _ ≤ atlasρ AH i + atlasρ AH i / 2 := by
          refine add_le_add this.le ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ]
          nlinarith
        _ = _ := by ring)
  have := hcomp.clm isOpen_ball Lc
  refine this.mono le_rfl ?_
  simp only [hLc]
  gcongr

end Phi1RR2
end Approx
end EinsteinSmallDiameter
