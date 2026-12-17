import EinsteinSmallDiameter.Approx.ExtGammaDefsU
import EinsteinSmallDiameter.Approx.PointRefChartsBase
import EinsteinSmallDiameter.Approx.PointRefLoc

/-! `bridge_read` (smoothness of the unwrapped chart `ghChartW`, chain rule). See `ExtGammaLeaves.lean`. -/

open scoped ContDiff Manifold ENNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models
open EndDefs

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem contDiffAt_apply_E3_X1 (i : Fin 3) (x : E3) : ContDiffAt ℝ ∞ (fun y : E3 => y i) x := by
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt

theorem ghHopf_contDiffAt_X1 (north : Bool) (x : E3)
    (h : if north then 0 < ‖x‖ + x 2 else 0 < ‖x‖ - x 2) : ContDiffAt ℝ ∞ (ghHopf north) x := by
  have hx : x ≠ 0 := by
    intro h0; subst h0; split_ifs at h <;> simp at h
  have hn : ContDiffAt ℝ ∞ (fun y : E3 => ‖y‖) x := contDiffAt_norm ℝ hx
  have h2 : ContDiffAt ℝ ∞ (fun y : E3 => y 2) x := contDiffAt_apply_E3_X1 2 x
  have h0 : ContDiffAt ℝ ∞ (fun y : E3 => y 0) x := contDiffAt_apply_E3_X1 0 x
  have h1 : ContDiffAt ℝ ∞ (fun y : E3 => y 1) x := contDiffAt_apply_E3_X1 1 x
  have cof : ∀ a b : E3 → ℝ, ContDiffAt ℝ ∞ a x → ContDiffAt ℝ ∞ b x →
      ContDiffAt ℝ ∞ (fun y => (⟨a y, b y⟩ : ℂ)) x := by
    intro a b ha hb
    have : (fun y => (⟨a y, b y⟩ : ℂ)) = fun y => (a y : ℂ) + (b y : ℂ) * Complex.I := by
      funext y; apply Complex.ext <;> simp
    rw [this]
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x ha).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp x hb).mul contDiffAt_const)
  unfold ghHopf
  split_ifs with hN
  · simp only [hN, ite_true] at h
    have hs : ContDiffAt ℝ ∞ (fun y : E3 => Real.sqrt ((‖y‖ + y 2) / 2)) x :=
      ContDiffAt.sqrt ((hn.add h2).div_const 2) (div_pos h two_pos).ne'
    have hsc : ContDiffAt ℝ ∞ (fun y : E3 => ((Real.sqrt ((‖y‖ + y 2) / 2) : ℝ) : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x hs
    have hne : (2 * ((Real.sqrt ((‖x‖ + x 2) / 2) : ℝ) : ℂ)) ≠ 0 := by
      simp only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, Complex.ofReal_eq_zero]
      exact (Real.sqrt_pos.2 (div_pos h two_pos)).ne'
    refine hsc.prodMk ?_
    simp only [div_eq_mul_inv]
    exact (cof _ _ h0 h1).mul ((contDiffAt_const.mul hsc).inv hne)
  · simp only [hN] at h
    have hs : ContDiffAt ℝ ∞ (fun y : E3 => Real.sqrt ((‖y‖ - y 2) / 2)) x :=
      ContDiffAt.sqrt ((hn.sub h2).div_const 2) (div_pos h two_pos).ne'
    have hsc : ContDiffAt ℝ ∞ (fun y : E3 => ((Real.sqrt ((‖y‖ - y 2) / 2) : ℝ) : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x hs
    have hne : (2 * ((Real.sqrt ((‖x‖ - x 2) / 2) : ℝ) : ℂ)) ≠ 0 := by
      simp only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, Complex.ofReal_eq_zero]
      exact (Real.sqrt_pos.2 (div_pos h two_pos)).ne'
    have hq : ContDiffAt ℝ ∞ (fun y : E3 => (⟨y 0, -y 1⟩ : ℂ) / (2 * ((Real.sqrt ((‖y‖ - y 2) / 2) : ℝ) : ℂ))) x := by
      simp only [div_eq_mul_inv]
      exact (cof _ _ h0 (h1.neg)).mul ((contDiffAt_const.mul hsc).inv hne)
    exact hq.prodMk hsc


theorem norm_ghX3_le_X1 (w : E4) : ‖ghX3 w‖ ≤ ‖w‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [prc_E4_norm_sq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three]
  have e0 : (ghX3 w).ofLp 0 = w.ofLp 1 := rfl
  have e1 : (ghX3 w).ofLp 1 = w.ofLp 2 := rfl
  have e2 : (ghX3 w).ofLp 2 = w.ofLp 3 := rfl
  rw [e0, e1, e2]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (w.ofLp 0)]

theorem ghZ_contDiffAt_X1 (north : Bool) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E → E3) (ψ : E → ℝ)
    (e : E) (hx : ContDiffAt ℝ ∞ x e) (hψ : ContDiffAt ℝ ∞ ψ e)
    (h : if north then 0 < ‖x e‖ + x e 2 else 0 < ‖x e‖ - x e 2) :
    ContDiffAt ℝ ∞ (fun y => ghZ north (x y) (ψ y)) e := by
  unfold ghZ
  have h1 : ContDiffAt ℝ ∞ (fun y => Complex.exp (Complex.I * ((ψ y / 4 : ℝ) : ℂ))) e := by
    have : ContDiffAt ℝ ∞ (fun y => Complex.I * ((ψ y / 4 : ℝ) : ℂ)) e :=
      contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp e (hψ.div_const 4))
    exact (ContDiff.restrict_scalars ℝ (𝕜' := ℂ) (Complex.contDiff_exp (𝕜 := ℂ) (n := ∞))).contDiffAt.comp e this
  exact ContDiffAt.smul (𝕜' := ℂ) h1 ((ghHopf_contDiffAt_X1 north (x e) h).comp e hx)

theorem ghF_contDiffAt_X1 (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (hG : GHPt P AH north x₀ s hi) (w : E4) (hw : ‖w‖ < 1) :
    ContDiffAt ℝ ∞ (ghF P north x₀ ψ₀ s) w := by
  obtain ⟨hs, hR, hsg, -, hn⟩ := hG
  have hR1 := AH.two_lt_R₁
  have hgs := P.gs_pos
  have hx0 : 0 < ‖x₀‖ := by linarith
  have hκ : ghκ P s ≤ ‖x₀‖ / 8 := by
    unfold ghκ
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hκ0 : 0 ≤ ghκ P s := by unfold ghκ; positivity
  have hxc : ContDiffAt ℝ ∞ (fun w : E4 => x₀ + ghκ P s • ghX3 w) w :=
    contDiffAt_const.add ((ghX3.contDiff.contDiffAt).const_smul _)
  have hψc : ContDiffAt ℝ ∞ (fun w : E4 => ψ₀ + ghκ P s * w.ofLp 0) w :=
    contDiffAt_const.add (contDiffAt_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffAt))
  refine ghZ_contDiffAt_X1 north _ _ w hxc hψc ?_
  have hδ : ‖ghκ P s • ghX3 w‖ ≤ ‖x₀‖ / 8 := by
    rw [norm_smul, Real.norm_of_nonneg hκ0]
    calc ghκ P s * ‖ghX3 w‖ ≤ (‖x₀‖ / 8) * 1 := by
          apply mul_le_mul hκ ((norm_ghX3_le_X1 w).trans hw.le) (norm_nonneg _) (by positivity)
      _ = ‖x₀‖ / 8 := by ring
  set δ := ghκ P s • ghX3 w with hδdef
  have hn1 : ‖x₀‖ - ‖δ‖ ≤ ‖x₀ + δ‖ := by
    have := norm_sub_norm_le x₀ (-δ)
    simpa [sub_eq_add_neg] using this
  have hc : |(x₀ + δ) 2 - x₀ 2| ≤ ‖δ‖ := by
    have : (x₀ + δ) 2 - x₀ 2 = δ 2 := by simp
    rw [this]
    simpa using PiLp.norm_apply_le δ 2
  have hc' := abs_le.1 hc
  split_ifs at * with hN
  · have : 0 ≤ x₀ 2 := by simpa [hN] using hn
    linarith [hc'.1]
  · have : x₀ 2 ≤ 0 := by simpa [hN] using hn
    linarith [hc'.2]

theorem endCore_contMDiffAt_X1 (AH : AtiyahHitchinData) (w : W) (hw : AH.R₁ < sqNorm w.2) :
    ContMDiffAt 𝓘(ℝ, W) 𝓘₇ ∞ (endCore AH) w := by
  rw [core_contMDiffAt_iff']
  have h1 : ContMDiffAt 𝓘(ℝ, W) 𝓘(ℝ, E3) ∞ (fun q : W => q.1) w := contDiff_fst.contMDiff.contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ, W) 𝓘₄ ∞ (fun q : W => AH.endMap q.2) w :=
    (endMap_contMDiffAt' AH hw).comp w (contDiff_snd.contMDiff.contMDiffAt)
  exact h1.prodMk h2


theorem ghChartW_diffAt_X1 (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (hG : GHPt P AH north x₀ s hi) (y : E7) (hy : y ∈ ball (0 : E7) 1) :
    DifferentiableAt ℝ (ghChartW P n₀ north x₀ ψ₀ s) y := by
  have hw : ‖wProj y‖ < 1 := (prc_wProj_norm_le y).trans_lt (by simpa using hy)
  have h1 := (ghF_contDiffAt_X1 P AH north x₀ ψ₀ s hi hG (wProj y) hw).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun v : E7 => n₀ + chartT P n₀ s v) y :=
    (chartT P n₀ s).differentiableAt.const_add n₀
  exact h2.prodMk (h1.comp y wProj.differentiableAt)

theorem endChartU_eq_comp_X1 (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) :
    endChartU P AH n₀ north x₀ ψ₀ s = fun v ↦ endCore AH (ghChartW P n₀ north x₀ ψ₀ s v) := rfl

theorem bridge_read_X1 (P : Params) (AH : AtiyahHitchinData) {k : ℕ} (Γ : TauCeti.RoughForm 𝓘₇ (CoreCover P AH) ℝ k)
    (ΓW : EndRough k) (lo : ℝ) (hP : PullsTo P AH Γ ΓW lo) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (hG : GHPt P AH north x₀ s hi) (y : E7) (hy : y ∈ ball (0 : E7) 1)
    (h : endChartU P AH n₀ north x₀ ψ₀ s y ∈ coreCoverOpens P AH)
    (hlo : lo ≤ P.gs * AH.r (endChartU P AH n₀ north x₀ ψ₀ s y).2)
    (hR : AH.R₁ < sqNorm (ghF P north x₀ ψ₀ s (wProj y))) :
    chartReading (endChartU P AH n₀ north x₀ ψ₀ s) (extJ (coreCoverOpens P AH) Γ) y =
      (ΓW (ghChartW P n₀ north x₀ ψ₀ s y)).compContinuousLinearMap (fderiv ℝ (ghChartW P n₀ north x₀ ψ₀ s) y) := by
  set w := ghChartW P n₀ north x₀ ψ₀ s y with hw
  have hw2 : w.2 = ghF P north x₀ ψ₀ s (wProj y) := rfl
  have hcore : endCore AH w = endChartU P AH n₀ north x₀ ψ₀ s y := rfl
  have hR' : AH.R₁ < sqNorm w.2 := by rw [hw2]; exact hR
  have hlo' : lo ≤ P.gs * sqNorm w.2 := by
    have : AH.r (endChartU P AH n₀ north x₀ ψ₀ s y).2 = sqNorm w.2 := by
      rw [← hcore]; exact AH.r_endMap _ hR'
    rwa [this] at hlo
  have hPw := hP w (by rw [hcore]; exact h) hR' hlo'
  have hdiff := ghChartW_diffAt_X1 P AH n₀ north x₀ ψ₀ s hi hG y hy
  have hmd : MDifferentiableAt 𝓘(ℝ, W) 𝓘₇ (endCore AH) (ghChartW P n₀ north x₀ ψ₀ s y) :=
    (endCore_contMDiffAt_X1 AH w hR').mdifferentiableAt (by simp)
  have hchain : mfderiv 𝓘₇ 𝓘₇ (endChartU P AH n₀ north x₀ ψ₀ s) y =
      (mfderiv 𝓘(ℝ, W) 𝓘₇ (endCore AH) w).comp (fderiv ℝ (ghChartW P n₀ north x₀ ψ₀ s) y) := by
    rw [endChartU_eq_comp_X1]
    have := mfderiv_comp (I := 𝓘₇) (I' := 𝓘(ℝ, W)) (I'' := 𝓘₇) y hmd hdiff.mdifferentiableAt
    rw [Function.comp_def] at this
    rw [this, mfderiv_eq_fderiv]
    rfl
  unfold chartReading
  rw [extJ_val (coreCoverOpens P AH) Γ ⟨_, h⟩, hchain, ← hPw]
  ext v
  rfl

end Approx
end EinsteinSmallDiameter
