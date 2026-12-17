import EinsteinSmallDiameter.Existence.HolderBall
import EinsteinSmallDiameter.Existence.SpacesWeighted
import EinsteinSmallDiameter.Existence.ChartSystemAuxAdm
import EinsteinSmallDiameter.Existence.ThetaSmooth

/-!
# Helpers of `PackageSplit1.lean`: Euclidean Hölder estimates on a chart ball

`gh_h0_clm`, `gh_h0_extDeriv` (`‖dũ‖_{0,α} ≤ (k+1)‖ũ‖_{1,α}`), `gh_h0_le_h1`, `gh_h0_comp`
(`‖G∘g‖_{0,α}` for `G ∈ C¹` on an open set, `g` Lipschitz with values in a compact subset),
and `gh_chartP`: `‖dũ - t·DΘ(bg)ũ‖_{0,α} ≤ K(1+|t|)‖ũ‖_{1,α}` for an admissible background `bg`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence

section GHE
variable {F₁ F₂ W X : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem gh_h0_clm (α : ℝ≥0) (s : Set E7) (L : F₁ → F₂) (hsub : ∀ a b, L (a - b) = L a - L b) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ y, ‖L y‖ ≤ C * ‖y‖)
    (f : E7 → F₁) :
    holderENormOn 0 α s (fun x => L (f x)) ≤ ENNReal.ofReal C * holderENormOn 0 α s f := by
  have hC' : ∀ y, ‖L y‖ₑ ≤ ENNReal.ofReal C * ‖y‖ₑ := fun y => by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC0]
    exact ENNReal.ofReal_le_ofReal (hC y)
  rw [holderENormOn_zero_eq, holderENormOn_zero_eq, mul_add]
  refine add_le_add ?_ ?_
  · refine iSup₂_le fun x hx => ?_
    refine (hC' _).trans ?_
    exact mul_le_mul_right (le_iSup₂ (f := fun x (_ : x ∈ s) => ‖f x‖ₑ) x hx) _
  · refine holder_domRestrict_le fun x hx y hy => ?_
    rw [eDist_eq_eNorm_sub, ← hsub]
    refine (hC' _).trans ?_
    have h := edist_le_holder_domRestrict (α := α) (s := s) f hx hy
    rw [eDist_eq_eNorm_sub] at h
    calc ENNReal.ofReal C * ‖f x - f y‖ₑ ≤ ENNReal.ofReal C * (eHolderNorm α (s.domRestrict f) * edist x y ^ (α : ℝ)) := by
          gcongr
      _ = _ := by ring

theorem gh_h0_congr (α : ℝ≥0) (s : Set E7) {f g : E7 → F₁} (h : ∀ x ∈ s, f x = g x) :
    holderENormOn 0 α s f = holderENormOn 0 α s g := by
  rw [holderENormOn_zero_eq, holderENormOn_zero_eq]
  have e : s.domRestrict f = s.domRestrict g := funext fun x => h x x.2
  rw [e]
  congr 1
  exact iSup_congr fun x => iSup_congr fun hx => by rw [h x hx]

theorem gh_h0_extDeriv {k : ℕ} (α : ℝ≥0) (s : Set E7) (u : E7 → Alt k) :
    holderENormOn 0 α s (extDeriv u) ≤ ENNReal.ofReal ((k : ℝ) + 1) * holderENormOn 1 α s u := by
  have hC0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 := gh_h0_clm α s (fun y : E7 →L[ℝ] Alt k => ContinuousAlternatingMap.alternatizeUncurryFin y)
    (fun a b => by
      have := map_sub (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E7 ℝ (n := k)) a b
      simpa using this) hC0.le
    (fun y => ContinuousAlternatingMap.norm_alternatizeUncurryFin_le y) (fderiv ℝ u)
  have e : (fun x => ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ u x)) = extDeriv u := by
    funext x; rfl
  rw [e] at h1
  refine h1.trans (mul_le_mul_right ?_ _)
  rw [holderENormOn_zero_eq, holderENormOn_one_eq]
  exact add_le_add le_add_self le_rfl

theorem gh_h0_le_h1 {α : ℝ≥0} (hα : α ≤ 1) {c : E7} {r : ℝ} (hr : r ≤ 1) {f : E7 → F₁}
    (hf : DifferentiableOn ℝ f (ball c r)) :
    holderENormOn 0 α (ball c r) f ≤ 2 * holderENormOn 1 α (ball c r) f := by
  have h := eHolderNorm_le_two_mul_sup_fderiv hα hr hf
  rw [holderENormOn_zero_eq, holderENormOn_one_eq]
  generalize (⨆ x ∈ ball c r, ‖f x‖ₑ) = A at *
  generalize (⨆ x ∈ ball c r, ‖fderiv ℝ f x‖ₑ) = B at *
  generalize eHolderNorm α ((ball c r).domRestrict (fderiv ℝ f)) = C' at *
  generalize eHolderNorm α ((ball c r).domRestrict f) = H at *
  calc A + H ≤ A + 2 * B := by gcongr
    _ ≤ 2 * A + 2 * B := by gcongr; exact le_mul_of_one_le_left bot_le one_le_two
    _ ≤ 2 * (A + B + C') := by
        rw [← mul_add]; exact mul_le_mul_right le_self_add _

theorem gh_h0_comp {P K : Set W} {G : W → X} (hP : IsOpen P) (hG : ContDiffOn ℝ 1 G P)
    (hK : IsCompact K) (hKP : K ⊆ P) {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ M0 M1 : ℝ, 0 ≤ M0 ∧ 0 ≤ M1 ∧ ∀ {c : E7} {r : ℝ}, r ≤ 1 → ∀ (f : E7 → W),
      DifferentiableOn ℝ f (ball c r) → (∀ x ∈ ball c r, f x ∈ K) → ∀ {Cd : ℝ},
      (∀ x ∈ ball c r, ‖fderiv ℝ f x‖ ≤ Cd) →
      holderENormOn 0 α (ball c r) (G ∘ f) ≤
        ENNReal.ofReal (M0 + 2 * M1 * max Cd 0) := by
  obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn (hG.continuousOn.mono hKP)
  have hDG : ContinuousOn (fderiv ℝ G) P := hG.continuousOn_fderiv_of_isOpen hP le_rfl
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn (hDG.mono hKP)
  refine ⟨max M0 0, max M1 0, le_max_right _ _, le_max_right _ _, ?_⟩
  intro c r hr f hf hfK Cd hd
  have hGat : ∀ x ∈ ball c r, DifferentiableAt ℝ G (f x) := fun x hx =>
    (hG.differentiableOn one_ne_zero (f x) (hKP (hfK x hx))).differentiableAt
      (hP.mem_nhds (hKP (hfK x hx)))
  have hdiff : DifferentiableOn ℝ (G ∘ f) (ball c r) := fun x hx =>
    (hGat x hx).comp_differentiableWithinAt x (hf x hx)
  have hder : ∀ x ∈ ball c r, ‖fderiv ℝ (G ∘ f) x‖ ≤ max M1 0 * max Cd 0 := by
    intro x hx
    rw [fderiv_comp x (hGat x hx) ((hf x hx).differentiableAt (isOpen_ball.mem_nhds hx))]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul ((hM1 _ (hfK x hx)).trans (le_max_left _ _)) ((hd x hx).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)
  rw [holderENormOn_zero_eq]
  have h1 : (⨆ x ∈ ball c r, ‖(G ∘ f) x‖ₑ) ≤ ENNReal.ofReal (max M0 0) := by
    refine iSup₂_le fun x hx => ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((hM0 _ (hfK x hx)).trans (le_max_left _ _))
  have h2 := eHolderNorm_le_two_mul_sup_fderiv hα hr hdiff
  have h3 : (⨆ x ∈ ball c r, ‖fderiv ℝ (G ∘ f) x‖ₑ) ≤ ENNReal.ofReal (max M1 0 * max Cd 0) := by
    refine iSup₂_le fun x hx => ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hder x hx)
  calc _ ≤ ENNReal.ofReal (max M0 0) + 2 * ENNReal.ofReal (max M1 0 * max Cd 0) :=
        add_le_add h1 (h2.trans (by gcongr))
    _ = ENNReal.ofReal (max M0 0 + 2 * max M1 0 * max Cd 0) := by
        rw [ENNReal.ofReal_add (le_max_right _ _) (by positivity), mul_assoc,
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        simp

end GHE

theorem gh_enorm_id_le (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ‖(ContinuousLinearMap.id ℝ F)‖ₑ ≤ 1 := by
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 ContinuousLinearMap.norm_id_le

section GHP
local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem gh_chartP {c₀ C₀ : ℝ} {α : ℝ≥0} (hc₀ : c₀ ≤ 1) (hα1 : α ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (bg ũ : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) (t : ℝ), AdmissibleBg c₀ C₀ α bg →
      ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := 3) ũ p) (ball 0 c₀) →
      holderENormOn 0 α (ball 0 c₀) (fun p => extDeriv (fun q : E7 => atPoint (k := 3) ũ q) p -
          t • (fderiv ℝ Theta (atPoint (k := 3) bg p) (atPoint (k := 3) ũ p) : Alt 4)) ≤
        ENNReal.ofReal (K * (1 + |t|)) * holderENormOn 1 α (ball 0 c₀) (fun p : E7 => atPoint (k := 3) ũ p) := by
  have hP : IsOpen {w : Alt 3 | IsPositive w} := isOpen_setOf_isPositive
  have hΘ : ContDiffOn ℝ ∞ Theta {w : Alt 3 | IsPositive w} := contDiffOn_Theta
  have hG : ContDiffOn ℝ 1 (fderiv ℝ Theta) {w : Alt 3 | IsPositive w} :=
    (hΘ.fderiv_of_isOpen hP (m := 1) (by simp)).of_le le_rfl
  have hK := isCompact_admissible C₀
  obtain ⟨M0, M1, hM0, hM1, hcomp⟩ := gh_h0_comp (G := fderiv ℝ Theta) hP hG hK
    (fun w hw => hw.1) hα1
  refine ⟨4 + 2 * (M0 + 2 * M1 * max C₀ 0), by positivity, ?_⟩
  intro bg ũ t hbg hũ
  set u : E7 → Alt 3 := fun p => atPoint (k := 3) ũ p with hu
  set g : E7 → Alt 3 := fun p => atPoint (k := 3) bg p with hg
  have hũd : DifferentiableOn ℝ u (ball 0 c₀) := hũ.differentiableOn one_ne_zero
  have hgd : DifferentiableOn ℝ g (ball 0 c₀) := hbg.smooth.differentiableOn (by simp)
  have hgK : ∀ x ∈ ball (0 : E7) c₀, g x ∈ {w : Alt 3 | IsPositive w ∧ ∀ v : E7,
      C₀⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2 ∧ ‖frame w v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2} :=
    fun x hx => ⟨hbg.pos x hx, hbg.metric x hx⟩
  have hgder : ∀ x ∈ ball (0 : E7) c₀, ‖fderiv ℝ g x‖ ≤ max C₀ 0 := by
    intro x hx
    have := csnl_adm_iter hbg 1 (by simp) x hx
    rwa [norm_iteratedFDeriv_one] at this
  have hGg := hcomp hc₀ g hgd hgK hgder
  -- pieces
  have e1 := gh_h0_extDeriv α (ball (0 : E7) c₀) u
  have e2 := gh_h0_le_h1 hα1 hc₀ hũd
  have e3 := holderENormOn_zero_bilinear α (ball (0 : E7) c₀)
    (ContinuousLinearMap.id ℝ (Alt 3 →L[ℝ] Alt 4)) (fderiv ℝ Theta ∘ g) u
  have hid := gh_enorm_id_le (Alt 3 →L[ℝ] Alt 4)
  set a := holderENormOn 1 α (ball (0 : E7) c₀) u with ha
  set Mg := M0 + 2 * M1 * max C₀ 0 with hMg
  have hMg0 : 0 ≤ Mg := by positivity
  rw [max_assoc, max_self] at hGg
  have hF2 : holderENormOn 0 α (ball (0 : E7) c₀) (fun p => (fderiv ℝ Theta (g p)) (u p)) ≤
      ENNReal.ofReal Mg * (2 * a) := by
    refine e3.trans ?_
    calc _ ≤ 1 * ENNReal.ofReal Mg * (2 * a) :=
          mul_le_mul' (mul_le_mul' hid hGg) e2
      _ = _ := by rw [one_mul]
  have hfun : (fun p => extDeriv u p - t • (fderiv ℝ Theta (g p) (u p) : Alt 4)) =
      (fun p => extDeriv u p) + (-t) • (fun p => (fderiv ℝ Theta (g p)) (u p)) := by
    funext p
    simp only [Pi.add_apply, Pi.smul_apply, sub_eq_add_neg]
    exact congrArg _ (neg_smul t _).symm
  have hadd := holderENormOn_add_le_of 0 α (ball (0 : E7) c₀) (fun p => extDeriv u p)
    ((-t) • (fun p => (fderiv ℝ Theta (g p)) (u p)))
    (fun i hi x _ => iteratedFDeriv_zero_add _ _ i hi x (mem_univ x))
  have hsm := holderENormOn_smul_of 0 α (ball (0 : E7) c₀) (-t)
    (fun p => (fderiv ℝ Theta (g p)) (u p))
    (fun i hi x _ => iteratedFDeriv_zero_smul _ _ i hi x (mem_univ x))
  rw [hfun]
  refine hadd.trans ?_
  rw [hsm]
  have h34 : ((3 : ℕ) : ℝ) + 1 = 4 := by norm_num
  rw [h34] at e1
  have h2 : ENNReal.ofReal 2 = 2 := by simp
  have hnt : ‖-t‖ₑ = ENNReal.ofReal |t| := by
    rw [← ofReal_norm, norm_neg, Real.norm_eq_abs]
  calc _ ≤ ENNReal.ofReal 4 * a + ‖-t‖ₑ * (ENNReal.ofReal Mg * (2 * a)) :=
        add_le_add e1 (mul_le_mul' le_rfl hF2)
    _ = ENNReal.ofReal (4 + |t| * (Mg * 2)) * a := by
        have hE : ENNReal.ofReal (4 + |t| * (Mg * 2)) =
            ENNReal.ofReal 4 + ENNReal.ofReal |t| * (ENNReal.ofReal Mg * 2) := by
          rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (abs_nonneg t),
            ENNReal.ofReal_mul hMg0, h2]
        rw [hnt, hE]
        ring
    _ ≤ _ := by
        gcongr
        nlinarith [abs_nonneg t, mul_nonneg (abs_nonneg t) hMg0]

end GHP
