import EinsteinSmallDiameter.Existence.PackageSplit1AuxC4

/-!
# Helpers of `PackageSplit1.lean`: chart estimate for `d(ι_{ṽ♯}Θ(φ̃) + f̃ φ̃)`

`gh_chartE`: `‖d(ι_{ṽ♯}Θ(bg) + f̃ bg)‖_{C^{0,α}(B)} ≤ K(‖ṽ‖_{C^{1,α}(B)} + ‖f̃‖_{C^{1,α}(B)})` for an
admissible background (`K` depends only on `c₀, C₀`), via `‖ghL∘bg‖_{C^{1,α}}` (`hc_comp_h1`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

section GHE
variable {V U Z W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup U]
  [NormedSpace ℝ U] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Generic chart estimate: `‖D(L(g)v + B(f)g)‖_{C^{0,α}} ≤ K(‖v‖_{C^{1,α}} + ‖f‖_{C^{1,α}})` for
`g` valued in a compact `K ⊆ P` (`L ∈ C³(P)`, `B` a fixed bilinear map). -/
theorem gh_chartE_gen {L : V → (U →L[ℝ] W)} {P K : Set V} (hP : IsOpen P) (hL : ContDiffOn ℝ 3 L P)
    (hK : IsCompact K) (hKP : K ⊆ P) (B : Z →L[ℝ] V →L[ℝ] W) {c₀ c : ℝ} (hc₀0 : 0 < c₀)
    (hc₀ : c₀ ≤ 1) (hc : 0 ≤ c) {α : ℝ≥0} (hα1 : α ≤ 1) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ (g : E7 → V) (v : E7 → U) (f : E7 → Z), ContDiffOn ℝ 2 g (ball 0 c₀) →
      (∀ x ∈ ball (0 : E7) c₀, g x ∈ K) → (∀ x ∈ ball (0 : E7) c₀, ‖g x‖ ≤ c) →
      (∀ x ∈ ball (0 : E7) c₀, ‖fderiv ℝ g x‖ ≤ c) → (∀ x ∈ ball (0 : E7) c₀, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ c) →
      ContDiffOn ℝ 1 v (ball 0 c₀) → ContDiffOn ℝ 1 f (ball 0 c₀) →
      holderENormOn 0 α (ball 0 c₀) (fderiv ℝ (fun q => L (g q) (v q) + B (f q) (g q))) ≤
        ENNReal.ofReal Kc * (holderENormOn 1 α (ball 0 c₀) v + holderENormOn 1 α (ball 0 c₀) f) := by
  obtain ⟨M, hM0, hM⟩ := HolderComp.hc_comp_h1 (G := L) hP hL hK hKP hc hα1
  set nb : ℝ := ‖B‖ with hnb
  refine ⟨4 * M + 16 * nb * c, by positivity, ?_⟩
  intro g v f hg2 hgK hgd0 hgd1 hgd2 hv hf
  have hLg : holderENormOn 1 α (ball (0 : E7) c₀) (L ∘ g) ≤ ENNReal.ofReal M :=
    hM hc₀0 hc₀ hg2 hgK (fun y hy => ⟨hgd1 y hy, hgd2 y hy⟩)
  have hg1 : holderENormOn 1 α (ball (0 : E7) c₀) g ≤ ENNReal.ofReal (4 * c) :=
    HolderComp.hc_h1_of_bounds hα1 hc₀ hg2 hc hgd0 hgd1 hgd2
  set E1 : E7 → W := fun q => (L ∘ g) q (v q) with hE1
  set E2 : E7 → W := fun q => B (f q) (g q) with hE2
  have hLc : ContDiffOn ℝ 1 (L ∘ g) (ball 0 c₀) :=
    (hL.of_le (by norm_num)).comp (hg2.of_le (by norm_num)) (fun y hy => hKP (hgK y hy))
  have hE1c : ContDiffOn ℝ 1 E1 (ball 0 c₀) := hLc.clm_apply hv
  have hBf_f : ContDiffOn ℝ 1 (fun q => B (f q)) (ball 0 c₀) := B.contDiff.comp_contDiffOn hf
  have hE2c : ContDiffOn ℝ 1 E2 (ball 0 c₀) := hBf_f.clm_apply (hg2.of_le (by norm_num))
  have hD : ∀ p ∈ ball (0 : E7) c₀, fderiv ℝ (fun q => L (g q) (v q) + B (f q) (g q)) p =
      fderiv ℝ E1 p + fderiv ℝ E2 p := by
    intro p hp
    exact fderiv_add ((hE1c.differentiableOn one_ne_zero p hp).differentiableAt (isOpen_ball.mem_nhds hp))
      ((hE2c.differentiableOn one_ne_zero p hp).differentiableAt (isOpen_ball.mem_nhds hp))
  have hc2 := gh_h0_congr α (ball (0 : E7) c₀) hD
  have hadd := holderENormOn_add_le_of 0 α (ball (0 : E7) c₀) (fderiv ℝ E1) (fderiv ℝ E2)
    (fun i hi x _ => iteratedFDeriv_zero_add _ _ i hi x (mem_univ x))
  have hd1 := gh_h0_fderiv_le_h1 α (ball (0 : E7) c₀) E1
  have hd2 := gh_h0_fderiv_le_h1 α (ball (0 : E7) c₀) E2
  have hb1 := holderENormOn_one_bilinear hα1 hc₀ (ContinuousLinearMap.id ℝ (U →L[ℝ] W)) hLc hv
  have hid := gh_enorm_id_le (U →L[ℝ] W)
  have hb2 := holderENormOn_one_bilinear hα1 hc₀ B hf (hg2.of_le (by norm_num))
  set a := holderENormOn 1 α (ball (0 : E7) c₀) v with ha
  set b := holderENormOn 1 α (ball (0 : E7) c₀) f with hb
  have h1E1 : holderENormOn 1 α (ball (0 : E7) c₀) E1 ≤ 4 * 1 * ENNReal.ofReal M * a :=
    hb1.trans (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hid) hLg) le_rfl)
  have h1E2 : holderENormOn 1 α (ball (0 : E7) c₀) E2 ≤
      4 * ENNReal.ofReal nb * b * ENNReal.ofReal (4 * c) := by
    refine hb2.trans ?_
    have hnb' : ‖B‖ₑ = ENNReal.ofReal nb := (ofReal_norm B).symm
    rw [hnb']
    exact mul_le_mul' le_rfl hg1
  have hPQ : ∀ P Q a b : ℝ≥0∞, P * a + Q * b ≤ (P + Q) * (a + b) := fun P Q a b => by
    calc P * a + Q * b ≤ (P * a + P * b) + (Q * a + Q * b) := add_le_add le_self_add le_add_self
      _ = _ := by ring
  have h4' : ENNReal.ofReal 4 = 4 := by simp
  have h16 : ENNReal.ofReal (4 * c) = 4 * ENNReal.ofReal c := by
    rw [ENNReal.ofReal_mul (by norm_num), h4']
  have hKe : ENNReal.ofReal (4 * M + 16 * nb * c) =
      4 * ENNReal.ofReal M + 16 * ENNReal.ofReal nb * ENNReal.ofReal c := by
    have h16' : ENNReal.ofReal 16 = 16 := by simp
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num), h4',
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), h16']
  calc _ = holderENormOn 0 α (ball (0 : E7) c₀) (fun p => fderiv ℝ E1 p + fderiv ℝ E2 p) := hc2
    _ ≤ holderENormOn 0 α (ball (0 : E7) c₀) (fderiv ℝ E1) +
          holderENormOn 0 α (ball (0 : E7) c₀) (fderiv ℝ E2) := hadd
    _ ≤ holderENormOn 1 α (ball (0 : E7) c₀) E1 + holderENormOn 1 α (ball (0 : E7) c₀) E2 :=
        add_le_add hd1 hd2
    _ ≤ 4 * 1 * ENNReal.ofReal M * a + 4 * ENNReal.ofReal nb * b * ENNReal.ofReal (4 * c) :=
        add_le_add h1E1 h1E2
    _ = (4 * ENNReal.ofReal M) * a + (16 * ENNReal.ofReal nb * ENNReal.ofReal c) * b := by
        rw [h16]; ring
    _ ≤ (4 * ENNReal.ofReal M + 16 * ENNReal.ofReal nb * ENNReal.ofReal c) * (a + b) := hPQ _ _ _ _
    _ = _ := by rw [hKe]

end GHE

/-- evaluation of a `0`-form at `![]`. -/
noncomputable def ghEv0 : Alt 0 →L[ℝ] ℝ :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E7) ℝ ![]).comp
    (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ)

theorem ghEv0_apply (a : Alt 0) : ghEv0 a = a ![] := rfl

/-- `(a, w) ↦ a(![]) • w`. -/
noncomputable def ghBf : Alt 0 →L[ℝ] (Alt 3 →L[ℝ] Alt 3) :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Alt 3 →L[ℝ] Alt 3).comp ghEv0

theorem ghBf_apply (a : Alt 0) (w : Alt 3) : ghBf a w = (a ![]) • w := rfl

theorem gh_chartE {c₀ C₀ : ℝ} {α : ℝ≥0} (hc₀0 : 0 < c₀) (hc₀ : c₀ ≤ 1) (hα1 : α ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) (v : E7 → Alt 1) (f : E7 → Alt 0),
      AdmissibleBg c₀ C₀ α bg → ContDiffOn ℝ 1 v (ball 0 c₀) → ContDiffOn ℝ 1 f (ball 0 c₀) →
      holderENormOn 0 α (ball 0 c₀) (fun p => extDeriv (fun q : E7 =>
          pcnE1 (atPoint (k := 3) bg q) (v q) + (f q ![]) • atPoint (k := 3) bg q) p) ≤
        ENNReal.ofReal K * (holderENormOn 1 α (ball 0 c₀) v + holderENormOn 1 α (ball 0 c₀) f) := by
  have hP : IsOpen {w : Alt 3 | IsPositive w} := isOpen_setOf_isPositive
  have hG3 : ContDiffOn ℝ 3 ghL {w : Alt 3 | IsPositive w} := gh_contDiffOn_L.of_le (by simp)
  have hK := isCompact_admissible C₀
  obtain ⟨Kc, hKc0, hKc⟩ := gh_chartE_gen (L := ghL) (B := ghBf) hP hG3 hK (fun w hw => hw.1)
    hc₀0 hc₀ (le_max_right C₀ 0) hα1
  refine ⟨4 * Kc, by positivity, ?_⟩
  intro bg v f hbg hv hf
  set g : E7 → Alt 3 := fun p => atPoint (k := 3) bg p with hg
  have hit := csnl_adm_iter hbg
  have hg2 : ContDiffOn ℝ 2 g (ball 0 c₀) := hbg.smooth.of_le (by simp)
  have h := hKc g v f hg2 (fun x hx => ⟨hbg.pos x hx, hbg.metric x hx⟩)
    (fun x hx => by
      have := hit 0 (by simp) x hx
      rwa [norm_iteratedFDeriv_zero] at this)
    (fun x hx => by
      have := hit 1 (by simp) x hx
      rwa [norm_iteratedFDeriv_one] at this)
    (fun x hx => by
      have := hit 2 (by simp) x hx
      rwa [AtlasPartsAux4.apa4_it2] at this) hv hf
  have hEq : ∀ q ∈ ball (0 : E7) c₀,
      pcnE1 (atPoint (k := 3) bg q) (v q) + (f q ![]) • atPoint (k := 3) bg q =
        ghL (g q) (v q) + ghBf (f q) (g q) := by
    intro q hq
    rw [gh_L_eq (hbg.pos q hq), ghLw_apply, ghBf_apply]
  have hext : ∀ p ∈ ball (0 : E7) c₀, extDeriv (fun q : E7 =>
      pcnE1 (atPoint (k := 3) bg q) (v q) + (f q ![]) • atPoint (k := 3) bg q) p =
      extDeriv (fun q => ghL (g q) (v q) + ghBf (f q) (g q)) p := by
    intro p hp
    have hev : (fun q : E7 => pcnE1 (atPoint (k := 3) bg q) (v q) + (f q ![]) • atPoint (k := 3) bg q)
        =ᶠ[nhds p] (fun q => ghL (g q) (v q) + ghBf (f q) (g q)) := by
      filter_upwards [isOpen_ball.mem_nhds hp] with q hq using hEq q hq
    show ContinuousAlternatingMap.alternatizeUncurryFin _ = ContinuousAlternatingMap.alternatizeUncurryFin _
    rw [hev.fderiv_eq]
  rw [gh_h0_congr α (ball (0 : E7) c₀) hext]
  have hx := gh_h0_extDeriv0 α (ball (0 : E7) c₀) (fun q => ghL (g q) (v q) + ghBf (f q) (g q))
  have h4 : ((3 : ℕ) : ℝ) + 1 = 4 := by norm_num
  rw [h4] at hx
  refine hx.trans ?_
  rw [ENNReal.ofReal_mul (by norm_num), mul_assoc]
  exact mul_le_mul' le_rfl h

end Existence
end EinsteinSmallDiameter
