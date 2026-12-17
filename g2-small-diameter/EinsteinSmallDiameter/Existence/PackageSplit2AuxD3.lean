import EinsteinSmallDiameter.Existence.PackageSplit2AuxD2

/-!
# Helpers: the bilinear coefficient `(ψ, μ) ↦ ι ψ ∧ μ / vol_w` as an operator family

`hdB w ψ ν = basisForm (pcnF w ψ ν)` is bilinear in `(ψ, ν)`, smooth in `w`. Through a basis of `Alt 4`:
`hdOp ψ w : Alt 4 →L Alt 1` (the operator in `ν`, smooth in `w`), and `hd_chartBil`:
`‖p ↦ hdB (bg p) (ψ p) (m p)‖_{C^{0,α}(B)} ≤ K ‖ψ‖_{C^{0,α}(B)} ‖m‖_{C^{0,α}(B)}` for an admissible `bg`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

noncomputable def hdB (w : Alt 3) (ψ ν : Alt 4) : Alt 1 := basisForm (pcnF w ψ ν)

theorem hd_pcnF_add_psi (w : Alt 3) (ψ ψ' ν : Alt 4) (Z : E7) :
    pcnF w (ψ + ψ') ν Z = pcnF w ψ ν Z + pcnF w ψ' ν Z := by
  unfold pcnF
  have : (ψ + ψ').curryLeft Z = ψ.curryLeft Z + ψ'.curryLeft Z := by ext v; rfl
  rw [this, pcnW_add_left, pcn_topRatio_add]

theorem hd_pcnF_smul_psi (w : Alt 3) (c : ℝ) (ψ ν : Alt 4) (Z : E7) :
    pcnF w (c • ψ) ν Z = c * pcnF w ψ ν Z := by
  unfold pcnF
  have : (c • ψ).curryLeft Z = c • ψ.curryLeft Z := by ext v; rfl
  rw [this, pcnW_smul_left, pcn_topRatio_smul]

theorem hd_hdB_add_psi (w : Alt 3) (ψ ψ' ν : Alt 4) : hdB w (ψ + ψ') ν = hdB w ψ ν + hdB w ψ' ν := by
  unfold hdB
  have : pcnF w (ψ + ψ') ν = fun Z => pcnF w ψ ν Z + pcnF w ψ' ν Z := funext (hd_pcnF_add_psi w ψ ψ' ν)
  rw [this]; exact sdo_basisForm_add _ _

theorem hd_hdB_smul_psi (w : Alt 3) (c : ℝ) (ψ ν : Alt 4) : hdB w (c • ψ) ν = c • hdB w ψ ν := by
  unfold hdB
  have : pcnF w (c • ψ) ν = fun Z => c * pcnF w ψ ν Z := funext (hd_pcnF_smul_psi w c ψ ν)
  rw [this]; exact sdo_basisForm_smul _ _

theorem hd_hdB_add_nu (w : Alt 3) (ψ ν ν' : Alt 4) : hdB w ψ (ν + ν') = hdB w ψ ν + hdB w ψ ν' := by
  unfold hdB
  have : pcnF w ψ (ν + ν') = fun Z => pcnF w ψ ν Z + pcnF w ψ ν' Z := by
    funext Z; unfold pcnF; rw [gh_pcnW_add_right, pcn_topRatio_add]
  rw [this]; exact sdo_basisForm_add _ _

theorem hd_hdB_smul_nu (w : Alt 3) (c : ℝ) (ψ ν : Alt 4) : hdB w ψ (c • ν) = c • hdB w ψ ν := by
  unfold hdB
  have : pcnF w ψ (c • ν) = fun Z => c * pcnF w ψ ν Z := funext (fun Z => pcnF_smul_right w ψ ν c Z)
  rw [this]; exact sdo_basisForm_smul _ _

/-- the operator in `ν` through a basis of `Alt 4`. -/
noncomputable def hdOp (ψ : Alt 4) (w : Alt 3) : Alt 4 →L[ℝ] Alt 1 :=
  ∑ j, (StrongDual.smulRightL ℝ (Alt 4) (Alt 1)
    (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ (Alt 4)).coord j)))
    (hdB w ψ (Module.finBasis ℝ (Alt 4) j))

theorem hd_Op_apply (ψ : Alt 4) (w : Alt 3) (ν : Alt 4) : hdOp ψ w ν = hdB w ψ ν := by
  have h1 : hdOp ψ w ν = ∑ j, ((Module.finBasis ℝ (Alt 4)).coord j ν) •
      hdB w ψ (Module.finBasis ℝ (Alt 4) j) := by
    simp [hdOp]
  rw [h1]
  conv_rhs => rw [← (Module.finBasis ℝ (Alt 4)).sum_repr ν]
  let L : Alt 4 →ₗ[ℝ] Alt 1 := ⟨⟨fun ν => hdB w ψ ν, hd_hdB_add_nu w ψ⟩, fun c a => hd_hdB_smul_nu w c ψ a⟩
  have hL : ∀ ν, hdB w ψ ν = L ν := fun ν => rfl
  rw [hL, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  rfl

set_option maxRecDepth 100000 in
theorem hd_contDiffOn_hdB_fixed (ψ ν : Alt 4) :
    ContDiffOn ℝ ∞ (fun w : Alt 3 => hdB w ψ ν) {w : Alt 3 | IsPositive w} := by
  have hfun : ∀ i : Fin 7, ContDiffOn ℝ ∞ (fun w : Alt 3 => pcnF w ψ ν (E7.e i))
      {w : Alt 3 | IsPositive w} := by
    intro i
    have := sdo_contDiffOn_topRatioG (f := fun w : Alt 3 => w)
      (g := fun _ : Alt 3 => pcnW (pcnCurryL i ψ) ν)
      (contDiff_id.contDiffOn (s := {w : Alt 3 | IsPositive w}))
      (contDiffOn_const (s := {w : Alt 3 | IsPositive w})) (fun w hw => hw)
    refine this.congr (fun w _ => ?_)
    show topRatio w (pcnW (pcnCurryL i ψ) ν) = _
    simp only [pcnCurryL_apply]
  have hsum : ContDiffOn ℝ ∞ (fun w : Alt 3 => ∑ i : Fin 7, pcnF w ψ ν (E7.e i) •
      ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1) (E7.coord i)) {w : Alt 3 | IsPositive w} := by
    refine ContDiffOn.sum (fun i _ => ?_)
    have h1 := (ContinuousLinearMap.toSpanSingleton ℝ (ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ
      (0 : Fin 1) (E7.coord i))).contDiff.comp_contDiffOn (hfun i)
    exact h1.congr (fun w _ => rfl)
  exact hsum.congr (fun w _ => rfl)

theorem hd_contDiffOn_hdOp (ψ : Alt 4) :
    ContDiffOn ℝ ∞ (hdOp ψ) {w : Alt 3 | IsPositive w} := by
  have hsum : ContDiffOn ℝ ∞ (fun w : Alt 3 => ∑ j, (StrongDual.smulRightL ℝ (Alt 4) (Alt 1)
      (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ (Alt 4)).coord j)))
      (hdB w ψ (Module.finBasis ℝ (Alt 4) j))) {w : Alt 3 | IsPositive w} := by
    refine ContDiffOn.sum (fun j _ => ?_)
    exact (ContinuousLinearMap.contDiff _).comp_contDiffOn (hd_contDiffOn_hdB_fixed _ _)
  exact hsum

theorem hd_hdB_expand (w : Alt 3) (ψ ν : Alt 4) :
    hdB w ψ ν = ∑ j, ((Module.finBasis ℝ (Alt 4)).coord j ψ) • hdOp (Module.finBasis ℝ (Alt 4) j) w ν := by
  have : ∀ j, hdOp (Module.finBasis ℝ (Alt 4) j) w ν = hdB w (Module.finBasis ℝ (Alt 4) j) ν :=
    fun j => hd_Op_apply _ _ _
  simp only [this]
  let L : Alt 4 →ₗ[ℝ] Alt 1 := ⟨⟨fun ψ => hdB w ψ ν, fun a b => hd_hdB_add_psi w a b ν⟩,
    fun c a => hd_hdB_smul_psi w c a ν⟩
  have hL : ∀ ψ, hdB w ψ ν = L ψ := fun ψ => rfl
  conv_lhs => rw [← (Module.finBasis ℝ (Alt 4)).sum_repr ψ]
  rw [hL, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  rfl

theorem hd_chartBil {c₀ C₀ : ℝ} {α : ℝ≥0} (hc₀ : c₀ ≤ 1) (hα1 : α ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) (ψ m : E7 → Alt 4),
      AdmissibleBg c₀ C₀ α bg →
      holderENormOn 0 α (ball 0 c₀) (fun p => hdB (atPoint (k := 3) bg p) (ψ p) (m p)) ≤
        ENNReal.ofReal K * holderENormOn 0 α (ball 0 c₀) ψ * holderENormOn 0 α (ball 0 c₀) m := by
  have hK : ∀ j : Fin (Module.finrank ℝ (Alt 4)), ∃ K : ℝ, 0 ≤ K ∧ ∀ (bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3)
      (m : E7 → Alt 4), AdmissibleBg c₀ C₀ α bg →
      holderENormOn 0 α (ball 0 c₀) (fun p => hdOp (Module.finBasis ℝ (Alt 4) j) (atPoint (k := 3) bg p) (m p)) ≤
        ENNReal.ofReal K * holderENormOn 0 α (ball 0 c₀) m := fun j =>
    hd_chartOp (C₀ := C₀) hc₀ hα1 (hdOp (Module.finBasis ℝ (Alt 4) j))
      ((hd_contDiffOn_hdOp _).of_le (by simp))
  choose Kj hKj0 hKj using hK
  set cj : Fin (Module.finrank ℝ (Alt 4)) → ℝ := fun j =>
    ‖(LinearMap.toContinuousLinearMap ((Module.finBasis ℝ (Alt 4)).coord j) : Alt 4 →L[ℝ] ℝ)‖ with hcj
  have hcj0 : ∀ j, 0 ≤ cj j := fun j => norm_nonneg (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ (Alt 4)).coord j) : Alt 4 →L[ℝ] ℝ)
  have hsum0 : 0 ≤ ∑ j, cj j * Kj j := Finset.sum_nonneg (fun j _ => mul_nonneg (hcj0 j) (hKj0 j))
  refine ⟨∑ j, cj j * Kj j, hsum0, ?_⟩
  intro bg ψ m hbg
  have hexp : (fun p => hdB (atPoint (k := 3) bg p) (ψ p) (m p)) = fun p => ∑ j,
      ((Module.finBasis ℝ (Alt 4)).coord j (ψ p)) • hdOp (Module.finBasis ℝ (Alt 4) j) (atPoint (k := 3) bg p) (m p) :=
    funext fun p => hd_hdB_expand _ _ _
  rw [hexp]
  refine (hd_h0_sum α _ _ _).trans ?_
  have hterm : ∀ j, holderENormOn 0 α (ball 0 c₀) (fun p =>
      ((Module.finBasis ℝ (Alt 4)).coord j (ψ p)) • hdOp (Module.finBasis ℝ (Alt 4) j) (atPoint (k := 3) bg p) (m p)) ≤
      ENNReal.ofReal (cj j * Kj j) * holderENormOn 0 α (ball 0 c₀) ψ * holderENormOn 0 α (ball 0 c₀) m := by
    intro j
    have hn : ∀ (c : ℝ) (v : Alt 1), ‖c • v‖ₑ ≤ 1 * ‖c‖ₑ * ‖v‖ₑ := by
      intro c v
      rw [one_mul]
      exact (eNorm_smul c v).le
    have h1 := HolderComp.hc_h0_bilF α (ball (0 : E7) c₀) (fun (c : ℝ) (v : Alt 1) => c • v) (m := 1)
      (fun a a' b b' => by ext x; simp; ring) hn
      (fun p => (Module.finBasis ℝ (Alt 4)).coord j (ψ p))
      (fun p => hdOp (Module.finBasis ℝ (Alt 4) j) (atPoint (k := 3) bg p) (m p))
    have h2 := gh_h0_clm α (ball (0 : E7) c₀) (fun y : Alt 4 => (Module.finBasis ℝ (Alt 4)).coord j y)
      (fun a b => map_sub _ a b) (hcj0 j)
      (fun y => by
        have := (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ (Alt 4)).coord j) : Alt 4 →L[ℝ] ℝ).le_opNorm y
        simpa [hcj] using this) ψ
    have h3 := hKj j bg m hbg
    refine h1.trans ?_
    rw [one_mul]
    calc _ ≤ (ENNReal.ofReal (cj j) * holderENormOn 0 α (ball 0 c₀) ψ) *
          (ENNReal.ofReal (Kj j) * holderENormOn 0 α (ball 0 c₀) m) := mul_le_mul' h2 h3
      _ = _ := by rw [ENNReal.ofReal_mul (hcj0 j)]; ring
  calc _ ≤ ∑ j, ENNReal.ofReal (cj j * Kj j) * holderENormOn 0 α (ball 0 c₀) ψ *
        holderENormOn 0 α (ball 0 c₀) m := Finset.sum_le_sum fun j _ => hterm j
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg
        (fun j _ => mul_nonneg (hcj0 j) (hKj0 j))]

end Existence
end EinsteinSmallDiameter
