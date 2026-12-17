import EinsteinSmallDiameter.Existence.BlowupPairSteps
import EinsteinSmallDiameter.Existence.PairChartFactor
import EinsteinSmallDiameter.Existence.BlowupEquation

/-!
# Helpers of `BlowupPairFlat.lean` (1): linearity of `𝔻̂` in the pair and the pointwise bound

`bpf_dhat_smul`: `dhatComp bg (W·v) (W·f) = W · dhatComp bg v f` (model space);
`bpf_zero_step`: at one point `y`, in a chart `Φ` with `DΦ` invertible, the two components of the rescaled
`𝔻̂`-reading of `(V, u)` are bounded by the `C^{0,α}_{δ;1}` norms of `𝔻(V,u)` and `d*V♭`
(pair analogue of `be_zero_step`, via `dhatComp_natural`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set
namespace EinsteinSmallDiameter
namespace Existence
open Models Construction G2
local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem bpf_pcSharp_smul (w : Alt 3) (c : ℝ) (v : Alt 1) : pcSharp w (c • v) = c • pcSharp w v := by
  unfold pcSharp
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, Finset.mul_sum]
  congr 1
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem bpf_muGen_eq (bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) (X : (x : E7) → TangentSpace 𝓘₇ x) (t : E7 → ℝ) :
    muGen bg X t = TauCeti.mextDeriv
      (TauCeti.RoughForm.interior X (fun y => (Theta (bg y) : Alt 4)) + fun y => t y • bg y) := rfl

theorem bpf_inner_smul (om : TauCeti.RoughForm 𝓘₇ E7 ℝ 4) (g : TauCeti.RoughForm 𝓘₇ E7 ℝ 3)
    (V : (x : E7) → TangentSpace 𝓘₇ x) (u : E7 → ℝ) (W : ℝ) :
    TauCeti.mextDeriv (TauCeti.RoughForm.interior (fun x => W • V x) om + fun y => (W * u y) • g y) =
      W • TauCeti.mextDeriv (TauCeti.RoughForm.interior V om + fun y => u y • g y) := by
  have h1 : TauCeti.RoughForm.interior (fun x => W • V x) om = W • TauCeti.RoughForm.interior V om :=
    TauCeti.RoughForm.interior_smul_field (fun _ => W) V om
  rw [h1, ← TauCeti.mextDeriv_smul]
  congr 1
  funext y
  simp only [Pi.add_apply, Pi.smul_apply, smul_add, smul_smul]

theorem bpf_muGen_smul (bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) (V : (x : E7) → TangentSpace 𝓘₇ x)
    (u : E7 → ℝ) (W : ℝ) :
    muGen bg (fun x => W • V x) (fun x => W * u x) = W • muGen bg V u := by
  rw [bpf_muGen_eq, bpf_muGen_eq]
  exact bpf_inner_smul _ _ _ _ _

theorem bpf_basisForm_smul (c : ℝ) (f : E7 → ℝ) :
    basisForm (fun Z => c * f Z) = c • basisForm f := by
  simp only [basisForm, Finset.smul_sum, smul_smul]

theorem bpf_topRatio_smul (w : Alt 3) (c : ℝ) (a : Alt 7) :
    topRatio w (c • a) = c * topRatio w a := by
  unfold topRatio
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_div_assoc]

theorem bpf_wedge_smul_r (w : Alt 3) (μ : Alt 4) (c : ℝ) (Z : E7) :
    (ContinuousAlternatingMap.wedge ((Theta w).curryLeft Z) (c • μ) : Alt 7) =
      c • ContinuousAlternatingMap.wedge ((Theta w).curryLeft Z) μ :=
  ContinuousAlternatingMap.wedge_smul_right _ _ _

/-- The Dirac integrand `Z ↦ topRatio w (ι_Z Θ(w) ∧ m)`. -/
noncomputable def bpfR (w : Alt 3) (m : Alt 4) (Z : E7) : ℝ :=
  topRatio w (ContinuousAlternatingMap.wedge ((Theta w).curryLeft Z) m : Alt 7)

set_option maxRecDepth 100000 in
theorem bpf_ratio_smul (w : Alt 3) (μ : Alt 4) (c : ℝ) (Z : E7) :
    topRatio w (ContinuousAlternatingMap.wedge ((Theta w).curryLeft Z) (c • μ) : Alt 7) =
      c * topRatio w (ContinuousAlternatingMap.wedge ((Theta w).curryLeft Z) μ : Alt 7) := by
  rw [bpf_wedge_smul_r]
  exact bpf_topRatio_smul _ _ _

theorem bpfR_smul (w : Alt 3) (μ : Alt 4) (c : ℝ) (Z : E7) :
    bpfR w (c • μ) Z = c * bpfR w μ Z := bpf_ratio_smul w μ c Z

theorem bpf_dirac_alg (w : Alt 3) (m : Alt 4) (W : ℝ) :
    basisForm (bpfR w (W • m)) = W • basisForm (bpfR w m) := by
  have : bpfR w (W • m) = fun Z => W * bpfR w m Z := funext (bpfR_smul w m W)
  rw [this]
  exact bpf_basisForm_smul _ _

theorem bpf_dirac_smul (bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) (V : (x : E7) → TangentSpace 𝓘₇ x)
    (u : E7 → ℝ) (W : ℝ) (y : E7) :
    atPoint (k := 1) (diracForm bg (fun x => W • V x) (fun x => W * u x)) y =
      W • atPoint (k := 1) (diracForm bg V u) y := by
  have h1 : atPoint (k := 1) (diracForm bg (fun x => W • V x) (fun x => W * u x)) y =
      basisForm (bpfR (atPoint (k := 3) bg y)
        (atPoint (k := 4) (muGen bg (fun x => W • V x) (fun x => W * u x)) y)) := rfl
  have h2 : atPoint (k := 1) (diracForm bg V u) y =
      basisForm (bpfR (atPoint (k := 3) bg y) (atPoint (k := 4) (muGen bg V u) y)) := rfl
  rw [h1, h2, bpf_muGen_smul]
  exact bpf_dirac_alg _ _ _

set_option maxRecDepth 100000 in
theorem bpf_dhat_smul (bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) (v : TauCeti.RoughForm 𝓘₇ E7 ℝ 1)
    (f : TauCeti.RoughForm 𝓘₇ E7 ℝ 0) (W : ℝ) (y : E7) :
    dhatComp (M := E7) bg (fun q => W • v q) (fun q => W • f q) y =
      W • dhatComp (M := E7) bg v f y := by
  have hcod : codiff1 bg (W • v) y = W * codiff1 bg v y := by
    show slvCod1 (atPoint (k := 3) bg y)
        (atPoint (k := 7) (TauCeti.mextDeriv (slvStar1 bg (W • v))) y) =
      W * slvCod1 (atPoint (k := 3) bg y) (atPoint (k := 7) (TauCeti.mextDeriv (slvStar1 bg v)) y)
    rw [slvStar1_smul, TauCeti.mextDeriv_smul]
    have h1 : atPoint (k := 7) (W • TauCeti.mextDeriv (slvStar1 bg v)) y =
        W • atPoint (k := 7) (TauCeti.mextDeriv (slvStar1 bg v)) y := rfl
    rw [h1]
    exact slvCod1_smul _ _ _
  refine Prod.ext ?_ ?_
  · have eV : ∀ x, pcSharp (atPoint (k := 3) bg x) (atPoint (k := 1) (fun q => W • v q) x) =
        W • pcSharp (atPoint (k := 3) bg x) (atPoint (k := 1) v x) := fun x =>
      bpf_pcSharp_smul _ _ _
    have eU : ∀ x, atPoint (k := 0) (fun q => W • f q) x ![] = W * atPoint (k := 0) f x ![] :=
      fun x => rfl
    show atPoint (k := 1) (diracForm bg
        (fun x => pcSharp (atPoint (k := 3) bg x) (atPoint (k := 1) (fun q => W • v q) x))
        (fun x => atPoint (k := 0) (fun q => W • f q) x ![])) y =
      W • atPoint (k := 1) (diracForm bg
        (fun x => pcSharp (atPoint (k := 3) bg x) (atPoint (k := 1) v x))
        (fun x => atPoint (k := 0) f x ![])) y
    simp only [eV, eU]
    exact bpf_dirac_smul bg _ _ W y
  · show atPoint (k := 0) (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 bg (W • v))) y =
      W • atPoint (k := 0) (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 bg v)) y
    ext m
    simp [TauCeti.RoughForm.ofFunction, atPoint, hcod]
    rfl


/-- degree-0 variant of `be_shift_bound`: the function reading with the extra factor `ρ x`. -/
theorem bpf_shift_bound0 {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)
    (hc₀ : 0 < c₀) {δ : ℝ} (hδ : δ ≤ 0) (x : D.M) (Φ : E7 → D.M) (y : E7) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hinv : (mfderiv 𝓘₇ 𝓘₇ Φ y).IsInvertible)
    (hup : ∀ v, ‖frame ((D.ρ x)⁻¹ ^ 3 • chartReading Φ D.φ y) v‖ ≤ Λ * ‖v‖)
    (g : TauCeti.RoughForm 𝓘₇ D.M ℝ 0)
    {N : ℝ≥0∞} (hN : A.weightedNorm 0 δ 1 g ≤ N) (hNt : N ≠ ⊤) {dm : ℝ} (hdm : 0 < dm)
    (hd : dm ≤ D.ρ (Φ y) / D.ρ x) :
    ‖(D.w δ x)⁻¹ • (D.ρ x • chartReading Φ g y)‖ ≤
      Λ ^ 0 * C₀ ^ (((0 : ℕ) : ℝ) / 2) * (dm ^ δ * dm⁻¹ * N.toReal) := by
  have hs := D.ρ_pos x
  have ha := D.ρ_pos (Φ y)
  have h1 := be_comp_bound A hc₀ δ x Φ y hΛ hinv hup (j := 0) (k := 0) 1 g hN hNt
  have e1 : (D.w δ x)⁻¹ • (D.ρ x • chartReading Φ g y) =
      D.ρ x • ((D.w δ x)⁻¹ • ((D.ρ x)⁻¹ ^ 0 • chartReading Φ g y)) := by
    rw [pow_zero, one_smul, smul_comm]
  rw [e1, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  refine (mul_le_mul_of_nonneg_left h1 hs.le).trans ?_
  have hr := be_w_ratio D δ x (Φ y)
  rw [hr]
  have h3 := be_scale_alg hs ha δ (N := N.toReal)
  have h4 : D.ρ x * (Λ ^ 0 * C₀ ^ (((0 : ℕ) : ℝ) / 2) *
      ((D.ρ (Φ y) / D.ρ x) ^ δ * D.ρ (Φ y) ^ (-(1 : ℝ)) * N.toReal)) =
      Λ ^ 0 * C₀ ^ (((0 : ℕ) : ℝ) / 2) *
        ((D.ρ (Φ y) / D.ρ x) ^ δ * (D.ρ (Φ y) / D.ρ x)⁻¹ * N.toReal) := by
    rw [← h3]; ring
  rw [h4]
  have hC : 0 ≤ Λ ^ 0 * C₀ ^ (((0 : ℕ) : ℝ) / 2) := by simp
  exact mul_le_mul_of_nonneg_left (be_scale_bound hδ hs hdm hd ENNReal.toReal_nonneg) hC

theorem bpf_zero_step (M : G2Datum) {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas M c₀ C₀ α)
    (hc₀ : 0 < c₀) {δ : ℝ} (hδ : δ ≤ 0) (x : M.M) {Φ : E7 → M.M}
    (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ) {V : Set E7} (hV : IsOpen V) {y : E7} (hy : y ∈ V)
    (hinv : ∀ p ∈ V, (mfderiv 𝓘₇ 𝓘₇ Φ p).IsInvertible) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hup : ∀ v, ‖frame ((M.ρ x)⁻¹ ^ 3 • chartReading Φ M.φ y) v‖ ≤ Λ * ‖v‖)
    (Vf : (z : M.M) → TangentSpace 𝓘₇ z) (u : M.M → ℝ)
    (hVs : TauCeti.IsSmoothForm 𝓘₇ 1 (flatφ M.φ Vf)) (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 u)
    {E : ℝ≥0∞} (hE : E ≠ ⊤)
    (h1 : A.weightedNorm 0 δ 1 (diracForm M.φ Vf u) ≤ E)
    (h2 : A.weightedNorm 0 δ 1 (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 M.φ (flatφ M.φ Vf))) ≤ E)
    {dm : ℝ} (hdm : 0 < dm) (hd : dm ≤ M.ρ (Φ y) / M.ρ x) :
    ‖(dhatComp (M := E7) (fun q => (M.ρ x)⁻¹ ^ 3 • chartReading Φ M.φ q)
        (rescReadK M δ x 1 Φ (flatφ M.φ Vf))
        (rescReadK M δ x 0 Φ (TauCeti.RoughForm.ofFunction 𝓘₇ u)) y).1‖ ≤
      Λ ^ (0 + 1) * C₀ ^ (((0 + 1 : ℕ) : ℝ) / 2) * (dm ^ δ * dm⁻¹ * E.toReal) ∧
    ‖(dhatComp (M := E7) (fun q => (M.ρ x)⁻¹ ^ 3 • chartReading Φ M.φ q)
        (rescReadK M δ x 1 Φ (flatφ M.φ Vf))
        (rescReadK M δ x 0 Φ (TauCeti.RoughForm.ofFunction 𝓘₇ u)) y).2‖ ≤
      Λ ^ 0 * C₀ ^ (((0 : ℕ) : ℝ) / 2) * (dm ^ δ * dm⁻¹ * E.toReal) := by
  have hs := M.ρ_pos x
  have hsi : 0 < (M.ρ x)⁻¹ := inv_pos.2 hs
  have e1 : rescReadK M δ x 1 Φ (flatφ M.φ Vf) =
      fun q => (M.w δ x)⁻¹ • ((M.ρ x)⁻¹ • chartReading Φ (flatφ M.φ Vf) q) := by
    funext q; simp only [rescReadK, smul_smul, pow_one]
  have e0 : rescReadK M δ x 0 Φ (TauCeti.RoughForm.ofFunction 𝓘₇ u) =
      fun q => (M.w δ x)⁻¹ • chartReading Φ (TauCeti.RoughForm.ofFunction 𝓘₇ u) q := by
    funext q; simp only [rescReadK, pow_zero, mul_one]
  rw [e1, e0]
  have hf : TauCeti.IsSmoothForm 𝓘₇ 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u) :=
    TauCeti.isSmoothForm_ofFunction_iff.2 hu
  have hnat := dhatComp_natural M.φ M.smooth M.positive (flatφ M.φ Vf)
    (TauCeti.RoughForm.ofFunction 𝓘₇ u) hVs hf hV (hΦ.contMDiffOn) hinv hsi y hy
  have key : dhatComp (M := E7) (fun q => (M.ρ x)⁻¹ ^ 3 • chartReading Φ M.φ q)
      (fun q => (M.w δ x)⁻¹ • (M.ρ x)⁻¹ • chartReading Φ (flatφ M.φ Vf) q)
      (fun q => (M.w δ x)⁻¹ • chartReading Φ (TauCeti.RoughForm.ofFunction 𝓘₇ u) q) y =
      (M.w δ x)⁻¹ • dhatComp (M := E7) (fun q => (M.ρ x)⁻¹ ^ 3 • chartReading Φ M.φ q)
      (fun q => (M.ρ x)⁻¹ • chartReading Φ (flatφ M.φ Vf) q)
      (chartReading Φ (TauCeti.RoughForm.ofFunction 𝓘₇ u)) y :=
    bpf_dhat_smul _ _ _ _ _
  have hA : (dhatComp M.φ (flatφ M.φ Vf) (TauCeti.RoughForm.ofFunction 𝓘₇ u) (Φ y)).1.compContinuousLinearMap
      (mfderiv 𝓘₇ 𝓘₇ Φ y) = chartReading Φ (diracForm M.φ Vf u) y := by
    unfold chartReading
    rw [← diracForm_eq_dhatComp]
    rfl
  have hB : (dhatComp M.φ (flatφ M.φ Vf) (TauCeti.RoughForm.ofFunction 𝓘₇ u) (Φ y)).2.compContinuousLinearMap
      (mfderiv 𝓘₇ 𝓘₇ Φ y) = chartReading Φ (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 M.φ (flatφ M.φ Vf))) y :=
    rfl
  have hnat2 : dhatComp (M := E7) (fun q => (M.ρ x)⁻¹ ^ 3 • chartReading Φ M.φ q)
      (fun q => (M.ρ x)⁻¹ • chartReading Φ (flatφ M.φ Vf) q)
      (chartReading Φ (TauCeti.RoughForm.ofFunction 𝓘₇ u)) y =
      (chartReading Φ (diracForm M.φ Vf u) y, (M.ρ x) • chartReading Φ
        (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 M.φ (flatφ M.φ Vf))) y) := by
    rw [hnat, hA, hB, inv_inv]
    rfl
  rw [key, hnat2]
  refine ⟨?_, ?_⟩
  · have := be_shift_bound A hc₀ hδ x Φ y hΛ (hinv y hy) hup (k := 0) (j := 0)
      (diracForm M.φ Vf u) h1 hE hdm hd
    simpa using this
  · exact bpf_shift_bound0 A hc₀ hδ x Φ y hΛ (hinv y hy) hup _ h2 hE hdm hd


end Existence
end EinsteinSmallDiameter
