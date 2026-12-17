import EinsteinSmallDiameter.Existence.PairChartNaturalAux2
import EinsteinSmallDiameter.Existence.BlowupCoreSplit4Aux1

/-!
# Helpers of `PairChartNatural.lean` (3): the two components of `dhatComp_natural`

`pcn_comp2`: `d*` of the scaled readings is `s⁻¹ · (d* at c p)` (second component);
`pcn_comp1`: the first component of `𝔻̂` of the scaled readings is the pull-back by `Dc(p)` of the one at `c p`.
Both follow the proof of `bcs4a_dT_scaled`: pointwise naturality on the open set `V`, then
`bcs4a_extDeriv_scaled` for `d` of the readings of the integrands (`∗_φ v`, resp. `ι_{v♯}Θ(φ) + f φ`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology RealInnerProductSpace
open Bundle Filter Set Metric

namespace EinsteinSmallDiameter
namespace Existence
open G2 Models Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)

section comp
variable {N : Type} [TopologicalSpace N] [ChartedSpace E7 N] [IsManifold 𝓘₇ ∞ N] [T2Space N]

/-- The second component: `d*` of the scaled readings. -/
theorem pcn_comp2 (φ : TauCeti.RoughForm 𝓘₇ N ℝ 3) (hφ : TauCeti.IsSmoothForm 𝓘₇ ∞ φ)
    (hpos : ∀ q, IsPositive (atPoint (k := 3) φ q)) (v : TauCeti.RoughForm 𝓘₇ N ℝ 1)
    (hv : TauCeti.IsSmoothForm 𝓘₇ 1 v) {c : E7 → N} {V : Set E7} (hV : IsOpen V)
    (hc : ContMDiffOn 𝓘₇ 𝓘₇ ∞ c V) (hinv : ∀ p ∈ V, (mfderiv 𝓘₇ 𝓘₇ c p).IsInvertible) {s : ℝ}
    (hs : 0 < s) :
    ∀ p ∈ V, codiff1 (M := E7) (fun q => s ^ 3 • chartReading c φ q) (fun q => s • chartReading c v q) p =
      s⁻¹ * codiff1 φ v (c p) := by
  intro p hp
  have hat : ContMDiffAt 𝓘₇ 𝓘₇ 2 c p := (hc.contMDiffAt (hV.mem_nhds hp)).of_le (by simp)
  obtain ⟨B, hB⟩ := be_exists_B hinv hp
  have hs0 : s ≠ 0 := hs.ne'
  have hσ := pcn_isSmoothForm_star1 φ v hφ hv hpos
  have hstar : ∀ y ∈ V, starφ (s ^ 3 • chartReading c φ y) one_add_six (s • chartReading c v y) =
      s ^ 6 • chartReading c (ofPt fun x => starφ (atPoint (k := 3) φ x) one_add_six (atPoint (k := 1) v x)) y := by
    intro y hy
    obtain ⟨B', hB'⟩ := be_exists_B hinv hy
    have h3 := be_scaled c φ B' hB' s hs0
    have h1 := be_scaled c v B' hB' s hs0
    have h6 := be_scaled c (ofPt fun x => starφ (atPoint (k := 3) φ x) one_add_six (atPoint (k := 1) v x)) B' hB' s hs0
    rw [pow_one] at h1
    rw [h3, h1, h6, csn_starφ_pullAlt (show IsPositive (atPoint (k := 3) φ (c y)) from hpos _)]
    rfl
  have hd : atPoint (k := 7) (TauCeti.mextDeriv (M := E7) (fun y =>
      starφ (s ^ 3 • chartReading c φ y) one_add_six (s • chartReading c v y))) p =
      s⁻¹ • pullAlt (csnSc B hs0 : E7 →L[ℝ] E7) (atPoint (k := 7) (TauCeti.mextDeriv
        (ofPt fun x => starφ (atPoint (k := 3) φ x) one_add_six (atPoint (k := 1) v x))) (c p)) := by
    have e1 : atPoint (k := 7) (TauCeti.mextDeriv (M := E7) (fun y =>
        starφ (s ^ 3 • chartReading c φ y) one_add_six (s • chartReading c v y))) p =
        atPoint (k := 7) (TauCeti.mextDeriv (M := E7) (fun y => s ^ 6 • chartReading c
          (ofPt fun x => starφ (atPoint (k := 3) φ x) one_add_six (atPoint (k := 1) v x)) y)) p :=
      csn_mextDeriv_congr (by
        filter_upwards [hV.mem_nhds hp] with y hy
        exact hstar y hy)
    rw [e1, bcs4a_extDeriv_scaled hat _ hσ, be_reading c _ B hB, csn_pullAlt_Sc, smul_smul]
    congr 1; field_simp
  have hφp := be_scaled c φ B hB s hs0
  show -(starφ (s ^ 3 • chartReading c φ p) seven_add_zero (atPoint (k := 7) (TauCeti.mextDeriv (M := E7)
      (fun y => starφ (s ^ 3 • chartReading c φ y) one_add_six (s • chartReading c v y))) p)) ![] =
    s⁻¹ * -(starφ (atPoint (k := 3) φ (c p)) seven_add_zero (atPoint (k := 7) (TauCeti.mextDeriv
      (fun y => starφ (atPoint (k := 3) φ y) one_add_six (atPoint (k := 1) v y))) (c p))) ![]
  rw [hd, hφp, csn_starφ_smul, csn_starφ_pullAlt (show IsPositive (atPoint (k := 3) φ (c p)) from hpos _),
    pcn_pullAlt_zero]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [mul_neg]
  rfl


/-! ### The first component -/

section pcd
variable {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]

/-- The integrand `x ↦ ι_{v♯}Θ(φ) + f φ` of `muGen`, as a form. -/
noncomputable def pcnEo (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (v : TauCeti.RoughForm 𝓘₇ M ℝ 1)
    (f : TauCeti.RoughForm 𝓘₇ M ℝ 0) : TauCeti.RoughForm 𝓘₇ M ℝ 3 :=
  ofPt fun x => pcnE1 (atPoint (k := 3) φ x) (atPoint (k := 1) v x) +
    (atPoint (k := 0) f x ![]) • atPoint (k := 3) φ x

/-- `𝔻` as a 1-form from the background value and the value of the multiplier. -/
noncomputable def pcnDirac (w : Alt 3) (μ : Alt 4) : Alt 1 := basisForm (pcnF w (Theta w) μ)

theorem pcn_muGen_eq (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (v : TauCeti.RoughForm 𝓘₇ M ℝ 1)
    (f : TauCeti.RoughForm 𝓘₇ M ℝ 0) :
    muGen φ (fun y => pcSharp (atPoint (k := 3) φ y) (atPoint (k := 1) v y))
      (fun y => atPoint (k := 0) f y ![]) = TauCeti.mextDeriv (pcnEo φ v f) := rfl

theorem pcn_dhat_fst (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (v : TauCeti.RoughForm 𝓘₇ M ℝ 1)
    (f : TauCeti.RoughForm 𝓘₇ M ℝ 0) (x : M) :
    (dhatComp φ v f x).1 = pcnDirac (atPoint (k := 3) φ x) (atPoint (k := 4) (muGen φ
      (fun y => pcSharp (atPoint (k := 3) φ y) (atPoint (k := 1) v y))
      (fun y => atPoint (k := 0) f y ![])) x) :=
  rfl

theorem pcn_dhat_fst' (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (v : TauCeti.RoughForm 𝓘₇ M ℝ 1)
    (f : TauCeti.RoughForm 𝓘₇ M ℝ 0) (x : M) :
    (dhatComp φ v f x).1 = pcnDirac (atPoint (k := 3) φ x)
      (atPoint (k := 4) (TauCeti.mextDeriv (pcnEo φ v f)) x) := by
  rw [pcn_dhat_fst, pcn_muGen_eq]

end pcd

theorem pcn_dirac_natural {w : Alt 3} (hw : IsPositive w) (B : E7 ≃L[ℝ] E7) {s : ℝ} (hs0 : s ≠ 0)
    (μ : Alt 4) :
    pcnDirac (pullAlt (csnSc B hs0 : E7 →L[ℝ] E7) w) (s⁻¹ • pullAlt (csnSc B hs0 : E7 →L[ℝ] E7) μ) =
      (pcnDirac w μ).compContinuousLinearMap (B : E7 →L[ℝ] E7) := by
  have hSZ : ∀ Z, csnSc B hs0 Z = s • B Z := fun Z => by simp [csnSc]
  have hF : ∀ Z, pcnF (pullAlt (csnSc B hs0 : E7 →L[ℝ] E7) w) (Theta (pullAlt (csnSc B hs0 : E7 →L[ℝ] E7) w))
      (s⁻¹ • pullAlt (csnSc B hs0 : E7 →L[ℝ] E7) μ) Z = pcnF w (Theta w) μ (B Z) := by
    intro Z
    rw [Theta_pullAlt hw (csnSc B hs0), pcnF_smul_right, pcnF_pullAlt hw, hSZ, pcnF_smul]
    field_simp
  ext t
  have h1 := pcn_basisForm_apply (pcnF (pullAlt (csnSc B hs0 : E7 →L[ℝ] E7) w)
      (Theta (pullAlt (csnSc B hs0 : E7 →L[ℝ] E7) w)) (s⁻¹ • pullAlt (csnSc B hs0 : E7 →L[ℝ] E7) μ))
    (pcnF_add _ _ _) (pcnF_smul _ _ _) t
  have h2 := pcn_basisForm_apply (pcnF w (Theta w) μ) (pcnF_add _ _ _) (pcnF_smul _ _ _)
    (fun i => B (t i))
  show basisForm _ t = basisForm (pcnF w (Theta w) μ) (fun i => B (t i))
  rw [h1, h2, hF]

theorem pcn_comp1 (φ : TauCeti.RoughForm 𝓘₇ N ℝ 3) (hφ : TauCeti.IsSmoothForm 𝓘₇ ∞ φ)
    (hpos : ∀ q, IsPositive (atPoint (k := 3) φ q)) (v : TauCeti.RoughForm 𝓘₇ N ℝ 1)
    (f : TauCeti.RoughForm 𝓘₇ N ℝ 0) (hv : TauCeti.IsSmoothForm 𝓘₇ 1 v)
    (hf : TauCeti.IsSmoothForm 𝓘₇ 1 f) {c : E7 → N} {V : Set E7} (hV : IsOpen V)
    (hc : ContMDiffOn 𝓘₇ 𝓘₇ ∞ c V) (hinv : ∀ p ∈ V, (mfderiv 𝓘₇ 𝓘₇ c p).IsInvertible) {s : ℝ}
    (hs : 0 < s) :
    ∀ p ∈ V,
      (dhatComp (M := E7) (fun q => s ^ 3 • chartReading c φ q) (fun q => s • chartReading c v q)
        (chartReading c f) p).1 =
      (dhatComp φ v f (c p)).1.compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ c p) := by
  intro p hp
  have hat : ContMDiffAt 𝓘₇ 𝓘₇ 2 c p := (hc.contMDiffAt (hV.mem_nhds hp)).of_le (by simp)
  obtain ⟨B, hB⟩ := be_exists_B hinv hp
  have hs0 : s ≠ 0 := hs.ne'
  have hEo : TauCeti.IsSmoothForm 𝓘₇ 1 (pcnEo φ v f) := pcn_isSmoothForm_E φ v f hφ hv hf hpos
  have hE : ∀ y ∈ V, pcnE1 (s ^ 3 • chartReading c φ y) (s • chartReading c v y) +
      (chartReading c f y ![]) • (s ^ 3 • chartReading c φ y) = s ^ 3 • chartReading c (pcnEo φ v f) y := by
    intro y hy
    obtain ⟨B', hB'⟩ := be_exists_B hinv hy
    have h3 := be_scaled c φ B' hB' s hs0
    have h1 := be_scaled c v B' hB' s hs0
    rw [pow_one] at h1
    have hE3 := be_scaled c (pcnEo φ v f) B' hB' s hs0
    have hf0 : chartReading c f y ![] = atPoint (k := 0) f (c y) ![] := by
      rw [be_reading c f B' hB', pcn_pullAlt_zero]
    rw [h3, h1, hf0, hE3, pcn_E1_pullAlt (show IsPositive (atPoint (k := 3) φ (c y)) from hpos _)]
    show _ = pullAlt (csnSc B' hs0 : E7 →L[ℝ] E7) (pcnE1 (atPoint (k := 3) φ (c y)) (atPoint (k := 1) v (c y)) +
      (atPoint (k := 0) f (c y) ![]) • atPoint (k := 3) φ (c y))
    ext u; rfl
  have hmu : atPoint (k := 4) (TauCeti.mextDeriv (M := E7) (pcnEo (fun q => s ^ 3 • chartReading c φ q)
      (fun q => s • chartReading c v q) (chartReading c f))) p =
      s⁻¹ • pullAlt (csnSc B hs0 : E7 →L[ℝ] E7) (atPoint (k := 4) (TauCeti.mextDeriv (pcnEo φ v f)) (c p)) := by
    have e1 : atPoint (k := 4) (TauCeti.mextDeriv (M := E7) (pcnEo (fun q => s ^ 3 • chartReading c φ q)
        (fun q => s • chartReading c v q) (chartReading c f))) p =
        atPoint (k := 4) (TauCeti.mextDeriv (M := E7) (fun y => s ^ 3 • chartReading c (pcnEo φ v f) y)) p :=
      csn_mextDeriv_congr (by
        filter_upwards [hV.mem_nhds hp] with y hy
        exact hE y hy)
    rw [e1, bcs4a_extDeriv_scaled hat _ hEo, be_reading c _ B hB, csn_pullAlt_Sc, smul_smul]
    congr 1; field_simp
  have hφp := be_scaled c φ B hB s hs0
  have hw : IsPositive (atPoint (k := 3) φ (c p)) := hpos _
  refine (pcn_dhat_fst' (M := E7) _ _ _ p).trans ?_
  refine Eq.trans ?_ (congrArg (fun a : Alt 1 => a.compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ c p))
    (pcn_dhat_fst' (M := N) φ v f (c p))).symm
  show pcnDirac (s ^ 3 • chartReading c φ p) _ = _
  rw [hmu, hφp, ← hB]
  exact pcn_dirac_natural hw B hs0 _


end comp

end Existence
end EinsteinSmallDiameter
