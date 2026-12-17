import EinsteinSmallDiameter.Existence.BlowupCoreSplit1
import EinsteinSmallDiameter.Existence.BlowupEquationAux
import EinsteinSmallDiameter.Existence.BlowupEquationAux4

/-!
# Helpers of `BlowupCoreSplit4.lean`: local naturality of `𝒟_𝖳` for a smooth map on an open set

Generalisation of `be_dT_natural_map` (`BlowupEquationAux.lean`) to an arbitrary manifold `N`, the
scale `c` arbitrary and no `τ₀` term, and with `ContMDiffOn` instead of `ContMDiff`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology RealInnerProductSpace
open Bundle Filter Set Metric

namespace EinsteinSmallDiameter
namespace Existence
open G2 Models Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)

section bcs4a
variable {N : Type} [TopologicalSpace N] [ChartedSpace E7 N] [IsManifold 𝓘₇ ∞ N] [T2Space N]

/-- `y ↦ DΘ_{φ y}(ζ y)` as a form. -/
noncomputable def bcs4U1 (φ ζ : TauCeti.RoughForm 𝓘₇ N ℝ 3) : TauCeti.RoughForm 𝓘₇ N ℝ 4 :=
  fun y => (fderiv ℝ Theta (atPoint (k := 3) φ y) (atPoint (k := 3) ζ y) : Alt 4)

/-- `y ↦ 𝖳_{φ y}(ζ y)` as a form. -/
noncomputable def bcs4T (φ ζ : TauCeti.RoughForm 𝓘₇ N ℝ 3) : TauCeti.RoughForm 𝓘₇ N ℝ 3 :=
  fun y => opTφ (atPoint (k := 3) φ y) (atPoint (k := 3) ζ y)

/-- `y ↦ ∗_{φ y}𝖳_{φ y}(ζ y)` as a form. -/
noncomputable def bcs4S (φ ζ : TauCeti.RoughForm 𝓘₇ N ℝ 3) : TauCeti.RoughForm 𝓘₇ N ℝ 4 :=
  fun y => starφ (atPoint (k := 3) φ y) three_add_four (atPoint (k := 3) (bcs4T φ ζ) y)

omit [T2Space N] in
/-- Local version of `be_extDeriv_scaled`: only `ContMDiffAt` of `Φ` at `p` is needed. -/
theorem bcs4a_extDeriv_scaled {Φ : E7 → N} {p : E7} (hΦ : ContMDiffAt 𝓘₇ 𝓘₇ 2 Φ p) {k : ℕ}
    (u : TauCeti.RoughForm 𝓘₇ N ℝ k) (hu : TauCeti.IsSmoothForm 𝓘₇ 1 u) (c : ℝ) :
    atPoint (k := k + 1) (TauCeti.mextDeriv (M := E7) (fun y => c • chartReading Φ u y)) p =
      c • chartReading Φ (TauCeti.mextDeriv u) p := by
  have h1 : atPoint (k := k + 1) (TauCeti.mextDeriv (M := E7) (fun y => c • chartReading Φ u y)) p =
      extDeriv (fun y => c • chartReading Φ u y) p := TauCeti.mextDeriv_eq_extDeriv _ p
  rw [h1]
  have h2 : (fun y => c • chartReading Φ u y) = c • chartReading Φ u := rfl
  have h3 : chartReading Φ (TauCeti.mextDeriv u) p = extDeriv (chartReading Φ u) p := by
    have h1 := TauCeti.mpullback_mextDeriv_at (I := 𝓘₇) (I' := 𝓘₇) hΦ
      ((TauCeti.isSmoothForm_def 1 u).mp hu (Φ p))
    have h2 : chartReading Φ u = TauCeti.mpullback 𝓘₇ 𝓘₇ Φ u := by
      funext q; ext v; exact (TauCeti.mpullback_apply Φ u q v).symm
    have h3 : chartReading Φ (TauCeti.mextDeriv u) p =
        TauCeti.mpullback 𝓘₇ 𝓘₇ Φ (TauCeti.mextDeriv u) p := by
      ext v; exact (TauCeti.mpullback_apply Φ _ p v).symm
    rw [h3, h1, h2, TauCeti.mextDeriv_eq_extDeriv]
  rw [h2, extDeriv_smul, h3]

set_option maxHeartbeats 800000 in
/-- Local naturality of the components of `𝒟_𝖳` for the `c³`-scaled readings in a map `Φ` which is smooth
with invertible differential on the open set `V`. -/
theorem bcs4a_dT_scaled (φ ζ : TauCeti.RoughForm 𝓘₇ N ℝ 3) (hφ : TauCeti.IsSmoothForm 𝓘₇ ∞ φ)
    (hpos : ∀ x, IsPositive (atPoint (k := 3) φ x)) (hζ : TauCeti.IsSmoothForm 𝓘₇ 1 ζ)
    {Φ : E7 → N} {V : Set E7} (hV : IsOpen V) (hΦ : ContMDiffOn 𝓘₇ 𝓘₇ ∞ Φ V)
    (hinv : ∀ p ∈ V, (mfderiv 𝓘₇ 𝓘₇ Φ p).IsInvertible) {c : ℝ} (hc : c ≠ 0) :
    ∀ p ∈ V,
      dTComponents (M := E7) (fun q => c ^ 3 • chartReading Φ φ q)
        (fun q => c ^ 3 • chartReading Φ ζ q) p =
      (c ^ 3 • chartReading Φ (TauCeti.mextDeriv ζ) p,
        c ^ 4 • chartReading Φ (TauCeti.mextDeriv (bcs4U1 φ ζ)) p,
        chartReading Φ (gaugeForm φ (bcs4T φ ζ)) p) := by
  intro p hp
  have hat : ContMDiffAt 𝓘₇ 𝓘₇ 2 Φ p := (hΦ.contMDiffAt (hV.mem_nhds hp)).of_le (by simp)
  have hφ1 : TauCeti.IsSmoothForm 𝓘₇ 1 φ := hφ.of_le (by simp)
  have hu1 : TauCeti.IsSmoothForm 𝓘₇ 1 (bcs4U1 φ ζ) :=
    csn_isSmoothForm_dTheta φ ζ hφ hζ hpos
  have hη : TauCeti.IsSmoothForm 𝓘₇ 1 (bcs4T φ ζ) :=
    csn_isSmoothForm_opT φ ζ hφ hζ hpos
  have hF : TauCeti.IsSmoothForm 𝓘₇ 1 (bcs4S φ ζ) :=
    csn_isSmoothForm_star φ _ hφ hη hpos
  -- pointwise naturality at points of the ball
  have hnatΘ : ∀ y ∈ V,
      (fderiv ℝ Theta (c ^ 3 • chartReading Φ φ y) (c ^ 3 • chartReading Φ ζ y) : Alt 4) =
        c ^ 4 • chartReading Φ (bcs4U1 φ ζ) y := by
    intro y hy
    obtain ⟨B, hB⟩ := be_exists_B hinv hy
    rw [be_scaled Φ φ B hB c hc, be_scaled Φ ζ B hB c hc, be_scaled Φ (bcs4U1 φ ζ) B hB c hc,
      fderiv_Theta_pullAlt (show IsPositive (atPoint (k := 3) φ (Φ y)) from hpos _)]
    rfl
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact bcs4a_extDeriv_scaled hat ζ hζ (c ^ 3)
  · show atPoint (k := 5) (TauCeti.mextDeriv (M := E7) (fun y =>
        (fderiv ℝ Theta (c ^ 3 • chartReading Φ φ y)
          (c ^ 3 • chartReading Φ ζ y) : Alt 4))) p = _
    have e1 : atPoint (k := 5) (TauCeti.mextDeriv (M := E7) (fun y =>
        (fderiv ℝ Theta (c ^ 3 • chartReading Φ φ y)
          (c ^ 3 • chartReading Φ ζ y) : Alt 4))) p =
        atPoint (k := 5) (TauCeti.mextDeriv (M := E7) (fun y => c ^ 4 • chartReading Φ
          (bcs4U1 φ ζ) y)) p :=
      csn_mextDeriv_congr (by
        filter_upwards [hV.mem_nhds hp] with y hy
        exact hnatΘ y hy)
    rw [e1, bcs4a_extDeriv_scaled hat _ hu1]
  · -- third component (gauge)
    obtain ⟨B, hB⟩ := be_exists_B hinv hp
    have hwp : IsPositive (atPoint (k := 3) φ (Φ p)) := hpos _
    -- the scaled form `𝖳ζ` and the star of it, on the ball
    have hTt : ∀ y ∈ V,
        opTφ (c ^ 3 • chartReading Φ φ y) (c ^ 3 • chartReading Φ ζ y) =
          c ^ 3 • chartReading Φ (bcs4T φ ζ) y := by
      intro y hy
      obtain ⟨B', hB'⟩ := be_exists_B hinv hy
      rw [be_scaled Φ φ B' hB' c hc, be_scaled Φ ζ B' hB' c hc,
        be_scaled Φ (bcs4T φ ζ) B' hB' c hc,
        csn_opTφ_pullAlt (show IsPositive (atPoint (k := 3) φ (Φ y)) from hpos _)]
      rfl
    have hstar : ∀ y ∈ V,
        starφ (c ^ 3 • chartReading Φ φ y) three_add_four
          (opTφ (c ^ 3 • chartReading Φ φ y) (c ^ 3 • chartReading Φ ζ y)) =
          c ^ 4 • chartReading Φ (bcs4S φ ζ) y := by
      intro y hy
      obtain ⟨B', hB'⟩ := be_exists_B hinv hy
      rw [hTt y hy, be_scaled Φ φ B' hB' c hc, be_scaled Φ (bcs4T φ ζ) B' hB' c hc,
        be_scaled Φ (bcs4S φ ζ) B' hB' c hc,
        csn_starφ_pullAlt (show IsPositive (atPoint (k := 3) φ (Φ y)) from hpos _)]
      rfl
    have hd5 : atPoint (k := 5) (TauCeti.mextDeriv (M := E7) (fun y =>
        starφ (c ^ 3 • chartReading Φ φ y) three_add_four
          (opTφ (c ^ 3 • chartReading Φ φ y) (c ^ 3 • chartReading Φ ζ y)))) p =
        c⁻¹ • pullAlt (csnSc B hc : E7 →L[ℝ] E7) (atPoint (k := 5) (TauCeti.mextDeriv (bcs4S φ ζ)) (Φ p)) := by
      have e1 : atPoint (k := 5) (TauCeti.mextDeriv (M := E7) (fun y =>
          starφ (c ^ 3 • chartReading Φ φ y) three_add_four
            (opTφ (c ^ 3 • chartReading Φ φ y) (c ^ 3 • chartReading Φ ζ y)))) p =
          atPoint (k := 5) (TauCeti.mextDeriv (M := E7) (fun y => c ^ 4 • chartReading Φ
            (bcs4S φ ζ) y)) p :=
        csn_mextDeriv_congr (by
          filter_upwards [hV.mem_nhds hp] with y hy
          exact hstar y hy)
      rw [e1, bcs4a_extDeriv_scaled hat _ hF, be_reading Φ _ B hB, csn_pullAlt_Sc, smul_smul]
      congr 1; field_simp
    have hdφ : atPoint (k := 4) (TauCeti.mextDeriv (M := E7) (fun y => c ^ 3 • chartReading Φ φ y)) p =
        c⁻¹ • pullAlt (csnSc B hc : E7 →L[ℝ] E7) (atPoint (k := 4) (TauCeti.mextDeriv φ) (Φ p)) := by
      rw [bcs4a_extDeriv_scaled hat φ hφ1, be_reading Φ _ B hB, csn_pullAlt_Sc, smul_smul]
      congr 1; field_simp
    have hφp : c ^ 3 • chartReading Φ φ p =
        pullAlt (csnSc B hc : E7 →L[ℝ] E7) (atPoint (k := 3) φ (Φ p)) :=
      be_scaled Φ φ B hB c hc
    have hηp : opTφ (c ^ 3 • chartReading Φ φ p) (c ^ 3 • chartReading Φ ζ p) =
        pullAlt (csnSc B hc : E7 →L[ℝ] E7) (atPoint (k := 3) (bcs4T φ ζ) (Φ p)) := by
      rw [be_scaled Φ φ B hB c hc, be_scaled Φ ζ B hB c hc, csn_opTφ_pullAlt hwp]
      rfl
    have hcodiff : codiff3 (M := E7) (fun q => c ^ 3 • chartReading Φ φ q)
        (fun y => opTφ (c ^ 3 • chartReading Φ φ y) (c ^ 3 • chartReading Φ ζ y)) p =
        c⁻¹ • pullAlt (csnSc B hc : E7 →L[ℝ] E7) (codiff3 φ (bcs4T φ ζ) (Φ p)) := by
      show -(starφ (c ^ 3 • chartReading Φ φ p) five_add_two
        (atPoint (k := 5) (TauCeti.mextDeriv (M := E7) (fun y =>
          starφ (c ^ 3 • chartReading Φ φ y) three_add_four
            (opTφ (c ^ 3 • chartReading Φ φ y) (c ^ 3 • chartReading Φ ζ y)))) p)) =
        c⁻¹ • pullAlt (csnSc B hc : E7 →L[ℝ] E7) (-(starφ (atPoint (k := 3) φ (Φ p)) five_add_two
          (atPoint (k := 5) (TauCeti.mextDeriv (bcs4S φ ζ)) (Φ p))))
      rw [hd5, hφp, csn_starφ_smul, csn_starφ_pullAlt hwp, csn_pullAlt_neg, smul_neg]
    have key : ∀ Z : E7, gaugeFun (M := E7) (fun q => c ^ 3 • chartReading Φ φ q)
        (fun y => opTφ (c ^ 3 • chartReading Φ φ y) (c ^ 3 • chartReading Φ ζ y)) p Z =
        gaugeFun φ (bcs4T φ ζ) (Φ p) (B Z) := by
      intro Z
      have hSZ : csnSc B hc Z = c • B Z := by
        simp [csnSc]
      have halg := csn_gauge_algebra (atPoint (k := 3) φ (Φ p)) hwp (csnSc B hc) B hc Z hSZ
        (codiff3 φ (bcs4T φ ζ) (Φ p))
        (atPoint (k := 4) (TauCeti.mextDeriv φ) (Φ p))
        (atPoint (k := 3) (bcs4T φ ζ) (Φ p))
      have eL : gaugeFun (M := E7) (fun q => c ^ 3 • chartReading Φ φ q)
          (fun y => opTφ (c ^ 3 • chartReading Φ φ y) (c ^ 3 • chartReading Φ ζ y)) p Z =
          inner2φ (pullAlt (csnSc B hc : E7 →L[ℝ] E7) (atPoint (k := 3) φ (Φ p)))
            ((pullAlt (csnSc B hc : E7 →L[ℝ] E7) (atPoint (k := 3) φ (Φ p))).curryLeft Z)
            (c⁻¹ • pullAlt (csnSc B hc : E7 →L[ℝ] E7) (codiff3 φ (bcs4T φ ζ) (Φ p))) +
          inner3φ (pullAlt (csnSc B hc : E7 →L[ℝ] E7) (atPoint (k := 3) φ (Φ p)))
            ((c⁻¹ • pullAlt (csnSc B hc : E7 →L[ℝ] E7)
              (atPoint (k := 4) (TauCeti.mextDeriv φ) (Φ p))).curryLeft Z)
            (pullAlt (csnSc B hc : E7 →L[ℝ] E7) (atPoint (k := 3) (bcs4T φ ζ) (Φ p))) := by
        show inner2φ (c ^ 3 • chartReading Φ φ p)
            ((c ^ 3 • chartReading Φ φ p).curryLeft Z)
            (codiff3 (M := E7) (fun q => c ^ 3 • chartReading Φ φ q)
              (fun y => opTφ (c ^ 3 • chartReading Φ φ y) (c ^ 3 • chartReading Φ ζ y)) p) +
          inner3φ (c ^ 3 • chartReading Φ φ p)
            ((atPoint (k := 4) (TauCeti.mextDeriv (M := E7) (fun y => c ^ 3 • chartReading Φ φ y)) p).curryLeft Z)
            (opTφ (c ^ 3 • chartReading Φ φ p) (c ^ 3 • chartReading Φ ζ p)) = _
        rw [hcodiff, hdφ, hηp, hφp]
      rw [eL]
      exact halg
    symm
    have hr : chartReading Φ (gaugeForm φ (bcs4T φ ζ)) p =
        pullAlt (B : E7 →L[ℝ] E7) (atPoint (k := 1) (gaugeForm φ (bcs4T φ ζ)) (Φ p)) :=
      be_reading Φ _ B hB
    rw [hr]
    have e : (dTComponents (M := E7) (fun q => c ^ 3 • chartReading Φ φ q)
        (fun q => c ^ 3 • chartReading Φ ζ q) p).2.2 =
        atPoint (k := 1) (gaugeForm (M := E7) (fun q => c ^ 3 • chartReading Φ φ q)
        (fun y => opTφ (c ^ 3 • chartReading Φ φ y) (c ^ 3 • chartReading Φ ζ y))) p := rfl
    rw [e]
    refine ContinuousAlternatingMap.ext (fun v => ?_)
    have h1 : (atPoint (k := 1) (gaugeForm φ (bcs4T φ ζ)) (Φ p) : Alt 1) (fun i => B (v i)) =
        gaugeFun φ (bcs4T φ ζ) (Φ p) (B (v 0)) :=
      csn_gaugeForm_apply φ (bcs4T φ ζ) (Φ p) (fun i => B (v i))
    have h2 : (atPoint (k := 1) (gaugeForm (M := E7) (fun q => c ^ 3 • chartReading Φ φ q)
        (fun y => opTφ (c ^ 3 • chartReading Φ φ y) (c ^ 3 • chartReading Φ ζ y))) p : Alt 1) v =
        gaugeFun (M := E7) (fun q => c ^ 3 • chartReading Φ φ q)
        (fun y => opTφ (c ^ 3 • chartReading Φ φ y) (c ^ 3 • chartReading Φ ζ y)) p (v 0) :=
      csn_gaugeForm_apply (M := E7) (fun q => c ^ 3 • chartReading Φ φ q)
        (fun y => opTφ (c ^ 3 • chartReading Φ φ y) (c ^ 3 • chartReading Φ ζ y)) p v
    have h3 : (pullAlt (B : E7 →L[ℝ] E7) (atPoint (k := 1) (gaugeForm φ (bcs4T φ ζ)) (Φ p)) : Alt 1) v =
        (atPoint (k := 1) (gaugeForm φ (bcs4T φ ζ)) (Φ p) : Alt 1) (fun i => B (v i)) := rfl
    exact (h2.trans ((key (v 0)).trans (h1.symm.trans h3.symm))).symm

end bcs4a

end Existence
end EinsteinSmallDiameter
