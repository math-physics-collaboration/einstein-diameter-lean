import EinsteinSmallDiameter.Existence.PackageSplit1AuxC7
import EinsteinSmallDiameter.Existence.PackageSplit1AuxC3
import EinsteinSmallDiameter.Existence.PackageSplit1AuxP

/-!
# Helpers of `PackageSplit1.lean`: `𝔻_φ : 𝔙 → W` is bounded

Chartwise: `gh_dirac_comp` (from `pcn_comp1`): `Φ^*𝔻(V,u) = 𝔻(φ̃)(dẼ)`, then `gh_chartE` and the `C^{0,α}` bound
of `ghDir ∘ φ̃` (`gh_h0_comp`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

section gen
variable {N : Type} [TopologicalSpace N] [ChartedSpace E7 N] [IsManifold 𝓘₇ ∞ N] [T2Space N]

/-- generic form: the chart reading of `𝔻(V,u)`. -/
theorem gh_dirac_comp (φ : TauCeti.RoughForm 𝓘₇ N ℝ 3) (hφ : TauCeti.IsSmoothForm 𝓘₇ ∞ φ)
    (hpos : ∀ q, IsPositive (atPoint (k := 3) φ q)) (V : (x : N) → TangentSpace 𝓘₇ x) (u : N → ℝ)
    (hv : TauCeti.IsSmoothForm 𝓘₇ 1 (flatφ φ V)) (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 u)
    {c : E7 → N} {Vs : Set E7} (hV : IsOpen Vs)
    (hc : ContMDiffOn 𝓘₇ 𝓘₇ ∞ c Vs) (hinv : ∀ p ∈ Vs, (mfderiv 𝓘₇ 𝓘₇ c p).IsInvertible) {s : ℝ}
    (hs : 0 < s) :
    ∀ p ∈ Vs, chartReading c (diracForm φ V u) p =
      pcnDirac (s ^ 3 • chartReading c φ p) (extDeriv (fun q : E7 =>
        pcnE1 (s ^ 3 • chartReading c φ q) (s • chartReading c (flatφ φ V) q) +
        (chartReading c (TauCeti.RoughForm.ofFunction 𝓘₇ u) q ![]) • (s ^ 3 • chartReading c φ q)) p) := by
  intro p hp
  have hf : TauCeti.IsSmoothForm 𝓘₇ 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u) :=
    TauCeti.isSmoothForm_ofFunction_iff.mpr hu
  have h := pcn_comp1 φ hφ hpos (flatφ φ V) (TauCeti.RoughForm.ofFunction 𝓘₇ u) hv hf hV hc hinv hs p hp
  have hd0 : extDeriv (fun q : E7 => pcnE1 (s ^ 3 • chartReading c φ q) (s • chartReading c (flatφ φ V) q) +
      (chartReading c (TauCeti.RoughForm.ofFunction 𝓘₇ u) q ![]) • (s ^ 3 • chartReading c φ q)) p =
      atPoint (k := 4) (TauCeti.mextDeriv (M := E7) (pcnEo (fun q => s ^ 3 • chartReading c φ q)
      (fun q => s • chartReading c (flatφ φ V) q) (chartReading c (TauCeti.RoughForm.ofFunction 𝓘₇ u)))) p :=
    (TauCeti.mextDeriv_eq_extDeriv _ p).symm
  rw [hd0]
  have hL := pcn_dhat_fst' (M := E7) (fun q => s ^ 3 • chartReading c φ q)
    (fun q => s • chartReading c (flatφ φ V) q) (chartReading c (TauCeti.RoughForm.ofFunction 𝓘₇ u)) p
  rw [hL] at h
  have hV' : (fun y => pcSharp (atPoint (k := 3) φ y) (atPoint (k := 1) (flatφ φ V) y)) = V := by
    funext y
    rw [flatφ_eq_pcFlat]
    exact gh_pcSharp_pcFlat _ _
  have hR : (dhatComp φ (flatφ φ V) (TauCeti.RoughForm.ofFunction 𝓘₇ u) (c p)).1 =
      atPoint (k := 1) (diracForm φ V u) (c p) := by
    show atPoint (k := 1) (diracForm φ (fun y => pcSharp (atPoint (k := 3) φ y)
      (atPoint (k := 1) (flatφ φ V) y)) (fun y => atPoint (k := 0) (TauCeti.RoughForm.ofFunction 𝓘₇ u) y ![])) (c p) = _
    rw [hV']
    rfl
  rw [hR] at h
  exact h.symm

end gen

/-- Scaled reading of `𝔻(V,u)`. -/
theorem gh_dirac_reading (G : G2Datum) {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas G c₀ C₀ α)
    (V : (x : G.M) → TangentSpace 𝓘₇ x) (u : G.M → ℝ)
    (hV : TauCeti.IsSmoothForm 𝓘₇ 1 (flatφ G.φ V)) (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 u) (x : G.M) :
    ∀ p ∈ ball (0 : E7) c₀, A.scaledReading (diracForm G.φ V u) x p =
      (G.ρ x)⁻¹ • pcnDirac (A.scaledReading G.φ x p) (extDeriv (fun q : E7 =>
        pcnE1 (A.scaledReading G.φ x q) (A.scaledReading (flatφ G.φ V) x q) +
        (chartReading (A.chart x) (TauCeti.RoughForm.ofFunction 𝓘₇ u) q ![]) • A.scaledReading G.φ x q) p) := by
  intro p hp
  have hs : 0 < (G.ρ x)⁻¹ := inv_pos.2 (G.ρ_pos x)
  have h := gh_dirac_comp G.φ G.smooth G.positive V u hV hu (c := A.chart x) isOpen_ball
    (A.smooth x).contMDiffOn (A.isInvertible x) hs p hp
  have e1 : ∀ q, A.scaledReading (flatφ G.φ V) x q = (G.ρ x)⁻¹ • chartReading (A.chart x) (flatφ G.φ V) q := by
    intro q; simp [ScaleAtlas.scaledReading]
  have e3 : ∀ q, A.scaledReading G.φ x q = (G.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) G.φ q := fun q => rfl
  simp only [e1, e3]
  rw [← h]
  show (G.ρ x)⁻¹ ^ 1 • chartReading (A.chart x) (diracForm G.φ V u) p = _
  rw [pow_one]

theorem gh_chartDir {c₀ C₀ : ℝ} {α : ℝ≥0} (hc₀0 : 0 < c₀) (hc₀ : c₀ ≤ 1) (hα1 : α ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) (v : E7 → Alt 1) (f : E7 → Alt 0),
      AdmissibleBg c₀ C₀ α bg → ContDiffOn ℝ 1 v (ball 0 c₀) → ContDiffOn ℝ 1 f (ball 0 c₀) →
      holderENormOn 0 α (ball 0 c₀) (fun p => pcnDirac (atPoint (k := 3) bg p) (extDeriv (fun q : E7 =>
          pcnE1 (atPoint (k := 3) bg q) (v q) + (f q ![]) • atPoint (k := 3) bg q) p)) ≤
        ENNReal.ofReal K * (holderENormOn 1 α (ball 0 c₀) v + holderENormOn 1 α (ball 0 c₀) f) := by
  obtain ⟨K1, hK10, hKe⟩ := gh_chartE (c₀ := c₀) (C₀ := C₀) (α := α) hc₀0 hc₀ hα1
  have hP : IsOpen {w : Alt 3 | IsPositive w} := isOpen_setOf_isPositive
  have hD1 : ContDiffOn ℝ 1 ghDir {w : Alt 3 | IsPositive w} := gh_contDiffOn_Dir.of_le (by simp)
  have hK := isCompact_admissible C₀
  obtain ⟨M0, M1, hM0, hM1, hcomp⟩ := gh_h0_comp (G := ghDir) hP hD1 hK (fun w hw => hw.1) hα1
  set c : ℝ := max C₀ 0 with hc
  have hc0 : 0 ≤ c := le_max_right _ _
  have hcc : max c 0 = c := max_eq_left hc0
  set Mg : ℝ := M0 + 2 * M1 * c with hMg
  have hMg0 : 0 ≤ Mg := by positivity
  refine ⟨Mg * K1, by positivity, ?_⟩
  intro bg v f hbg hv hf
  set g : E7 → Alt 3 := fun p => atPoint (k := 3) bg p with hg
  have hit := csnl_adm_iter hbg
  have hgd : DifferentiableOn ℝ g (ball 0 c₀) := hbg.smooth.differentiableOn (by simp)
  have hgK : ∀ x ∈ ball (0 : E7) c₀, g x ∈ {w : Alt 3 | IsPositive w ∧ ∀ v : E7,
      C₀⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2 ∧ ‖frame w v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2} :=
    fun x hx => ⟨hbg.pos x hx, hbg.metric x hx⟩
  have hgder : ∀ x ∈ ball (0 : E7) c₀, ‖fderiv ℝ g x‖ ≤ c := by
    intro x hx
    have := hit 1 (by simp) x hx
    rwa [norm_iteratedFDeriv_one] at this
  have hA := hcomp hc₀ g hgd hgK hgder
  rw [hcc] at hA
  have hE := hKe bg v f hbg hv hf
  have hcong : holderENormOn 0 α (ball (0 : E7) c₀) (fun p => pcnDirac (atPoint (k := 3) bg p)
      (extDeriv (fun q : E7 => pcnE1 (atPoint (k := 3) bg q) (v q) + (f q ![]) • atPoint (k := 3) bg q) p)) =
      holderENormOn 0 α (ball (0 : E7) c₀) (fun p => (ghDir (g p)) (extDeriv (fun q : E7 =>
        pcnE1 (atPoint (k := 3) bg q) (v q) + (f q ![]) • atPoint (k := 3) bg q) p)) := by
    refine gh_h0_congr α _ (fun p _ => ?_)
    rw [gh_Dir_eq, ghDirW_apply]
  rw [hcong]
  have hb := holderENormOn_zero_bilinear α (ball (0 : E7) c₀) (ContinuousLinearMap.id ℝ (Alt 4 →L[ℝ] Alt 1))
    (ghDir ∘ g) (fun p => extDeriv (fun q : E7 =>
        pcnE1 (atPoint (k := 3) bg q) (v q) + (f q ![]) • atPoint (k := 3) bg q) p)
  have hid := gh_enorm_id_le (Alt 4 →L[ℝ] Alt 1)
  refine hb.trans ?_
  rw [ENNReal.ofReal_mul hMg0]
  calc _ ≤ 1 * ENNReal.ofReal Mg * (ENNReal.ofReal K1 *
        (holderENormOn 1 α (ball (0 : E7) c₀) v + holderENormOn 1 α (ball (0 : E7) c₀) f)) :=
        mul_le_mul' (mul_le_mul' hid hA) hE
    _ = _ := by rw [one_mul, mul_assoc]

theorem gh_dirac_wnorm (H : L2Hyps D α δ) : ∃ CD : ℝ, 0 ≤ CD ∧ ∀ i,
    ∀ (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) (v : S.V),
      (H.G.atlas i).weightedNorm 0 δ 1 (diracForm (D i).φ (S.toVF v) (S.toFn v)) ≠ ⊤ ∧
      ((H.G.atlas i).weightedNorm 0 δ 1 (diracForm (D i).φ (S.toVF v) (S.toFn v))).toReal ≤
        CD * ‖v‖ := by
  obtain ⟨K, hK0, hKe⟩ := gh_chartDir (c₀ := H.G.c₀) (C₀ := H.G.C₀) (α := α) H.G.c₀_pos
    H.G.c₀_lt_one.le H.hα1.le
  refine ⟨K, hK0, fun i S v => ?_⟩
  have hV : TauCeti.IsSmoothForm 𝓘₇ 1 (flatφ (D i).φ (S.toVF v)) := (S.c1V v).1
  have hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 (S.toFn v) := (S.c1V v).2
  have hf : TauCeti.IsSmoothForm 𝓘₇ 1 (TauCeti.RoughForm.ofFunction 𝓘₇ (S.toFn v)) :=
    TauCeti.isSmoothForm_ofFunction_iff.mpr hu
  set N1 := (H.G.atlas i).weightedNorm 1 δ 0 (flatφ (D i).φ (S.toVF v)) with hN1
  set N2 := (H.G.atlas i).weightedNorm 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ (S.toFn v)) with hN2
  have key : ∀ x, ScaleAtlas.weight (D i) δ 1 x *
      holderENormOn 0 α (ball (0 : E7) H.G.c₀)
        ((H.G.atlas i).scaledReading (diracForm (D i).φ (S.toVF v) (S.toFn v)) x) ≤
        ENNReal.ofReal K * (N1 + N2) := by
    intro x
    have hρ := (D i).ρ_pos x
    set E : E7 → Alt 1 := fun p => pcnDirac ((H.G.atlas i).scaledReading (D i).φ x p) (extDeriv (fun q : E7 =>
      pcnE1 ((H.G.atlas i).scaledReading (D i).φ x q)
        ((H.G.atlas i).scaledReading (flatφ (D i).φ (S.toVF v)) x q) +
      (chartReading ((H.G.atlas i).chart x) (TauCeti.RoughForm.ofFunction 𝓘₇ (S.toFn v)) q ![]) •
        (H.G.atlas i).scaledReading (D i).φ x q) p) with hE
    have hcong : holderENormOn 0 α (ball (0 : E7) H.G.c₀)
        ((H.G.atlas i).scaledReading (diracForm (D i).φ (S.toVF v) (S.toFn v)) x) =
        holderENormOn 0 α (ball (0 : E7) H.G.c₀) (((D i).ρ x)⁻¹ • E) :=
      gh_h0_congr α _ (fun p hp => gh_dirac_reading (D i) (H.G.atlas i) (S.toVF v) (S.toFn v) hV hu x p hp)
    have hsm := holderENormOn_smul_of 0 α (ball (0 : E7) H.G.c₀) (((D i).ρ x)⁻¹) E
      (fun j hj y _ => iteratedFDeriv_zero_smul _ _ j hj y (mem_univ y))
    have hadm := scaledReading_phi_admissible (D i) (H.G.atlas i) x
    have hv1 : ContDiffOn ℝ 1 (fun p : E7 => (H.G.atlas i).scaledReading (flatφ (D i).φ (S.toVF v)) x p)
        (ball 0 H.G.c₀) :=
      ((H.G.atlas i).contDiff_scaledReading _ hV x).contDiffOn
    have hf0 : (H.G.atlas i).scaledReading (TauCeti.RoughForm.ofFunction 𝓘₇ (S.toFn v)) x =
        chartReading ((H.G.atlas i).chart x) (TauCeti.RoughForm.ofFunction 𝓘₇ (S.toFn v)) := by
      funext q
      simp [ScaleAtlas.scaledReading]
    have hf1 : ContDiffOn ℝ 1 (fun p : E7 => chartReading ((H.G.atlas i).chart x)
        (TauCeti.RoughForm.ofFunction 𝓘₇ (S.toFn v)) p) (ball 0 H.G.c₀) := by
      have := ((H.G.atlas i).contDiff_scaledReading _ hf x).contDiffOn (s := ball 0 H.G.c₀)
      rwa [hf0] at this
    have hEb := hKe ((H.G.atlas i).scaledReading (D i).φ x)
      (fun p => (H.G.atlas i).scaledReading (flatφ (D i).φ (S.toVF v)) x p)
      (fun p => chartReading ((H.G.atlas i).chart x) (TauCeti.RoughForm.ofFunction 𝓘₇ (S.toFn v)) p)
      hadm hv1 hf1
    have hw1' : ScaleAtlas.weight (D i) δ 0 x * holderENormOn 1 α (ball (0 : E7) H.G.c₀)
        ((H.G.atlas i).scaledReading (flatφ (D i).φ (S.toVF v)) x) ≤ N1 := by
      rw [hN1, ScaleAtlas.weightedNorm_eq]
      exact le_iSup (fun x => ScaleAtlas.weight (D i) δ 0 x *
        holderENormOn 1 α (ball (0 : E7) H.G.c₀)
          ((H.G.atlas i).scaledReading (flatφ (D i).φ (S.toVF v)) x)) x
    have hw2' : ScaleAtlas.weight (D i) δ 0 x * holderENormOn 1 α (ball (0 : E7) H.G.c₀)
        (chartReading ((H.G.atlas i).chart x) (TauCeti.RoughForm.ofFunction 𝓘₇ (S.toFn v))) ≤ N2 := by
      rw [hN2, ScaleAtlas.weightedNorm_eq, ← hf0]
      exact le_iSup (fun x => ScaleAtlas.weight (D i) δ 0 x *
        holderENormOn 1 α (ball (0 : E7) H.G.c₀)
          ((H.G.atlas i).scaledReading (TauCeti.RoughForm.ofFunction 𝓘₇ (S.toFn v)) x)) x
    have hLb : 0 < (D i).Lb := (D i).gs_pos.trans ((D i).gs_lt.trans (D i).LT_lt)
    have hw : 0 < (D i).w δ x := Real.rpow_pos_of_pos (div_pos hρ hLb) _
    have hw1 : ScaleAtlas.weight (D i) δ 1 x =
        ENNReal.ofReal ((D i).w δ x)⁻¹ * ENNReal.ofReal ((D i).ρ x) := by
      unfold ScaleAtlas.weight
      rw [Real.rpow_one, ENNReal.ofReal_mul (inv_nonneg.2 hw.le)]
    have hw0 : ScaleAtlas.weight (D i) δ 0 x = ENNReal.ofReal ((D i).w δ x)⁻¹ := by
      unfold ScaleAtlas.weight
      rw [Real.rpow_zero, mul_one]
    have hn : ‖((D i).ρ x)⁻¹‖ₑ = ENNReal.ofReal ((D i).ρ x)⁻¹ := by
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ)]
    rw [hcong, hsm, hw1, hn]
    calc ENNReal.ofReal ((D i).w δ x)⁻¹ * ENNReal.ofReal ((D i).ρ x) *
          (ENNReal.ofReal ((D i).ρ x)⁻¹ * holderENormOn 0 α (ball (0 : E7) H.G.c₀) E)
        = ENNReal.ofReal ((D i).w δ x)⁻¹ * holderENormOn 0 α (ball (0 : E7) H.G.c₀) E := by
          rw [mul_assoc, ← mul_assoc (ENNReal.ofReal ((D i).ρ x)), ← ENNReal.ofReal_mul hρ.le,
            mul_inv_cancel₀ hρ.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal ((D i).w δ x)⁻¹ * (ENNReal.ofReal K *
            (holderENormOn 1 α (ball (0 : E7) H.G.c₀)
              (fun p => (H.G.atlas i).scaledReading (flatφ (D i).φ (S.toVF v)) x p) +
             holderENormOn 1 α (ball (0 : E7) H.G.c₀)
              (fun p => chartReading ((H.G.atlas i).chart x) (TauCeti.RoughForm.ofFunction 𝓘₇ (S.toFn v)) p))) := by
          gcongr
          exact hEb
      _ = ENNReal.ofReal K * (ScaleAtlas.weight (D i) δ 0 x * holderENormOn 1 α (ball (0 : E7) H.G.c₀)
              ((H.G.atlas i).scaledReading (flatφ (D i).φ (S.toVF v)) x) +
            ScaleAtlas.weight (D i) δ 0 x * holderENormOn 1 α (ball (0 : E7) H.G.c₀)
              (chartReading ((H.G.atlas i).chart x) (TauCeti.RoughForm.ofFunction 𝓘₇ (S.toFn v)))) := by
          rw [hw0]; ring
      _ ≤ _ := by gcongr
  have hbound : (H.G.atlas i).weightedNorm 0 δ 1 (diracForm (D i).φ (S.toVF v) (S.toFn v)) ≤
      ENNReal.ofReal K * (N1 + N2) := by
    rw [ScaleAtlas.weightedNorm_eq]
    exact iSup_le key
  have hfin := S.finV v
  have hne := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := K)) (ENNReal.add_ne_top.2 hfin)
  refine ⟨ne_top_of_le_ne_top hne hbound, ?_⟩
  have h := ENNReal.toReal_mono hne hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK0] at h
  rw [S.normV v]
  exact h

end Existence
end EinsteinSmallDiameter
