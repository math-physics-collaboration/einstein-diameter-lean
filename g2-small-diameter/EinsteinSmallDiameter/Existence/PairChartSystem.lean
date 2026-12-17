import EinsteinSmallDiameter.Existence.PairChartFactor
import EinsteinSmallDiameter.Existence.ChartSystemAuxLin2
import EinsteinSmallDiameter.Existence.PairChartSystemAux1
import EinsteinSmallDiameter.Existence.RegularityStep

/-!
# Pair chart layer, part D: uniform chart systems, the local scaled estimate for pairs, regularity

Copies, for the 8 × 8 system of `𝔻̂`, of
the 3-form chain `model_linear_system` → `dt_chart_system'` → `localscaled_euclid` → `lem_localscaled`
and of `bcs5_linear_regularity`. The generic analytic lemmas are reused unchanged:
`dirac_interior_estimate_scaled` and `quasilinear_regularity` (both stated for all `N, R`),
`AdmissibleBg`, `scaledReading_phi_admissible`, `norm_reading_le_formNorm` (all degrees `k`),
`rho_compare`, `w_inv_le_two_mul`, `holderENormOn_zero_smul`.

Main statements: `pair_model_linear_system`, `pair_chart_system'`,
`localscaled_euclid_gen`, `lem_localscaled_pair`, `pair_linear_regularity`.
-/

open Metric Set
open scoped NNReal ENNReal Manifold ContDiff

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "V8" => EuclideanSpace ℝ (Fin 8)
local notation "V35" => EuclideanSpace ℝ (Fin 35)
local notation "R7" => EuclideanSpace ℝ (Fin 7)

/-- **Lemma (linear model system for pairs, uniform).** Copy of
`model_linear_system` (`ChartSystem.lean`; proof `cslin_model_linear_system`, `ChartSystemAuxLin2.lean`)
for `pair_symbol_system`, WITHOUT the `τ` term (the torsion of the background enters `𝔻̂` only through
`Dbg`, i.e. through `symB`): for an admissible background `bg` and `C¹` forms `v, f` on `B(0,c₀)`,
`∑ⱼ Aⱼ ∂ⱼU + B U = pcCoord (dhatComp bg v f)` with `U = pcCoord (v, f)`, `Aⱼ(p) = symA(bg p) j`,
`B(p) = symB(bg p, Dbg p)`, Dirac factor `K`, metric `g`, all bounds with one constant `Λ`.
Proof: as `cslin_model_linear_system` (`isCompact_admissible`, `csnl_adm_iter`, `csnl_adm_lip`,
`cslin_*` Lipschitz/Hölder bookkeeping); `Λ` may depend on `c₀`. -/
theorem pair_model_linear_system {c₀ C₀ : ℝ} {α : ℝ≥0} (hc₀ : 0 < c₀) (hα : 0 < α)
    (hα1 : α ≤ 1) :
    ∃ Λ : ℝ, 0 < Λ ∧ ‖(pcCoord : (Alt 1 × Alt 0) →L[ℝ] V8)‖ ≤ Λ ∧
      ∀ (bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) (v : TauCeti.RoughForm 𝓘₇ E7 ℝ 1)
        (f : TauCeti.RoughForm 𝓘₇ E7 ℝ 0), AdmissibleBg c₀ C₀ α bg →
      ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := 1) v p) (ball 0 c₀) →
      ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := 0) f p) (ball 0 c₀) →
      ∃ (Ah : Fin 7 → R7 → (V8 →L[ℝ] V8)) (Kh : Fin 7 → R7 → (V8 →L[ℝ] V8))
        (gh : R7 → Matrix (Fin 7) (Fin 7) ℝ) (Bh : R7 → (V8 →L[ℝ] V8)),
        (∀ j, ContDiffOn ℝ ∞ (Ah j) (ball 0 c₀)) ∧ (∀ i, ContDiffOn ℝ ∞ (Kh i) (ball 0 c₀)) ∧
        (∀ p ∈ ball (0 : R7) c₀, ∀ j, ‖Ah j p‖ ≤ Λ ∧ ‖Kh j p‖ ≤ Λ ∧
          ‖fderiv ℝ (Ah j) p‖ ≤ Λ ∧ ‖fderiv ℝ (Kh j) p‖ ≤ Λ ∧ ‖Bh p‖ ≤ Λ) ∧
        (∀ j, HolderOnWith Λ.toNNReal α (fderiv ℝ (Ah j)) (ball 0 c₀)) ∧
        (∀ j, HolderOnWith Λ.toNNReal α (fderiv ℝ (Kh j)) (ball 0 c₀)) ∧
        HolderOnWith Λ.toNNReal α Bh (ball 0 c₀) ∧
        (∀ p ∈ ball (0 : R7) c₀, ∀ i j, (Kh i p).comp (Ah j p) + (Kh j p).comp (Ah i p) =
          (2 * gh p i j) • ContinuousLinearMap.id ℝ _) ∧
        (∀ p ∈ ball (0 : R7) c₀, ∀ i j, gh p i j = gh p j i) ∧
        (∀ p ∈ ball (0 : R7) c₀, ∀ ξ : Fin 7 → ℝ,
          Λ⁻¹ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, gh p i j * ξ i * ξ j ∧
            ∑ i, ∑ j, gh p i j * ξ i * ξ j ≤ Λ * ∑ i, ξ i ^ 2) ∧
        ∀ p ∈ ball (0 : R7) c₀,
          ∑ j, Ah j p (pd (fun q : R7 => pcCoord (atPoint (k := 1) v (show E7 from q),
              atPoint (k := 0) f (show E7 from q))) j p) +
            Bh p (pcCoord (atPoint (k := 1) v (show E7 from p), atPoint (k := 0) f (show E7 from p))) =
            pcCoord (dhatComp bg v f (show E7 from p)) := by
  obtain ⟨symA, symK, symG, symB, hAs, hKs, hGs, hBs, hfac, hsym, hbd, hid⟩ := pair_symbol_system
  obtain ⟨Λ₁, hΛ₁, hb⟩ := hbd C₀
  obtain ⟨ΛA, hΛA0, hA⟩ := cslin_family cf₀ hc₀ (C₀ := C₀) hα1 (fun j w => symA w j) hAs
  obtain ⟨ΛK, hΛK0, hK⟩ := cslin_family cf₀ hc₀ (C₀ := C₀) hα1 (fun j w => symK w j) hKs
  have hK1 := isCompact_admissible C₀
  have hsub : {w : Alt 3 | IsPositive w ∧ ∀ v : E7,
      C₀⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2 ∧ ‖frame w v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2} ⊆ {w | IsPositive w} :=
    fun w hw => hw.1
  set c : ℝ := max C₀ 0 with hc
  have hc0 : 0 ≤ c := le_max_right _ _
  haveI : FiniteDimensional ℝ (Alt 3) := cf₀.symm.toLinearEquiv.finiteDimensional
  haveI : ProperSpace (E7 →L[ℝ] Alt 3) := FiniteDimensional.proper ℝ (E7 →L[ℝ] Alt 3)
  set K2 : Set (Alt 3 × (E7 →L[ℝ] Alt 3)) := {w : Alt 3 | IsPositive w ∧ ∀ v : E7,
      C₀⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2 ∧ ‖frame w v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2} ×ˢ
      {L : E7 →L[ℝ] Alt 3 | ‖L‖ ≤ c} with hK2def
  have hKB : IsCompact {L : E7 →L[ℝ] Alt 3 | ‖L‖ ≤ c} := by
    have h : IsCompact (closedBall (0 : E7 →L[ℝ] Alt 3) c) := isCompact_closedBall _ _
    convert h using 1
    ext L
    have e : dist L (0 : E7 →L[ℝ] Alt 3) = ‖L‖ := dist_zero_right L
    simp only [Set.mem_setOf_eq, Metric.mem_closedBall, e]
  have hK2 : IsCompact K2 := hK1.prod hKB
  have hP2 : IsOpen ({w : Alt 3 | IsPositive w} ×ˢ (univ : Set (E7 →L[ℝ] Alt 3))) :=
    isOpen_setOf_isPositive.prod isOpen_univ
  have hK2P : K2 ⊆ {w : Alt 3 | IsPositive w} ×ˢ (univ : Set (E7 →L[ℝ] Alt 3)) :=
    fun q hq => ⟨hq.1.1, mem_univ _⟩
  obtain ⟨Ms, Lcs, hMs0, hLcs0, hBc⟩ := cslin_comp1 hP2
    (hBs.of_le (by norm_num) : ContDiffOn ℝ 1 (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) => symB q.1 q.2) _) hK2 hK2P
  set k1 : ℝ := ‖(cf₀.symm : V35 →L[ℝ] Alt 3)‖ with hk1
  set kf : ℝ := ‖(cf₀ : Alt 3 →L[ℝ] V35)‖ with hkf
  set cc : ℝ := max c (k1 * (kf * c)) with hcc
  have hcc0 : 0 ≤ cc := hc0.trans (le_max_left _ _)
  set D : ℝ := max 1 (2 * c₀) with hD
  have hD0 : 0 ≤ D := (zero_le_one).trans (le_max_left _ _)
  set ΛB : ℝ := Ms + (Lcs * cc) * D with hΛB
  have hΛB0 : 0 ≤ ΛB := by positivity
  have hpc := norm_nonneg ((pcCoord : (Alt 1 × Alt 0) →L[ℝ] V8))
  set Λ : ℝ := 1 + Λ₁ + ‖(pcCoord : (Alt 1 × Alt 0) →L[ℝ] V8)‖ + ΛA + ΛK + ΛB with hΛ
  have hΛpos : 0 < Λ := by positivity
  have hΛ1 : Λ₁ ≤ Λ := by linarith
  have hΛA : ΛA ≤ Λ := by linarith
  have hΛK : ΛK ≤ Λ := by linarith
  have hΛB : ΛB ≤ Λ := by linarith
  refine ⟨Λ, hΛpos, by linarith, ?_⟩
  intro bg v f hadm hv hf
  obtain ⟨hB, hL0, hL1⟩ := csnl_adm_lip cf₀ hadm
  have hLipbg : ∀ x ∈ ball (0 : E7) c₀, ∀ y ∈ ball (0 : E7) c₀,
      ‖atPoint (k := 3) bg x - atPoint (k := 3) bg y‖ ≤ cc * ‖x - y‖ := fun x hx y hy =>
    (hL0 x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hLipD : ∀ x ∈ ball (0 : E7) c₀, ∀ y ∈ ball (0 : E7) c₀,
      ‖fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) x - fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) y‖ ≤
        cc * ‖x - y‖ := fun x hx y hy =>
    (hL1 x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hf2K : ∀ p ∈ ball (0 : E7) c₀, (atPoint (k := 3) bg p,
      fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) p) ∈ K2 := fun p hp =>
    ⟨⟨hadm.pos p hp, hadm.metric p hp⟩, (hB p hp).2⟩
  have hf2L : ∀ x ∈ ball (0 : E7) c₀, ∀ y ∈ ball (0 : E7) c₀,
      ‖(atPoint (k := 3) bg x, fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) x) -
        (atPoint (k := 3) bg y, fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) y)‖ ≤ cc * ‖x - y‖ := by
    intro x hx y hy
    rw [Prod.norm_def]
    exact max_le (hLipbg x hx y hy) (hLipD x hx y hy)
  obtain ⟨hMs, hLs⟩ := hBc c₀ cc
    (fun q : E7 => (atPoint (k := 3) bg q, fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) q)) hcc0 hf2K hf2L
  refine ⟨fun j p => symA (atPoint (k := 3) bg (show E7 from p)) j,
    fun j p => symK (atPoint (k := 3) bg (show E7 from p)) j,
    fun p => symG (atPoint (k := 3) bg (show E7 from p)),
    fun p => symB (atPoint (k := 3) bg (show E7 from p))
      (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) (show E7 from p)), ?_⟩
  refine ⟨fun j => (hAs j).comp hadm.smooth (fun p hp => hadm.pos p hp),
    fun j => (hKs j).comp hadm.smooth (fun p hp => hadm.pos p hp), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp j
    have hp' : p ∈ ball (0 : E7) c₀ := hp
    have a1 := (hA bg hadm j).1 p hp'
    have k1' := (hK bg hadm j).1 p hp'
    refine ⟨a1.1.trans hΛA, k1'.1.trans hΛK, a1.2.trans hΛA, k1'.2.trans hΛK, ?_⟩
    have e1 := hMs p hp'
    have : 0 ≤ (Lcs * cc) * D := by positivity
    linarith
  · intro j
    exact cslin_holder_mono ((hA bg hadm j).2) (Real.toNNReal_le_toNNReal hΛA)
  · intro j
    exact cslin_holder_mono ((hK bg hadm j).2) (Real.toNNReal_le_toNNReal hΛK)
  · refine cslin_lip_holder_le hα1 hc₀ (Lp := Lcs * cc) (by positivity) ?_ ?_
    · linarith
    · intro x hx y hy
      exact hLs x hx y hy
  · intro p hp i j
    exact hfac _ (hadm.pos p hp) i j
  · intro p hp i j
    exact hsym _ (hadm.pos p hp) i j
  · intro p hp ξ
    obtain ⟨h1, h2⟩ := (hb _ (hadm.pos p hp) (hadm.metric p hp)).2 ξ
    have hs0 : 0 ≤ ∑ i, ξ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    refine ⟨le_trans ?_ h1, h2.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (inv_anti₀ hΛ₁ hΛ1) hs0
    · exact mul_le_mul_of_nonneg_right hΛ1 hs0
  · intro p hp
    let q : E7 := p
    have hq : q ∈ ball (0 : E7) c₀ := hp
    exact (hid (ball 0 c₀) bg v f isOpen_ball (hadm.smooth.of_le (by simp)) hadm.pos hv hf q hq).symm


/-- **Lemma (chart expression of `𝔻̂`, uniform in `δ`).** Copy of
`dt_chart_system'` (`LocalScaledParts.lean`, proof included there): in the chart `Φ_x`, the coordinates
`U = pcCoord(ρ(x)⁻¹Φ_x^*V♭, Φ_x^*u)` satisfy `∑ⱼ Aⱼ∂ⱼU + BU = F` on `B(0,c₀)` with all coefficient bounds
`≤ Λ`, where `F = pcCoord(Φ_x^*𝔻(V,u), ρ(x)Φ_x^*d*V♭)` and
`w(x)⁻¹ ‖F‖_{C^{0,α}(B_{c₀})} ≤ Λ (‖𝔻(V,u)‖_{C^{0,α}_{δ;1}} + ‖d*V♭‖_{C^{0,α}_{δ;1}})`.
Proof: `pair_model_linear_system` applied to `bg = ρ⁻³Φ^*φ` (`scaledReading_phi_admissible`),
`v = ρ⁻¹Φ^*V♭`, `f = Φ^*u` (`chartReading_contDiff`); `chartReading_dhat_natural` identifies the
right side with `F`; weighted bookkeeping as in `dt_chart_system'` (`holderENormOn_zero_smul`; the
factors are `ρ·ρ⁻¹ = 1` for the 1-form `𝔻` and `ρ·ρ⁰` for the function `d*V♭`; for the pair use the
product norm bound `‖(a,b)‖ ≤ ‖a‖ + ‖b‖` as in `holderENormOn_zero_clm_triple`). No `|τ₀|L_b ≤ 1`
hypothesis is needed (no `τ₀` term). -/
theorem pair_chart_system' {c₀ C₀ : ℝ} {α : ℝ≥0} (hc₀ : 0 < c₀) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ (D : G2Datum) (A : ScaleAtlas D c₀ C₀ α)
      (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ),
      TauCeti.IsSmoothForm 𝓘₇ 1 (flatφ D.φ V) → ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 u →
      ∀ x : D.M, ∀ δ : ℝ,
      ∃ (Ah : Fin 7 → R7 → (V8 →L[ℝ] V8)) (Kh : Fin 7 → R7 → (V8 →L[ℝ] V8))
        (gh : R7 → Matrix (Fin 7) (Fin 7) ℝ) (Bh : R7 → (V8 →L[ℝ] V8)) (F : R7 → V8),
        let U : R7 → V8 := fun q =>
          pcCoord ((D.ρ x)⁻¹ • chartReading (A.chart x) (flatφ D.φ V) (show E7 from q),
            chartReading (A.chart x) (TauCeti.RoughForm.ofFunction 𝓘₇ u) (show E7 from q))
        (∀ j, ContDiffOn ℝ 1 (Ah j) (ball 0 c₀)) ∧ (∀ i, ContDiffOn ℝ 1 (Kh i) (ball 0 c₀)) ∧
        (∀ p ∈ ball (0 : R7) c₀, ∀ j, ‖Ah j p‖ ≤ Λ ∧ ‖Kh j p‖ ≤ Λ ∧
          ‖fderiv ℝ (Ah j) p‖ ≤ Λ ∧ ‖fderiv ℝ (Kh j) p‖ ≤ Λ ∧ ‖Bh p‖ ≤ Λ) ∧
        (∀ j, HolderOnWith Λ.toNNReal α (fderiv ℝ (Ah j)) (ball 0 c₀)) ∧
        (∀ j, HolderOnWith Λ.toNNReal α (fderiv ℝ (Kh j)) (ball 0 c₀)) ∧
        HolderOnWith Λ.toNNReal α Bh (ball 0 c₀) ∧
        (∀ p ∈ ball (0 : R7) c₀, ∀ i j, (Kh i p).comp (Ah j p) + (Kh j p).comp (Ah i p) =
          (2 * gh p i j) • ContinuousLinearMap.id ℝ _) ∧
        (∀ p ∈ ball (0 : R7) c₀, ∀ i j, gh p i j = gh p j i) ∧
        (∀ p ∈ ball (0 : R7) c₀, ∀ ξ : Fin 7 → ℝ,
          Λ⁻¹ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, gh p i j * ξ i * ξ j ∧
            ∑ i, ∑ j, gh p i j * ξ i * ξ j ≤ Λ * ∑ i, ξ i ^ 2) ∧
        (∀ p ∈ ball (0 : R7) c₀, ∑ j, Ah j p (pd U j p) + Bh p (U p) = F p) ∧
        ENNReal.ofReal ((D.w δ x)⁻¹) * holderENormOn 0 α (ball 0 c₀) (fun q => F (show R7 from q)) ≤
          ENNReal.ofReal Λ * (A.weightedNorm 0 δ 1 (diracForm D.φ V u) +
            A.weightedNorm 0 δ 1 (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ V)))) := by
  obtain ⟨Λ, hΛ, hpc, H⟩ := pair_model_linear_system (C₀ := C₀) hc₀ hα hα1
  refine ⟨Λ, hΛ, ?_⟩
  intro D A V u hV hu x δ
  have hρ : 0 < D.ρ x :=
    lt_min (lt_max_of_lt_right D.gs_pos) (D.gs_pos.trans (D.gs_lt.trans D.LT_lt))
  have hu1 : TauCeti.IsSmoothForm 𝓘₇ 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u) :=
    TauCeti.isSmoothForm_ofFunction_iff.2 hu
  have hC1v : ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := 1)
      (fun q => (D.ρ x)⁻¹ • chartReading (A.chart x) (flatφ D.φ V) q) p) (ball 0 c₀) :=
    ((chartReading_contDiff D A (flatφ D.φ V) hV x).const_smul ((D.ρ x)⁻¹)).contDiffOn
  have hC1f : ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := 0)
      (chartReading (A.chart x) (TauCeti.RoughForm.ofFunction 𝓘₇ u)) p) (ball 0 c₀) :=
    (chartReading_contDiff D A _ hu1 x).contDiffOn
  obtain ⟨Ah, Kh, gh, Bh, hAs, hKs, hbd, hHA, hHK, hHB, hfac, hsym, hell, heq⟩ :=
    H (fun q => (D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) D.φ q)
      (fun q => (D.ρ x)⁻¹ • chartReading (A.chart x) (flatφ D.φ V) q)
      (chartReading (A.chart x) (TauCeti.RoughForm.ofFunction 𝓘₇ u))
      (scaledReading_phi_admissible D A x) hC1v hC1f
  set R1 : E7 → Alt 1 := fun p => chartReading (A.chart x) (diracForm D.φ V u) p with hR1
  set R2 : E7 → Alt 0 := fun p => D.ρ x • chartReading (A.chart x)
    (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ V))) p with hR2
  refine ⟨Ah, Kh, gh, Bh, fun p => pcCoord (R1 (show E7 from p), R2 (show E7 from p)),
    fun j => (hAs j).of_le (by simp), fun i => (hKs i).of_le (by simp), hbd, hHA, hHK, hHB,
    hfac, hsym, hell, fun p hp => ?_, ?_⟩
  · refine (heq p hp).trans ?_
    exact congrArg pcCoord (chartReading_dhat_natural D A V u hV hu x p hp).symm
  · have hw : 0 < D.w δ x := Real.rpow_pos_of_pos (div_pos hρ (D.gs_pos.trans
      (D.gs_lt.trans D.LT_lt))) _
    have key : ∀ {k : ℕ} (u : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (R : E7 → Alt k),
        (∀ p, R p = D.ρ x • ((D.ρ x)⁻¹ ^ k • chartReading (A.chart x) u p)) →
        ENNReal.ofReal ((D.w δ x)⁻¹) * holderENormOn 0 α (ball 0 c₀) R ≤
          A.weightedNorm 0 δ 1 u := by
      intro k u R hR
      have h1 : R = fun p => D.ρ x • ((D.ρ x)⁻¹ ^ k • chartReading (A.chart x) u p) := funext hR
      rw [h1, holderENormOn_zero_smul]
      refine le_trans (le_of_eq ?_) (le_iSup (fun x' => ENNReal.ofReal ((D.w δ x')⁻¹ *
        D.ρ x' ^ (1 : ℝ)) * holderENormOn 0 α (ball 0 c₀)
          (fun p => (D.ρ x')⁻¹ ^ k • chartReading (A.chart x') u p)) x)
      rw [Real.rpow_one, ENNReal.ofReal_mul (inv_nonneg.2 hw.le), Real.enorm_of_nonneg hρ.le,
        mul_assoc]
    have e1 : ∀ p, R1 p = D.ρ x • ((D.ρ x)⁻¹ ^ 1 • chartReading (A.chart x) (diracForm D.φ V u) p) := by
      intro p; simp only [hR1, smul_smul, pow_one, mul_inv_cancel₀ hρ.ne', one_smul]
    have e2 : ∀ p, R2 p = D.ρ x • ((D.ρ x)⁻¹ ^ 0 • chartReading (A.chart x)
        (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ V))) p) := by
      intro p; simp only [hR2, pow_zero, one_smul]
    have hF := pd_holder_clm_pair (pcCoord : (Alt 1 × Alt 0) →L[ℝ] V8) α (ball 0 c₀) R1 R2
    have hcgΛ : ‖(pcCoord : (Alt 1 × Alt 0) →L[ℝ] V8)‖ₑ ≤ ENNReal.ofReal Λ := by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hpc
    calc ENNReal.ofReal ((D.w δ x)⁻¹) *
          holderENormOn 0 α (ball 0 c₀) (fun p => pcCoord (R1 p, R2 p))
        ≤ ENNReal.ofReal ((D.w δ x)⁻¹) * (ENNReal.ofReal Λ * (holderENormOn 0 α (ball 0 c₀) R1 +
            holderENormOn 0 α (ball 0 c₀) R2)) := by
          gcongr; exact hF.trans (by gcongr)
      _ = ENNReal.ofReal Λ * (ENNReal.ofReal ((D.w δ x)⁻¹) * holderENormOn 0 α (ball 0 c₀) R1 +
            ENNReal.ofReal ((D.w δ x)⁻¹) * holderENormOn 0 α (ball 0 c₀) R2) := by ring
      _ ≤ _ := by
          gcongr
          · exact key _ R1 e1
          · exact key _ R2 e2


section Gen

variable {N R : ℕ}

local notation "VN" => EuclideanSpace ℝ (Fin N)
local notation "WR" => EuclideanSpace ℝ (Fin R)

/-- **Lemma (`localscaled_euclid` for all sizes).** Verbatim the statement of
`localscaled_euclid` (`LocalScaledAux.lean`) with `ℝ³⁵, ℝ⁶³` replaced by `ℝᴺ, ℝᴿ`. Proof: copy the
proof of `localscaled_euclid`, replacing `(N := 35) (R := 63)` by `(N := N) (R := R)`
(`dirac_interior_estimate_scaled` is stated for all `N, R`). -/
theorem localscaled_euclid_gen {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {c₀ Λ : ℝ} (hc₀ : 0 < c₀)
    (hc₁ : c₀ < 1) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {A : Fin 7 → R7 → (VN →L[ℝ] WR)} {K : Fin 7 → R7 → (WR →L[ℝ] VN)}
      {g : R7 → Matrix (Fin 7) (Fin 7) ℝ} {B : R7 → (VN →L[ℝ] WR)} {u : R7 → VN} {F : R7 → WR}
      {Mu Mf : ℝ} {Kf : ℝ≥0},
      (∀ j, ContDiffOn ℝ 1 (A j) (ball 0 c₀)) → (∀ i, ContDiffOn ℝ 1 (K i) (ball 0 c₀)) →
      ContDiffOn ℝ 1 u (ball 0 c₀) →
      (∀ p ∈ ball (0 : R7) c₀, ∀ j, ‖A j p‖ ≤ Λ ∧ ‖K j p‖ ≤ Λ ∧
        ‖fderiv ℝ (A j) p‖ ≤ Λ ∧ ‖fderiv ℝ (K j) p‖ ≤ Λ ∧ ‖B p‖ ≤ Λ) →
      (∀ j, HolderOnWith Λ.toNNReal α (fderiv ℝ (A j)) (ball 0 c₀)) →
      (∀ j, HolderOnWith Λ.toNNReal α (fderiv ℝ (K j)) (ball 0 c₀)) →
      HolderOnWith Λ.toNNReal α B (ball 0 c₀) →
      (∀ p ∈ ball (0 : R7) c₀, ∀ i j, (K i p).comp (A j p) + (K j p).comp (A i p) =
        (2 * g p i j) • ContinuousLinearMap.id ℝ _) →
      (∀ p ∈ ball (0 : R7) c₀, ∀ i j, g p i j = g p j i) →
      (∀ p ∈ ball (0 : R7) c₀, ∀ ξ : Fin 7 → ℝ, Λ⁻¹ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, g p i j * ξ i * ξ j ∧
        ∑ i, ∑ j, g p i j * ξ i * ξ j ≤ Λ * ∑ i, ξ i ^ 2) →
      (∀ p ∈ ball (0 : R7) c₀, ∑ j, A j p (pd u j p) + B p (u p) = F p) →
      (∀ p ∈ ball (0 : R7) c₀, ‖u p‖ ≤ Mu) → (∀ p ∈ ball (0 : R7) c₀, ‖F p‖ ≤ Mf) →
      HolderOnWith Kf α F (ball 0 c₀) →
      (∀ p ∈ ball (0 : R7) (c₀ / 2), ‖fderiv ℝ u p‖ ≤ C * (Mu + Mf + Kf)) ∧
        HolderOnWith (C * (Mu + Mf + Kf)).toNNReal α (fderiv ℝ u) (ball 0 (c₀ / 2)) := by
  obtain ⟨C₁, hC₁, hC⟩ := dirac_interior_estimate_scaled (N := N) (R := R) hα hα1
    (lam := Λ⁻¹) (Lam := Λ) (inv_pos.2 hΛ)
  set r : ℝ := c₀ / 4 with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by rw [hr]; linarith
  have hrα0 : 0 < r ^ (α : ℝ) := Real.rpow_pos_of_pos hr0 _
  have hrα1 : r ^ (α : ℝ) ≤ 1 := Real.rpow_le_one hr0.le hr1 (by positivity)
  have hr1α : r ^ (1 + (α : ℝ)) = r * r ^ (α : ℝ) := by rw [Real.rpow_add hr0, Real.rpow_one]
  have hr1α_le : r ^ (1 + (α : ℝ)) ≤ 1 := Real.rpow_le_one hr0.le hr1 (by positivity)
  have hr1α0 : 0 < r ^ (1 + (α : ℝ)) := Real.rpow_pos_of_pos hr0 _
  have hΛL : Λ ≤ Λ / r ^ (1 + (α : ℝ)) := by
    rw [le_div_iff₀ hr1α0]; nlinarith
  have hLL : Λ.toNNReal ≤ (Λ / r ^ (1 + (α : ℝ))).toNNReal := Real.toNNReal_le_toNNReal hΛL
  refine ⟨C₁ * (1 / r) + C₁ * r ^ (-(1 + (α : ℝ))) + 2 * (C₁ * (1 / r)) * (r / 2) ^ (-(α : ℝ)), by positivity, ?_⟩
  intro A K g B u F Mu Mf Kf hA hK hu hb hAh hKh hBh hcl hsym hell heq hMu hMf hFh
  have hx0 : (0 : R7) ∈ ball (0 : R7) c₀ := mem_ball_self hc₀
  have hMu0 : 0 ≤ Mu := le_trans (norm_nonneg _) (hMu 0 hx0)
  have hMf0 : 0 ≤ Mf := le_trans (norm_nonneg _) (hMf 0 hx0)
  set S : ℝ := Mu + Mf + Kf with hS
  have hS0 : 0 ≤ S := by positivity
  -- local estimate at each centre
  have loc : ∀ p ∈ ball (0 : R7) (c₀ / 2),
      (∀ x ∈ ball p (r / 2), ‖fderiv ℝ u x‖ ≤ C₁ * (Mu / r + Mf + Kf * r ^ (α : ℝ))) ∧
      HolderOnWith (C₁ * (Mu * r ^ (-(1 + (α : ℝ))) + Mf * r ^ (-(α : ℝ)) + Kf)).toNNReal α
        (fderiv ℝ u) (ball p (r / 2)) := by
    intro p hp
    have hsub : ∀ s, s ≤ c₀ / 2 → ball p s ⊆ ball (0 : R7) c₀ := by
      intro s hs y hy
      rw [mem_ball_zero_iff] at hp ⊢
      rw [mem_ball, dist_eq_norm] at hy
      calc ‖y‖ = ‖(y - p) + p‖ := by simp
        _ ≤ ‖y - p‖ + ‖p‖ := norm_add_le _ _
        _ < s + c₀ / 2 := add_lt_add_of_lt_of_lt hy hp
        _ ≤ c₀ := by linarith
    have hsr : ball p r ⊆ ball (0 : R7) c₀ := hsub r (by rw [hr]; linarith)
    have hρ : ball p (c₀ / 3) ⊆ ball (0 : R7) c₀ := hsub _ (by linarith)
    exact hC hr0 hr1 (show r < c₀ / 3 by rw [hr]; linarith) (hu.mono hρ)
      (fun j => (hA j).mono hsr) (fun j => (hK j).mono hsr)
      (fun x hx j => by
        obtain ⟨h1, h2, h3, h4, -⟩ := hb x (hsr hx) j
        exact ⟨h1, h2, by nlinarith [norm_nonneg (fderiv ℝ (A j) x)],
          by nlinarith [norm_nonneg (fderiv ℝ (K j) x)]⟩)
      (fun j => holderOnWith_mono_const ((hAh j).mono hsr) hLL)
      (fun j => holderOnWith_mono_const ((hKh j).mono hsr) hLL)
      (fun x hx i j => hcl x (hsr hx) i j) (fun x hx i j => hsym x (hsr hx) i j)
      (fun x hx ξ => hell x (hsr hx) ξ)
      (fun x hx => by
        have := (hb x (hsr hx) 0).2.2.2.2
        nlinarith [norm_nonneg (B x)])
      (holderOnWith_mono_const (hBh.mono hsr) hLL)
      (fun x hx => heq x (hsr hx)) (fun x hx => hMu x (hsr hx)) (fun x hx => hMf x (hsr hx))
      (hFh.mono hsr)
  have hrneg : 1 ≤ r ^ (-(α : ℝ)) := by
    rw [Real.rpow_neg hr0.le]; exact one_le_inv_iff₀.2 ⟨hrα0, hrα1⟩
  have hrneg1 : r ^ (-(α : ℝ)) ≤ r ^ (-(1 + (α : ℝ))) := by
    rw [Real.rpow_neg hr0.le, Real.rpow_neg hr0.le]
    exact inv_anti₀ hr1α0 (by rw [hr1α]; nlinarith)
  have hrneg2 : 1 ≤ r ^ (-(1 + (α : ℝ))) := hrneg.trans hrneg1
  have hr2α : 0 < (r / 2) ^ (α : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  set Ca := C₁ * (1 / r) with hCa
  set Cb := C₁ * r ^ (-(1 + (α : ℝ))) with hCb
  set Cc := 2 * Ca * (r / 2) ^ (-(α : ℝ)) with hCc
  have hCa0 : 0 ≤ Ca := by positivity
  have hCb0 : 0 ≤ Cb := by positivity
  have hCc0 : 0 ≤ Cc := by positivity
  have hsup : ∀ p ∈ ball (0 : R7) (c₀ / 2), ‖fderiv ℝ u p‖ ≤ Ca * S := by
    intro p hp
    have h := (loc p hp).1 p (mem_ball_self (by positivity))
    refine h.trans ?_
    have e : Ca * S = C₁ * (Mu / r + Mf / r + Kf / r) := by rw [hCa, hS]; field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hC₁
    have h1 : Mf ≤ Mf / r := by rw [le_div_iff₀ hr0]; nlinarith
    have h2 : (Kf : ℝ) * r ^ (α : ℝ) ≤ Kf / r := by
      rw [le_div_iff₀ hr0]
      have : (Kf : ℝ) * r ^ (α : ℝ) * r ≤ Kf * 1 * 1 := by
        gcongr
      linarith
    linarith
  have hH : ∀ p ∈ ball (0 : R7) (c₀ / 2),
      C₁ * (Mu * r ^ (-(1 + (α : ℝ))) + Mf * r ^ (-(α : ℝ)) + Kf) ≤ Cb * S := by
    intro p _
    rw [hCb, hS, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₁
    have : (Kf : ℝ) ≤ Kf * r ^ (-(1 + (α : ℝ))) := le_mul_of_one_le_right (by positivity) hrneg2
    have h3 : Mf * r ^ (-(α : ℝ)) ≤ Mf * r ^ (-(1 + (α : ℝ))) := by gcongr
    nlinarith
  have hCS : 0 ≤ (Ca + Cb + Cc) * S := by positivity
  refine ⟨fun p hp => ?_, ?_⟩
  · refine (hsup p hp).trans ?_
    nlinarith [mul_nonneg hCb0 hS0, mul_nonneg hCc0 hS0]
  · rw [show Ca + Cb + Cc = C₁ * (1 / r) + C₁ * r ^ (-(1 + (α : ℝ))) + 2 * (C₁ * (1 / r)) * (r / 2) ^ (-(α : ℝ)) from rfl] at *
    refine holderOnWith_of_dist_le' fun p hp q hq => ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    have hdp : 0 ≤ dist p q ^ (α : ℝ) := by positivity
    by_cases hd : dist p q < r / 2
    · have h := dist_le_of_holderOnWith' (loc p hp).2 (mem_ball_self (by positivity)) (show q ∈ ball p (r / 2) by rwa [mem_ball, dist_comm])
      rw [Real.coe_toNNReal _ (by positivity)] at h
      refine h.trans ?_
      have := hH p hp
      have h5 : Cb * S * dist p q ^ (α : ℝ) ≤ (Ca + Cb + Cc) * S * dist p q ^ (α : ℝ) := by
        have h6 : 0 ≤ (Ca + Cc) * S * dist p q ^ (α : ℝ) := by positivity
        have e : (Ca + Cb + Cc) * S * dist p q ^ (α : ℝ) =
            Cb * S * dist p q ^ (α : ℝ) + (Ca + Cc) * S * dist p q ^ (α : ℝ) := by ring
        rw [e]; linarith
      calc _ ≤ Cb * S * dist p q ^ (α : ℝ) := by gcongr
        _ ≤ _ := h5
    · push_neg at hd
      have h1 : dist (fderiv ℝ u p) (fderiv ℝ u q) ≤ 2 * (Ca * S) := by
        refine (dist_le_norm_add_norm _ _).trans ?_
        linarith [hsup p hp, hsup q hq]
      have h2 : (r / 2) ^ (α : ℝ) ≤ dist p q ^ (α : ℝ) :=
        Real.rpow_le_rpow (by positivity) hd (by positivity)
      have h3 : 1 ≤ (r / 2) ^ (-(α : ℝ)) * dist p q ^ (α : ℝ) := by
        rw [Real.rpow_neg (by positivity), ← div_eq_inv_mul, le_div_iff₀ hr2α]
        simpa using h2
      have h4 : 2 * (Ca * S) ≤ Cc * S * dist p q ^ (α : ℝ) := by
        have : 2 * (Ca * S) * 1 ≤ 2 * (Ca * S) * ((r / 2) ^ (-(α : ℝ)) * dist p q ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        have e : Cc * S * dist p q ^ (α : ℝ) =
            2 * (Ca * S) * ((r / 2) ^ (-(α : ℝ)) * dist p q ^ (α : ℝ)) := by rw [hCc]; ring
        rw [e]; linarith
      calc _ ≤ 2 * (Ca * S) := h1
        _ ≤ Cc * S * dist p q ^ (α : ℝ) := h4
        _ ≤ _ := by
          have h6 : 0 ≤ (Ca + Cb) * S * dist p q ^ (α : ℝ) := by positivity
          have e : (Ca + Cb + Cc) * S * dist p q ^ (α : ℝ) =
              Cc * S * dist p q ^ (α : ℝ) + (Ca + Cb) * S * dist p q ^ (α : ℝ) := by ring
          rw [e]; linarith

end Gen

set_option maxHeartbeats 800000 in
/-- **Lemma (the scaled local estimate, second inequality, half-ball form).** For
`0 < α < 1`, `0 < c₀ < 1`, `C₀` there is `C` such that for every datum, scale atlas with constants
`c₀, C₀, α`, `δ ∈ [-1, 0]` and `C¹` pair `(V, u)` with finite `C^{1,α}_δ` norms:
`‖V♭‖_{C^{1,α}_δ}(half balls) + ‖u‖_{C^{1,α}_δ}(half balls) ≤
  C (‖𝔻(V,u)‖_{C^{0,α}_{δ;1}} + ‖d*V♭‖_{C^{0,α}_{δ;1}} + ‖V♭‖_{C^0_δ} + ‖u‖_{C^0_δ})`.
Proof: copy of the proof of `lem_localscaled` (`LocalScaled.lean`) with `pair_chart_system'` in place of
`dt_chart_system'` and `localscaled_euclid_gen` (`N = R = 8`) in place of `localscaled_euclid`; the sup
term: `norm_reading_le_formNorm` for `k = 1` (`V♭`) and `k = 0` (`u`) and `‖pcCoord (a, b)‖ ≤
‖pcCoord‖(‖a‖ + ‖b‖)`; from the estimate on `U = pcCoord(·,·)` back to each component by
`pcCoord.symm` (`‖(a,b)‖` dominates `‖a‖`, `‖b‖`). Truth: the scaled local estimate, with the
same constants structure as the proved first inequality. -/
theorem lem_localscaled_pair {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {c₀ C₀ : ℝ} (hc₀ : 0 < c₀)
    (hc₀1 : c₀ < 1) :
    ∃ C : ℝ≥0, ∀ (D : G2Datum) (A : ScaleAtlas D c₀ C₀ α), ∀ δ ∈ Icc (-1 : ℝ) 0,
      ∀ (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ),
        TauCeti.IsSmoothForm 𝓘₇ 1 (flatφ D.φ V) → ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 u →
        A.weightedNorm 1 δ 0 (flatφ D.φ V) ≠ ⊤ →
        A.weightedNorm 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ u) ≠ ⊤ →
        A.weightedNormOn (c₀ / 2) 1 δ 0 (flatφ D.φ V) +
            A.weightedNormOn (c₀ / 2) 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ u) ≤
          C * (A.weightedNorm 0 δ 1 (diracForm D.φ V u) +
            A.weightedNorm 0 δ 1 (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ V))) +
            ScaleAtlas.weightedSupNorm D δ (flatφ D.φ V) +
            ScaleAtlas.weightedSupNorm D δ (TauCeti.RoughForm.ofFunction 𝓘₇ u)) := by
  obtain ⟨Λ, hΛ, hcf⟩ := pair_chart_system' (C₀ := C₀) hc₀ hα hα1.le
  obtain ⟨Ce, hCe0, hCe⟩ := localscaled_euclid_gen (N := 8) (R := 8) hα hα1 hc₀ hc₀1 hΛ
  set Ts : ℝ := ‖((pcCoord : (Alt 1 × Alt 0) ≃L[ℝ] V8).symm : V8 →L[ℝ] (Alt 1 × Alt 0))‖ with hTs
  set Pc : ℝ := ‖((pcCoord : (Alt 1 × Alt 0) ≃L[ℝ] V8) : (Alt 1 × Alt 0) →L[ℝ] V8)‖ with hPc
  set q : ℝ := C₀ ^ ((1 : ℝ) / 2) with hq
  set K : ℝ := Ts * ((1 + 2 * Ce) * (2 * Pc * (q + 1)) + 4 * Ce * Λ) with hK
  refine ⟨2 * (K.toNNReal + 1), ?_⟩
  intro D A δ hδ V u hV hu hfV hfu
  have hTs0 : 0 ≤ Ts := ContinuousLinearMap.opNorm_nonneg _
  have hPc0 : 0 ≤ Pc := ContinuousLinearMap.opNorm_nonneg _
  have hLb : 0 < D.Lb := D.gs_pos.trans (D.gs_lt.trans D.LT_lt)
  set nD := A.weightedNorm 0 δ 1 (diracForm D.φ V u) with hnD
  set nG := A.weightedNorm 0 δ 1 (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ V))) with hnG
  set S1 := ScaleAtlas.weightedSupNorm D δ (flatφ D.φ V) with hS1
  set S0 := ScaleAtlas.weightedSupNorm D δ (TauCeti.RoughForm.ofFunction 𝓘₇ u) with hS0
  have hCne : ((2 * (K.toNNReal + 1) : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simp
  have hu1 : TauCeti.IsSmoothForm 𝓘₇ 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u) :=
    TauCeti.isSmoothForm_ofFunction_iff.2 hu
  have key : ∀ x : D.M,
      ENNReal.ofReal ((D.w δ x)⁻¹) * holderENormOn 1 α (ball 0 (c₀ / 2))
        (fun p => (D.ρ x)⁻¹ ^ 1 • chartReading (A.chart x) (flatφ D.φ V) p) ≤
        ((K.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) * (nD + nG + S1 + S0) ∧
      ENNReal.ofReal ((D.w δ x)⁻¹) * holderENormOn 1 α (ball 0 (c₀ / 2))
        (fun p => (D.ρ x)⁻¹ ^ 0 • chartReading (A.chart x) (TauCeti.RoughForm.ofFunction 𝓘₇ u) p) ≤
        ((K.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) * (nD + nG + S1 + S0) := by
    intro x
    have hC0 := A.C₀_pos hc₀ x
    have hq0 : 0 ≤ q := Real.rpow_nonneg hC0.le _
    set W : ℝ := (D.w δ x)⁻¹ with hW
    have hW0 : 0 < W := by
      rw [hW, ScaleAtlas.w_inv_eq (D := D)]
      exact Real.rpow_pos_of_pos (div_pos (D.ρ_pos x) hLb) _
    by_cases hT : nD + nG + S1 + S0 = ⊤
    · rw [hT, ENNReal.mul_top (by simp)]; exact ⟨le_top, le_top⟩
    have hS1' : S1 ≠ ⊤ := fun h => hT (by rw [h]; simp)
    have hS0' : S0 ≠ ⊤ := fun h => hT (by rw [h]; simp)
    have hnG' : nG ≠ ⊤ := fun h => hT (by rw [h]; simp)
    have hnD' : nD ≠ ⊤ := fun h => hT (by rw [h]; simp)
    obtain ⟨Ah, Kh, gh, Bh, F, hsys⟩ := hcf D A V u hV hu x δ
    dsimp only at hsys
    obtain ⟨hAc, hKc, hbd, hAH, hKH, hBH, hcl, hsym, hell, heq, hFb⟩ := hsys
    set Y : ℝ := nD.toReal + nG.toReal with hY
    set Tf : ℝ := Λ * Y with hTf
    have hY0 : 0 ≤ Y := by positivity
    have hTf0 : 0 ≤ Tf := by positivity
    have hFb' : ENNReal.ofReal W * holderENormOn 0 α (ball 0 c₀) (fun q => F (show R7 from q)) ≤
        ENNReal.ofReal Tf := by
      refine hFb.trans (le_of_eq ?_)
      rw [hTf, hY, ENNReal.ofReal_mul hΛ.le, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_toReal hnD', ENNReal.ofReal_toReal hnG']
    set Mf : ℝ := Tf / W with hMf
    have hMf0 : 0 ≤ Mf := by positivity
    have hHF : holderENormOn 0 α (ball 0 c₀) (fun q => F (show R7 from q)) ≤ ENNReal.ofReal Mf := by
      rw [hMf, ENNReal.ofReal_div_of_pos hW0]
      rw [ENNReal.le_div_iff_mul_le (Or.inl (by simp [hW0])) (Or.inl (by simp))]
      rwa [mul_comm]
    rw [holderENormOn_zero_eq] at hHF
    have hMfb : ∀ p ∈ ball (0 : R7) c₀, ‖F p‖ ≤ Mf := by
      intro p hp
      have h1 : ENNReal.ofReal ‖F p‖ ≤ ENNReal.ofReal Mf := by
        refine le_trans ?_ (le_trans le_self_add hHF)
        calc ENNReal.ofReal ‖F p‖ = ‖F p‖ₑ := ofReal_norm _
          _ ≤ _ := le_iSup₂ (f := fun (p : E7) (_ : p ∈ ball (0 : E7) c₀) =>
            ‖F (show R7 from p)‖ₑ) (show E7 from p) hp
      exact (ENNReal.ofReal_le_ofReal_iff hMf0).1 h1
    have hFH : HolderOnWith Mf.toNNReal α F (ball 0 c₀) := by
      intro p hp q hq
      have h1 := edist_le_holder_domRestrict (α := α) (s := ball (0 : E7) c₀)
        (fun q => F (show R7 from q)) hp hq
      refine h1.trans ?_
      have h2 : eHolderNorm α ((ball (0 : E7) c₀).domRestrict (fun q => F (show R7 from q))) ≤
          ENNReal.ofReal Mf := le_trans le_add_self hHF
      exact mul_le_mul' h2 le_rfl
    set t1 : ℝ := S1.toReal with ht1
    set t0 : ℝ := S0.toReal with ht0
    have ht10 : 0 ≤ t1 := ENNReal.toReal_nonneg
    have ht00 : 0 ≤ t0 := ENNReal.toReal_nonneg
    set mu : ℝ := 2 * Pc * (q * t1 + t0) / W with hmu
    have hmu0 : 0 ≤ mu := by positivity
    set U : R7 → V8 := fun p => pcCoord ((D.ρ x)⁻¹ • chartReading (A.chart x) (flatφ D.φ V) (show E7 from p),
        chartReading (A.chart x) (TauCeti.RoughForm.ofFunction 𝓘₇ u) (show E7 from p)) with hU
    have hMub : ∀ p ∈ ball (0 : R7) c₀, ‖U p‖ ≤ mu := by
      intro p hp
      have ha := pd_sup_bound hc₀ A hδ (flatφ D.φ V) hS1' x p hp
      have hb := pd_sup_bound hc₀ A hδ (TauCeti.RoughForm.ofFunction 𝓘₇ u) hS0' x p hp
      simp only [pow_one, pow_zero, one_smul, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one] at ha hb
      have h1 : ‖U p‖ ≤ Pc * (‖(D.ρ x)⁻¹ • chartReading (A.chart x) (flatφ D.φ V) (show E7 from p)‖ +
          ‖chartReading (A.chart x) (TauCeti.RoughForm.ofFunction 𝓘₇ u) (show E7 from p)‖) := by
        refine ((pcCoord : (Alt 1 × Alt 0) →L[ℝ] V8).le_opNorm _).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ hPc0
        rw [Prod.norm_def]
        exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
      rw [hmu, le_div_iff₀ hW0]
      calc ‖U p‖ * W ≤ Pc * (‖(D.ρ x)⁻¹ • chartReading (A.chart x) (flatφ D.φ V) (show E7 from p)‖ +
          ‖chartReading (A.chart x) (TauCeti.RoughForm.ofFunction 𝓘₇ u) (show E7 from p)‖) * W :=
            mul_le_mul_of_nonneg_right h1 hW0.le
        _ = Pc * (W * ‖(D.ρ x)⁻¹ • chartReading (A.chart x) (flatφ D.φ V) (show E7 from p)‖ +
          W * ‖chartReading (A.chart x) (TauCeti.RoughForm.ofFunction 𝓘₇ u) (show E7 from p)‖) := by ring
        _ ≤ Pc * (2 * q * t1 + 2 * t0) := by
            refine mul_le_mul_of_nonneg_left ?_ hPc0
            linarith
        _ = 2 * Pc * (q * t1 + t0) := by ring
    have hu_cd : ContDiffOn ℝ 1 U (ball 0 c₀) :=
      (pcCoord : (Alt 1 × Alt 0) ≃L[ℝ] V8).contDiff.comp_contDiffOn
        (((chartReading_contDiffOn D A _ hV x).const_smul ((D.ρ x)⁻¹)).prodMk
          (chartReading_contDiffOn D A _ hu1 x))
    have hFH' : HolderOnWith Mf.toNNReal α F (ball 0 c₀) := hFH
    obtain ⟨hk1, hk2⟩ := hCe hAc hKc hu_cd hbd hAH hKH hBH hcl hsym hell heq hMub hMfb hFH'
    rw [Real.coe_toNNReal _ hMf0] at hk1 hk2
    set X : ℝ := mu + Mf + Mf with hX
    have hX0 : 0 ≤ X := by positivity
    have hsub : ball (0 : R7) (c₀ / 2) ⊆ ball 0 c₀ := ball_subset_ball (by linarith)
    have hdiff : ∀ p ∈ ball (0 : E7) (c₀ / 2), DifferentiableAt ℝ (fun p : E7 => U (show R7 from p)) p :=
      fun p hp => (hu_cd.differentiableOn (by norm_num)).differentiableAt
        (isOpen_ball.mem_nhds (hsub hp))
    have hm : ∀ p ∈ ball (0 : E7) (c₀ / 2), ‖U (show R7 from p)‖ ≤ mu := fun p hp => hMub p (hsub hp)
    set T1 : V8 →L[ℝ] Alt 1 := (ContinuousLinearMap.fst ℝ (Alt 1) (Alt 0)).comp
      ((pcCoord : (Alt 1 × Alt 0) ≃L[ℝ] V8).symm : V8 →L[ℝ] (Alt 1 × Alt 0)) with hT1
    set T0 : V8 →L[ℝ] Alt 0 := (ContinuousLinearMap.snd ℝ (Alt 1) (Alt 0)).comp
      ((pcCoord : (Alt 1 × Alt 0) ≃L[ℝ] V8).symm : V8 →L[ℝ] (Alt 1 × Alt 0)) with hT0
    have hn1 : ‖T1‖ ≤ Ts := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      calc _ ≤ 1 * Ts := mul_le_mul (ContinuousLinearMap.norm_fst_le ℝ (Alt 1) (Alt 0)) le_rfl
            hTs0 zero_le_one
        _ = Ts := one_mul _
    have hn0 : ‖T0‖ ≤ Ts := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      calc _ ≤ 1 * Ts := mul_le_mul (ContinuousLinearMap.norm_snd_le ℝ (Alt 1) (Alt 0)) le_rfl
            hTs0 zero_le_one
        _ = Ts := one_mul _
    have hg1 : (fun p : E7 => (D.ρ x)⁻¹ ^ 1 • chartReading (A.chart x) (flatφ D.φ V) p) =
        fun p : E7 => T1 (U (show R7 from p)) := by
      funext p; simp [T1, U]
    have hg0 : (fun p : E7 => (D.ρ x)⁻¹ ^ 0 • chartReading (A.chart x)
        (TauCeti.RoughForm.ofFunction 𝓘₇ u) p) = fun p : E7 => T0 (U (show R7 from p)) := by
      funext p; simp [T0, U]
    have b1 := pd_half T1 hn1 (fun p : E7 => U (show R7 from p)) hdiff hm hk1 hk2 hmu0
      (by positivity)
    have b0 := pd_half T0 hn0 (fun p : E7 => U (show R7 from p)) hdiff hm hk1 hk2 hmu0
      (by positivity)
    rw [← hg1] at b1
    rw [← hg0] at b0
    have hWmu : W * mu = 2 * Pc * (q * t1 + t0) := by rw [hmu]; field_simp
    have hWMf : W * Mf = Tf := by rw [hMf]; field_simp
    have hWX : W * X = 2 * Pc * (q * t1 + t0) + 2 * Tf := by
      rw [hX]; nlinarith [hWmu, hWMf]
    have hreal : W * (Ts * mu + Ts * (Ce * X) + Ts * (Ce * X)) ≤ K * (Y + t1 + t0) := by
      have e : K * (Y + t1 + t0) - W * (Ts * mu + Ts * (Ce * X) + Ts * (Ce * X)) =
          Ts * ((1 + 2 * Ce) * 2 * Pc * (q * t0 + t1) + (1 + 2 * Ce) * 2 * Pc * (q + 1) * Y +
            4 * Ce * Λ * (t1 + t0)) := by
        have h1 : W * (Ts * mu + Ts * (Ce * X) + Ts * (Ce * X)) =
            Ts * (W * mu) + 2 * Ts * Ce * (W * X) := by ring
        rw [h1, hWmu, hWX, hK, hTf]; ring
      have : 0 ≤ Ts * ((1 + 2 * Ce) * 2 * Pc * (q * t0 + t1) + (1 + 2 * Ce) * 2 * Pc * (q + 1) * Y +
            4 * Ce * Λ * (t1 + t0)) := by positivity
      linarith
    have hKnn : 0 ≤ K := by rw [hK]; positivity
    have comm : ENNReal.ofReal W * (ENNReal.ofReal (Ts * mu) + ENNReal.ofReal (Ts * (Ce * X)) +
        ENNReal.ofReal (Ts * (Ce * X))) ≤ ((K.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) * (nD + nG + S1 + S0) := by
      calc _ = ENNReal.ofReal (W * (Ts * mu + Ts * (Ce * X) + Ts * (Ce * X))) := by
            rw [ENNReal.ofReal_mul hW0.le, ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_add (by positivity) (by positivity)]
        _ ≤ ENNReal.ofReal (K * (Y + t1 + t0)) := ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal K * (nD + nG + S1 + S0) := by
            rw [ENNReal.ofReal_mul hKnn, hY, ht1, ht0, ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_toReal hnD',
              ENNReal.ofReal_toReal hnG', ENNReal.ofReal_toReal hS1', ENNReal.ofReal_toReal hS0']
        _ ≤ ((K.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) * (nD + nG + S1 + S0) := by
            gcongr
            rw [ENNReal.ofReal]
            exact_mod_cast le_self_add
    exact ⟨(mul_le_mul' le_rfl b1).trans comm, (mul_le_mul' le_rfl b0).trans comm⟩
  unfold ScaleAtlas.weightedNormOn
  have h1 := iSup_le (f := fun x => ENNReal.ofReal ((D.w δ x)⁻¹ * D.ρ x ^ (0 : ℝ)) *
      holderENormOn 1 α (ball 0 (c₀ / 2))
        (fun p => (D.ρ x)⁻¹ ^ 1 • chartReading (A.chart x) (flatφ D.φ V) p))
    (a := ((K.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) * (nD + nG + S1 + S0))
    (fun x => by rw [Real.rpow_zero, mul_one]; exact (key x).1)
  have h2 := iSup_le (f := fun x => ENNReal.ofReal ((D.w δ x)⁻¹ * D.ρ x ^ (0 : ℝ)) *
      holderENormOn 1 α (ball 0 (c₀ / 2))
        (fun p => (D.ρ x)⁻¹ ^ 0 • chartReading (A.chart x) (TauCeti.RoughForm.ofFunction 𝓘₇ u) p))
    (a := ((K.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) * (nD + nG + S1 + S0))
    (fun x => by rw [Real.rpow_zero, mul_one]; exact (key x).2)
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  rw [← two_mul]; push_cast; ring


/-- **Lemma (regularity of `C^{1,α}` solutions of `𝔻̂ = 0` on an admissible background).** Copy of `bcs5_linear_regularity` (`BlowupCoreSplit5.lean`, proof included there) with
`pair_symbol_system` in place of `chart_symbol_system`, `U = pcCoord (v, f)`, `N = R = 8`,
`quasilinear_regularity` with `Eh = 0`, `fh = 0`; the Hölder bound of `DU` from those of `Dv`, `Df`
(`‖pcCoord‖`, product of derivatives). -/
theorem pair_linear_regularity {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {c₀ C₀ : ℝ} (hc₀ : 0 < c₀)
    {bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3} {v : TauCeti.RoughForm 𝓘₇ E7 ℝ 1}
    {f : TauCeti.RoughForm 𝓘₇ E7 ℝ 0} (hbg : AdmissibleBg c₀ C₀ α bg)
    (hv : ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := 1) v p) (ball 0 c₀))
    (hf : ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := 0) f p) (ball 0 c₀)) {C : ℝ≥0}
    (hHv : HolderOnWith C α (fderiv ℝ (fun p : E7 => atPoint (k := 1) v p)) (ball 0 c₀))
    (hHf : HolderOnWith C α (fderiv ℝ (fun p : E7 => atPoint (k := 0) f p)) (ball 0 c₀))
    (heq : ∀ p ∈ ball (0 : E7) c₀, dhatComp bg v f p = 0) :
    ∃ r > 0, ContDiffOn ℝ ∞ (fun p : E7 => atPoint (k := 1) v p) (ball 0 r) ∧
      ContDiffOn ℝ ∞ (fun p : E7 => atPoint (k := 0) f p) (ball 0 r) := by
  obtain ⟨symA, symK, symG, symB, hA, hK, hG, hB, hfac, hsymm, hbd, hmain⟩ := pair_symbol_system
  obtain ⟨Λ, hΛ, hbdΛ⟩ := hbd C₀
  let U : Set R7 := ball 0 c₀
  have hU : IsOpen U := isOpen_ball
  let bgf : R7 → Alt 3 := fun p => atPoint (k := 3) bg (show E7 from p)
  have hpos : ∀ p ∈ U, IsPositive (bgf p) := fun p hp => hbg.pos p hp
  have hbgs : ContDiffOn ℝ ∞ bgf U := hbg.smooth
  have hmaps : MapsTo bgf U {w : Alt 3 | IsPositive w} := fun p hp => hpos p hp
  let Ah : Fin 7 → R7 → (V8 →L[ℝ] V8) := fun j p => symA (bgf p) j
  let Kh : Fin 7 → R7 → (V8 →L[ℝ] V8) := fun j p => symK (bgf p) j
  let gh : R7 → Matrix (Fin 7) (Fin 7) ℝ := fun p => symG (bgf p)
  have hS : DiracStruct Λ⁻¹ Λ Ah Kh gh U := by
    refine ⟨hU, fun j => (hA j).comp hbgs hmaps, fun j => (hK j).comp hbgs hmaps, ?_, ?_, ?_, ?_⟩
    · intro x hx j
      exact ((hbdΛ (bgf x) (hpos x hx) (hbg.metric x hx)).1 j)
    · intro x hx i j
      exact hfac (bgf x) (hpos x hx) i j
    · intro x hx i j
      exact hsymm (bgf x) (hpos x hx) i j
    · intro x hx ξ
      exact (hbdΛ (bgf x) (hpos x hx) (hbg.metric x hx)).2 ξ
  -- the coordinates of the pair
  let W : E7 → (Alt 1 × Alt 0) := fun q => (atPoint (k := 1) v q, atPoint (k := 0) f q)
  let u : R7 → V8 := fun q => pcCoord (atPoint (k := 1) v (show E7 from q),
    atPoint (k := 0) f (show E7 from q))
  have hv' : ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := 1) v p) U := hv
  have hf' : ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := 0) f p) U := hf
  have hW1 : ContDiffOn ℝ 1 W U := hv'.prodMk hf'
  have hu1 : ContDiffOn ℝ 1 u U := (pcCoord : (Alt 1 × Alt 0) ≃L[ℝ] V8).contDiff.comp_contDiffOn hW1
  have hfdW : ∀ p ∈ U, fderiv ℝ W p = (fderiv ℝ (fun q : E7 => atPoint (k := 1) v q) p).prod
      (fderiv ℝ (fun q : E7 => atPoint (k := 0) f q) p) := by
    intro p hp
    exact DifferentiableAt.fderiv_prodMk
      ((hv'.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hp))
      ((hf'.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hp))
  have hfd : ∀ p ∈ U, fderiv ℝ u p = (pcCoord : (Alt 1 × Alt 0) →L[ℝ] V8).comp (fderiv ℝ W p) := by
    intro p hp
    exact ContinuousLinearEquiv.comp_fderiv (iso := pcCoord) (f := W) (x := p)
  have hHu : HolderOnWith (‖(pcCoord : (Alt 1 × Alt 0) →L[ℝ] V8)‖₊ * C) α (fderiv ℝ u) U := by
    refine SchauderAux.holderOnWith_of_dist_le fun x hx y hy => ?_
    rw [dist_eq_norm, hfd x hx, hfd y hy, hfdW x hx, hfdW y hy]
    have h1 := hHv.dist_le hx hy
    have h2 := hHf.dist_le hx hy
    rw [dist_eq_norm] at h1 h2
    have h3 : ∀ L1 L2 : E7 →L[ℝ] (Alt 1 × Alt 0),
        ‖(pcCoord : (Alt 1 × Alt 0) →L[ℝ] V8).comp L1 - (pcCoord : (Alt 1 × Alt 0) →L[ℝ] V8).comp L2‖ ≤
          ‖(pcCoord : (Alt 1 × Alt 0) →L[ℝ] V8)‖ * ‖L1 - L2‖ := by
      intro L1 L2
      rw [← ContinuousLinearMap.comp_sub]
      exact ContinuousLinearMap.opNorm_comp_le _ _
    refine (h3 _ _).trans ?_
    have h4 : ‖(fderiv ℝ (fun q : E7 => atPoint (k := 1) v q) (show E7 from x)).prod
          (fderiv ℝ (fun q : E7 => atPoint (k := 0) f q) (show E7 from x)) -
        (fderiv ℝ (fun q : E7 => atPoint (k := 1) v q) (show E7 from y)).prod
          (fderiv ℝ (fun q : E7 => atPoint (k := 0) f q) (show E7 from y))‖ ≤
        C * dist x y ^ (α : ℝ) := by
      have hps : ∀ (L1 L2 : E7 →L[ℝ] Alt 1) (M1 M2 : E7 →L[ℝ] Alt 0),
          L1.prod M1 - L2.prod M2 = (L1 - L2).prod (M1 - M2) := by
        intro L1 L2 M1 M2; ext <;> simp
      rw [hps, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
      exact max_le h1 h2
    calc _ ≤ ‖(pcCoord : (Alt 1 × Alt 0) →L[ℝ] V8)‖ * (C * dist x y ^ (α : ℝ)) := by gcongr
      _ = ((‖(pcCoord : (Alt 1 × Alt 0) →L[ℝ] V8)‖₊ * C : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
        push_cast; ring
  have hHC : HC α 1 U u := by
    refine HC_succ_iff.2 ⟨hu1.differentiableOn (by norm_num), fun j => HC_zero_iff.2 ⟨?_, fun y hy => ?_⟩⟩
    · exact (hu1.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
    · obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU y hy
      exact ⟨r, hr, hrU, _, (holderOnWith_pd_of_fderiv hHu j).mono hrU⟩
  let Bm : R7 → (V8 →L[ℝ] V8) := fun p =>
    symB (atPoint (k := 3) bg (show E7 from p)) (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) p)
  have hfdbg : ContDiffOn ℝ ∞ (fun p : E7 => fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) p) U :=
    hbgs.fderiv_of_isOpen hU (by simp)
  have hBm : ContDiffOn ℝ ∞ Bm U := by
    have h1 : ContDiffOn ℝ ∞ (fun p : E7 => (atPoint (k := 3) bg p,
        fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) p)) U := hbgs.prodMk hfdbg
    exact hB.comp h1 (fun p hp => ⟨hpos p hp, mem_univ _⟩)
  obtain ⟨ε₀, hε₀, Hq⟩ := quasilinear_regularity (N := 8) (R := 8) hα hα1 (lam := Λ⁻¹) (Lam := Λ)
    (inv_pos.2 hΛ)
  have key : ContDiffOn ℝ ∞ u U := by
    refine Hq (U := U) (O := univ) (A := Ah) (K := Kh) (g := gh)
      (Eh := fun j p w => (0 : V8 →L[ℝ] V8)) (Bh := fun p w => Bm p) (fh := fun p w => (0 : V8))
      (u := u) hS isOpen_univ ?_ ?_ ?_ hHC (fun p _ => mem_univ _) ?_ ?_
    · intro j; exact contDiffOn_const
    · exact hBm.comp contDiffOn_fst (fun q hq => hq.1)
    · exact contDiffOn_const
    · intro p _ j; simpa using hε₀.le
    · intro p hp
      have hm := hmain U bg v f hU (hbg.smooth.of_le (by simp)) hpos hv' hf' p hp
      have h0 : dhatComp bg v f p = 0 := heq p hp
      rw [h0, map_zero] at hm
      simpa using hm.symm
  refine ⟨c₀, hc₀, ?_, ?_⟩
  · have : (fun p : E7 => atPoint (k := 1) v p) = fun p => (pcCoord.symm (u p)).1 := by
      funext p; simp [u]
    rw [this]
    exact contDiff_fst.comp_contDiffOn (pcCoord.symm.contDiff.comp_contDiffOn key)
  · have : (fun p : E7 => atPoint (k := 0) f p) = fun p => (pcCoord.symm (u p)).2 := by
      funext p; simp [u]
    rw [this]
    exact contDiff_snd.comp_contDiffOn (pcCoord.symm.contDiff.comp_contDiffOn key)


end Existence
end EinsteinSmallDiameter
