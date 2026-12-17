import EinsteinSmallDiameter.Approx.Solution
import EinsteinSmallDiameter.Approx.VerifyAux
import EinsteinSmallDiameter.Approx.VerifyAux2
import EinsteinSmallDiameter.Approx.Maps
import EinsteinSmallDiameter.Approx.VerifyAuxK3
import EinsteinSmallDiameter.Models.Hypotheses
import EinsteinSmallDiameter.Assembly.Reduction
import EinsteinSmallDiameter.Existence.BlowupHyps

/-!
# The concrete family and the hypotheses of L2 (scales assumption,
charts lemma, torsion theorem, blow-up models lemma, volume lemma, approximate-kernel lemma, `𝖬`)

Fixed exponents: `α = 1/2`,
`δ = −1/3`.

* the inputs from L3 are a family `Is : ℕ → ConstructionInput` with `FamilyScales Is` and
  `HasPaperCurvature (Is N)` (the bundle curvature is the explicit `F`, `Curvature.lean`); the maps into
  `M` are L3's (`l4Inputs`, `Maps.lean`);
* the approximate solutions are an arbitrary `SolFamily Is` (one `ApproxSolution` per index from `N₀` on,
  `err = Cε log(1/ε)`); its existence `exists_solFamily` is proved from `exists_approxSolution`. Every lemma
  below is stated for an ARBITRARY `SolFamily`, so it is true independently of how the solutions were
  obtained (only their listed properties may be used);
* L2's hypotheses are its final `Existence.L2Hyps` (threshold form `ModelAmendments`, atlas transitions
  (A5), core package `CoreY`); `fam_L2Hyps` follows from the lemmas `fam_scales`, `fam_torsion`,
  `exists_kernelForms`, `fam_kernel`, `fam_reduced`, `fam_atlas_models`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

variable {Is : ℕ → ConstructionInput}

/-- In the family, `g_s < L_T` (`g_s/L_T = ε = 3/(2π(N+N₁))`, and `N + N₁ ≥ 1` because
`L₂ > 0`).
Proof: `FamilyScales.gs_eq`, `L2_sq`, `L2_eq_L3`, `Scales.mt`; `Real.pi_gt_three`. -/
theorem fam_gs_lt (hI : FamilyScales Is) (N : ℕ) : (Is N).P.gs < (Is N).P.LT :=
  famV_gs_lt hI N

/-- `L_T < L_b` (`L_b = √(L₂L₃) = L₂ ≥ 4L_T` by `Params.L2_ge` and `L2_eq_L3`). -/
theorem fam_LT_lt (hI : FamilyScales Is) (N : ℕ) : (Is N).P.LT < Scales.Lb (Is N).P :=
  famV_LT_lt hI N

/-- `τ₀ = −2m̃ ≠ 0`. -/
theorem fam_τ₀_ne (N : ℕ) : Scales.τ₀ (Is N).P ≠ 0 := by
  have h2 := (Is N).P.L2_pos
  have h3 := (Is N).P.L3_pos
  have hT := (Is N).P.LT_pos
  unfold Scales.τ₀ Scales.mt
  have : 0 < (Is N).P.LT / (2 * (Is N).P.L2 * (Is N).P.L3) := by positivity
  linarith

/-- **A family of approximate solutions**: from index `N₀` on, an `ApproxSolution` of `Is (k + N₀)` (with L3's
maps `l4Inputs`), shell constant function `K`, error `err = C ε log(1/ε)`. -/
structure SolFamily (Is : ℕ → ConstructionInput) where
  N₀ : ℕ
  K : ℝ → ℝ
  C : ℝ
  S : ∀ k, ApproxSolution (Is (k + N₀)) (l4Inputs (Is (k + N₀))) K
  err_eq : ∀ k, (S k).err =
    C * Scales.ε (Is (k + N₀)).P * Real.log (1 / Scales.ε (Is (k + N₀)).P)

/-- The datum `D k` of the family: `M = M_{k+N₀}`, `φ = φ_app`, `τ₀ = −2m̃`, `r = r_M`. -/
noncomputable def SolFamily.datum (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) : G2Datum :=
  (Sf.S k).datum (fam_gs_lt hI _) (fam_LT_lt hI _) (fam_τ₀_ne _)

/-- The Hölder exponent `α = 1/2` and the weight `δ = −1/3` of the application. -/
noncomputable def α₀ : ℝ≥0 := 1 / 2
/-- The weight `δ = −1/3`. -/
noncomputable def δ₀ : ℝ := -1 / 3

/-- The seven 3-forms `k_a` of the approximate-kernel lemma on the bulk cover: `θ∧e¹⁶, θ∧e²⁴, θ∧e³⁵` and
`V_σ = e¹²³, V_{σθ₃} = e¹⁴⁵, V_{σθ₁} = e³⁴⁶, V_{σθ₂} = e²⁵⁶`. -/
noncomputable def kForm (I : ConstructionInput) (a : Fin 7) (p : BulkCover I.D) : Alt 3 :=
  match a with
  | 0 => w12 (Existence.atPoint (thetaCover I.D).val p) (w11 (eC 0 p) (eC 5 p))
  | 1 => w12 (Existence.atPoint (thetaCover I.D).val p) (w11 (eC 1 p) (eC 3 p))
  | 2 => w12 (Existence.atPoint (thetaCover I.D).val p) (w11 (eC 2 p) (eC 4 p))
  | 3 => e3 0 1 2 p
  | 4 => e3 0 3 4 p
  | 5 => e3 2 3 5 p
  | 6 => e3 1 4 5 p

/-- `bulkMap` with codomain the manifold of the datum (definitionally `M_{k+N₀}`). -/
noncomputable def SolFamily.bulkMapD (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) :
    BulkCover (Is (k + Sf.N₀)).D → (Sf.datum hI k).M :=
  bulkMap (Is (k + Sf.N₀))

/-- **The kernel forms of the approximate-kernel lemma**: `κ_a` smooth on `M`, `κ_a = (1 − χ(r/(2R))) k_a` on the bulk
cover (`χ = cutoff`), `κ_a = 0` where `r_M ≤ R` (`R = R₁g_s`, the inner gluing radius). -/
def KernelSpec (hI : FamilyScales Is) (Sf : SolFamily Is)
    (κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3) : Prop :=
  ∀ k a, TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (κ k a) ∧
    (∀ p : BulkCover (Is (k + Sf.N₀)).D,
      atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7)
        (Sf.bulkMapD hI k) (κ k a)) p =
        (1 - cutoff (rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
          (bulkProj (Is (k + Sf.N₀)).D p) / (2 * (Is (k + Sf.N₀)).P.R))) • kForm (Is (k + Sf.N₀)) a p) ∧
    ∀ x : (Sf.datum hI k).M, (Sf.datum hI k).r x ≤ (Is (k + Sf.N₀)).P.R → κ k a x = 0

/-- **Parametrised atlas** (makes `ScaleAtlas.SmoothFinite` a compactness argument): finitely many jointly
smooth maps `Ψ l : ℝ^d × ℝ⁷ → M` and a compact parameter set `K ⊆ ℝ^d` such that every chart is
`v ↦ Ψ l (q, v)` for some `l` and `q ∈ K`. The concrete atlas of the charts lemma is of this kind (bulk:
`q` = local coordinates of the centre in finitely many charts covering a compact fundamental domain of `Π̂`,
together with the scale `s ∈ [g_s, L_b]`; cores: a finite atlas of the compact part of `Y`, dilations). -/
def ParamAtlas {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α) : Prop :=
  ∃ (d n : ℕ) (Ψ : Fin n → EuclideanSpace ℝ (Fin d) × E7 → D.M)
    (K : Set (EuclideanSpace ℝ (Fin d))), IsCompact K ∧
    (∀ l, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × E7) 𝓘(ℝ, E7) ∞ (Ψ l)) ∧
    ∀ x, ∃ l, ∃ q ∈ K, A.chart x = fun v ↦ Ψ l (q, v)

/-! ### Lemmas -/

/-- **`fam_smoothFinite` with the hypothesis `α ≤ 1`.** The hypothesis is needed: for `α > 1` the Hölder
seminorm of a non-constant `C¹` function on a ball is `⊤`. The case needed is `α = α₀ = 1/2`; the statement is
proved from `famSF_of_param` (`VerifyAux2.lean`): compactness of `K × closedBall 0 c₀`, joint smoothness of the readings,
`ρ ∈ [g_s, L_b]`. -/
theorem fam_smoothFinite' {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)
    (hα : α ≤ 1) (hA : ParamAtlas A) : A.SmoothFinite := by
  obtain ⟨d, n, Ψ, K, hK, hΨ, hch⟩ := hA
  exact famSF_of_param A hα Ψ K hK hΨ hch


/-- **Lemma (H1 = the scales assumption).** `g_s/L_T = ε → 0`, `L_T/L_b → 0`, `|τ₀|L_b = L_T/L_b → 0`
(`FamilyScales`: `ε = 3/(2π(N+N₀+N₁))`, `L_T/L_b = (3/(5(N+N₀+N₁)))^{1/2}`). -/
theorem fam_scales (hI : FamilyScales Is) (Sf : SolFamily Is) : HScales (Sf.datum hI) := by
  obtain ⟨N₁, h⟩ := famV_rel hI
  have ht := famV_tendsto hI Sf.N₀
  refine ⟨?_, ?_, ?_⟩
  · have h1 := (ht.pow 2).const_mul (5 / (2 * Real.pi))
    rw [zero_pow two_ne_zero, mul_zero] at h1
    exact h1.congr fun k => ((h (k + Sf.N₀)).2.2.2.1).symm
  · exact ht.congr fun k => ((h (k + Sf.N₀)).2.2.2.2.1).symm
  · exact ht.congr fun k => ((h (k + Sf.N₀)).2.2.2.2.2).symm

/-- Kernel form `κ_a` on `M` of one construction input (descent of `(1 − χ(r/2R))k_a`). -/
theorem kernel_idx (I : ConstructionInput) (a : Fin 7) :
    ∃ κ : TauCeti.RoughForm 𝓘(ℝ, E7) I.sevenManifold.M ℝ 3, TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ κ ∧
            (∀ p : BulkCover I.D, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) κ) p =
        (1 - cutoff (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) / (2 * I.P.R))) • kForm I a p) ∧
      ∀ x, I.rM x ≤ I.P.R → κ x = 0 := by
  match a with
  | 0 => exact kernel_of_cover I (kForm I 0) (kTh I.D 0 5) (kTh_smooth _ _ _)
            (fun g ↦ by obtain ⟨s, hs, hr⟩ := pihat_etaSigns g.2; exact kTh_invariant I.D g hs 0 5 hr.2.2.1)
            (fun p ↦ rfl)
  | 1 => exact kernel_of_cover I (kForm I 1) (kTh I.D 1 3) (kTh_smooth _ _ _)
            (fun g ↦ by obtain ⟨s, hs, hr⟩ := pihat_etaSigns g.2; exact kTh_invariant I.D g hs 1 3 hr.2.2.2.1)
            (fun p ↦ rfl)
  | 2 => exact kernel_of_cover I (kForm I 2) (kTh I.D 2 4) (kTh_smooth _ _ _)
            (fun g ↦ by obtain ⟨s, hs, hr⟩ := pihat_etaSigns g.2; exact kTh_invariant I.D g hs 2 4 hr.2.2.2.2.1)
            (fun p ↦ rfl)
  | 3 => exact kernel_of_cover I (kForm I 3) (kE I.D 0 1 2) (kE_smooth _ _ _ _)
            (fun g ↦ by obtain ⟨s, hs, hr⟩ := pihat_etaSigns g.2; exact kE_invariant I.D g hs 0 1 2 hr.2.2.2.2.2.1)
            (fun p ↦ rfl)
  | 4 => exact kernel_of_cover I (kForm I 4) (kE I.D 0 3 4) (kE_smooth _ _ _ _)
            (fun g ↦ by obtain ⟨s, hs, hr⟩ := pihat_etaSigns g.2; exact kE_invariant I.D g hs 0 3 4 hr.2.2.2.2.2.2.1)
            (fun p ↦ rfl)
  | 5 => exact kernel_of_cover I (kForm I 5) (kE I.D 2 3 5) (kE_smooth _ _ _ _)
            (fun g ↦ by obtain ⟨s, hs, hr⟩ := pihat_etaSigns g.2; exact kE_invariant I.D g hs 2 3 5 hr.2.2.2.2.2.2.2.1)
            (fun p ↦ rfl)
  | 6 => exact kernel_of_cover I (kForm I 6) (kE I.D 1 4 5) (kE_smooth _ _ _ _)
            (fun g ↦ by obtain ⟨s, hs, hr⟩ := pihat_etaSigns g.2; exact kE_invariant I.D g hs 1 4 5 hr.2.2.2.2.2.2.2.2)
            (fun p ↦ rfl)
  | ⟨n + 7, h⟩ => omega

/-- **Lemma (descent).** Kernel forms with `KernelSpec` exist: `(1 − χ(r/2R))k_a` is
`Π̂`-invariant on the bulk cover (`θ`, `e^a` invariant up to the sign `wPihat`, which acts on all `k_a`
alike — check: `σ̂` reverses `θ` and `e⁴, e⁵, e⁶`) and vanishes on `{r ≤ 2R}`, so it descends to `Bulk` and
extends by `0` over the cores (`glueInl`, `glueInr`; `bulkMap_onto`, `coreMap_bulkMap`).
**Check first:** whether `σ̂` maps `k_a` to `+k_a` or `−k_a`; if `−`, the forms do not descend and
`κ_a` must be read with the orientation twist. -/
theorem exists_kernelForms (hI : FamilyScales Is) (Sf : SolFamily Is) :
    ∃ κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3, KernelSpec hI Sf κ := by
  choose κ hκ using fun (k : ℕ) (a : Fin 7) ↦ kernel_idx (Is (k + Sf.N₀)) a
  exact ⟨fun k a ↦ κ k a, fun k a ↦ ⟨(hκ k a).1, (hκ k a).2.1, (hκ k a).2.2⟩⟩

end Approx
end EinsteinSmallDiameter
