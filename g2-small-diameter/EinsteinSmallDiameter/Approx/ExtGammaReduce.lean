import EinsteinSmallDiameter.Approx.ShellReduceDefs
import EinsteinSmallDiameter.Approx.PointRefLeaves
import EinsteinSmallDiameter.Approx.ExtGammaMain

/-!
# `extGamma_pointRef` reduced to reference readings

`extGamma_refReading` (in `ExtGammaMain.lean`, from the lemmas of `ExtGammaLeaves.lean`) gives, for every family member and every `ω` with `LiftsPhiAdd`, a smooth invariant 2-form `Γ` on the core
cover together with extensions `Γh`, `dΓh`, `Dh` to `ℝ³ × Y` of `Γ`, `dΓ` and `ω − φ_core^TN − dΓ`, whose readings in the
reference charts `refChart'` of the shell `[r_c/2, 2r_c]` are `RefReading`s with bounds `r_c·err`, `err`, `|τ₀|r_c·err`
(`err = Cε log(1/ε)`; three scaled derivatives each).  `extGamma_pointRef_of_leaf` (below) is the statement of the
lemma `ShellReduce.extGamma_pointRef`, obtained by three applications of `pointRef_of_refReading`.
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- **Reference-reading form of `extGamma_pointRef`** (stated for the unwrapped end chart and
localised readings). For `N ≥ N₀`, every family `F` and every `ω` lifting `φ_add` on
`{g_s r_Y ≥ r_c/2}`: a smooth `coreGroup`-invariant 2-form `Γ` on the core cover such that, for every shell centre `q` and
scale `s ≤ max(g_s, g_s r_Y(q))`, the reading of `φ_prod` (extended: `phiProdX`) in `refChart' q s` is a reference reading
(`RefPhi`) and the readings of `Γ`, `dΓ`, `ω − φ_core^TN − dΓ` agree, at the points of the chart over `{r_c/2 ≤ g_s r_Y}`, with
functions of norm `≤ r_c·err`, `err`, `|τ₀|r_c·err` (`RefOmLoc`). Proved in `ExtGammaMain.lean` from the lemmas of
`ExtGammaLeaves.lean`. -/
theorem extGamma_refReading {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hF : ∀ N, HasPaperCurvature (Is N)) (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (C N₀ A₀ : ℝ), 0 ≤ C ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ WT : Fin 3 → TauCeti.RoughForm 𝓘(ℝ, E4) (Is N).AH.Y ℝ 2, IsTNTriple (Is N).AH WT →
      ∀ (F : Fam) (om : TauCeti.RoughForm 𝓘₇ (CoreCover (Is N).P (Is N).AH) ℝ 3),
      LiftsPhiAdd (Is N) F (Scales.rc (Is N).P / 2) om →
      ∃ Γ : TauCeti.RoughForm 𝓘₇ (CoreCover (Is N).P (Is N).AH) ℝ 2,
        TauCeti.IsSmoothForm 𝓘₇ ∞ Γ ∧
        (∀ (g : coreGroup) (q : CoreCover (Is N).P (Is N).AH),
          atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇
            (fun q' : CoreCover (Is N).P (Is N).AH ↦ g • q') Γ) q = atPoint Γ q) ∧
        ∀ (q : CoreCover (Is N).P (Is N).AH) (s : ℝ), 0 < s →
          Scales.rc (Is N).P / 2 ≤ (Is N).P.gs * (Is N).AH.r q.1.2 →
          (Is N).P.gs * (Is N).AH.r q.1.2 ≤ 2 * Scales.rc (Is N).P →
          s ≤ max (Is N).P.gs ((Is N).P.gs * (Is N).AH.r q.1.2) →
          RefPhi (phiProdX (Is N).P (Is N).AH) (refChart' (Is N).P (Is N).AH q.1 s) s A₀ ∧
          RefOmLoc (coreCoverOpens (Is N).P (Is N).AH) (shellSet (Is N)) Γ
            (refChart' (Is N).P (Is N).AH q.1 s) s
            (Scales.rc (Is N).P * (C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P))) 3 ∧
          RefOmLoc (coreCoverOpens (Is N).P (Is N).AH) (shellSet (Is N))
            (fun q ↦ atPoint (k := 3) (TauCeti.mextDeriv Γ) q) (refChart' (Is N).P (Is N).AH q.1 s) s
            (C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) 3 ∧
          RefOmLoc (coreCoverOpens (Is N).P (Is N).AH) (shellSet (Is N))
            (fun q ↦ (atPoint om q - atPoint (phiCoreTN (Is N) WT F) q -
              atPoint (k := 3) (TauCeti.mextDeriv Γ) q : Alt 3)) (refChart' (Is N).P (Is N).AH q.1 s) s
            (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P *
              (C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P))) 3 :=
  extGamma_refReading_main hI hF hY

/-- **`extGamma_pointRef`, reduced to `extGamma_refReading`** (same statement as the lemma in `ShellReduce.lean`;
`ShellReduce.extGamma_pointRef` should become `:= extGamma_pointRef_of_leaf hI hF hY`). -/
theorem extGamma_pointRef_of_leaf {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hF : ∀ N, HasPaperCurvature (Is N)) (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (C N₀ : ℝ) (A₀ : ℝ → ℝ), 0 ≤ C ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ WT : Fin 3 → TauCeti.RoughForm 𝓘(ℝ, E4) (Is N).AH.Y ℝ 2, IsTNTriple (Is N).AH WT →
      ∀ (F : Fam) (om : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover (Is N).P (Is N).AH) ℝ 3),
      LiftsPhiAdd (Is N) F (Scales.rc (Is N).P / 2) om →
      ∃ Γ : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover (Is N).P (Is N).AH) ℝ 2,
        TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ Γ ∧
        (∀ (g : coreGroup) (q : CoreCover (Is N).P (Is N).AH),
          atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7)
            (fun q' : CoreCover (Is N).P (Is N).AH ↦ g • q') Γ) q = atPoint Γ q) ∧
        ∀ (Φ : E7 → CoreCover (Is N).P (Is N).AH) (s A : ℝ),
          CoreAdm (Is N) (Scales.rc (Is N).P / 2) (2 * Scales.rc (Is N).P) Φ s A →
          PointRef (phiProd (Is N).P (Is N).AH) Γ Φ s (A₀ A)
            (Scales.rc (Is N).P * (C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P))) 3 ∧
          PointRef (phiProd (Is N).P (Is N).AH) (fun q ↦ atPoint (k := 3) (TauCeti.mextDeriv Γ) q) Φ s (A₀ A)
            (C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) 3 ∧
          PointRef (phiProd (Is N).P (Is N).AH)
            (fun q ↦ (atPoint om q - atPoint (phiCoreTN (Is N) WT F) q -
              atPoint (k := 3) (TauCeti.mextDeriv Γ) q : Alt 3)) Φ s (A₀ A)
            (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P *
              (C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P))) 3 := by
  obtain ⟨C, N₀, A₀', hC, h⟩ := extGamma_refReading hI hF hY
  refine ⟨C, N₀, fun _ ↦ A₀', hC, fun N hN WT hWT F om hom ↦ ?_⟩
  obtain ⟨Γ, hΓs, hΓi, h5⟩ := h N hN WT hWT F om hom
  have hφ : ∀ q : CoreCover (Is N).P (Is N).AH,
      phiProd (Is N).P (Is N).AH q = phiProdX (Is N).P (Is N).AH q.1 := fun q ↦ phiProd_eq_X _ _ q
  have hS : ∀ q : CoreCover (Is N).P (Is N).AH, Scales.rc (Is N).P / 2 ≤ (Is N).P.gs * (Is N).AH.r q.1.2 →
      (Is N).P.gs * (Is N).AH.r q.1.2 ≤ 2 * Scales.rc (Is N).P → q ∈ shellSet (Is N) := fun q h1 _ ↦ h1
  refine ⟨Γ, hΓs, hΓi, fun Φ s A hadm ↦ ⟨?_, ?_, ?_⟩⟩
  · exact pointRef_of_refLoc (Is N) _ Γ hφ _ hS Φ s A _ _ 3 hadm
      (fun q hlo hhi hs' ↦ ⟨(h5 q s hadm.1 hlo hhi hs').1, (h5 q s hadm.1 hlo hhi hs').2.1⟩)
  · exact pointRef_of_refLoc (Is N) _ _ hφ _ hS Φ s A _ _ 3 hadm
      (fun q hlo hhi hs' ↦ ⟨(h5 q s hadm.1 hlo hhi hs').1, (h5 q s hadm.1 hlo hhi hs').2.2.1⟩)
  · exact pointRef_of_refLoc (Is N) _ _ hφ _ hS Φ s A _ _ 3 hadm
      (fun q hlo hhi hs' ↦ ⟨(h5 q s hadm.1 hlo hhi hs').1, (h5 q s hadm.1 hlo hhi hs').2.2.2⟩)

end Approx
end EinsteinSmallDiameter
