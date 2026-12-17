import EinsteinSmallDiameter.Existence.SolvInstOps
import EinsteinSmallDiameter.Existence.SolvInstOpsAux3
import EinsteinSmallDiameter.Existence.SolvInstOpsAux4
import EinsteinSmallDiameter.Existence.SolvInstOpsAux7
import EinsteinSmallDiameter.Existence.SolvInstOpsAux10

/-!
# The extended operators one by one (split of `exists_solvOps`)

`exists_solvOps` (`SolvInstOps.lean`) asks for fourteen bounded extensions at once. Here each is a
separate lemma, and `exists_solvOps'` assembles `SolvOps D` from them.

**Route.** The generic layer is in
`SolvInstOpsAux.lean` / `SolvInstOpsAux2.lean` (weak forms `IsWeakOp`, closed-graph extension
`exists_clm_form`/`exists_clm_vec`, pointwise maps `isWeakOp_pt`, `d` via Stokes `isWeakOp_d`);
`solvOps_P` and `solvOps_star31` are derived from it in `SolvInstOpsAux3.lean`; the other operators
are derived in `SolvInstOpsAux4.lean`, `SolvInstOpsAux6.lean`, `SolvInstOpsAux7.lean`.

Alternative proof pattern: a linear operator `L` on smooth sections which, in the charts and frames of
the square chart partitions `formSCP`/`vecSCP`, is a matrix of differential operators of order `≤ m`
with smooth coefficients, satisfies `‖smH (L w)‖_{H^s} ≤ C ‖smH w‖_{H^{s+m}}` on smooth `w`
(localisation `SquareChartPartition.localization`, Bessel-potential bounds of multiplication by
compactly supported smooth functions and of `∂_j`); smooth classes are dense
(`TauCeti` density of test sections in `sobolevSpace`), so `L` extends uniquely
(`ContinuousLinearMap.extend` along the dense inclusion). Orders: `P, dP, 𝔤*, 𝔤*𝖳, 𝔞, μ, d*, 𝔤`
(`H¹ → L²`), `𝔤` (`H² → H¹`), `d` (`L² → H⁻¹`), `B`, `⋆` (order 0), `∫` (`L² → ℝ`, Cauchy–Schwarz).
-/

open scoped Manifold ContDiff
open Bundle TauCeti

set_option warn.classDefReducibility false

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

variable (D : G2Datum)

/-- `P_φ : H¹(Λ³) → L²(Λ⁴)` (first order). -/
theorem solvOps_P : ∃ P : HF D.toSevenManifold 3 1 →L[ℝ] HF D.toSevenManifold 4 0,
    ∀ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w → P (smH _ 3 1 w) = smH _ 4 0 (D.P w) :=
  SolvOpsAux.solvOps_P_derived D

/-- `d ∘ P_φ : H¹(Λ³) → L²(Λ⁵)` (first order: `d(Pη) = -τ₀ d(Θ'η)`). -/
theorem solvOps_dP : ∃ dP : HF D.toSevenManifold 3 1 →L[ℝ] HF D.toSevenManifold 5 0,
    ∀ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      dP (smH _ 3 1 w) = smH _ 5 0 (TauCeti.mextDeriv (D.P w)) :=
  SolvOpsAux.solvOps_dP_derived D

/-- `𝔤*_φ : H¹(Λ³) → L²(Λ¹)` (first order). -/
theorem solvOps_gauge : ∃ g : HF D.toSevenManifold 3 1 →L[ℝ] HF D.toSevenManifold 1 0,
    ∀ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w → g (smH _ 3 1 w) = smH _ 1 0 (gaugeForm1 D.φ w) :=
  SolvOpsAux.solvOps_gauge_derived D

/-- `𝔤*_φ ∘ 𝖳_φ : H¹(Λ³) → L²(Λ¹)` (first order). -/
theorem solvOps_gaugeT : ∃ g : HF D.toSevenManifold 3 1 →L[ℝ] HF D.toSevenManifold 1 0,
    ∀ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      g (smH _ 3 1 w) = smH _ 1 0 (gaugeForm1 D.φ (opTForm D.φ w)) :=
  SolvOpsAux.solvOps_gaugeT_derived D

/-- `𝔞 : H¹(Λ³) → L²(Λ¹)` (first order). -/
theorem solvOps_a : ∃ a : HF D.toSevenManifold 3 1 →L[ℝ] HF D.toSevenManifold 1 0,
    ∀ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w → a (smH _ 3 1 w) = smH _ 1 0 (aForm D w) :=
  SolvOpsAux.solvOps_a_derived D

/-- Weak `d : L²(Λ⁴) → H⁻¹(Λ⁵)`. -/
theorem solvOps_d4 : ∃ d4 : HF D.toSevenManifold 4 0 →L[ℝ] HF D.toSevenManifold 5 (-1),
    ∀ f, TauCeti.IsSmoothForm 𝓘₇ ∞ f →
      d4 (smH _ 4 0 f) = smH _ 5 (-1) (TauCeti.mextDeriv f) :=
  SolvOpsAux.solvOps_d4_derived D

/-- `μ_φ : H¹(TM) × H¹ → L²(Λ⁴)` (first order). -/
theorem solvOps_mu : ∃ mu : HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1 →L[ℝ]
    HF D.toSevenManifold 4 0, ∀ V u, SmoothVF D.toSevenManifold V → ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u →
      mu (smV _ 1 V, smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u)) = smH _ 4 0 (muGen D.φ V u) :=
  SolvOpsAux.solvOps_mu_derived D

/-- `V ↦ d*V♭ : H¹(TM) → L²` (first order). -/
theorem solvOps_dstar : ∃ ds : HVF D.toSevenManifold 1 →L[ℝ] HF D.toSevenManifold 0 0,
    ∀ V, SmoothVF D.toSevenManifold V → ds (smV _ 1 V) =
      smH _ 0 0 (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ V))) :=
  SolvOpsAux.solvOps_dstar_derived D

/-- `u ↦ ∫u dμ : H¹ → ℝ` (bounded already on `L²`). -/
theorem solvOps_intU : ∃ I : HF D.toSevenManifold 0 1 →L[ℝ] ℝ,
    ∀ u, ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u →
      I (smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u)) = D.intU u :=
  SolvOpsAux.solvOps_intU_derived D

/-- `(f, g) ↦ τ₀⁻¹B_φ(f; g)/vol : L²(Λ⁴) × L²(Λ⁵) → L²(Λ¹)` (order 0 in both). -/
theorem solvOps_B : ∃ B : HF D.toSevenManifold 4 0 × HF D.toSevenManifold 5 0 →L[ℝ]
    HF D.toSevenManifold 1 0, ∀ f, TauCeti.IsSmoothForm 𝓘₇ ∞ f →
      B (smH _ 4 0 f, smH _ 5 0 (TauCeti.mextDeriv f)) =
        smH _ 1 0 (noetherForm D.φ D.τ₀ f (TauCeti.mextDeriv f)) :=
  SolvOpsAux.solvOps_B_derived D

/-- `(𝔻⁽ˢ⁾, d*) : H¹(TM) × H¹ → L²(Λ¹) × L²` for every `s` (first order). -/
theorem solvOps_dirac : ∃ dirac : ℝ → (HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1 →L[ℝ]
    HF D.toSevenManifold 1 0 × HF D.toSevenManifold 0 0),
    ∀ s V u, SmoothVF D.toSevenManifold V → ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u →
      dirac s (smV _ 1 V, smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u)) =
        (smH _ 1 0 (diracS D s V u),
          smH _ 0 0 (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ V)))) :=
  SolvOpsAux.solvOps_dirac_derived D

/-- `𝔤_φ : H¹(TM) → L²(Λ³)` (first order). -/
theorem solvOps_gmap : ∃ g : HVF D.toSevenManifold 1 →L[ℝ] HF D.toSevenManifold 3 0,
    ∀ V, SmoothVF D.toSevenManifold V → g (smV _ 1 V) = smH _ 3 0 (D.gaugeMap V) :=
  SolvOpsAux.solvOps_gmap_derived D

/-- `𝔤_φ : H²(TM) → H¹(Λ³)` (first order, one level up). -/
theorem solvOps_gmap2 : ∃ g : HVF D.toSevenManifold 2 →L[ℝ] HF D.toSevenManifold 3 1,
    ∀ V, SmoothVF D.toSevenManifold V → g (smV _ 2 V) = smH _ 3 1 (D.gaugeMap V) :=
  SolvOpsAux.solvOps_gmap2_derived D

/-- `⋆_φ : H¹(Λ³) → H¹(Λ⁴)`
(order 0). -/
theorem solvOps_star31 : ∃ st : HF D.toSevenManifold 3 1 →L[ℝ] HF D.toSevenManifold 4 1,
    ∀ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      st (smH _ 3 1 w) = smH _ 4 1 (fun x => starφ (D.φ x) three_add_four (w x)) :=
  SolvOpsAux.solvOps_star31_derived D

/-- `solvOps_B` together with the values of `B` on independent smooth arguments
(`SolvOps.B_sm2`; `sdo_noether_eq` holds for an arbitrary second argument). -/
theorem solvOps_B2 : ∃ B : HF D.toSevenManifold 4 0 × HF D.toSevenManifold 5 0 →L[ℝ]
    HF D.toSevenManifold 1 0, (∀ f, TauCeti.IsSmoothForm 𝓘₇ ∞ f →
      B (smH _ 4 0 f, smH _ 5 0 (TauCeti.mextDeriv f)) =
        smH _ 1 0 (noetherForm D.φ D.τ₀ f (TauCeti.mextDeriv f))) ∧
    ∀ f g, TauCeti.IsSmoothForm 𝓘₇ ∞ f → TauCeti.IsSmoothForm 𝓘₇ ∞ g →
      B (smH _ 4 0 f, smH _ 5 0 g) = smH _ 1 0 (noetherForm D.φ D.τ₀ f g) := by
  have hA1 := SolvOpsAux.smoothHom_form (SolvOpsAux.sdoB1 D) (SolvOpsAux.sdoB1_smooth D)
  have hA2 := SolvOpsAux.smoothHom_form (SolvOpsAux.sdoB2 D) (SolvOpsAux.sdoB2_smooth D)
  have hw1 := SolvOpsAux.isWeakOp_pt hA1
  have hw2 := SolvOpsAux.isWeakOp_pt hA2
  obtain ⟨T1, hT1⟩ := SolvOpsAux.exists_clm_form hw1 (s := 0) (s' := 0) (by norm_num)
  obtain ⟨T2, hT2⟩ := SolvOpsAux.exists_clm_form hw2 (s := 0) (s' := 0) (by norm_num)
  have key : ∀ f g, TauCeti.IsSmoothForm 𝓘₇ ∞ f → TauCeti.IsSmoothForm 𝓘₇ ∞ g →
      (T1.coprod T2) (smH _ 4 0 f, smH _ 5 0 g) = smH _ 1 0 (noetherForm D.φ D.τ₀ f g) := by
    intro f g hf hg
    rw [ContinuousLinearMap.coprod_apply, hT1 f hf, hT2 g hg]
    rw [← SolvOpsAux.smH_add D.toSevenManifold 0 _ _ (SolvOpsAux.sdoB1_smooth D f hf)
      (SolvOpsAux.sdoB2_smooth D g hg)]
    exact congrArg (smH D.toSevenManifold 1 0)
      (funext fun x => (SolvOpsAux.sdo_noether_eq D f g x).symm)
  exact ⟨T1.coprod T2, fun f hf => key f _ hf
    (SolvOpsAux.isSmoothForm_mextDeriv' (D := D.toSevenManifold) hf), key⟩

/-- **The extensions exist** (`exists_solvOps`). -/
theorem exists_solvOps' : Nonempty (SolvOps D) := by
  obtain ⟨P, hP⟩ := solvOps_P D
  obtain ⟨dP, hdP⟩ := solvOps_dP D
  obtain ⟨g, hg⟩ := solvOps_gauge D
  obtain ⟨gT, hgT⟩ := solvOps_gaugeT D
  obtain ⟨a, ha⟩ := solvOps_a D
  obtain ⟨d4, hd4⟩ := solvOps_d4 D
  obtain ⟨mu, hmu⟩ := solvOps_mu D
  obtain ⟨ds, hds⟩ := solvOps_dstar D
  obtain ⟨I, hI⟩ := solvOps_intU D
  obtain ⟨B, hB, hB2⟩ := solvOps_B2 D
  obtain ⟨di, hdi⟩ := solvOps_dirac D
  obtain ⟨gm, hgm⟩ := solvOps_gmap D
  obtain ⟨gm2, hgm2⟩ := solvOps_gmap2 D
  obtain ⟨st, hst⟩ := solvOps_star31 D
  exact ⟨⟨P, hP, dP, hdP, g, hg, gT, hgT, a, ha, d4, hd4, mu, hmu, ds, hds, I, hI, B, hB, di, hdi,
    gm, hgm, gm2, hgm2, st, hst, hB2⟩⟩

end Existence
end EinsteinSmallDiameter
