import EinsteinSmallDiameter.Existence.BlowupHyps
import EinsteinSmallDiameter.Existence.PackageSpaces
import EinsteinSmallDiameter.Existence.PackageFieldsAux
import EinsteinSmallDiameter.Existence.PackageFieldsIdentity
import EinsteinSmallDiameter.Existence.PackageSplit1Aux
import EinsteinSmallDiameter.Existence.PackageSplit1AuxM
import EinsteinSmallDiameter.Existence.PackageSplit1AuxW
import EinsteinSmallDiameter.Existence.PackageSplit1AuxP
import EinsteinSmallDiameter.Existence.PackageSplit1AuxC2
import EinsteinSmallDiameter.Existence.PackageSplit1AuxC6
import EinsteinSmallDiameter.Existence.PackageSplit1AuxC8
import EinsteinSmallDiameter.Existence.PackageSplit1AuxN3
import EinsteinSmallDiameter.Existence.PackageSplitStokes4
import EinsteinSmallDiameter.Existence.PackageSplitJet2
import EinsteinSmallDiameter.Existence.PackageSplitJet7

/-!
# Non-linear split, part 1: the lemmas behind `P_data`, `mu_data`, `noether_data` (`PackageFields.lean`)

All statements are on the Hölder spaces of `PackageSpaces.lean` (`Spaces`), with
`wN = weightedNorm 0 δ 1` (`C^{0,α}_{δ;1}`) and `‖·‖` the norms of `X`, `𝔙`, `Y`. Uniform constants are stated
before `∀ᶠ i`, member-dependent ones after `∀ S`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-! ### `P : X → Y` (one member) -/

/-- **Lemma. `‖P_φη‖_{C^{0,α}_{δ;1}} ≤ C‖η‖_X`** (member-dependent `C`). Proof plan:
chart readings (`chartReading_mextDeriv`, `fderiv_Theta_pullAlt`), `HolderBall` product and derivative
bounds; `τ₀ρΘ'η` is bounded by `|τ₀|L_b‖η‖` (the scales assumption). -/
theorem P_wnorm (H : L2Hyps D α δ) (i : ℕ) (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : S.X, (H.G.atlas i).weightedNorm 0 δ 1 ((D i).P (S.toForm η)) ≠ ⊤ ∧
      ((H.G.atlas i).weightedNorm 0 δ 1 ((D i).P (S.toForm η))).toReal ≤ C * ‖η‖ :=
  gh_P_wnorm H i S

/-- **Lemma. `‖τ₀ d(Θ'η)‖_{C^{0,α}_{δ;1}} ≤ C‖η‖_X`** (member-dependent `C`; uses
`ρ|∇φ|` bounded, the bounded-geometry assumption, and `C^{1,α}` of `η` in the charts). -/
theorem dThetaP_wnorm (H : L2Hyps D α δ) (i : ℕ) (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : S.X,
      (H.G.atlas i).weightedNorm 0 δ 1 (-(D i).τ₀ • (D i).dThetaPrime (S.toForm η)) ≠ ⊤ ∧
      ((H.G.atlas i).weightedNorm 0 δ 1 (-(D i).τ₀ • (D i).dThetaPrime (S.toForm η))).toReal ≤
        C * ‖η‖ :=
  gh_dThetaP_wnorm H i S

/-- **Lemma. `d(Pη) = -τ₀d(Θ'η)` weakly** for `η ∈ C¹`: `Pη = dη - τ₀Θ'η`, the weak `d`
of `dη` is `0` (`HasWeakExtDerivOn.weak_zero`), `Θ'η` is `C¹` so its `d` is classical
(`hasWeakExtDerivOn_extDeriv`, `chartReading_mextDeriv`); additivity of weak derivatives. -/
theorem P_weak (H : L2Hyps D α δ) (i : ℕ) (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) (η : S.X) :
    (H.G.atlas i).HasWeakExtDeriv ((D i).P (S.toForm η))
      (-(D i).τ₀ • (D i).dThetaPrime (S.toForm η)) :=
  gh_weak_sub (H.G.atlas i) (S.toForm η) (ofPt fun x => (fderiv ℝ Theta (atPoint (k := 3) (D i).φ x)
      (atPoint (k := 3) (S.toForm η) x) : Alt 4)) (D i).τ₀ (S.c1X η)
    (gh_dTheta_smooth (D i).φ (S.toForm η) (D i).smooth (S.c1X η) (D i).positive)

/-- **Lemma. `|τ₀|⁻¹|π_K(Pη)| ≤ C‖η‖`** (member-dependent): `D.piK4_bound'`
(`SpacesIntegrals.lean`) with the bound of `P_wnorm`. -/
theorem piK4_P_bound (H : L2Hyps D α δ) (i : ℕ) (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : S.X, ‖(D i).piK4 (H.κ i) ((D i).P (S.toForm η))‖ ≤ C * ‖η‖ := by
  obtain ⟨CP, hCP, hP⟩ := P_wnorm H i S
  obtain ⟨C, hC, hpi⟩ := (D i).piK4_bound' (H.G.atlas i) H.G.c₀_pos δ (H.κ i) (H.kernel.smooth i)
  refine ⟨C.toReal * CP, by positivity, fun η => ?_⟩
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hC (hP η).1) (hpi _ (hP η).1)
  rw [ENNReal.toReal_mul] at h
  have h2 : ‖(D i).piK4 (H.κ i) ((D i).P (S.toForm η))‖ ≤
      C.toReal * ((H.G.atlas i).weightedNorm 0 δ 1 ((D i).P (S.toForm η))).toReal := by
    simpa using h
  calc _ ≤ _ := h2
    _ ≤ C.toReal * (CP * ‖η‖) := by
        gcongr
        exact (hP η).2
    _ = _ := by ring

/-! ### `μ : 𝔙 → Y` (uniform) -/

/-- **Lemma. Additivity of `μ_φ` on `𝔙`** (`V, u ∈ C¹`: `TauCeti.mextDeriv_add` needs
differentiability, supplied by `S.c1V`; `interior` and `fun_smul` are additive). -/
theorem muGen_add_S (H : L2Hyps D α δ) (i : ℕ) (S : Spaces (D i) (H.G.atlas i) δ (H.κ i))
    (v w : S.V) : muGen (D i).φ (S.toVF (v + w)) (S.toFn (v + w)) =
      muGen (D i).φ (S.toVF v) (S.toFn v) + muGen (D i).φ (S.toVF w) (S.toFn w) := by
  have h1 := S.c1V v
  have h2 := S.c1V w
  rw [map_add, map_add]
  exact gh_muGen_add (D i).φ (D i).smooth (D i).positive (S.toVF v) (S.toVF w) (S.toFn v)
    (S.toFn w) h1.1 h1.2 h2.1 h2.2

/-- **Lemma. Homogeneity of `μ_φ`** (`TauCeti.mextDeriv_smul`, unconditional). -/
theorem muGen_smul_S (H : L2Hyps D α δ) (i : ℕ) (S : Spaces (D i) (H.G.atlas i) δ (H.κ i))
    (c : ℝ) (v : S.V) : muGen (D i).φ (S.toVF (c • v)) (S.toFn (c • v)) =
      c • muGen (D i).φ (S.toVF v) (S.toFn v) := by
  rw [map_smul, map_smul]
  exact gh_muGen_smul (D i).φ (S.toVF v) (S.toFn v) c

/-- **Lemma. Uniform bound `‖μ(V,u)‖_{C^{0,α}_{δ;1}} ≤ C_μ‖(V,u)‖`** (the bounded-geometry assumption, (N1)-(N4); `μ = d(ι_Vψ + uφ)`, `ρ|∇φ|, ρ|∇ψ|` bounded uniformly). -/
theorem mu_wnorm (H : L2Hyps D α δ) : ∃ Cμ : ℝ, 0 ≤ Cμ ∧ ∀ᶠ i in atTop,
    ∀ (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) (v : S.V),
      (H.G.atlas i).weightedNorm 0 δ 1 (muGen (D i).φ (S.toVF v) (S.toFn v)) ≠ ⊤ ∧
      ((H.G.atlas i).weightedNorm 0 δ 1 (muGen (D i).φ (S.toVF v) (S.toFn v))).toReal ≤
        Cμ * ‖v‖ := by
  obtain ⟨Cμ, hC, h⟩ := gh_mu_wnorm H
  exact ⟨Cμ, hC, Filter.Eventually.of_forall fun i S v => h i S v⟩

/-- **Lemma. `dμ = 0` weakly** (`μ` is the `d` of a `C¹` form; `HasWeakExtDerivOn.weak_zero`). -/
theorem mu_weak (H : L2Hyps D α δ) (i : ℕ) (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) (v : S.V) :
    (H.G.atlas i).HasWeakExtDeriv (muGen (D i).φ (S.toVF v) (S.toFn v))
      (0 : TauCeti.RoughForm 𝓘₇ (D i).M ℝ 5) := by
  have h1 := S.c1V v
  exact gh_weak_zero_C1 (H.G.atlas i) _
    (gh_F_smooth (D i).φ (D i).smooth (D i).positive (S.toVF v) (S.toFn v) h1.1 h1.2)

/-- **Lemma. Uniform bound `|τ₀|⁻¹|π_K(μ)| ≤ C_k‖(V,u)‖`** (Stokes
`π_K(μ)_a = ∫ dκ_a ∧ (ι_Vψ + uφ)/vol` for `C¹` forms
(`TauCeti.integralTopForm_mextDeriv_eq_zero_of_disjoint_boundary`), the approximate-kernel assumption, (d)
(`H.kernel.C₁`), `|ι_Vψ + uφ| ≤ C w_δ ‖(V,u)‖`). -/
theorem piK4_mu_bound (H : L2Hyps D α δ) : ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ᶠ i in atTop,
    ∀ (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) (v : S.V),
      ‖(D i).piK4 (H.κ i) (muGen (D i).φ (S.toVF v) (S.toFn v))‖ ≤ Ck * ‖v‖ :=
  ps_piK4_mu_bound H

/-! ### `B` and `𝔻` (uniform) -/

/-- **Lemma.** `noetherForm` is additive in `(f, df)` (pointwise: `wedge`, `topRatio`,
`basisForm` are linear; `atPoint` of a sum). -/
theorem noetherForm_add' {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]
    (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (τ₀ : ℝ) (f g : TauCeti.RoughForm 𝓘₇ M ℝ 4)
    (df dg : TauCeti.RoughForm 𝓘₇ M ℝ 5) :
    noetherForm φ τ₀ (f + g) (df + dg) = noetherForm φ τ₀ f df + noetherForm φ τ₀ g dg :=
  gh_noetherForm_add φ τ₀ f g df dg

/-- **Lemma.** `noetherForm` is homogeneous in `(f, df)`. -/
theorem noetherForm_smul' {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]
    (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (τ₀ c : ℝ) (f : TauCeti.RoughForm 𝓘₇ M ℝ 4)
    (df : TauCeti.RoughForm 𝓘₇ M ℝ 5) :
    noetherForm φ τ₀ (c • f) (c • df) = c • noetherForm φ τ₀ f df :=
  gh_noetherForm_smul φ τ₀ c f df

/-- **Lemma.** `diracForm` is additive and homogeneous on `𝔙` (from `muGen_add_S`,
`muGen_smul_S`; `diracForm` is linear in `μ`). -/
theorem diracForm_lin_S (H : L2Hyps D α δ) (i : ℕ) (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) :
    (∀ v w : S.V, diracForm (D i).φ (S.toVF (v + w)) (S.toFn (v + w)) =
      diracForm (D i).φ (S.toVF v) (S.toFn v) + diracForm (D i).φ (S.toVF w) (S.toFn w)) ∧
    (∀ (c : ℝ) (v : S.V), diracForm (D i).φ (S.toVF (c • v)) (S.toFn (c • v)) =
      c • diracForm (D i).φ (S.toVF v) (S.toFn v)) := by
  refine ⟨fun v w => gh_diracForm_add (D i).φ (S.toVF v) (S.toVF (v + w)) (S.toVF w) (S.toFn v)
    (S.toFn (v + w)) (S.toFn w) (muGen_add_S H i S v w), fun c v => ?_⟩
  have := gh_diracForm_smul (D i).φ (S.toVF v) (S.toFn v) c
  rw [map_smul, map_smul]
  exact this

/-- **Lemma. Uniform `‖τ₀⁻¹B_φ(f)/vol‖ ≤ C_B‖f‖_Y`** (`B(f)(Z) = -(ι_Zφ)∧df + τ₀(ι_Zψ)∧f + (ι_ZT₁)∧f`, (N2), the torsion assumption). -/
theorem noether_wnorm (H : L2Hyps D α δ) : ∃ CB : ℝ, 0 ≤ CB ∧ ∀ᶠ i in atTop,
    ∀ (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) (f : S.Y),
      (H.G.atlas i).weightedNorm 0 δ 1 (noetherForm (D i).φ (D i).τ₀ (S.toForm4 f) (S.dY f)) ≠ ⊤ ∧
      ((H.G.atlas i).weightedNorm 0 δ 1
        (noetherForm (D i).φ (D i).τ₀ (S.toForm4 f) (S.dY f))).toReal ≤ CB * ‖f‖ :=
  hd_noether_wnorm H

/-- **Lemma. `𝔻_φ : 𝔙 → W` is bounded** (member-dependent constant suffices). -/
theorem dirac_wnorm (H : L2Hyps D α δ) (i : ℕ) (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) :
    (∀ v : S.V, (H.G.atlas i).weightedNorm 0 δ 1 (diracForm (D i).φ (S.toVF v) (S.toFn v)) ≠ ⊤) ∧
    ∃ CD : ℝ, ∀ v : S.V,
      ((H.G.atlas i).weightedNorm 0 δ 1 (diracForm (D i).φ (S.toVF v) (S.toFn v))).toReal ≤ CD * ‖v‖ := by
  obtain ⟨CD, -, h⟩ := gh_dirac_wnorm H
  exact ⟨fun v => (h i S v).1, CD, fun v => (h i S v).2⟩

/-- **Lemma. `‖B(μv) - 𝔻v‖ ≤ ε‖v‖`, `ε → 0`** (the Dirac lemma, (iv), for `C¹` pairs:
`SolvJetAux.noether_mu'` is pointwise; `dY(μv) = 0` by `S.weakY`, `mu_weak` and
`hasWeakExtDeriv_unique`; then `|τ₀|⁻¹‖ι T₁ ∧ μ‖ ≤ Cε₂‖μ‖ ≤ Cε₂C_μ‖v‖` with `ε₂` of `H.torsion`). -/
theorem noether_mu_bound (H : L2Hyps D α δ) : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ i in atTop,
    ∀ (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) (μ : S.V →L[ℝ] S.Y),
      (∀ v, S.toForm4 (μ v) = muGen (D i).φ (S.toVF v) (S.toFn v)) →
      ∀ v : S.V, ((H.G.atlas i).weightedNorm 0 δ 1
        (noetherForm (D i).φ (D i).τ₀ (S.toForm4 (μ v)) (S.dY (μ v)) -
          diracForm (D i).φ (S.toVF v) (S.toFn v))).toReal ≤ ε i * ‖v‖ :=
  hj_noether_mu_bound H

/-- **Lemma. `‖B(Pη)‖ ≤ ε‖η‖`, `ε → 0`** (the lemma on B and P for `C¹` forms with
`dY(Pη) = -τ₀dΘ'η` (`P_weak`, uniqueness): `τ₀⁻¹B(Pη) = -ιη∧T₂ - τ₀⁻¹ιdη∧T₁`, a first-jet identity
(derivative of `lem_identity_C1`); then `‖T₂‖_{C^{0,α}_{0;1}} ≤ Cε₂`, `|τ₀|⁻¹‖T₁‖ ≤ ε₂`, (N2)). -/
theorem noether_P_bound (H : L2Hyps D α δ) : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ i in atTop,
    ∀ (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) (P : S.X →L[ℝ] S.Y),
      (∀ η, S.toForm4 (P η) = (D i).P (S.toForm η)) →
      ∀ η : S.X, ((H.G.atlas i).weightedNorm 0 δ 1
        (noetherForm (D i).φ (D i).τ₀ (S.toForm4 (P η)) (S.dY (P η)))).toReal ≤ ε i * ‖η‖ :=
  hj_noether_P_bound H

end Existence
end EinsteinSmallDiameter
