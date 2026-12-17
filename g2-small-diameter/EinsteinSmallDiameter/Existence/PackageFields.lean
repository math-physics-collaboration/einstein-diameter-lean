import EinsteinSmallDiameter.Existence.UniformEstimates
import EinsteinSmallDiameter.Existence.SolvInterface
import EinsteinSmallDiameter.Existence.SolvSmooth
import EinsteinSmallDiameter.Existence.Regularity
import EinsteinSmallDiameter.Existence.WeightedNorm
import EinsteinSmallDiameter.Existence.PackageFieldsAux
import EinsteinSmallDiameter.Existence.SpacesWeighted
import EinsteinSmallDiameter.Existence.AdmPair
import EinsteinSmallDiameter.Existence.PackageSplit2

/-!
# The fields of the analytic package from the hypotheses, and the top theorem of L2

For each member, `exists_spaces` gives the spaces `S i : Spaces (D i) (G.atlas i) δ (κ i)`; the
lemmas below produce, on these spaces, every field of `AnalyticPackageS` (the
variant of the package of `SolvInterface.lean`), with uniform constants:

| field(s) | lemma | result |
|---|---|---|
| `P`, `hP` | `exists_P` | `P : X → Y` bounded |
| `μ`, `hμ`, `hπμ` | `exists_mu` | the approximate-kernel assumption, (d), Stokes |
| `B`, `𝔻`, `hB`, `hBμ`, `hBP` | `exists_noether` | the Noether identity, the Dirac lemma, (iv), the lemma on B and P |
| `hcor` | `hcor_of_ED` (from `thm_ED`, `reduced_ineq`, `corED_abstract`) | the corollary of the uniform estimates |
| `hEg` | `hEg_of_Eg` (from `thm_Eg`) | the uniform estimate for the gauge pairs `(V,u)` |
| `N`, `e`, `δ`, `Lq`, `hN0`, `hNlip`, `hN`, `he` | `exists_nonlinear` | the Θ lemma |
| `hmult`, `θ` | `multiplier_bound` | the identity lemma for positive three-forms |
| `Csup`, `hsup` | `sup_bound` | (N3) |
| `Sm`, `Dm`, `hsolv`, `h0`, `hND` | `smooth_data` (from `SolvSmooth`) | the solvability proposition |
| `Regular` | `regular_on_spaces` (proved from `regularity`) | the regularity lemma |

`eventually_package` assembles them (an assembly lemma: pure bookkeeping); the top theorem
`existence_main` is proved from it.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set MeasureTheory

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- The loss `W_δ = (L_b/g_s)^{|δ|}` of member `i`. -/
noncomputable def Wloss (D : ℕ → G2Datum) (δ : ℝ) (i : ℕ) : ℝ := ((D i).Lb / (D i).gs) ^ |δ|

theorem exists_clm_of_form {X Y F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [AddCommGroup F] [Module ℝ F]
    (L : X →ₗ[ℝ] F) (T : Y →ₗ[ℝ] F) (hT : Function.Injective T)
    (hmem : ∀ x, ∃ y, T y = L x) (C : ℝ) (hb : ∀ x y, T y = L x → ‖y‖ ≤ C * ‖x‖) :
    ∃ P : X →L[ℝ] Y, ∀ x, T (P x) = L x := by
  choose f hf using hmem
  let P0 : X →ₗ[ℝ] Y :=
    { toFun := f
      map_add' := fun a b => hT (by rw [hf, map_add, map_add, hf, hf])
      map_smul' := fun c a => hT (by rw [hf, map_smul, map_smul, hf]; rfl) }
  exact ⟨P0.mkContinuous C (fun x => hb x (f x) (hf x)), fun x => hf x⟩

namespace G2Datum

theorem P_add (D : G2Datum) (a b : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (ha : TauCeti.IsSmoothForm 𝓘₇ 1 a) (hb : TauCeti.IsSmoothForm 𝓘₇ 1 b) :
    D.P (a + b) = D.P a + D.P b := by
  funext x
  have hd1 := (ha.contDiffWithinAt_inChartAt_self x).differentiableWithinAt (by simp)
  have hd2 := (hb.contDiffWithinAt_inChartAt_self x).differentiableWithinAt (by simp)
  have h := TauCeti.mextDeriv_add (φ := a) (η := b) (x := x) hd1 hd2
  have h' : atPoint (k := 4) (TauCeti.mextDeriv (a + b)) x =
      atPoint (k := 4) (TauCeti.mextDeriv a) x + atPoint (k := 4) (TauCeti.mextDeriv b) x := h
  have e : ∀ (L : Alt 3 →L[ℝ] Alt 4) (p q : Alt 4) (u v : Alt 3) (t : ℝ),
      p + q - t • L (u + v) = (p - t • L u) + (q - t • L v) := by
    intro L p q u v t; rw [map_add]; module
  show atPoint (k := 4) (TauCeti.mextDeriv (a + b)) x -
      D.τ₀ • fderiv ℝ Theta (atPoint (k := 3) D.φ x) (atPoint (k := 3) a x + atPoint (k := 3) b x) =
      (atPoint (k := 4) (TauCeti.mextDeriv a) x -
        D.τ₀ • fderiv ℝ Theta (atPoint (k := 3) D.φ x) (atPoint (k := 3) a x)) +
      (atPoint (k := 4) (TauCeti.mextDeriv b) x -
        D.τ₀ • fderiv ℝ Theta (atPoint (k := 3) D.φ x) (atPoint (k := 3) b x))
  rw [h']
  exact e _ _ _ _ _ _

theorem P_smul (D : G2Datum) (c : ℝ) (a : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) :
    D.P (c • a) = c • D.P a := by
  funext x
  have h : atPoint (k := 4) (TauCeti.mextDeriv (c • a)) x = c • atPoint (k := 4) (TauCeti.mextDeriv a) x := by
    rw [TauCeti.mextDeriv_smul]; rfl
  have e : ∀ (L : Alt 3 →L[ℝ] Alt 4) (p : Alt 4) (u : Alt 3) (t s : ℝ),
      s • p - t • L (s • u) = s • (p - t • L u) := by
    intro L p u t s; rw [map_smul]; module
  show atPoint (k := 4) (TauCeti.mextDeriv (c • a)) x -
      D.τ₀ • fderiv ℝ Theta (atPoint (k := 3) D.φ x) (c • atPoint (k := 3) a x) =
      c • (atPoint (k := 4) (TauCeti.mextDeriv a) x -
        D.τ₀ • fderiv ℝ Theta (atPoint (k := 3) D.φ x) (atPoint (k := 3) a x))
  rw [h]
  exact e _ _ _ _ _

end G2Datum

/-- **Lemma (analytic content of `exists_P`, one member).** For `η` in the slice, `P_φ η` and
`-τ₀ d(Θ'η)` have finite `C^{0,α}_{δ;1}` norm, the latter is the weak `d` of the former
(`d d η = 0` weakly by `HasWeakExtDerivOn.weak_zero`, `Θ'η ∈ C¹` so `d(Θ'η)` is classical), and the
`Y`-norm data are bounded by `C ‖η‖_X` (constant depending on the member): by (N1)-(N4),
`HolderBall`, the chart naturality of `DΘ` (`fderiv_Theta_pullAlt`) and the bounded-geometry assumption; the `π_K` term
by `|∫ κ_a ∧ Pη| ≤ sup|Pη| ∫|κ_a|` (finite measure `normVol`). -/
theorem P_data (H : L2Hyps D α δ) (i : ℕ) (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : S.X,
      (H.G.atlas i).weightedNorm 0 δ 1 ((D i).P (S.toForm η)) ≠ ⊤ ∧
      (H.G.atlas i).weightedNorm 0 δ 1 (-(D i).τ₀ • (D i).dThetaPrime (S.toForm η)) ≠ ⊤ ∧
      (H.G.atlas i).HasWeakExtDeriv ((D i).P (S.toForm η))
        (-(D i).τ₀ • (D i).dThetaPrime (S.toForm η)) ∧
      ((H.G.atlas i).weightedNorm 0 δ 1 ((D i).P (S.toForm η))).toReal +
        |(D i).τ₀|⁻¹ * ((H.G.atlas i).weightedNorm 0 δ 1
          (-(D i).τ₀ • (D i).dThetaPrime (S.toForm η))).toReal +
        ‖(D i).piK4 (H.κ i) ((D i).P (S.toForm η))‖ ≤ C * ‖η‖ := by
  obtain ⟨C1, hC1, h1⟩ := P_wnorm H i S
  obtain ⟨C2, hC2, h2⟩ := dThetaP_wnorm H i S
  obtain ⟨C3, hC3, h3⟩ := piK4_P_bound H i S
  have hτ : 0 ≤ |(D i).τ₀|⁻¹ := by positivity
  refine ⟨C1 + |(D i).τ₀|⁻¹ * C2 + C3, by positivity, fun η => ⟨(h1 η).1, (h2 η).1, P_weak H i S η, ?_⟩⟩
  have a := (h1 η).2
  have b := mul_le_mul_of_nonneg_left (h2 η).2 hτ
  have c := h3 η
  nlinarith [norm_nonneg η]

/-- **Lemma (`P : X → Y` bounded).** `P_φ` maps the slice into `Y`, and
`d(Pη) = -τ₀ d(Θ'η)` weakly (`d∘d = 0`, the gauge lemma, (iii)). Proof: `‖dη‖, ‖Θ'η‖` in `C^{0,α}_{δ;1}`
by (N1), (N4) and `HolderBall`; `HasWeakExtDerivOn.weak_zero` for `ddη = 0`; `Θ'η ∈ C¹` so
`d(Θ'η)` is classical (`hasWeakExtDerivOn_extDeriv`); `π_K(Pη)` finite. -/
theorem exists_P (H : L2Hyps D α δ) (i : ℕ) (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) :
    ∃ P : S.X →L[ℝ] S.Y, (∀ η, S.toForm4 (P η) = (D i).P (S.toForm η)) ∧
      ∀ η, S.dY (P η) = -(D i).τ₀ • (D i).dThetaPrime (S.toForm η) := by
  obtain ⟨C, hC0, hd⟩ := P_data H i S
  let L : S.X →ₗ[ℝ] TauCeti.RoughForm 𝓘₇ (D i).M ℝ 4 :=
    { toFun := fun η => (D i).P (S.toForm η)
      map_add' := fun a b => by
        rw [map_add]; exact (D i).P_add _ _ (S.c1X a) (S.c1X b)
      map_smul' := fun c a => by
        rw [map_smul]; exact (D i).P_smul c _ }
  choose y hy1 hy2 using fun η => S.memY' _ _ (hd η).1 (hd η).2.1 (hd η).2.2.1
  have hnorm : ∀ η, ‖y η‖ ≤ C * ‖η‖ := fun η => by
    have h := S.normY (y η)
    rw [hy1 η, hy2 η, S.πK_eq, hy1 η] at h
    rw [h]; exact (hd η).2.2.2
  obtain ⟨P, hP⟩ := exists_clm_of_form L S.toForm4 S.inj4 (fun η => ⟨y η, hy1 η⟩) C
    (fun η y' hy' => by
      have : y' = y η := S.inj4 (hy'.trans (hy1 η).symm)
      rw [this]; exact hnorm η)
  have hPy : ∀ η, P η = y η := fun η => S.inj4 ((hP η).trans (hy1 η).symm)
  exact ⟨P, hP, fun η => by rw [hPy, hy2]⟩

/-- **Lemma (analytic content of `exists_mu`, uniform).** For large index and every `v = (V,u)` of
`𝔙`: `μ_φ(V,u) = d(ι_Vψ + uφ)` is additive and homogeneous in `v` (`V,u ∈ C¹`), has finite
`C^{0,α}_{δ;1}` norm bounded by `C_μ‖v‖` (the bounded-geometry assumption, (N1)-(N4)), is closed (its weak `d` is `0`:
`HasWeakExtDerivOn.weak_zero`), and `|π_K μ(v)| ≤ C_k‖v‖` (Stokes,
`TauCeti.integralTopForm_mextDeriv_eq_zero`, the approximate-kernel assumption, (d)). -/
theorem mu_data (H : L2Hyps D α δ) :
    ∃ Cμ Ck : ℝ, 0 ≤ Cμ ∧ 0 ≤ Ck ∧ ∀ᶠ i in atTop, ∀ S : Spaces (D i) (H.G.atlas i) δ (H.κ i),
      (∀ v w : S.V, muGen (D i).φ (S.toVF (v + w)) (S.toFn (v + w)) =
        muGen (D i).φ (S.toVF v) (S.toFn v) + muGen (D i).φ (S.toVF w) (S.toFn w)) ∧
      (∀ (c : ℝ) (v : S.V), muGen (D i).φ (S.toVF (c • v)) (S.toFn (c • v)) =
        c • muGen (D i).φ (S.toVF v) (S.toFn v)) ∧
      ∀ v : S.V, (H.G.atlas i).weightedNorm 0 δ 1 (muGen (D i).φ (S.toVF v) (S.toFn v)) ≠ ⊤ ∧
        (H.G.atlas i).HasWeakExtDeriv (muGen (D i).φ (S.toVF v) (S.toFn v))
          (0 : TauCeti.RoughForm 𝓘₇ (D i).M ℝ 5) ∧
        ((H.G.atlas i).weightedNorm 0 δ 1 (muGen (D i).φ (S.toVF v) (S.toFn v))).toReal ≤ Cμ * ‖v‖ ∧
        ‖(D i).piK4 (H.κ i) (muGen (D i).φ (S.toVF v) (S.toFn v))‖ ≤ Ck * ‖v‖ := by
  obtain ⟨Cμ, hCμ, h1⟩ := mu_wnorm H
  obtain ⟨Ck, hCk, h2⟩ := piK4_mu_bound H
  refine ⟨Cμ, Ck, hCμ, hCk, ?_⟩
  filter_upwards [h1, h2] with i h1i h2i
  intro S
  exact ⟨muGen_add_S H i S, muGen_smul_S H i S,
    fun v => ⟨(h1i S v).1, mu_weak H i S v, (h1i S v).2, h2i S v⟩⟩

/-- **Lemma (the multiplier map; the approximate-kernel assumption, (d)).** Uniform `C_μ, C_k`. Proof: `dμ = 0`;
`‖μ(V,u)‖_{C^{0,α}_{δ;1}} ≤ C‖(V,u)‖` by the bounded-geometry assumption; `π_K(μ)_a = Vol⁻¹∫dκ_a ∧ (ι_Vψ + uφ)`
(Stokes, `TauCeti.integralTopForm_mextDeriv_eq_zero`) `≤ C|τ₀|‖(V,u)‖_{C^0_δ}` by `HKernel`(d). -/
theorem exists_mu (H : L2Hyps D α δ) :
    ∃ Cμ Ck : ℝ, 0 ≤ Cμ ∧ 0 ≤ Ck ∧ ∀ᶠ i in atTop, ∀ S : Spaces (D i) (H.G.atlas i) δ (H.κ i),
      ∃ μ : S.V →L[ℝ] S.Y, (∀ v, S.toForm4 (μ v) = muGen (D i).φ (S.toVF v) (S.toFn v)) ∧
        (∀ v, ‖μ v‖ ≤ Cμ * ‖v‖) ∧ ∀ v, ‖S.πK (μ v)‖ ≤ Ck * ‖v‖ := by
  obtain ⟨Cμ, Ck, hCμ, hCk, hd⟩ := mu_data H
  refine ⟨Cμ + Ck, Ck, by positivity, hCk, ?_⟩
  filter_upwards [hd] with i hdi
  intro S
  obtain ⟨hadd, hsmul, hv⟩ := hdi S
  let L : S.V →ₗ[ℝ] TauCeti.RoughForm 𝓘₇ (D i).M ℝ 4 :=
    { toFun := fun v => muGen (D i).φ (S.toVF v) (S.toFn v)
      map_add' := hadd
      map_smul' := fun c v => hsmul c v }
  have hw0 : (H.G.atlas i).weightedNorm 0 δ 1 (0 : TauCeti.RoughForm 𝓘₇ (D i).M ℝ 5) = 0 := by
    have := (H.G.atlas i).weightedNorm_zero_smul δ 1 0 (0 : TauCeti.RoughForm 𝓘₇ (D i).M ℝ 5)
    simpa using this
  choose y hy1 hy2 using fun v => S.memY' _ _ (hv v).1 (by rw [hw0]; exact ENNReal.zero_ne_top)
    (hv v).2.1
  have hnorm : ∀ v, ‖y v‖ ≤ (Cμ + Ck) * ‖v‖ ∧ ‖S.πK (y v)‖ ≤ Ck * ‖v‖ := fun v => by
    have h := S.normY (y v)
    have hπ : ‖S.πK (y v)‖ ≤ Ck * ‖v‖ := by
      rw [S.πK_eq, hy1 v]; exact (hv v).2.2.2
    refine ⟨?_, hπ⟩
    rw [hy1 v, hy2 v, hw0] at h
    simp only [ENNReal.toReal_zero, mul_zero, add_zero] at h
    have ha := (hv v).2.2.1
    rw [h]; linarith
  obtain ⟨μ, hμ⟩ := exists_clm_of_form L S.toForm4 S.inj4 (fun v => ⟨y v, hy1 v⟩) (Cμ + Ck)
    (fun v y' hy' => by
      have : y' = y v := S.inj4 (hy'.trans (hy1 v).symm)
      rw [this]; exact (hnorm v).1)
  have hμy : ∀ v, μ v = y v := fun v => S.inj4 ((hμ v).trans (hy1 v).symm)
  exact ⟨μ, hμ, fun v => by rw [hμy]; exact (hnorm v).1, fun v => by rw [hμy]; exact (hnorm v).2⟩

/-- **Lemma (analytic content of `exists_noether`).** `f ↦ τ₀⁻¹B_φ(f)/vol` (with `df = dY f`) and
`v ↦ 𝔻_φ v` are linear, take values in `C^{0,α}_{δ;1}` (finite norm, `B_φ(f)` is built from `f`,
`df`, `φ`, `dφ`) and satisfy the estimates `‖Bf‖ ≤ C_B‖f‖_Y` (the `Y`-norm contains `|τ₀|⁻¹‖df‖`),
`‖B(μv) - 𝔻v‖ ≤ ε_N‖v‖` (`B_φ(μ) = τ₀𝔻 vol + (ι T₁)∧μ`, the Dirac lemma, (iv), the torsion assumption),
`‖B(Pη)‖ ≤ ε_N‖η‖` (`B_φ(Pη) = -τ₀(ι η)∧T₂ - (ι dη)∧T₁`, the lemma on B and P). Uses first-jet
identities of the G₂ algebra and (N2). -/
theorem noether_data (H : L2Hyps D α δ) :
    ∃ CB : ℝ, 0 ≤ CB ∧ ∃ εN : ℕ → ℝ, Tendsto εN atTop (𝓝 0) ∧ ∀ᶠ i in atTop,
      ∀ (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) (P : S.X →L[ℝ] S.Y) (μ : S.V →L[ℝ] S.Y),
        (∀ η, S.toForm4 (P η) = (D i).P (S.toForm η)) →
        (∀ v, S.toForm4 (μ v) = muGen (D i).φ (S.toVF v) (S.toFn v)) →
        (∀ f g : S.Y, noetherForm (D i).φ (D i).τ₀ (S.toForm4 (f + g)) (S.dY (f + g)) =
          noetherForm (D i).φ (D i).τ₀ (S.toForm4 f) (S.dY f) +
            noetherForm (D i).φ (D i).τ₀ (S.toForm4 g) (S.dY g)) ∧
        (∀ (c : ℝ) (f : S.Y), noetherForm (D i).φ (D i).τ₀ (S.toForm4 (c • f)) (S.dY (c • f)) =
          c • noetherForm (D i).φ (D i).τ₀ (S.toForm4 f) (S.dY f)) ∧
        (∀ v w : S.V, diracForm (D i).φ (S.toVF (v + w)) (S.toFn (v + w)) =
          diracForm (D i).φ (S.toVF v) (S.toFn v) + diracForm (D i).φ (S.toVF w) (S.toFn w)) ∧
        (∀ (c : ℝ) (v : S.V), diracForm (D i).φ (S.toVF (c • v)) (S.toFn (c • v)) =
          c • diracForm (D i).φ (S.toVF v) (S.toFn v)) ∧
        (∀ f : S.Y, (H.G.atlas i).weightedNorm 0 δ 1
            (noetherForm (D i).φ (D i).τ₀ (S.toForm4 f) (S.dY f)) ≠ ⊤ ∧
          ((H.G.atlas i).weightedNorm 0 δ 1
            (noetherForm (D i).φ (D i).τ₀ (S.toForm4 f) (S.dY f))).toReal ≤ CB * ‖f‖) ∧
        (∀ v : S.V, (H.G.atlas i).weightedNorm 0 δ 1
            (diracForm (D i).φ (S.toVF v) (S.toFn v)) ≠ ⊤) ∧
        (∃ CD : ℝ, ∀ v : S.V, ((H.G.atlas i).weightedNorm 0 δ 1
            (diracForm (D i).φ (S.toVF v) (S.toFn v))).toReal ≤ CD * ‖v‖) ∧
        (∀ v : S.V, ((H.G.atlas i).weightedNorm 0 δ 1
            (noetherForm (D i).φ (D i).τ₀ (S.toForm4 (μ v)) (S.dY (μ v)) -
              diracForm (D i).φ (S.toVF v) (S.toFn v))).toReal ≤ εN i * ‖v‖) ∧
        (∀ η : S.X, ((H.G.atlas i).weightedNorm 0 δ 1
            (noetherForm (D i).φ (D i).τ₀ (S.toForm4 (P η)) (S.dY (P η)))).toReal ≤ εN i * ‖η‖) := by
  obtain ⟨CB, hCB, hB⟩ := noether_wnorm H
  obtain ⟨ε1, hε1, h1⟩ := noether_mu_bound H
  obtain ⟨ε2, hε2, h2⟩ := noether_P_bound H
  refine ⟨CB, hCB, fun i => |ε1 i| + |ε2 i|, by simpa using hε1.abs.add hε2.abs, ?_⟩
  filter_upwards [hB, h1, h2] with i hBi h1i h2i
  intro S P μ hP hμ
  obtain ⟨hDa, hDs⟩ := diracForm_lin_S H i S
  obtain ⟨hDf, CD, hCD⟩ := dirac_wnorm H i S
  refine ⟨fun f g => ?_, fun c f => ?_, hDa, hDs, hBi S, hDf, ⟨CD, hCD⟩, fun v => ?_, fun η => ?_⟩
  · rw [map_add, map_add]; exact noetherForm_add' _ _ _ _ _ _
  · rw [map_smul, map_smul]; exact noetherForm_smul' _ _ _ _ _
  · exact (h1i S μ hμ v).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))) (norm_nonneg v))
  · exact (h2i S P hP η).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))) (norm_nonneg η))

/-- **Lemma (Noether bookkeeping; the Noether identity, the Dirac lemma, (iv), the lemma on B and P, the torsion assumption).** There are
`C_B` and `ε_N → 0` such that for large index, on the spaces, `B f = τ₀⁻¹B_φ(f)/vol` and
`𝔻 v = 𝔻_φ(v)` are bounded maps into `W` with `‖Bf‖ ≤ C_B‖f‖`,
`‖B(μv) - 𝔻v‖ ≤ ε_N‖v‖` (`B_φ(μ) = τ₀𝔻 vol + (ι T₁)∧μ`), `‖B(Pη)‖ ≤ ε_N‖η‖`
(`B_φ(Pη) = -τ₀(ι η)∧T₂ - (ι dη)∧T₁`); `ε_N = C ε₂`; the two identities are
first-jet identities of the G₂ algebra, the estimates are (N2). -/
theorem exists_noether (H : L2Hyps D α δ) :
    ∃ CB : ℝ, 0 ≤ CB ∧ ∃ εN : ℕ → ℝ, Tendsto εN atTop (𝓝 0) ∧ ∀ᶠ i in atTop,
      ∀ (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) (P : S.X →L[ℝ] S.Y) (μ : S.V →L[ℝ] S.Y),
        (∀ η, S.toForm4 (P η) = (D i).P (S.toForm η)) →
        (∀ v, S.toForm4 (μ v) = muGen (D i).φ (S.toVF v) (S.toFn v)) →
        ∃ (B : S.Y →L[ℝ] S.W) (𝔻 : S.V →L[ℝ] S.W),
          (∀ f, S.toForm1 (B f) = noetherForm (D i).φ (D i).τ₀ (S.toForm4 f) (S.dY f)) ∧
          (∀ v, S.toForm1 (𝔻 v) = diracForm (D i).φ (S.toVF v) (S.toFn v)) ∧
          (∀ f, ‖B f‖ ≤ CB * ‖f‖) ∧ (∀ v, ‖B (μ v) - 𝔻 v‖ ≤ εN i * ‖v‖) ∧
          ∀ η, ‖B (P η)‖ ≤ εN i * ‖η‖ := by
  obtain ⟨CB, hCB, εN, hεN, hd⟩ := noether_data H
  refine ⟨CB, hCB, εN, hεN, ?_⟩
  filter_upwards [hd] with i hdi
  intro S P μ hP hμ
  obtain ⟨hBa, hBs, hDa, hDs, hBf, hDf, ⟨CD, hCD⟩, hBμ, hBP⟩ := hdi S P μ hP hμ
  let LB : S.Y →ₗ[ℝ] TauCeti.RoughForm 𝓘₇ (D i).M ℝ 1 :=
    { toFun := fun f => noetherForm (D i).φ (D i).τ₀ (S.toForm4 f) (S.dY f)
      map_add' := hBa
      map_smul' := fun c f => hBs c f }
  let LD : S.V →ₗ[ℝ] TauCeti.RoughForm 𝓘₇ (D i).M ℝ 1 :=
    { toFun := fun v => diracForm (D i).φ (S.toVF v) (S.toFn v)
      map_add' := hDa
      map_smul' := fun c v => hDs c v }
  choose yB hyB using fun f => S.memW' _ (hBf f).1
  choose yD hyD using fun v => S.memW' _ (hDf v)
  have nB : ∀ f, ‖yB f‖ ≤ CB * ‖f‖ := fun f => by
    rw [S.normW, hyB f]; exact (hBf f).2
  obtain ⟨B, hB⟩ := exists_clm_of_form LB S.toForm1 S.inj1 (fun f => ⟨yB f, hyB f⟩) CB
    (fun f y' hy' => by
      have : y' = yB f := S.inj1 (hy'.trans (hyB f).symm)
      rw [this]; exact nB f)
  obtain ⟨𝔻, h𝔻⟩ := exists_clm_of_form LD S.toForm1 S.inj1 (fun v => ⟨yD v, hyD v⟩) CD
    (fun v y' hy' => by
      have : y' = yD v := S.inj1 (hy'.trans (hyD v).symm)
      rw [this, S.normW, hyD v]; exact hCD v)
  refine ⟨B, 𝔻, hB, h𝔻, fun f => ?_, fun v => ?_, fun η => ?_⟩
  · have : B f = yB f := S.inj1 ((hB f).trans (hyB f).symm)
    rw [this]; exact nB f
  · rw [S.normW, map_sub, show S.toForm1 (B (μ v)) - S.toForm1 (𝔻 v) = _ from rfl, hB, h𝔻]
    exact hBμ v
  · rw [S.normW, hB]; exact hBP η

/-- **Lemma (the reduced-operator assumption as an inequality on the spaces).** With `M i = sign(τ₀) 𝖬`:
`‖πK(Pη) - M(Π_Kη)‖ ≤ ε_R‖η‖`, `ε_R → 0`, `‖(M i)⁻¹‖ ≤ C_m`. Proof: `π_K(Pη)_a = ∫⟨η, ∗Pκ_a⟩dμ`
(the gauge lemma, (ii), self-adjointness of `∗P`, integration by parts on the closed `M`), then `HReduced`
and `|η| ≤ w_δ‖η‖_{C^0_δ}`. -/
theorem reduced_ineq (H : L2Hyps D α δ) :
    ∃ Cm : ℝ, ∃ εR : ℕ → ℝ, Tendsto εR atTop (𝓝 0) ∧ ∃ M : ℕ → (EuclideanSpace ℝ (Fin 7) ≃L[ℝ]
      EuclideanSpace ℝ (Fin 7)), (∀ i, ‖((M i).symm : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7))‖ ≤ Cm) ∧
      ∀ᶠ i in atTop, ∀ (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) (P : S.X →L[ℝ] S.Y),
        (∀ η, S.toForm4 (P η) = (D i).P (S.toForm η)) →
        ∀ η, ‖S.πK (P η) - M i ((D i).PiK (H.κ i) (S.toForm η))‖ ≤ εR i * ‖η‖ := by
  exact reduced_ineq_of_formula H (fun i S η a => piK4_P_formula H i S η a)

/-- `corED_abstract` with `Π_K` an arbitrary map (continuity is not used). -/
theorem corED_abstract' {X Y K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup K] [NormedSpace ℝ K]
    (P : X →L[ℝ] Y) (PiK : X → K) (πK : Y →L[ℝ] K) (M : K ≃L[ℝ] K)
    {C₁ ε₃ : ℝ} (hC₁ : 0 ≤ C₁)
    (hED : ∀ η, ‖η‖ ≤ C₁ * (‖P η‖ + ‖PiK η‖))
    (hred : ∀ η, ‖πK (P η) - M (PiK η)‖ ≤ ε₃ * ‖η‖)
    (hsmall : C₁ * ‖(M.symm : K →L[ℝ] K)‖ * ε₃ ≤ 1 / 2) (η : X) :
    ‖η‖ ≤ 2 * C₁ * (1 + ‖(M.symm : K →L[ℝ] K)‖) * (‖P η‖ + ‖πK (P η)‖) := by
  set m := ‖(M.symm : K →L[ℝ] K)‖ with hm
  have hm0 : 0 ≤ m := norm_nonneg _
  have hPiK : ‖PiK η‖ ≤ m * (‖πK (P η)‖ + ε₃ * ‖η‖) := by
    have h1 : PiK η = (M.symm : K →L[ℝ] K) (M (PiK η)) := by simp
    calc ‖PiK η‖ = ‖(M.symm : K →L[ℝ] K) (M (PiK η))‖ := by rw [← h1]
      _ ≤ m * ‖M (PiK η)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ m * (‖πK (P η)‖ + ε₃ * ‖η‖) := by
          gcongr
          calc ‖M (PiK η)‖ = ‖πK (P η) - (πK (P η) - M (PiK η))‖ := by abel_nf
            _ ≤ ‖πK (P η)‖ + ‖πK (P η) - M (PiK η)‖ := norm_sub_le _ _
            _ ≤ ‖πK (P η)‖ + ε₃ * ‖η‖ := by linarith [hred η]
  have h := hED η
  have hP0 : 0 ≤ ‖P η‖ := norm_nonneg _
  have hπ0 : 0 ≤ ‖πK (P η)‖ := norm_nonneg _
  have key : ‖η‖ ≤ C₁ * (1 + m) * (‖P η‖ + ‖πK (P η)‖) + (1 / 2) * ‖η‖ := by
    have : C₁ * (‖P η‖ + ‖PiK η‖) ≤
        C₁ * (‖P η‖ + m * (‖πK (P η)‖ + ε₃ * ‖η‖)) := by gcongr
    have hη0 : 0 ≤ ‖η‖ := norm_nonneg _
    have hs : C₁ * m * ε₃ * ‖η‖ ≤ (1 / 2) * ‖η‖ := by
      exact mul_le_mul_of_nonneg_right hsmall hη0
    nlinarith [mul_nonneg hC₁ hm0, mul_nonneg (mul_nonneg hC₁ hm0) hπ0, mul_nonneg hC₁ hP0]
  linarith

theorem gaugeT_eq_zero_of_slice {D : G2Datum} {η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3}
    (h : GaugeCondT D.φ η) : D.gaugeT η = 0 := by
  funext x
  simp only [G2Datum.gaugeT, gaugeForm, h x, zero_smul]
  exact Finset.sum_const_zero

/-- **Lemma (assembly: the corollary of the uniform estimates on the spaces).** From `thm_ED` (the gauge term vanishes on the
slice, `‖dΘ'η‖ = |τ₀|⁻¹‖d(Pη)‖ ≤ ‖Pη‖_Y` by `exists_P`), `half_full_comparison` not needed (both
sides full-ball), `reduced_ineq` and `corED_abstract` (with `C₁` from `thm_ED`, eventually
`C₁ C_m ε_R ≤ 1/2`). -/
theorem hcor_of_ED (H : L2Hyps D α δ) :
    ∃ Ce : ℝ, 0 ≤ Ce ∧ ∀ᶠ i in atTop, ∀ (S : Spaces (D i) (H.G.atlas i) δ (H.κ i))
      (P : S.X →L[ℝ] S.Y), (∀ η, S.toForm4 (P η) = (D i).P (S.toForm η)) →
      (∀ η, S.dY (P η) = -(D i).τ₀ • (D i).dThetaPrime (S.toForm η)) →
      ∀ η, ‖η‖ ≤ Ce * (‖P η‖ + ‖S.πK (P η)‖) := by
  obtain ⟨C, hC⟩ := thm_ED H
  obtain ⟨Cm, εR, hεR, M, hMb, hred⟩ := reduced_ineq H
  have hCm0 : 0 ≤ max Cm 0 := le_max_right _ _
  have hC0 : (0 : ℝ) ≤ C := C.2
  refine ⟨2 * C * (1 + max Cm 0), by positivity, ?_⟩
  have hsmall : ∀ᶠ i in atTop, (C : ℝ) * max Cm 0 * |εR i| ≤ 1 / 2 := by
    have : Tendsto (fun i => (C : ℝ) * max Cm 0 * |εR i|) atTop (𝓝 0) := by
      simpa using (by simpa using hεR.abs : Tendsto (fun i => |εR i|) atTop (𝓝 0)).const_mul ((C : ℝ) * max Cm 0)
    exact this.eventually (ge_mem_nhds (by norm_num))
  filter_upwards [hC, hred, hsmall] with i hCi hredi hsm
  intro S P hP hdP η
  set PiK : S.X → EuclideanSpace ℝ (Fin 7) := fun η => (D i).PiK (H.κ i) (S.toForm η) with hPiK
  have hED : ∀ η, ‖η‖ ≤ C * (‖P η‖ + ‖PiK η‖) := by
    intro η
    have h := hCi (S.toForm η) (S.c1X η) (S.finX η)
    rw [gaugeT_eq_zero_of_slice (S.sliceX η)] at h
    have hA := (S.finY (P η)).1
    have hB := (S.finY (P η)).2
    rw [← hP η] at h
    have hdT : (D i).dThetaPrime (S.toForm η) = (-(D i).τ₀)⁻¹ • S.dY (P η) := by
      rw [hdP η, smul_smul, inv_mul_cancel₀ (neg_ne_zero.2 (D i).τ₀_ne), one_smul]
    have h0 : (H.G.atlas i).weightedNorm 0 δ 1 (0 : TauCeti.RoughForm 𝓘₇ (D i).M ℝ 1) = 0 := by
      have := (H.G.atlas i).weightedNorm_zero_smul δ 1 0 (0 : TauCeti.RoughForm 𝓘₇ (D i).M ℝ 1)
      simpa using this
    rw [hdT, (H.G.atlas i).weightedNorm_zero_smul, h0, add_zero] at h
    set a := ((H.G.atlas i).weightedNorm 0 δ 1 (S.toForm4 (P η))).toReal with ha
    set b := ((H.G.atlas i).weightedNorm 0 δ 1 (S.dY (P η))).toReal with hb
    have e1 : (H.G.atlas i).weightedNorm 0 δ 1 (S.toForm4 (P η)) = ENNReal.ofReal a :=
      (ENNReal.ofReal_toReal hA).symm
    have e2 : (H.G.atlas i).weightedNorm 0 δ 1 (S.dY (P η)) = ENNReal.ofReal b :=
      (ENNReal.ofReal_toReal hB).symm
    have hτ : |(-(D i).τ₀)⁻¹| = |(D i).τ₀|⁻¹ := by simp [abs_inv]
    rw [e1, e2, hτ] at h
    have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
    have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
    have hτ0 : 0 ≤ |(D i).τ₀|⁻¹ := by positivity
    have hR : (C : ℝ≥0∞) * (ENNReal.ofReal a + ENNReal.ofReal |(D i).τ₀|⁻¹ * ENNReal.ofReal b +
        ENNReal.ofReal ‖PiK η‖) = ENNReal.ofReal (C * (a + |(D i).τ₀|⁻¹ * b + ‖PiK η‖)) := by
      rw [ENNReal.ofReal_mul hC0, ENNReal.ofReal_add (by positivity) (norm_nonneg _),
        ENNReal.ofReal_add ha0 (by positivity), ENNReal.ofReal_mul hτ0, ENNReal.ofReal_coe_nnreal]
    rw [hR] at h
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal (by positivity), ← S.normX η] at h2
    have h3 := S.normY (P η)
    have h4 : 0 ≤ |(D i).τ₀|⁻¹ * b := by positivity
    have h5 : a + |(D i).τ₀|⁻¹ * b ≤ ‖P η‖ := by
      have := norm_nonneg (S.πK (P η)); rw [h3]; linarith
    calc ‖η‖ ≤ C * (a + |(D i).τ₀|⁻¹ * b + ‖PiK η‖) := h2
      _ ≤ C * (‖P η‖ + ‖PiK η‖) := by gcongr
  have hMi : ‖((M i).symm : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7))‖ ≤ max Cm 0 :=
    (hMb i).trans (le_max_left _ _)
  have hεa : Tendsto (fun i => |εR i|) atTop (𝓝 0) := by simpa using hεR.abs
  have hred' : ∀ η, ‖S.πK (P η) - M i ((D i).PiK (H.κ i) (S.toForm η))‖ ≤ |εR i| * ‖η‖ :=
    fun η => (hredi S P hP η).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  have hsm' : (C : ℝ) * ‖((M i).symm : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7))‖ * |εR i| ≤ 1 / 2 :=
    (by gcongr : (C : ℝ) * ‖((M i).symm : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7))‖ * |εR i| ≤ (C : ℝ) * max Cm 0 * |εR i|).trans hsm
  have := corED_abstract' P PiK S.πK (M i) hC0 hED hred' hsm' η
  calc ‖η‖ ≤ _ := this
    _ ≤ 2 * C * (1 + max Cm 0) * (‖P η‖ + ‖S.πK (P η)‖) := by gcongr

/-- **Lemma (assembly: the uniform estimate for the gauge pairs `(V,u)` on the spaces).** From `thm_Eg`, `normV`, `normW`, `admV` (the
`d*V♭` term and `∫u` vanish on `𝔙`). -/
theorem hEg_of_Eg (H : L2Hyps D α δ) :
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ᶠ i in atTop, ∀ (S : Spaces (D i) (H.G.atlas i) δ (H.κ i))
      (𝔻 : S.V →L[ℝ] S.W), (∀ v, S.toForm1 (𝔻 v) = diracForm (D i).φ (S.toVF v) (S.toFn v)) →
      ∀ v, ‖v‖ ≤ Cg * ‖𝔻 v‖ := by
  obtain ⟨C, hC⟩ := thm_Eg H
  have hC0 : (0 : ℝ) ≤ C := C.2
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hC] with i hCi
  intro S 𝔻 h𝔻 v
  have h := hCi (S.toVF v) (S.toFn v) (S.c1V v).1 (S.c1V v).2 (S.finV v).1 (S.finV v).2
  have hcod : codiff1 (D i).φ (flatφ (D i).φ (S.toVF v)) = 0 := funext (S.admV v).1
  have hint : (D i).intU (S.toFn v) = 0 := (S.admV v).2
  have h0 : (H.G.atlas i).weightedNorm 0 δ 1
      (TauCeti.RoughForm.ofFunction 𝓘₇ (0 : (D i).M → ℝ)) = 0 := by
    have hz : TauCeti.RoughForm.ofFunction 𝓘₇ (0 : (D i).M → ℝ) =
        (0 : TauCeti.RoughForm 𝓘₇ (D i).M ℝ 0) := by
      funext x; ext v; simp
    have : TauCeti.RoughForm.ofFunction 𝓘₇ (0 : (D i).M → ℝ) =
        (0 : ℝ) • TauCeti.RoughForm.ofFunction 𝓘₇ (0 : (D i).M → ℝ) := by
      rw [hz]; simp
    rw [this, (H.G.atlas i).weightedNorm_zero_smul]; simp
  rw [hcod, hint, h0, ← h𝔻 v] at h
  have hW := S.finW (𝔻 v)
  have e : (H.G.atlas i).weightedNorm 0 δ 1 (S.toForm1 (𝔻 v)) = ENNReal.ofReal ‖𝔻 v‖ := by
    rw [S.normW, ENNReal.ofReal_toReal hW]
  rw [e] at h
  simp only [abs_zero, ENNReal.ofReal_zero, add_zero] at h
  have hfin := (S.finV v)
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) h
  rw [ENNReal.toReal_add hfin.1 hfin.2, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_ofReal (norm_nonneg _)] at h2
  rw [S.normV, ENNReal.toReal_add hfin.1 hfin.2]
  exact h2

/-- **Lemma (nonlinear terms; the Θ lemma, the torsion assumption).** There are `C_T, C₃, c_δ > 0`
and `ϑ → 0` with `ϑ W_δ → 0` such that for large index, on the spaces: `e ∈ Y` with
`toForm4 e = T₁(φ)`, `‖e‖ ≤ C_T ϑ`; `N : X → Y` with `N 0 = 0`, `toForm4 (Nη) = -τ₀Q_φ(η)` and the
quadratic Lipschitz bound with `L_q ≤ C₃W_δ` on `‖η‖ ≤ δ'`, where `δ' ≥ c_δ/W_δ`.
Proof: `quadratic_estimate` (uniform on the compact admissible set `isCompact_admissible`),
`holderENormOn_one_comp`, (N2)-(N4) (`WeightedNorm.lean`); `ϑ = ε₂`-type bound from `HTorsion`. -/
theorem exists_nonlinear (H : L2Hyps D α δ) :
    ∃ CT C₃ cδ : ℝ, 0 < cδ ∧ ∃ ϑ : ℕ → ℝ, Tendsto ϑ atTop (𝓝 0) ∧
      Tendsto (fun i => ϑ i * Wloss D δ i) atTop (𝓝 0) ∧ ∀ᶠ i in atTop,
      ∀ S : Spaces (D i) (H.G.atlas i) δ (H.κ i), ∃ (N : S.X → S.Y) (e : S.Y) (δ' : ℝ) (Lq : ℝ≥0),
        S.toForm4 e = (D i).T₁ ∧ ‖e‖ ≤ CT * ϑ i ∧ N 0 = 0 ∧ cδ / Wloss D δ i ≤ δ' ∧
        (Lq : ℝ) ≤ C₃ * Wloss D δ i ∧
        (∀ η, ‖η‖ ≤ δ' → S.toForm4 (N η) = -(D i).τ₀ • (D i).Q (S.toForm η)) ∧
        ∀ η ∈ closedBall (0 : S.X) δ', ∀ η' ∈ closedBall (0 : S.X) δ',
          ‖N η - N η'‖ ≤ Lq / 2 * (‖η‖ + ‖η'‖) * ‖η - η'‖ := by
  obtain ⟨CT, ϑ, hϑ, hϑW, hT⟩ := T1_in_Y H
  obtain ⟨C₃, cδ, hcδ, hN⟩ := quadratic_N H
  refine ⟨CT, C₃, cδ, hcδ, ϑ, hϑ, hϑW, ?_⟩
  filter_upwards [hT, hN] with i hTi hNi
  intro S
  obtain ⟨e, he1, he2⟩ := hTi S
  obtain ⟨N, δ', Lq, hN0, hδ', hLq, hNc, hlip⟩ := hNi S
  exact ⟨N, e, δ', Lq, he1, he2, hN0, hδ', hLq, hNc, hlip⟩

/-- **Lemma (the multiplier vanishes).** For large index and `r ≤ r₀/W_δ`: if
`e + (Pη - μv) + N(η) = 0` with `‖η‖, ‖v‖ ≤ r`, then `‖𝔻v‖ ≤ C_θ W_δ r ‖v‖`. Proof: in forms,
`T₁(φ+η) = μ(V,u)` (`T₁_add`), so `dΘ(φ+η) = 0` weakly (`HasWeakExtDerivOn.weak_zero`) hence
pointwise; the identity lemma for positive three-forms at the `C¹` form `φ̃ = φ + η` gives `(ι_Zψ̃)∧μ = 0`, so
`𝔻(V,u)(Z)vol = (ι_Z(ψ - ψ̃))∧μ`; `‖ψ - ψ̃‖_{C^{0,α}_0} ≤ C W_δ ‖η‖_X` (`quadratic_estimate`,
(N3)), and (N2); this needs the identity lemma as a first-jet identity, from the
G₂ files. -/
theorem multiplier_bound (H : L2Hyps D α δ) :
    ∃ Cθ r₀ : ℝ, 0 < r₀ ∧ ∀ᶠ i in atTop, ∀ (S : Spaces (D i) (H.G.atlas i) δ (H.κ i))
      (P : S.X →L[ℝ] S.Y) (μ : S.V →L[ℝ] S.Y) (𝔻 : S.V →L[ℝ] S.W) (N : S.X → S.Y) (e : S.Y)
      (δ' : ℝ),
      (∀ η, S.toForm4 (P η) = (D i).P (S.toForm η)) →
      (∀ v, S.toForm4 (μ v) = muGen (D i).φ (S.toVF v) (S.toFn v)) →
      (∀ v, S.toForm1 (𝔻 v) = diracForm (D i).φ (S.toVF v) (S.toFn v)) →
      S.toForm4 e = (D i).T₁ →
      (∀ η, ‖η‖ ≤ δ' → S.toForm4 (N η) = -(D i).τ₀ • (D i).Q (S.toForm η)) →
      ∀ r, r ≤ δ' → r ≤ r₀ / Wloss D δ i → ∀ η v, e + (P η - μ v) + N η = 0 → ‖η‖ ≤ r → ‖v‖ ≤ r →
        ‖𝔻 v‖ ≤ Cθ * Wloss D δ i * r * ‖v‖ := by
  obtain ⟨r₁, hr₁, hEq⟩ := dirac_eq_diracDiff H
  obtain ⟨r₂, hr₂, Cθ, hB⟩ := diracDiff_bound H
  refine ⟨Cθ, min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  filter_upwards [hEq, hB] with i hEqi hBi
  intro S P μ 𝔻 N e δ' hP hμ h𝔻 he hN r hrδ hr η v heq hη _
  have hLb : 0 < (D i).Lb := (D i).gs_pos.trans ((D i).gs_lt.trans (D i).LT_lt)
  have hW : 0 < ((D i).Lb / (D i).gs) ^ |δ| := Real.rpow_pos_of_pos (div_pos hLb (D i).gs_pos) _
  have hr' : r ≤ min r₁ r₂ / ((D i).Lb / (D i).gs) ^ |δ| := hr
  have h1 : r ≤ r₁ / ((D i).Lb / (D i).gs) ^ |δ| :=
    hr'.trans (div_le_div_of_nonneg_right (min_le_left _ _) hW.le)
  have h2 : r ≤ r₂ / ((D i).Lb / (D i).gs) ^ |δ| :=
    hr'.trans (div_le_div_of_nonneg_right (min_le_right _ _) hW.le)
  rw [S.normW, h𝔻 v, hEqi S P μ N e δ' hP hμ he hN r hrδ h1 η v heq hη]
  exact hBi S r h2 η v hη

/-- `W_δ ≥ 1` (as `L_b > g_s > 0`). -/
theorem Wloss_ge_one (D : ℕ → G2Datum) (δ : ℝ) (i : ℕ) : 1 ≤ Wloss D δ i := by
  unfold Wloss
  have h1 : 1 ≤ (D i).Lb / (D i).gs := by
    have := (D i).gs_pos
    rw [le_div_iff₀ this]
    linarith [(D i).gs_lt, (D i).LT_lt]
  exact Real.one_le_rpow h1 (abs_nonneg _)

theorem ofReal_norm_le_holderENormOn_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} {c₀ : ℝ} (hc₀ : 0 < c₀) (f : E7 → F) :
    ENNReal.ofReal ‖f 0‖ ≤ holderENormOn 1 α (ball 0 c₀) f := by
  unfold holderENormOn
  refine le_trans ?_ le_self_add
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => ⨆ x ∈ ball (0 : E7) c₀, ‖iteratedFDeriv ℝ j f x‖ₑ)
    (fun _ _ => bot_le) (Finset.mem_range.2 (by norm_num : 0 < 2)))
  refine le_trans ?_ (le_iSup₂ (f := fun p (_ : p ∈ ball (0 : E7) c₀) => ‖iteratedFDeriv ℝ 0 f p‖ₑ)
    0 (mem_ball_self hc₀))
  rw [← ofReal_norm, norm_iteratedFDeriv_zero]

theorem w_le_Wloss (D : G2Datum) {δ : ℝ} (hδ : δ ≤ 0) (x : D.M) :
    D.w δ x ≤ (D.Lb / D.gs) ^ |δ| := by
  have hLb : 0 < D.Lb := D.gs_pos.trans (D.gs_lt.trans D.LT_lt)
  unfold G2Datum.w
  have h1 : D.gs / D.Lb ≤ D.ρ x / D.Lb := div_le_div_of_nonneg_right (D.gs_le_ρ x) hLb.le
  have h2 := Real.rpow_le_rpow_of_nonpos (div_pos D.gs_pos hLb) h1 hδ
  refine h2.trans (le_of_eq ?_)
  rw [abs_of_nonpos hδ, Real.rpow_neg (div_pos hLb D.gs_pos).le, ← Real.inv_rpow (div_pos hLb D.gs_pos).le, inv_div]

/-- **Lemma ((N3): the sup bound).** `|η|_{g_φ} ≤ C_s W_δ ‖η‖_X` on the spaces. Proof:
`weightedSupNorm_le_weightedNorm` and `w_δ ≤ W_δ` (`weightedNorm_zero_le_of_nonpos`). -/
theorem sup_bound (H : L2Hyps D α δ) :
    ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ i (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)), ∀ η x,
      formNorm ((D i).φ x) (S.toForm η x) ≤ Cs * Wloss D δ i * ‖η‖ := by
  refine ⟨(max H.G.C₀ 0) ^ ((3 : ℝ) / 2), Real.rpow_nonneg (le_max_right _ _) _, ?_⟩
  intro i S η x
  have hc₀ := H.G.c₀_pos
  have hC := (H.G.atlas i).C₀_pos hc₀ x
  have h1 := (H.G.atlas i).formNorm_le_chartReading hc₀ (S.toForm η) x
  set f : E7 → Alt 3 := fun p => ((D i).ρ x)⁻¹ ^ 3 • chartReading ((H.G.atlas i).chart x) (S.toForm η) p with hf
  have hmax : max H.G.C₀ 0 = H.G.C₀ := max_eq_left hC.le
  have hw0 : 0 < (D i).w δ x := by
    unfold G2Datum.w
    exact Real.rpow_pos_of_pos (div_pos ((D i).ρ_pos x) (by linarith [(D i).gs_pos, (D i).gs_lt, (D i).LT_lt])) _
  have h2 : ENNReal.ofReal (((D i).w δ x)⁻¹ * ‖f 0‖) ≤ (H.G.atlas i).weightedNorm 1 δ 0 (S.toForm η) := by
    unfold ScaleAtlas.weightedNorm
    refine le_trans ?_ (le_iSup _ x)
    rw [Real.rpow_zero, mul_one]
    exact le_trans (by rw [ENNReal.ofReal_mul (inv_nonneg.2 hw0.le)]) (mul_le_mul' le_rfl (ofReal_norm_le_holderENormOn_one hc₀ f))
  have h3 : ((D i).w δ x)⁻¹ * ‖f 0‖ ≤ ‖η‖ := by
    rw [S.normX]
    exact (ENNReal.ofReal_le_iff_le_toReal (S.finX η)).1 h2
  have h4 : ‖f 0‖ ≤ (D i).w δ x * ‖η‖ := by
    have := mul_le_mul_of_nonneg_left h3 hw0.le
    rwa [← mul_assoc, mul_inv_cancel₀ hw0.ne', one_mul] at this
  have h5 := w_le_Wloss (D i) H.hδ0.le x
  have hCk : 0 ≤ H.G.C₀ ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hC.le _
  have hη0 : 0 ≤ ‖η‖ := norm_nonneg _
  rw [hmax]
  have h1' : formNorm ((D i).φ x) (S.toForm η x) ≤ H.G.C₀ ^ ((3 : ℝ) / 2) * ‖f 0‖ := by
    have := h1; push_cast at this; exact this
  calc formNorm ((D i).φ x) (S.toForm η x) ≤ H.G.C₀ ^ ((3 : ℝ) / 2) * ‖f 0‖ := h1'
    _ ≤ H.G.C₀ ^ ((3 : ℝ) / 2) * ((D i).w δ x * ‖η‖) := by
        gcongr
    _ ≤ H.G.C₀ ^ ((3 : ℝ) / 2) * (Wloss D δ i * ‖η‖) := by
        gcongr
        exact h5
    _ = _ := by ring

-- `AdmPair` (the multiplier normalisation of `𝔙`) is defined in `AdmPair.lean`.

/-- **Lemma (smooth data from `SolvSmooth`).** If `SolvSmooth` holds for the slice `𝔤*(𝖳η) = 0` and
`AdmPair`, then with `Sm` = smooth triples and `Dm` = smooth data the fields `hsolv`, `h0`, `hND` of
`AnalyticPackageS` hold, provided `δ'` is below the positivity threshold scaled by `W_δ` (so that
`Q_φ(η)` is smooth for smooth `η`). Proof: `memX`, `memV`, `memY`, `inj4`; `T₁(φ)` smooth;
`Q_φ(η)` smooth (`contDiffOn_Theta`, `exists_isPositive_add`, `sup_bound`). -/
theorem smooth_data (H : L2Hyps D α δ) :
    ∃ cpos : ℝ, 0 < cpos ∧ ∀ i (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) (P : S.X →L[ℝ] S.Y)
      (μ : S.V →L[ℝ] S.Y) (N : S.X → S.Y) (e : S.Y) (δ' : ℝ),
      SolvSmooth (D i) (GaugeCondT (D i).φ) (AdmPair (D i)) →
      (∀ η, S.toForm4 (P η) = (D i).P (S.toForm η)) →
      (∀ v, S.toForm4 (μ v) = muGen (D i).φ (S.toVF v) (S.toFn v)) →
      S.toForm4 e = (D i).T₁ →
      (∀ η, ‖η‖ ≤ δ' → S.toForm4 (N η) = -(D i).τ₀ • (D i).Q (S.toForm η)) →
      δ' ≤ cpos / Wloss D δ i →
      ∃ (Sm : Set (S.X × S.V)) (Dm : Set S.Y), (∀ f ∈ Dm, ∃ z ∈ Sm, P z.1 - μ z.2 = f) ∧
        (0 : S.X × S.V) ∈ Sm ∧ ∀ z ∈ Sm, ‖z‖ ≤ δ' → -(e + N z.1) ∈ Dm := by
  obtain ⟨c₀, hc₀, hpos⟩ := exists_isPositive_add
  obtain ⟨Cs, hCs, hsup⟩ := sup_bound H
  refine ⟨c₀ / (2 * (Cs + 1)), by positivity, ?_⟩
  intro i S P μ N e δ' hSolv hP hμ he hN hδ'
  refine ⟨{z | TauCeti.IsSmoothForm 𝓘₇ ∞ (S.toForm z.1) ∧
      ContMDiff 𝓘₇ (𝓘(ℝ, E7).prod 𝓘(ℝ, E7)) ∞
        (fun x => (⟨x, S.toVF z.2 x⟩ : TangentBundle 𝓘₇ (D i).M)) ∧
      ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ (S.toFn z.2)},
    {f | TauCeti.IsSmoothForm 𝓘₇ ∞ (S.toForm4 f)}, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨η, V, u, hη, hV, hu, hsl, hadm, heq⟩ := hSolv _ hf
    obtain ⟨x, hx⟩ := S.memX η hη hsl
    obtain ⟨v, hv1, hv2⟩ := S.memV V u hV hu hadm.1 hadm.2
    refine ⟨(x, v), ⟨?_, ?_, ?_⟩, S.inj4 ?_⟩
    · simpa [hx] using hη
    · simpa [hv1] using hV
    · simpa [hv2] using hu
    · rw [map_sub, hP, hμ, hx, hv1, hv2]
      exact heq
  · refine ⟨?_, ?_, ?_⟩
    · simpa using TauCeti.IsSmoothForm.zero (I := 𝓘₇) (M := (D i).M) (F := ℝ) (k := 3) ∞
    · have := Bundle.contMDiff_zeroSection (IB := 𝓘₇) (n := ∞) (F := E7) ℝ (TangentSpace 𝓘₇ (M := (D i).M))
      simp only [Prod.snd_zero, map_zero]
      exact this
    · simp only [Prod.snd_zero, map_zero]
      exact contMDiff_const (c := (0 : ℝ))
  · intro z hz hzδ
    obtain ⟨hz1, -, -⟩ := hz
    have hη : ‖z.1‖ ≤ δ' := (norm_fst_le z).trans hzδ
    have hW := Wloss_ge_one D δ i
    have hWpos : 0 < Wloss D δ i := lt_of_lt_of_le one_pos hW
    have hWδ : Wloss D δ i * δ' ≤ c₀ / (2 * (Cs + 1)) := by
      have := (le_div_iff₀ hWpos).1 hδ'
      linarith
    have hsm : ∀ x, formNorm ((D i).φ x) (S.toForm z.1 x) < c₀ := by
      intro x
      have h1 := hsup i S z.1 x
      have h2 : Cs * Wloss D δ i * ‖z.1‖ ≤ Cs * (c₀ / (2 * (Cs + 1))) := by
        calc Cs * Wloss D δ i * ‖z.1‖ ≤ Cs * Wloss D δ i * δ' :=
              mul_le_mul_of_nonneg_left hη (by positivity)
          _ = Cs * (Wloss D δ i * δ') := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hWδ hCs
      have h3 : Cs * (c₀ / (2 * (Cs + 1))) < c₀ := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    have hposx : ∀ x, IsPositive ((D i).φ x + S.toForm z.1 x) :=
      fun x => hpos _ _ ((D i).positive x) (hsm x)
    have hQ : TauCeti.IsSmoothForm 𝓘₇ ∞ ((D i).Q (S.toForm z.1)) :=
      isSmoothForm_thetaRem (D i).φ (S.toForm z.1) (D i).smooth hz1 (D i).positive hposx
    show TauCeti.IsSmoothForm 𝓘₇ ∞ (S.toForm4 (-(e + N z.1)))
    rw [map_neg, map_add, he, hN _ hη]
    exact ((isSmoothForm_T₁ (D i)).add (hQ.smul (-(D i).τ₀) |> fun h => by simpa [neg_smul] using h)).neg

/-- **Regularity on the spaces (proved from `regularity`).** There is `c > 0` (depending on the atlas constants) such that
every element of the slice space solving the nearly parallel equation with `|η|_{g_φ} ≤ c` is
smooth. -/
theorem regular_on_spaces (H : L2Hyps D α δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ i (S : Spaces (D i) (H.G.atlas i) δ (H.κ i)) (η : S.X),
      (∀ x, atPoint (k := 4) (TauCeti.mextDeriv (fun y => (D i).φ y + S.toForm η y)) x =
        (D i).τ₀ • Theta ((D i).φ x + S.toForm η x)) →
      (∀ x, formNorm ((D i).φ x) (S.toForm η x) ≤ c) →
      TauCeti.IsSmoothForm 𝓘₇ ∞ (S.toForm η) := by
  obtain ⟨c, hc, hreg⟩ := regularity (C₀ := H.G.C₀) H.G.c₀_pos H.hα H.hα1
  refine ⟨c, hc, fun i S η heq hsmall => hreg (D i) (H.G.atlas i) (S.toForm η)
    (S.c1X η) ?_ (S.sliceX η) heq hsmall⟩
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (S.finX η))
    ((H.G.atlas i).weightedNorm_zero_le_of_nonpos 1 H.hδ0.le 0 (S.toForm η))

/-- **Lemma (assembly of the package).** For large index there is an `AnalyticPackageS` that is
`Small`, `Regular` for the universal threshold of `regularity`, with `C_sup·2C₄‖e‖ ≤ b i → 0`.
Proof (bookkeeping): `exists_spaces` (choice), then `exists_P`, `exists_mu`, `exists_noether`,
`hcor_of_ED`, `hEg_of_Eg`, `exists_nonlinear`, `multiplier_bound` with `r = 2C₄C_Tϑ`, `sup_bound`,
`smooth_data`, fill the fields; `Small`: `ε = εN → 0`, `θ = C_θW_δ r → 0` (as `ϑW_δ → 0`),
`2C₄‖e‖ ≤ 2C₄C_Tϑ ≤ c_δ/W_δ ≤ δ'` and `2C₄²L_q‖e‖ ≤ 2C₄²C₃C_T ϑW_δ < 1` eventually;
`b i = C_sW_δ · 2C₄C_Tϑ → 0`; `Regular` from `regular_on_spaces`. -/
theorem eventually_package (H : L2Hyps D α δ)
    (hS : ∀ᶠ i in atTop, SolvSmooth (D i) (GaugeCondT (D i).φ) (AdmPair (D i))) :
    ∃ c : ℝ, 0 < c ∧ ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ ∀ᶠ i in atTop,
      ∃ Pk : AnalyticPackageS (D i), Pk.Small ∧ Pk.Regular c ∧
        Pk.Csup * (2 * Pk.C4 * ‖Pk.e‖) ≤ b i := by
  obtain ⟨c, hc, hreg⟩ := regular_on_spaces H
  obtain ⟨Cμ, Ck, hCμ, hCk, hmu⟩ := exists_mu H
  obtain ⟨CB, hCB, εN, hεN, hnoe⟩ := exists_noether H
  obtain ⟨Ce, hCe, hcor⟩ := hcor_of_ED H
  obtain ⟨Cg, hCg, hEg⟩ := hEg_of_Eg H
  obtain ⟨CT, C₃, cδ, hcδ, ϑ, hϑ, hϑW, hnl⟩ := exists_nonlinear H
  obtain ⟨Cθ, r₀, hr₀, hmult⟩ := multiplier_bound H
  obtain ⟨Cs, hCs, hsup⟩ := sup_bound H
  obtain ⟨cpos, hcpos, hsm⟩ := smooth_data H
  set C4 : ℝ := inverseConst Ce Cg CB Cμ Ck with hC4def
  have hC4 : 0 ≤ C4 := by
    simp only [hC4def, inverseConst]; positivity
  have hW1 := Wloss_ge_one D δ
  -- the rate sequences
  set W : ℕ → ℝ := Wloss D δ with hWdef
  have hWp : ∀ i, 0 < W i := fun i => lt_of_lt_of_le one_pos (hW1 i)
  have hϑW' : Tendsto (fun i => ϑ i * W i) atTop (𝓝 0) := hϑW
  -- r i = 2 C4 CT ϑ
  set r : ℕ → ℝ := fun i => 2 * C4 * (CT * ϑ i) with hrdef
  have hrW : Tendsto (fun i => r i * W i) atTop (𝓝 0) := by
    have := (hϑW'.const_mul (2 * C4 * CT))
    simpa [hrdef, mul_assoc, mul_left_comm, mul_comm] using this
  refine ⟨c, hc, fun i => Cs * (r i * W i), ?_, ?_⟩
  · simpa using (hrW.const_mul Cs)
  have hθ : Tendsto (fun i => Cθ * (W i * r i)) atTop (𝓝 0) := by
    simpa [mul_comm] using (hrW.const_mul Cθ)
  have hLq : Tendsto (fun i => 2 * C4 ^ 2 * (C₃ * (CT * (ϑ i * W i)))) atTop (𝓝 0) := by
    have := hϑW'.const_mul (2 * C4 ^ 2 * (C₃ * CT))
    simpa [mul_assoc] using this
  have h1 : ∀ᶠ i in atTop, Cg * εN i ≤ 1 / 2 := by
    have : Tendsto (fun i => Cg * εN i) atTop (𝓝 0) := by simpa using hεN.const_mul Cg
    exact this.eventually (ge_mem_nhds (by norm_num))
  have h2 : ∀ᶠ i in atTop, 2 * Ce * (Cμ + Ck) * Cg * εN i ≤ 1 / 2 := by
    have : Tendsto (fun i => 2 * Ce * (Cμ + Ck) * Cg * εN i) atTop (𝓝 0) := by
      simpa using hεN.const_mul (2 * Ce * (Cμ + Ck) * Cg)
    exact this.eventually (ge_mem_nhds (by norm_num))
  have h3 : ∀ᶠ i in atTop, Cg * (Cθ * (W i * r i)) < 1 := by
    have : Tendsto (fun i => Cg * (Cθ * (W i * r i))) atTop (𝓝 0) := by
      simpa using hθ.const_mul Cg
    exact this.eventually (gt_mem_nhds one_pos)
  have h4 : ∀ᶠ i in atTop, 2 * C4 ^ 2 * (C₃ * (CT * (ϑ i * W i))) < 1 :=
    hLq.eventually (gt_mem_nhds one_pos)
  have h5 : ∀ᶠ i in atTop, r i * W i ≤ min (min cδ r₀) cpos :=
    hrW.eventually (ge_mem_nhds (lt_min (lt_min hcδ hr₀) hcpos))
  filter_upwards [hS, hmu, hnoe, hcor, hEg, hnl, hmult, h1, h2, h3, h4, h5]
    with i hSi hmui hnoei hcori hEgi hnli hmulti h1i h2i h3i h4i h5i
  obtain ⟨S⟩ := exists_spaces (D i) (H.G.atlas i) (H.smoothFinite i) H.G.c₀_pos H.hα H.hα1 δ (H.κ i)
    (H.kernel.smooth i)
  obtain ⟨P, hP, hdP⟩ := exists_P H i S
  obtain ⟨μ, hμ, hμb, hπμ⟩ := hmui S
  obtain ⟨B, 𝔻, hB, h𝔻, hBb, hBμ, hBP⟩ := hnoei S P μ hP hμ
  have hcor' := hcori S P hP hdP
  have hEg' := hEgi S 𝔻 h𝔻
  obtain ⟨N, e, δ', Lq, he, heb, hN0, hδ'lb, hLq, hNδ, hNlip⟩ := hnli S
  have hWi := hWp i
  set δ2 : ℝ := min δ' (cpos / W i) with hδ2
  have hδ2a : δ2 ≤ δ' := min_le_left _ _
  have hδ2b : δ2 ≤ cpos / W i := min_le_right _ _
  have hNδ2 : ∀ η : S.X, ‖η‖ ≤ δ2 → S.toForm4 (N η) = -(D i).τ₀ • (D i).Q (S.toForm η) :=
    fun η h => hNδ η (h.trans hδ2a)
  obtain ⟨Sm, Dm, hsolv, h0, hND⟩ := hsm i S P μ N e δ2 hSi hP hμ he hNδ2 hδ2b
  -- r bounds
  have hrb : r i * W i ≤ cδ ∧ r i * W i ≤ r₀ ∧ r i * W i ≤ cpos := by
    refine ⟨?_, ?_, ?_⟩
    · exact h5i.trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact h5i.trans ((min_le_left _ _).trans (min_le_right _ _))
    · exact h5i.trans (min_le_right _ _)
  have hr1 : r i ≤ cδ / W i := (le_div_iff₀ hWi).2 hrb.1
  have hr2 : r i ≤ r₀ / W i := (le_div_iff₀ hWi).2 hrb.2.1
  have hr3 : r i ≤ cpos / W i := (le_div_iff₀ hWi).2 hrb.2.2
  have hrδ' : r i ≤ δ' := hr1.trans (by
    have := hδ'lb; exact this)
  have hrδ2 : r i ≤ δ2 := le_min hrδ' hr3
  have hCTϑ : 0 ≤ CT * ϑ i := (norm_nonneg e).trans heb
  have he2 : 2 * C4 * ‖e‖ ≤ r i := by
    simp only [hrdef]; nlinarith [norm_nonneg e]
  have hr0 : 0 ≤ r i := by simp only [hrdef]; positivity
  have hLq0 : (0:ℝ) ≤ Lq := Lq.2
  have hC₃ : 0 ≤ C₃ * W i := hLq0.trans hLq
  have hmain := hmulti S P μ 𝔻 N e δ2 hP hμ h𝔻 he hNδ2 (r i) hrδ2 hr2
  refine ⟨{
    X := S.X
    V := S.V
    Y := S.Y
    W := S.W
    toForm := S.toForm
    toForm4 := S.toForm4
    P := P
    μ := μ
    B := B
    𝔻 := 𝔻
    πK := S.πK
    N := N
    e := e
    δ := δ2
    Ce := Ce
    Cg := Cg
    CB := CB
    Cμ := Cμ
    Ck := Ck
    ε := εN i
    θ := Cθ * (W i * r i)
    Lq := Lq
    Csup := Cs * W i
    hCe := hCe, hCg := hCg, hCB := hCB, hCμ := hCμ, hCk := hCk,
    hCsup := by positivity, hP := hP, hN := hNδ2, he := he, hC1 := S.c1X,
    hsup := fun η x => by
      have := hsup i S η x
      simpa [mul_assoc] using this,
    hπK := fun f => by
      have h := S.normY f
      have h1 : 0 ≤ (((H.G.atlas i).weightedNorm 0 δ 1 (S.toForm4 f)).toReal) := ENNReal.toReal_nonneg
      have h2 : 0 ≤ |(D i).τ₀|⁻¹ * ((H.G.atlas i).weightedNorm 0 δ 1 (S.dY f)).toReal := by
        positivity
      linarith,
    hcor := hcor', hEg := hEg', hB := hBb, hBμ := hBμ, hBP := hBP, hμ := hμb, hπμ := hπμ,
    hN0 := hN0,
    hNlip := fun η hη η' hη' => hNlip η (closedBall_subset_closedBall hδ2a hη) η'
      (closedBall_subset_closedBall hδ2a hη'),
    hmult := ?_, Sm := Sm, Dm := Dm, hsolv := hsolv, h0 := h0, hND := hND }, ?_, ?_, ?_⟩
  · intro η v heq hη hv
    have hη' : ‖η‖ ≤ r i := hη.trans he2
    have hv' : ‖v‖ ≤ r i := hv.trans he2
    have := hmain η v heq hη' hv'
    simpa [mul_assoc] using this
  · refine ⟨h1i, h2i, h3i, he2.trans hrδ2, ?_⟩
    have hq : (Lq : ℝ) * ‖e‖ ≤ (C₃ * W i) * (CT * ϑ i) :=
      mul_le_mul hLq heb (norm_nonneg _) hC₃
    have hC42 : 0 ≤ 2 * C4 ^ 2 := by positivity
    calc 2 * C4 ^ 2 * (Lq : ℝ) * ‖e‖ = 2 * C4 ^ 2 * ((Lq : ℝ) * ‖e‖) := by ring
      _ ≤ 2 * C4 ^ 2 * ((C₃ * W i) * (CT * ϑ i)) := mul_le_mul_of_nonneg_left hq hC42
      _ = 2 * C4 ^ 2 * (C₃ * (CT * (ϑ i * W i))) := by ring
      _ < 1 := h4i
  · exact fun η h1 h2 => hreg i S η h1 h2
  · show Cs * W i * (2 * C4 * ‖e‖) ≤ Cs * (r i * W i)
    have : Cs * W i * (2 * C4 * ‖e‖) ≤ Cs * W i * r i :=
      mul_le_mul_of_nonneg_left he2 (by positivity)
    linarith [show Cs * W i * r i = Cs * (r i * W i) by ring]

/-- **The top theorem of L2 (proved from `eventually_package`).** Under all hypotheses of the
existence part (`L2Hyps`: the scales assumption, the bounded-geometry assumption with transitions, the torsion
assumption, the approximate-kernel assumption, the reduced-operator assumption, the amended models assumption) and smooth solvability for large index, for large index there is a
smooth nearly parallel correction `φ + η` with `|η|_{g_φ} ≤ e i → 0`. -/
theorem existence_main (H : L2Hyps D α δ)
    (hS : ∀ᶠ i in atTop, SolvSmooth (D i) (GaugeCondT (D i).φ) (AdmPair (D i))) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, ∃ η, IsNearlyParallelCorrection (D i) (e i) η := by
  obtain ⟨c, hc, b, hb, hev⟩ := eventually_package H hS
  obtain ⟨c₀, hc₀, hpos⟩ := exists_isPositive_add
  refine ⟨b, hb, ?_⟩
  have hlt : ∀ᶠ i in atTop, b i < min c₀ c := hb.eventually (gt_mem_nhds (lt_min hc₀ hc))
  filter_upwards [hev, hlt] with i ⟨Pk, hs, hr, hbi⟩ hl
  obtain ⟨η, hsupη, heqη⟩ := Pk.exists_solution hs
  have hsup' : ∀ x, formNorm ((D i).φ x) (Pk.toForm η x) ≤ b i :=
    fun x => (hsupη x).trans hbi
  exact ⟨Pk.toForm η, hr η heqη (fun x => (hsup' x).trans (hl.le.trans (min_le_right _ _))),
    fun x => hpos _ _ ((D i).positive x) ((hsup' x).trans_lt (hl.trans_le (min_le_left _ _))),
    heqη, hsup'⟩

end Existence
end EinsteinSmallDiameter
