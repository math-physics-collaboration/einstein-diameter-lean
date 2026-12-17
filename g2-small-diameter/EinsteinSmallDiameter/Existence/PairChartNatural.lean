import EinsteinSmallDiameter.Existence.PairChartDefs
import EinsteinSmallDiameter.Existence.PairChartNaturalAux3

/-!
# Pair chart layer, part C: naturality of `𝔻̂` under local diffeomorphisms and scaling

ONE naturality statement,
`dhatComp_natural` (arbitrary manifold `N`, arbitrary smooth map `c` with invertible differential on
an open set, scaling `s > 0`), serves the three consumers that needed three separate copies in the
3-form case (`csn_dT_natural`, `dT_natural_map`, `bcs4a_dT_scaled`): the scale-atlas charts
(`chartReading_dhat_natural`), the flat model charts (`BlowupPairFlat.lean`), the core charts
(`BlowupPairCore.lean`), and linear maps (`pcs_pullAlt`, the `GL(7)`-naturality of the symbol).

Scaling: with `φ̃ = s³c^*φ`, `ṽ = s c^*v`, `f̃ = c^*f` one has
`g̃ = s²c^*g`, `ṽ♯ = s⁻¹c⁻¹_*v♯`, `Θ(φ̃) = s⁴c^*Θ(φ)`, so `ι_{ṽ♯}Θ(φ̃) + f̃φ̃ = s³c^*(ι_{v♯}ψ + fφ)`,
`vol_φ̃ = s⁷c^*vol` and `𝔻̃ = c^*𝔻` (weight `s⁰`); `∗_{g̃} = s^{7−2k}∗` on `k`-forms gives
`d*_{g̃}ṽ = s⁻¹c^*(d*v)`. These are exactly the factors `ρ^{1−k}` (`k = 1` for `𝔻`, `k = 0` for
`d*V♭`) of the weighted norm `C^{0,α}_{δ;1}` when `s = ρ(x)⁻¹`.

Main statements: `dhatComp_natural`, `chartReading_dhat_natural`, `pcs_pullAlt`.
-/

open Metric Set
open scoped NNReal ENNReal Manifold ContDiff

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- **Lemma (naturality of `𝔻̂`).** For a smooth positive `φ` and `C¹` forms
`v` (degree 1), `f` (degree 0) on `N`, a map `c : ℝ⁷ → N` smooth on the open `V` with invertible
differential there, and `s > 0`: at every `p ∈ V`,
`dhatComp (s³c^*φ) (s c^*v) (c^*f) p = (c^*(𝔻 part at c p), s⁻¹ c^*(d* part at c p))`.
Proof plan: copy the structure of `bcs4a_dT_scaled` (`BlowupCoreSplit4Aux1.lean`) / `csn_dT_natural`
(`ChartSystemAuxNat2.lean`): (1) exterior derivative commutes with `chartReading` on `V`
(`chartReading_mextDeriv`-type lemma used there; needs the integrands `C¹`: `pcSharp` smooth in `w`,
`Theta` smooth, `starφ` smooth); (2) pointwise algebraic naturality under `pullAlt B`, `B = Dc(p)`
invertible, and under `w ↦ s³w`: `pcSharp (B^*w) (B^*v) = B⁻¹ pcSharp w v` and
`pcSharp (s³w) (s v) = s⁻¹ pcSharp w v` (from `pcSharp_pcFlat`, `pcFlat` natural via frames),
`ι_{B⁻¹V}(B^*ψ) = B^*(ι_Vψ)` (interior of a pulled-back form), `Theta_pullAlt`, `Θ(s³w) = s⁴Θ(w)`,
`topRatio (B^*w) (B^*τ) = topRatio w τ` and `topRatio (s³w) (s⁷τ) = topRatio w τ` (`volφ` natural: frame
of `B^*w` is `frame w ∘ B` up to the stabiliser, which has determinant `1`, `csn_star0_stab`),
`basisForm` of `Z ↦ F(BZ)` is `B^*basisForm F`, `csn_starφ_pullAlt` and `∗_{s³w} = s^{7−2k}∗_w`
(`bcs5_kernel_smul`-type scaling). Truth: classical naturality; scaling factors re-derived in the module
docstring. -/
theorem dhatComp_natural {N : Type} [TopologicalSpace N] [ChartedSpace E7 N] [IsManifold 𝓘₇ ∞ N]
    [T2Space N] (φ : TauCeti.RoughForm 𝓘₇ N ℝ 3) (hφ : TauCeti.IsSmoothForm 𝓘₇ ∞ φ)
    (hpos : ∀ q, IsPositive (atPoint (k := 3) φ q)) (v : TauCeti.RoughForm 𝓘₇ N ℝ 1)
    (f : TauCeti.RoughForm 𝓘₇ N ℝ 0) (hv : TauCeti.IsSmoothForm 𝓘₇ 1 v)
    (hf : TauCeti.IsSmoothForm 𝓘₇ 1 f) {c : E7 → N} {V : Set E7} (hV : IsOpen V)
    (hc : ContMDiffOn 𝓘₇ 𝓘₇ ∞ c V) (hinv : ∀ p ∈ V, (mfderiv 𝓘₇ 𝓘₇ c p).IsInvertible) {s : ℝ}
    (hs : 0 < s) :
    ∀ p ∈ V,
      dhatComp (M := E7) (fun q => s ^ 3 • chartReading c φ q) (fun q => s • chartReading c v q)
        (chartReading c f) p =
      ((dhatComp φ v f (c p)).1.compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ c p),
        s⁻¹ • (dhatComp φ v f (c p)).2.compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ c p)) := by
  intro p hp
  refine Prod.ext (pcn_comp1 φ hφ hpos v f hv hf hV hc hinv hs p hp) ?_
  refine ContinuousAlternatingMap.ext (fun u => ?_)
  show codiff1 (M := E7) (fun q => s ^ 3 • chartReading c φ q) (fun q => s • chartReading c v q) p =
    s⁻¹ * codiff1 φ v (c p)
  exact pcn_comp2 φ hφ hpos v hv hV hc hinv hs p hp

/-- **Lemma (scale-atlas form).** In the chart `Φ_x` rescaled by `ρ(x)`:
the readings of `𝔻(V,u)` and of `ρ(x)·d*V♭` (the normalisations `ρ^{1−k}` of `C^{0,α}_{δ;1}`) are
`dhatComp` of the rescaled readings `φ̃ = ρ⁻³Φ^*φ`, `ṽ = ρ⁻¹Φ^*V♭`, `f̃ = Φ^*u`.
Proof: `dhatComp_natural` with `N = D.M`, `c = A.chart x`, `V = ball 0 c₀` (`A.smooth`,
`A.isInvertible`), `s = ρ(x)⁻¹` (so `s⁻¹ = ρ(x)`), `D.smooth`, `D.positive`;
`diracForm_eq_dhatComp`; `chartReading c ω p = (ω (c p)).compContinuousLinearMap (mfderiv c p)` is the
definition of `chartReading`; `IsSmoothForm 1 (ofFunction u)` from `isSmoothForm_ofFunction_iff`. -/
theorem chartReading_dhat_natural (D : G2Datum) {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)
    (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ)
    (hV : TauCeti.IsSmoothForm 𝓘₇ 1 (flatφ D.φ V)) (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 u) (x : D.M) :
    ∀ p ∈ ball (0 : E7) c₀,
      (chartReading (A.chart x) (diracForm D.φ V u) p,
        D.ρ x • chartReading (A.chart x)
          (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ V))) p) =
      dhatComp (M := E7) (fun q => (D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) D.φ q)
        (fun q => (D.ρ x)⁻¹ • chartReading (A.chart x) (flatφ D.φ V) q)
        (chartReading (A.chart x) (TauCeti.RoughForm.ofFunction 𝓘₇ u)) p := by
  intro p hp
  have hs : 0 < (D.ρ x)⁻¹ := inv_pos.mpr (D.ρ_pos x)
  have hf : TauCeti.IsSmoothForm 𝓘₇ 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u) :=
    (TauCeti.isSmoothForm_ofFunction_iff (I := 𝓘₇)).2 hu
  rw [dhatComp_natural (N := D.M) D.φ D.smooth D.positive (flatφ D.φ V)
    (TauCeti.RoughForm.ofFunction 𝓘₇ u) hV hf isOpen_ball (A.smooth x).contMDiffOn (A.isInvertible x) hs p hp]
  refine Prod.ext ?_ ?_
  · show (atPoint (k := 1) (diracForm D.φ V u) (A.chart x p)).compContinuousLinearMap
      (mfderiv 𝓘₇ 𝓘₇ (A.chart x) p) = _
    rw [diracForm_eq_dhatComp]
  · show D.ρ x • (atPoint (k := 0) (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ V)))
      (A.chart x p)).compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ (A.chart x) p) = _
    rw [inv_inv]
    rfl

/-- `mfderiv` of a linear automorphism of `ℝ⁷` (as a map of the manifold `ℝ⁷`) is the map itself. -/
theorem pcn_mfderiv_linear (A : E7 ≃L[ℝ] E7) (q : E7) :
    mfderiv 𝓘₇ 𝓘₇ (A : E7 → E7) q = (A : E7 →L[ℝ] E7) := by
  rw [mfderiv_eq_fderiv]
  exact A.fderiv

/-- `symDH w j` is homogeneous in `x` (from the matrices `symA` of `pcs_symbols`). -/
theorem pcn_symDH_smul (w : Alt 3) (hw : IsPositive w) (j : Fin 7) (c : ℝ) (x : Alt 1 × Alt 0) :
    symDH w j (c • x) = c • symDH w j x := by
  obtain ⟨symA, symB, h1, h2, -, -⟩ := pcs_symbols
  apply pcCoord.injective
  rw [← h1 w hw j (c • x), map_smul pcCoord c x, map_smul (symA w j), h1 w hw j x,
    map_smul pcCoord c (symDH w j x)]

/-- `symBDH w L` vanishes at `0` (from the matrices `symB` of `pcs_symbols`). -/
theorem pcn_symBDH_zero (w : Alt 3) (hw : IsPositive w) (L : E7 →L[ℝ] Alt 3) :
    symBDH w L (0 : Alt 1 × Alt 0) = 0 := by
  obtain ⟨symA, symB, h1, h2, -, -⟩ := pcs_symbols
  apply pcCoord.injective
  rw [← h2 w hw L, map_zero, map_zero]

/-- **Lemma (`GL(7)`-naturality of the symbol).** For positive `w` and
`A ∈ GL(7)`: `symDH (A^*w) j (A^*x) = A^*(∑ₗ (A⁻¹)ⱼₗ symDH w l x)` (componentwise pull-back; the
symbol of the natural operator `𝔻̂` at the covector `eʲ∘A⁻¹`). Analogue of `symDT_pullAlt`.
Proof: `dhatComp_natural` with `N = E7`, `c = A` (linear, `V = univ`), `s = 1`, `p = 0`, applied to
the constant background `w` and the linear forms `q ↦ (A⁻¹q)ⱼ x`, whose pull-backs by `A` are
`q ↦ qⱼ A^*x`; linearity of `symDH w l` in the covector index (`∑ₗ`) by linearity of `dhatComp` in
the forms (as in `pcs_symbols`). -/
theorem pcs_pullAlt (A : E7 ≃L[ℝ] E7) (w : Alt 3) (hw : IsPositive w) (j : Fin 7)
    (x : Alt 1 × Alt 0) :
    symDH (pullAlt (A : E7 →L[ℝ] E7) w) j
        (pullAlt (A : E7 →L[ℝ] E7) x.1, pullAlt (A : E7 →L[ℝ] E7) x.2) =
      (pullAlt (A : E7 →L[ℝ] E7) (∑ l, E7.coord j (A.symm (E7.e l)) • symDH w l x).1,
        pullAlt (A : E7 →L[ℝ] E7) (∑ l, E7.coord j (A.symm (E7.e l)) • symDH w l x).2) := by
  set L : E7 →L[ℝ] ℝ := (E7.coord j).comp (A.symm : E7 →L[ℝ] E7) with hL
  let φ0 : TauCeti.RoughForm 𝓘₇ E7 ℝ 3 := fun _ => w
  let vt : TauCeti.RoughForm 𝓘₇ E7 ℝ 1 := fun y => L y • x.1
  let ft : TauCeti.RoughForm 𝓘₇ E7 ℝ 0 := fun y => L y • x.2
  have hφ : TauCeti.IsSmoothForm 𝓘₇ ∞ φ0 :=
    (TauCeti.isSmoothForm_modelSpace_iff (E := E7)).2 contDiff_const
  have hv : TauCeti.IsSmoothForm 𝓘₇ 1 vt :=
    (TauCeti.isSmoothForm_modelSpace_iff (E := E7)).2 (L.contDiff.smul contDiff_const)
  have hf : TauCeti.IsSmoothForm 𝓘₇ 1 ft :=
    (TauCeti.isSmoothForm_modelSpace_iff (E := E7)).2 (L.contDiff.smul contDiff_const)
  have hpos : ∀ q, IsPositive (atPoint (k := 3) φ0 q) := fun _ => hw
  have hcA : ContMDiffOn 𝓘₇ 𝓘₇ ∞ (A : E7 → E7) univ :=
    (A.contDiff (n := ∞)).contMDiff.contMDiffOn
  have hinv : ∀ p ∈ (univ : Set E7), (mfderiv 𝓘₇ 𝓘₇ (A : E7 → E7) p).IsInvertible :=
    fun p _ => ⟨A, (pcn_mfderiv_linear A p).symm⟩
  have hnat := dhatComp_natural (N := E7) φ0 hφ hpos vt ft hv hf isOpen_univ hcA hinv
    (s := 1) one_pos 0 (mem_univ _)
  have hmf0 : mfderiv 𝓘₇ 𝓘₇ (A : E7 → E7) 0 = (A : E7 →L[ℝ] E7) := pcn_mfderiv_linear A 0
  have e1 : (fun q : E7 => (1 : ℝ) ^ 3 • chartReading (A : E7 → E7) φ0 q) =
      fun _ => pullAlt (A : E7 →L[ℝ] E7) w := by
    funext q
    rw [one_pow, one_smul]
    show w.compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ (A : E7 → E7) q) = _
    rw [pcn_mfderiv_linear]; rfl
  have hLA : ∀ q : E7, L (A q) = (show EuclideanSpace ℝ (Fin 7) from q) j := by
    intro q
    show E7.coord j (A.symm (A q)) = _
    rw [A.symm_apply_apply]
    rfl
  have e2 : (fun q : E7 => (1 : ℝ) • chartReading (A : E7 → E7) vt q) =
      fun p => ((show EuclideanSpace ℝ (Fin 7) from p) j) • pullAlt (A : E7 →L[ℝ] E7) x.1 := by
    funext q
    rw [one_smul]
    show (L (A q) • x.1).compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ (A : E7 → E7) q) = _
    rw [pcn_mfderiv_linear, hLA]
    ext v; rfl
  have e3 : chartReading (A : E7 → E7) ft =
      fun p => ((show EuclideanSpace ℝ (Fin 7) from p) j) • pullAlt (A : E7 →L[ℝ] E7) x.2 := by
    funext q
    show (L (A q) • x.2).compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ (A : E7 → E7) q) = _
    rw [pcn_mfderiv_linear, hLA]
    ext v; rfl
  have hsym : symDH (pullAlt (A : E7 →L[ℝ] E7) w) j
      (pullAlt (A : E7 →L[ℝ] E7) x.1, pullAlt (A : E7 →L[ℝ] E7) x.2) =
      dhatComp (M := E7) (fun q => (1 : ℝ) ^ 3 • chartReading (A : E7 → E7) φ0 q)
        (fun q => (1 : ℝ) • chartReading (A : E7 → E7) vt q) (chartReading (A : E7 → E7) ft) 0 := by
    rw [e1, e2, e3]
    rfl
  have hsingle : ∀ l : Fin 7, (EuclideanSpace.single l (1 : ℝ) : E7) = E7.e l := by
    intro l
    ext i
    simp [E7.e, E7.ofFun]
  have hsum : dhatComp (M := E7) φ0 vt ft 0 = ∑ l, E7.coord j (A.symm (E7.e l)) • symDH w l x := by
    have hbg : ContDiffOn ℝ 2 (fun p : E7 => atPoint (k := 3) φ0 p) univ := contDiffOn_const
    have hv' : ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := 1) vt p) univ :=
      (L.contDiff.smul contDiff_const).contDiffOn
    have hf' : ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := 0) ft p) univ :=
      (L.contDiff.smul contDiff_const).contDiffOn
    rw [pcs_jet isOpen_univ φ0 vt ft hbg (fun p _ => hw) hv' hf' (mem_univ 0)]
    have hd1 : ∀ l : Fin 7, fderiv ℝ (fun q : E7 => atPoint (k := 1) vt q) 0 (EuclideanSpace.single l 1) =
        L (E7.e l) • x.1 := by
      intro l
      have : (fun q : E7 => atPoint (k := 1) vt q) = ⇑(L.smulRight x.1) := rfl
      rw [this, ContinuousLinearMap.fderiv, hsingle]
      rfl
    have hd0 : ∀ l : Fin 7, fderiv ℝ (fun q : E7 => atPoint (k := 0) ft q) 0 (EuclideanSpace.single l 1) =
        L (E7.e l) • x.2 := by
      intro l
      have : (fun q : E7 => atPoint (k := 0) ft q) = ⇑(L.smulRight x.2) := rfl
      rw [this, ContinuousLinearMap.fderiv, hsingle]
      rfl
    have hconst : fderiv ℝ (fun q : E7 => atPoint (k := 3) φ0 q) 0 = 0 := by
      have : (fun q : E7 => atPoint (k := 3) φ0 q) = fun _ => w := rfl
      rw [this]; exact fderiv_const_apply w
    have hzero : (atPoint (k := 1) vt 0, atPoint (k := 0) ft 0) = (0 : Alt 1 × Alt 0) := by
      show (L 0 • x.1, L 0 • x.2) = 0
      rw [map_zero, zero_smul, zero_smul]; rfl
    rw [hconst, hzero]
    have hB : symBDH (atPoint (k := 3) φ0 0) (0 : E7 →L[ℝ] Alt 3) (0 : Alt 1 × Alt 0) = 0 :=
      pcn_symBDH_zero w hw 0
    rw [hB, add_zero]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hd1, hd0]
    have : (L (E7.e l) • x.1, L (E7.e l) • x.2) = L (E7.e l) • x := rfl
    rw [this]
    show symDH w l (L (E7.e l) • x) = _
    rw [pcn_symDH_smul w hw]
    rfl
  rw [hsym, hnat, map_zero, hsum, hmf0, inv_one, one_smul]
  rfl

end Existence
end EinsteinSmallDiameter
