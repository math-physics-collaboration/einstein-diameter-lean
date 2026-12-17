import EinsteinSmallDiameter.Existence.SolvInstStepsSplitDt
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitRAux1
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitRAux8
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitRAux11
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitRAux10
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitRAux12
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitRAux13
import EinsteinSmallDiameter.Existence.SolvInstGGRegAux6
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitRAux14

/-!
# Linear split, part R: `𝒮²`, `W_η`, `𝖱` and the Step 1 estimates

* `Sig D = 𝒮² ⊆ L²_φ(Λ³)`: forms `L²`-orthogonal to every `𝔤Z = L_Zφ`, `Z` smooth (closed);
* `starL2F`, `thetaL2F`: the extensions of `⋆_φ : Λ⁴ → Λ³` and `Θ'_φ : Λ³ → Λ⁴` to `L²_φ` (pointwise maps);
* `Wm`: `η ↦ W_η ∈ H²(TM)` with `⋆Pη - 𝔤W_η ∈ 𝒮²` (`exists_Wm`); `Rop η = ⋆𝔤W_η` (the operator
  `𝖱 = ⋆𝔤G𝔤*⋆P`, written without `G`: no `L²` structure on vector fields, no `ker 𝔤`
  orthogonal complement in `L²(TM)` is needed);
* `Kop`, the compact remainder of Step 1, and the three estimates (1a), (1b), (1c).
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

/-! ### `𝒮²` and the pointwise operators on `L²` -/

/-- `𝒮² = {ζ ∈ L²_φ(Λ³) : ⟪ζ, L_Zφ⟫ = 0 for every smooth vector field Z}`. -/
def Sig (D : G2Datum) : Submodule ℝ (L2F D 3) where
  carrier := {ζ | ∀ Z : (x : D.M) → TangentSpace 𝓘₇ x, SmoothVF D.toSevenManifold Z →
    ⟪ζ, smL D 3 (D.gaugeMap Z)⟫ = 0}
  add_mem' {a b} ha hb Z hZ := by rw [inner_add_left, ha Z hZ, hb Z hZ, add_zero]
  zero_mem' Z _ := inner_zero_left _
  smul_mem' c a ha Z hZ := by rw [inner_smul_left, ha Z hZ, mul_zero]

/-- `𝒮²` is closed (an intersection of kernels of continuous functionals). -/
theorem isClosed_Sig (D : G2Datum) : IsClosed ((Sig D : Submodule ℝ (L2F D 3)) : Set (L2F D 3)) := by
  have : ((Sig D : Submodule ℝ (L2F D 3)) : Set (L2F D 3)) = ⋂ (Z : (x : D.M) → TangentSpace 𝓘₇ x)
      (_ : SmoothVF D.toSevenManifold Z), {ζ | ⟪ζ, smL D 3 (D.gaugeMap Z)⟫ = 0} := by
    ext ζ; simp [Sig]
  rw [this]
  exact isClosed_iInter fun Z => isClosed_iInter fun _ =>
    isClosed_eq (continuous_id.inner continuous_const) continuous_const

instance completeSpace_Sig (D : G2Datum) : CompleteSpace (Sig D) := (isClosed_Sig D).completeSpace_coe

/-- **`⋆_φ : L²_φ(Λ⁴) → L²_φ(Λ³)`**, the isometric extension of the pointwise
Hodge star. Proof: `⋆_φ` is a pointwise isometry for `innerKφ` (algebra at `φ₀`, transported by
`frame`), so `‖[⋆w]‖ = ‖[w]‖` on smooth `w` (`inner_smL`); smooth classes are dense in `L²_φ`
(`smH_dense`, `toL2` an isomorphism); extend (`DenseInducing.extend` /
`LinearIsometry` extension from a dense subspace). -/
theorem exists_starL2F (D : G2Datum) : ∃ S : L2F D 4 →L[ℝ] L2F D 3,
    (∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 4, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      S (smL D 4 w) = smL D 3 (fun x => starφ (D.φ x) Models.four_add_three (w x))) ∧
    ∀ u, ‖S u‖ = ‖u‖ :=
  exists_starL2F' D

/-- The Hodge star on `L²_φ`. -/
noncomputable def starL2F (D : G2Datum) : L2F D 4 →L[ℝ] L2F D 3 := (exists_starL2F D).choose

/-- **`Θ'_φ : L²_φ(Λ³) → L²_φ(Λ⁴)`**, the bounded extension of the pointwise map
`η ↦ DΘ_φ(η)` (`|DΘ_φ η|_φ ≤ C|η|_φ` with a universal `C`: `GL(7)`-equivariance of `Θ`, value at
`φ₀`; density as in `exists_starL2F`). -/
theorem exists_thetaL2F (D : G2Datum) : ∃ T : L2F D 3 →L[ℝ] L2F D 4,
    ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      T (smL D 3 w) = smL D 4 (fun x => (fderiv ℝ Theta (D.φ x) (w x) : Alt 4)) :=
  exists_thetaL2F' D

/-- `Θ'_φ` on `L²_φ`. -/
noncomputable def thetaL2F (D : G2Datum) : L2F D 3 →L[ℝ] L2F D 4 := (exists_thetaL2F D).choose

variable {D : G2Datum} (O : SolvOps D)

/-! ### `W_η` and `𝖱` -/

/-- **Hodge-type decomposition `L²_φ(Λ³) = 𝒮² ⊕ 𝔤(H¹)`**.
Every `ζ ∈ L²_φ(Λ³)` is `ζ = σ + 𝔤W` with `σ ∈ 𝒮²`, `W ∈ H¹(TM)`. Proof plan: `𝔤 : H¹ → L²` has
closed range (`gmap_garding` + Rellich + Peetre: `isClosed_range_of_compact_estimate`), so
`toL2 ∘ 𝔤` has closed range in `L²_φ(Λ³)`; its orthogonal complement is `𝒮²` (`smV_dense`,
`gmap_sm`, continuity of `⟪ζ, ·⟫`); `Submodule.exists_add_mem_mem_orthogonal`-type decomposition
(`orthogonalProjection` onto the closed range). -/
theorem exists_gdecomp (ζ : L2F D 3) :
    ∃ W : HVF D.toSevenManifold 1, ζ - toL2 D 3 (O.gmap W) ∈ Sig D :=
  (grpD_gdecomp O ζ).imp fun _ h => h

/-- **The weak equation `𝔤*𝔤W = 𝔞(η)♯`**. If
`⋆Pη - 𝔤W ∈ 𝒮²` (`η ∈ H¹(Λ³)`, `W ∈ H¹(TM)`), then `⟪𝔤W, L_Zφ⟫ = ⟪𝔞(η), Z♭⟫` for smooth `Z`.
Proof: `⟪⋆Pη, 𝔤Z⟫ = τ₀ ∫ (τ₀⁻¹B_φ(Pη)/vol)(Z) dμ` (`integral_noether`) `= ∫ 𝔞(η)(Z) dμ`
(`noether_P`) for smooth `η`, both sides continuous in `η ∈ H¹` (`O.P`, `O.a`, `starL2F`), density;
`∫ α(Z) dμ = ⟪α, Z♭⟫` for 1-forms (`innerKφ` with `k = 1`, pointwise algebra). -/
theorem gW_weak (η : HF D.toSevenManifold 3 1) (W : HVF D.toSevenManifold 1)
    (h : starL2F D (toL2 D 4 (O.P η)) - toL2 D 3 (O.gmap W) ∈ Sig D)
    (Z : (x : D.M) → TangentSpace 𝓘₇ x) (hZ : SmoothVF D.toSevenManifold Z) :
    ⟪toL2 D 3 (O.gmap W), smL D 3 (D.gaugeMap Z)⟫ =
      ⟪toL2 D 1 (O.a η), smL D 1 (flatφ D.φ Z)⟫ :=
  grpD_gW_weak O (starL2F D) (exists_starL2F D).choose_spec.1 η W h Z hZ

/-- **`H²` regularity for `𝔤*𝔤`**. A weak solution `W ∈ H¹(TM)`
of `𝔤*𝔤W = a♯` with `a ∈ L²(Λ¹)` lies in `H²`. Proof plan: by `l2_transpose` the hypothesis says
that the distribution of `W` solves `(𝔤^†𝔤)ᵗ T_W = T_{a♯}` with `𝔤^†𝔤` a square second-order system with
positive symbol (the symbol lemma, (iii)); `Elliptic.memSobolev_of_memSobolev_localOperatorDualCLM`
(`r = 2`, starting from `T_{a♯} ∈ H⁰`); see the shared symbol sub-step of
`SolvInstStepsSplitReg.lean`. -/
theorem gg_reg (W : HVF D.toSevenManifold 1) (a : HF D.toSevenManifold 1 0)
    (h : ∀ Z : (x : D.M) → TangentSpace 𝓘₇ x, SmoothVF D.toSevenManifold Z →
      ⟪toL2 D 3 (O.gmap W), smL D 3 (D.gaugeMap Z)⟫ = ⟪toL2 D 1 a, smL D 1 (flatφ D.φ Z)⟫) :
    RegV 2 W :=
  GGR.gg_reg_main O W a h

/-- **Assembly of `W_η`.** A bounded linear choice `η ↦ W_η ∈ H²` on the
slice `𝔤*η = 0`. Proof plan: `exists_gdecomp` for `ζ = ⋆Pη`; the choice of `W` is unique in a closed
complement `Q` of the finite-dimensional `ker 𝔤 ⊆ H¹` (`Submodule.ClosedComplemented` of a
finite-dimensional subspace), linear by uniqueness, bounded by `gmap_garding` + Peetre on `Q`;
`gW_weak` + `gg_reg` give `W ∈ H²`; boundedness into `H²` by the closed graph theorem
(`(vecSCP _).inclusion` is injective and continuous). -/
theorem exists_Wm : ∃ Wm : XH O →L[ℝ] HVF D.toSevenManifold 2, ∀ x,
    starL2F D (toL2 D 4 (O.P (XH.val O x))) -
      toL2 D 3 (O.gmap ((vecSCP D.toSevenManifold).inclusion (by norm_num) (Wm x))) ∈ Sig D :=
  (grpD_exists_Wm O (starL2F D) (exists_starL2F D).choose_spec.1
    (fun W a h => gg_reg O W a h)).imp fun _ hW x Z hZ => hW x Z hZ

/-- The map `η ↦ W_η ∈ H²(TM)`. -/
noncomputable def Wm : XH O →L[ℝ] HVF D.toSevenManifold 2 := (exists_Wm O).choose

/-- **`d : H¹(Λ⁴) → L²(Λ⁵)`** compatible with the weak `d` of `SolvOps`:
`d4 (incl f) = incl5 (d41 f)`. Proof: `isWeakOp_d` (`SolvInstOpsAux2.lean`) at `s = 1`, `s' = 0`
with `exists_clm_form`; the identity on smooth `f` (`d4_sm`, `smH_incl`), density. -/
theorem exists_d41 : ∃ d41 : HF D.toSevenManifold 4 1 →L[ℝ] HF D.toSevenManifold 5 0, ∀ f,
    O.d4 ((formSCP D.toSevenManifold 4).inclusion (by norm_num) f) = incl5 (d41 f) :=
  exists_d41' O

/-- `d : H¹(Λ⁴) → L²(Λ⁵)`. -/
noncomputable def d41 : HF D.toSevenManifold 4 1 →L[ℝ] HF D.toSevenManifold 5 0 :=
  (exists_d41 O).choose

/-- `η ↦ ⋆𝔤W_η ∈ H¹(Λ⁴)`. -/
noncomputable def starGW : XH O →L[ℝ] HF D.toSevenManifold 4 1 :=
  O.star31.comp (O.gmap2.comp (Wm O))

/-- **Proved (from `exists_mkY`, `exists_d41`).** `𝖱 : X_𝒮 → 𝒴`, `𝖱η = (⋆𝔤W_η, d⋆𝔤W_η)`. -/
theorem exists_Rop : ∃ R : XH O →L[ℝ] YH O, ∀ x,
    (YH.val O (R x)).fst = (formSCP D.toSevenManifold 4).inclusion (by norm_num) (starGW O x) ∧
    (YH.val O (R x)).snd = d41 O (starGW O x) :=
  exists_mkY O (((formSCP D.toSevenManifold 4).inclusion (by norm_num)).comp (starGW O))
    ((d41 O).comp (starGW O)) fun x => (exists_d41 O).choose_spec (starGW O x)

/-- The operator `𝖱`. -/
noncomputable def Rop : XH O →L[ℝ] YH O := (exists_Rop O).choose

/-- `𝖱` satisfies `RChar` (with `W = W_η`). -/
theorem rChar_Rop : RChar O (Rop O) := fun x =>
  ⟨Wm O x, ((exists_Rop O).choose_spec x).1⟩

/-- **Noether duality on `𝒴`**: `B(f, df) = 0` iff
`⋆f ∈ 𝒮²`. Proof: `⟪B(f), Z♭⟫ = τ₀⁻¹⟪⋆f, 𝔤Z⟫` (`integral_noether` on smooth `f`, both sides
continuous on `𝒴`, density of smooth `f` in `𝒴` — or by transposition: both sides are
`⟪f, a_Z⟫ + ⟪df, b_Z⟫` with smooth `a_Z, b_Z`); smooth `Z♭` are dense among 1-forms
(`flatφ` is a pointwise isomorphism). -/
theorem B_eq_zero_iff (y : YH O) :
    O.B ((YH.val O y).fst, (YH.val O y).snd) = 0 ↔
      starL2F D (toL2 D 4 (YH.val O y).fst) ∈ Sig D :=
  GrpDB.B_zero_iff_aux O (starL2F D) (exists_starL2F D).choose_spec.1 _ _
    (show ↥(YS O) from y).2

/-- `B((P - 𝖱)η) = 0`. Proof: `B_eq_zero_iff`; `⋆(P - 𝖱)η = ⋆Pη - ⋆⋆𝔤W_η`,
`⋆⋆ = 1` on `Λ³` in dimension 7 (pointwise, `starL2F` on smooth forms, density), and
`gmap ∘ incl = incl ∘ gmap2` (density); `exists_Wm`. -/
theorem B_P_sub_R (x : XH O) :
    O.B ((YH.val O ((Pc O - Rop O) x)).fst, (YH.val O ((Pc O - Rop O) x)).snd) = 0 :=
  grpD_BPR O (starL2F D) (exists_starL2F D).choose_spec.1 (d41 O) (exists_d41 O).choose_spec
    ((Pc O - Rop O) x) (Pc O x) (Rop O x) rfl (XH.val O x) (Wm O x) (starGW O x) rfl
    ((exists_Pc O).choose_spec x).1 ((exists_Pc O).choose_spec x).2
    ((exists_Rop O).choose_spec x).1 ((exists_Rop O).choose_spec x).2
    (fun Z hZ => gW_weak O (XH.val O x) _ ((exists_Wm O).choose_spec x) Z hZ)

/-! ### Step 1 -/

/-- The compact remainder of Step 1: `(η, v) ↦ (η, v, W_η)` in `L² × L² × H¹`. -/
noncomputable def Kop : XH O × VH O →L[ℝ] HF D.toSevenManifold 3 0 ×
    (HVF D.toSevenManifold 0 × HF D.toSevenManifold 0 0) × HVF D.toSevenManifold 1 :=
  (((formSCP D.toSevenManifold 3).inclusion (by norm_num)).comp
      ((XH.valL O).comp (ContinuousLinearMap.fst ℝ _ _))).prod
    (((((vecSCP D.toSevenManifold).inclusion (by norm_num : (0 : ℝ) ≤ 1)).prodMap
        ((formSCP D.toSevenManifold 0).inclusion (by norm_num : (0 : ℝ) ≤ 1))).comp
        ((VH.valL O).comp (ContinuousLinearMap.snd ℝ _ _))).prod
      (((vecSCP D.toSevenManifold).inclusion (by norm_num : (1 : ℝ) ≤ 2)).comp
        ((Wm O).comp (ContinuousLinearMap.fst ℝ _ _))))

/-- **`Kop` is compact** (Rellich `SquareChartPartition.isCompactOperator_inclusion`
for `H¹ ⊂ L²` and `H² ⊂ H¹`; `IsCompactOperator.comp_clm`, `.prod`-type closure of compact maps). -/
theorem isCompact_Kop : IsCompactOperator (Kop O) :=
  grpD_Kop_compact O (Wm O)

/-- `𝔏_t = (P - t𝖱, -μ)` on `X_𝒮 × 𝒱`. -/
noncomputable def Lt (t : ℝ) : XH O × VH O →L[ℝ] YH O := (Pc O - t • Rop O).coprod (-(muc O))

/-! #### Helper estimates for (1b) and (1c) (in `SolvInstStepsSplitRB.lean`) -/

/-- Arithmetic of the combination of the estimates behind (1b). -/
theorem grpD_arith3 (CG α β γ lam δ w u a p l k q : ℝ) (hCG : 0 ≤ CG) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) (hl : 0 ≤ l) (hk : 0 ≤ k) (hq : 0 ≤ q)
    (hw : w ≤ CG * (u + a)) (hu : u ≤ k) (ha : a ≤ α * k + β * p)
    (hp : p ≤ lam * l + γ * k + δ * q) :
    w ≤ (CG * (1 + α + β * γ + β * lam + β * δ)) * (l + k + q) := by
  have h1 : u + a ≤ (1 + α + β * γ) * k + β * lam * l + β * δ * q := by
    have : β * p ≤ β * (lam * l + γ * k + δ * q) := mul_le_mul_of_nonneg_left hp hβ
    nlinarith
  have h2 : (1 + α + β * γ) * k + β * lam * l + β * δ * q ≤
      (1 + α + β * γ + β * lam + β * δ) * (l + k + q) := by
    have : (1 + α + β * γ + β * lam + β * δ) * (l + k + q) -
        ((1 + α + β * γ) * k + β * lam * l + β * δ * q) =
        (1 + α + β * γ + β * δ) * l + (β * lam + β * δ) * k + (1 + α + β * γ + β * lam) * q := by
      ring
    have h3 : 0 ≤ (1 + α + β * γ + β * δ) * l + (β * lam + β * δ) * k +
        (1 + α + β * γ + β * lam) * q := by positivity
    linarith
  calc w ≤ CG * (u + a) := hw
    _ ≤ CG * ((1 + α + β * γ + β * lam + β * δ) * (l + k + q)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) hCG
    _ = _ := by ring

/-- `P = (P - a - m) + a + m` in an abelian group. -/
theorem grpD_abel3 {E : Type*} [AddCommGroup E] (P a m : E) : P = P - a - m + a + m := by abel

/-- The underlying pair of `y : 𝒴`, as a continuous linear map. -/
noncomputable def grpD_YHvalL : YH O →L[ℝ] WithLp 2 (HF D.toSevenManifold 4 0 × HF D.toSevenManifold 5 0) :=
  (YS O).subtypeL

/-- The constant of `‖ι ⋆𝔤W‖_{L²} ≤ c ‖W‖_{H¹}`. -/
noncomputable def grpD_cf : ℝ :=
  ‖((toL2 D 4).symm : L2F D 4 →L[ℝ] HF D.toSevenManifold 4 0)‖ *
    ‖(toL2 D 3 : HF D.toSevenManifold 3 0 →L[ℝ] L2F D 3)‖ * ‖O.gmap‖

/-- `0 ≤ grpD_cf`. -/
theorem grpD_cf_nonneg : 0 ≤ grpD_cf O :=
  mul_nonneg (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (ContinuousLinearMap.opNorm_nonneg _))
    (ContinuousLinearMap.opNorm_nonneg _)

/-- The first component of `Kop` bounds `‖ι η‖_{L²}`. -/
theorem grpD_Kop_fst (z : XH O × VH O) :
    ‖(formSCP D.toSevenManifold 3).inclusion (show (0 : ℝ) ≤ 1 by norm_num) (XH.val O z.1)‖ ≤
      ‖Kop O z‖ :=
  norm_fst_le (Kop O z)

/-- The third component of `Kop` bounds `‖W_η‖_{H¹}`. -/
theorem grpD_Kop_third (z : XH O × VH O) :
    ‖(vecSCP D.toSevenManifold).inclusion (show (1 : ℝ) ≤ 2 by norm_num) (Wm O z.1)‖ ≤
      ‖Kop O z‖ :=
  (norm_snd_le _).trans (norm_snd_le (Kop O z))

/-- First component of `𝔏_t(η, v)`: `Pη - t ι⋆𝔤W - μ v`. -/
theorem grpD_hLt (t : ℝ) (z : XH O × VH O) :
    (YH.val O (Lt O t z)).fst =
      O.P (XH.val O z.1) - t • (formSCP D.toSevenManifold 4).inclusion
        (show (0 : ℝ) ≤ 1 by norm_num) (starGW O z.1) - O.mu (VH.val O z.2) := by
  have hPc : ∀ x : XH O, (YH.val O (Pc O x)).fst = O.P (XH.val O x) :=
    fun x => ((exists_Pc O).choose_spec x).1
  have hRc : ∀ x : XH O, (YH.val O (Rop O x)).fst =
      (formSCP D.toSevenManifold 4).inclusion (by norm_num) (starGW O x) :=
    fun x => ((exists_Rop O).choose_spec x).1
  have hMc : ∀ v : VH O, (YH.val O (muc O v)).fst = O.mu (VH.val O v) :=
    fun v => ((exists_muc O).choose_spec v).1
  have e : Lt O t z = Pc O z.1 - t • Rop O z.1 - muc O z.2 := by
    simp [Lt, sub_eq_add_neg]
  rw [e]
  have : YH.val O (Pc O z.1 - t • Rop O z.1 - muc O z.2) =
      YH.val O (Pc O z.1) - t • YH.val O (Rop O z.1) - YH.val O (muc O z.2) := rfl
  rw [this]
  simp only [WithLp.sub_fst, WithLp.smul_fst]
  rw [hPc, hRc, hMc]

/-- `‖ι ⋆𝔤W_η‖_{L²} ≤ c‖W_η‖_{H¹}` (`⋆` is an isometry of `L²_φ`, `⋆⋆ = 1`). -/
theorem grpD_hf (x : XH O) :
    ‖(formSCP D.toSevenManifold 4).inclusion (show (0 : ℝ) ≤ 1 by norm_num) (starGW O x)‖ ≤
      grpD_cf O * ‖(vecSCP D.toSevenManifold).inclusion (show (1 : ℝ) ≤ 2 by norm_num) (Wm O x)‖ := by
  have hSsp := (exists_starL2F D).choose_spec
  have e1 := grpD_SS O (starL2F D) hSsp.1 (Wm O x)
  have h2 := ((toL2 D 4).symm : L2F D 4 →L[ℝ] HF D.toSevenManifold 4 0).le_opNorm
    (toL2 D 4 ((formSCP D.toSevenManifold 4).inclusion (show (0 : ℝ) ≤ 1 by norm_num) (starGW O x)))
  rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h2
  have h3 : ‖toL2 D 4 ((formSCP D.toSevenManifold 4).inclusion
      (show (0 : ℝ) ≤ 1 by norm_num) (starGW O x))‖ =
      ‖toL2 D 3 (O.gmap ((vecSCP D.toSevenManifold).inclusion (show (1 : ℝ) ≤ 2 by norm_num)
        (Wm O x)))‖ := by
    rw [← hSsp.2 (toL2 D 4 ((formSCP D.toSevenManifold 4).inclusion
      (show (0 : ℝ) ≤ 1 by norm_num) (starGW O x)))]
    exact congrArg norm e1
  have h4 := (toL2 D 3 : HF D.toSevenManifold 3 0 →L[ℝ] L2F D 3).le_opNorm
    (O.gmap ((vecSCP D.toSevenManifold).inclusion (show (1 : ℝ) ≤ 2 by norm_num) (Wm O x)))
  have h5 := O.gmap.le_opNorm ((vecSCP D.toSevenManifold).inclusion (show (1 : ℝ) ≤ 2 by norm_num) (Wm O x))
  have hns := ContinuousLinearMap.opNorm_nonneg ((toL2 D 4).symm : L2F D 4 →L[ℝ] HF D.toSevenManifold 4 0)
  have hn1 := ContinuousLinearMap.opNorm_nonneg (toL2 D 3 : HF D.toSevenManifold 3 0 →L[ℝ] L2F D 3)
  unfold grpD_cf
  rw [h3] at h2
  calc _ ≤ _ := h2
    _ ≤ ‖((toL2 D 4).symm : L2F D 4 →L[ℝ] HF D.toSevenManifold 4 0)‖ *
          (‖(toL2 D 3 : HF D.toSevenManifold 3 0 →L[ℝ] L2F D 3)‖ * (‖O.gmap‖ *
            ‖(vecSCP D.toSevenManifold).inclusion (show (1 : ℝ) ≤ 2 by norm_num) (Wm O x)‖)) := by
        gcongr
        exact h4.trans (mul_le_mul_of_nonneg_left h5 hn1)
    _ = _ := by ring

/-- **Step 1, estimate (1a)**: for small torsion and `t ∈ [0,1]`,
`‖v‖_{H¹} ≤ C(‖𝔏_t(η,v)‖_𝒴 + ‖(η, v, W_η)‖_{L² × L² × H¹})`. Proof plan: the identity for `𝒟_t` (weak form: `noether_P`, `noether_mu`, `B_mu_dirac1`, `B_P_sub_R`)
expresses `τ₀𝔻⁽ᵗ⁾v` through `B(f)` (`f, df ∈ L²`),
`η`, `f`, `⋆𝔤W_η` without derivatives of `η, v`; the Gårding inequality for `(𝔻⁽ᵗ⁾, d*)`
(`exists_c_diracGard` per `t`, `SolvInstStepsSplitRegW.lean`; constant uniform in `t ∈ [0,1]`: the
family is affine in `t`, `continuous_dirac`, compactness of `[0,1]`), `d*V♭ = 0` on `𝒱`. -/
theorem step1_v : ∃ c > 0, ∀ (D : G2Datum) (O : SolvOps D), SmallT D c →
    ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : XH O × VH O,
      ‖z.2‖ ≤ C * (‖Lt O t z‖ + ‖Kop O z‖) := by
  obtain ⟨c, hc, hG⟩ := exists_c_diracGard
  refine ⟨c, hc, fun D O hS => ?_⟩
  obtain ⟨CG, hCG0, hCG⟩ := DiracGardAux.diracGard_unif O (fun t ht => hG D O hS t ht)
  exact GrpD14.step1v_abs O (Rop O) (B_P_sub_R O) (fun z => ‖Kop O z‖) (grpD_cf O)
    (grpD_cf_nonneg O)
    (fun z => by
      have h : (YH.val O (Rop O z.1)).fst = (formSCP D.toSevenManifold 4).inclusion
          (show (0 : ℝ) ≤ 1 by norm_num) (starGW O z.1) := ((exists_Rop O).choose_spec z.1).1
      rw [h]
      exact (grpD_hf O z.1).trans (mul_le_mul_of_nonneg_left (grpD_Kop_third O z) (grpD_cf_nonneg O)))
    (fun z => grpD_Kop_fst O z)
    (fun z => (norm_fst_le _).trans (norm_snd_le (Kop O z))) CG hCG0 hCG

/-- `‖μ v‖ ≤ c‖v‖`. -/
theorem grpD_hmu (z : XH O × VH O) :
    ‖O.mu (VH.val O z.2)‖ ≤ (‖O.mu‖ * ‖VH.valL O‖) * ‖z.2‖ := by
  calc ‖O.mu (VH.val O z.2)‖ ≤ ‖O.mu‖ * ‖VH.val O z.2‖ := O.mu.le_opNorm _
    _ ≤ ‖O.mu‖ * (‖VH.valL O‖ * ‖z.2‖) :=
        mul_le_mul_of_nonneg_left ((VH.valL O).le_opNorm z.2) (ContinuousLinearMap.opNorm_nonneg _)
    _ = _ := by ring

/-- `grpD_YHvalL` is `YH.val`. -/
theorem grpD_YH_val_eq (y : YH O) : grpD_YHvalL O y = YH.val O y := rfl

set_option maxHeartbeats 800000 in
/-- `‖(𝔏_t z)₁‖ ≤ ‖grpD_YHvalL‖‖𝔏_t z‖`. -/
theorem grpD_hy (t : ℝ) (z : XH O × VH O) :
    ‖(YH.val O (Lt O t z)).fst‖ ≤ ‖grpD_YHvalL O‖ * ‖Lt O t z‖ := by
  have h := (grpD_YHvalL O).le_opNorm (Lt O t z)
  rw [grpD_YH_val_eq] at h
  exact le_trans (WithLp.norm_fst_le (x := YH.val O (Lt O t z))) h

/-- `‖t ι⋆𝔤W‖ ≤ c‖Kop z‖` for `t ∈ [0,1]`. -/
theorem grpD_h6 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : XH O × VH O) :
    ‖t • (formSCP D.toSevenManifold 4).inclusion (show (0 : ℝ) ≤ 1 by norm_num) (starGW O z.1)‖ ≤
      grpD_cf O * ‖Kop O z‖ := by
  have hf := grpD_hf O z.1
  have hk3 := grpD_Kop_third O z
  have hcf := grpD_cf_nonneg O
  have ht1 : ‖t‖ ≤ 1 := by
    rw [Real.norm_of_nonneg ht.1]; exact ht.2
  rw [norm_smul]
  have h7 : ‖(formSCP D.toSevenManifold 4).inclusion (show (0 : ℝ) ≤ 1 by norm_num)
      (starGW O z.1)‖ ≤ grpD_cf O * ‖Kop O z‖ :=
    hf.trans (mul_le_mul_of_nonneg_left hk3 hcf)
  calc _ ≤ 1 * (grpD_cf O * ‖Kop O z‖) := mul_le_mul ht1 h7 (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- `Pη = (𝔏_t z)₁ + t ι⋆𝔤W + μ v`. -/
theorem grpD_hPe (t : ℝ) (z : XH O × VH O) :
    O.P (XH.val O z.1) = (YH.val O (Lt O t z)).fst +
      t • (formSCP D.toSevenManifold 4).inclusion (show (0 : ℝ) ≤ 1 by norm_num) (starGW O z.1) +
      O.mu (VH.val O z.2) := by
  rw [grpD_hLt O t z]; exact grpD_abel3 _ _ _

/-- `‖Pη‖_{L²} ≤ c₁‖𝔏_t z‖ + c₂‖Kop z‖ + c₃‖v‖`. -/
theorem grpD_hP (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : XH O × VH O) :
    ‖O.P (XH.val O z.1)‖ ≤ ‖grpD_YHvalL O‖ * ‖Lt O t z‖ + grpD_cf O * ‖Kop O z‖ +
      (‖O.mu‖ * ‖VH.valL O‖) * ‖z.2‖ := by
  rw [grpD_hPe O t z]
  exact (norm_add₃_le).trans (add_le_add (add_le_add (grpD_hy O t z) (grpD_h6 O t ht z)) (grpD_hmu O z))

/-- `‖𝔞(η)‖ ≤ c‖ι η‖ + ‖A₂‖‖Pη‖` from the identity `𝔞 = A₁ι + A₂P + τ₀A₂Θ'ι`. -/
theorem grpD_ha (A1 : HF D.toSevenManifold 3 0 →L[ℝ] HF D.toSevenManifold 1 0)
    (A2 : HF D.toSevenManifold 4 0 →L[ℝ] HF D.toSevenManifold 1 0)
    (Th : HF D.toSevenManifold 3 0 →L[ℝ] HF D.toSevenManifold 4 0)
    (hid : ∀ η : HF D.toSevenManifold 3 1,
        O.a η = A1 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) η) + A2 (O.P η) +
          D.τ₀ • A2 (Th ((formSCP D.toSevenManifold 3).inclusion (by norm_num) η)))
    (z : XH O × VH O) :
    ‖O.a (XH.val O z.1)‖ ≤ (‖A1‖ + |D.τ₀| * ‖A2‖ * ‖Th‖) * ‖Kop O z‖ +
      ‖A2‖ * ‖O.P (XH.val O z.1)‖ := by
  rw [hid (XH.val O z.1)]
  have hi := grpD_Kop_fst O z
  have t1 : ‖A1 ((formSCP D.toSevenManifold 3).inclusion (show (0 : ℝ) ≤ 1 by norm_num) (XH.val O z.1))‖ ≤
      ‖A1‖ * ‖Kop O z‖ :=
    (A1.le_opNorm _).trans (mul_le_mul_of_nonneg_left hi (ContinuousLinearMap.opNorm_nonneg _))
  have t3 : ‖D.τ₀ • A2 (Th ((formSCP D.toSevenManifold 3).inclusion (show (0 : ℝ) ≤ 1 by norm_num)
      (XH.val O z.1)))‖ ≤ |D.τ₀| * ‖A2‖ * ‖Th‖ * ‖Kop O z‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have h1 := (A2.le_opNorm (Th ((formSCP D.toSevenManifold 3).inclusion
      (show (0 : ℝ) ≤ 1 by norm_num) (XH.val O z.1))))
    have h2 := Th.le_opNorm ((formSCP D.toSevenManifold 3).inclusion
      (show (0 : ℝ) ≤ 1 by norm_num) (XH.val O z.1))
    have hA2 := ContinuousLinearMap.opNorm_nonneg A2
    have hTh := ContinuousLinearMap.opNorm_nonneg Th
    calc _ ≤ |D.τ₀| * (‖A2‖ * (‖Th‖ * ‖Kop O z‖)) := by
          gcongr
          exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans
            (mul_le_mul_of_nonneg_left hi hTh)) hA2)
      _ = _ := by ring
  have t2 := A2.le_opNorm (O.P (XH.val O z.1))
  calc _ ≤ ‖A1 ((formSCP D.toSevenManifold 3).inclusion (show (0 : ℝ) ≤ 1 by norm_num)
        (XH.val O z.1)) + A2 (O.P (XH.val O z.1))‖ +
      ‖D.τ₀ • A2 (Th ((formSCP D.toSevenManifold 3).inclusion (show (0 : ℝ) ≤ 1 by norm_num)
        (XH.val O z.1)))‖ := norm_add_le _ _
    _ ≤ (‖A1 ((formSCP D.toSevenManifold 3).inclusion (show (0 : ℝ) ≤ 1 by norm_num)
        (XH.val O z.1))‖ + ‖A2 (O.P (XH.val O z.1))‖) +
      ‖D.τ₀ • A2 (Th ((formSCP D.toSevenManifold 3).inclusion (show (0 : ℝ) ≤ 1 by norm_num)
        (XH.val O z.1)))‖ := by gcongr; exact norm_add_le _ _
    _ ≤ _ := by linarith

set_option maxHeartbeats 800000 in
/-- **Proved (from `gg_reg`).** The estimate (1b) (the lemma `step1_W` is this statement). -/
theorem step1_W' : ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : XH O × VH O,
    ‖Wm O z.1‖ ≤ C * (‖Lt O t z‖ + ‖Kop O z‖ + ‖z.2‖) := by
  obtain ⟨CG, hGG⟩ := grpD_GG O (fun W a h => gg_reg O W a h)
  obtain ⟨A1, A2, Th, hid⟩ := grpD_a_identity O
  refine ⟨|CG| * (1 + (‖A1‖ + |D.τ₀| * ‖A2‖ * ‖Th‖) + ‖A2‖ * grpD_cf O + ‖A2‖ * ‖grpD_YHvalL O‖ +
    ‖A2‖ * (‖O.mu‖ * ‖VH.valL O‖)), fun t ht z => ?_⟩
  have hG := hGG (Wm O z.1) (O.a (XH.val O z.1))
    (fun Z hZ => gW_weak O (XH.val O z.1) _ ((exists_Wm O).choose_spec z.1) Z hZ)
  have hw : ‖Wm O z.1‖ ≤ |CG| * (‖(vecSCP D.toSevenManifold).inclusion
      (show (1 : ℝ) ≤ 2 by norm_num) (Wm O z.1)‖ + ‖O.a (XH.val O z.1)‖) :=
    hG.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  exact grpD_arith3 |CG| (‖A1‖ + |D.τ₀| * ‖A2‖ * ‖Th‖) ‖A2‖ (grpD_cf O) ‖grpD_YHvalL O‖
    (‖O.mu‖ * ‖VH.valL O‖) _ _ _ _ _ _ _ (abs_nonneg _) (by positivity)
    (ContinuousLinearMap.opNorm_nonneg _) (grpD_cf_nonneg O) (ContinuousLinearMap.opNorm_nonneg _)
    (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (ContinuousLinearMap.opNorm_nonneg _))
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hw (grpD_Kop_third O z)
    (grpD_ha O A1 A2 Th hid z) (grpD_hP O t ht z)

/-- **Step 1, estimate (1b)**: `‖W_η‖_{H²} ≤ C(‖𝔏_t(η,v)‖ + ‖Kop(η,v)‖ + ‖v‖_{H¹})`.
Proof plan: Gårding for `𝔤*𝔤` (`gg_reg` + closed graph) applied to the weak equation `gW_weak`
(`a = 𝔞(η)`), and the formula for `𝔞(η)`: `𝔞(η)` contains `dη = f + t⋆𝔤W + μ + τ₀⋆𝖲η`, so
`‖𝔞(η)‖ ≤ C(‖η‖ + ‖f‖ + ‖W‖_{H¹} + ‖v‖_{H¹})` (`O.a`, pointwise bounds of `T₁`, `T₂`). -/
theorem step1_W : ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : XH O × VH O,
    ‖Wm O z.1‖ ≤ C * (‖Lt O t z‖ + ‖Kop O z‖ + ‖z.2‖) :=
  step1_W' O

/-! #### Estimate (1c) from the Gårding inequality `DGard` -/

/-- The constant of `‖d41 ⋆𝔤W‖ ≤ c ‖W‖_{H²}`. -/
noncomputable def grpD_cd : ℝ := ‖d41 O‖ * ‖O.star31‖ * ‖O.gmap2‖

/-- Helper `grpD_cd_nonneg` (statement and use: see the module docstring). -/
theorem grpD_cd_nonneg : 0 ≤ grpD_cd O :=
  mul_nonneg (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (ContinuousLinearMap.opNorm_nonneg _))
    (ContinuousLinearMap.opNorm_nonneg _)

/-- Helper `grpD_hLt_snd` (statement and use: see the module docstring). -/
theorem grpD_hLt_snd (t : ℝ) (z : XH O × VH O) :
    (YH.val O (Lt O t z)).snd = O.dP (XH.val O z.1) - t • d41 O (starGW O z.1) := by
  have hPs : ∀ x : XH O, (YH.val O (Pc O x)).snd = O.dP (XH.val O x) :=
    fun x => ((exists_Pc O).choose_spec x).2
  have hRs : ∀ x : XH O, (YH.val O (Rop O x)).snd = d41 O (starGW O x) :=
    fun x => ((exists_Rop O).choose_spec x).2
  have hMs : ∀ v : VH O, (YH.val O (muc O v)).snd = 0 :=
    fun v => ((exists_muc O).choose_spec v).2
  have e : Lt O t z = Pc O z.1 - t • Rop O z.1 - muc O z.2 := by
    simp [Lt, sub_eq_add_neg]
  rw [e]
  have : YH.val O (Pc O z.1 - t • Rop O z.1 - muc O z.2) =
      YH.val O (Pc O z.1) - t • YH.val O (Rop O z.1) - YH.val O (muc O z.2) := rfl
  rw [this]
  simp only [WithLp.sub_snd, WithLp.smul_snd]
  rw [hPs, hRs, hMs, sub_zero]

set_option maxHeartbeats 800000 in
/-- Helper `grpD_hys` (statement and use: see the module docstring). -/
theorem grpD_hys (t : ℝ) (z : XH O × VH O) :
    ‖(YH.val O (Lt O t z)).snd‖ ≤ ‖grpD_YHvalL O‖ * ‖Lt O t z‖ := by
  have h := (grpD_YHvalL O).le_opNorm (Lt O t z)
  rw [grpD_YH_val_eq] at h
  exact le_trans (WithLp.norm_snd_le (x := YH.val O (Lt O t z))) h

/-- Helper `grpD_hs` (statement and use: see the module docstring). -/
theorem grpD_hs (x : XH O) : ‖starGW O x‖ ≤ ‖O.star31‖ * (‖O.gmap2‖ * ‖Wm O x‖) :=
  (O.star31.le_opNorm (O.gmap2 (Wm O x))).trans (mul_le_mul_of_nonneg_left
    (O.gmap2.le_opNorm (Wm O x)) (ContinuousLinearMap.opNorm_nonneg _))

/-- Helper `grpD_hd` (statement and use: see the module docstring). -/
theorem grpD_hd (x : XH O) : ‖d41 O (starGW O x)‖ ≤ grpD_cd O * ‖Wm O x‖ := by
  unfold grpD_cd
  calc _ ≤ ‖d41 O‖ * ‖starGW O x‖ := (d41 O).le_opNorm _
    _ ≤ ‖d41 O‖ * (‖O.star31‖ * (‖O.gmap2‖ * ‖Wm O x‖)) :=
        mul_le_mul_of_nonneg_left (grpD_hs O x) (ContinuousLinearMap.opNorm_nonneg _)
    _ = _ := by ring

/-- Helper `grpD_h6d` (statement and use: see the module docstring). -/
theorem grpD_h6d (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : XH O × VH O) :
    ‖t • d41 O (starGW O z.1)‖ ≤ grpD_cd O * ‖Wm O z.1‖ := by
  have ht1 : ‖t‖ ≤ 1 := by
    rw [Real.norm_of_nonneg ht.1]; exact ht.2
  rw [norm_smul]
  calc ‖t‖ * ‖d41 O (starGW O z.1)‖ ≤ 1 * (grpD_cd O * ‖Wm O z.1‖) :=
        mul_le_mul ht1 (grpD_hd O z.1) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- Helper `grpD_hdP` (statement and use: see the module docstring). -/
theorem grpD_hdP (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : XH O × VH O) :
    ‖O.dP (XH.val O z.1)‖ ≤ ‖grpD_YHvalL O‖ * ‖Lt O t z‖ + grpD_cd O * ‖Wm O z.1‖ := by
  have e : O.dP (XH.val O z.1) = (YH.val O (Lt O t z)).snd + t • d41 O (starGW O z.1) := by
    rw [grpD_hLt_snd O t z]; exact (sub_add_cancel _ _).symm
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (grpD_hys O t z) (grpD_h6d O t ht z))

/-- Helper `grpD_arith5` (statement and use: see the module docstring). -/
theorem grpD_arith5 (CG nY cf nm cd z p q i l w s k : ℝ) (hCG : 0 ≤ CG) (hnY : 0 ≤ nY)
    (hcf : 0 ≤ cf) (hnm : 0 ≤ nm) (hcd : 0 ≤ cd) (hl : 0 ≤ l) (hw : 0 ≤ w) (hs : 0 ≤ s)
    (hk : 0 ≤ k) (hz : z ≤ CG * (p + q + i)) (hp : p ≤ nY * l + cf * k + nm * s)
    (hq : q ≤ nY * l + cd * w) (hi : i ≤ k) :
    z ≤ (CG * (2 * nY + cf + nm + cd + 1)) * (l + w + s + k) := by
  have h1 : p + q + i ≤ 2 * nY * l + cf * k + nm * s + cd * w + k := by linarith
  have h2 : 2 * nY * l + cf * k + nm * s + cd * w + k ≤
      (2 * nY + cf + nm + cd + 1) * (l + w + s + k) := by
    have : (2 * nY + cf + nm + cd + 1) * (l + w + s + k) -
        (2 * nY * l + cf * k + nm * s + cd * w + k) =
        (cf + nm + cd + 1) * l + (2 * nY + cf + nm + 1) * w + (2 * nY + cf + cd + 1) * s +
          (2 * nY + nm + cd) * k := by ring
    have h3 : 0 ≤ (cf + nm + cd + 1) * l + (2 * nY + cf + nm + 1) * w +
        (2 * nY + cf + cd + 1) * s + (2 * nY + nm + cd) * k := by positivity
    linarith
  calc z ≤ CG * (p + q + i) := hz
    _ ≤ CG * ((2 * nY + cf + nm + cd + 1) * (l + w + s + k)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) hCG
    _ = _ := by ring

/-- `𝔤*η = 0` on the slice. -/
theorem grpD_gauge_zero (x : XH O) : O.gauge (XH.val O x) = 0 :=
  LinearMap.mem_ker.mp (show XH.val O x ∈ LinearMap.ker O.gauge.toLinearMap from x.2)

/-- `‖η‖` of an element of the slice is the norm of the underlying `H¹` form. -/
theorem grpD_norm_XH (x : XH O) : ‖XH.val O x‖ = ‖x‖ := rfl

set_option maxHeartbeats 800000 in
/-- The estimate (1c) of Step 1. -/
theorem step1_eta' (hG : DGard O) : ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : XH O × VH O,
    ‖z.1‖ ≤ C * (‖Lt O t z‖ + ‖Wm O z.1‖ + ‖z.2‖ + ‖Kop O z‖) := by
  obtain ⟨CG, hGG⟩ := hG
  refine ⟨|CG| * (2 * ‖grpD_YHvalL O‖ + grpD_cf O + ‖O.mu‖ * ‖VH.valL O‖ + grpD_cd O + 1),
    fun t ht z => ?_⟩
  have h0 := hGG (XH.val O z.1)
  rw [grpD_gauge_zero O z.1, norm_zero, add_zero, grpD_norm_XH] at h0
  have hz : ‖z.1‖ ≤ |CG| * (‖O.P (XH.val O z.1)‖ + ‖O.dP (XH.val O z.1)‖ +
      ‖(formSCP D.toSevenManifold 3).inclusion (show (0 : ℝ) ≤ 1 by norm_num) (XH.val O z.1)‖) :=
    h0.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have := grpD_arith5 |CG| ‖grpD_YHvalL O‖ (grpD_cf O) (‖O.mu‖ * ‖VH.valL O‖) (grpD_cd O) ‖z.1‖
    _ _ _ ‖Lt O t z‖ ‖Wm O z.1‖ ‖z.2‖ ‖Kop O z‖ (abs_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)
    (grpD_cf_nonneg O)
    (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (ContinuousLinearMap.opNorm_nonneg _))
    (grpD_cd_nonneg O) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hz
    (grpD_hP O t ht z) (grpD_hdP O t ht z) (grpD_Kop_fst O z)
  exact this

/-- **Step 1, estimate (1c)**: `‖η‖_{H¹} ≤ C(‖𝔏_t(η,v)‖ + ‖W_η‖_{H²} + ‖v‖_{H¹} +
‖Kop(η,v)‖)`. Proof plan: `𝒟η = (f + t⋆𝔤W + μ, d(f + t⋆𝔤W)·(-τ₀⁻¹)…, 0)` on the slice
(`gauge η = 0`), Gårding for `𝒟` (`dGard`, `SolvInstStepsSplitRegW.lean`; `dReg` is vacuous at `k = 0`). **Proved
modulo `dGard`.** -/
theorem step1_eta : ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : XH O × VH O,
    ‖z.1‖ ≤ C * (‖Lt O t z‖ + ‖Wm O z.1‖ + ‖z.2‖ + ‖Kop O z‖) :=
  step1_eta' O (dGard O)

/-- **Assembly of Step 1.** From (1a)-(1c): `‖z‖ ≤ C‖𝔏_t z‖ + ‖(C • Kop) z‖`
(substitute (1a) into (1b) and both into (1c); `‖z‖ = max ‖z.1‖ ‖z.2‖`; `norm_smul`). -/
theorem step1 : ∃ c > 0, ∀ (D : G2Datum) (O : SolvOps D), SmallT D c →
    ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : XH O × VH O,
      ‖z‖ ≤ C * ‖Lt O t z‖ + ‖(C • Kop O) z‖ := by
  obtain ⟨c, hc, hv⟩ := step1_v
  refine ⟨c, hc, fun D O hS => ?_⟩
  obtain ⟨C1, h1⟩ := hv D O hS
  obtain ⟨C2, h2⟩ := step1_W (D := D) O
  obtain ⟨C3, h3⟩ := step1_eta (D := D) O
  exact grpD_step1_abs (Lt O) (Kop O) (Wm O) C1 C2 C3 h1 h2 h3

end Existence
end EinsteinSmallDiameter
