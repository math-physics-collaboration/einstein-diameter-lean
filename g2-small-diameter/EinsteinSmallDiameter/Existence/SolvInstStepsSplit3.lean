import EinsteinSmallDiameter.Existence.SolvInstStepsSplitR
import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux1
import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux2
import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux3
import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux4
import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux6
import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux7
import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux8
import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux9
import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux10
import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux11
import EinsteinSmallDiameter.Existence.SolvInstOpsParts
import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux23

/-!
# Linear split, part S3: the compressed operator `A = Π⋆P` on `E = {η ∈ 𝒮² : dη ∈ L²}`

Everything here lives in the Hilbert spaces `L²_φ` of `SolvInstL2Forms.lean`; weak derivatives are
defined **by transposition against smooth forms** (`IsCodiff`: the pairs `(χ, χ')` with `χ'` the
formal `g_φ`-adjoint of `d` applied to `χ`, characterised by Stokes, so no sign convention for `d*`
enters a definition). Tau Ceti Sobolev spaces enter only through `X_𝒮` (the map `iE`) and the
regularity lemma `step3_reg`.

* `Edom D = {(ζ, g) ∈ 𝒮² × L²(Λ⁴) : g = dζ weakly}` (closed, so a Banach space);
* `starPw (ζ, g) = ⋆(g - τ₀Θ'ζ) = ⋆Pζ`, `AE = Π ∘ starPw` (`Π` the orthogonal projection onto `𝒮²`),
  `iotaE (ζ, g) = ζ`;
* `exists_step3'` (proved from the lemmas): the statement `exists_step3` of `SolvInstSteps.lean`
  with the added hypothesis `hinj` (injectivity of `𝔻⁽¹⁾` on `𝒱`); without it `ker β` could be a
  proper subspace of `𝒴_B` and `DenseRange j` could fail.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

/-- `χ'` is the formal `g_φ`-adjoint of `d` applied to `χ` (both smooth):
`⟪dw, χ⟫ = ⟪w, χ'⟫` for every smooth 3-form `w`. -/
def IsCodiff (D : G2Datum) (χ : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) (χ' : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) :
    Prop :=
  TauCeti.IsSmoothForm 𝓘₇ ∞ χ ∧ TauCeti.IsSmoothForm 𝓘₇ ∞ χ' ∧
    ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      ⟪smL D 4 (TauCeti.mextDeriv w), smL D 4 χ⟫ = ⟪smL D 3 w, smL D 3 χ'⟫

/-- **Lemma. Every smooth 4-form has a formal codifferential** (`χ' = ⋆_φ d ⋆_φ χ` with
the sign fixed by Stokes: `d(w ∧ ⋆χ) = dw ∧ ⋆χ - w ∧ d⋆χ`, `TauCeti.integralTopForm_mextDeriv_eq_zero`,
`α ∧ ⋆β = ⟨α, β⟩ vol`, the identity (S2)). -/
theorem exists_codiff (D : G2Datum) (χ : TauCeti.RoughForm 𝓘₇ D.M ℝ 4)
    (hχ : TauCeti.IsSmoothForm 𝓘₇ ∞ χ) : ∃ χ', IsCodiff D χ χ' := by
  obtain ⟨χ', h1, h2⟩ := GrpE.exists_codiff_aux D χ hχ
  exact ⟨χ', hχ, h1, h2⟩

/-- `E = {(ζ, g) ∈ 𝒮² × L²_φ(Λ⁴) : dζ = g weakly}`. -/
def Edom (D : G2Datum) : Submodule ℝ (Sig D × L2F D 4) where
  carrier := {p | ∀ χ χ', IsCodiff D χ χ' → ⟪p.2, smL D 4 χ⟫ = ⟪(p.1 : L2F D 3), smL D 3 χ'⟫}
  add_mem' {a b} ha hb χ χ' h := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, inner_add_left, ha χ χ' h, hb χ χ' h]
  zero_mem' χ χ' _ := by simp
  smul_mem' c a ha χ χ' h := by
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, inner_smul_left, ha χ χ' h]

/-- `E` is closed. -/
theorem isClosed_Edom (D : G2Datum) :
    IsClosed ((Edom D : Submodule ℝ (Sig D × L2F D 4)) : Set (Sig D × L2F D 4)) := by
  have : ((Edom D : Submodule ℝ (Sig D × L2F D 4)) : Set (Sig D × L2F D 4)) =
      ⋂ (χ : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) (χ' : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (_ : IsCodiff D χ χ'),
        {p : Sig D × L2F D 4 | ⟪p.2, smL D 4 χ⟫ = ⟪(p.1 : L2F D 3), smL D 3 χ'⟫} := by
    ext p; simp [Edom]
  rw [this]
  exact isClosed_iInter fun χ => isClosed_iInter fun χ' => isClosed_iInter fun _ =>
    isClosed_eq (continuous_snd.inner continuous_const)
      ((continuous_subtypeVal.comp continuous_fst).inner continuous_const)

instance completeSpace_Edom (D : G2Datum) : CompleteSpace (Edom D) :=
  (isClosed_Edom D).completeSpace_coe

/-- `ι : E → 𝒮²`, `(ζ, g) ↦ ζ`. -/
noncomputable def iotaE (D : G2Datum) : Edom D →L[ℝ] Sig D :=
  (ContinuousLinearMap.fst ℝ (Sig D) (L2F D 4)).comp (Edom D).subtypeL

/-- `⋆P` on `E`: `(ζ, g) ↦ ⋆(g - τ₀Θ'ζ)`. -/
noncomputable def starPw (D : G2Datum) : Edom D →L[ℝ] L2F D 3 :=
  (starL2F D).comp (((ContinuousLinearMap.snd ℝ (Sig D) (L2F D 4)) -
    D.τ₀ • ((thetaL2F D).comp ((Sig D).subtypeL.comp (ContinuousLinearMap.fst ℝ (Sig D) (L2F D 4))))).comp
      (Edom D).subtypeL)

/-- The compressed operator `A = Π⋆P : E → 𝒮²`. -/
noncomputable def AE (D : G2Datum) : Edom D →L[ℝ] Sig D :=
  (Sig D).orthogonalProjectionOnto.comp (starPw D)

/-- **Lemma. `ι` is injective** (a weak derivative is unique: if `(0, g) ∈ E` then
`g ⊥ [χ]` for every smooth `χ` (`exists_codiff`), and smooth classes are dense in `L²_φ(Λ⁴)`). -/
theorem iotaE_injective (D : G2Datum) : Function.Injective (iotaE D) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have hζ : ((p : Sig D × L2F D 4).1) = 0 := hp
  have hg : (p : Sig D × L2F D 4).2 = 0 := by
    refine GrpE.eq_zero_of_smL_orth _ (fun χ hχ => ?_)
    obtain ⟨χ', hC⟩ := exists_codiff D χ hχ
    have := p.2 χ χ' hC
    rw [this, hζ]
    simp
  exact Subtype.ext (Prod.ext hζ hg)

/-- **Lemma. Compactness of `η ↦ 𝔤W_η` on `E`**: the map
`(1 - Π)⋆P = starPw - A : E → L²_φ(Λ³)` is compact. Proof plan: `(1-Π)⋆Pη = 𝔤W` (`exists_gdecomp`),
`‖𝔤W‖² = ⟪η, ⋆L_W T₁⟫ ≤ C‖η‖‖W‖_{H¹}` (`P_gaugeMap`, the gauge lemma, (ii), weakly on `E`, `gmap_garding`), so
`‖𝔤W‖ ≤ C‖η‖`; the weak equation `𝔤*𝔤W = 𝔞(η)♯` with `‖𝔞(η)‖ ≤ C(‖η‖ + ‖dη‖)` (by
transposition, as `gW_weak`) and `gg_reg` + closed graph give `‖W‖_{H²} ≤ C‖(ζ, g)‖`; compact by
Rellich `H² ⊂ H¹` composed with `𝔤 : H¹ → L²`. -/
theorem step3_gW_compact (D : G2Datum) :
    IsCompactOperator (starPw D - (Sig D).subtypeL.comp (AE D)) := by
  obtain ⟨O⟩ := exists_solvOps' D
  let ζL : Edom D →L[ℝ] L2F D 3 := (Sig D).subtypeL.comp (iotaE D)
  let gL : Edom D →L[ℝ] L2F D 4 :=
    (ContinuousLinearMap.snd ℝ (Sig D) (L2F D 4)).comp (Edom D).subtypeL
  exact GrpE.gW_compact_core O (starPw D) ((GrpE.hatA1 D).comp ζL + (GrpE.hatA2 D).comp gL)
    (fun p Z hZ => GrpE.weakE_core ((p : Sig D × L2F D 4).1 : L2F D 3) (p : Sig D × L2F D 4).2
      (fun χ χ' hC => p.2 χ χ' hC) Z hZ)

/-- **Lemma. The `(𝒟*𝒟 + 1)⁻¹` estimate**: there are a compact
`Rc` and `C` with `‖ζ‖ ≤ C‖⋆Pζ‖ + ‖Rc(ζ, g)‖` on `E`. Proof plan: `R = (𝒟*𝒟 + 1)⁻¹ : L² → H²` is an
isomorphism (Lax–Milgram for `⟪𝒟u, 𝒟u'⟫ + ⟪u, u'⟫` on `H¹(Λ³)` with the `L²_φ` structures of degrees
3, 4, 5, 1; regularity `dReg`-type for `𝒟^†𝒟`), compact on `L²` (`Elliptic.isCompactOperator_comp_symm`);
`|⟪η, 𝒟^†v⟫| ≤ C‖Pη‖‖v‖_{H¹}` on `E` (weak `d` in `E`, `⟪η, 𝔤 v₃⟫ = 0` on `𝒮²`, `⟪dη, d*v₂⟫ = 0`);
`⟪η, w⟫ = ⟪η, 𝒟^†𝒟Rw⟫ + ⟪Rη, w⟫`. -/
theorem step3_R_est (D : G2Datum) : ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : NormedSpace ℝ G)
    (Rc : Edom D →L[ℝ] G) (C : ℝ), IsCompactOperator Rc ∧
    ∀ p : Edom D, ‖((p : Sig D × L2F D 4).1 : L2F D 3)‖ ≤ C * ‖starPw D p‖ + ‖Rc p‖ := by
  obtain ⟨O⟩ := exists_solvOps' D
  obtain ⟨Rc, C, hRc, hR⟩ := LM.R_est_core O (dGard O) ((Sig D).subtypeL.comp (iotaE D))
    ((ContinuousLinearMap.snd ℝ (Sig D) (L2F D 4)).comp (Edom D).subtypeL)
    (fun p => ((p : Sig D × L2F D 4).1).2) (fun p χ χ' hC => p.2 χ χ' hC)
  refine ⟨L2F D 3, inferInstance, inferInstance, Rc, C, hRc, fun p => ?_⟩
  have hn := (exists_starL2F D).choose_spec.2 ((p : Sig D × L2F D 4).2 -
    D.τ₀ • thetaL2F D (((p : Sig D × L2F D 4).1 : L2F D 3)))
  have e : ‖starPw D p‖ = ‖(p : Sig D × L2F D 4).2 -
      D.τ₀ • thetaL2F D (((p : Sig D × L2F D 4).1 : L2F D 3))‖ := hn
  rw [e]
  exact hR p

/-- **Lemma (assembly of (v)). The compact-remainder estimate for `A`.** From
`step3_gW_compact`, `step3_R_est`, `‖g‖ = ‖⋆g‖` (`exists_starL2F`), `⋆Pη = Aη + (1-Π)⋆Pη`:
`‖(ζ, g)‖ ≤ C‖Aη‖ + ‖K(ζ, g)‖`, `K = C' • ((starPw - A).prod Rc)` compact. -/
theorem step3_estimate (D : G2Datum) : ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : NormedSpace ℝ G)
    (KA : Edom D →L[ℝ] G) (CA : ℝ), IsCompactOperator KA ∧
    ∀ p : Edom D, ‖p‖ ≤ CA * ‖AE D p‖ + ‖KA p‖ := by
  obtain ⟨G, nG, sG, Rc, C, hRc, hR⟩ := step3_R_est D
  have hK := step3_gW_compact D
  exact GrpE.est_assemble (E := Edom D) (H3 := L2F D 3) (H4 := L2F D 4) (Hs := Sig D) (G := G)
    ((Sig D).subtypeL.comp (iotaE D))
    ((ContinuousLinearMap.snd ℝ (Sig D) (L2F D 4)).comp (Edom D).subtypeL)
    (starPw D) (AE D) (Sig D).subtypeL (fun x => rfl) (starL2F D) (exists_starL2F D).choose_spec.2
    (thetaL2F D) D.τ₀ (fun p => rfl)
    (fun p => by
      show ‖(p : Sig D × L2F D 4)‖ ≤ ‖((p : Sig D × L2F D 4).1 : L2F D 3)‖ + ‖(p : Sig D × L2F D 4).2‖
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))
    hK Rc C hRc hR

/-- **Lemma. Maximality of `A`**. Proof plan: for smooth
`χ`, `χ = Πχ + 𝔤Y_χ` with `Y_χ` smooth (`exists_gdecomp` + `gg_reg` at every order, smoothness by
`smoothV_of_regV`), so `Πχ ∈ E` (smooth); `⟪z, ⋆Pχ⟫ = ⟪z, AΠχ⟫ + ⟪z, ⋆L_{Y_χ}T₁⟫ = ⟪h, χ⟫ + ℓ(χ)`,
`|ℓ(χ)| ≤ C‖z‖‖χ‖` (`P_gaugeMap`, `gmap_garding`); Riesz (`InnerProductSpace.toDual`) gives `k` with
`ℓ = ⟪k, ·⟫`, so `dz = g` weakly with `g := ⋆(h + k + τ₀Θ'z)`-type formula, i.e. `(z, g) ∈ E`, and
`Πk = 0` gives `A(z, g) = h`. Only weak `d` and the gauge lemma, (i), for smooth `Y_χ` are used. -/
theorem step3_maximal (D : G2Datum) : ∀ z h : Sig D,
    (∀ p : Edom D, ⟪z, AE D p⟫ = ⟪h, iotaE D p⟫) → ∃ p : Edom D, iotaE D p = z ∧ AE D p = h := by
  intro z h hyp
  obtain ⟨O⟩ := exists_solvOps' D
  obtain ⟨g, hg, hA⟩ := GrpE.maximal_core O (z : L2F D 3) (h : L2F D 3) z.2 h.2
    (fun ζ g hζ hE => by
      have := hyp ⟨(⟨ζ, hζ⟩, g), fun χ χ' hC => hE χ χ' hC⟩
      have e1 : ⟪z, AE D ⟨(⟨ζ, hζ⟩, g), fun χ χ' hC => hE χ χ' hC⟩⟫ =
          ⟪(z : L2F D 3), starL2F D (g - D.τ₀ • thetaL2F D ζ)⟫ :=
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left z _
      rw [e1] at this
      exact this)
  refine ⟨⟨((z : Sig D), g), fun χ χ' hC => hg χ χ' hC⟩, rfl, ?_⟩
  exact Subtype.ext hA

variable {D : G2Datum} (O : SolvOps D)

/-- **Lemma. `i : X_𝒮 → E`**, `η ↦ (η, dη)` with `dη = Pη + τ₀Θ'η`. Membership: `𝔤*η = 0`
gives `η ∈ 𝒮²` (formal adjointness `∫⟨η, L_Zφ⟩ = ∫ (𝔤*η)(Z)` on smooth `η`, Stokes, then density
and `gauge_sm`); the weak `d` condition from `IsCodiff` on smooth `η` and density (`P_sm`,
`exists_thetaL2F`). Injective since `toL2` and the inclusion `H¹ → H⁰` are. -/
theorem exists_iE : ∃ i : XH O →L[ℝ] Edom D, Function.Injective i ∧ ∀ x,
    (((i x : Sig D × L2F D 4).1 : L2F D 3) =
      toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) (XH.val O x))) ∧
    (i x : Sig D × L2F D 4).2 = toL2 D 4 (O.P (XH.val O x)) +
      D.τ₀ • thetaL2F D (toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) (XH.val O x))) := by
  let L1 : HF D.toSevenManifold 3 1 →L[ℝ] L2F D 3 := (toL2 D 3 : _ →L[ℝ] L2F D 3).comp
    ((formSCP D.toSevenManifold 3).inclusion (by norm_num : (0 : ℝ) ≤ 1))
  have hmem1 : ∀ x : XH O, L1 (XH.valL O x) ∈ Sig D := fun x =>
    GrpE.toL2_mem_Sig_of_gauge O (XH.val O x) (LinearMap.mem_ker.mp (show ↥(XS O) from x).2)
  let F1 : XH O →L[ℝ] Sig D := (L1.comp (XH.valL O)).codRestrict (Sig D) hmem1
  let F2 : XH O →L[ℝ] L2F D 4 :=
    (toL2 D 4 : _ →L[ℝ] L2F D 4).comp (O.P.comp (XH.valL O)) +
      D.τ₀ • (thetaL2F D).comp (L1.comp (XH.valL O))
  have hmem : ∀ x : XH O, (F1.prod F2) x ∈ Edom D := fun x χ χ' hC =>
    GrpE.weakd_H1 O (XH.val O x) χ χ' hC.2.2
  let i : XH O →L[ℝ] Edom D := (F1.prod F2).codRestrict (Edom D) hmem
  refine ⟨i, ?_, fun x => ⟨rfl, rfl⟩⟩
  intro x x' h
  have h1 : (((i x : Sig D × L2F D 4).1 : L2F D 3)) = (((i x' : Sig D × L2F D 4).1 : L2F D 3)) :=
    congrArg (fun p : Edom D => ((p : Sig D × L2F D 4).1 : L2F D 3)) h
  have h2 : XH.val O x = XH.val O x' :=
    ((formSCP D.toSevenManifold 3).inclusion_injective (show (0 : ℝ) ≤ 1 by norm_num))
      ((toL2 D 3).injective h1)
  exact Subtype.ext h2

/-- **Lemma. `j : ker β → 𝒮²`, `f ↦ ⋆f`.** For `y ∈ ker β`, `B(y) = (𝔻⁽¹⁾(βy)).1 = 0`
(`BetaChar`), so `⋆f ∈ 𝒮²` (`B_eq_zero_iff`); `j` is the codomain restriction of
`starL2F ∘ toL2 ∘ fst ∘ YH.val`; injective (`‖⋆u‖ = ‖u‖`, `toL2` injective, the first component of
`y ∈ 𝒴` determines `y`: `d4 f = incl5 g` and `incl5` injective). -/
theorem exists_jE (β : YH O →L[ℝ] VH O) (hβ : BetaChar O β) :
    ∃ j : LinearMap.ker (β : YH O →ₗ[ℝ] VH O) →L[ℝ] Sig D, Function.Injective j ∧
      ∀ y, (j y : L2F D 3) = starL2F D (toL2 D 4 (YH.val O (y : YH O)).fst) := by
  exact GrpE.exists_jE_aux O β hβ

/-- **Lemma. The square commutes**: `A(iη) = j((P - 𝖱)η)` for any `𝖱` with `RChar` and
`β ∘ (P - 𝖱) = 0`. Proof: `A(iη) = Π⋆Pη` (`exists_iE`); `⋆(P - 𝖱)η ∈ 𝒮²` (`exists_jE`) and
`⋆𝖱η = 𝔤W ∈ (𝒮²)^⊥` (`RChar`, `⋆⋆ = 1`, `gmap ∘ incl = incl ∘ gmap2`), so
`Π⋆Pη = ⋆(P - 𝖱)η` (`orthogonalProjection_eq_self_iff`, `orthogonalProjection_orthogonal_eq_zero`-type). -/
theorem step3_comm (β : YH O →L[ℝ] VH O) (R : XH O →L[ℝ] YH O)
    (hβA : ∀ x, β ((Pc O - R) x) = 0) (hβ : BetaChar O β) (hR : RChar O R)
    (i : XH O →L[ℝ] Edom D) (hi : ∀ x,
      (((i x : Sig D × L2F D 4).1 : L2F D 3) =
        toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) (XH.val O x))) ∧
      (i x : Sig D × L2F D 4).2 = toL2 D 4 (O.P (XH.val O x)) +
        D.τ₀ • thetaL2F D (toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) (XH.val O x))))
    (j : LinearMap.ker (β : YH O →ₗ[ℝ] VH O) →L[ℝ] Sig D)
    (hj : ∀ y, (j y : L2F D 3) = starL2F D (toL2 D 4 (YH.val O (y : YH O)).fst)) :
    ∀ x, AE D (i x) = j ((Pc O - R).codRestrict (LinearMap.ker (β : YH O →ₗ[ℝ] VH O)) hβA x) := by
  intro x
  have hs : starPw D (i x) = starL2F D (toL2 D 4 (O.P (XH.val O x))) := by
    show starL2F D (((i x : Sig D × L2F D 4)).2 -
      D.τ₀ • thetaL2F D (((i x : Sig D × L2F D 4)).1 : L2F D 3)) = _
    rw [(hi x).2, (hi x).1]
    simp
  show (Sig D).orthogonalProjectionOnto (starPw D (i x)) = _
  rw [hs]
  exact GrpE.comm_core O R hR x _ (hj _)

/-- **Lemma. `j` has dense range.** For smooth `χ`, `Πχ` is smooth
(see `step3_maximal`) and `f = ⋆Πχ` is a smooth 4-form with `B(f) = 0` (`B_eq_zero_iff`), so
`(f, df) ∈ 𝒴_B`; `𝒴_B ⊆ ker β` by `BetaChar` and `hinj` (`(𝔻⁽¹⁾(βy)).1 = B(y) = 0 ⇒ βy = 0`);
`Π(smooth)` is dense in `𝒮²` (`Π` continuous and onto, smooth dense in `L²_φ`). -/
theorem step3_j_dense (β : YH O →L[ℝ] VH O) (hβ : BetaChar O β)
    (hinj : ∀ v : VH O, (O.dirac 1 (VH.val O v)).1 = 0 → v = 0)
    (j : LinearMap.ker (β : YH O →ₗ[ℝ] VH O) →L[ℝ] Sig D)
    (hj : ∀ y, (j y : L2F D 3) = starL2F D (toL2 D 4 (YH.val O (y : YH O)).fst)) :
    DenseRange j := by
  exact GrpE.j_dense_aux O β hβ hinj j hj

/-- **Lemma. Regularity transfer:** if `A(ζ, g) = j y` then `(ζ, g) = i η`
for some `η ∈ X_𝒮`. Proof plan: `⋆Pζ = ⋆f + 𝔤W` with `W ∈ H²` (`exists_gdecomp`, `gW_weak`-type
equation on `E`, `gg_reg`), so `Pζ = f + ⋆𝔤W ∈ L²` with `d(Pζ) = df + d⋆𝔤W ∈ L²`, `𝔤*ζ = 0`; the
distribution of `ζ` (`l2_transpose`) then has `𝒟ζ ∈ L²`, hence `ζ ∈ H¹` (`dReg` from order `0`: the
regularity of the transposed square system `𝒟^t𝒟` needs no a priori regularity of `ζ`); the
`H¹` form is in `X_𝒮` (`gauge` vanishes: `ζ ∈ 𝒮²` and density) and `i` of it is `(ζ, g)`
(`iotaE_injective`). -/
theorem step3_reg (β : YH O →L[ℝ] VH O)
    (i : XH O →L[ℝ] Edom D) (hi : ∀ x,
      (((i x : Sig D × L2F D 4).1 : L2F D 3) =
        toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) (XH.val O x))) ∧
      (i x : Sig D × L2F D 4).2 = toL2 D 4 (O.P (XH.val O x)) +
        D.τ₀ • thetaL2F D (toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) (XH.val O x))))
    (j : LinearMap.ker (β : YH O →ₗ[ℝ] VH O) →L[ℝ] Sig D)
    (hj : ∀ y, (j y : L2F D 3) = starL2F D (toL2 D 4 (YH.val O (y : YH O)).fst)) :
    ∀ p y, AE D p = j y → ∃ x', i x' = p := by
  intro p y hy
  have hpS : ((p : Sig D × L2F D 4).1 : L2F D 3) ∈ Sig D := (p : Sig D × L2F D 4).1.2
  have hE : ∀ χ χ', IsCodiffK D 3 χ χ' → ⟪(p : Sig D × L2F D 4).2, smL D 4 χ⟫ =
      ⟪((p : Sig D × L2F D 4).1 : L2F D 3), smL D 3 χ'⟫ := fun χ χ' hC => p.2 χ χ' hC
  have hPi : ((Sig D).orthogonalProjectionOnto (starL2F D ((p : Sig D × L2F D 4).2 -
      D.τ₀ • thetaL2F D ((p : Sig D × L2F D 4).1 : L2F D 3))) : L2F D 3) =
      starL2F D (toL2 D 4 (YH.val O (y : YH O)).fst) := by
    have h1 := congrArg Subtype.val hy
    rw [hj y] at h1
    exact h1
  obtain ⟨η, hgauge, hηL⟩ := GrpE.reg_core O _ _ hpS hE (YH.val O (y : YH O)).fst
    (YH.val O (y : YH O)).snd (show O.d4 (YH.val O (y : YH O)).fst = incl5 (YH.val O (y : YH O)).snd from
      (show ↥(YS O) from (y : YH O)).2) hPi
  refine ⟨(show XH O from ⟨η, LinearMap.mem_ker.2 hgauge⟩), ?_⟩
  apply iotaE_injective D
  apply Subtype.ext
  show (((i (show XH O from ⟨η, LinearMap.mem_ker.2 hgauge⟩) : Sig D × L2F D 4).1 : Sig D) : L2F D 3) =
    (((p : Sig D × L2F D 4).1 : Sig D) : L2F D 3)
  rw [(hi _).1]
  exact hηL

/-- **Step 3 (proved from the lemmas above).** As `exists_step3`
(`SolvInstSteps.lean`), with the additional hypothesis `hinj`: `𝔻⁽¹⁾` is injective on `𝒱`
(supplied by `exists_beta`). -/
theorem exists_step3' (β : YH O →L[ℝ] VH O) (R : XH O →L[ℝ] YH O)
    (hβA : ∀ x, β ((Pc O - R) x) = 0) (hβ : BetaChar O β) (hR : RChar O R)
    (hinj : ∀ v : VH O, (O.dirac 1 (VH.val O v)).1 = 0 → v = 0) :
    ∃ (E Hs G : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (_ : NormedAddCommGroup Hs) (_ : InnerProductSpace ℝ Hs) (_ : CompleteSpace Hs)
      (_ : NormedAddCommGroup G) (_ : NormedSpace ℝ G)
      (ι : E →L[ℝ] Hs) (A : E →L[ℝ] Hs) (KA : E →L[ℝ] G) (CA : ℝ) (i : XH O →L[ℝ] E)
      (j : LinearMap.ker (β : YH O →ₗ[ℝ] VH O) →L[ℝ] Hs),
      Function.Injective ι ∧ IsCompactOperator KA ∧ (∀ x, ‖x‖ ≤ CA * ‖A x‖ + ‖KA x‖) ∧
      (∀ z h : Hs, (∀ x : E, ⟪z, A x⟫ = ⟪h, ι x⟫) → ∃ y : E, ι y = z ∧ A y = h) ∧
      (∀ x, A (i x) = j ((Pc O - R).codRestrict (LinearMap.ker (β : YH O →ₗ[ℝ] VH O)) hβA x)) ∧
      Function.Injective i ∧ Function.Injective j ∧ DenseRange j ∧
      ∀ x y, A x = j y → ∃ x', i x' = x := by
  obtain ⟨G, nG, sG, KA, CA, hKA, hest⟩ := step3_estimate D
  obtain ⟨i, hiinj, hi⟩ := exists_iE O
  obtain ⟨j, hjinj, hj⟩ := exists_jE O β hβ
  exact ⟨Edom D, Sig D, G, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, nG, sG, iotaE D, AE D, KA, CA, i, j, iotaE_injective D, hKA, hest,
    step3_maximal D, step3_comm O β R hβA hβ hR i hi j hj, hiinj, hjinj,
    step3_j_dense O β hβ hinj j hj, step3_reg O β i hi j hj⟩

end Existence
end EinsteinSmallDiameter
