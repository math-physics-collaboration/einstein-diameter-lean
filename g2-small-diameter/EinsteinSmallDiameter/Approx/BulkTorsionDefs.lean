import EinsteinSmallDiameter.Approx.Curvature
import EinsteinSmallDiameter.Approx.SolutionParts
import EinsteinSmallDiameter.Existence.ThetaSmooth

/-!
# Definitions for the decomposition of the bulk torsion proposition

Everything lives on the six-manifold `H` (frame `E_a = Curv.frameVec`) and is read on the bulk cover
through the coframe `(θ, e¹, …, e⁶)` (`cofr`). Index conventions: Lean `Fin 6` index `i` is the coframe form
`e^{i+1}`; in the standard `ℝ⁷` (`Existence.elemForm`) the coordinate `0` is `θ` and `i.succ` is `e^{i+1}`;
the four families are indexed `Fin 4 = (σ, σθ₃, σθ₁, σθ₂)` as in `Assembly.Formal` (`famOf`).

* `efd`, `efdIter`, `varrho` — frame derivatives and `ϱ = min{r, L_b}`;
* `stdForm c = e⁰∧J₀ + Σ c_F V_F` and `aStd c = 2(Θ(stdForm c) − ψ₀) − 2Σ(c_F−1)e²³⁴⁵` (the algebraic
  function `𝒜` of the bulk torsion proposition);
* `betaStd I y`, `parStd P F y`, `tStd I y = β∧J₀ + Σ_F (dh_F)_∥∧χ_F + m̃·𝒜(c)` in the standard frame;
* `cofr I p : E7 →L E7`, `p ↦ (θ_p, e¹_p, …, e⁶_p)`.
-/

open scoped ContDiff Manifold
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace BulkTorsion

open Construction Existence Nil Curv

/-! ### Frame derivatives -/

section Frame

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Derivative of `f : H → V` along the frame vector `E_{a+1}` at `y` (`E_a = Curv.frameVec P y a`). -/
noncomputable def efd (P : Params) (a : Fin 6) (f : H → V) : H → V :=
  fun y ↦ fderiv ℝ (f ∘ toE6.symm) (toE6 y) (frameVec P y a)

/-- Iterated frame derivative `E_{l₀} E_{l₁} ⋯ f` (the head of the list is applied last). -/
noncomputable def efdIter (P : Params) : List (Fin 6) → (H → V) → H → V
  | [], f => f
  | a :: l, f => efd P a (efdIter P l f)

end Frame

/-- `ϱ = min{r, L_b}`. -/
noncomputable def varrho (P : Params) (y : H) : ℝ := min (rmin P.L2 P.L3 P.LT y) (Scales.Lb P)

/-! ### Standard forms on `ℝ⁷` -/

/-- `e^a` (standard coframe of `ℝ⁷`, `a = 0` is `θ`). -/
noncomputable def e1s (a : Fin 7) : Alt 1 := elemForm ![a]
/-- `e^{ab}`. -/
noncomputable def e2s (a b : Fin 7) : Alt 2 := elemForm ![a, b]
/-- `e^{abc}`. -/
noncomputable def e3s (a b c : Fin 7) : Alt 3 := elemForm ![a, b, c]
/-- `e^{abcd}`. -/
noncomputable def e4s (a b c d : Fin 7) : Alt 4 := elemForm ![a, b, c, d]

/-- Wedge `Λ² ∧ Λ² → Λ⁴`. -/
noncomputable def w22 (u v : Alt 2) : Alt 4 := ContinuousAlternatingMap.wedge (k := 2) (l := 2) u v
/-- Wedge `Λ¹ ∧ Λ³ → Λ⁴`. -/
noncomputable def w13 (u : Alt 1) (v : Alt 3) : Alt 4 := ContinuousAlternatingMap.wedge (k := 1) (l := 3) u v

/-- `J₀ = −e¹⁶ − e²⁴ + e³⁵` in the standard frame. -/
noncomputable def J0s : Alt 2 := -e2s 1 6 - e2s 2 4 + e2s 3 5

/-- `V_F = e¹²³, e¹⁴⁵, e³⁴⁶, e²⁵⁶` for `F = σ, σθ₃, σθ₁, σθ₂`. -/
noncomputable def Vs : Fin 4 → Alt 3 := ![e3s 1 2 3, e3s 1 4 5, e3s 3 4 6, e3s 2 5 6]

/-- `χ_F = Im Ω₀ − V_F = Σ_{F'≠F} V_{F'}`. -/
noncomputable def chis (F : Fin 4) : Alt 3 := ∑ F' ∈ Finset.univ.erase F, Vs F'

/-- `φ(c) = θ∧J₀ + Σ_F c_F V_F` in the standard frame, written as `φ₀ + Σ_F (c_F − 1)V_F`
(`φ₀ = stdPhi = e⁰∧J₀ + Im Ω₀`; `bt_phiAdd_std` is the statement that this is the pull-back of `φ_add`). -/
noncomputable def stdForm (c : Fin 4 → ℝ) : Alt 3 :=
  stdPhi + ∑ F, (c F - 1) • Vs F

/-- **The algebraic function `𝒜` of the bulk torsion proposition**: `𝒜(c) = 2(Θ(φ(c)) − ψ₀) − 2Σ_F(c_F − 1)e²³⁴⁵`
(`Θ(φ₀) = ψ₀`). Then `T₁ = … + m̃ 𝒜(c)`. -/
noncomputable def aStd (c : Fin 4 → ℝ) : Alt 4 :=
  (2 : ℝ) • (Theta (stdForm c) - stdPsi) - ((2 : ℝ) * ∑ F, (c F - 1)) • e4s 2 3 4 5

/-! ### The families -/

/-- The four families in the order `σ, σθ₃, σθ₁, σθ₂` (`= Assembly.Formal.Fam4`). -/
def famOf : Fin 4 → Fam := ![Fam.F0, Fam.F3, Fam.F1, Fam.F2]

/-- Transverse frame indices of `F` (0-based; 1-based `(4,5,6), (2,3,6), (1,2,5), (1,3,4)`), ordered so that
`T_F = sg F · e^{abc}`. -/
def trI : Fin 4 → Fin 3 → Fin 6 := ![![3, 4, 5], ![1, 2, 5], ![0, 1, 4], ![0, 2, 3]]
/-- The sign `s_F` in `T_F = s_F e^{tr_F}` (`T = e⁴⁵⁶, e²³⁶, −e¹²⁵, −e¹³⁴`). -/
def sgF : Fin 4 → ℝ := ![1, 1, -1, -1]
/-- Frame indices along the planes of `F` (1-based `(1,2,3), (1,4,5), (3,4,6), (2,5,6)`; 0-based here). -/
def plI : Fin 4 → Fin 3 → Fin 6 := ![![0, 1, 2], ![0, 3, 4], ![2, 3, 5], ![1, 4, 5]]

/-- The potential `h_F` of the family with index `F : Fin 4`. -/
noncomputable def hFi (P : Params) (F : Fin 4) : H → ℝ := hF P (famOf F)

/-- The vector `(c_F)_F` at `y`. -/
noncomputable def cvec (P : Params) (y : H) : Fin 4 → ℝ := fun F ↦ cF P (famOf F) y

/-- `⋆^F_⊥ u = s_F (u(E_a) e^{bc} + u(E_b) e^{ca} + u(E_c) e^{ab})`, `(a,b,c) = tr_F` (orientation `T_F`). -/
noncomputable def starPerpF (P : Params) (F : Fin 4) (y : H) (u : E6 →L[ℝ] ℝ) : E6 [⋀^Fin 2]→L[ℝ] ℝ :=
  sgF F • (u (frameVec P y (trI F 0)) • e2 P y (trI F 1) (trI F 2) +
    u (frameVec P y (trI F 1)) • e2 P y (trI F 2) (trI F 0) +
    u (frameVec P y (trI F 2)) • e2 P y (trI F 0) (trI F 1))

/-! ### The curvature remainder `β` and the parallel gradients -/

/-- The curvature form of the bundle at `y ∈ H°` (`dθ = π^*F`); junk `0` off `H°`. -/
noncomputable def Fval (I : ConstructionInput) (y : H) : E6 [⋀^Fin 2]→L[ℝ] ℝ :=
  open Classical in
  if h : y ∈ (HcircOpens : Set H) then I.F.val ⟨y, h⟩ else 0

/-- **`β = F − F₀ + Σ_F ⋆^F_⊥ d h_F`** (`F` the bundle curvature, so `β` contains `ω`). -/
noncomputable def betaAt (I : ConstructionInput) (y : H) : E6 [⋀^Fin 2]→L[ℝ] ℝ :=
  Fval I y - F0 I.P y + ∑ F : Fin 4, starPerpF I.P F y (dH (hFi I.P F) y)

/-- The frame components of `β`, assembled in the standard frame: `Σ_{a<b} β(E_a,E_b) e^{a+1,b+1}`. -/
noncomputable def betaStd (I : ConstructionInput) (y : H) : Alt 2 :=
  ∑ a : Fin 6, ∑ b : Fin 6, if a < b then
    betaAt I y ![frameVec I.P y a, frameVec I.P y b] • e2s a.succ b.succ else 0

/-- `(dh_F)_∥` in the standard frame: `Σ_{a ∈ planes of F} E_a h_F e^{a+1}`. -/
noncomputable def parStd (P : Params) (F : Fin 4) (y : H) : Alt 1 :=
  ∑ j : Fin 3, dH (hFi P F) y (frameVec P y (plI F j)) • e1s (plI F j).succ

/-- **The torsion of `φ_add` in the standard frame** (the bulk torsion proposition):
`β∧J₀ + Σ_F (dh_F)_∥∧χ_F + m̃ 𝒜(c)`. -/
noncomputable def tStd (I : ConstructionInput) (y : H) : Alt 4 :=
  w22 (betaStd I y) J0s + ∑ F : Fin 4, w13 (parStd I.P F y) (chis F) +
    Scales.mt I.P • aStd (cvec I.P y)

/-! ### The coframe map on the bulk cover -/

/-- A 1-form of degree one as a continuous linear functional. -/
noncomputable def altToCov (u : Alt 1) : E7 →L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1)).symm u

/-- The linear map `v ↦ (u₀(v), …, u₆(v))`. -/
noncomputable def covMap (u : Fin 7 → (E7 →L[ℝ] ℝ)) : E7 →L[ℝ] E7 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ E7.ofFun (fun i ↦ u i v)
      map_add' := fun v w ↦ by ext i; simp
      map_smul' := fun c v ↦ by ext i; simp }

/-- **The coframe map** `p ↦ (θ_p, e¹_p, …, e⁶_p) : T_pM → ℝ⁷` on the bulk cover. -/
noncomputable def cofr (I : ConstructionInput) (p : BulkCover I.D) : E7 →L[ℝ] E7 :=
  covMap (Fin.cases (altToCov (atPoint (thetaCover I.D).val p)) (fun i ↦ altToCov (eC i p)))

/-- The form `torsionOf` against a standard-frame datum: the abbreviation used in the reductions. -/
noncomputable def IsFrameForm (I : ConstructionInput) (t : H → Alt 4) (p : BulkCover I.D) : Prop :=
  torsionOf (Scales.τ₀ I.P) (phiAdd I) p = pullAlt (cofr I p) (t (bulkProj I.D p))

end BulkTorsion
end Approx
end EinsteinSmallDiameter
