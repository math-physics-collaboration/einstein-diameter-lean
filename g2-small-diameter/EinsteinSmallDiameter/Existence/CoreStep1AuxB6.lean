import EinsteinSmallDiameter.Existence.CoreStep1AuxB4
import EinsteinSmallDiameter.Existence.CoreStep1AuxB5

/-!
# The `Y`-part: `d_Y` of the slice of `∗_N df` is `Δ_Y f` (helper of `CoreStep1.lean`)

`star1_expand`, `slice_kap3` (slice of `ι₂ι₁ι₀ ∗_N df` is `−∗_Y d_Y f`), `top_star_gen`,
`mextDeriv_sliceY1`, `sliceY_dfF` and `term4`: `(d ι₂ι₁ι₀ ∗_N df)(ιF₀..ιF₃) = laplaceBeltrami (f(x,·))`
(Tau Ceti `hodgeLaplacian_eq_ofFunction_neg_laplaceBeltrami`).
-/

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle Module exteriorPower TauCeti
namespace EinsteinSmallDiameter
namespace Existence
namespace CoreStep1AuxB
open Construction CoreProduct CoreFrame G2
local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- a `1`-form as a linear map. -/
noncomputable def alt1Lin {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (β : V [⋀^Fin 1]→L[ℝ] ℝ) : V →ₗ[ℝ] ℝ where
  toFun v := β ![v]
  map_add' u v := by
    have h : ∀ x : V, Function.update (![u] : Fin 1 → V) 0 x = ![x] := by
      intro x; funext i; fin_cases i; rfl
    have := β.toAlternatingMap.toMultilinearMap.map_update_add ![u] 0 u v
    simp only [h] at this
    exact this
  map_smul' c v := by
    have h : ∀ x : V, Function.update (![v] : Fin 1 → V) 0 x = ![x] := by
      intro x; funext i; fin_cases i; rfl
    have := β.toAlternatingMap.toMultilinearMap.map_update_smul ![v] 0 c v
    simp only [h] at this
    exact this

theorem star1_expand {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {n : ℕ} [_i : Fact (Module.finrank ℝ V = n)] (o : Orientation ℝ V (Fin n))
    (F : OrthonormalBasis (Fin n) ℝ V) {l : ℕ} (hkl : 1 + l = Module.finrank ℝ V)
    (β : V [⋀^Fin 1]→L[ℝ] ℝ) (w : Fin l → V) :
    o.formHodgeStar hkl β w = ∑ c : Fin n, β ![F c] *
      o.volumeForm (Fin.append ![F c] w ∘ Fin.cast (hkl.trans _i.out).symm) := by
  have hβ : β = ∑ c : Fin n, β ![F c] • alternatingFormEquiv V 1 (ιMulti ℝ 1 ![F c]) := by
    ext v
    have hv : v = ![v 0] := by funext i; fin_cases i; rfl
    rw [hv]
    simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
      alternatingFormEquiv_ιMulti_apply, smul_eq_mul]
    have h1 := F.sum_repr' (v 0)
    have h2 : β ![v 0] = alt1Lin β (∑ c, ⟪F c, v 0⟫_ℝ • F c) := by rw [h1]; rfl
    rw [h2, map_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    simp only [map_smul, smul_eq_mul, Matrix.det_unique]
    simp [alt1Lin, real_inner_comm]
    ring
  conv_lhs => rw [hβ]
  rw [map_sum, ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    Orientation.formHodgeStar_alternatingFormEquiv_ιMulti_apply]

theorem top_star_gen {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {n : ℕ} [_i : Fact (Module.finrank ℝ V = n)] (o : Orientation ℝ V (Fin n))
    (F : OrthonormalBasis (Fin n) ℝ V) (hkl : n + 0 = Module.finrank ℝ V)
    (τ : V [⋀^Fin n]→L[ℝ] ℝ) (hs : o.volumeForm (fun k => F k) ≠ 0) :
    o.formHodgeStar hkl τ ![] = τ (fun k => F k) / o.volumeForm (fun k => F k) := by
  have hτ : τ = (τ (fun k => F k) / o.volumeForm (fun k => F k)) • o.volumeFormL := by
    refine alt_eq_of_basis F _ _ ?_
    simp only [ContinuousAlternatingMap.smul_apply, Orientation.volumeFormL_apply, smul_eq_mul]
    field_simp
  conv_lhs => rw [hτ, map_smul, Orientation.formHodgeStar_volumeFormL]
  simp

variable (Y : CoreY)

theorem slice_kap3 (f : E3 × Y.ah.Y → ℝ) (x : E3) (y : Y.ah.Y) :
    sliceY Y (contractX Y 2 (contractX Y 1 (contractX Y 0 (kap Y f)))) x y =
      -(TauCeti.RoughForm.hodgeStar Y.ah.orientation (show 1 + 3 = 4 by norm_num)
        (sliceY Y (dfF Y f) x)) y := by
  ext w
  have hL : (sliceY Y (contractX Y 2 (contractX Y 1 (contractX Y 0 (kap Y f)))) x y) w =
      starφ (phiN Y (x, y)) one_add_six (dfF Y f (x, y))
        (Fin.cons (Xv 0) (Fin.cons (Xv 1) (Fin.cons (Xv 2) (fun i : Fin 3 => incYL (w i)) : Fin 4 → E7) : Fin 5 → E7) : Fin 6 → E7) := by
    refine (ContinuousAlternatingMap.compContinuousLinearMap_apply _ _ _).trans ?_
    rfl
  have hR : (-(TauCeti.RoughForm.hodgeStar Y.ah.orientation (show 1 + 3 = 4 by norm_num)
        (sliceY Y (dfF Y f) x)) y) w =
      -∑ c : Fin 4, dfF Y f (x, y) ![incYL (Fv Y y c)] *
        TauCeti.riemannianVolumeForm Y.ah.orientation y
          (Fin.cons (adaptedBasis Y y c : TangentSpace 𝓘₄ y) w) := by
    letI := Y.ah.orientation.fact_finrank_tangentSpace y
    simp only [ContinuousAlternatingMap.neg_apply,
      TauCeti.RoughForm.hodgeStar_apply]
    congr 1
    refine (star1_expand (Y.ah.orientation.orientationAt y) (adaptedBasis Y y) _ _ w).trans ?_
    refine Finset.sum_congr rfl (fun c _ => ?_)
    have h1 : (sliceY Y (dfF Y f) x y) ![(adaptedBasis Y y c : TangentSpace 𝓘₄ y)] =
        dfF Y f (x, y) ![incYL (Fv Y y c)] :=
      (ContinuousAlternatingMap.compContinuousLinearMap_apply _ _ _).trans (by
        congr 1; funext i; fin_cases i; rfl)
    have h2 : (Fin.append ![(adaptedBasis Y y c : TangentSpace 𝓘₄ y)] w ∘
        Fin.cast (by simp : 4 = 1 + 3)) = Fin.cons (adaptedBasis Y y c : TangentSpace 𝓘₄ y) w := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · have h0 : (Fin.cast (by simp : 4 = 1 + 3) (0 : Fin 4)) = Fin.castAdd 3 (0 : Fin 1) := Fin.ext (by simp)
        simp only [Function.comp_apply, h0, Fin.append_left, Fin.cons_zero]; rfl
      · have h0 : (Fin.cast (by simp : 4 = 1 + 3) (i.succ : Fin 4)) = Fin.natAdd 1 i :=
          Fin.ext (by simp [add_comm])
        simp only [Function.comp_apply, h0, Fin.append_right, Fin.cons_succ]
    rw [h1, h2]
    rfl
  rw [hL, hR]
  exact kap3_apply Y (x, y) (dfF Y f (x, y)) w

/-- `d_Y` commutes with slicing, `C¹` version of `CoreProduct.mextDeriv_sliceY`. -/
theorem mextDeriv_sliceY1 {k : ℕ} {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ 1 ζ) (x : E3) :
    TauCeti.mextDeriv (sliceY Y ζ x) = sliceY Y (TauCeti.mextDeriv ζ) x := by
  rw [sliceY_eq_mpullback, sliceY_eq_mpullback]
  exact (TauCeti.mpullback_mextDeriv ((contMDiff_incl_aux Y x).of_le (by simp))
    ((TauCeti.isSmoothBundleForm_def 1 ζ).mpr ((TauCeti.isSmoothForm_def 1 ζ).mp hζ))).symm

theorem sliceY_dfF {f : E3 × Y.ah.Y → ℝ} (hf : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ f) (x : E3) :
    sliceY Y (dfF Y f) x = TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘₄ (fun y' => f (x, y'))) := by
  rw [sliceY_eq_mpullback]
  exact TauCeti.mpullback_mextDeriv_ofFunction ((contMDiff_incl_aux Y x).mdifferentiable (by simp))
    (hf.mdifferentiable (by simp))

set_option maxRecDepth 20000 in
theorem term4 {f : E3 × Y.ah.Y → ℝ} (hf : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ f) (x : E3) (y : Y.ah.Y) :
    atPoint (TauCeti.mextDeriv (contractX Y 2 (contractX Y 1 (contractX Y 0 (kap Y f))))) (x, y)
      (vF Y (x, y)) = TauCeti.Manifold.laplaceBeltrami 𝓘₄ (fun y' : Y.ah.Y => f (x, y')) y := by
  have hK := isSmoothForm_contractX Y (isSmoothForm_contractX Y (isSmoothForm_contractX Y
    (kap_smooth Y hf) 0) 1) 2
  have hg : ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ (fun y' : Y.ah.Y => f (x, y')) := hf.comp (contMDiff_incl_aux Y x)
  let o := Y.ah.orientation
  have hs : TauCeti.IsSmoothForm 𝓘₄ ∞ (TauCeti.RoughForm.ofFunction 𝓘₄ (fun y' : Y.ah.Y => f (x, y'))) :=
    TauCeti.isSmoothForm_ofFunction_iff.2 hg
  let gF : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 0 :=
    ⟨TauCeti.RoughForm.ofFunction 𝓘₄ (fun y' : Y.ah.Y => f (x, y')), hs.mem_smoothBundleForms⟩
  let D1 := TauCeti.mextDerivₗ 𝓘₄ 0 gF
  obtain ⟨S, hS⟩ : ∃ S : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 3,
      S = TauCeti.SmoothForm.hodgeStar o (show 0 + 1 + 3 = 4 by norm_num) D1 := ⟨_, rfl⟩
  -- (1) the slice
  have h1 : atPoint (TauCeti.mextDeriv (contractX Y 2 (contractX Y 1 (contractX Y 0 (kap Y f))))) (x, y)
      (vF Y (x, y)) = (TauCeti.mextDeriv (sliceY Y (contractX Y 2 (contractX Y 1 (contractX Y 0 (kap Y f)))) x)) y
        (fun k : Fin 4 => (adaptedBasis Y y k : TangentSpace 𝓘₄ y)) := by
    rw [mextDeriv_sliceY1 Y hK x]
    symm
    refine (ContinuousAlternatingMap.compContinuousLinearMap_apply _ _ _).trans ?_
    have hv : (⇑incYL ∘ fun k : Fin 4 => (adaptedBasis Y y k : TangentSpace 𝓘₄ y)) = vF Y (x, y) := by
      funext k; fin_cases k <;> rfl
    rw [hv]
  have h2 : sliceY Y (contractX Y 2 (contractX Y 1 (contractX Y 0 (kap Y f)))) x = -(S : TauCeti.RoughForm 𝓘₄ Y.ah.Y ℝ 3) := by
    funext y'
    rw [slice_kap3, sliceY_dfF Y hf x, hS]
    rfl
  have h3 : TauCeti.mextDeriv (-(S : TauCeti.RoughForm 𝓘₄ Y.ah.Y ℝ 3)) =
      -(TauCeti.mextDerivₗ 𝓘₄ 3 S : TauCeti.RoughForm 𝓘₄ Y.ah.Y ℝ (3 + 1)) := by
    have := congrArg (fun T : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ (3 + 1) => (T : TauCeti.RoughForm 𝓘₄ Y.ah.Y ℝ (3 + 1)))
      (map_neg (TauCeti.mextDerivₗ 𝓘₄ 3) S)
    exact this
  -- Tau Ceti: Δ_H g = d*dg
  have hl : 0 + 4 = 4 := by norm_num
  have hLap := TauCeti.SmoothForm.hodgeLaplacian_eq_ofFunction_neg_laplaceBeltrami o hl gF
  have hLap2 := TauCeti.SmoothForm.hodgeLaplacian_zero_add_one o (l := 3) (show 0 + (3 + 1) = 4 by norm_num)
    (show 0 + 1 + 3 = 4 by norm_num) gF
  have hcod := TauCeti.SmoothForm.codifferential_apply o (k := 0) (l := 3) (show 0 + 1 + 3 = 4 by norm_num)
    (show 3 + 1 + 0 = 4 by norm_num) D1
  rw [← hS] at hcod
  have hE : TauCeti.SmoothForm.hodgeLaplacian o (show 0 + (3 + 1) = 4 by norm_num) gF = (-1 : ℝ) ^ (4 * (0 + 2) + 1) • TauCeti.SmoothForm.hodgeStar o (show 3 + 1 + 0 = 4 by norm_num) (TauCeti.mextDerivₗ 𝓘₄ 3 S) := by
    rw [hLap2]
    exact hcod
  have hE2 := congrArg (fun T : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 0 => (T : TauCeti.RoughForm 𝓘₄ Y.ah.Y ℝ 0) y ![]) hE
  have hL2 := congrFun hLap y
  have hA : ((TauCeti.SmoothForm.hodgeStar o (show 3 + 1 + 0 = 4 by norm_num)
      (TauCeti.mextDerivₗ 𝓘₄ 3 S) : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 0) : TauCeti.RoughForm 𝓘₄ Y.ah.Y ℝ 0) y ![] =
      -((TauCeti.mextDeriv S.val) y (fun k : Fin 4 => (adaptedBasis Y y k : TangentSpace 𝓘₄ y))) := by
    letI := o.fact_finrank_tangentSpace y
    rw [TauCeti.SmoothForm.coe_hodgeStar, TauCeti.RoughForm.hodgeStar_apply]
    have hvol : (o.orientationAt y).volumeForm (fun k : Fin 4 => (adaptedBasis Y y k : TangentSpace 𝓘₄ y)) = -1 :=
      volY_F Y y
    refine (top_star_gen (o.orientationAt y) (adaptedBasis Y y) _ _ (by rw [hvol]; norm_num)).trans ?_
    rw [hvol, div_neg, div_one]
    rfl
  rw [h1, h2, h3]
  have hB : ((TauCeti.SmoothForm.hodgeLaplacian o hl gF : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 0) :
      TauCeti.RoughForm 𝓘₄ Y.ah.Y ℝ 0) y ![] =
      -TauCeti.Manifold.laplaceBeltrami 𝓘₄ (fun y' : Y.ah.Y => f (x, y')) y := by
    rw [hL2]
    simp [gF, TauCeti.RoughForm.ofFunction_apply]
  have hE3 : ((TauCeti.SmoothForm.hodgeLaplacian o hl gF : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 0) :
      TauCeti.RoughForm 𝓘₄ Y.ah.Y ℝ 0) y ![] =
      -(((TauCeti.SmoothForm.hodgeStar o (show 3 + 1 + 0 = 4 by norm_num)
      (TauCeti.mextDerivₗ 𝓘₄ 3 S) : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 0) : TauCeti.RoughForm 𝓘₄ Y.ah.Y ℝ 0) y ![]) := by
    refine hE2.trans ?_
    have e : ((((-1 : ℝ) ^ (4 * (0 + 2) + 1)) • (TauCeti.SmoothForm.hodgeStar o (show 3 + 1 + 0 = 4 by norm_num)
      (TauCeti.mextDerivₗ 𝓘₄ 3 S) : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 0) : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 0) :
      TauCeti.RoughForm 𝓘₄ Y.ah.Y ℝ 0) y ![] = ((-1 : ℝ) ^ (4 * (0 + 2) + 1)) *
      (((TauCeti.SmoothForm.hodgeStar o (show 3 + 1 + 0 = 4 by norm_num)
      (TauCeti.mextDerivₗ 𝓘₄ 3 S) : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 0) : TauCeti.RoughForm 𝓘₄ Y.ah.Y ℝ 0) y ![]) := rfl
    rw [e]
    norm_num
  rw [hB] at hE3
  have hn : (((-(↑(TauCeti.mextDerivₗ 𝓘₄ 3 S) : TauCeti.RoughForm 𝓘₄ Y.ah.Y ℝ 4)) y)
      (fun k : Fin 4 => (adaptedBasis Y y k : TangentSpace 𝓘₄ y))) =
      -((TauCeti.mextDeriv S.val) y (fun k : Fin 4 => (adaptedBasis Y y k : TangentSpace 𝓘₄ y))) := rfl
  rw [hn]
  linarith

end CoreStep1AuxB
end Existence
end EinsteinSmallDiameter
