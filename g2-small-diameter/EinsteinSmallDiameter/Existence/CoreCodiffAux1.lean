import EinsteinSmallDiameter.Existence.CoreRicciFlatAux2
import EinsteinSmallDiameter.Existence.CoreRicciFlatAux3
import TauCeti.Geometry.Manifold.Riemannian.Codifferential
import TauCeti.Analysis.InnerProductSpace.AlternatingForm
import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm

/-!
# Helpers for `CoreCodiff.codifferential_frame` (first block)

Facts on the four-dimensional form calculus `Form4` (`CoreRicciFlatAux2/3.lean`):

* `Form4.mextDeriv_eq_sum_wedgeCovector`: `dα = ∑ₐ ε_{bₐ} ∇_{bₐ}α` for an orthonormal basis `b`
  (the form-connection version of Tau Ceti's `TauCeti.extDeriv_eq_sum_wedgeCovector`);
* `CoreCodiffAux.formHodgeStar_apply_orthonormal`: the Hodge star of a form in an orthonormal basis;
* `Form4.exists_orthFrame`: a frame that is orthonormal near `x` and parallel at `x`;
* `Form4.covForm_volS_eq_zero`: the Riemannian volume form is parallel.
-/

open scoped ContDiff Manifold RealInnerProductSpace Topology
open Bundle CovariantDerivative Module TauCeti Set

set_option linter.unusedSectionVars false

namespace EinsteinSmallDiameter
namespace Existence

namespace CoreCodiffAux

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} [_i : Fact (finrank ℝ V = n)]

/-- **The Hodge star of a form in an orthonormal basis** `b`:
`(⋆α)(w) = ∑_{s} α(b_s) · vol(b_s, w)`, the sum over the increasing `k`-tuples `s`
(`Orientation.formHodgeStar_apply_eq_sum` with the dual basis of `b` equal to `b`). -/
theorem formHodgeStar_apply_orthonormal (o : Orientation ℝ V (Fin n)) {k l : ℕ}
    (hkl : k + l = finrank ℝ V) (b : OrthonormalBasis (Fin n) ℝ V)
    (α : V [⋀^Fin k]→L[ℝ] ℝ) (w : Fin l → V) :
    o.formHodgeStar hkl α w = ∑ s : powersetCard (Fin n) k,
      α (b ∘ powersetCard.ofFinEmbEquiv.symm s) *
        o.volumeForm (Fin.append (b ∘ powersetCard.ofFinEmbEquiv.symm s) w ∘
          Fin.cast (hkl.trans _i.out).symm) := by
  rw [o.formHodgeStar_apply_eq_sum hkl b.toBasis]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hd : ∀ i, LinearMap.BilinForm.dualBasis (innerₗ V) nondegenerate_inner b.toBasis i = b i := by
    intro i
    rw [Module.Basis.dualBasis_innerₗ_eq_sum]
    have hg : Matrix.gram ℝ b = 1 := by
      rw [Matrix.gram_eq_one_iff_orthonormal]; exact b.orthonormal
    simp [hg, Matrix.one_apply]
  have : (LinearMap.BilinForm.dualBasis (innerₗ V) nondegenerate_inner b.toBasis ∘
      powersetCard.ofFinEmbEquiv.symm s) = b ∘ powersetCard.ofFinEmbEquiv.symm s := by
    funext i; exact hd _
  rw [this]
  simp
end

end CoreCodiffAux

namespace Form4
open EinsteinSmallDiameter.Construction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold 𝓘(ℝ, E4) ∞ M]
  [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E4) ∞ E4 (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x)]

/-- `∇α` at `x` as a continuous linear map of the direction, with values in alternating forms. -/
noncomputable def covFormCLM {k : ℕ} (α : TauCeti.SmoothForm 𝓘(ℝ, E4) M ℝ k) (x : M) :
    TangentSpace 𝓘(ℝ, E4) x →L[ℝ] (TangentSpace 𝓘(ℝ, E4) x [⋀^Fin k]→L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => covFormAlt α x v
      map_add' := by
        intro u v
        ext w
        simp [covForm]
      map_smul' := by
        intro c v
        ext w
        simp [covForm] }

theorem covFormCLM_apply {k : ℕ} (α : TauCeti.SmoothForm 𝓘(ℝ, E4) M ℝ k) (x : M)
    (v : TangentSpace 𝓘(ℝ, E4) x) : covFormCLM α x v = covFormAlt α x v := rfl

theorem mextDeriv_eq_alt_covForm_gen {n : ℕ} (α : TauCeti.SmoothForm 𝓘(ℝ, E4) M ℝ n) (x : M)
    (w : Fin (n + 1) → TangentSpace 𝓘(ℝ, E4) x) :
    TauCeti.mextDeriv α.val x w =
      ∑ i : Fin (n + 1), (-1 : ℝ) ^ (i : ℕ) • covForm α.val x (w i) (i.removeNth w) := by
  classical
  have hex := fun u : TangentSpace 𝓘(ℝ, E4) x ↦ exists_parallelAt x u
  choose Yf hYf1 hYf2 hYf3 using hex
  let W : Fin (n + 1) → Π y : M, TangentSpace 𝓘(ℝ, E4) y := fun i ↦ Yf (w i)
  have hW : ∀ i, MDifferentiableAt 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, E4))
      (fun y ↦ TotalSpace.mk' E4 (E := TangentSpace 𝓘(ℝ, E4)) y (W i y)) x :=
    fun i ↦ (hYf1 (w i)).mdifferentiableAt (by simp)
  have hbr : ∀ i j, VectorField.mlieBracket 𝓘(ℝ, E4) (W i) (W j) x = 0 :=
    fun i j ↦ mlieBracket_eq_zero_of_parallelAt (hW i) (hW j) (hYf3 _) (hYf3 _)
  have h := TauCeti.mextDeriv_apply_vectorField_of_mlieBracket_eq_zero
    (φ := α.val) (V := W) (α.mdifferentiableAt x) hW hbr
  have hw' : (W · x) = w := funext fun l ↦ hYf2 (w l)
  rw [hw'] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd := covForm_apply_of_parallelAt α (x := x) (Y := fun j ↦ W (i.succAbove j))
    (fun j ↦ hW _) (fun j ↦ hYf3 _) (w i)
  have hx : (fun j ↦ W (i.succAbove j) x) = i.removeNth w := funext fun l ↦ hYf2 _
  rw [hx] at hd
  rw [hd]
  have hwi : W i x = w i := hYf2 _
  rw [hwi]
  simp only [zsmul_eq_mul, smul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rfl

theorem mextDeriv_eq_sum_wedgeCovector {n : ℕ} (α : TauCeti.SmoothForm 𝓘(ℝ, E4) M ℝ n) (x : M)
    (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E4) x)) :
    TauCeti.mextDeriv α.val x = ∑ a, TauCeti.wedgeCovector (b a) n (covFormAlt α x (b a)) := by
  have h1 : TauCeti.mextDeriv α.val x =
      ContinuousAlternatingMap.alternatizeUncurryFin (covFormCLM α x) := by
    ext w
    rw [mextDeriv_eq_alt_covForm_gen, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [zsmul_eq_mul, smul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rfl
  rw [h1, ← LinearEquiv.apply_symm_apply (TauCeti.alternatingFormEquiv _ (n + 1))
    (ContinuousAlternatingMap.alternatizeUncurryFin (covFormCLM α x)),
    TauCeti.alternatingFormEquiv_symm_alternatizeUncurryFin b, map_sum]
  simp only [TauCeti.wedgeCovector_apply, covFormCLM_apply]


/-- A frame orthonormal near `x`, equal to `b` at `x` and parallel at `x`. -/
theorem exists_orthFrame (x : M) (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E4) x)) :
    ∃ e : Fin 4 → Π y : M, TangentSpace 𝓘(ℝ, E4) y, (∀ i, IsParAt x (e i)) ∧ (∀ i, e i x = b i) ∧
      ∀ᶠ y in 𝓝 x, ∃ b' : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E4) y), ∀ i, b' i = e i y := by
  obtain ⟨e, he1, he2, he3, he4⟩ := TauCeti.Manifold.exists_contMDiff_geodesicFrame
    (I := 𝓘(ℝ, E4)) (M := M) b
  exact ⟨e, fun i => ⟨(he1 i).mdifferentiableAt (by simp), he3 i⟩, he4, he2⟩

variable (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E4) M (Fin 4))

/-- The Riemannian volume form of `o` as a smooth form. -/
noncomputable def volS : TauCeti.SmoothForm 𝓘(ℝ, E4) M ℝ 4 :=
  haveI : IsManifold 𝓘(ℝ, E4) (∞ + 1) M := by simpa using (inferInstance : IsManifold 𝓘(ℝ, E4) ∞ M)
  ⟨TauCeti.riemannianVolumeForm o,
    (TauCeti.isSmoothForm_riemannianVolumeForm (I := 𝓘(ℝ, E4)) (M := M) (n := ∞) o).mem_smoothBundleForms⟩

theorem volS_val : (volS o).val = TauCeti.riemannianVolumeForm o := rfl

theorem covForm_volS_eq_zero (x : M) (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E4) x))
    (v : TangentSpace 𝓘(ℝ, E4) x) : covForm (volS o).val x v = 0 := by
  obtain ⟨e, hpar, hex, hev⟩ := exists_orthFrame x b
  set c : M → ℝ := fun y => (volS o).val y (fun i => e i y) with hc
  have h1 : covForm (volS o).val x v (fun i => e i x) = mvfderiv 𝓘(ℝ, E4) c x v :=
    covForm_apply_of_parallelAt (volS o) (fun i => (hpar i).1) (fun i => (hpar i).2) v
  have h2 : ∀ᶠ y in 𝓝 x, c y * c y = 1 := by
    filter_upwards [hev] with y ⟨b', hb'⟩
    have : (fun i => e i y) = ⇑b' := funext fun i => (hb' i).symm
    have h := TauCeti.abs_riemannianVolumeForm_apply_orthonormal o y b'
    simp only [hc, this, volS_val]
    nlinarith [abs_mul_abs_self (TauCeti.riemannianVolumeForm o y b')]
  have hcx : c x * c x = 1 := h2.self_of_nhds
  have hd : MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ) c x := mdiff_apply_parAt (volS o) hpar
  have h3 : mvfderiv 𝓘(ℝ, E4) (fun y => c y * c y) x = 0 := by
    have : (fun y => c y * c y) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := h2
    rw [this.mvfderiv_eq]
    exact mvfderiv_const (I := 𝓘(ℝ, E4)) (M := M) (1 : ℝ) (x := x)
  rw [mvfderiv_fun_mul hd hd] at h3
  have h4 : mvfderiv 𝓘(ℝ, E4) c x v = 0 := by
    have h5 := congrArg (fun L => L v) h3
    simp only [add_apply, smul_apply, smul_eq_mul,
      zero_apply] at h5
    have hne : c x ≠ 0 := fun h => by simp [h] at hcx
    have : c x * (2 * mvfderiv 𝓘(ℝ, E4) c x v) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hne
    · linarith
  have h6 : covForm (volS o).val x v (fun i => b i) = 0 := by
    have : (fun i => e i x) = fun i => b i := funext hex
    rw [← this, h1, h4]
  -- a top alternating form vanishing on a basis vanishes
  have h7 : (covFormAlt (volS o) x v).toAlternatingMap = 0 := by
    rw [AlternatingMap.eq_smul_basis_det b.toBasis (covFormAlt (volS o) x v).toAlternatingMap]
    have : (covFormAlt (volS o) x v).toAlternatingMap (⇑b.toBasis) = 0 := h6
    rw [this]; simp
  ext w
  have := congrArg (fun f => f w) h7
  simpa using this

/-- **`∇` commutes with the Hodge star** (pointwise, at a point `x`): `∇_v(⋆β) = ⋆(∇_vβ)`, with `⋆` the
fibrewise Hodge star `Orientation.formHodgeStar` of `T_xM`. Proof: a frame orthonormal near `x` and
parallel at `x`, the star in an orthonormal basis (`formHodgeStar_apply_orthonormal`), the product rule,
and `∇ vol = 0` (`covForm_volS_eq_zero`). -/
theorem covForm_hodgeStar (x : M) (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E4) x))
    {k l : ℕ} (hkl : k + l = 4) (β : TauCeti.SmoothForm 𝓘(ℝ, E4) M ℝ k)
    (v : TangentSpace 𝓘(ℝ, E4) x) (w : Fin l → TangentSpace 𝓘(ℝ, E4) x) :
    covForm (TauCeti.SmoothForm.hodgeStar o hkl β).val x v w =
      (letI := o.fact_finrank_tangentSpace x
       (TauCeti.Manifold.Orientation.orientationAt o x).formHodgeStar
         (hkl.trans (o.fact_finrank_tangentSpace x).out.symm) (covFormAlt β x v)) w := by
  classical
  let := o.fact_finrank_tangentSpace x
  obtain ⟨e, hpar, hex, hev⟩ := exists_orthFrame x b
  have hex' := fun u : TangentSpace 𝓘(ℝ, E4) x ↦ exists_parallelAt x u
  choose Yf hYf1 hYf2 hYf3 using hex'
  let W : Fin l → Π y : M, TangentSpace 𝓘(ℝ, E4) y := fun j ↦ Yf (w j)
  have hW : ∀ j, IsParAt x (W j) := fun j ↦ ⟨(hYf1 (w j)).mdifferentiableAt (by simp), hYf3 _⟩
  have hWx : (fun j => W j x) = w := funext fun j ↦ hYf2 (w j)
  -- the index tuples and the fields `Zf s` (frame vectors, then the `W j`)
  let σ : powersetCard (Fin 4) k → Fin k → Fin 4 := fun s ↦ ⇑(powersetCard.ofFinEmbEquiv.symm s)
  let Zf : powersetCard (Fin 4) k → Fin 4 → Π y : M, TangentSpace 𝓘(ℝ, E4) y := fun s i ↦
    (Fin.append (fun j ↦ e (σ s j)) W : Fin (k + l) → Π y : M, TangentSpace 𝓘(ℝ, E4) y)
      (Fin.cast hkl.symm i)
  have hZ : ∀ s i, IsParAt x (Zf s i) := by
    intro s i
    simp only [Zf]
    refine Fin.addCases (motive := fun i : Fin (k + l) ↦
      IsParAt x ((Fin.append (fun j ↦ e (σ s j)) W : Fin (k + l) → Π y : M, TangentSpace 𝓘(ℝ, E4) y) i))
      (fun j ↦ ?_) (fun j ↦ ?_) (Fin.cast hkl.symm i)
    · simpa using hpar _
    · simpa using hW j
  have hZy : ∀ s y, (fun i ↦ Zf s i y) = (Fin.append (fun j ↦ e (σ s j) y) (fun j ↦ W j y) ∘
      Fin.cast hkl.symm : Fin 4 → TangentSpace 𝓘(ℝ, E4) y) := by
    intro s y
    funext i
    simp only [Zf, Function.comp_apply]
    refine Fin.addCases (motive := fun i : Fin (k + l) ↦
      (Fin.append (fun j ↦ e (σ s j)) W : Fin (k + l) → Π y : M, TangentSpace 𝓘(ℝ, E4) y) i y =
        Fin.append (fun j ↦ e (σ s j) y) (fun j ↦ W j y) i) (fun j ↦ ?_) (fun j ↦ ?_) (Fin.cast hkl.symm i)
    · simp
    · simp
  have hstar : ∀ᶠ y in 𝓝 x, (TauCeti.SmoothForm.hodgeStar o hkl β).val y (fun j ↦ W j y) =
      ∑ s, β.val y (fun i ↦ e (σ s i) y) * (volS o).val y (fun i ↦ Zf s i y) := by
    filter_upwards [hev] with y ⟨b', hb'⟩
    rw [TauCeti.SmoothForm.coe_hodgeStar, TauCeti.RoughForm.hodgeStar_apply]
    letI := o.fact_finrank_tangentSpace y
    rw [CoreCodiffAux.formHodgeStar_apply_orthonormal _ _ b']
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have h1 : b' ∘ powersetCard.ofFinEmbEquiv.symm s = fun i ↦ e (σ s i) y :=
      funext fun i ↦ hb' _
    rw [h1, hZy, volS_val, TauCeti.riemannianVolumeForm_apply]
  have hLHS : covForm (TauCeti.SmoothForm.hodgeStar o hkl β).val x v w =
      mvfderiv 𝓘(ℝ, E4) (fun y ↦ (TauCeti.SmoothForm.hodgeStar o hkl β).val y (fun j ↦ W j y)) x v := by
    have := covForm_apply_of_parallelAt (TauCeti.SmoothForm.hodgeStar o hkl β) (Y := W)
      (fun j ↦ (hW j).1) (fun j ↦ (hW j).2) v
    rw [hWx] at this
    exact this
  rw [hLHS, (Filter.EventuallyEq.mvfderiv_eq hstar)]
  have hdiffs : ∀ s ∈ Finset.univ, MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ)
      (fun y ↦ β.val y (fun i ↦ e (σ s i) y) * (volS o).val y (fun i ↦ Zf s i y)) x := fun s _ ↦
    (mdiff_apply_parAt β (fun i ↦ hpar (σ s i))).mul (mdiff_apply_parAt (volS o) (hZ s))
  rw [mvfderiv_finset_sum Finset.univ _ hdiffs]
  rw [CoreCodiffAux.formHodgeStar_apply_orthonormal _ _ b]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mvfderiv_fun_mul (mdiff_apply_parAt β (fun i ↦ hpar (σ s i))) (mdiff_apply_parAt (volS o) (hZ s))]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [mvfderiv_apply_parAt β (fun i ↦ hpar (σ s i)), mvfderiv_apply_parAt (volS o) (hZ s),
    covForm_volS_eq_zero o x b]
  have e1 : (fun i ↦ e (σ s i) x) = b ∘ powersetCard.ofFinEmbEquiv.symm s := funext fun i ↦ hex _
  have e2 : (fun i ↦ Zf s i x) = (Fin.append (b ∘ powersetCard.ofFinEmbEquiv.symm s) w ∘
      Fin.cast hkl.symm : Fin 4 → TangentSpace 𝓘(ℝ, E4) x) := by
    rw [hZy, hWx, e1]
  rw [e1, e2, volS_val, TauCeti.riemannianVolumeForm_apply]
  simp only [zero_apply, mul_zero, zero_add]
  rw [mul_comm]
  rfl

/-- **The codifferential in an orthonormal basis, for every oriented four-manifold with a smooth
metric** (Stage C of `CoreCodiff.codifferential_frame`): `(d*β)_x(w) = -∑ₐ (∇_{bₐ}β)_x(bₐ, w)`.
Proof: `d⋆β = ∑ₐ ε_{bₐ}∇_{bₐ}⋆β` (`mextDeriv_eq_sum_wedgeCovector`), `∇⋆ = ⋆∇` (`covForm_hodgeStar`),
and the pointwise identity `(-1)^(4(k+2)+1) ⋆ε_u⋆ = -ι_u` of Tau Ceti. -/
theorem codifferential_frame_aux (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E4) M (Fin 4)) {k l : ℕ}
    (hkl : k + 1 + l = 4)
    (β : TauCeti.SmoothForm 𝓘(ℝ, E4) M ℝ (k + 1)) (x : M)
    (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E4) x)) (w : Fin k → TangentSpace 𝓘(ℝ, E4) x) :
    (TauCeti.SmoothForm.codifferential o hkl β).val x w =
      -∑ a, covForm β.val x (b a) (Fin.cons (b a) w) := by
  have hlk : l + 1 + k = 4 := by omega
  let := o.fact_finrank_tangentSpace x
  set γ := TauCeti.SmoothForm.hodgeStar o hkl β with hγ
  have hd : TauCeti.mextDeriv γ.val x = ∑ a, TauCeti.wedgeCovector (b a) l (covFormAlt γ x (b a)) :=
    mextDeriv_eq_sum_wedgeCovector γ x b
  have hg : ∀ a, covFormAlt γ x (b a) =
      (TauCeti.Manifold.Orientation.orientationAt o x).formHodgeStar
        (hkl.trans (o.fact_finrank_tangentSpace x).out.symm) (covFormAlt β x (b a)) := by
    intro a
    ext u
    exact covForm_hodgeStar o x b hkl β (b a) u
  rw [TauCeti.SmoothForm.codifferential_apply o hkl hlk]
  simp only [Submodule.coe_smul, Pi.smul_apply, TauCeti.SmoothForm.coe_hodgeStar,
    TauCeti.RoughForm.hodgeStar_apply, TauCeti.mextDerivₗ_apply]
  rw [show TauCeti.mextDeriv ((TauCeti.RoughForm.hodgeStar o hkl) β.val) x = _ from hd]
  have key : ∀ a, ((-1 : ℝ) ^ (4 * (k + 2) + 1)) •
      (TauCeti.Manifold.Orientation.orientationAt o x).formHodgeStar
        (hlk.trans (o.fact_finrank_tangentSpace x).out.symm)
        (TauCeti.wedgeCovector (b a) l (covFormAlt γ x (b a))) =
      -ContinuousAlternatingMap.curryLeftFlipL (𝕜 := ℝ) (F := ℝ) (n := k) (b a)
        (covFormAlt β x (b a)) := by
    intro a
    rw [hg a]
    exact (TauCeti.Manifold.Orientation.orientationAt o x).neg_one_pow_smul_formHodgeStar_wedgeCovector_formHodgeStar
      (b a) (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
      (hlk.trans (o.fact_finrank_tangentSpace x).out.symm) (covFormAlt β x (b a))
  have hsum : ((-1 : ℝ) ^ (4 * (k + 2) + 1)) •
      (TauCeti.Manifold.Orientation.orientationAt o x).formHodgeStar
        (hlk.trans (o.fact_finrank_tangentSpace x).out.symm)
        (∑ a, TauCeti.wedgeCovector (b a) l (covFormAlt γ x (b a))) =
      -∑ a, ContinuousAlternatingMap.curryLeftFlipL (𝕜 := ℝ) (F := ℝ) (n := k) (b a)
        (covFormAlt β x (b a)) := by
    rw [map_sum, Finset.smul_sum, Finset.sum_congr rfl fun a _ ↦ key a, Finset.sum_neg_distrib]
  rw [hsum]
  simp only [ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.curryLeftFlipL_apply_apply]
  rfl

end Form4
end Existence
end EinsteinSmallDiameter
