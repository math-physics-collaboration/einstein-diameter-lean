import EinsteinSmallDiameter.NearlyParallel.Defs
import EinsteinSmallDiameter.NearlyParallel.Algebra
import EinsteinSmallDiameter.NearlyParallel.FrameAux
import EinsteinSmallDiameter.G2.HodgeSetup
import EinsteinSmallDiameter.G2.HodgeStar
import EinsteinSmallDiameter.G2.StandardForm

/-!
# L1: linear algebra on one tangent space (G₂ frames)

At a point `x` with a G₂ frame `b` (`IsG2Frame`), tensors on `T_xM` are read as arrays by
evaluating them on `b`. The lemmas here are pointwise algebra on an abstract inner product space
(the fibre `T_xM`), with the Tau Ceti Hodge star:

* H `hodgeStar_g2Frame`: `⋆φ` has the coefficients `psiC` in a G₂ frame;
* I1 `contract1_of_g2Frame`, I2 `contract2_of_g2Frame`: the identities t1, t2 in invariant form,
  valid in *every* orthonormal basis (basis independence of a contraction);
* I6 `phi_psi_contract_g2Frame`: the identity t6 in invariant form, contracted over a G₂ frame;
* `wedgePhi` (`(v♭ ∧ φ)(w₀,…,w₃)`, explicit formula) and the pointwise identity
  `wedgePhi_sub_swap` used in the curvature step.
-/

open scoped ContDiff Manifold RealInnerProductSpace
open Bundle

set_option linter.unusedSectionVars false

namespace EinsteinSmallDiameter
namespace NearlyParallel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘(ℝ, E7) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E7) x)]

open Alg

/-- The linear isometry `T_xM → ℝ⁷` sending the orthonormal basis `b` to the standard basis
(`frameIso_apply`); used to transport statements from the model space to `T_xM`. -/
noncomputable def frameIso {x : M} (b : OrthonormalBasis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, E7) x)) :
    TangentSpace 𝓘(ℝ, E7) x ≃ₗᵢ[ℝ] E7 :=
  b.repr.trans (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 7)))

/-- `frameIso b` sends `b i` to the standard basis vector `eᵢ`. -/
theorem frameIso_apply {x : M} (b : OrthonormalBasis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, E7) x))
    (i : Fin 7) : frameIso b (b i) = E7.e i := by
  ext j
  change (b.repr (b i)) j = if j = i then 1 else 0
  simp


theorem hodgeStar_g2Frame_of_model
    (hmodel : ∀ hkl : 3 + 4 = Module.finrank ℝ E7, G2.o7.formHodgeStar hkl G2.phi0 = G2.psi0)
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E7) M (Fin 7))
    (φ : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ 3) (x : M)
    (b : OrthonormalBasis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, E7) x)) (hb : IsG2Frame M o φ x b)
    (i j k l : Fin 7) :
    TauCeti.RoughForm.hodgeStar o (by norm_num : 3 + 4 = 7) φ x ![b i, b j, b k, b l] =
      psiR i j k l := by
  let _ := o.fact_finrank_tangentSpace x
  rw [TauCeti.RoughForm.hodgeStar_apply]
  set D := frameIso b with hD
  have hφ : φ x = G2.phi0.compContinuousLinearMap D.toLinearIsometry.toContinuousLinearMap := by
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    refine Module.Basis.ext_alternating b.toBasis fun v _ => ?_
    have hv : (fun i => b.toBasis (v i)) = ![b (v 0), b (v 1), b (v 2)] := by
      funext i; fin_cases i <;> simp
    have h1 := hb.2 (v 0) (v 1) (v 2)
    show (φ x) (fun i => b.toBasis (v i)) = G2.phi0 (fun m => D (b.toBasis (v m)))
    rw [hv]
    have hv2 : (fun m => D (b.toBasis (v m))) = ![E7.e (v 0), E7.e (v 1), E7.e (v 2)] := by
      funext m; fin_cases m <;> simp [hD, frameIso_apply]
    rw [hv2, G2.phi0_e]
    exact h1
  have hO : Orientation.map (Fin 7) D.toLinearEquiv ((o.orientationAt x)) = G2.o7 := by
    have h2 : b.toBasis.orientation = -(o.orientationAt x) := hb.1
    have h3 : o.orientationAt x = -b.toBasis.orientation := by rw [h2]; exact (neg_neg (o.orientationAt x)).symm
    rw [h3, Orientation.map_neg, G2.o7, ← Module.Basis.orientation_map]
    congr 2
    exact Module.Basis.eq_of_apply_eq fun i => by simp [hD, frameIso_apply, G2.eb_apply]
  have key := Orientation.formHodgeStar_compContinuousLinearMap (k := 3) (l := 4) (o.orientationAt x) D
    (by rw [(o.fact_finrank_tangentSpace x).out]) (by rw [G2.finrank_E7.out]) G2.phi0
  rw [hO, hmodel] at key
  rw [hφ, ← key]
  have hv2 : (fun m => D (![b i, b j, b k, b l] m)) = ![E7.e i, E7.e j, E7.e k, E7.e l] := by
    funext m; fin_cases m <;> simp [hD, frameIso_apply]
  show G2.psi0 (fun m => D (![b i, b j, b k, b l] m)) = _
  rw [hv2, G2.psi0_e]
  rfl

/-- **H.** In a G₂ frame (oriented by `-o`, with `vol = -e⁰¹²³⁴⁵⁶`), the Hodge star of `φ`
has the coefficients of `ψ₀`: `(⋆φ)_x(b_i, b_j, b_k, b_l) = psiC i j k l`.

Proof idea: `TauCeti.RoughForm.hodgeStar_apply` reduces to `Orientation.formHodgeStar` of the
tangent space. Transport along the isometry `b.repr` with
`Orientation.formHodgeStar_compContinuousLinearMap` to `EuclideanSpace ℝ (Fin 7)`, where the
orientation is minus the standard one (`Orientation.formHodgeStar_neg_orientation`); there show
`⋆φ₀ = ψ₀` by the characterization `Orientation.wedge_formHodgeStar_apply`
(`α ∧ ⋆β = ⟨α,β⟩ vol`) on basis 3-forms, or by `Orientation.formHodgeStar_apply` with
`volumeForm` of an orthonormal basis (`Orientation.volumeForm_robust`) =
`Basis.det`. Here `(⋆φ₀)(w) = (1/3!) ∑ φ_{ijk} vol(e_i,e_j,e_k,w) = ψ₀(w)` for
`vol = -e⁰¹²³⁴⁵⁶`. -/
theorem hodgeStar_g2Frame (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E7) M (Fin 7))
    (φ : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ 3) (x : M)
    (b : OrthonormalBasis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, E7) x)) (hb : IsG2Frame M o φ x b)
    (i j k l : Fin 7) :
    TauCeti.RoughForm.hodgeStar o (by norm_num : 3 + 4 = 7) φ x ![b i, b j, b k, b l] =
      psiR i j k l :=
  hodgeStar_g2Frame_of_model (fun _ => G2.hodgeStar_phi0) o φ x b hb i j k l

/-- **I1.** If `φ_x` is a G₂ form (some G₂ frame `b`), then in *every* orthonormal basis `b'`
of `T_xM`: `∑_{k,l} φ(a, b'_k, b'_l) φ(c, b'_k, b'_l) = 6 ⟨a, c⟩`.

Proof idea: the left side is a contraction over `b'` of two slots, independent of the
orthonormal basis (`OrthonormalBasis.sum_inner_mul_inner` after writing `φ(a, ·, w)` through
`InnerProductSpace.toDual`, or expand `b'_k` in `b` and use orthogonality of the change of
basis); in the basis `b` it is `phi_phi_contract1` after expanding `a, c` in `b`
(`b.sum_repr`, multilinearity). -/
theorem contract1_of_g2Frame {o : TauCeti.Manifold.Orientation 𝓘(ℝ, E7) M (Fin 7)}
    {φ : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ 3} {x : M}
    {b : OrthonormalBasis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, E7) x)} (hb : IsG2Frame M o φ x b)
    (b' : OrthonormalBasis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, E7) x))
    (a c : TangentSpace 𝓘(ℝ, E7) x) :
    ∑ k, ∑ l, φ x ![a, b' k, b' l] * φ x ![c, b' k, b' l] = 6 * ⟪a, c⟫ := by
  set f : (TangentSpace 𝓘(ℝ, E7) x) [⋀^Fin 3]→L[ℝ] ℝ := φ x with hf
  have step : ∀ a c : TangentSpace 𝓘(ℝ, E7) x,
      ∑ k, ∑ l, f ![a, b' k, b' l] * f ![c, b' k, b' l] =
      ∑ k, ∑ l, f ![a, b k, b l] * f ![c, b k, b l] := by
    intro a c
    have h1 : ∀ k, ∑ l, f ![a, b' k, b' l] * f ![c, b' k, b' l] =
        ∑ l, f ![a, b' k, b l] * f ![c, b' k, b l] := fun k =>
      Lin.sum_basis_indep b b' (F := fun y => f ![a, b' k, y]) (G := fun y => f ![c, b' k, y])
        (Lin.slot3_2 f _ _) (Lin.slot3_2 f _ _)
    simp_rw [h1]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact Lin.sum_basis_indep b b' (F := fun y => f ![a, y, b l]) (G := fun y => f ![c, y, b l])
      (Lin.slot3_1 f _ _) (Lin.slot3_1 f _ _)
  rw [step]
  refine Lin.ext_basis2 b (F := fun a c => ∑ k, ∑ l, f ![a, b k, b l] * f ![c, b k, b l])
    (G := fun a c => 6 * ⟪a, c⟫) ?_ ?_ ?_ ?_ ?_ a c
  · intro c; lin
  · intro c; lin
  · intro a
    lin
  · intro a; lin
  · intro i j
    have e : ∀ i k l, f ![b i, b k, b l] = phiR i k l := fun i k l => hb.2 i k l
    simp only [e]
    rw [phi_phi_contract1, b.inner_eq_ite]
    simp [dl]

/-- **I2.** If `φ_x` is a G₂ form with G₂ frame `b`, then in every orthonormal basis `b'`:
`(⋆φ)(a₁,a₂,c₁,c₂) = ∑_l φ(a₁,a₂,b'_l) φ(c₁,c₂,b'_l) - ⟨a₁,c₁⟩⟨a₂,c₂⟩ + ⟨a₁,c₂⟩⟨a₂,c₁⟩`.

Proof idea: as I1 (one contracted slot: basis independence is
`OrthonormalBasis.sum_inner_mul_inner`), then `phi_phi_contract2` in the frame `b` and H for
the coefficients of `⋆φ`. -/
theorem contract2_of_g2Frame {o : TauCeti.Manifold.Orientation 𝓘(ℝ, E7) M (Fin 7)}
    {φ : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ 3} {x : M}
    {b : OrthonormalBasis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, E7) x)} (hb : IsG2Frame M o φ x b)
    (b' : OrthonormalBasis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, E7) x))
    (a₁ a₂ c₁ c₂ : TangentSpace 𝓘(ℝ, E7) x) :
    TauCeti.RoughForm.hodgeStar o (by norm_num : 3 + 4 = 7) φ x ![a₁, a₂, c₁, c₂] =
      ∑ l, φ x ![a₁, a₂, b' l] * φ x ![c₁, c₂, b' l] - ⟪a₁, c₁⟫ * ⟪a₂, c₂⟫ +
        ⟪a₁, c₂⟫ * ⟪a₂, c₁⟫ := by
  set f : (TangentSpace 𝓘(ℝ, E7) x) [⋀^Fin 3]→L[ℝ] ℝ := φ x with hf
  set g : (TangentSpace 𝓘(ℝ, E7) x) [⋀^Fin 4]→L[ℝ] ℝ :=
    TauCeti.RoughForm.hodgeStar o (by norm_num : 3 + 4 = 7) φ x with hg
  have hH : ∀ i j k l, g ![b i, b j, b k, b l] = psiR i j k l := fun i j k l =>
    hodgeStar_g2Frame o φ x b hb i j k l
  have step : ∑ l, f ![a₁, a₂, b' l] * f ![c₁, c₂, b' l] =
      ∑ l, f ![a₁, a₂, b l] * f ![c₁, c₂, b l] :=
    Lin.sum_basis_indep b b' (F := fun y => f ![a₁, a₂, y]) (G := fun y => f ![c₁, c₂, y])
      (Lin.slot3_2 f _ _) (Lin.slot3_2 f _ _)
  show g ![a₁, a₂, c₁, c₂] = ∑ l, f ![a₁, a₂, b' l] * f ![c₁, c₂, b' l] - ⟪a₁, c₁⟫ * ⟪a₂, c₂⟫ +
        ⟪a₁, c₂⟫ * ⟪a₂, c₁⟫
  rw [step]
  refine Lin.ext_basis4 b (F := fun a₁ a₂ c₁ c₂ => g ![a₁, a₂, c₁, c₂])
    (G := fun a₁ a₂ c₁ c₂ => ∑ l, f ![a₁, a₂, b l] * f ![c₁, c₂, b l] - ⟪a₁, c₁⟫ * ⟪a₂, c₂⟫ +
        ⟪a₁, c₂⟫ * ⟪a₂, c₁⟫) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a₁ a₂ c₁ c₂
  all_goals first | (intros; lin) | skip
  intro i j k m
  have e : ∀ i k l, f ![b i, b k, b l] = phiR i k l := fun i k l => hb.2 i k l
  simp only [e, hH, b.inner_eq_ite, phi_phi_contract2]
  simp [dl]
  ring

/-- `(v♭ ∧ φ)(w₀, w₁, w₂, w₃) = ⟨v,w₀⟩φ(w₁,w₂,w₃) - ⟨v,w₁⟩φ(w₀,w₂,w₃) + ⟨v,w₂⟩φ(w₀,w₁,w₃)
- ⟨v,w₃⟩φ(w₀,w₁,w₂)`, written out (no wedge-product API is used). -/
noncomputable def wedgePhi (φ : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ 3) (x : M)
    (v : TangentSpace 𝓘(ℝ, E7) x) (w : Fin 4 → TangentSpace 𝓘(ℝ, E7) x) : ℝ :=
  ⟪v, w 0⟫ * φ x ![w 1, w 2, w 3] - ⟪v, w 1⟫ * φ x ![w 0, w 2, w 3] +
    ⟪v, w 2⟫ * φ x ![w 0, w 1, w 3] - ⟪v, w 3⟫ * φ x ![w 0, w 1, w 2]

/-- **I6.** Invariant form of t6 at a G₂ frame `b`: for all `v, a₁, a₂, c₁, c₂`,
`∑_l [(⋆φ)(v,a₁,a₂,b_l) φ(c₁,c₂,b_l) + φ(a₁,a₂,b_l) (⋆φ)(v,c₁,c₂,b_l)] = -(v♭∧φ)(a₁,a₂,c₁,c₂)`.

Proof idea: expand `v, a₁, a₂, c₁, c₂` in `b` (multilinearity; `b.sum_repr`), use `hb.2`, H
(`hodgeStar_g2Frame`) and `Alg.phi_psi_contract_eq_neg_W`; `⟪b_i, b_j⟫ = δ_{ij}`
(`b.orthonormal`). -/
theorem phi_psi_contract_g2Frame {o : TauCeti.Manifold.Orientation 𝓘(ℝ, E7) M (Fin 7)}
    {φ : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ 3} {x : M}
    {b : OrthonormalBasis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, E7) x)} (hb : IsG2Frame M o φ x b)
    (v a₁ a₂ c₁ c₂ : TangentSpace 𝓘(ℝ, E7) x) :
    ∑ l, (TauCeti.RoughForm.hodgeStar o (by norm_num : 3 + 4 = 7) φ x ![v, a₁, a₂, b l] *
          φ x ![c₁, c₂, b l] +
        φ x ![a₁, a₂, b l] *
          TauCeti.RoughForm.hodgeStar o (by norm_num : 3 + 4 = 7) φ x ![v, c₁, c₂, b l]) =
      -wedgePhi φ x v ![a₁, a₂, c₁, c₂] := by
  set f : (TangentSpace 𝓘(ℝ, E7) x) [⋀^Fin 3]→L[ℝ] ℝ := φ x with hf
  set g : (TangentSpace 𝓘(ℝ, E7) x) [⋀^Fin 4]→L[ℝ] ℝ :=
    TauCeti.RoughForm.hodgeStar o (by norm_num : 3 + 4 = 7) φ x with hg
  have hH : ∀ i j k l, g ![b i, b j, b k, b l] = psiR i j k l := fun i j k l =>
    hodgeStar_g2Frame o φ x b hb i j k l
  have hw : ∀ v a₁ a₂ c₁ c₂ : TangentSpace 𝓘(ℝ, E7) x, wedgePhi φ x v ![a₁, a₂, c₁, c₂] =
      ⟪v, a₁⟫ * f ![a₂, c₁, c₂] - ⟪v, a₂⟫ * f ![a₁, c₁, c₂] + ⟪v, c₁⟫ * f ![a₁, a₂, c₂] -
        ⟪v, c₂⟫ * f ![a₁, a₂, c₁] := by
    intro v a₁ a₂ c₁ c₂
    simp [wedgePhi, hf]
  show ∑ l, (g ![v, a₁, a₂, b l] * f ![c₁, c₂, b l] + f ![a₁, a₂, b l] * g ![v, c₁, c₂, b l]) =
    -wedgePhi φ x v ![a₁, a₂, c₁, c₂]
  rw [hw]
  revert v a₁ a₂ c₁ c₂
  refine Lin.ext_basis5 b
    (F := fun v a₁ a₂ c₁ c₂ => ∑ l, (g ![v, a₁, a₂, b l] * f ![c₁, c₂, b l] +
      f ![a₁, a₂, b l] * g ![v, c₁, c₂, b l]))
    (G := fun v a₁ a₂ c₁ c₂ => -(⟪v, a₁⟫ * f ![a₂, c₁, c₂] - ⟪v, a₂⟫ * f ![a₁, c₁, c₂] +
      ⟪v, c₁⟫ * f ![a₁, a₂, c₂] - ⟪v, c₂⟫ * f ![a₁, a₂, c₁])) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first | (intros; lin) | skip
  intro i j k l m
  have e : ∀ i k l, f ![b i, b k, b l] = phiR i k l := fun i k l => hb.2 i k l
  simp only [e, hH, b.inner_eq_ite]
  have := phi_psi_contract_eq_neg_W i j k l m
  simp only [W, dl] at this
  rw [this]

/-- **Antisymmetrised `ι_v(u♭∧φ)` is a derivation action.** For any 3-form value `φ_x` and
vectors `u, v, w₀, w₁, w₂`:
`(u♭∧φ)(v, w) - (v♭∧φ)(u, w) = ∑ᵢ φ(w with wᵢ replaced by S_{uv} wᵢ)`,
`S_{uv} a = ⟨v,a⟩u - ⟨u,a⟩v` (the curvature endomorphism of the unit sphere, `R(u,v)`).

Proof idea: unfold `wedgePhi`, `Fin.sum_univ_three`, `Function.update` on `![…]`; expand
`φ x` by linearity in each slot (`map_sub`, `map_smul` via `ContinuousAlternatingMap.map_update_*`
or `simp` with `Matrix.cons` lemmas), use antisymmetry (`ContinuousAlternatingMap.map_swap`) and
`real_inner_comm`; `ring`. -/
theorem wedgePhi_sub_swap (φ : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ 3) (x : M)
    (u v : TangentSpace 𝓘(ℝ, E7) x) (w : Fin 3 → TangentSpace 𝓘(ℝ, E7) x) :
    wedgePhi φ x u (Fin.cons v w) - wedgePhi φ x v (Fin.cons u w) =
      ∑ i : Fin 3, φ x (Function.update w i (⟪v, w i⟫ • u - ⟪u, w i⟫ • v)) := by
  set f := φ x with hf
  have h1 : ∀ a b c : TangentSpace 𝓘(ℝ, E7) x, f ![a, b, c] = - f ![b, a, c] := by
    intro a b c
    have := f.map_swap ![a, b, c] (i := 0) (j := 1) (by decide)
    have e : (![a, b, c] ∘ Equiv.swap (0 : Fin 3) 1) = ![b, a, c] := by
      ext k; fin_cases k <;> simp [Equiv.swap_apply_def]
    rw [e] at this
    have this' : (f _ : ℝ) = -(f ![a, b, c] : ℝ) := this
    linarith
  have h2 : ∀ a b c : TangentSpace 𝓘(ℝ, E7) x, f ![a, b, c] = - f ![a, c, b] := by
    intro a b c
    have := f.map_swap ![a, b, c] (i := 1) (j := 2) (by decide)
    have e : (![a, b, c] ∘ Equiv.swap (1 : Fin 3) 2) = ![a, c, b] := by
      ext k; fin_cases k <;> simp [Equiv.swap_apply_def]
    rw [e] at this
    have this' : (f _ : ℝ) = -(f ![a, b, c] : ℝ) := this
    linarith
  have h3 : ∀ a b c : TangentSpace 𝓘(ℝ, E7) x, f ![a, b, c] = - f ![c, b, a] := by
    intro a b c
    have := f.map_swap ![a, b, c] (i := 0) (j := 2) (by decide)
    have e : (![a, b, c] ∘ Equiv.swap (0 : Fin 3) 2) = ![c, b, a] := by
      ext k; fin_cases k <;> simp [Equiv.swap_apply_def]
    rw [e] at this
    have this' : (f _ : ℝ) = -(f ![a, b, c] : ℝ) := this
    linarith
  have e0 : w = ![w 0, w 1, w 2] := by ext i; fin_cases i <;> rfl
  have hc : ∀ a : TangentSpace 𝓘(ℝ, E7) x, (Fin.cons a w : Fin 4 → TangentSpace 𝓘(ℝ, E7) x) =
      ![a, w 0, w 1, w 2] := by
    intro a; ext i; fin_cases i <;> rfl
  have U0 : ∀ a, Function.update w 0 a = ![a, w 1, w 2] := by
    intro a; ext i; fin_cases i <;> simp [Function.update]
  have U1 : ∀ a, Function.update w 1 a = ![w 0, a, w 2] := by
    intro a; ext i; fin_cases i <;> simp [Function.update]
  have U2 : ∀ a, Function.update w 2 a = ![w 0, w 1, a] := by
    intro a; ext i; fin_cases i <;> simp [Function.update]
  rw [hc, hc]
  simp only [wedgePhi, Fin.sum_univ_three, U0, U1, U2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  have UU0 : ∀ a q r y : TangentSpace 𝓘(ℝ, E7) x, Function.update ![a, q, r] 0 y = ![y, q, r] := by
    intro a q r y; ext i; fin_cases i <;> simp [Function.update]
  have UU1 : ∀ a q r y : TangentSpace 𝓘(ℝ, E7) x, Function.update ![a, q, r] 1 y = ![a, y, r] := by
    intro a q r y; ext i; fin_cases i <;> simp [Function.update]
  have UU2 : ∀ a q r y : TangentSpace 𝓘(ℝ, E7) x, Function.update ![a, q, r] 2 y = ![a, q, y] := by
    intro a q r y; ext i; fin_cases i <;> simp [Function.update]
  have L0 : ∀ (s t : ℝ) (a b q r : TangentSpace 𝓘(ℝ, E7) x),
      (f ![s • a - t • b, q, r] : ℝ) = s * f ![a, q, r] - t * f ![b, q, r] := by
    intro s t a b q r
    have h1 := f.map_update_sub ![a, q, r] 0 (s • a) (t • b)
    have h2 := f.map_update_smul ![a, q, r] 0 s a
    have h3 := f.map_update_smul ![a, q, r] 0 t b
    simp only [UU0] at h1 h2 h3
    rw [h1, h2, h3]; rfl
  have L1 : ∀ (s t : ℝ) (a b q r : TangentSpace 𝓘(ℝ, E7) x),
      (f ![q, s • a - t • b, r] : ℝ) = s * f ![q, a, r] - t * f ![q, b, r] := by
    intro s t a b q r
    have h1 := f.map_update_sub ![q, a, r] 1 (s • a) (t • b)
    have h2 := f.map_update_smul ![q, a, r] 1 s a
    have h3 := f.map_update_smul ![q, a, r] 1 t b
    simp only [UU1] at h1 h2 h3
    rw [h1, h2, h3]; rfl
  have L2 : ∀ (s t : ℝ) (a b q r : TangentSpace 𝓘(ℝ, E7) x),
      (f ![q, r, s • a - t • b] : ℝ) = s * f ![q, r, a] - t * f ![q, r, b] := by
    intro s t a b q r
    have h1 := f.map_update_sub ![q, r, a] 2 (s • a) (t • b)
    have h2 := f.map_update_smul ![q, r, a] 2 s a
    have h3 := f.map_update_smul ![q, r, a] 2 t b
    simp only [UU2] at h1 h2 h3
    rw [h1, h2, h3]; rfl
  have a3 : ∀ a b c : TangentSpace 𝓘(ℝ, E7) x, (f ![a, b, c] : ℝ) = f ![c, a, b] := by
    intro a b c
    rw [h2 a b c, h1 c a b]
  rw [L0, L1, L2, h1 (w 0) u (w 2), h1 (w 0) v (w 2), a3 (w 0) (w 1) u, a3 (w 0) (w 1) v, real_inner_comm u v]
  ring


end NearlyParallel
end EinsteinSmallDiameter
