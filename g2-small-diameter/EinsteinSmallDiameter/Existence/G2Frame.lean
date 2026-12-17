import EinsteinSmallDiameter.Existence.Pointwise
import EinsteinSmallDiameter.G2.StandardForm
import EinsteinSmallDiameter.G2.StandardCross
import EinsteinSmallDiameter.G2.HodgeIdentities

/-!
# Frame independence of `Θ`, `g_φ` and `formNorm`

`Pointwise.lean` defines `Theta ω` and `formNorm ω η` through a *chosen* frame `A` with
`ω = A^*φ₀`. This file proves that the choice does not matter, from lemmas
about the stabiliser of `φ₀`:

* `stdPhi_eq_phi0`, `stdPsi_eq_psi0` (lemmas): the forms of `Pointwise.lean` are the G₂ files'
  `G2.phi0`, `G2.psi0`;
* `psi0_apply_eq_cross` (lemma): `ψ₀(u,v,w,x) = ⟪u×v, w×x⟫ - ⟪u,w⟫⟪v,x⟫ + ⟪u,x⟫⟪v,w⟫`
  (so `ψ₀` is built from `φ₀` and the metric; no Hodge star needed);
* `norm_apply_of_pullAlt_phi0` (lemma): an automorphism fixing `φ₀` is an isometry (`G₂ ⊂ O(7)`);
* `cross_apply_of_pullAlt_phi0` (lemma): such an automorphism commutes with `×`;
* `norm_pullAlt_of_isometry` (lemma): precomposing a form with a linear isometry keeps its norm.

Assembly: `pullAlt_psi0_of_pullAlt_phi0`, `frame_spec`, `Theta_eq_pullAlt`,
`norm_frame_apply_eq`, `formNorm_eq`.

Convention: `pullAlt A ω = ω ∘ A` (`(A^*ω)(v₁,…) = ω(Av₁,…)`).
-/

open scoped RealInnerProductSpace

namespace EinsteinSmallDiameter
namespace Existence

open G2 E7

/-- `pullAlt` of a composition: `(A ∘ B)^*ω = B^*(A^*ω)`. -/
theorem pullAlt_comp {k : ℕ} (A B : E7 →L[ℝ] E7) (ω : Alt k) :
    pullAlt (A.comp B) ω = pullAlt B (pullAlt A ω) := by
  ext v; rfl

/-- `pullAlt` by the identity. -/
@[simp] theorem pullAlt_id {k : ℕ} (ω : Alt k) : pullAlt (ContinuousLinearMap.id ℝ E7) ω = ω := by
  ext v; rfl

/-- Value of `pullAlt`. -/
@[simp] theorem pullAlt_apply {k : ℕ} (A : E7 →L[ℝ] E7) (ω : Alt k) (v : Fin k → E7) :
    pullAlt A ω v = ω (fun i => A (v i)) := rfl

/-- `e^a ∧ e^b ∧ e^c` evaluated on a triple, expanded as a `3×3` determinant. -/
theorem elemForm_apply3 (a b c : Fin 7) (v : Fin 3 → E7) :
    elemForm ![a, b, c] v =
      coord a (v 0) * coord b (v 1) * coord c (v 2) - coord a (v 0) * coord c (v 1) * coord b (v 2)
      - coord b (v 0) * coord a (v 1) * coord c (v 2) + coord b (v 0) * coord c (v 1) * coord a (v 2)
      + coord c (v 0) * coord a (v 1) * coord b (v 2) - coord c (v 0) * coord b (v 1) * coord a (v 2) := by
  simp [elemForm, coordTuple, Matrix.det_fin_three, AlternatingMap.compLinearMap_apply]


/-- **Lemma.** The 3-form `stdPhi` of `Pointwise.lean` is the G₂ files' `G2.phi0`.
Proof: `ContinuousAlternatingMap.ext`; evaluate both on `v : Fin 3 → E7` by multilinear
expansion (`G2.multilinear_expand` in `G2/HodgeExpand.lean`, or directly: both are determined by
their values on basis triples, `G2.phi0_e`, and `elemForm` on `![e i, e j, e k]` is a `3×3`
determinant of Kronecker deltas, `Matrix.det_fin_three`); compare the seven monomials with
`G2.phiTerms`. 343 basis triples: do it per first index or by antisymmetry
(only `i < j < k` matter). -/
theorem stdPhi_eq_phi0 : stdPhi = phi0 := by
  ext v
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  rw [hv]
  simp only [stdPhi, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.neg_apply, elemForm_apply3]
  rw [phi0_apply]
  simp only [Fin.sum_univ_seven, phiC]
  simp
  ring

/-- `e^a ∧ e^b ∧ e^c ∧ e^d` on a quadruple, as the `4×4` determinant of coordinates. -/
theorem elemForm_apply4 (a b c d : Fin 7) (v : Fin 4 → E7) :
    elemForm ![a, b, c, d] v =
      Matrix.det !![coord a (v 0), coord b (v 0), coord c (v 0), coord d (v 0);
        coord a (v 1), coord b (v 1), coord c (v 1), coord d (v 1);
        coord a (v 2), coord b (v 2), coord c (v 2), coord d (v 2);
        coord a (v 3), coord b (v 3), coord c (v 3), coord d (v 3)] := by
  simp [elemForm, coordTuple, AlternatingMap.compLinearMap_apply]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Expansion of a `4×4` determinant along the first row. -/
theorem det4 {R : Type*} [CommRing R] (a b c d e f g h i j k l m n o p : R) :
    Matrix.det !![a,b,c,d;e,f,g,h;i,j,k,l;m,n,o,p] =
      a * (f*(k*p - l*o) - g*(j*p - l*n) + h*(j*o - k*n))
      - b * (e*(k*p - l*o) - g*(i*p - l*m) + h*(i*o - k*m))
      + c * (e*(j*p - l*n) - f*(i*p - l*m) + h*(i*n - j*m))
      - d * (e*(j*o - k*n) - f*(i*o - k*m) + g*(i*n - j*m)) := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- Auxiliary: the `4×4` minor with rows `0..3` and columns `a b d e` of the coordinate array `c`. -/
noncomputable def D4 (c : Fin 7 → Fin 4 → ℝ) (a b d e : Fin 7) : ℝ :=
  Matrix.det !![c a 0, c b 0, c d 0, c e 0; c a 1, c b 1, c d 1, c e 1;
    c a 2, c b 2, c d 2, c e 2; c a 3, c b 3, c d 3, c e 3]

/-- The coordinate identity behind `stdPsi_eq_psi0`: the seven `4×4` minors give the sum with coefficients `psiC`. -/
theorem X2key (c : Fin 7 → Fin 4 → ℝ) :
    D4 c 2 3 4 5 - D4 c 1 3 5 6 + D4 c 1 2 4 6 + D4 c 0 4 5 6 + D4 c 0 2 3 6 - D4 c 0 1 2 5 -
      D4 c 0 1 3 4 = ∑ i, ∑ j, ∑ k, ∑ l, (psiC i j k l : ℝ) * c i 0 * c j 1 * c k 2 * c l 3 := by
  simp only [D4, det4, Fin.sum_univ_seven, psiC]
  simp [psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6]
  ring


/-- **Lemma.** `stdPsi = G2.psi0`. Same method as `stdPhi_eq_phi0` with `4×4` determinants
(`Matrix.det_fin_four` is not in Mathlib: expand with `Matrix.det_succ_row_zero`), compared on
increasing quadruples only (35 of them) using antisymmetry. (no
`decide` over the 2401 quadruples). -/
theorem stdPsi_eq_psi0 : stdPsi = psi0 := by
  ext v
  have hv : v = ![v 0, v 1, v 2, v 3] := by ext i; fin_cases i <;> rfl
  rw [hv]
  simp only [stdPsi, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
    elemForm_apply4]
  rw [psi0_apply]
  exact X2key (fun k i => coord k (v i))

/-- **Lemma.** `ψ₀(u,v,w,x) = ⟪u × v, w × x⟫ - ⟪u,w⟫⟪v,x⟫ + ⟪u,x⟫⟪v,w⟫` (the
identity t2 `∑_l φ_{ijl}φ_{abl} = δ_{ia}δ_{jb} - δ_{ib}δ_{ja} + ψ_{ijab}` read invariantly).
Proof: expand in coordinates (`G2.psi0_apply`, `G2.coord_cross`, `E7.inner_eq`), exchange sums,
use the real form of the table identity `G2.t2` (`StandardCoeffIdentities.lean`; cast to `ℝ` with
`exact_mod_cast`), then `Finset.sum_ite_eq`. -/
theorem psi0_apply_eq_cross (u v w x : E7) :
    psi0 ![u, v, w, x] =
      ⟪cross u v, cross w x⟫ - ⟪u, w⟫ * ⟪v, x⟫ + ⟪u, x⟫ * ⟪v, w⟫ := by
  have key : ∀ g : Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ,
      ∑ l, ∑ i, ∑ a, ∑ j, ∑ b, g l i j a b = ∑ i, ∑ j, ∑ a, ∑ b, ∑ l, g l i j a b := by
    intro g
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    calc ∑ l, ∑ a, ∑ j, ∑ b, g l i j a b = ∑ a, ∑ l, ∑ j, ∑ b, g l i j a b := Finset.sum_comm
      _ = ∑ a, ∑ j, ∑ l, ∑ b, g l i j a b :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ = ∑ a, ∑ j, ∑ b, ∑ l, g l i j a b :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun j _ => Finset.sum_comm))
      _ = _ := Finset.sum_comm
  have h1 : ⟪cross u v, cross w x⟫ = ∑ i, ∑ j, ∑ a, ∑ b,
      (∑ l, (phiC i j l : ℝ) * phiC a b l) * (coord i u * coord j v * coord a w * coord b x) := by
    rw [inner_eq]
    simp only [coord_cross, Finset.sum_mul_sum]
    rw [key (fun l i j a b => (phiC i j l : ℝ) * coord i u * coord j v *
      ((phiC a b l : ℝ) * coord a w * coord b x))]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
      Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))))
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    ring
  have h2 : ∀ i j a b : Fin 7, ∑ l, (phiC i j l : ℝ) * phiC a b l =
      (if i = a then 1 else 0) * (if j = b then 1 else 0) -
      (if i = b then 1 else 0) * (if j = a then 1 else 0) + psiC i j a b := by
    intro i j a b
    have h := congrArg (Int.cast : ℤ → ℝ) (phiC_phiC i j a b)
    simp only [dl] at h
    push_cast at h
    rw [← h]
  rw [h1, psi0_apply]
  simp only [h2, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have e1 : ∑ i, ∑ j, ∑ a, ∑ b,
      ((if i = a then (1:ℝ) else 0) * (if j = b then 1 else 0)) *
        (coord i u * coord j v * coord a w * coord b x) = ⟪u, w⟫ * ⟪v, x⟫ := by
    simp [inner_eq, Finset.sum_mul_sum, ite_mul, mul_ite]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  have e2 : ∑ i, ∑ j, ∑ a, ∑ b,
      ((if i = b then (1:ℝ) else 0) * (if j = a then 1 else 0)) *
        (coord i u * coord j v * coord a w * coord b x) = ⟪u, x⟫ * ⟪v, w⟫ := by
    simp [inner_eq, Finset.sum_mul_sum, ite_mul, mul_ite]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  rw [e1, e2]
  ring_nf

/-- Naturality of `(ι_u φ)∧(ι_v φ)∧φ` under pull-back by `f`, as an identity of 7-forms. -/
theorem wedge_natural (φ : E7 [⋀^Fin 3]→L[ℝ] ℝ) (f : E7 →L[ℝ] E7) (u v : E7) :
    (wedge22 ((φ.compContinuousLinearMap f).curryLeft u)
        ((φ.compContinuousLinearMap f).curryLeft v)).wedge (φ.compContinuousLinearMap f) =
      ((wedge22 (φ.curryLeft (f u)) (φ.curryLeft (f v))).wedge φ).compContinuousLinearMap f := by
  simp only [ContinuousAlternatingMap.curryLeft_compContinuousLinearMap, wedge22,
    ContinuousAlternatingMap.wedge_compContinuousLinearMap]

/-- Evaluating a form that equals `F₂ ∘ f` (abstract in the forms, to avoid instance unification on concrete wedges). -/
theorem eval_of_comp {n : ℕ} {F1 F2 : E7 [⋀^Fin n]→L[ℝ] ℝ} {f : E7 →L[ℝ] E7}
    (hF : F1 = F2.compContinuousLinearMap f) (w : Fin n → E7) : F1 w = F2 (f ∘ w) := by
  rw [hF]; rfl

/-- Pointwise version of `wedge_natural`. -/
theorem wedge_natural_apply (φ : E7 [⋀^Fin 3]→L[ℝ] ℝ) (f : E7 →L[ℝ] E7) (u v : E7)
    (w : Fin (4 + 3) → E7) :
    (wedge22 ((φ.compContinuousLinearMap f).curryLeft u)
        ((φ.compContinuousLinearMap f).curryLeft v)).wedge (φ.compContinuousLinearMap f) w =
      ((wedge22 (φ.curryLeft (f u)) (φ.curryLeft (f v))).wedge φ) (f ∘ w) :=
  eval_of_comp (wedge_natural φ f u v) w

/-- Real-number algebra behind `gram_det_abs`. -/
theorem gram_alg (a b d V V' X Y : ℝ) (hV : V ≠ 0) (h1 : X = 6 * a * V) (h2 : X = Y)
    (h3 : Y = 6 * b * V') (h4 : V' = d * V) : a = d * b := by
  subst h4 h2 h1
  have h1 : (6 * V) * (a - d * b) = 0 := by linear_combination h3
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact absurd h2 (mul_ne_zero (by norm_num) hV)
  · linarith

/-- `wedge_natural` for `φ' = f^*φ`. -/
theorem natural_form (φ φ' : E7 [⋀^Fin 3]→L[ℝ] ℝ) (f : E7 →L[ℝ] E7)
    (h : φ.compContinuousLinearMap f = φ') (u v : E7) :
    (wedge22 (φ'.curryLeft u) (φ'.curryLeft v)).wedge φ' =
      ((wedge22 (φ.curryLeft (f u)) (φ.curryLeft (f v))).wedge φ).compContinuousLinearMap f := by
  rw [← h]
  exact wedge_natural φ f u v

/-- The volume form of `o7` scales by `det f` under `f`. -/
theorem vol_comp (f : E7 →L[ℝ] E7) (w : Fin (4 + 3) → E7) :
    o7.volumeForm ((f ∘ w) ∘ Fin.cast (show 7 = 4 + 3 from rfl)) =
      LinearMap.det (f : E7 →ₗ[ℝ] E7) * o7.volumeForm (w ∘ Fin.cast (show 7 = 4 + 3 from rfl)) := by
  rw [vol_o7]
  have := Module.Basis.det_comp eb.toBasis (f : E7 →ₗ[ℝ] E7) (w ∘ Fin.cast (show 7 = 4 + 3 from rfl))
  simp only [neg_apply]
  rw [mul_neg, neg_inj]
  exact this

/-- The volume form of `o7` is nonzero on some 7-tuple (the standard basis). -/
theorem vol_std : ∃ w : Fin (4 + 3) → E7,
    o7.volumeForm (w ∘ Fin.cast (show 7 = 4 + 3 from rfl)) ≠ 0 := by
  refine ⟨![e 0, e 1, e 2, e 3, e 4, e 5, e 6] ∘ Fin.cast (show 4 + 3 = 7 from rfl), ?_⟩
  have : (![e 0, e 1, e 2, e 3, e 4, e 5, e 6] ∘ Fin.cast (show 4 + 3 = 7 from rfl)) ∘
      Fin.cast (show 7 = 4 + 3 from rfl) = ![e 0, e 1, e 2, e 3, e 4, e 5, e 6] := by
    ext i; simp
  rw [this, vol_o7_e]; norm_num

/-- Abstract form of the metric computation: if `f^*φ = φ'` and both `φ`, `φ'` satisfy the
metric identity then `⟪u,v⟫ = det f ⟪fu,fv⟫`. -/
theorem gram_det_abs (φ φ' : E7 [⋀^Fin 3]→L[ℝ] ℝ) (f : E7 →L[ℝ] E7)
    (hM : ∀ (u v : E7) (w : Fin (4 + 3) → E7),
      (wedge22 (φ.curryLeft u) (φ.curryLeft v)).wedge φ w =
        6 * ⟪u, v⟫ * o7.volumeForm (w ∘ Fin.cast (show 7 = 4 + 3 from rfl)))
    (hM' : ∀ (u v : E7) (w : Fin (4 + 3) → E7),
      (wedge22 (φ'.curryLeft u) (φ'.curryLeft v)).wedge φ' w =
        6 * ⟪u, v⟫ * o7.volumeForm (w ∘ Fin.cast (show 7 = 4 + 3 from rfl)))
    (h : φ.compContinuousLinearMap f = φ') (u v : E7) :
    ⟪u, v⟫ = LinearMap.det (f : E7 →ₗ[ℝ] E7) * ⟪f u, f v⟫ := by
  obtain ⟨w, hw⟩ := vol_std
  exact gram_alg _ _ _ _ _ _ _ hw (hM' u v w) (eval_of_comp (natural_form φ φ' f h u v) w)
    (hM (f u) (f v) (f ∘ w)) (vol_comp f w)

/-- The metric identity gives `⟪u,v⟫ = det A ⟪Au,Av⟫` for `A^*φ₀ = φ₀`. -/
theorem gram_det (A : E7 ≃L[ℝ] E7)
    (h : pullAlt (A : E7 →L[ℝ] E7) phi0 = phi0) (u v : E7) :
    ⟪u, v⟫ = LinearMap.det (A : E7 →ₗ[ℝ] E7) * ⟪A u, A v⟫ :=
  gram_det_abs phi0 phi0 (A : E7 →L[ℝ] E7) metric_identity metric_identity h u v

/-- If `⟪u,v⟫ = det A ⟪Au,Av⟫` then `det A = 1` (take determinants of the Gram matrix: `d² = d⁻⁷`). -/
theorem det_eq_one (A : E7 ≃L[ℝ] E7)
    (hg : ∀ u v : E7, ⟪u, v⟫ = LinearMap.det (A : E7 →ₗ[ℝ] E7) * ⟪A u, A v⟫) :
    LinearMap.det (A : E7 →ₗ[ℝ] E7) = 1 := by
  set d := LinearMap.det (A : E7 →ₗ[ℝ] E7) with hd
  have hd0 : d ≠ 0 := by
    intro h0
    have := hg (e 0) (e 0)
    rw [h0, zero_mul, inner_eq] at this
    simp at this
  set N := LinearMap.toMatrix eb.toBasis eb.toBasis (A : E7 →ₗ[ℝ] E7) with hN
  have hdet : N.det = d := LinearMap.det_toMatrix _ _
  have hNij : ∀ i j, N i j = coord i (A (e j)) := by
    intro i j
    simp only [hN, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis]
    rw [eb_apply j, eb.repr_apply_apply, eb_apply, inner_e_left]
    rfl
  have hG : N.transpose * N = d⁻¹ • (1 : Matrix (Fin 7) (Fin 7) ℝ) := by
    ext j k
    have := hg (e j) (e k)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hNij, Matrix.smul_apply, Matrix.one_apply]
    rw [← inner_eq]
    have h0 : ⟪e j, e k⟫ = if j = k then (1 : ℝ) else 0 := by
      simp only [inner_eq, coord_e]
      simp [eq_comm]
    calc ⟪A (e j), A (e k)⟫ = d⁻¹ * (d * ⟪A (e j), A (e k)⟫) := by field_simp
      _ = d⁻¹ * ⟪e j, e k⟫ := by rw [← this]
      _ = _ := by rw [h0, smul_eq_mul]
  have h2 := congrArg Matrix.det hG
  rw [Matrix.det_mul, Matrix.det_transpose, hdet, Matrix.det_smul] at h2
  simp at h2
  have h9 : d ^ 9 = 1 := by
    field_simp at h2
    nlinarith [h2]
  exact (Odd.strictMono_pow (R := ℝ) (by decide : Odd 9)).injective (by simpa using h9)


/-- **Lemma (`G₂ ⊂ O(7)`).** A linear automorphism `A` of `ℝ⁷` with `A^*φ₀ = φ₀` is an isometry.
Proof plan: the symmetric bilinear 7-form-valued map
`B_φ(u,v) = (ι_uφ ∧ ι_vφ ∧ φ)(e₀,…,e₆)` (Tau Ceti `ContinuousAlternatingMap.wedge`,
`ContinuousAlternatingMap.curryLeft` for `ι`) satisfies `B_{φ₀}(u,v) = -6⟪u,v⟫` (coordinates;
the identity `(ι_uφ)∧(ι_vφ)∧φ = 6 g(u,v) vol`, `vol = -e⁰¹²³⁴⁵⁶`) and
`B_{A^*φ}(u,v) = det A · B_φ(Au,Av)` (naturality of wedge and `ι`; the top form transforms by
`det`). Hence `det A ⟪Au,Av⟫ = ⟪u,v⟫`, so `AᵀA = (det A)⁻¹ 1`, taking determinants
`(det A)² = (det A)⁻⁷`, `det A = 1` (real, `x⁹ = 1`), and `AᵀA = 1`.
Alternative without wedges: `B_φ` can be written as an explicit cubic polynomial in the
coefficients of `φ` (a sum over `S₇`), but that is larger. -/
theorem norm_apply_of_pullAlt_phi0 (A : E7 ≃L[ℝ] E7)
    (h : pullAlt (A : E7 →L[ℝ] E7) phi0 = phi0) (v : E7) : ‖A v‖ = ‖v‖ := by
  have hg := gram_det A h v v
  rw [det_eq_one A (gram_det A h), one_mul] at hg
  have h2 : ‖A v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]; exact hg.symm
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

/-- **Lemma.** An automorphism fixing `φ₀` commutes with the cross product:
`A u × A v = A (u × v)`. Proof: `G2.cross_unique`: for every `w`,
`⟪A(u×v), w⟫ = ⟪u×v, A⁻¹w⟫` (`A` is an isometry by `norm_apply_of_pullAlt_phi0`, so it preserves
inner products: polarisation, `inner_map_map` for `LinearIsometryEquiv` after building
`A` as one) `= φ₀(u, v, A⁻¹w) = φ₀(Au, Av, w)` (from `h` applied to `![u, v, A⁻¹ w]`,
`G2.inner_cross`). -/
theorem cross_apply_of_pullAlt_phi0 (A : E7 ≃L[ℝ] E7)
    (h : pullAlt (A : E7 →L[ℝ] E7) phi0 = phi0) (u v : E7) :
    cross (A u) (A v) = A (cross u v) := by
  have hinner : ∀ u v : E7, ⟪A u, A v⟫ = ⟪u, v⟫ := by
    intro u v
    have hn := norm_apply_of_pullAlt_phi0 A h
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two u v,
      ← map_add, hn, hn, hn]
  symm
  apply cross_unique
  intro w
  obtain ⟨w', rfl⟩ := A.surjective w
  rw [hinner, inner_cross]
  have := congrArg (fun ω : Alt 3 => ω ![u, v, w']) h
  simp only [pullAlt_apply] at this
  rw [← this]
  congr 1
  ext i; fin_cases i <;> rfl

/-- **Lemma.** Precomposition with a linear isometry equivalence does not change the operator norm
of a continuous alternating form: if `‖A v‖ = ‖v‖` for all `v` and `A` is invertible then
`‖ω ∘ A‖ = ‖ω‖`. Proof: `ContinuousMultilinearMap.opNorm_le_bound` in both directions (with
`A` and `A⁻¹`, both norm-preserving); `∏ ‖A vᵢ‖ = ∏ ‖vᵢ‖`. -/
theorem norm_pullAlt_of_isometry {k : ℕ} (A : E7 ≃L[ℝ] E7) (hA : ∀ v, ‖A v‖ = ‖v‖)
    (ω : Alt k) : ‖pullAlt (A : E7 →L[ℝ] E7) ω‖ = ‖ω‖ := by
  have h1 : ‖(A : E7 →L[ℝ] E7)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by simp [hA])
  have hS : ∀ v, ‖A.symm v‖ = ‖v‖ := fun v => by
    have := hA (A.symm v); rw [ContinuousLinearEquiv.apply_symm_apply] at this; exact this.symm
  have h2 : ‖((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by simp [hS])
  apply le_antisymm
  · have := ContinuousAlternatingMap.norm_compContinuousLinearMap_le ω (A : E7 →L[ℝ] E7)
    calc _ ≤ _ := this
      _ ≤ ‖ω‖ * 1 := by
        gcongr
        exact pow_le_one₀ (norm_nonneg _) h1 |>.trans (by simp)
      _ = _ := mul_one _
  · have h3 : ω = pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (pullAlt (A : E7 →L[ℝ] E7) ω) := by
      ext v; simp [pullAlt]
    conv_lhs => rw [h3]
    have := ContinuousAlternatingMap.norm_compContinuousLinearMap_le (pullAlt (A : E7 →L[ℝ] E7) ω) ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
    calc _ ≤ _ := this
      _ ≤ ‖pullAlt (A : E7 →L[ℝ] E7) ω‖ * 1 := by
        gcongr
        exact pow_le_one₀ (norm_nonneg _) h2 |>.trans (by simp)
      _ = _ := mul_one _


/-- An automorphism fixing `φ₀` also fixes `ψ₀` (assembly from `psi0_apply_eq_cross`,
`norm_apply_of_pullAlt_phi0`, `cross_apply_of_pullAlt_phi0`). -/
theorem pullAlt_psi0_of_pullAlt_phi0 (A : E7 ≃L[ℝ] E7)
    (h : pullAlt (A : E7 →L[ℝ] E7) phi0 = phi0) : pullAlt (A : E7 →L[ℝ] E7) psi0 = psi0 := by
  have hinner : ∀ u v : E7, ⟪A u, A v⟫ = ⟪u, v⟫ := by
    intro u v
    have hn := norm_apply_of_pullAlt_phi0 A h
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two u v,
      ← map_add, hn, hn, hn]
  ext v
  have hv : v = ![v 0, v 1, v 2, v 3] := by
    ext i; fin_cases i <;> rfl
  simp only [pullAlt_apply]
  have h1 : (fun i => (A : E7 →L[ℝ] E7) (v i)) = ![A (v 0), A (v 1), A (v 2), A (v 3)] := by
    ext i; fin_cases i <;> rfl
  rw [h1]
  conv_rhs => rw [hv]
  rw [psi0_apply_eq_cross, psi0_apply_eq_cross, cross_apply_of_pullAlt_phi0 A h,
    cross_apply_of_pullAlt_phi0 A h]
  simp only [hinner]

/-- The chosen frame of a positive form pulls `φ₀` back to it. -/
theorem frame_spec {ω : Alt 3} (hω : IsPositive ω) :
    ω = pullAlt ((frame ω : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) stdPhi := by
  simp only [frame, hω, ↓reduceDIte]
  exact hω.choose_spec

/-- If `A^*φ₀ = B^*φ₀` then `C = B A⁻¹` fixes `φ₀`. -/
theorem pullAlt_phi0_trans_symm {A B : E7 ≃L[ℝ] E7}
    (h : pullAlt (A : E7 →L[ℝ] E7) phi0 = pullAlt (B : E7 →L[ℝ] E7) phi0) :
    pullAlt ((A.symm.trans B : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) phi0 = phi0 := by
  ext v
  have := congrArg (fun ω : Alt 3 => ω (fun i => A.symm (v i))) h
  simp only [pullAlt_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at this
  simp only [pullAlt_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply]
  exact this.symm

/-- **`Θ` does not depend on the frame**: if `ω = A^*φ₀` then `Θ(ω) = A^*ψ₀`. -/
theorem Theta_eq_pullAlt (A : E7 ≃L[ℝ] E7) :
    Theta (pullAlt (A : E7 →L[ℝ] E7) stdPhi) = pullAlt (A : E7 →L[ℝ] E7) stdPsi := by
  set ω := pullAlt (A : E7 →L[ℝ] E7) stdPhi with hω
  have hpos : IsPositive ω := ⟨A, rfl⟩
  set B := frame ω
  have hB : ω = pullAlt (B : E7 →L[ℝ] E7) stdPhi := frame_spec hpos
  rw [stdPhi_eq_phi0] at hω hB
  have hC := pullAlt_phi0_trans_symm (hω.symm.trans hB)
  have hψ := pullAlt_psi0_of_pullAlt_phi0 _ hC
  unfold Theta
  rw [stdPsi_eq_psi0]
  -- `B = (A⁻¹ B) ∘ A`, so `B^*ψ₀ = A^*((A⁻¹B)^*ψ₀) = A^*ψ₀`
  have hBA : ((B : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) =
      ((A.symm.trans B : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7).comp (A : E7 →L[ℝ] E7) := by
    ext v; simp
  rw [hBA, pullAlt_comp, hψ]

/-- **The metric `g_ω(u,u) = ‖Au‖²` does not depend on the frame**: if `ω = A^*φ₀` then
`‖frame ω u‖ = ‖A u‖`. -/
theorem norm_frame_apply_eq (A : E7 ≃L[ℝ] E7) (u : E7) :
    ‖frame (pullAlt (A : E7 →L[ℝ] E7) stdPhi) u‖ = ‖A u‖ := by
  set ω := pullAlt (A : E7 →L[ℝ] E7) stdPhi with hω
  have hB : ω = pullAlt ((frame ω : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) stdPhi := frame_spec ⟨A, rfl⟩
  rw [stdPhi_eq_phi0] at hω hB
  have hC := pullAlt_phi0_trans_symm (hω.symm.trans hB)
  have := norm_apply_of_pullAlt_phi0 _ hC (A u)
  simpa using this

/-- **`formNorm` does not depend on the frame**: if `ω = A^*φ₀` then
`formNorm ω η = ‖(A⁻¹)^*η‖`. -/
theorem formNorm_eq {k : ℕ} (A : E7 ≃L[ℝ] E7) (η : Alt k) :
    formNorm (pullAlt (A : E7 →L[ℝ] E7) stdPhi) η =
      ‖pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η‖ := by
  set ω := pullAlt (A : E7 →L[ℝ] E7) stdPhi with hω
  set B := frame ω
  have hB : ω = pullAlt (B : E7 →L[ℝ] E7) stdPhi := frame_spec ⟨A, rfl⟩
  rw [stdPhi_eq_phi0] at hω hB
  have hC := pullAlt_phi0_trans_symm (hω.symm.trans hB)
  have hiso := norm_apply_of_pullAlt_phi0 _ hC
  -- `B⁻¹ = A⁻¹ ∘ C⁻¹` with `C = A⁻¹ B` an isometry, so `η ∘ B⁻¹ = (η ∘ A⁻¹) ∘ C⁻¹`.
  set C := A.symm.trans B
  have hCsymm : ∀ v, ‖C.symm v‖ = ‖v‖ := by
    intro v
    have := hiso (C.symm v)
    rw [ContinuousLinearEquiv.apply_symm_apply] at this
    exact this.symm
  have hBsymm : ((B.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) =
      ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7).comp ((C.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) := by
    ext v
    simp [C]
  unfold formNorm
  rw [hBsymm, pullAlt_comp, norm_pullAlt_of_isometry _ hCsymm]

end Existence
end EinsteinSmallDiameter
