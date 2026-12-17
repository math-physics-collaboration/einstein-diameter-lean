import EinsteinSmallDiameter.Construction.AHRicciFlatAux1
import EinsteinSmallDiameter.Construction.AtiyahHitchin
import EinsteinSmallDiameter.Existence.CoreRicciFlatAux2
import EinsteinSmallDiameter.Existence.CoreRicciFlatAux3
import EinsteinSmallDiameter.Existence.CoreRicciFlatAux
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann


/-!
# Hitchin's lemma, assembly

Pointwise quaternion algebra of the hyperkähler triple of an `AtiyahHitchinData`, the differentiated quaternion
relations in a geodesic frame, `∇W = 0` (`W_parallel`), `R(u,v)·W = 0` (`curv_W`) and
Ricci-flatness (`ricciTensor_eq_zero`, `ricciFlat`).
-/

set_option linter.unusedSimpArgs false

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle

namespace EinsteinSmallDiameter
namespace Construction
namespace AHRicciFlat
open Existence AHRicciFlatAux1 ContinuousAlternatingMap

/-- Pointwise quaternionic relations for the endomorphisms `I_i` of the hyperkähler triple of `Y`
at every point (extracted from the proof of `phiN_positive`): skewness, `I₀² = I₁² = -1`,
`I₁I₀ = -I₀I₁`, and `I₀I₁ = -I₂`. -/
theorem quat_facts (AH : AtiyahHitchinData) (y : AH.Y) :
    (∀ i (u v : TangentSpace 𝓘(ℝ, E4) y), ⟪AH.I i y u, v⟫_ℝ = -⟪AH.I i y v, u⟫_ℝ) ∧
    (∀ v, AH.I 0 y (AH.I 0 y v) = -v) ∧ (∀ v, AH.I 1 y (AH.I 1 y v) = -v) ∧
    (∀ v, AH.I 1 y (AH.I 0 y v) = -AH.I 0 y (AH.I 1 y v)) ∧
    (∀ v, AH.I 0 y (AH.I 1 y v) = -AH.I 2 y v) := by
  classical
  let J : Fin 3 → (TangentSpace 𝓘(ℝ, E4) y →L[ℝ] TangentSpace 𝓘(ℝ, E4) y) := fun i => AH.I i y
  have hW : ∀ i (u v : TangentSpace 𝓘(ℝ, E4) y), (AH.W i).val y ![u, v] = ⟪J i u, v⟫_ℝ :=
    fun i u v => AH.W_eq_inner i y u v
  have hs : ∀ i (u v : TangentSpace 𝓘(ℝ, E4) y), ⟪J i u, v⟫_ℝ = -⟪J i v, u⟫_ℝ := by
    intro i u v; rw [← hW, ← hW]; exact alt2_swap _ v u
  have hq : ∀ v, J 0 (J 1 v) = -J 2 v := fun v => by
    have := congrArg (fun L => L v) (AH.I_quat y); simpa [J] using this
  have ha := anticomm_of_quat (hs 0) (hs 1) (hs 2) hq
  have h4 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E4) y) = 4 := by
    show Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4; simp
  let b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E4) y) :=
    (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E4) y)).reindex (finCongr h4)
  set s := TauCeti.riemannianVolumeForm AH.orientation y b with hsdef
  have hs1 : s = 1 ∨ s = -1 := by
    have := TauCeti.abs_riemannianVolumeForm_apply_orthonormal AH.orientation y b
    exact abs_eq zero_le_one |>.1 this
  have hwed : ∀ i j, (AH.W i).val y ![b 0, b 1] * (AH.W j).val y ![b 2, b 3] +
      (AH.W i).val y ![b 2, b 3] * (AH.W j).val y ![b 0, b 1] -
      (AH.W i).val y ![b 0, b 2] * (AH.W j).val y ![b 1, b 3] -
      (AH.W i).val y ![b 1, b 3] * (AH.W j).val y ![b 0, b 2] +
      (AH.W i).val y ![b 0, b 3] * (AH.W j).val y ![b 1, b 2] +
      (AH.W i).val y ![b 1, b 2] * (AH.W j).val y ![b 0, b 3] =
        (if i = j then (2 : ℝ) else 0) * s := by
    intro i j
    have e := TauCeti.SmoothForm.wedge_apply (AH.W i) (AH.W j) y (fun k : Fin (2 + 2) => b k)
    rw [AH.W_wedge i j y] at e
    have c1 : ∀ σ : Equiv.Perm (Fin (2 + 2)),
        (fun k : Fin 2 => b (σ (Fin.castAdd 2 k))) = ![b (σ 0), b (σ 1)] := by
      intro σ; funext k; fin_cases k <;> rfl
    have c2 : ∀ σ : Equiv.Perm (Fin (2 + 2)),
        (fun k : Fin 2 => b (σ (Fin.natAdd 2 k))) = ![b (σ 2), b (σ 3)] := by
      intro σ; funext k; fin_cases k <;> rfl
    simp only [c1, c2, Units.smul_def] at e
    rw [wedge22_sum ((AH.W i).val y) ((AH.W j).val y) (fun k => b k)] at e
    have hsv : TauCeti.riemannianVolumeForm AH.orientation y (fun k => b k) = s := rfl
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, Nat.factorial, hsv] at e
    norm_num at e
    split_ifs at e ⊢ <;> linarith
  have hm : ∀ i x z, matOf (J i) b x z = (AH.W i).val y ![b x, b z] :=
    fun i x z => (hW i _ _).symm
  have w00 := hwed 0 0; have w11 := hwed 1 1; have w01 := hwed 0 1
  simp only [if_true, show ((0 : Fin 3) = 1) = False by decide, if_false] at w00 w11 w01
  obtain ⟨h0, h1⟩ := sq_eq_neg_one b (hs 0) (hs 1) ha hs1
    (by simp only [hm]; linarith) (by simp only [hm]; linarith) (by simp only [hm]; linarith)
  exact ⟨hs, h0, h1, ha, hq⟩


/-- **Adapted frame.** At every point there is an orthonormal basis `F` of the tangent space in which
`W_i(F a, F b) = Jstd i a b` (the matrices of `CoreRicciFlatAux.Jstd`). -/
theorem adapted_frame (AH : AtiyahHitchinData) (x : AH.Y) :
    ∃ F : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E4) x),
      ∀ i a b, (AH.W i).val x ![F a, F b] = CoreRicciFlatAux.Jstd i a b := by
  classical
  obtain ⟨hs, h0, h1, ha, hq⟩ := quat_facts AH x
  let J : Fin 3 → (TangentSpace 𝓘(ℝ, E4) x →L[ℝ] TangentSpace 𝓘(ℝ, E4) x) := fun i => AH.I i x
  have h4 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E4) x) = 4 := by
    show Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4; simp
  let b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E4) x) :=
    (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E4) x)).reindex (finCongr h4)
  have hb0 : ‖b 0‖ = 1 := b.orthonormal.1 0
  have hon := frame_table (J0 := J 0) (J1 := J 1) (J2 := J 2) (hs 0) (hs 1) (hs 2) hq h0 h1 ha
    (b 0) hb0
  let F : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E4) x) :=
    (basisOfOrthonormalOfCardEqFinrank hon (by simp [h4])).toOrthonormalBasis
      (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hon)
  have hF : ⇑F = ![b 0, J 0 (b 0), J 1 (b 0), J 2 (b 0)] := by
    simp only [F, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  have E := fun u z => inner_J_expand (J0 := J 0) (J1 := J 1) (J2 := J 2) hq h0 h1 ha (b 0) F hF u z
  have hW : ∀ i (u v : TangentSpace 𝓘(ℝ, E4) x), (AH.W i).val x ![u, v] = ⟪J i u, v⟫_ℝ :=
    fun i u v => AH.W_eq_inner i x u v
  refine ⟨F, fun i a c => ?_⟩
  have hd : ∀ p q : Fin 4, ⟪F p, F q⟫_ℝ = if p = q then 1 else 0 := fun p q => F.inner_eq_ite p q
  rw [hW]
  fin_cases i
  · show ⟪(J 0) (F a), F c⟫_ℝ = CoreRicciFlatAux.Jstd 0 a c
    rw [(E (F a) (F c)).1]
    fin_cases a <;> fin_cases c <;> simp [hd, CoreRicciFlatAux.Jstd]
  · show ⟪(J 1) (F a), F c⟫_ℝ = CoreRicciFlatAux.Jstd 1 a c
    rw [(E (F a) (F c)).2.1]
    fin_cases a <;> fin_cases c <;> simp [hd, CoreRicciFlatAux.Jstd]
  · show ⟪(J 2) (F a), F c⟫_ℝ = CoreRicciFlatAux.Jstd 2 a c
    rw [(E (F a) (F c)).2.2]
    fin_cases a <;> fin_cases c <;> simp [hd, CoreRicciFlatAux.Jstd]


/-- `dW_i = 0` in terms of `∇`: the cyclic sum of `(∇_u W_i)(v,w)` vanishes. -/
theorem cyc (AH : AtiyahHitchinData) (i : Fin 3) (x : AH.Y) (u v w : TangentSpace 𝓘(ℝ, E4) x) :
    Form4.covForm (AH.W i).val x u ![v, w] - Form4.covForm (AH.W i).val x v ![u, w] +
      Form4.covForm (AH.W i).val x w ![u, v] = 0 := by
  have hc : TauCeti.mextDeriv (AH.W i).val = 0 := by
    have := congrArg (fun β => β.val) (AH.W_closed i)
    exact this
  have h := Form4.mextDeriv_eq_alt_covForm (n := 1) (AH.W i) x ![u, v, w]
  rw [hc] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h
  have r0 : Fin.removeNth (0 : Fin 3) ![u, v, w] = ![v, w] := by
    funext j; fin_cases j <;> rfl
  have r1 : Fin.removeNth (Fin.succ (0 : Fin 2)) ![u, v, w] = ![u, w] := by
    funext j; fin_cases j <;> rfl
  have r2 : Fin.removeNth (Fin.succ (Fin.succ (0 : Fin 1))) ![u, v, w] = ![u, v] := by
    funext j; fin_cases j <;> rfl
  have z : (0 : TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ 3) x ![u, v, w] = 0 := rfl
  rw [z, r0, r1, r2] at h
  simp at h
  linarith


/-- The multiplication table of the `I_i` at every point: `I_j (I_i v) = -δ_ij v + ∑ₖ Cst i j k I_k v`. -/
theorem quat_table (AH : AtiyahHitchinData) (q : AH.Y) (i j : Fin 3) (v : TangentSpace 𝓘(ℝ, E4) q) :
    AH.I j q (AH.I i q v) =
      (if i = j then -v else 0) + ∑ k, CoreRicciFlatAux.Cst i j k • AH.I k q v := by
  obtain ⟨hs, h0, h1, ha, hq⟩ := quat_facts AH q
  have e2 : ∀ w, AH.I 2 q w = -AH.I 0 q (AH.I 1 q w) := fun w => by rw [hq]; simp
  have h2 : ∀ w, AH.I 2 q (AH.I 2 q w) = -w := fun w => by
    rw [e2 (AH.I 2 q w), e2 w]; simp only [map_neg, ha, h1, h0, neg_neg]
  have t02 : AH.I 2 q (AH.I 0 q v) = -AH.I 1 q v := by
    rw [e2]; simp only [map_neg, ha, h0, neg_neg]
  have t20 : AH.I 0 q (AH.I 2 q v) = AH.I 1 q v := by
    rw [e2]; simp only [map_neg, h0, neg_neg]
  have t12 : AH.I 2 q (AH.I 1 q v) = AH.I 0 q v := by
    rw [e2]; simp only [map_neg, h1, neg_neg]
  have t21 : AH.I 1 q (AH.I 2 q v) = -AH.I 0 q v := by
    rw [e2]; simp only [map_neg, ha, h1, neg_neg]
  have t01 : AH.I 1 q (AH.I 0 q v) = AH.I 2 q v := by rw [ha, hq]; simp
  fin_cases i <;> fin_cases j <;>
    simp [CoreRicciFlatAux.Cst, Fin.sum_univ_three, h0, h1, h2, t02, t20, t12, t21, t01, hq]


/-- The quaternionic identity `∑_c W_i(b_u,b_c) W_j(b_c,b_v) = -δ_ij δ_uv + ∑_k C_ijk W_k(b_u,b_v)`
in any orthonormal basis `b` at any point. -/
theorem frame_sum (AH : AtiyahHitchinData) (q : AH.Y) (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E4) q))
    (i j : Fin 3) (u v : Fin 4) :
    ∑ c, (AH.W i).val q ![b u, b c] * (AH.W j).val q ![b c, b v] =
      (if i = j then -(if u = v then (1 : ℝ) else 0) else 0) +
        ∑ k, CoreRicciFlatAux.Cst i j k * (AH.W k).val q ![b u, b v] := by
  have hW := fun i u v => AH.W_eq_inner i q u v
  simp only [hW]
  have h1 : ∑ c, ⟪AH.I i q (b u), b c⟫_ℝ * ⟪AH.I j q (b c), b v⟫_ℝ =
      ⟪AH.I j q (AH.I i q (b u)), b v⟫_ℝ := by
    conv_rhs => rw [← b.sum_repr' (AH.I i q (b u))]
    simp only [_root_.map_sum, map_smul, _root_.sum_inner, inner_smul_left, RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [real_inner_comm (b c)]
  rw [h1, quat_table]
  by_cases hij : i = j
  · simp only [hij, if_true, inner_add_left, inner_neg_left, _root_.sum_inner, inner_smul_left,
      RCLike.conj_to_real, b.inner_eq_ite]
  · simp only [hij, if_false, inner_add_left, _root_.sum_inner, inner_smul_left,
      RCLike.conj_to_real, inner_zero_left, zero_add]


/-- `∇_v α` is antisymmetric in its two form arguments. -/
theorem covForm_swap (AH : AtiyahHitchinData) (α : TauCeti.SmoothForm 𝓘(ℝ, E4) AH.Y ℝ 2) (x : AH.Y)
    (v p q : TangentSpace 𝓘(ℝ, E4) x) :
    Form4.covForm α.val x v ![p, q] = -Form4.covForm α.val x v ![q, p] := by
  have h := (Form4.covFormAlt α x v).toAlternatingMap.map_swap ![p, q] (i := 0) (j := 1) (by decide)
  have e : (![p, q] ∘ Equiv.swap (0 : Fin 2) 1) = ![q, p] := by
    funext i; fin_cases i <;> rfl
  rw [e] at h
  have h' : Form4.covForm α.val x v ![q, p] = -Form4.covForm α.val x v ![p, q] := h
  linarith

theorem vecfun2 (AH : AtiyahHitchinData) (p q : Π y : AH.Y, TangentSpace 𝓘(ℝ, E4) y) (y : AH.Y) :
    (fun k : Fin 2 => ![p, q] k y) = ![p y, q y] := by
  funext k; fin_cases k <;> rfl

theorem parAt2 (AH : AtiyahHitchinData) {x : AH.Y} {p q : Π y : AH.Y, TangentSpace 𝓘(ℝ, E4) y}
    (hp : Form4.IsParAt x p) (hq : Form4.IsParAt x q) : ∀ k, Form4.IsParAt x (![p, q] k) := by
  intro k; fin_cases k
  · exact hp
  · exact hq

theorem mdiffW (AH : AtiyahHitchinData) (α : TauCeti.SmoothForm 𝓘(ℝ, E4) AH.Y ℝ 2) {x : AH.Y}
    {p q : Π y : AH.Y, TangentSpace 𝓘(ℝ, E4) y}
    (hp : Form4.IsParAt x p) (hq : Form4.IsParAt x q) :
    MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ) (fun y => α.val y ![p y, q y]) x := by
  have := Form4.mdiff_apply_parAt α (parAt2 AH hp hq)
  simpa only [vecfun2] using this

theorem dfW (AH : AtiyahHitchinData) (α : TauCeti.SmoothForm 𝓘(ℝ, E4) AH.Y ℝ 2) {x : AH.Y}
    {p q : Π y : AH.Y, TangentSpace 𝓘(ℝ, E4) y}
    (hp : Form4.IsParAt x p) (hq : Form4.IsParAt x q) (v : TangentSpace 𝓘(ℝ, E4) x) :
    mvfderiv 𝓘(ℝ, E4) (fun y => α.val y ![p y, q y]) x v =
      Form4.covForm α.val x v ![p x, q x] := by
  have := Form4.mvfderiv_apply_parAt α (parAt2 AH hp hq) v
  simpa only [vecfun2] using this

theorem dprodW (AH : AtiyahHitchinData) (α β : TauCeti.SmoothForm 𝓘(ℝ, E4) AH.Y ℝ 2) {x : AH.Y}
    {p q r s : Π y : AH.Y, TangentSpace 𝓘(ℝ, E4) y}
    (hp : Form4.IsParAt x p) (hq : Form4.IsParAt x q) (hr : Form4.IsParAt x r)
    (hs : Form4.IsParAt x s) (v : TangentSpace 𝓘(ℝ, E4) x) :
    mvfderiv 𝓘(ℝ, E4) (fun y => α.val y ![p y, q y] * β.val y ![r y, s y]) x v =
      α.val x ![p x, q x] * Form4.covForm β.val x v ![r x, s x] +
        β.val x ![r x, s x] * Form4.covForm α.val x v ![p x, q x] := by
  have := Form4.mvfderiv_mul_apply_parAt α β (parAt2 AH hp hq) (parAt2 AH hr hs) v
  simpa only [vecfun2] using this


/-- **Differentiated quaternion relations** along a frame `e` that is orthonormal near `x`, parallel
at `x`, equal to `F` at `x`, with `W_i(F a, F b) = Jstd i a b`: the hypothesis `h2` of
`CoreRicciFlatAux.torsion_zero` for `T i w u c = (∇_{F w} W_i)(F u, F c)`. -/
theorem h2_core (AH : AtiyahHitchinData) (x : AH.Y) (F : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E4) x))
    (hF : ∀ i a b, (AH.W i).val x ![F a, F b] = CoreRicciFlatAux.Jstd i a b)
    (e : Fin 4 → Π y : AH.Y, TangentSpace 𝓘(ℝ, E4) y)
    (hev : ∀ᶠ q in nhds x, ∃ b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E4) q),
      ∀ a, b a = e a q)
    (hpar : ∀ a, Form4.IsParAt x (e a)) (hx : ∀ a, e a x = F a)
    (i j : Fin 3) (w u v : Fin 4) :
    ∑ c, (Form4.covForm (AH.W i).val x (F w) ![F u, F c] * CoreRicciFlatAux.Jstd j c v +
        CoreRicciFlatAux.Jstd i u c * Form4.covForm (AH.W j).val x (F w) ![F c, F v]) =
      ∑ k, CoreRicciFlatAux.Cst i j k * Form4.covForm (AH.W k).val x (F w) ![F u, F v] := by
  classical
  set K : ℝ := (if i = j then -(if u = v then (1 : ℝ) else 0) else 0) with hK
  let fW : Fin 3 → Fin 4 → Fin 4 → AH.Y → ℝ := fun k a c y => (AH.W k).val y ![e a y, e c y]
  have hmd : ∀ k a c, MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ) (fW k a c) x :=
    fun k a c => mdiffW AH (AH.W k) (hpar a) (hpar c)
  have hev2 : (fun y => ∑ c, fW i u c y * fW j c v y +
      ∑ k, (-CoreRicciFlatAux.Cst i j k) * fW k u v y) =ᶠ[nhds x] fun _ => K := by
    filter_upwards [hev] with q ⟨b, hb⟩
    have := frame_sum AH q b i j u v
    simp only [fW, ← hb]
    rw [this, hK]
    simp only [neg_mul, Finset.sum_neg_distrib]
    ring
  have hz : mvfderiv 𝓘(ℝ, E4) (fun y => ∑ c, fW i u c y * fW j c v y +
      ∑ k, (-CoreRicciFlatAux.Cst i j k) * fW k u v y) x =
      mvfderiv 𝓘(ℝ, E4) (fun _ : AH.Y => K) x := Filter.EventuallyEq.mvfderiv_eq hev2
  rw [mvfderiv_const] at hz
  have hz' := congrArg (fun L => L (F w)) hz
  simp only [ContinuousLinearMap.zero_apply] at hz'
  have hs1 : MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ) (fun y => ∑ c, fW i u c y * fW j c v y) x := by
    have := MDifferentiableAt.sum (I := 𝓘(ℝ, E4)) (t := Finset.univ)
      (f := fun c => fun y => fW i u c y * fW j c v y) (z := x)
      (fun c _ => (hmd i u c).mul (hmd j c v))
    rwa [Finset.sum_fn] at this
  have hs2 : MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ) (fun y => ∑ k, (-CoreRicciFlatAux.Cst i j k) * fW k u v y) x := by
    have := MDifferentiableAt.sum (I := 𝓘(ℝ, E4)) (t := Finset.univ)
      (f := fun k => fun y => (-CoreRicciFlatAux.Cst i j k) * fW k u v y) (z := x)
      (fun k _ => (mdifferentiableAt_const).mul (hmd k u v))
    rwa [Finset.sum_fn] at this
  rw [mvfderiv_fun_add hs1 hs2] at hz'
  have hd1 : mvfderiv 𝓘(ℝ, E4) (fun y => ∑ c, fW i u c y * fW j c v y) x (F w) =
      ∑ c, (fW i u c x * Form4.covForm (AH.W j).val x (F w) ![F c, F v] +
        fW j c v x * Form4.covForm (AH.W i).val x (F w) ![F u, F c]) := by
    rw [TauCeti.mvfderiv_fun_sum (I := 𝓘(ℝ, E4)) (u := Finset.univ)
      (f := fun c => fun y => fW i u c y * fW j c v y) (x := x)
      (fun c _ => (hmd i u c).mul (hmd j c v))]
    simp only [_root_.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    have := dprodW AH (AH.W i) (AH.W j) (hpar u) (hpar c) (hpar c) (hpar v) (F w)
    simp only [hx] at this
    simp only [fW, hx]
    exact this
  have hd2 : mvfderiv 𝓘(ℝ, E4) (fun y => ∑ k, (-CoreRicciFlatAux.Cst i j k) * fW k u v y) x (F w) =
      ∑ k, (-CoreRicciFlatAux.Cst i j k) * Form4.covForm (AH.W k).val x (F w) ![F u, F v] := by
    rw [TauCeti.mvfderiv_fun_sum (I := 𝓘(ℝ, E4)) (u := Finset.univ)
      (f := fun k => fun y => (-CoreRicciFlatAux.Cst i j k) * fW k u v y) (x := x)
      (fun k _ => mdifferentiableAt_const.mul (hmd k u v))]
    simp only [_root_.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 := TauCeti.mvfderiv_const_smul (hmd k u v) (-CoreRicciFlatAux.Cst i j k)
    have h2 : (fun y => (-CoreRicciFlatAux.Cst i j k) * fW k u v y) =
        fun y => (-CoreRicciFlatAux.Cst i j k) • fW k u v y := rfl
    rw [h2, h1]
    have := dfW AH (AH.W k) (hpar u) (hpar v) (F w)
    simp only [hx] at this
    simp [fW, this]
  simp only [_root_.add_apply] at hz'
  rw [hd1, hd2] at hz'
  have e1 : ∀ c, fW i u c x = CoreRicciFlatAux.Jstd i u c := fun c => by
    simp only [fW, hx]; exact hF i u c
  have e2 : ∀ c, fW j c v x = CoreRicciFlatAux.Jstd j c v := fun c => by
    simp only [fW, hx]; exact hF j c v
  simp only [e1, e2, Finset.sum_neg_distrib, neg_mul, Finset.sum_add_distrib] at hz'
  rw [Finset.sum_add_distrib]
  have hc : ∑ c, Form4.covForm (AH.W i).val x (F w) ![F u, F c] * CoreRicciFlatAux.Jstd j c v =
      ∑ c, CoreRicciFlatAux.Jstd j c v * Form4.covForm (AH.W i).val x (F w) ![F u, F c] :=
    Finset.sum_congr rfl fun c _ => mul_comm _ _
  rw [hc]
  linarith


/-- **Hitchin's lemma, first half: the Kähler forms of `AH` are parallel**, `∇W_i = 0`. Same statement
as `CoreParallel.W_parallel` (`CoreParallel` can import this file and use it). -/
theorem W_parallel (AH : AtiyahHitchinData) (i : Fin 3) (x : AH.Y) (v : TangentSpace 𝓘(ℝ, E4) x) :
    Form4.covForm (AH.W i : TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ 2) x v = 0 := by
  classical
  obtain ⟨F, hF⟩ := adapted_frame AH x
  obtain ⟨e, he1, he2, he3, he4⟩ := TauCeti.Manifold.exists_contMDiff_geodesicFrame
    (I := 𝓘(ℝ, E4)) (M := AH.Y) F
  have hpar : ∀ a, Form4.IsParAt x (e a) := fun a =>
    ⟨(he1 a).mdifferentiableAt (by simp), he3 a⟩
  let T : Fin 3 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun i a b c =>
    Form4.covForm (AH.W i).val x (F a) ![F b, F c]
  have hT : ∀ i a b c, T i a b c = -T i a c b := fun i a b c =>
    covForm_swap AH (AH.W i) x (F a) (F b) (F c)
  have h1 : ∀ i a b c, T i a b c + T i b c a + T i c a b = 0 := by
    intro i a b c
    have h := cyc AH i x (F a) (F b) (F c)
    have s1 := covForm_swap AH (AH.W i) x (F b) (F c) (F a)
    simp only [T]
    linarith
  have h2 : ∀ i j w u v, ∑ a, (T i w u a * CoreRicciFlatAux.Jstd j a v +
      CoreRicciFlatAux.Jstd i u a * T j w a v) =
      ∑ k, CoreRicciFlatAux.Cst i j k * T k w u v := fun i j w u v =>
    h2_core AH x F hF e he2 hpar (fun a => he4 a) i j w u v
  have hzero := CoreRicciFlatAux.torsion_zero T hT h1 h2
  have key : ∀ a, Form4.covForm (AH.W i).val x (F a) = 0 := by
    intro a
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    refine Module.Basis.ext_multilinear (fun _ => F.toBasis) fun p => ?_
    have hp : (fun k => F.toBasis (p k)) = ![F (p 0), F (p 1)] := by
      funext k; fin_cases k <;> simp
    simp only [ContinuousMultilinearMap.coe_coe, MultilinearMap.zero_apply, hp]
    exact hzero i a (p 0) (p 1)
  have hv : v = ∑ a, ⟪F a, v⟫_ℝ • F a := (F.sum_repr' v).symm
  have hlin : Form4.covForm (AH.W i).val x v = Form4.formCov AH.Y 2
      (Form4.toMult (AH.W i).val) x v := rfl
  rw [hlin, hv, _root_.map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [map_smul]
  have := key a
  have h0 : Form4.formCov AH.Y 2 (Form4.toMult (AH.W i).val) x (F a) = 0 := this
  rw [h0, smul_zero]


/-- `∇²W_i(u,v) = 0`: second covariant derivative of a parallel form. -/
theorem secondCov_W_zero (AH : AtiyahHitchinData) (i : Fin 3) (x : AH.Y) (u v : TangentSpace 𝓘(ℝ, E4) x)
    (w : Fin 2 → TangentSpace 𝓘(ℝ, E4) x) :
    (Form4.formCov AH.Y 2).secondCovariantDerivative
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E4) AH.Y)
      (Form4.toMult (AH.W i).val) x u v w = 0 := by
  obtain ⟨V, hV, hVx, hV0⟩ := Form4.exists_parallelAt x v
  rw [← hVx, Form4.secondCov_apply_of_parallelAt (AH.W i) x hV hV0 u]
  have hsec : (fun y => Form4.formCov AH.Y 2 (Form4.toMult (AH.W i).val) y (V y)) =
      Form4.toMult ((0 : ℝ) • AH.W i).val := by
    funext y
    have h0 : Form4.covForm (AH.W i : TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ 2) y (V y) = 0 :=
      W_parallel AH i y (V y)
    have h1 : Form4.formCov AH.Y 2 (Form4.toMult (AH.W i).val) y (V y) = 0 := h0
    rw [h1]
    ext w'
    simp [Form4.toMult]
  rw [hsec]
  have := Form4.covForm_smul (0 : ℝ) (AH.W i) x u
  have h2 : Form4.formCov AH.Y 2 (Form4.toMult ((0 : ℝ) • AH.W i).val) x u = 0 := by
    have h3 : Form4.covForm ((0 : ℝ) • AH.W i).val x u = 0 := by rw [this]; simp
    exact h3
  rw [h2]; rfl

/-- **`R(u,v)` kills `W_i`**: `W_i(R(u,v)p, q) + W_i(p, R(u,v)q) = 0`. -/
theorem curv_W (AH : AtiyahHitchinData) (i : Fin 3) (x : AH.Y) (u v p q : TangentSpace 𝓘(ℝ, E4) x) :
    (AH.W i).val x ![(CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E4) AH.Y).curvatureTensor
        x u v p, q] +
      (AH.W i).val x ![p, (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E4) AH.Y).curvatureTensor
        x u v q] = 0 := by
  have h := Form4.secondCov_sub_swap_apply (AH.W i) x u v ![p, q]
  rw [secondCov_W_zero, secondCov_W_zero, sub_zero] at h
  simp only [Fin.sum_univ_two] at h
  have e0 : Function.update ![p, q] 0 ((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E4) AH.Y).curvatureTensor x u v p) = ![(CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E4) AH.Y).curvatureTensor x u v p, q] := by
    funext k; fin_cases k <;> simp
  have e1 : Function.update ![p, q] 1 ((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E4) AH.Y).curvatureTensor x u v q) = ![p, (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E4) AH.Y).curvatureTensor x u v q] := by
    funext k; fin_cases k <;> simp
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, e0, e1] at h
  linarith


/-- Expansion of `W_i(X, q)` and `W_i(p, X)` in an orthonormal basis `F` at `x`. -/
theorem W_expand (AH : AtiyahHitchinData) (i : Fin 3) (x : AH.Y)
    (F : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E4) x))
    (X p : TangentSpace 𝓘(ℝ, E4) x) :
    (AH.W i).val x ![X, p] = ∑ c, ⟪F c, X⟫_ℝ * (AH.W i).val x ![F c, p] ∧
    (AH.W i).val x ![p, X] = ∑ c, ⟪F c, X⟫_ℝ * (AH.W i).val x ![p, F c] := by
  have hW := fun u v => AH.W_eq_inner i x u v
  constructor
  · simp only [hW]
    conv_lhs => rw [← F.sum_repr' X]
    simp only [_root_.map_sum, map_smul, _root_.sum_inner, inner_smul_left, RCLike.conj_to_real]
  · simp only [hW]
    conv_lhs => rw [← F.sum_repr' X]
    simp only [inner_sum, inner_smul_right]

/-- **Hitchin's lemma, second half: `Ric = 0`** (named `ricciTensor_eq_zero`). -/
theorem ricciTensor_eq_zero (AH : AtiyahHitchinData) (x : AH.Y) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E4) AH.Y).ricciTensor x = 0 := by
  classical
  obtain ⟨F, hF⟩ := adapted_frame AH x
  have hm := CovariantDerivative.isMetricCompatible_leviCivitaConnection (I := 𝓘(ℝ, E4)) (M := AH.Y)
  have ht := CovariantDerivative.torsion_leviCivitaConnection_eq_zero (M := AH.Y) 𝓘(ℝ, E4)
  set R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b c d =>
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E4) AH.Y).riemannCurvatureTensor x
      (F a) (F b) (F c) (F d) with hRdef
  have hRi : ∀ a b c d, R a b c d =
      ⟪(CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E4) AH.Y).curvatureTensor x (F a) (F b)
        (F c), F d⟫_ℝ := fun a b c d => by
    simp only [hRdef]; rw [CovariantDerivative.riemannCurvatureTensor_apply]
  have hA1 : ∀ u v w z, R u v w z = -R v u w z := fun u v w z => by
    simp only [hRdef]
    rw [CovariantDerivative.riemannCurvatureTensor_antisymm_first _ x (F v) (F u)]
    ring
  have hA2 : ∀ u v w z, R u v w z = -R u v z w := fun u v w z => by
    simp only [hRdef]
    rw [CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_antisymm_last _ hm x (F u) (F v) (F z) (F w)]
    ring
  have hP : ∀ u v w z, R u v w z = R w z u v := fun u v w z => by
    simp only [hRdef]
    rw [CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_swap_pairs _ hm ht x (F w) (F z) (F u) (F v)]
  have hB : ∀ u v w z, R u v w z + R v w u z + R w u v z = 0 := fun u v w z => by
    simp only [hRdef]
    exact CovariantDerivative.riemannCurvatureTensor_cyclic_eq_zero _ ht x (F u) (F v) (F w) (F z)
  have hR : ∀ i u v w z, ∑ c, (R u v w c * CoreRicciFlatAux.Jstd i c z +
      CoreRicciFlatAux.Jstd i w c * R u v z c) = 0 := by
    intro i u v w z
    have h := curv_W AH i x (F u) (F v) (F w) (F z)
    rw [(W_expand AH i x F _ (F z)).1, (W_expand AH i x F _ (F w)).2] at h
    rw [← h, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [hRi, hF]
    rw [real_inner_comm, real_inner_comm (F c) (((CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E4) AH.Y).curvatureTensor x (F u) (F v)) (F z))]
    ring
  have hz := CoreRicciFlatAux.ricci_zero R hA1 hA2 hP hB hR
  refine F.toBasis.ext fun j ↦ F.toBasis.ext fun p ↦ ?_
  simp only [OrthonormalBasis.coe_toBasis, LinearMap.zero_apply]
  rw [CovariantDerivative.ricciTensor_eq_sum_riemannCurvatureTensor _ x F]
  exact hz j p

/-- **Hitchin's lemma: the Atiyah–Hitchin metric is Ricci-flat.** Stated for the bare package
`AH : AtiyahHitchinData` (no `CoreY` needed). -/
theorem ricciFlat (AH : AtiyahHitchinData) (y : AH.Y) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E4) AH.Y).ricciTensor y = 0 :=
  ricciTensor_eq_zero AH y

end AHRicciFlat
end Construction
end EinsteinSmallDiameter
