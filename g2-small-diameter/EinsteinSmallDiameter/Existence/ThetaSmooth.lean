import EinsteinSmallDiameter.Existence.G2Frame
import EinsteinSmallDiameter.Existence.ThetaSmoothAux
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The Θ lemma (Hitchin; Joyce), pointwise: smoothness of `Θ`, its derivative, the quadratic estimate

The Θ lemma: `Θ(φ) = ∗_φ φ` is smooth on the open set of positive
3-forms, and `Q_φ(η) = Θ(φ+η) - Θ(φ) - Θ'_φ η` is quadratic. We avoid the Hodge star: the
derivative is characterised by `G₂`-equivariance, `DΘ_w (D_a w) = D_a Θ(w)` for every
`a ∈ gl(7)` (`fderiv_Theta_derivAct`), which determines it because `a ↦ D_a w` is onto
(`surjective_derivAct_phi0`). The formula `Θ' = ∗𝖲` is not used for the
nonlinear step; it is used only for the gauge-dependent Liouville/symbol computations.

Lemmas: `contDiff_pullAlt`, `surjective_derivAct_phi0`, `isOpen_setOf_isPositive`,
`exists_local_frame`, `fderiv_Theta_derivAct`, `isCompact_admissible`, `quadratic_estimate`.
Assembly: `Theta_pullAlt`, `exists_isPositive_add`, `contDiffOn_Theta`.
-/

open scoped ContDiff Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Existence

open G2 E7

/-- The infinitesimal action of `a ∈ gl(7)` on a form: `D_a w = d/dt|₀ (1 + t a)^* w`, i.e.
`(D_a w)(v₁,…,v_k) = ∑ᵢ w(v₁,…, a vᵢ, …, v_k)`. Defined as a Fréchet derivative at the
identity of the polynomial map `A ↦ A^*w`. -/
noncomputable def derivAct {k : ℕ} (a : E7 →L[ℝ] E7) (w : Alt k) : Alt k :=
  fderiv ℝ (fun A : E7 →L[ℝ] E7 => pullAlt A w) (ContinuousLinearMap.id ℝ E7) a

/-- The remainder `Q_w(η) = Θ(w+η) - Θ(w) - DΘ_w(η)` of the Θ lemma. -/
noncomputable def thetaRem (w η : Alt 3) : Alt 4 :=
  Theta (w + η) - Theta w - fderiv ℝ Theta w η

/-- **Lemma.** `A ↦ A^*w` is smooth (it is the restriction of a continuous multilinear map to the
diagonal). Proof: `pullAlt A w = w.compContinuousLinearMap A`; write it as
`ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear` evaluated on the constant
family `fun _ => A`, or use `ContinuousAlternatingMap.compContinuousLinearMapCLM`-type
continuity plus `ContinuousMultilinearMap.contDiff` composed with the diagonal
`A ↦ (fun _ => A)` (`contDiff_pi`, `contDiff_id`); finally transport through the injective
continuous linear map `ContinuousAlternatingMap.toContinuousMultilinearMap`. -/
theorem contDiff_pullAlt {k : ℕ} (w : Alt k) :
    ContDiff ℝ ∞ (fun A : E7 →L[ℝ] E7 => pullAlt A w) := by
  let j : Alt k →ₗ[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => E7) ℝ :=
    ContinuousAlternatingMap.toContinuousMultilinearMapLinear
  have hj : Function.Injective j := fun a b h => by
    ext v; exact congrArg (fun f => f v) h
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective j (LinearMap.ker_eq_bot.mpr hj)
  let L' := LinearMap.toContinuousLinearMap L
  have h1 : ContDiff ℝ ∞ (fun A : E7 →L[ℝ] E7 =>
      (ContinuousMultilinearMap.compContinuousLinearMapLRight (𝕜 := ℝ) (E := fun _ : Fin k => E7)
        (E₁ := fun _ : Fin k => E7) (j w)) (fun _ => A)) :=
    (ContinuousMultilinearMap.contDiff _).comp (contDiff_pi.mpr fun _ => contDiff_id)
  have h2 : ContDiff ℝ ∞ (L' ∘ fun A : E7 →L[ℝ] E7 =>
      (ContinuousMultilinearMap.compContinuousLinearMapLRight (𝕜 := ℝ) (E := fun _ : Fin k => E7)
        (E₁ := fun _ : Fin k => E7) (j w)) (fun _ => A)) := L'.contDiff.comp h1
  have hinv : ∀ x, L (j x) = x := fun x => by simpa using LinearMap.congr_fun hL x
  convert h2 using 1
  funext A
  simp only [Function.comp]
  show _ = L (j (pullAlt A w))
  rw [hinv]

/-- `(D_a w)(v) = ∑ᵢ w(v₁,…,a vᵢ,…,v_k)`. -/
theorem derivAct_apply {k : ℕ} (a : E7 →L[ℝ] E7) (w : Alt k) (v : Fin k → E7) :
    derivAct a w v = ∑ i, w (Function.update v i (a (v i))) := by
  classical
  let ev : Alt k →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun f => f v
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  have hg : DifferentiableAt ℝ (fun A : E7 →L[ℝ] E7 => pullAlt A w) (ContinuousLinearMap.id ℝ E7) :=
    ((contDiff_pullAlt w).differentiable (by simp)).differentiableAt
  have h1 : HasFDerivAt (fun A : E7 →L[ℝ] E7 => ev (pullAlt A w)) (ev.comp (fderiv ℝ (fun A : E7 →L[ℝ] E7 => pullAlt A w) (ContinuousLinearMap.id ℝ E7))) (ContinuousLinearMap.id ℝ E7) :=
    ev.hasFDerivAt.comp _ hg.hasFDerivAt
  let P : (E7 →L[ℝ] E7) →L[ℝ] (Fin k → E7) :=
    ContinuousLinearMap.pi (fun i => ContinuousLinearMap.apply ℝ E7 (v i))
  have h2 : HasFDerivAt (fun A : E7 →L[ℝ] E7 => w (P A)) (w.toContinuousMultilinearMap.linearDeriv (P (ContinuousLinearMap.id ℝ E7)) |>.comp P) (ContinuousLinearMap.id ℝ E7) :=
    (w.hasFDerivAt _).comp _ P.hasFDerivAt
  have h3 : (fun A : E7 →L[ℝ] E7 => ev (pullAlt A w)) = fun A => w (P A) := by
    funext A; rfl
  rw [h3] at h1
  have := congrArg (fun L => L a) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply] at this
  unfold derivAct
  show ev _ = _
  rw [this]
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  congr 1

/-- The three terms of `D_M φ₀(eᵢ,eⱼ,eₖ)` for a matrix map. -/
theorem derivAct_matMap_e (M : Fin 7 → Fin 7 → ℝ) (i j k : Fin 7) :
    derivAct (matMap M) phi0 ![e i, e j, e k] =
      ∑ m, (M m i * phiC m j k + M m j * phiC i m k + M m k * phiC i j m) := by
  rw [derivAct_apply, Fin.sum_univ_three]
  have h0 : Function.update (![e i, e j, e k] : Fin 3 → E7) 0 (matMap M (![e i, e j, e k] 0)) =
      ![matMap M (e i), e j, e k] := by
    funext x; fin_cases x <;> simp
  have h1 : Function.update (![e i, e j, e k] : Fin 3 → E7) 1 (matMap M (![e i, e j, e k] 1)) =
      ![e i, matMap M (e j), e k] := by
    funext x; fin_cases x <;> simp
  have h2 : Function.update (![e i, e j, e k] : Fin 3 → E7) 2 (matMap M (![e i, e j, e k] 2)) =
      ![e i, e j, matMap M (e k)] := by
    funext x; fin_cases x <;> simp
  rw [h0, h1, h2, phi0_e1, phi0_e2, phi0_e3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  simp only [coord_matMap_e]; ring

/-- **Lemma.** `a ↦ D_a φ₀` maps `gl(7)` (dimension 49) onto `Λ³(ℝ⁷)*` (dimension 35); its
kernel is `𝔤₂` (dimension 14). Proof: it suffices to hit the 35 elementary forms `e^{ijk}`,
`i < j < k`: give for each an explicit `a` (a matrix with one or two nonzero entries suffices:
`D_{E_{pq}}φ₀ = e^q ∧ ι_{e_p}φ₀`-type formulas; compute a right inverse by a script in exact
rationals and check the 35 identities by `ext` on basis triples, per triple). Linearity of
`derivAct` in `a` (it is an `fderiv` applied to `a`) then gives surjectivity. -/
theorem surjective_derivAct_phi0 : Function.Surjective (fun a : E7 →L[ℝ] E7 => derivAct a phi0) := by
  intro b
  let c : Fin 35 → ℝ := fun t =>
    b ![e (surjTri t).1, e (surjTri t).2.1, e (surjTri t).2.2] / (surjDen t : ℝ)
  let a : E7 →L[ℝ] E7 := ∑ t, c t • matMap (fun m n => (surjTab t m n : ℝ))
  have hlin : derivAct a phi0 =
      ∑ t, c t • derivAct (matMap (fun m n => (surjTab t m n : ℝ))) phi0 := by
    unfold derivAct
    simp only [a, map_sum, map_smul]
  have hden : ∀ t, (surjDen t : ℝ) ≠ 0 := by
    intro t; have : surjDen t ≠ 0 := by revert t; decide
    exact_mod_cast this
  have hex : ∀ i j k : Fin 7, i < j → j < k → ∃ t, surjTri t = (i, j, k) := by decide
  have hinj : ∀ s t, surjTri s = surjTri t → s = t := by decide
  refine ⟨a, ?_⟩
  show derivAct a phi0 = b
  rw [← sub_eq_zero]
  apply alt3_eq_zero_of_increasing
  intro i j k hij hjk
  obtain ⟨t0, ht0⟩ := hex i j k hij hjk
  have hval : derivAct a phi0 ![e i, e j, e k] = b ![e i, e j, e k] := by
    rw [hlin]
    simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
      derivAct_matMap_e]
    rw [Finset.sum_eq_single t0]
    · have h := surjCheck t0 i j k hij hjk
      have h' : (∑ m, ((surjTab t0 m i : ℝ) * phiC m j k + surjTab t0 m j * phiC i m k +
          surjTab t0 m k * phiC i j m)) = surjDen t0 := by
        have := congrArg (fun z : ℤ => (z : ℝ)) h
        simp only [Dz, ht0, ite_true] at this
        push_cast at this
        exact this
      rw [h']
      simp only [c, smul_eq_mul]
      rw [ht0]
      exact div_mul_cancel₀ _ (hden t0)
    · intro t _ ht
      have h := surjCheck t i j k hij hjk
      have hne : surjTri t ≠ (i, j, k) := fun e => ht (hinj _ _ (e.trans ht0.symm))
      have h' : (∑ m, ((surjTab t m i : ℝ) * phiC m j k + surjTab t m j * phiC i m k +
          surjTab t m k * phiC i j m)) = 0 := by
        have := congrArg (fun z : ℤ => (z : ℝ)) h
        simp only [Dz, hne, ite_false] at this
        push_cast at this
        exact this
      rw [h']; simp
    · simp
  simp [hval]

/-- The orbit map `A ↦ A^*φ₀` sends neighbourhoods of `1` to neighbourhoods of `φ₀`. -/
theorem pullAlt_stdPhi_nhds (U : Set (E7 →L[ℝ] E7)) (hU : U ∈ 𝓝 (ContinuousLinearMap.id ℝ E7)) :
    (fun A : E7 →L[ℝ] E7 => pullAlt A stdPhi) '' U ∈ 𝓝 stdPhi := by
  have hs : HasStrictFDerivAt (fun A : E7 →L[ℝ] E7 => pullAlt A stdPhi)
      (fderiv ℝ (fun A : E7 →L[ℝ] E7 => pullAlt A stdPhi) (ContinuousLinearMap.id ℝ E7))
      (ContinuousLinearMap.id ℝ E7) :=
    (contDiff_pullAlt stdPhi).contDiffAt.hasStrictFDerivAt_fderiv (by simp)
  have hr : (fderiv ℝ (fun A : E7 →L[ℝ] E7 => pullAlt A stdPhi)
      (ContinuousLinearMap.id ℝ E7)).range = ⊤ := by
    rw [LinearMap.range_eq_top.mpr]
    · have := surjective_derivAct_phi0
      rw [← stdPhi_eq_phi0] at this
      exact this
  have := hs.map_nhds_eq_of_surj hr
  have h2 : (fun A : E7 →L[ℝ] E7 => pullAlt A stdPhi) '' U ∈
      map (fun A : E7 →L[ℝ] E7 => pullAlt A stdPhi) (𝓝 (ContinuousLinearMap.id ℝ E7)) :=
    image_mem_map hU
  rw [this] at h2
  simpa using h2

/-- **Lemma.** Positive 3-forms form an open set (the `GL(7)`-orbit of `φ₀` is open).
Proof: by `surjective_derivAct_phi0` the smooth map `A ↦ A^*φ₀` (`contDiff_pullAlt`) has
surjective derivative at `1`, hence (Mathlib `HasStrictFDerivAt.map_nhds_eq_of_surj`) maps
neighbourhoods of `1` onto neighbourhoods of `φ₀`; invertible maps near `1` give positive forms,
so `φ₀` is an interior point; equivariance (`pullAlt_comp`, and `w ↦ B^*w` is a homeomorphism for
invertible `B`) moves this to every positive `w`. -/
theorem isOpen_setOf_isPositive : IsOpen {w : Alt 3 | IsPositive w} := by
  rw [isOpen_iff_mem_nhds]
  intro w hw
  obtain ⟨A, rfl⟩ := hw
  -- the map `T = (A⁻¹)^*` is a continuous linear map with `T w = φ₀`
  let T : Alt 3 →L[ℝ] Alt 3 :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
  have hT : ∀ x, T x = pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) x := fun x => rfl
  have hback : ∀ x, pullAlt (A : E7 →L[ℝ] E7) (T x) = x := by
    intro x; rw [hT, ← pullAlt_comp]
    have : ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7).comp (A : E7 →L[ℝ] E7) = ContinuousLinearMap.id ℝ E7 := by
      ext v; simp
    rw [this, pullAlt_id]
  have hTw : T (pullAlt (A : E7 →L[ℝ] E7) stdPhi) = stdPhi := by
    rw [hT, ← pullAlt_comp]
    have : (A : E7 →L[ℝ] E7).comp ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) = ContinuousLinearMap.id ℝ E7 := by
      ext v; simp
    rw [this, pullAlt_id]
  -- a neighbourhood of `φ₀` of positive forms
  have hN : (fun B : E7 →L[ℝ] E7 => pullAlt B stdPhi) '' (Set.range ((↑) : (E7 ≃L[ℝ] E7) → E7 →L[ℝ] E7)) ∈ 𝓝 stdPhi :=
    pullAlt_stdPhi_nhds _ (by simpa using (ContinuousLinearEquiv.nhds (ContinuousLinearEquiv.refl ℝ E7)))
  have hpre : T ⁻¹' ((fun B : E7 →L[ℝ] E7 => pullAlt B stdPhi) '' (Set.range ((↑) : (E7 ≃L[ℝ] E7) → E7 →L[ℝ] E7))) ∈ 𝓝 (pullAlt (A : E7 →L[ℝ] E7) stdPhi) := by
    apply T.continuous.continuousAt.preimage_mem_nhds
    rw [hTw]; exact hN
  refine Filter.mem_of_superset hpre (fun x hx => ?_)
  obtain ⟨_, ⟨C, rfl⟩, hC⟩ := hx
  refine ⟨A.trans C, ?_⟩
  have := hback x
  rw [← this, ← hC, ← pullAlt_comp]
  rfl

/-- Smooth local frame at the standard form `φ₀` (the case `A₀ = 1` of `exists_local_frame`):
right inverse `R` of `a ↦ D_aφ₀`, local inverse of `β ↦ (1 + Rβ)^*φ₀`. -/
theorem exists_local_frame_std :
    ∃ U ∈ 𝓝 (stdPhi : Alt 3), ∃ F : Alt 3 → (E7 →L[ℝ] E7), ContDiffOn ℝ ∞ F U ∧
      ∀ w ∈ U, ∃ A : E7 ≃L[ℝ] E7, (A : E7 →L[ℝ] E7) = F w ∧
        w = pullAlt (A : E7 →L[ℝ] E7) stdPhi := by
  set G : (E7 →L[ℝ] E7) → Alt 3 := fun A => pullAlt A stdPhi with hG
  have hGs : ContDiff ℝ ∞ G := contDiff_pullAlt stdPhi
  set D : (E7 →L[ℝ] E7) →L[ℝ] Alt 3 := fderiv ℝ G (ContinuousLinearMap.id ℝ E7) with hD
  have hGd : HasFDerivAt G D (ContinuousLinearMap.id ℝ E7) :=
    (hGs.differentiable (by simp) _).hasFDerivAt
  have hDsurj : Function.Surjective D := by
    have := surjective_derivAct_phi0
    rw [← stdPhi_eq_phi0] at this
    exact this
  obtain ⟨R, hR⟩ := LinearMap.exists_rightInverse_of_surjective (D : (E7 →L[ℝ] E7) →ₗ[ℝ] Alt 3)
    (LinearMap.range_eq_top.mpr hDsurj)
  let R' : Alt 3 →L[ℝ] (E7 →L[ℝ] E7) := LinearMap.toContinuousLinearMap R
  have hDR : ∀ x, D (R' x) = x := fun x => by
    exact LinearMap.congr_fun hR x
  set g : Alt 3 → Alt 3 := fun β => G (ContinuousLinearMap.id ℝ E7 + R' β) with hg
  have hgs : ContDiff ℝ ∞ g := hGs.comp (contDiff_const.add R'.contDiff)
  have hg0 : g 0 = stdPhi := by simp [hg, hG]
  have hgd : HasFDerivAt g ((ContinuousLinearEquiv.refl ℝ (Alt 3) : Alt 3 →L[ℝ] Alt 3)) 0 := by
    have h1 : HasFDerivAt (fun β : Alt 3 => ContinuousLinearMap.id ℝ E7 + R' β) R' 0 :=
      (R'.hasFDerivAt).const_add _
    have h2 : HasFDerivAt G D (ContinuousLinearMap.id ℝ E7 + R' 0) := by simpa using hGd
    have := h2.comp (0 : Alt 3) h1
    have e : D.comp R' = ((ContinuousLinearEquiv.refl ℝ (Alt 3) : Alt 3 ≃L[ℝ] Alt 3) : Alt 3 →L[ℝ] Alt 3) :=
      ContinuousLinearMap.ext hDR
    rw [e] at this
    exact this
  let PH := (hgs.contDiffAt (x := 0)).toOpenPartialHomeomorph g hgd (by simp)
  have hPH : (PH : Alt 3 → Alt 3) = g := ContDiffAt.toOpenPartialHomeomorph_coe _ _ _
  have h0src : (0 : Alt 3) ∈ PH.source := ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _
  have hPHc : Continuous (fderiv ℝ g) := hgs.continuous_fderiv (by simp)
  have hinv1 : IsOpen {β : Alt 3 | (ContinuousLinearMap.id ℝ E7 + R' β).IsInvertible} :=
    ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage (by fun_prop)
  have hinv2 : IsOpen {β : Alt 3 | (fderiv ℝ g β).IsInvertible} :=
    ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage hPHc
  set Ssrc : Set (Alt 3) := {β | (ContinuousLinearMap.id ℝ E7 + R' β).IsInvertible} ∩
    {β | (fderiv ℝ g β).IsInvertible} with hSsrc
  have hSo : IsOpen Ssrc := hinv1.inter hinv2
  have h0S : (0 : Alt 3) ∈ Ssrc := by
    refine ⟨?_, ?_⟩
    · show (ContinuousLinearMap.id ℝ E7 + R' 0).IsInvertible
      simpa using ⟨ContinuousLinearEquiv.refl ℝ E7, rfl⟩
    · show (fderiv ℝ g 0).IsInvertible
      rw [hgd.fderiv]
      exact ⟨ContinuousLinearEquiv.refl ℝ (Alt 3), rfl⟩
  set T' : Set (Alt 3) := PH.target ∩ PH.symm ⁻¹' Ssrc with hT'
  have hT'o : IsOpen T' := PH.continuousOn_symm.isOpen_inter_preimage PH.open_target hSo
  have hPH0 : PH 0 = stdPhi := by rw [hPH]; exact hg0
  have hstdT : (stdPhi : Alt 3) ∈ T' := by
    refine ⟨?_, ?_⟩
    · rw [← hPH0]; exact PH.map_source h0src
    · show PH.symm stdPhi ∈ Ssrc
      rw [← hPH0, PH.left_inv h0src]; exact h0S
  refine ⟨T', hT'o.mem_nhds hstdT, fun y => ContinuousLinearMap.id ℝ E7 + R' (PH.symm y), ?_, ?_⟩
  · intro y hy
    have hsm : ContDiffAt ℝ ∞ PH.symm y := by
      obtain ⟨e, he⟩ := hy.2.2
      refine PH.contDiffAt_symm (f₀' := e) hy.1 ?_ ?_
      · rw [hPH, he]; exact (hgs.differentiable (by simp) _).hasFDerivAt
      · rw [hPH]; exact hgs.contDiffAt
    exact ((contDiffAt_const.add (R'.contDiff.contDiffAt.comp y hsm))).contDiffWithinAt
  · intro y hy
    obtain ⟨e, he⟩ := hy.2.1
    refine ⟨e, he, ?_⟩
    have : PH (PH.symm y) = y := PH.right_inv hy.1
    rw [hPH] at this
    rw [he]
    exact this.symm

/-- **Lemma (smooth local frames).** Every positive `w₀` has a neighbourhood `U` with a smooth
map `F : Λ³ → End(ℝ⁷)` such that for `w ∈ U`, `F w` is invertible and `w = (F w)^*φ₀`.
Proof: choose a right inverse `R` of `a ↦ D_aφ₀` (`surjective_derivAct_phi0`, finite dimension:
`LinearMap.exists_rightInverse_of_surjective`); `g(β) = (1 + Rβ)^*φ₀` has derivative `1` at `0`,
so the inverse function theorem (`HasStrictFDerivAt.to_localInverse`,
`ContDiffAt.to_localInverse`) gives a smooth local inverse near `φ₀`; set
`F(w) = 1 + R(g⁻¹(w))`; transport to `w₀ = A₀^*φ₀` by `F'(w) = F((A₀⁻¹)^*w) ∘ A₀`.
Invertibility of `F w` near `w₀` from openness of units (`isOpen_setOf_isUnit`-type lemma for
`E7 →L[ℝ] E7`, or determinant continuity). -/
theorem exists_local_frame {w₀ : Alt 3} (h₀ : IsPositive w₀) :
    ∃ U ∈ 𝓝 w₀, ∃ F : Alt 3 → (E7 →L[ℝ] E7), ContDiffOn ℝ ∞ F U ∧
      ∀ w ∈ U, ∃ A : E7 ≃L[ℝ] E7, (A : E7 →L[ℝ] E7) = F w ∧
        w = pullAlt (A : E7 →L[ℝ] E7) stdPhi := by
  obtain ⟨A₀, rfl⟩ := h₀
  obtain ⟨V, hV, F₀, hF₀, hF₀w⟩ := exists_local_frame_std
  let T : Alt 3 →L[ℝ] Alt 3 :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM ((A₀.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
  have hT : ∀ x, T x = pullAlt ((A₀.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) x := fun x => rfl
  have hback : ∀ x, pullAlt (A₀ : E7 →L[ℝ] E7) (T x) = x := by
    intro x; rw [hT, ← pullAlt_comp]
    have : ((A₀.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7).comp (A₀ : E7 →L[ℝ] E7) =
        ContinuousLinearMap.id ℝ E7 := by ext v; simp
    rw [this, pullAlt_id]
  have hTw : T (pullAlt (A₀ : E7 →L[ℝ] E7) stdPhi) = stdPhi := by
    rw [hT, ← pullAlt_comp]
    have : (A₀ : E7 →L[ℝ] E7).comp ((A₀.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) =
        ContinuousLinearMap.id ℝ E7 := by ext v; simp
    rw [this, pullAlt_id]
  let P : (E7 →L[ℝ] E7) →L[ℝ] (E7 →L[ℝ] E7) :=
    (ContinuousLinearMap.compL ℝ E7 E7 E7).flip (A₀ : E7 →L[ℝ] E7)
  refine ⟨T ⁻¹' V, T.continuous.continuousAt.preimage_mem_nhds (by rw [hTw]; exact hV),
    fun w => P (F₀ (T w)), ?_, ?_⟩
  · exact (P.contDiff.comp_contDiffOn (hF₀.comp T.contDiff.contDiffOn (fun x hx => hx)))
  · intro w hw
    obtain ⟨C, hC, hCw⟩ := hF₀w (T w) hw
    refine ⟨A₀.trans C, ?_, ?_⟩
    · show _ = P (F₀ (T w))
      rw [← hC]; ext v; rfl
    · calc w = pullAlt (A₀ : E7 →L[ℝ] E7) (T w) := (hback w).symm
        _ = pullAlt (A₀ : E7 →L[ℝ] E7) (pullAlt (C : E7 →L[ℝ] E7) stdPhi) := by rw [← hCw]
        _ = pullAlt ((C : E7 →L[ℝ] E7).comp (A₀ : E7 →L[ℝ] E7)) stdPhi := (pullAlt_comp _ _ _).symm
        _ = pullAlt ((A₀.trans C : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) stdPhi := rfl

/-- `Θ` is `GL(7)`-equivariant on positive forms: `Θ(B^*w) = B^*Θ(w)` (assembly from
`frame_spec`, `Theta_eq_pullAlt`). -/
theorem Theta_pullAlt {w : Alt 3} (hw : IsPositive w) (B : E7 ≃L[ℝ] E7) :
    Theta (pullAlt (B : E7 →L[ℝ] E7) w) = pullAlt (B : E7 →L[ℝ] E7) (Theta w) := by
  obtain ⟨A, rfl⟩ := hw
  have hcomp : pullAlt (B : E7 →L[ℝ] E7) (pullAlt (A : E7 →L[ℝ] E7) stdPhi) =
      pullAlt ((B.trans A : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) stdPhi := by
    rw [← pullAlt_comp]; rfl
  rw [hcomp, Theta_eq_pullAlt, Theta_eq_pullAlt, ← pullAlt_comp]
  rfl

/-- **`Θ` is smooth on positive forms** (assembly: locally `Θ(w) = (F w)^*ψ₀` by
`exists_local_frame` and `Theta_eq_pullAlt`, and `contDiff_pullAlt`). -/
theorem contDiffOn_Theta : ContDiffOn ℝ ∞ Theta {w : Alt 3 | IsPositive w} := by
  refine contDiffOn_of_locally_contDiffOn (fun w₀ h₀ => ?_)
  obtain ⟨U, hU, F, hF, hFw⟩ := exists_local_frame h₀
  obtain ⟨V, hVU, hVo, hw₀V⟩ := _root_.mem_nhds_iff.mp hU
  refine ⟨V, hVo, hw₀V, ?_⟩
  have hsmooth : ContDiffOn ℝ ∞ (fun w => pullAlt (F w) stdPsi) V :=
    (contDiff_pullAlt stdPsi).comp_contDiffOn (hF.mono hVU)
  refine (hsmooth.mono Set.inter_subset_right).congr (fun w hw => ?_)
  obtain ⟨A, hA, hwA⟩ := hFw w (hVU hw.2)
  rw [← hA, congrArg Theta hwA]
  exact Theta_eq_pullAlt A

/-- The line `t ↦ (1 + t a)^* w` has velocity `D_a w` at `t = 0`. -/
theorem hasDerivAt_pullAlt_line {k : ℕ} (w : Alt k) (a : E7 →L[ℝ] E7) :
    HasDerivAt (fun t : ℝ => pullAlt (ContinuousLinearMap.id ℝ E7 + t • a) w) (derivAct a w) 0 := by
  have hG : HasFDerivAt (fun A : E7 →L[ℝ] E7 => pullAlt A w)
      (fderiv ℝ (fun A : E7 →L[ℝ] E7 => pullAlt A w) (ContinuousLinearMap.id ℝ E7))
      (ContinuousLinearMap.id ℝ E7 + (0 : ℝ) • a) := by
    simpa using ((contDiff_pullAlt w).differentiable (by simp) _).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => ContinuousLinearMap.id ℝ E7 + t • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add (ContinuousLinearMap.id ℝ E7)
  exact hG.comp_hasDerivAt (0 : ℝ) hl

/-- **Lemma (derivative of `Θ`).** For positive `w` and `a ∈ gl(7)`,
`DΘ_w(D_aw) = D_a Θ(w)`: differentiate `Θ((1+ta)^*w) = (1+ta)^*Θ(w)` (`Theta_pullAlt`,
valid for small `t` since `1 + ta` is invertible) at `t = 0`, chain rule
(`contDiffOn_Theta` gives differentiability at `w`, an interior point by
`isOpen_setOf_isPositive`; `HasFDerivAt.comp`, `HasDerivAt` along the line `t ↦ 1 + t a`).
Together with `surjective_derivAct_phi0` this determines `DΘ_w`. -/
theorem fderiv_Theta_derivAct {w : Alt 3} (hw : IsPositive w) (a : E7 →L[ℝ] E7) :
    fderiv ℝ Theta w (derivAct a w) = derivAct a (Theta w) := by
  have hΘ : DifferentiableAt ℝ Theta w :=
    ((contDiffOn_Theta.contDiffAt (isOpen_setOf_isPositive.mem_nhds hw)).differentiableAt (by simp))
  have h1 : HasDerivAt (fun t : ℝ => Theta (pullAlt (ContinuousLinearMap.id ℝ E7 + t • a) w))
      (fderiv ℝ Theta w (derivAct a w)) 0 := by
    have hΘ' : HasFDerivAt Theta (fderiv ℝ Theta w)
        (pullAlt (ContinuousLinearMap.id ℝ E7 + (0 : ℝ) • a) w) := by
      simpa using hΘ.hasFDerivAt
    exact hΘ'.comp_hasDerivAt (0 : ℝ) (hasDerivAt_pullAlt_line w a)
  have h2 := hasDerivAt_pullAlt_line (Theta w) a
  have hev : ∀ᶠ t : ℝ in 𝓝 0, (ContinuousLinearMap.id ℝ E7 + t • a).IsInvertible := by
    have hc : Continuous (fun t : ℝ => ContinuousLinearMap.id ℝ E7 + t • a) := by fun_prop
    have hT : (ContinuousLinearMap.id ℝ E7 + (0 : ℝ) • a).IsInvertible := by
      have : (ContinuousLinearMap.id ℝ E7).IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ E7, rfl⟩
      simpa using this
    exact hc.continuousAt.eventually (hT.eventually_nhds)
  have h3 : (fun t : ℝ => Theta (pullAlt (ContinuousLinearMap.id ℝ E7 + t • a) w)) =ᶠ[𝓝 0]
      (fun t : ℝ => pullAlt (ContinuousLinearMap.id ℝ E7 + t • a) (Theta w)) := by
    filter_upwards [hev] with t ht
    obtain ⟨B, hB⟩ := ht
    rw [← hB]
    exact Theta_pullAlt hw B
  exact (h1.congr_of_eventuallyEq h3.symm).unique h2

/-- **Positivity is kept under small perturbations, uniformly in the metric of `w`** (assembly
from `isOpen_setOf_isPositive` at `φ₀` and `formNorm_eq`): there is a universal `c₀ > 0` such
that `formNorm w η < c₀` implies `w + η` positive. -/
theorem exists_isPositive_add : ∃ c₀ > 0, ∀ w η : Alt 3, IsPositive w →
    formNorm w η < c₀ → IsPositive (w + η) := by
  have hφ : IsPositive stdPhi := ⟨ContinuousLinearEquiv.refl ℝ E7, by ext v; rfl⟩
  obtain ⟨c₀, hc₀, hball⟩ := Metric.isOpen_iff.mp isOpen_setOf_isPositive stdPhi hφ
  refine ⟨c₀, hc₀, fun w η hw hη => ?_⟩
  obtain ⟨A, rfl⟩ := hw
  rw [formNorm_eq] at hη
  set β := pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η
  have hβ : stdPhi + β ∈ ball stdPhi c₀ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hη
  obtain ⟨C, hC⟩ := hball hβ
  refine ⟨A.trans C, ?_⟩
  have hηβ : η = pullAlt (A : E7 →L[ℝ] E7) β := by
    rw [← pullAlt_comp]
    have : ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7).comp (A : E7 →L[ℝ] E7) =
        ContinuousLinearMap.id ℝ E7 := by ext v; simp
    rw [this, pullAlt_id]
  have hsum : pullAlt (A : E7 →L[ℝ] E7) stdPhi + pullAlt (A : E7 →L[ℝ] E7) β =
      pullAlt (A : E7 →L[ℝ] E7) (stdPhi + β) := by ext v; rfl
  rw [hηβ, hsum, hC, ← pullAlt_comp]
  rfl

/-- The set of linear maps whose metric is `C`-equivalent to the Euclidean one. -/
def metricBdd (C : ℝ) : Set (E7 →L[ℝ] E7) :=
  {A | ∀ v : E7, C⁻¹ * ‖v‖ ^ 2 ≤ ‖A v‖ ^ 2 ∧ ‖A v‖ ^ 2 ≤ C * ‖v‖ ^ 2}

/-- `metricBdd C` is compact for `C > 0` (closed and bounded in `End(ℝ⁷)`). -/
theorem isCompact_metricBdd {C : ℝ} (hC : 0 < C) : IsCompact (metricBdd C) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have : metricBdd C = ⋂ v : E7, ({A : E7 →L[ℝ] E7 | C⁻¹ * ‖v‖ ^ 2 ≤ ‖A v‖ ^ 2} ∩
        {A : E7 →L[ℝ] E7 | ‖A v‖ ^ 2 ≤ C * ‖v‖ ^ 2}) := by
      ext A; simp [metricBdd, Set.mem_iInter]
    rw [this]
    refine isClosed_iInter (fun v => IsClosed.inter ?_ ?_)
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_le (by fun_prop) continuous_const
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨Real.sqrt C, fun A hA => ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (fun v => ?_)
    have h := (hA v).2
    calc ‖A v‖ = Real.sqrt (‖A v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (C * ‖v‖ ^ 2) := Real.sqrt_le_sqrt h
      _ = Real.sqrt C * ‖v‖ := by
        rw [Real.sqrt_mul hC.le, Real.sqrt_sq (norm_nonneg _)]

/-- **Lemma (admissible forms are compact).** For every `C`, the set of positive forms whose
metric is `C`-equivalent to the Euclidean one (`C⁻¹|v|² ≤ g_w(v,v) ≤ C|v|²`, with
`g_w(v,v) = ‖frame w v‖²`) is compact. This standard fact is
used in the scaled local estimate and for uniform constants in the Θ lemma.
Proof: `w = A^*φ₀` with `‖A‖ ≤ √C` and `‖A⁻¹‖ ≤ √C`; the set of such `A` is compact
(closed and bounded in `End(ℝ⁷)`, the lower bound passes to limits and gives invertibility);
its image under the continuous `A ↦ A^*φ₀` is compact, and the conditions are independent of
the chosen frame (`norm_frame_apply_eq`), so the set equals that image.
Edge cases: for `C ≤ 0` the set is empty (no invertible `A`). -/
theorem isCompact_admissible (C : ℝ) :
    IsCompact {w : Alt 3 | IsPositive w ∧ ∀ v : E7,
      C⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2 ∧ ‖frame w v‖ ^ 2 ≤ C * ‖v‖ ^ 2} := by
  by_cases hC : C ≤ 0
  · have hE : {w : Alt 3 | IsPositive w ∧ ∀ v : E7,
        C⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2 ∧ ‖frame w v‖ ^ 2 ≤ C * ‖v‖ ^ 2} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr (fun w hw => ?_)
      obtain ⟨_, h⟩ := hw
      obtain ⟨v, hv⟩ : ∃ v : E7, v ≠ 0 :=
        ⟨e 0, fun h => by have := congrArg (coord 0) h; simp at this⟩
      have h1 := (h v).2
      have h2 : 0 < ‖frame w v‖ := norm_pos_iff.mpr (by
        intro h0; exact hv ((frame w).injective (by simpa using h0)))
      have h3 : 0 < ‖v‖ := norm_pos_iff.mpr hv
      nlinarith [mul_nonneg (neg_nonneg.mpr hC) (sq_nonneg ‖v‖), pow_pos h2 2]
    rw [hE]; exact isCompact_empty
  have hC : 0 < C := not_le.mp hC
  have himg : {w : Alt 3 | IsPositive w ∧ ∀ v : E7,
      C⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2 ∧ ‖frame w v‖ ^ 2 ≤ C * ‖v‖ ^ 2} =
      (fun A : E7 →L[ℝ] E7 => pullAlt A stdPhi) '' metricBdd C := by
    ext w
    constructor
    · rintro ⟨hw, h⟩
      exact ⟨(frame w : E7 →L[ℝ] E7), fun v => h v, (frame_spec hw).symm⟩
    · rintro ⟨A, hA, rfl⟩
      have hinj : Function.Injective A := by
        refine (injective_iff_map_eq_zero A).mpr (fun v hv => ?_)
        have h := (hA v).1
        rw [hv, norm_zero] at h
        have : ‖v‖ ^ 2 ≤ 0 := by
          have := mul_le_mul_of_nonneg_left h hC.le
          rw [← mul_assoc, mul_inv_cancel₀ hC.ne'] at this
          simpa using this
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])
      have hsurj : Function.Surjective A :=
        (LinearMap.injective_iff_surjective (f := (A : E7 →ₗ[ℝ] E7))).mp hinj
      let e : E7 ≃L[ℝ] E7 := ContinuousLinearEquiv.ofBijective A
        (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
      have he : (e : E7 →L[ℝ] E7) = A := rfl
      refine ⟨⟨e, by rw [he]⟩, fun v => ?_⟩
      have := norm_frame_apply_eq e v
      rw [he] at this
      rw [this]; exact hA v
  rw [himg]
  exact (isCompact_metricBdd hC).image (contDiff_pullAlt stdPhi).continuous

/-- **Lemma (the Θ lemma, quadratic estimate, pointwise and uniform on compacts).** For every
compact set `K` of positive forms there are `r > 0` and `C` such that for `w ∈ K` and
`‖η‖, ‖η'‖ ≤ r`: `w + η` is positive and
`‖Q_w(η) - Q_w(η')‖ ≤ C (‖η‖ + ‖η'‖) ‖η - η'‖` (in particular `‖Q_w(η)‖ ≤ C‖η‖²`).
Proof: `K` has a closed thickening `K_{2r}` inside the open positive set
(`IsCompact.exists_cthickening_subset_open`, `isOpen_setOf_isPositive`); `Θ` is `C²` there
(`contDiffOn_Theta`), so `DΘ` is `C`-Lipschitz on the compact convex-in-balls set
(`ContDiffOn.exists_lipschitzOnWith`-type lemma for `fderiv`, on `closedBall w (2r)` which is
convex); then `Q_w(η) - Q_w(η') = Θ(w+η) - Θ(w+η') - DΘ_w(η - η')` and the mean value
inequality `Convex.norm_image_sub_le_of_norm_fderiv_le` applied to `ξ ↦ Θ(w+ξ) - DΘ_w ξ` on the
segment `[η', η]`, whose derivative `DΘ_{w+ξ} - DΘ_w` has norm `≤ C ‖ξ‖ ≤ C (‖η‖+‖η'‖)`. -/
theorem quadratic_estimate {K : Set (Alt 3)} (hK : IsCompact K)
    (hKpos : ∀ w ∈ K, IsPositive w) :
    ∃ r > 0, ∃ C ≥ 0, ∀ w ∈ K, ∀ η η' : Alt 3, ‖η‖ ≤ r → ‖η'‖ ≤ r →
      IsPositive (w + η) ∧
        ‖thetaRem w η - thetaRem w η'‖ ≤ C * (‖η‖ + ‖η'‖) * ‖η - η'‖ := by
  set P : Set (Alt 3) := {w : Alt 3 | IsPositive w} with hPdef
  have hP : IsOpen P := isOpen_setOf_isPositive
  obtain ⟨δ, hδ, hKδ⟩ := hK.exists_cthickening_subset_open hP hKpos
  set K' := cthickening δ K with hK'
  have hK'c : IsCompact K' :=
    Metric.isCompact_of_isClosed_isBounded isClosed_cthickening hK.isBounded.cthickening
  -- smoothness of `Θ` and `DΘ`
  have hΘ : ContDiffOn ℝ 2 Theta P := contDiffOn_Theta.of_le (by norm_cast)
  have hDΘ : ContDiffOn ℝ 1 (fderiv ℝ Theta) P := hΘ.fderiv_of_isOpen hP (by norm_num)
  have hΘd : ∀ x ∈ P, HasFDerivAt Theta (fderiv ℝ Theta x) x := fun x hx =>
    ((hΘ.contDiffAt (hP.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  have hloc : LocallyLipschitzOn K' (fderiv ℝ Theta) := by
    intro x hx
    obtain ⟨L, t, ht, hl⟩ := (hDΘ.contDiffAt (hP.mem_nhds (hKδ hx))).exists_lipschitzOnWith
    exact ⟨L, t, nhdsWithin_le_nhds ht, hl⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact hK'c
  set M : ℝ := (L : ℝ) with hM
  have hM0 : 0 ≤ M := L.2
  refine ⟨δ, hδ, M, hM0, fun w hw η η' hη hη' => ?_⟩
  have hball : ∀ ξ : Alt 3, ‖ξ‖ ≤ δ → w + ξ ∈ K' := by
    intro ξ hξ
    refine mem_cthickening_of_dist_le (w + ξ) w δ K hw ?_
    rwa [dist_eq_norm, add_sub_cancel_left]
  have hpos : ∀ ξ : Alt 3, ‖ξ‖ ≤ δ → w + ξ ∈ P := fun ξ hξ => hKδ (hball ξ hξ)
  refine ⟨hpos η hη, ?_⟩
  -- Lipschitz bound of `DΘ` along the ball
  have hlip : ∀ ξ : Alt 3, ‖ξ‖ ≤ δ → ‖fderiv ℝ Theta (w + ξ) - fderiv ℝ Theta w‖ ≤ M * ‖ξ‖ := by
    intro ξ hξ
    have := hL.dist_le_mul (w + ξ) (hball ξ hξ) w (self_subset_cthickening K hw)
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at this
    simpa using this
  -- mean value inequality for `ξ ↦ Θ(w+ξ) - DΘ_w ξ` on the segment `[η', η]`
  set h : Alt 3 → Alt 4 := fun ξ => Theta (w + ξ) - fderiv ℝ Theta w ξ with hh
  have hseg : segment ℝ η' η ⊆ closedBall (0 : Alt 3) δ :=
    (convex_closedBall (0 : Alt 3) δ).segment_subset (by simpa using hη') (by simpa using hη)
  have hderiv : ∀ ξ ∈ segment ℝ η' η, HasFDerivWithinAt h
      (fderiv ℝ Theta (w + ξ) - fderiv ℝ Theta w) (segment ℝ η' η) ξ := by
    intro ξ hξ
    have hξδ : ‖ξ‖ ≤ δ := by simpa using hseg hξ
    have h1 : HasFDerivAt (fun ξ : Alt 3 => Theta (w + ξ)) (fderiv ℝ Theta (w + ξ)) ξ := by
      have := (hΘd (w + ξ) (hpos ξ hξδ)).comp ξ ((hasFDerivAt_id ξ).const_add w)
      rw [ContinuousLinearMap.comp_id] at this
      exact this
    exact (h1.sub (fderiv ℝ Theta w).hasFDerivAt).hasFDerivWithinAt
  have hbound : ∀ ξ ∈ segment ℝ η' η,
      ‖fderiv ℝ Theta (w + ξ) - fderiv ℝ Theta w‖ ≤ M * (‖η‖ + ‖η'‖) := by
    intro ξ hξ
    have hξδ : ‖ξ‖ ≤ δ := by simpa using hseg hξ
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hξ
    calc _ ≤ M * ‖a • η' + b • η‖ := hlip _ hξδ
      _ ≤ M * (‖η‖ + ‖η'‖) := by
        apply mul_le_mul_of_nonneg_left _ hM0
        calc ‖a • η' + b • η‖ ≤ ‖a • η'‖ + ‖b • η‖ := norm_add_le _ _
          _ = a * ‖η'‖ + b * ‖η‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
          _ ≤ ‖η‖ + ‖η'‖ := by nlinarith [norm_nonneg η, norm_nonneg η']
  have hmv := (convex_segment η' η).norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbound
    (left_mem_segment ℝ η' η) (right_mem_segment ℝ η' η)
  have e : thetaRem w η - thetaRem w η' = h η - h η' := by
    simp only [thetaRem, hh]; abel
  rw [e]
  calc ‖h η - h η'‖ ≤ M * (‖η‖ + ‖η'‖) * ‖η - η'‖ := hmv
    _ = _ := rfl

end Existence
end EinsteinSmallDiameter
