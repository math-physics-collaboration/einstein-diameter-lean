import TauCeti.Analysis.Calculus.DifferentialForm.CylinderHomotopy
import TauCeti.Analysis.Calculus.ContDiff.ContinuousAlternatingMap
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-!
# Partial radial primitive of a closed 2-form (helper of `exists_modelConnection`)

For a smooth 2-form `G` on `V x W` that is closed on `{||X|| < r}` and odd under `(n, X) -> (n, -X)` there
is the primitive `A(n, X)(v) = int_0^1 G(n, tX)((0, X), (v1, t v2)) dt` (the cylinder homotopy of Tau Ceti applied
to the pull-back of `G` by `(p, t) -> (p1, t p2)`): smooth, radial (`A(p)(0, p2) = 0`), odd, with `dA = G`
(`primA_deriv`, coordinates `fderiv A p u v - fderiv A p v u = G p ![u, v]`).
-/

open scoped ContDiff
open TauCeti Set

namespace NPD6

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- the homotopy `(p, t) ↦ (p.1, t • p.2)` -/
def Hm (q : (V × W) × ℝ) : V × W := (q.1.1, q.2 • q.1.2)

/-- its derivative -/
noncomputable def Hlin (q : (V × W) × ℝ) : ((V × W) × ℝ) →L[ℝ] (V × W) :=
  ((ContinuousLinearMap.fst ℝ V W).comp (ContinuousLinearMap.fst ℝ (V × W) ℝ)).prod
    (q.2 • ((ContinuousLinearMap.snd ℝ V W).comp (ContinuousLinearMap.fst ℝ (V × W) ℝ)) +
      (ContinuousLinearMap.snd ℝ (V × W) ℝ).smulRight q.1.2)

theorem hasFDerivAt_Hm (q : (V × W) × ℝ) : HasFDerivAt Hm (Hlin q) q := by
  unfold Hm Hlin
  refine HasFDerivAt.prodMk ?_ ?_
  · exact (ContinuousLinearMap.fst ℝ V W).hasFDerivAt.comp q (ContinuousLinearMap.fst ℝ (V × W) ℝ).hasFDerivAt
  · have h1 : HasFDerivAt (fun q : (V × W) × ℝ => q.2) (ContinuousLinearMap.snd ℝ (V × W) ℝ) q :=
      (ContinuousLinearMap.snd ℝ (V × W) ℝ).hasFDerivAt
    have h2 : HasFDerivAt (fun q : (V × W) × ℝ => q.1.2)
        ((ContinuousLinearMap.snd ℝ V W).comp (ContinuousLinearMap.fst ℝ (V × W) ℝ)) q :=
      (ContinuousLinearMap.snd ℝ V W).hasFDerivAt.comp q (ContinuousLinearMap.fst ℝ (V × W) ℝ).hasFDerivAt
    have := h1.smul h2
    convert this using 1

theorem contDiff_Hm : ContDiff ℝ ∞ (Hm : (V × W) × ℝ → V × W) := by
  unfold Hm; fun_prop

theorem contDiff_Hlin : ContDiff ℝ ∞ (Hlin : (V × W) × ℝ → _) := by
  have h2 : ContDiff ℝ ∞ (fun q : (V × W) × ℝ =>
      (q.2 • ((ContinuousLinearMap.snd ℝ V W).comp (ContinuousLinearMap.fst ℝ (V × W) ℝ)) +
      (ContinuousLinearMap.snd ℝ (V × W) ℝ).smulRight q.1.2 : ((V × W) × ℝ) →L[ℝ] W)) := by
    refine ContDiff.add (contDiff_snd.smul contDiff_const) ?_
    have : ContDiff ℝ ∞ ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ ((V × W) × ℝ) W) (ContinuousLinearMap.snd ℝ (V × W) ℝ)) :=
      ContinuousLinearMap.contDiff _
    exact this.comp (contDiff_snd.comp contDiff_fst)
  have := (ContinuousLinearMap.prodL (𝕜 := ℝ) (S := ℝ) (E := (V × W) × ℝ) (F := V) (G := W)).contDiff.comp
    ((contDiff_const (c := ((ContinuousLinearMap.fst ℝ V W).comp (ContinuousLinearMap.fst ℝ (V × W) ℝ)))).prodMk h2)
  exact this


variable (G : V × W → (V × W) [⋀^Fin 2]→L[ℝ] ℝ)

/-- the pull-back of `G` by the homotopy -/
noncomputable def omg (q : (V × W) × ℝ) : ((V × W) × ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
  (G (Hm q)).compContinuousLinearMap (Hlin q)

variable {G}

theorem contDiff_omg (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (omg G) := by
  have h := ((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM (𝕜 := ℝ) (E := (V × W) × ℝ) (F := V × W)
    (G := ℝ) (ι := Fin 2) ∞).comp contDiff_Hlin).clm_apply (hG.comp contDiff_Hm)
  exact h

theorem omg_apply (q : (V × W) × ℝ) (a b : (V × W) × ℝ) :
    omg G q ![a, b] = G (Hm q) ![Hlin q a, Hlin q b] := by
  simp only [omg, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i; fin_cases i <;> rfl


/-- the ball region -/
def sBall (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (r : ℝ) : Set (V × W) := {p | ‖p.2‖ < r}

theorem isOpen_sBall (r : ℝ) : IsOpen (sBall V W r) :=
  isOpen_lt (continuous_norm.comp continuous_snd) continuous_const

theorem convex_sBall (r : ℝ) : Convex ℝ (sBall V W r) := by
  have := (convex_ball (0 : W) r).linear_preimage (LinearMap.snd ℝ V W)
  convert this using 1
  ext p; simp [sBall]

theorem omg_closed (hG : ContDiff ℝ ∞ G) {r : ℝ} (hcl : ∀ p ∈ sBall V W r, extDeriv G p = 0)
    (q : (V × W) × ℝ) (hq : q ∈ sBall V W r ×ˢ Icc (0 : ℝ) 1) :
    extDerivWithin (omg G) (sBall V W r ×ˢ Icc (0 : ℝ) 1) q = 0 := by
  have hU : UniqueDiffOn ℝ (sBall V W r ×ˢ Icc (0 : ℝ) 1) :=
    (isOpen_sBall r).uniqueDiffOn.prod uniqueDiffOn_Icc_zero_one
  have hmaps : MapsTo Hm (sBall V W r ×ˢ Icc (0 : ℝ) 1) (sBall V W r) := by
    rintro ⟨p, t⟩ ⟨hp, ht⟩
    simp only [sBall, Hm, Set.mem_ofPred_eq, norm_smul] at hp ⊢
    have h0 : 0 ≤ ‖p.2‖ := norm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [ht.2, ht.1]
  have hxc : q ∈ closure (interior (sBall V W r ×ˢ Icc (0 : ℝ) 1)) := by
    rw [interior_prod_eq, (isOpen_sBall r).interior_eq, interior_Icc, closure_prod_eq, closure_Ioo zero_ne_one]
    exact ⟨subset_closure hq.1, hq.2⟩
  have hGd : DifferentiableWithinAt ℝ G (sBall V W r) (Hm q) :=
    ((hG.differentiable (by simp)) _).differentiableWithinAt
  have key := extDerivWithin_pullback (r := ∞) (f := Hm) (s := sBall V W r ×ˢ Icc (0 : ℝ) 1) hGd
    (contDiff_Hm.contDiffWithinAt) (by simp [minSmoothness_of_isRCLikeNormedField]) hU hxc hq hmaps
  have hfd : ∀ x ∈ sBall V W r ×ˢ Icc (0 : ℝ) 1, fderivWithin ℝ Hm (sBall V W r ×ˢ Icc (0 : ℝ) 1) x = Hlin x :=
    fun x hx => ((hasFDerivAt_Hm x).hasFDerivWithinAt).fderivWithin (hU x hx)
  have e : EqOn (fun x => (G (Hm x)).compContinuousLinearMap (fderivWithin ℝ Hm (sBall V W r ×ˢ Icc (0 : ℝ) 1) x))
      (omg G) (sBall V W r ×ˢ Icc (0 : ℝ) 1) := fun x hx => by simp only [hfd x hx, omg]
  rw [extDerivWithin_congr' e hq] at key
  rw [key, extDerivWithin_of_isOpen (isOpen_sBall r) (hmaps hq), hcl _ (hmaps hq)]
  ext; simp


/-- the cylinder homotopy of `omg G` read as a 1-form (a continuous linear map) -/
noncomputable def primA (G : V × W → (V × W) [⋀^Fin 2]→L[ℝ] ℝ) (p : V × W) : (V × W) →L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V × W) (F := ℝ) (0 : Fin 1)).symm (cylinderHomotopy (omg G) p)

theorem primA_apply (p v : V × W) : primA G p v = cylinderHomotopy (omg G) p (fun _ => v) := by
  simp [primA]

theorem primA_integral (hG : ContDiff ℝ ∞ G) (p v : V × W) :
    primA G p v = ∫ t in (0 : ℝ)..1, G (p.1, t • p.2) ![((0 : V), p.2), (v.1, t • v.2)] := by
  rw [primA_apply, cylinderHomotopy_apply_apply]
  · refine intervalIntegral.integral_congr fun t _ => ?_
    have e : (Fin.cons ((0 : V × W), (1 : ℝ)) (fun i : Fin 1 => ((fun _ : Fin 1 => v) i, (0 : ℝ))) :
        Fin 2 → (V × W) × ℝ) = ![((0 : V × W), (1 : ℝ)), (v, 0)] := by
      funext i; fin_cases i <;> rfl
    rw [e]
    refine (omg_apply (G := G) (p, t) _ _).trans ?_
    have h1 : Hlin (p, t) ((0 : V × W), (1 : ℝ)) = ((0 : V), p.2) := by simp [Hlin]
    have h2 : Hlin (p, t) (v, (0 : ℝ)) = (v.1, t • v.2) := by simp [Hlin]
    rw [h1, h2]; rfl
  · exact ((contDiff_omg hG).continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _


theorem omg_inl (p : V × W) (t : ℝ) (u v : V × W) :
    (omg G (p, t)).compContinuousLinearMap (ContinuousLinearMap.inl ℝ (V × W) ℝ) ![u, v] =
      G (p.1, t • p.2) ![(u.1, t • u.2), (v.1, t • v.2)] := by
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have e : (⇑(ContinuousLinearMap.inl ℝ (V × W) ℝ) ∘ ![u, v]) = ![(u, (0 : ℝ)), (v, 0)] := by
    funext i; fin_cases i <;> rfl
  rw [e]
  refine (omg_apply (G := G) (p, t) _ _).trans ?_
  have h1 : Hlin (p, t) (u, (0 : ℝ)) = (u.1, t • u.2) := by simp [Hlin]
  have h2 : Hlin (p, t) (v, (0 : ℝ)) = (v.1, t • v.2) := by simp [Hlin]
  rw [h1, h2]; rfl

theorem primA_contDiffOn (hG : ContDiff ℝ ∞ G) (r : ℝ) : ContDiffOn ℝ ∞ (primA G) (sBall V W r) := by
  have h := Convex.contDiffOn_cylinderHomotopy (convex_sBall (V := V) (W := W) r)
    (isOpen_sBall r).uniqueDiffOn (r := ⊤) (contDiff_omg hG).contDiffOn
  exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V × W) (F := ℝ) (0 : Fin 1)).symm.contDiff.comp_contDiffOn h

theorem primA_radial (hG : ContDiff ℝ ∞ G) (p : V × W) : primA G p (0, p.2) = 0 := by
  rw [primA_integral hG]
  have : ∀ t : ℝ, G (p.1, t • p.2) ![((0 : V), p.2), ((0 : V), t • p.2)] = 0 := by
    intro t
    have h1 := (G (p.1, t • p.2)).map_update_smul ![((0 : V), p.2), ((0 : V), p.2)] 1 t ((0 : V), p.2)
    have h2 : Function.update ![((0 : V), p.2), ((0 : V), p.2)] 1 (t • ((0 : V), p.2)) =
        ![((0 : V), p.2), ((0 : V), t • p.2)] := by
      funext i; fin_cases i <;> simp
    have h3 : Function.update ![((0 : V), p.2), ((0 : V), p.2)] 1 ((0 : V), p.2) =
        ![((0 : V), p.2), ((0 : V), p.2)] := by
      funext i; fin_cases i <;> simp
    have h4 := (G (p.1, t • p.2)).map_eq_zero_of_not_injective ![((0 : V), p.2), ((0 : V), p.2)]
      (by intro h; have := @h 0 1 rfl; simp at this)
    rw [h3, h4] at h1
    rw [h2] at h1
    simpa using h1
  simp [this]


theorem primA_odd (hG : ContDiff ℝ ∞ G) {r : ℝ}
    (hodd : ∀ p ∈ sBall V W r, ∀ w z : V × W, G (p.1, -p.2) ![(w.1, -w.2), (z.1, -z.2)] = - G p ![w, z])
    (p : V × W) (hp : p ∈ sBall V W r) (w : V × W) :
    primA G (p.1, -p.2) (w.1, -w.2) = - primA G p w := by
  rw [primA_integral hG, primA_integral hG, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  have hq : (p.1, t • p.2) ∈ sBall V W r := by
    simp only [sBall, Set.mem_ofPred_eq, norm_smul] at hp ⊢
    rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [ht.2, ht.1, norm_nonneg p.2]
  have := hodd _ hq ((0 : V), p.2) (w.1, t • w.2)
  simp only [smul_neg] at *
  simpa using this

theorem primA_deriv (hG : ContDiff ℝ ∞ G) {r : ℝ} (hcl : ∀ p ∈ sBall V W r, extDeriv G p = 0)
    (hodd : ∀ p ∈ sBall V W r, ∀ w z : V × W, G (p.1, -p.2) ![(w.1, -w.2), (z.1, -z.2)] = - G p ![w, z])
    (p : V × W) (hp : p ∈ sBall V W r) (u v : V × W) :
    fderiv ℝ (primA G) p u v - fderiv ℝ (primA G) p v u = G p ![u, v] := by
  have hU := (isOpen_sBall (V := V) (W := W) r)
  have hα : ContDiffOn ℝ ∞ (cylinderHomotopy (omg G)) (sBall V W r) :=
    Convex.contDiffOn_cylinderHomotopy (convex_sBall (V := V) (W := W) r)
      hU.uniqueDiffOn (r := ⊤) (contDiff_omg hG).contDiffOn
  have hαd : DifferentiableAt ℝ (cylinderHomotopy (omg G)) p :=
    (hα.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have hA : ∀ x y : V × W, fderiv ℝ (primA G) p x y = fderiv ℝ (cylinderHomotopy (omg G)) p x (fun _ => y) := by
    intro x y
    have : primA G = (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V × W) (F := ℝ) (0 : Fin 1)).symm ∘
        cylinderHomotopy (omg G) := rfl
    set Φ := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V × W) (F := ℝ) (0 : Fin 1)).symm with hΦ
    have h := (Φ.toContinuousLinearEquiv.hasFDerivAt (x := cylinderHomotopy (omg G) p)).comp p hαd.hasFDerivAt
    have h' : HasFDerivAt (Φ ∘ cylinderHomotopy (omg G)) _ p := h
    rw [this, h'.fderiv]
    simp [hΦ]
  have hd : extDeriv (cylinderHomotopy (omg G)) p ![u, v] = G p ![u, v] := by
    have h := Convex.extDerivWithin_cylinderHomotopy (convex_sBall (V := V) (W := W) r)
      hU.uniqueDiffOn ((contDiff_omg hG).of_le (by simp)).contDiffOn (omg_closed hG hcl) hp
    rw [extDerivWithin_of_isOpen hU hp] at h
    rw [h]
    simp only [ContinuousAlternatingMap.sub_apply]
    rw [omg_inl, omg_inl]
    have hr : 0 < r := lt_of_le_of_lt (norm_nonneg p.2) hp
    have h0 := hodd (p.1, 0) (by simpa [sBall] using hr) (u.1, 0) (v.1, 0)
    simp only [neg_zero] at h0
    simp only [one_smul, zero_smul]
    have : G (p.1, 0) ![(u.1, 0), (v.1, 0)] = 0 := by linarith
    rw [this]; simp
  rw [hA, hA, ← extDeriv_apply_pair]
  exact hd

end NPD6
