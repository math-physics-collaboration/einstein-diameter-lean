import EinsteinSmallDiameter.Approx.DiamBulkAux2
import EinsteinSmallDiameter.Construction.NearPlaneHard1Aux2
import EinsteinSmallDiameter.Approx.Maps

/-!
# Helpers for the lemma B3 `bulk_move_dist`

* `dbm_curve_dist`: length bound on an interval `[a, b]` for a `C¹` curve of `g_φ`-speed `≤ Λ`;
* `dbm_horizontal`: rotation correction: for a smooth local lift `A` of a base curve there is a `C¹` curve `ρ` over the same
  base curve with `θ̃(ρ') = 0` (`ρ = rot_{c₀ + α} A`, `α' = -g_s⁻¹ A^*θ`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Set MeasureTheory

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- Length bound on an interval `[a, b]`. -/
theorem dbm_curve_dist (D : G2Datum) (c : ℝ → D.M) (a b Λ : ℝ) (hab : a ≤ b) (hΛ : 0 ≤ Λ)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘₇ 1 c (Icc a b))
    (hsp : ∀ t ∈ Ioo a b, Assembly.formInner (atPoint D.φ (c t)) (mfderiv 𝓘(ℝ, ℝ) 𝓘₇ c t 1)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘₇ c t 1) ≤ Λ ^ 2) :
    riemannianEDist 𝓘₇ (TauCeti.WithMetric.toWithMetric (Assembly.formMetric D) (c a))
      (TauCeti.WithMetric.toWithMetric (Assembly.formMetric D) (c b)) ≤ ENNReal.ofReal (Λ * (b - a)) := by
  set g := Assembly.formMetric D with hg
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘₇ 1 (fun t ↦ TauCeti.WithMetric.toWithMetric g (c t)) (Icc a b) :=
    (TauCeti.WithMetric.contMDiff_toWithMetric (g := g) (k := 1)).comp_contMDiffOn hc
  refine (riemannianEDist_le_pathELength hsm rfl rfl hab).trans ?_
  rw [pathELength_eq_lintegral_mfderiv_Ioo]
  calc ∫⁻ t in Ioo a b, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (fun t ↦ TauCeti.WithMetric.toWithMetric g (c t)) t 1‖ₑ
      ≤ ∫⁻ t in Ioo a b, ENNReal.ofReal Λ := by
        refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
        have hnorm := Bundle.ContMDiffRiemannianMetric.norm_curveVelocity_toWithMetric g (γ := c) t
        have hcv1 : TauCeti.Manifold.curveVelocity 𝓘₇ c t = mfderiv 𝓘(ℝ, ℝ) 𝓘₇ c t 1 :=
          TauCeti.Manifold.curveVelocity_apply
        have hcv2 : TauCeti.Manifold.curveVelocity 𝓘₇ (TauCeti.WithMetric.toWithMetric g ∘ c) t =
            mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (fun t ↦ TauCeti.WithMetric.toWithMetric g (c t)) t 1 :=
          TauCeti.Manifold.curveVelocity_apply
        rw [hcv1] at hnorm
        rw [hcv2] at hnorm
        rw [← ofReal_norm, hnorm]
        refine ENNReal.ofReal_le_ofReal ?_
        refine (Real.sqrt_le_sqrt ?_).trans (Real.sqrt_sq hΛ).le
        exact hsp t ht
    _ = ENNReal.ofReal (Λ * (b - a)) := by
        rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul hΛ]


section PartA
variable {P : Params} {F' : TauCeti.SmoothForm 𝓘(ℝ, E6) HcircOpens ℝ 2} (D : BulkDatum P F')

theorem dbm_rot_smooth1 (q' : D.P) : ContMDiff 𝓘(ℝ, ℝ) 𝓘₇ ∞ (fun r : ℝ => D.rot r q') :=
  D.rot_smooth_joint.comp (f := fun r : ℝ => (r, q')) (contMDiff_id.prodMk contMDiff_const)

theorem dbm_rotVel (q : D.P) (a : ℝ) :
    D.θ.val (D.rot a q) ![mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (fun r => D.rot r q) a 1] = P.gs := by
  set g : ℝ → D.P := fun r => D.rot r q with hg
  have key : ∀ (γ : ℝ → D.P) (a b : ℝ), a = b →
      (TauCeti.Manifold.curveVelocity 𝓘₇ γ a : E7) = (TauCeti.Manifold.curveVelocity 𝓘₇ γ b : E7) := by
    intro γ a b h; subst h; rfl
  have e2 := TauCeti.Manifold.curveVelocity_comp_add_right 𝓘₇ g 0 a
  have e2' : (TauCeti.Manifold.curveVelocity 𝓘₇ g a : E7) =
      (TauCeti.Manifold.curveVelocity 𝓘₇ (fun s => g (s + a)) 0 : E7) :=
    ((key g (0 + a) a (zero_add a)).symm.trans (e2.symm))
  have e3 : (fun s => g (s + a)) = (fun r : ℝ => D.rot r (D.rot a q)) := by
    funext s
    simp only [g]
    rw [← D.rot_add]
  have e4 : (TauCeti.Manifold.curveVelocity 𝓘₇ g a : E7) = mfderiv 𝓘(ℝ, ℝ) 𝓘₇ g a 1 :=
    TauCeti.Manifold.curveVelocity_apply
  have e5 : (TauCeti.Manifold.curveVelocity 𝓘₇ (fun r : ℝ => D.rot r (D.rot a q)) 0 : E7) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (fun r : ℝ => D.rot r (D.rot a q)) 0 1 :=
    TauCeti.Manifold.curveVelocity_apply
  have e6 : mfderiv 𝓘(ℝ, ℝ) 𝓘₇ g a 1 = mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (fun r : ℝ => D.rot r (D.rot a q)) 0 1 := by
    rw [← e4, e2', e3, e5]
  rw [e6]
  exact D.θ_generator (D.rot a q)


theorem dbm_rotJ_fst (q : D.P) (a : ℝ) :
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘₇) 𝓘₇ (fun x : ℝ × D.P => D.rot x.1 x.2) (a, q) ((1 : ℝ), (0 : E7)) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (fun r => D.rot r q) a 1 := by
  have hJ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘₇) 𝓘₇ ∞ (fun x : ℝ × D.P => D.rot x.1 x.2) := D.rot_smooth_joint
  have hκ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘₇) (fun r : ℝ => (r, q)) a :=
    (contMDiff_id.prodMk contMDiff_const (n := ∞)).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ).prod 𝓘₇) (I'' := 𝓘₇) a
    ((hJ.mdifferentiableAt (by simp)) : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘₇) 𝓘₇ (fun x : ℝ × D.P => D.rot x.1 x.2) (a, q)) hκ
  have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘₇) (fun r : ℝ => (r, q)) a = (ContinuousLinearMap.id ℝ ℝ).prod 0 := by
    have := mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘₇) (f := id) (g := fun _ : ℝ => q) (x := a)
      (mdifferentiableAt_id) mdifferentiableAt_const
    rw [mfderiv_id, mfderiv_const] at this
    exact this
  have h3 := congrArg (fun L => L (1 : ℝ)) h1
  simp only [ContinuousLinearMap.comp_apply] at h3
  rw [h2] at h3
  exact h3.symm


theorem dbm_rotJ_snd (q : D.P) (a : ℝ) (w : E7) :
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘₇) 𝓘₇ (fun x : ℝ × D.P => D.rot x.1 x.2) (a, q) ((0 : ℝ), w) =
      mfderiv 𝓘₇ 𝓘₇ (D.rot a) q w := by
  have hJ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘₇) 𝓘₇ ∞ (fun x : ℝ × D.P => D.rot x.1 x.2) := D.rot_smooth_joint
  have hκ : MDifferentiableAt 𝓘₇ (𝓘(ℝ, ℝ).prod 𝓘₇) (fun q' : D.P => (a, q')) q :=
    (contMDiff_const.prodMk contMDiff_id (n := ∞)).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp (I := 𝓘₇) (I' := 𝓘(ℝ, ℝ).prod 𝓘₇) (I'' := 𝓘₇) q
    ((hJ.mdifferentiableAt (by simp)) : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘₇) 𝓘₇ (fun x : ℝ × D.P => D.rot x.1 x.2) (a, q)) hκ
  have h2 : mfderiv 𝓘₇ (𝓘(ℝ, ℝ).prod 𝓘₇) (fun q' : D.P => (a, q')) q = (0 : E7 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E7) := by
    have := mfderiv_prodMk (I := 𝓘₇) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘₇) (f := fun _ : D.P => a) (g := id) (x := q)
      mdifferentiableAt_const (mdifferentiableAt_id)
    rw [mfderiv_id, mfderiv_const] at this
    exact this
  have h3 := congrArg (fun L => L w) h1
  simp only [ContinuousLinearMap.comp_apply] at h3
  rw [h2] at h3
  exact h3.symm

theorem dbm_theta_rot (q : D.P) (a : ℝ) (w : E7) :
    D.θ.val (D.rot a q) ![mfderiv 𝓘₇ 𝓘₇ (D.rot a) q w] = D.θ.val q ![w] := by
  have h := congrArg (fun φ : TauCeti.SmoothForm 𝓘₇ D.P ℝ 1 => φ.val q ![w]) (D.θ_rot a)
  have h2 : (TauCeti.SmoothForm.mpullback (D.rot a) (D.rot_smooth a) D.θ).val q ![w] =
      D.θ.val (D.rot a q) ![mfderiv 𝓘₇ 𝓘₇ (D.rot a) q w] :=
    TauCeti.SmoothForm.mpullback_apply_one (D.rot a) (D.rot_smooth a) D.θ q w
  exact h2.symm.trans h


theorem dbm_alt1_add (u : Existence.Alt 1) (x y : E7) : u ![x + y] = u ![x] + u ![y] := by
  have key : ∀ x : E7, u ![x] = (ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1)).symm u x := by
    intro x
    have h := (ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1)).apply_symm_apply u
    conv_lhs => rw [← h]
    rfl
  rw [key, key, key, map_add]

theorem dbm_horizontal {B : Set ℝ} (hBo : IsOpen B) (hBc : OrdConnected B) (A : ℝ → D.P)
    (hA : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘₇ ∞ A B) (G : ℝ → ℝ) (hG : ContinuousOn G B)
    (hGv : ∀ u ∈ B, G u = D.θ.val (A u) ![mfderiv 𝓘(ℝ, ℝ) 𝓘₇ A u 1]) {a : ℝ} (ha : a ∈ B) (c0 : ℝ) :
    ∃ ρ : ℝ → D.P, ρ a = D.rot c0 (A a) ∧ (∀ u, D.proj (ρ u) = D.proj (A u)) ∧
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘₇ 1 ρ B ∧
      ∀ u ∈ B, D.θ.val (ρ u) ![mfderiv 𝓘(ℝ, ℝ) 𝓘₇ ρ u 1] = 0 := by
  have hgs : P.gs ≠ 0 := P.gs_pos.ne'
  set α : ℝ → ℝ := fun u => -(P.gs)⁻¹ * ∫ s in a..u, G s with hα
  have hα' : ∀ u ∈ B, HasDerivAt α (-(P.gs)⁻¹ * G u) u := by
    intro u hu
    have hint : IntervalIntegrable G MeasureTheory.volume a u :=
      (hG.mono (hBc.uIcc_subset ha hu)).intervalIntegrable
    have hm : StronglyMeasurableAtFilter G (nhds u) MeasureTheory.volume :=
      hG.stronglyMeasurableAtFilter hBo u hu
    have hc : ContinuousAt G u := hG.continuousAt (hBo.mem_nhds hu)
    exact (intervalIntegral.integral_hasDerivAt_right hint hm hc).const_mul (-(P.gs)⁻¹)
  refine ⟨fun u => D.rot (c0 + α u) (A u), ?_, fun u => D.proj_rot _ _, ?_, ?_⟩
  · simp [hα, intervalIntegral.integral_same]
  · have hαc : ContDiffOn ℝ 1 (fun u => c0 + α u) B := by
      have h1 : DifferentiableOn ℝ (fun u => c0 + α u) B := fun u hu =>
        ((hα' u hu).const_add c0).differentiableAt.differentiableWithinAt
      have h2 : ContDiffOn ℝ 0 (deriv fun u => c0 + α u) B := by
        have : Set.EqOn (deriv fun u => c0 + α u) (fun u => -(P.gs)⁻¹ * G u) B :=
          fun u hu => ((hα' u hu).const_add c0).deriv
        exact contDiffOn_zero.2 ((continuousOn_const.mul hG).congr this)
      exact (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) hBo).2 ⟨h1, fun h => by simp at h, h2⟩
    have hψ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘₇) 1 (fun u => (c0 + α u, A u)) B :=
      (hαc.contMDiffOn).prodMk (hA.of_le (by simp))
    exact (D.rot_smooth_joint.of_le (by simp)).comp_contMDiffOn hψ
  · intro u hu
    have hAm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘₇ A u :=
      ((hA.contMDiffAt (hBo.mem_nhds hu)).mdifferentiableAt (by simp))
    have hαd : HasDerivAt (fun r => c0 + α r) (-(P.gs)⁻¹ * G u) u := (hα' u hu).const_add c0
    have hαm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r => c0 + α r) u :=
      hαd.differentiableAt.mdifferentiableAt
    have hαf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r => c0 + α r) u 1 = -(P.gs)⁻¹ * G u := by
      rw [mfderiv_eq_fderiv, hαd.hasFDerivAt.fderiv]; exact one_smul ℝ _
    have hψm : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘₇) (fun r => (c0 + α r, A r)) u := hαm.prodMk hAm
    have hrm : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘₇) 𝓘₇ (fun x : ℝ × D.P => D.rot x.1 x.2) (c0 + α u, A u) :=
      (D.rot_smooth_joint.mdifferentiableAt (by simp))
    have h1 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ).prod 𝓘₇) (I'' := 𝓘₇) u hrm hψm
    have h2 := mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘₇) hαm hAm
    have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (fun r => D.rot (c0 + α r) (A r)) u 1 =
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘₇) 𝓘₇ (fun x : ℝ × D.P => D.rot x.1 x.2) (c0 + α u, A u)
          (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘₇) (fun r => (c0 + α r, A r)) u 1) :=
      congrArg (fun L => L (1 : ℝ)) h1
    rw [h2] at h3
    obtain ⟨A', hA'⟩ : ∃ A' : E7, A' = mfderiv 𝓘(ℝ, ℝ) 𝓘₇ A u 1 := ⟨_, rfl⟩
    have h4 : ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r => c0 + α r) u).prod (mfderiv 𝓘(ℝ, ℝ) 𝓘₇ A u)) 1 =
        ((-(P.gs)⁻¹ * G u) • ((1 : ℝ), (0 : E7)) + ((0 : ℝ), A')) := by
      rw [ContinuousLinearMap.prod_apply, hαf, hA']
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one, mul_zero, add_zero]
        try rfl
      · have z : ∀ x : E7, x = 0 + x := fun x => (zero_add x).symm
        simp only [Prod.snd_add, Prod.smul_snd, smul_zero]
        exact z _
    have h5 := h3.trans (congrArg (fun v : ℝ × E7 => mfderiv (𝓘(ℝ, ℝ).prod 𝓘₇) 𝓘₇
      (fun x : ℝ × D.P => D.rot x.1 x.2) (c0 + α u, A u) v) h4)
    erw [map_add, map_smul, dbm_rotJ_fst, dbm_rotJ_snd] at h5
    have hG' : G u = D.θ.val (A u) ![A'] := by rw [hGv u hu, hA']
    have t1 : D.θ.val (D.rot (c0 + α u) (A u)) ![mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (fun r => D.rot r (A u)) (c0 + α u) 1] = P.gs :=
      dbm_rotVel D (A u) (c0 + α u)
    have t2 : D.θ.val (D.rot (c0 + α u) (A u)) ![mfderiv 𝓘₇ 𝓘₇ (D.rot (c0 + α u)) (A u) A'] = G u :=
      (dbm_theta_rot D (A u) (c0 + α u) A').trans hG'.symm
    rw [h5]
    refine (dbm_alt1_add (D.θ.val (D.rot (c0 + α u) (A u))) _ _).trans ?_
    refine (congrArg (fun x => x + D.θ.val (D.rot (c0 + α u) (A u)) ![mfderiv 𝓘₇ 𝓘₇ (D.rot (c0 + α u)) (A u) A'])
      (BulkTorsion.bt_alt1_smul (D.θ.val (D.rot (c0 + α u) (A u))) (-(P.gs)⁻¹ * G u) _)).trans ?_
    erw [t1, t2]
    field_simp
    ring

end PartA

/-- Relation "one can lift from `Φ a` to `Φ b` at cost `Λ (b - a)`". -/
def DbmRel (I : ConstructionInput) (D' : G2Datum) (f : BulkCover I.D → D'.M) (Λ : ℝ) (Φ : ℝ → H)
    (a b : ℝ) : Prop :=
  ∀ p : BulkCover I.D, bulkProj I.D p = Φ a → ∃ p' : BulkCover I.D, bulkProj I.D p' = Φ b ∧
    riemannianEDist 𝓘₇ (TauCeti.WithMetric.toWithMetric (Assembly.formMetric D') (f p))
      (TauCeti.WithMetric.toWithMetric (Assembly.formMetric D') (f p')) ≤ ENNReal.ofReal (Λ * (b - a))

theorem dbm_local (I : ConstructionInput) (D' : G2Datum) (f : BulkCover I.D → D'.M)
    (hf : ContMDiff 𝓘₇ 𝓘₇ ∞ f) (Λ : ℝ) (hΛ : 0 ≤ Λ) (Φ : ℝ → H)
    (hΦ : ContDiff ℝ ∞ (fun s => toE6 (Φ s)))
    (hr : ∀ s ∈ Icc (0 : ℝ) 1, I.P.R < rmin I.P.L2 I.P.L3 I.P.LT (Φ s))
    (hsp : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : BulkCover I.D, bulkProj I.D p = Φ s → ∀ v : E7,
        atPoint (thetaCover I.D).val p ![v] = 0 →
        mfderiv 𝓘₇ 𝓘(ℝ, E6) I.D.proj p.1 v = fderiv ℝ (fun s => toE6 (Φ s)) s 1 →
        Assembly.formInner (atPoint D'.φ (f p)) (mfderiv 𝓘₇ 𝓘₇ f p v) (mfderiv 𝓘₇ 𝓘₇ f p v) ≤ Λ ^ 2)
    (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ∃ ε > 0, ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → |a - τ| < ε → |b - τ| < ε → a ≤ b →
      DbmRel I D' f Λ Φ a b := by
  have hΦc : Continuous Φ := by
    have e : Φ = toE6.symm ∘ (fun s => toE6 (Φ s)) := by funext s; simp
    rw [e]; exact continuous_toE6_symm.comp hΦ.continuous
  set U : Set ℝ := {s | I.P.R < rmin I.P.L2 I.P.L3 I.P.LT (Φ s)} with hU
  have hUo : IsOpen U :=
    isOpen_lt continuous_const ((continuous_rmin I.P.L2_pos I.P.L3_pos I.P.LT_pos).comp hΦc)
  have hUc : ∀ q ∈ U, Φ q ∈ Hcirc := fun q hq =>
    (rmin_pos_iff I.P.L2_pos I.P.L3_pos I.P.LT_pos _).1 (lt_trans I.P.R_pos hq)
  obtain ⟨ε, hε, hball, A, γ, hA, hAp, hγ, hγv, -⟩ :=
    PrequantumCert.nph2_cochain_gen I.D hUo Φ hUc hΦ.contDiffOn (q0 := τ) (hr τ hτ)
  refine ⟨ε, hε, fun a b ha hb haτ hbτ hab p hp => ?_⟩
  have haB : a ∈ Metric.ball τ ε := by simpa [Metric.mem_ball, Real.dist_eq] using haτ
  have hbB : b ∈ Metric.ball τ ε := by simpa [Metric.mem_ball, Real.dist_eq] using hbτ
  have hBo : IsOpen (Metric.ball τ ε) := Metric.isOpen_ball
  have hBc : OrdConnected (Metric.ball τ ε) := by rw [Real.ball_eq_Ioo]; exact ordConnected_Ioo
  have hsub : Icc a b ⊆ Metric.ball τ ε := hBc.out haB hbB
  have hG : ContinuousOn (fun q => γ q 1) (Metric.ball τ ε) := hγ.continuousOn.clm_apply continuousOn_const
  have hGv : ∀ u ∈ Metric.ball τ ε, γ u 1 = I.D.θ.val (A u) ![mfderiv 𝓘(ℝ, ℝ) 𝓘₇ A u 1] :=
    fun u hu => hγv u hu 1
  have hpA : I.D.proj (A a) = I.D.proj p.1 := Subtype.ext ((hAp a haB).trans hp.symm)
  obtain ⟨c0, hc0⟩ := I.D.fibre_orbit (A a) p.1 hpA
  obtain ⟨ρ, hρa, hρp, hρs, hρθ⟩ := dbm_horizontal I.D hBo hBc A hA (fun q => γ q 1) hG hGv haB c0
  have hmem : ∀ u ∈ Metric.ball τ ε, I.P.R < rTot I.D (ρ u) := by
    intro u hu
    have : rTot I.D (ρ u) = rmin I.P.L2 I.P.L3 I.P.LT (Φ u) := by
      simp only [rTot, hρp u, hAp u hu]
    rw [this]; exact hball hu
  classical
  let ρb : ℝ → BulkCover I.D := fun u => if h : I.P.R < rTot I.D (ρ u) then ⟨ρ u, h⟩ else p
  have hρb : ∀ u ∈ Metric.ball τ ε, (ρb u).1 = ρ u := fun u hu => by simp [ρb, hmem u hu]
  have hev : ∀ u ∈ Metric.ball τ ε, (Subtype.val ∘ ρb) =ᶠ[nhds u] ρ := fun u hu => by
    filter_upwards [hBo.mem_nhds hu] with w hw using hρb w hw
  have hρbs : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘₇ 1 ρb (Metric.ball τ ε) := by
    intro u hu
    refine ContMDiffAt.contMDiffWithinAt ?_
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘₇ 1 (Subtype.val ∘ ρb) u :=
      ((hρs.contMDiffAt (hBo.mem_nhds hu))).congr_of_eventuallyEq (hev u hu)
    exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (P := ContDiffWithinAtProp 𝓘(ℝ, ℝ) 𝓘₇ 1)
      (U := bulkCoverOpens I.D) ρb univ u).1 h1
  have hρa' : ρb a = p := Subtype.ext (by rw [hρb a haB, hρa, hc0])
  have hcc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘₇ 1 (fun u => f (ρb u)) (Icc a b) :=
    ((hf.of_le (by simp)).comp_contMDiffOn (hρbs.mono hsub))
  have hspeed : ∀ u ∈ Ioo a b, Assembly.formInner (atPoint D'.φ (f (ρb u)))
      (mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (fun u => f (ρb u)) u 1) (mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (fun u => f (ρb u)) u 1) ≤ Λ ^ 2 := by
    intro u hu'
    have hu : u ∈ Metric.ball τ ε := hsub (Ioo_subset_Icc_self hu')
    have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hu'.1.le, hu'.2.le.trans hb.2⟩
    have hρbm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘₇ ρb u :=
      ((hρbs.contMDiffAt (hBo.mem_nhds hu)).mdifferentiableAt (by simp))
    have hρm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘₇ ρ u :=
      ((hρs.contMDiffAt (hBo.mem_nhds hu)).mdifferentiableAt (by simp))
    have hfm : MDifferentiableAt 𝓘₇ 𝓘₇ f (ρb u) := (hf (ρb u)).mdifferentiableAt (by simp)
    have hchain : mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (fun u => f (ρb u)) u 1 = mfderiv 𝓘₇ 𝓘₇ f (ρb u) (mfderiv 𝓘(ℝ, ℝ) 𝓘₇ ρb u 1) :=
      congrArg (fun L => L (1 : ℝ)) (mfderiv_comp u hfm hρbm)
    have hvρ : mfderiv 𝓘(ℝ, ℝ) 𝓘₇ ρb u 1 = mfderiv 𝓘(ℝ, ℝ) 𝓘₇ ρ u 1 := by
      have e1 := TauCeti.Manifold.mfderiv_subtype_val_comp_apply (J := 𝓘(ℝ, ℝ)) (I := 𝓘₇)
        (U := bulkCoverOpens I.D) (f := ρb) (x := u) (1 : ℝ)
      exact e1.symm.trans (congrArg (fun L => L (1 : ℝ)) (Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘₇) (hev u hu)))
    obtain ⟨v, hv⟩ : ∃ v : E7, v = mfderiv 𝓘(ℝ, ℝ) 𝓘₇ ρb u 1 := ⟨_, rfl⟩
    rw [hchain, ← hv]
    have hvρ' : v = mfderiv 𝓘(ℝ, ℝ) 𝓘₇ ρ u 1 := hv.trans hvρ
    have hθ : atPoint (thetaCover I.D).val (ρb u) ![v] = 0 := by
      rw [BulkTorsion.bt_theta_apply, hρb u hu, hvρ']
      exact hρθ u hu
    have hproj : bulkProj I.D (ρb u) = Φ u := by
      show ((I.D.proj (ρb u).1 : HcircOpens) : H) = Φ u
      rw [hρb u hu, hρp u]; exact hAp u hu
    have hdp : mfderiv 𝓘₇ 𝓘(ℝ, E6) I.D.proj (ρb u).1 v = fderiv ℝ (fun s => toE6 (Φ s)) u 1 := by
      rw [hρb u hu, hvρ']
      have hpm : MDifferentiableAt 𝓘₇ 𝓘(ℝ, E6) I.D.proj (ρ u) :=
        (I.D.proj_smooth (ρ u)).mdifferentiableAt (by simp)
      have h1 := congrArg (fun L => L (1 : ℝ)) (mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘₇) (I'' := 𝓘(ℝ, E6)) u hpm hρm)
      have h2 : (I.D.proj ∘ ρ) = I.D.proj ∘ A := funext fun w => by simp [hρp w]
      rw [h2] at h1
      have h3 : (I.D.proj ∘ A) =ᶠ[nhds u] PrequantumCert.nph2Lift Φ U hUc (I.D.proj (A u)) := by
        filter_upwards [hBo.mem_nhds hu] with w hw
        exact Subtype.ext ((hAp w hw).trans (PrequantumCert.nph2Lift_val hUc _ (hball hw)).symm)
      have h4 := congrArg (fun L => L (1 : ℝ)) (Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E6)) h3)
      have h5 := PrequantumCert.nph2Lift_mfderiv hUo hUc (I.D.proj (A u)) hΦ.contDiffOn (hball hu) (1 : ℝ)
      exact (h1.symm.trans (h4.trans h5))
    exact hsp u hu01 (ρb u) hproj v hθ hdp
  have key := dbm_curve_dist D' (fun u => f (ρb u)) a b Λ hab hΛ hcc hspeed
  refine ⟨ρb b, ?_, ?_⟩
  · show ((I.D.proj (ρb b).1 : HcircOpens) : H) = Φ b
    rw [hρb b hbB, hρp b]; exact hAp b hbB
  · have e : f p = f (ρb a) := by rw [hρa']
    simp only [e]
    exact key

theorem dbm_rel_refl (I : ConstructionInput) (D' : G2Datum) (f : BulkCover I.D → D'.M) (Λ : ℝ) (Φ : ℝ → H) (a : ℝ) :
    DbmRel I D' f Λ Φ a a := fun p hp => ⟨p, hp, by simp [riemannianEDist_self]⟩

theorem dbm_rel_trans (I : ConstructionInput) (D' : G2Datum) (f : BulkCover I.D → D'.M) (Λ : ℝ) (hΛ : 0 ≤ Λ)
    (Φ : ℝ → H) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : DbmRel I D' f Λ Φ a b) (h2 : DbmRel I D' f Λ Φ b c) : DbmRel I D' f Λ Φ a c := by
  intro p hp
  obtain ⟨q, hq, d1⟩ := h1 p hp
  obtain ⟨r, hr, d2⟩ := h2 q hq
  refine ⟨r, hr, ?_⟩
  have t := riemannianEDist_triangle (I := 𝓘₇)
    (x := TauCeti.WithMetric.toWithMetric (Assembly.formMetric D') (f p))
    (y := TauCeti.WithMetric.toWithMetric (Assembly.formMetric D') (f q))
    (z := TauCeti.WithMetric.toWithMetric (Assembly.formMetric D') (f r))
  refine t.trans ?_
  calc _ ≤ ENNReal.ofReal (Λ * (b - a)) + ENNReal.ofReal (Λ * (c - b)) := add_le_add d1 d2
    _ = ENNReal.ofReal (Λ * (c - a)) := by
        rw [← ENNReal.ofReal_add (mul_nonneg hΛ (by linarith)) (mul_nonneg hΛ (by linarith))]
        congr 1; ring

/-- **Lift of a smooth base curve with `g_app`-speed bound.** -/
theorem dbm_lift (I : ConstructionInput) (D' : G2Datum) (f : BulkCover I.D → D'.M)
    (hf : ContMDiff 𝓘₇ 𝓘₇ ∞ f) (Λ : ℝ) (hΛ : 0 ≤ Λ) (Φ : ℝ → H)
    (hΦ : ContDiff ℝ ∞ (fun s => toE6 (Φ s)))
    (hr : ∀ s ∈ Icc (0 : ℝ) 1, I.P.R < rmin I.P.L2 I.P.L3 I.P.LT (Φ s))
    (hsp : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : BulkCover I.D, bulkProj I.D p = Φ s → ∀ v : E7,
        atPoint (thetaCover I.D).val p ![v] = 0 →
        mfderiv 𝓘₇ 𝓘(ℝ, E6) I.D.proj p.1 v = fderiv ℝ (fun s => toE6 (Φ s)) s 1 →
        Assembly.formInner (atPoint D'.φ (f p)) (mfderiv 𝓘₇ 𝓘₇ f p v) (mfderiv 𝓘₇ 𝓘₇ f p v) ≤ Λ ^ 2) :
    ∀ p : BulkCover I.D, bulkProj I.D p = Φ 0 → ∃ p' : BulkCover I.D, bulkProj I.D p' = Φ 1 ∧
      riemannianEDist 𝓘₇ (TauCeti.WithMetric.toWithMetric (Assembly.formMetric D') (f p))
        (TauCeti.WithMetric.toWithMetric (Assembly.formMetric D') (f p')) ≤ ENNReal.ofReal Λ := by
  have hloc := fun (τ : Icc (0 : ℝ) 1) => dbm_local I D' f hf Λ hΛ Φ hΦ hr hsp τ τ.2
  choose ε hε hεR using hloc
  let c : Icc (0 : ℝ) 1 → Set (Icc (0 : ℝ) 1) := fun τ => {x | |(x : ℝ) - τ| < ε τ}
  have hc1 : ∀ τ, IsOpen (c τ) := fun τ =>
    isOpen_lt (continuous_abs.comp (continuous_subtypeVal.sub continuous_const)) continuous_const
  have hc2 : (univ : Set (Icc (0 : ℝ) 1)) ⊆ ⋃ τ, c τ := fun x _ =>
    mem_iUnion.2 ⟨x, by simp [c, (hε x)]⟩
  obtain ⟨t, t0, tmono, ⟨m, hm⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_Icc zero_le_one hc1 hc2
  have hall : ∀ n, DbmRel I D' f Λ Φ 0 (t n) := by
    intro n
    induction n with
    | zero => rw [t0]; exact dbm_rel_refl I D' f Λ Φ 0
    | succ n ih =>
      obtain ⟨i, hi⟩ := ht n
      have h1 : t n ∈ c i := hi ⟨le_rfl, tmono (Nat.le_succ n)⟩
      have h2 : t (n + 1) ∈ c i := hi ⟨tmono (Nat.le_succ n), le_rfl⟩
      have hstep := hεR i (t n) (t (n + 1)) (t n).2 (t (n + 1)).2 h1 h2 (tmono (Nat.le_succ n))
      exact dbm_rel_trans I D' f Λ hΛ Φ (t n).2.1 (tmono (Nat.le_succ n)) ih hstep
  have := hall m
  rw [hm m le_rfl] at this
  intro p hp
  obtain ⟨p', h1, h2⟩ := this p hp
  exact ⟨p', h1, by simpa using h2⟩

/-- The velocity (in the coordinates `toE6`) of the move `u ↦ y · a_i(u)`. -/
noncomputable def dbmW (y : H) (i : Fin 6) : E6 :=
  toE6 ⟨(if i = 0 then 1 else 0) + y.y2 * (if i = 2 then 1 else 0) + y.y4 * (if i = 4 then 1 else 0),
    if i = 1 then 1 else 0, if i = 2 then 1 else 0, if i = 3 then 1 else 0, if i = 4 then 1 else 0,
    (if i = 5 then 1 else 0) + y.y2 * (if i = 4 then 1 else 0) + y.y3 * (if i = 3 then 1 else 0)⟩

theorem dbm_toE6_move (y : H) (i : Fin 6) (u : ℝ) :
    toE6 (Assembly.move y i u) = toE6 y + u • dbmW y i := by
  fin_cases i <;> (ext j; fin_cases j <;> simp [Assembly.move, Assembly.axisPt, dbmW] <;> ring)

theorem dbm_eta_W (y : H) (i j : Fin 6) (u : ℝ) :
    etaLin (Assembly.move y i u) j (dbmW y i) = if j = i then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [etaLin, dbmW, Assembly.move, Assembly.axisPt, dy] <;> ring

theorem dbm_toE6_move_fun (y : H) (i : Fin 6) (t : ℝ) :
    (fun s : ℝ => toE6 (Assembly.move y i (s * t))) = fun s => toE6 y + (s * t) • dbmW y i :=
  funext fun s => dbm_toE6_move y i (s * t)

theorem dbm_move_contDiff (y : H) (i : Fin 6) (t : ℝ) :
    ContDiff ℝ ∞ (fun s : ℝ => toE6 (Assembly.move y i (s * t))) := by
  rw [dbm_toE6_move_fun]
  exact contDiff_const.add ((contDiff_id.mul contDiff_const).smul contDiff_const)

theorem dbm_move_fderiv (y : H) (i : Fin 6) (t s : ℝ) :
    fderiv ℝ (fun s : ℝ => toE6 (Assembly.move y i (s * t))) s 1 = t • dbmW y i := by
  rw [dbm_toE6_move_fun, fderiv_apply_one_eq_deriv]
  have h : HasDerivAt (fun s : ℝ => toE6 y + (s * t) • dbmW y i) (t • dbmW y i) s :=
    (((hasDerivAt_id s).mul_const t).smul_const (dbmW y i)).const_add (toE6 y) |>.congr_deriv (by simp)
  exact h.deriv

/-- The scales of the coframe `e¹, …, e⁶`. -/
noncomputable def dbmL (P : Params) : Fin 6 → ℝ := ![P.LT, P.L2, P.L3, P.L2, P.L3, P.LT]

theorem dbm_move_eC (I : ConstructionInput) (y : H) (i : Fin 6) (t s : ℝ) (p : BulkCover I.D)
    (hp : bulkProj I.D p = Assembly.move y i (s * t)) (v : E7)
    (hv : mfderiv 𝓘₇ 𝓘(ℝ, E6) I.D.proj p.1 v = fderiv ℝ (fun s : ℝ => toE6 (Assembly.move y i (s * t))) s 1) :
    ∑ j : Fin 6, (eC j p ![v]) ^ 2 = (dbmL I.P i * t) ^ 2 := by
  rw [dbm_move_fderiv] at hv
  have h1 : ∀ j : Fin 6, eC j p ![v] = dbmL I.P j * (t * (if j = i then 1 else 0)) := by
    intro j
    rw [BulkTorsion.bt_eC_apply, hv, hp]
    have : etaLin (Assembly.move y i (s * t)) j (t • dbmW y i) = t * (if j = i then 1 else 0) := by
      rw [map_smul, smul_eq_mul, dbm_eta_W]
    rw [this]
    fin_cases j <;> rfl
  simp only [h1]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp


theorem dbm_rot_int (I : ConstructionInput) (n : ℤ) (p : I.D.P) :
    I.D.rot (2 * Real.pi * n) p = p := by
  induction n using Int.induction_on with
  | zero => simp [I.D.rot_zero]
  | succ k ih =>
    have : 2 * Real.pi * (((k : ℤ) + 1 : ℤ) : ℝ) = 2 * Real.pi * ((k : ℤ) : ℝ) + 2 * Real.pi := by
      push_cast; ring
    rw [this, I.D.rot_add, I.D.rot_two_pi, ih]
  | pred k ih =>
    have : 2 * Real.pi * ((-(k : ℤ) - 1 : ℤ) : ℝ) + 2 * Real.pi = 2 * Real.pi * ((-(k : ℤ) : ℤ) : ℝ) := by
      push_cast; ring
    have h2 := I.D.rot_add (2 * Real.pi * ((-(k : ℤ) - 1 : ℤ) : ℝ)) (2 * Real.pi) p
    rw [this, I.D.rot_two_pi, ih] at h2
    exact h2.symm

/-- Two bulk points over the same base point differ by a rotation `t ∈ [0, 2π]`. -/
theorem dbm_rot_Icc (I : ConstructionInput) (p q : BulkCover I.D)
    (h : bulkProj I.D p = bulkProj I.D q) : ∃ t ∈ Icc (0 : ℝ) (2 * Real.pi), q.1 = I.D.rot t p.1 := by
  obtain ⟨t, ht⟩ := I.D.fibre_orbit p.1 q.1 (Subtype.ext h)
  have hpi : 0 < 2 * Real.pi := by positivity
  set n : ℤ := ⌊t / (2 * Real.pi)⌋ with hn
  have h1 := Int.floor_le (t / (2 * Real.pi))
  have h2 := Int.lt_floor_add_one (t / (2 * Real.pi))
  refine ⟨t - 2 * Real.pi * n, ⟨?_, ?_⟩, ?_⟩
  · have := (le_div_iff₀ hpi).1 h1; linarith
  · have := (div_lt_iff₀ hpi).1 h2; nlinarith
  · rw [ht]
    have : t = (t - 2 * Real.pi * n) + 2 * Real.pi * n := by ring
    conv_lhs => rw [this]
    rw [I.D.rot_add, dbm_rot_int]

end Approx
end EinsteinSmallDiameter
