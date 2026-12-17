import EinsteinSmallDiameter.Approx.DiamPartsAux6
import EinsteinSmallDiameter.Approx.BulkTorsionAux
import EinsteinSmallDiameter.Approx.Maps
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Curve

/-!
# Helpers for the bulk lemmas B2/B3

* `dbl_curve_dist`: a `C¹` curve of `M` whose `g_φ`-speed is `≤ Λ` on `(0,T)` has endpoints at distance `≤ Λ T`;
* `dblFib`: the fibre curve `u ↦ rot_{u t₀} p` of the bulk cover, with `θ̃(velocity) = g_s t₀` (`dblFib_theta`)
  and `eⁱ(velocity) = 0` (`dblFib_eC`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Set MeasureTheory

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- Length bound for a `C¹` curve with `g_φ`-speed `≤ Λ`. -/
theorem dbl_curve_dist (D : G2Datum) (c : ℝ → D.M) (T Λ : ℝ) (hT : 0 ≤ T) (hΛ : 0 ≤ Λ)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘₇ 1 c (Icc 0 T))
    (hsp : ∀ t ∈ Ioo 0 T, Assembly.formInner (atPoint D.φ (c t)) (mfderiv 𝓘(ℝ, ℝ) 𝓘₇ c t 1)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘₇ c t 1) ≤ Λ ^ 2) :
    riemannianEDist 𝓘₇ (TauCeti.WithMetric.toWithMetric (Assembly.formMetric D) (c 0))
      (TauCeti.WithMetric.toWithMetric (Assembly.formMetric D) (c T)) ≤ ENNReal.ofReal (Λ * T) := by
  set g := Assembly.formMetric D with hg
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘₇ 1 (fun t ↦ TauCeti.WithMetric.toWithMetric g (c t)) (Icc 0 T) :=
    (TauCeti.WithMetric.contMDiff_toWithMetric (g := g) (k := 1)).comp_contMDiffOn hc
  refine (riemannianEDist_le_pathELength hsm rfl rfl hT).trans ?_
  rw [pathELength_eq_lintegral_mfderiv_Ioo]
  calc ∫⁻ t in Ioo 0 T, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (fun t ↦ TauCeti.WithMetric.toWithMetric g (c t)) t 1‖ₑ
      ≤ ∫⁻ t in Ioo 0 T, ENNReal.ofReal Λ := by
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
    _ = ENNReal.ofReal (Λ * T) := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul hΛ]


variable (I : ConstructionInput)

/-- The fibre curve `u ↦ rot_{u t₀} p` in the bulk cover. -/
noncomputable def dblFib (p : BulkCover I.D) (t0 : ℝ) (u : ℝ) : BulkCover I.D :=
  ⟨I.D.rot (u * t0) p.1, by
    have h : rTot I.D (I.D.rot (u * t0) p.1) = rTot I.D p.1 := by
      simp only [rTot, I.D.proj_rot]
    show I.P.R < rTot I.D _
    rw [h]; exact p.2⟩

theorem dblFib_val (p : BulkCover I.D) (t0 u : ℝ) : (dblFib I p t0 u).1 = I.D.rot (u * t0) p.1 := rfl

theorem dblFib_smooth (p : BulkCover I.D) (t0 : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘₇ ∞ (dblFib I p t0) := by
  have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘₇ ∞ (fun u : ℝ => I.D.rot (u * t0) p.1) :=
    I.D.rot_smooth_joint.comp (f := fun u : ℝ => (u * t0, p.1))
      ((contMDiff_id.mul contMDiff_const).prodMk contMDiff_const)
  exact (ContMDiff.subtypeVal_comp_iff (bulkCoverOpens I.D) _).1 h

theorem dblFib_proj (p : BulkCover I.D) (t0 u : ℝ) : bulkProj I.D (dblFib I p t0 u) = bulkProj I.D p := by
  simp only [bulkProj, dblFib_val, I.D.proj_rot]

/-- Velocity of the fibre curve, as a vector of `E₇`. -/
noncomputable def dblFibV (p : BulkCover I.D) (t0 u : ℝ) : E7 :=
  mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (dblFib I p t0) u (1 : ℝ)

theorem dblFib_eC (p : BulkCover I.D) (t0 u : ℝ) (i : Fin 6) :
    eC i (dblFib I p t0 u) ![dblFibV I p t0 u] = 0 := by
  rw [BulkTorsion.bt_eC_apply, ← BulkTorsion.bt_mfderiv_bulkProj]
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘₇ (dblFib I p t0) u :=
    ((dblFib_smooth I p t0) u).mdifferentiableAt (by simp)
  have hb : MDifferentiableAt 𝓘₇ 𝓘(ℝ, E6) (bulkProj I.D) (dblFib I p t0 u) :=
    ((BulkTorsion.bt_bulkProj_smooth I.D) _).mdifferentiableAt (by simp)
  have hc := mfderiv_comp u hb hd
  have hconst : (bulkProj I.D ∘ dblFib I p t0) = fun _ => bulkProj I.D p := by
    funext v; exact dblFib_proj I p t0 v
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E6) (bulkProj I.D ∘ dblFib I p t0) u 1 =
      mfderiv 𝓘₇ 𝓘(ℝ, E6) (bulkProj I.D) (dblFib I p t0 u) (dblFibV I p t0 u) :=
    congrArg (fun L => L (1 : ℝ)) hc
  rw [hconst] at h1
  have h0 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E6) (fun _ : ℝ => bulkProj I.D p) u 1 = 0 := by
    rw [mfderiv_const]; rfl
  rw [← h1, h0]
  exact mul_eq_zero_of_right _ (map_zero (etaLin (bulkProj I.D (dblFib I p t0 u)) i))
theorem dblFib_theta (p : BulkCover I.D) (t0 u : ℝ) :
    Existence.atPoint (thetaCover I.D).val (dblFib I p t0 u) ![dblFibV I p t0 u] = I.P.gs * t0 := by
  rw [BulkTorsion.bt_theta_apply]
  set q : I.D.P := I.D.rot (u * t0) p.1 with hq
  let g : ℝ → I.D.P := fun s => I.D.rot (s * t0) p.1
  have hsm : ∀ q' : I.D.P, ContMDiff 𝓘(ℝ, ℝ) 𝓘₇ ∞ (fun r : ℝ => I.D.rot r q') := fun q' =>
    I.D.rot_smooth_joint.comp (f := fun r : ℝ => (r, q')) (contMDiff_id.prodMk contMDiff_const)
  have e1 : dblFibV I p t0 u = (TauCeti.Manifold.curveVelocity 𝓘₇ g u : E7) := by
    have := TauCeti.Manifold.mfderiv_subtype_val_comp_apply (J := 𝓘(ℝ, ℝ)) (I := 𝓘₇)
      (U := bulkCoverOpens I.D) (f := dblFib I p t0) (x := u) (1 : ℝ)
    exact this.symm.trans TauCeti.Manifold.curveVelocity_apply.symm
  have key : ∀ (γ : ℝ → I.D.P) (a b : ℝ), a = b →
      (TauCeti.Manifold.curveVelocity 𝓘₇ γ a : E7) = (TauCeti.Manifold.curveVelocity 𝓘₇ γ b : E7) := by
    intro γ a b h; subst h; rfl
  have e2 := TauCeti.Manifold.curveVelocity_comp_add_right 𝓘₇ g 0 u
  have e2' : (TauCeti.Manifold.curveVelocity 𝓘₇ g u : E7) =
      (TauCeti.Manifold.curveVelocity 𝓘₇ (fun s => g (s + u)) 0 : E7) :=
    ((key g (0 + u) u (zero_add u)).symm.trans (e2.symm))
  have e3 : (fun s => g (s + u)) = (fun r : ℝ => I.D.rot r q) ∘ (fun s : ℝ => s * t0) := by
    funext s
    simp only [g, hq, Function.comp_apply]
    rw [← I.D.rot_add, add_mul]
  have hder : HasDerivAt (fun s : ℝ => s * t0) t0 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).mul_const t0
  have hdiff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘₇ (fun r : ℝ => I.D.rot r q) ((fun s : ℝ => s * t0) 0) :=
    ((hsm q) _).mdifferentiableAt (by simp)
  have e4 := TauCeti.Manifold.curveVelocity_comp (I := 𝓘₇) (γ := fun r : ℝ => I.D.rot r q) hder hdiff
  have e5 : (TauCeti.Manifold.curveVelocity 𝓘₇ (fun r : ℝ => I.D.rot r q) ((fun s : ℝ => s * t0) 0) : E7) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (fun r : ℝ => I.D.rot r q) 0 (1 : ℝ) := by
    refine (key _ _ 0 (zero_mul t0)).trans ?_
    exact TauCeti.Manifold.curveVelocity_apply
  let X : E7 := mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (fun r : ℝ => I.D.rot r q) 0 (1 : ℝ)
  have hV : dblFibV I p t0 u = t0 • X := by
    rw [e1, e2', e3]
    exact e4.trans (congrArg (fun w => t0 • w) e5)
  have hg : (I.D.θ.val q) ![X] = I.P.gs := I.D.θ_generator q
  have hq' : (dblFib I p t0 u).1 = q := rfl
  have h2 : (I.D.θ.val q) ![t0 • X] = t0 * (I.D.θ.val q) ![X] := BulkTorsion.bt_alt1_smul _ t0 X
  rw [hq', hV]
  exact h2.trans (by rw [hg]; ring)



end Approx
end EinsteinSmallDiameter
