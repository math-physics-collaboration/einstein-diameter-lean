import EinsteinSmallDiameter.Approx.CoreCorrectionAuxB

/-!
# Helpers for `lam_coreGroup`: explicit `coreN` and `λⁱ ↦ (rhoMat)ᵢᵢ λⁱ`.
-/

open scoped ContDiff Manifold
open Bundle

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil

/-- explicit form of `coreN`. -/
theorem cc_coreN_form {pp : Equiv.Perm H} (hpp : pp ∈ coreGroup) :
    ∃ d1 d2 d3 : ℝ, (∀ n : E3, coreN pp n 0 = d1 + s6 pp * n 0 + d2 * s5 pp * n 2) ∧
      (∀ n : E3, coreN pp n 1 = d2 + s4 pp * n 1) ∧ (∀ n : E3, coreN pp n 2 = d3 + s5 pp * n 2) := by
  obtain ⟨δ, t1, t2, t3, t4, t5, t6, hc, hs, hf⟩ := Pi_form hpp.1
  have e4 : s4 pp = t4 := by
    have := hf ⟨0, 0, 0, 1, 0, 0⟩
    have h1 := hf 1
    simp only [s4, this, h1]; simp
  have e5 : s5 pp = t5 := by
    have := hf ⟨0, 0, 0, 0, 1, 0⟩
    have h1 := hf 1
    simp only [s5, this, h1]; simp
  have e6 : s6 pp = t6 := by
    have := hf ⟨0, 0, 0, 0, 0, 1⟩
    have h1 := hf 1
    simp only [s6, this, h1]; simp
  have t2e : t2 = s4 pp := by
    rw [e4]; rcases hs with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;> nlinarith [hc.1.1, hc.2.1, hc.2.2]
  have t3e : t3 = s5 pp := by
    rw [e5]; rcases hs with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;> nlinarith [hc.1.1, hc.2.1, hc.2.2]
  have t1e : t1 = s6 pp := by
    rw [e6]; rcases hs with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;> nlinarith [hc.1.2, hc.2.1]
  refine ⟨δ.y1, δ.y2, δ.y3, ?_, ?_, ?_⟩ <;> intro n
  · simp only [coreN, nPoint, prodChart, hf, H.mul_y1, H.signMap_y1, H.signMap_y3, H.signMap_y5]
    simp [t1e, t3e]; ring
  · simp only [coreN, nPoint, prodChart, hf, H.mul_y2, H.signMap_y2]
    simp [t2e]
  · simp only [coreN, nPoint, prodChart, hf, H.mul_y3, H.signMap_y3]
    simp [t3e]

/-- the linear part of `coreN` -/
noncomputable def ccA (a4 a5 a6 d2 : ℝ) : E3 →ₗ[ℝ] E3 where
  toFun a := WithLp.toLp 2 ![a6 * a 0 + d2 * a5 * a 2, a4 * a 1, a5 * a 2]
  map_add' a b := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c a := by ext i; fin_cases i <;> simp <;> ring

theorem cc_coreN_hasFDeriv {pp : Equiv.Perm H} (hpp : pp ∈ coreGroup) :
    ∃ d2 : ℝ, (∀ n : E3, coreN pp n 1 = d2 + s4 pp * n 1) ∧ ∀ n : E3, HasFDerivAt (coreN pp)
      (LinearMap.toContinuousLinearMap (ccA (s4 pp) (s5 pp) (s6 pp) d2)) n := by
  obtain ⟨d1, d2, d3, h0, h1, h2⟩ := cc_coreN_form hpp
  refine ⟨d2, h1, fun n => ?_⟩
  have : coreN pp = fun m : E3 => (WithLp.toLp 2 ![d1, d2, d3] : E3) + ccA (s4 pp) (s5 pp) (s6 pp) d2 m := by
    funext m; ext i; fin_cases i
    · simp [h0, ccA]; ring
    · simp [h1, ccA]
    · simp [h2, ccA]
  rw [this]
  exact (LinearMap.toContinuousLinearMap _).hasFDerivAt.const_add _

theorem cc_s6_eq {pp : Equiv.Perm H} (hpp : pp ∈ coreGroup) : s6 pp = s4 pp * s5 pp := by
  rcases Pi_signs hpp.1 with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;> rw [a, b, c] <;> norm_num

variable (P : Params)

theorem cc_lamN_coreN {pp : Equiv.Perm H} (hpp : pp ∈ coreGroup) (i : Fin 3) (n : E3) :
    (lamN P i (coreN pp n)).compContinuousLinearMap (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (coreN pp) n) =
      rhoMat pp i i • lamN P i n := by
  obtain ⟨d2, hd1, hd⟩ := cc_coreN_hasFDeriv hpp
  have hm : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (coreN pp) n =
      LinearMap.toContinuousLinearMap (ccA (s4 pp) (s5 pp) (s6 pp) d2) := by
    rw [mfderiv_eq_fderiv]; exact (hd n).fderiv
  rw [hm]
  have h6 := cc_s6_eq hpp
  have e1 := (cc_coreN_form hpp)
  ext v
  have key : ∀ (c : E3 [⋀^Fin 1]→L[ℝ] ℝ) (w : Fin 1 → E3), c.compContinuousLinearMap
      (LinearMap.toContinuousLinearMap (ccA (s4 pp) (s5 pp) (s6 pp) d2)) w = c ![ccA (s4 pp) (s5 pp) (s6 pp) d2 (w 0)] := by
    intro c w
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, LinearMap.coe_toContinuousLinearMap']
    congr 1; funext j; fin_cases j; rfl
  have hv : v = ![v 0] := by funext j; fin_cases j; rfl
  rw [hv]
  refine (key _ _).trans ?_
  have hr : ∀ (c : ℝ) (f : E3 [⋀^Fin 1]→L[ℝ] ℝ) (w : E3),
      ((c • f : E3 [⋀^Fin 1]→L[ℝ] ℝ) : E3 [⋀^Fin 1]→L[ℝ] ℝ) ![w] = c * f ![w] := fun c f w => rfl
  have hr2 : ∀ (f g : E3 [⋀^Fin 1]→L[ℝ] ℝ) (w : E3),
      ((f - g : E3 [⋀^Fin 1]→L[ℝ] ℝ) : E3 [⋀^Fin 1]→L[ℝ] ℝ) ![w] = f ![w] - g ![w] := fun f g w => rfl
  refine Eq.trans ?_ (hr _ _ _).symm
  fin_cases i
  · simp [lamN, dn, rhoMat, ccA, hd1, h6, hr, hr2]
    ring
  · simp [lamN, dn, rhoMat, ccA, hr]; ring
  · simp [lamN, dn, rhoMat, ccA, hr]; ring


variable (AH : AtiyahHitchinData)

theorem cc_lam_apply (i : Fin 3) (q : CoreCover P AH) (v : Fin 1 → E7) :
    lam P AH i q v = lamN P i q.1.1 (fun j => mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E3) (fun q : CoreCover P AH ↦ q.1.1) q (v j)) := by
  unfold lam
  exact TauCeti.mpullback_apply (I := 𝓘(ℝ, E7)) (I' := 𝓘(ℝ, E3)) (fun q : CoreCover P AH ↦ q.1.1) (lamN P i) q v

theorem cc_lam_coreGroup (g : coreGroup) (i : Fin 3) (q : CoreCover P AH) :
    (lam P AH i (g • q)).compContinuousLinearMap
        (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover P AH ↦ g • q') q) =
      rhoMat g.1 i i • lam P AH i q := by
  ext v
  show lam P AH i (g • q) (fun j => mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover P AH ↦ g • q') q (v j)) =
    rhoMat g.1 i i * lam P AH i q v
  refine (cc_lam_apply P AH i (g • q) _).trans (Eq.trans ?_ (congrArg (fun x => rhoMat g.1 i i * x) (cc_lam_apply P AH i q v)).symm)
  have hcomp : (fun q' : CoreCover P AH ↦ (g • q').1.1) = (coreN g.1) ∘ (fun q' : CoreCover P AH ↦ q'.1.1) := rfl
  have h1 : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E3) (fun q' : CoreCover P AH ↦ q'.1.1) q :=
    ((cc_contMDiff_pi1 P AH).mdifferentiable (by simp)) q
  have h1' : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E3) (fun q' : CoreCover P AH ↦ q'.1.1) (g • q) :=
    ((cc_contMDiff_pi1 P AH).mdifferentiable (by simp)) _
  have h2 : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (coreN g.1) q.1.1 :=
    ((coreN_contDiff g.2).contMDiff.mdifferentiable (by simp)) _
  have h3 : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover P AH ↦ g • q') q :=
    (((core_contMDiffConstSMul P AH).contMDiff_const_smul g).mdifferentiable (by simp)) q
  have e1 := mfderiv_comp (I := 𝓘(ℝ, E7)) (I' := 𝓘(ℝ, E7)) (I'' := 𝓘(ℝ, E3)) q
    (g := fun q : CoreCover P AH ↦ q.1.1) (f := fun q' : CoreCover P AH ↦ g • q') h1' h3
  have e2 := mfderiv_comp (I := 𝓘(ℝ, E7)) (I' := 𝓘(ℝ, E3)) (I'' := 𝓘(ℝ, E3)) q
    (g := coreN g.1) (f := fun q : CoreCover P AH ↦ q.1.1) h2 h1
  have e3 : mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E3) ((fun q : CoreCover P AH ↦ q.1.1) ∘ (fun q' : CoreCover P AH ↦ g • q')) q =
      mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E3) ((coreN g.1) ∘ (fun q : CoreCover P AH ↦ q.1.1)) q := rfl
  have chain : ∀ w, mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E3) (fun q : CoreCover P AH ↦ q.1.1) (g • q)
      (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover P AH ↦ g • q') q w) =
      mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (coreN g.1) q.1.1 (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E3) (fun q : CoreCover P AH ↦ q.1.1) q w) := by
    intro w
    have := congrArg (fun L => L w) (e1.symm.trans (e3.trans e2))
    exact this
  have key := cc_lamN_coreN P g.2 i q.1.1
  have := congrArg (fun L => L (fun j => mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E3) (fun q : CoreCover P AH ↦ q.1.1) q (v j))) key
  simp only [chain]
  exact this

end Approx
end EinsteinSmallDiameter
