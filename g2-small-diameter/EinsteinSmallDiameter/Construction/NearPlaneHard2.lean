import EinsteinSmallDiameter.Construction.NearPlaneDoubled2
import EinsteinSmallDiameter.Construction.NearPlaneDoubledAux2
import EinsteinSmallDiameter.Construction.NearPlaneHard1
import EinsteinSmallDiameter.Construction.NearPlaneHard2Aux3
import EinsteinSmallDiameter.Construction.NearPlaneHard2Aux9

/-!
# Lemma 2: `lift_pi_of_sigma`

For `g = 1`, `L = ±1` it reads `lift(n, −z) = rot_{4π} lift(n, z) = lift(n, z)`; its content is the
sign `χ = +1` of the doubled bundle, which is a genuine property of `DB` and not of the chart.

Decomposition of `lift_pi_of_sigma` for `h = Φ_F g Φ_F⁻¹ ∈ Π ⊂ Π̂` (`nearPlane_phiConj_mem_Pi`), `f₁ q = lift(coreN g n, L z)`,
`f₂ q = D.lift h (lift q)` (both smooth on the tube, `D.lift_smooth`, `coreN_contDiff`):
1. `nph2_base_eq`: `f₁`, `f₂` lie over the same base map (`stab_prodChart`, `Xt (L z) = (s₄ Xt₀, s₅ Xt₁, s₆ Xt₂)`).
2. `nph2_const`: `f₁ = rot_c f₂` for a constant `c`. By `nph_unique_gen` (in `NearPlaneHard1.lean`) it needs the equality of the
   pulled-back connections: `θ_model(Lz)(Lw) = θ_model(z)(w)` (algebra; `L` is unitary) and the invariance of the radial gauge
   `A(coreN g n, S X)(d coreN w₁, S w₂) = A(n, X)(w)` (`S = diag(s₄, s₅, s₆)`), proved by uniqueness of a closed radial odd 1-form
   (homotopy formula; `A` odd follows from `LiftSigma`; `d(B^*A) = B^*dA` and `dA = chartF^*F' + 2g_sΩ` is invariant because `F'` is
   `Π`-equivariant (`heq`) and `Ω` is invariant under `S`, `det S = 1`).
3. `nph2_rotation_trivial` (`NPH4.nph4_rotation_trivial'` in `NearPlaneHard2Aux9.lean`): `c ∈ 2πℤ`. `c ∈ πℤ` follows from `LiftSigma` and `chi_sq_eq_one` (`g` commutes with the reflection
   `σ̂`, `L` with `J`). That `c ≠ π` is the sign `χ = +1`; it needs the half bundle `D₂` of `DoubledBulk`: charts of `DB.D` are
   `dbl(Ψ₂, Ψ₂∘σ)` for a chart `Ψ₂` of `D₂` (the same construction as `exists_preChart_of_connection` for charge `−2`... `ℂ²/μ₂`), whose constants enter twice with opposite
   signs (`dbl_pi`, `dbl_theta`).
-/

open scoped ContDiff Manifold
open Topology ComplexConjugate
namespace EinsteinSmallDiameter.Construction.PrequantumCert
open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction AHEndModel

/-- `Xt (L z)` is `Xt z` with the signs `(s₄, s₅, s₆)` of `g`. -/
theorem nph2_Xt_L (g : coreGroup) (L : C2 →L[ℝ] C2)
    (hL4 : ∀ z, xh (L z) = Matrix.mulVec ((rho g : SO3) : Matrix (Fin 3) (Fin 3) ℝ) (xh z)) (z : C2) :
    Xt (L z) = WithLp.toLp 2 ![s4 g.1 * Xt z 0, s5 g.1 * Xt z 1, s6 g.1 * Xt z 2] := by
  have hrho : ((rho g : SO3) : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal ![s6 g.1, s4 g.1, s5 g.1] := rfl
  have h := hL4 z
  rw [hrho] at h
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  simp only [Matrix.mulVec_diagonal] at e0 e1 e2
  ext i
  fin_cases i
  · simp [Xt, e1]
  · simp [Xt, e2]
  · simp [Xt, e0]

theorem nph2_base_eq (P : Params) {F' : Form2} (D : BulkDatum P F') (C : PreChart P D) (Fm : Fam)
    (g : coreGroup) (L : C2 →L[ℝ] C2) (hL1 : ∀ z, sqNorm (L z) = sqNorm z)
    (hL4 : ∀ z, xh (L z) = Matrix.mulVec ((rho g : SO3) : Matrix (Fin 3) (Fin 3) ℝ) (xh z))
    (h : Pihat) (hh : h.1 = Phi Fm * g.1 * (Phi Fm)⁻¹) {q : E3 × C2} (hq : q ∈ tubeDom P) :
    ((D.proj (C.lift Fm (coreN g.1 q.1, L q.2)) : HcircOpens) : H) =
      ((D.proj (D.lift h (C.lift Fm q)) : HcircOpens) : H) := by
  have h2 := P.L2_pos
  have h3 := P.L3_pos
  have hT := P.LT_pos
  have hqL : (coreN g.1 q.1, L q.2) ∈ tubeDom P := by
    refine ⟨?_, ?_⟩
    · show 0 < sqNorm (L q.2); rw [hL1]; exact hq.1
    · show P.gs * sqNorm (L q.2) < P.r1; rw [hL1]; exact hq.2
  rw [C.lift_proj Fm _ hqL, D.proj_lift, actPihat_apply_coe, C.lift_proj Fm _ hq, hh]
  show chartF P Fm (coreN g.1 q.1) (P.gs • Xt (L q.2)) = (Phi Fm * g.1 * (Phi Fm)⁻¹) (chartF P Fm q.1 (P.gs • Xt q.2))
  rw [nph2_Xt_L g L hL4]
  have h1 : ∀ y : H, (Phi Fm)⁻¹ (Phi Fm y) = y := fun y => by simp
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  unfold chartF
  rw [h1, stab_prodChart g.2]
  congr 1
  simp [prodChart]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

theorem nph2_phiConj_mem_Pi {π : Equiv.Perm H} (hπ : π ∈ Pi) (F : Fam) : Phi F * π * (Phi F)⁻¹ ∈ Pi := by
  cases F
  · simpa [Phi] using hπ
  · exact (Phi3_normalises.2.1 π hπ).1
  · exact (Phi1_normalises.2.1 π hπ).1
  · exact (Phi2_normalises.2.1 π hπ).1

/-- **The two charts differ by a constant rotation** (see the file header, item 2). Hypotheses: the radial gauge `C.A Fm` is odd and satisfies the curvature identity `hdA`, and `F'` is `Π̂`-equivariant; the consumer
`nearPlaneData'_of_doubled` has all of them (`hA3`, `hA4`, `hC0`, `heq`). -/
theorem nph2_const (P : Params) {half F' : Form2} (DB : DoubledBulk P half F')
    (heq : FormEquivariant F')
    (C : PreChart P DB.D) (Fm : Fam)
    (hodd : ∀ (n X : E3) (w : E3 × E3), ‖X‖ < P.r1 → C.A Fm (n, -X) (w.1, -w.2) = - C.A Fm (n, X) w)
    (hdA : ∀ p : E3 × E3, 0 < ‖p.2‖ → ‖p.2‖ < P.r1 → ∀ u v : E3 × E3,
        fderiv ℝ (C.A Fm) p u v - fderiv ℝ (C.A Fm) p v u =
          formAt F' (chartF P Fm p.1 p.2) (fderiv ℝ (chartE6 P Fm) p u) (fderiv ℝ (chartE6 P Fm) p v) +
            2 * P.gs * solidAngleT p u v)
    (g : coreGroup) (L : C2 →L[ℝ] C2)
    (hL1 : ∀ z, sqNorm (L z) = sqNorm z) (hL2 : ∀ z, L (Complex.I • z) = Complex.I • L z)
    (hL4 : ∀ z, xh (L z) = Matrix.mulVec ((rho g : SO3) : Matrix (Fin 3) (Fin 3) ℝ) (xh z))
    (h : Pihat) (hh : h.1 = Phi Fm * g.1 * (Phi Fm)⁻¹) :
    ∃ c : ℝ, ∀ q ∈ tubeDom P, DB.D.lift h (C.lift Fm q) =
      DB.D.rot c (C.lift Fm (coreN g.1 q.1, L q.2)) := by
  have hgs := P.gs_pos
  have hS := npd_isOpen_tubeDom P
  let ψ : E3 × C2 → E3 × C2 := fun q => (coreN g.1 q.1, L q.2)
  have hψc : ContDiff ℝ ∞ ψ := ((coreN_contDiff g.2).comp contDiff_fst).prodMk (L.contDiff.comp contDiff_snd)
  have hψmaps : ∀ q ∈ tubeDom P, ψ q ∈ tubeDom P := by
    intro q hq
    refine ⟨?_, ?_⟩
    · show 0 < sqNorm (L q.2); rw [hL1]; exact hq.1
    · show P.gs * sqNorm (L q.2) < P.r1; rw [hL1]; exact hq.2
  have hψd : ∀ q v, fderiv ℝ ψ q v = (fderiv ℝ (coreN g.1) q.1 v.1, L v.2) := by
    intro q v
    have h1 : HasFDerivAt ψ (((fderiv ℝ (coreN g.1) q.1).comp (ContinuousLinearMap.fst ℝ E3 C2)).prod
        (L.comp (ContinuousLinearMap.snd ℝ E3 C2))) q := by
      refine HasFDerivAt.prodMk ?_ ?_
      · exact (((coreN_contDiff g.2).differentiable (by simp)) q.1).hasFDerivAt.comp q
          (ContinuousLinearMap.fst ℝ E3 C2).hasFDerivAt
      · exact L.hasFDerivAt.comp q (ContinuousLinearMap.snd ℝ E3 C2).hasFDerivAt
    rw [h1.fderiv]; rfl
  have hhPi : h.1 ∈ Pi := by rw [hh]; exact nph2_phiConj_mem_Pi g.2.1 Fm
  have hw : ((wPihat h : ℤ) : ℝ) = 1 := by
    have : wPihat h = 1 := by simp [wPihat, hhPi]
    rw [this]; simp
  have hf : ContMDiffOn 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) ∞ (fun q => C.lift Fm (ψ q)) (tubeDom P) :=
    (C.lift_smooth Fm).comp hψc.contMDiff.contMDiffOn hψmaps
  have hg2 : ContMDiffOn 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) ∞ (fun q => DB.D.lift h (C.lift Fm q)) (tubeDom P) :=
    (DB.D.lift_smooth h).comp_contMDiffOn (C.lift_smooth Fm)
  have hp : ∀ q ∈ tubeDom P, DB.D.proj (DB.D.lift h (C.lift Fm q)) = DB.D.proj (C.lift Fm (ψ q)) := fun q hq =>
    Subtype.ext (nph2_base_eq P DB.D C Fm g L hL1 hL4 h hh hq).symm
  have hθ : ∀ q ∈ tubeDom P, ∀ v : E3 × C2,
      DB.D.θ.val (DB.D.lift h (C.lift Fm q)) ![mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (fun q => DB.D.lift h (C.lift Fm q)) q v] =
        DB.D.θ.val (C.lift Fm (ψ q)) ![mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (fun q => C.lift Fm (ψ q)) q v] := by
    intro q hq v
    have hlift : MDifferentiableAt 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (C.lift Fm) q :=
      ((C.lift_smooth Fm).contMDiffAt (hS.mem_nhds hq)).mdifferentiableAt (by simp)
    have hliftψ : MDifferentiableAt 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (C.lift Fm) (ψ q) :=
      ((C.lift_smooth Fm).contMDiffAt (hS.mem_nhds (hψmaps q hq))).mdifferentiableAt (by simp)
    have hlh : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) (DB.D.lift h) (C.lift Fm q) :=
      ((DB.D.lift_smooth h) _).mdifferentiableAt (by simp)
    have hψm : MDifferentiableAt 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E3 × C2) ψ q :=
      (hψc.contMDiff q).mdifferentiableAt (by simp)
    have e2 : mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (fun q => DB.D.lift h (C.lift Fm q)) q v =
        mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (DB.D.lift h) (C.lift Fm q) (mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (C.lift Fm) q v) := by
      have := mfderiv_comp (I := 𝓘(ℝ, E3 × C2)) (I' := 𝓘(ℝ, E7)) (I'' := 𝓘(ℝ, E7)) q hlh hlift
      exact congrArg (fun T => T v) this
    have e1 : mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (fun q => C.lift Fm (ψ q)) q v =
        mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (C.lift Fm) (ψ q) (fderiv ℝ ψ q v) := by
      have := mfderiv_comp (I := 𝓘(ℝ, E3 × C2)) (I' := 𝓘(ℝ, E3 × C2)) (I'' := 𝓘(ℝ, E7)) q hliftψ hψm
      rw [mfderiv_eq_fderiv] at this
      exact congrArg (fun T => T v) this
    rw [e1, e2, npd_theta_lift DB.D h _ _, hw, one_mul, C.lift_theta Fm q hq v,
      C.lift_theta Fm (ψ q) (hψmaps q hq) _, hψd]
    -- the two expressions of the connection
    have hnorm : ‖P.gs • Xt q.2‖ < P.r1 := by
      rw [norm_smul, npd_norm_Xt, Real.norm_of_nonneg hgs.le]; exact hq.2
    have hinv := nph2_A_invariant P (C.A Fm) (C.A_smooth Fm) (C.A_radial Fm) (hodd) (2 * P.gs) Fm hdA g.2 h hh
      (fun y v => by
        have := heq h y v
        have hw1 : ((wPihat h : ℤ) : ℝ) = 1 := hw
        rw [hw1, one_mul] at this
        exact this) (q.1, P.gs • Xt q.2) hnorm (v.1, P.gs • fderiv ℝ Xt q.2 v.2)
    rw [nph2T_fderiv_apply g.2] at hinv
    simp only [nph2T] at hinv
    rw [nph2_theta_L L hL1 hL2, nph2_Xt_L' g L hL4, nph2_dXt_L g L hL4]
    simp only [map_smul] at hinv ⊢
    rw [← hinv]
  obtain ⟨c, hc⟩ := nph_unique_gen P DB.D hS (tubeDom_isPreconnected P) hf hg2 hp hθ
  exact ⟨c, hc⟩

/-- **`lift_pi_of_sigma`** (primed copy, same statement), assembled from the lemmas above. -/
theorem lift_pi_of_sigma' (P : Params) {half F' : Form2} (DB : DoubledBulk P half F')
    (hhalf : F' = (2 : ℝ) • half) (hcl : TauCeti.mextDerivₗ 𝓘(ℝ, E6) 2 F' = 0)
    (heq : FormEquivariant F') (hmono : ProductMonopole P F')
    (C : PreChart P DB.D) (hσ : LiftSigma P DB.D C.lift)
    (hodd : ∀ (Fm : Fam) (n X : E3) (w : E3 × E3), ‖X‖ < P.r1 → C.A Fm (n, -X) (w.1, -w.2) = - C.A Fm (n, X) w)
    (hdA : ∀ Fm, ∀ p : E3 × E3, 0 < ‖p.2‖ → ‖p.2‖ < P.r1 → ∀ u v : E3 × E3,
        fderiv ℝ (C.A Fm) p u v - fderiv ℝ (C.A Fm) p v u =
          formAt F' (chartF P Fm p.1 p.2) (fderiv ℝ (chartE6 P Fm) p u) (fderiv ℝ (chartE6 P Fm) p v) +
            2 * P.gs * solidAngleT p u v) : LiftPi P DB.D C.lift := by
  intro Fm g L hL1 hL2 hL3 hL4 q hq
  let h : Pihat := ⟨Phi Fm * g.1 * (Phi Fm)⁻¹, nearPlane_phiConj_mem (Pi_le_Pihat g.2.1) Fm⟩
  have hh : h.1 = Phi Fm * g.1 * (Phi Fm)⁻¹ := rfl
  obtain ⟨c, hc⟩ := nph2_const P DB heq C Fm (hodd Fm) (hdA Fm) g L hL1 hL2 hL4 h hh
  obtain ⟨n, hn⟩ := NPH4.nph4_rotation_trivial' P DB hhalf heq C Fm (hodd Fm) (hdA Fm) g L hL1 hL2 hL3 hL4 h hh c hc
  refine ⟨h, hh, ?_⟩
  have := hc q hq
  rw [hn, show 2 * Real.pi * (n : ℝ) = (n : ℝ) * (2 * Real.pi) by ring, rot_int_mul_two_pi] at this
  exact this.symm

end EinsteinSmallDiameter.Construction.PrequantumCert
