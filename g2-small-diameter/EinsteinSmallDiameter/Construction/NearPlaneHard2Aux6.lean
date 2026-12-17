import EinsteinSmallDiameter.Construction.NearPlaneHard2Aux5
import EinsteinSmallDiameter.Construction.NearPlaneHard2Aux3
import EinsteinSmallDiameter.Construction.NearPlaneDoubledAux2
import EinsteinSmallDiameter.Construction.PrequantumDoubling

/-!
# Half-bundle chart and its constant equivariance (stages H2 and H3)

* `nph4_exists_lift_half` (H2): a lift `Ψ` of `Φ_F` to the half bundle `D₂` of a `DoubledBulk` with `Ψ^*θ₂ = ½ω` (scale `κ = 1/2`,
  gauge `A/2`) and `Ψ(n, e^{iα}z) = rot_{2α} Ψ(n, z)`; from the generalised construction `NPH4.nph_exists_lift`.
* `nph4_const_half` (H3): the half-bundle analogue of `nph2_const`: `D₂.lift π ∘ Ψ = rot_a ∘ Ψ ∘ ψ` with a constant `a`.
-/

open scoped ContDiff Manifold
open Topology ComplexConjugate
namespace EinsteinSmallDiameter.Construction.PrequantumCert
open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction AHEndModel
namespace NPH4

/-- `formAt` is linear in the form. -/
theorem nph4_formAt_smul (c : ℝ) (G : Form2) (y : H) (u v : E6) :
    formAt (c • G) y u v = c * formAt G y u v := by
  unfold formAt
  split_ifs with h
  · simp
  · simp

/-- The curvature identity for the half gauge `A/2`: `d(A/2) = formAt half + 2·(1/2) g_s Ω`. -/
theorem nph4_half_curv (P : Params) {half F' : Form2} (hhalf : F' = (2 : ℝ) • half)
    (A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ)) (hA : ContDiffOn ℝ ∞ A {p | ‖p.2‖ < P.r1}) (Fm : Fam)
    (hdA : ∀ p : E3 × E3, 0 < ‖p.2‖ → ‖p.2‖ < P.r1 → ∀ u v : E3 × E3,
        fderiv ℝ A p u v - fderiv ℝ A p v u =
          formAt F' (chartF P Fm p.1 p.2) (fderiv ℝ (chartE6 P Fm) p u) (fderiv ℝ (chartE6 P Fm) p v) +
            2 * P.gs * solidAngleT p u v) :
    ∀ p : E3 × E3, 0 < ‖p.2‖ → ‖p.2‖ < P.r1 → ∀ u v : E3 × E3,
        fderiv ℝ ((1 / 2 : ℝ) • A) p u v - fderiv ℝ ((1 / 2 : ℝ) • A) p v u =
          formAt half (chartF P Fm p.1 p.2) (fderiv ℝ (chartE6 P Fm) p u) (fderiv ℝ (chartE6 P Fm) p v) +
            2 * (1 / 2 : ℝ) * P.gs * solidAngleT p u v := by
  intro p hp0 hp u v
  have hUo : IsOpen {p : E3 × E3 | ‖p.2‖ < P.r1} := isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hd : DifferentiableAt ℝ A p := (hA.differentiableOn (by simp)).differentiableAt (hUo.mem_nhds hp)
  have h1 : fderiv ℝ ((1 / 2 : ℝ) • A) p = (1 / 2 : ℝ) • fderiv ℝ A p := (hd.hasFDerivAt.const_smul (1 / 2 : ℝ)).fderiv
  have h2 := hdA p hp0 hp u v
  rw [hhalf, nph4_formAt_smul] at h2
  rw [h1]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  linear_combination (1 / 2 : ℝ) * h2


/-- generic copy of `npd_theta_lift`. -/
theorem npd4_theta_lift {P : Params} {F' : Form2} {G : Type} [Group G] {act : G →* Equiv.Perm HcircOpens}
    {w : G →* ℤˣ} (D : GDat P F' G act w) (g : G) (p : D.P) (u : TangentSpace 𝓘(ℝ, E7) p) :
    D.θ.val (D.lift g p) ![mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (D.lift g) p u] = ((w g : ℤ) : ℝ) * D.θ.val p ![u] := by
  have h := congrArg (fun φ : TauCeti.SmoothForm 𝓘(ℝ, E7) D.P ℝ 1 => φ.val p ![u]) (D.lift_θ g)
  simp only [NearPlaneAux.mpb_one] at h
  rw [h]
  rfl

theorem nph4_phiConj_mem_Pi {π : Equiv.Perm H} (hπ : π ∈ Pi) (F : Fam) : Phi F * π * (Phi F)⁻¹ ∈ Pi := by
  cases F
  · simpa [Phi] using hπ
  · exact (Phi3_normalises.2.1 π hπ).1
  · exact (Phi1_normalises.2.1 π hπ).1
  · exact (Phi2_normalises.2.1 π hπ).1

/-- `Xt (L z)` is `Xt z` with the signs `(s₄, s₅, s₆)` of `g`. -/
theorem nph4_Xt_L (g : coreGroup) (L : C2 →L[ℝ] C2)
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

/-- **H3: constancy of the equivariance of the half chart.** `Ψ` solves `LSol P (1/2) D₂ A Fm` (so `Ψ^*θ₂ = ½ g_s θ_model + A`).
For `π ∈ Π` with `π = Φ_F g Φ_F⁻¹`, `g ∈ coreGroup`, and `ψ q = (coreN g n, L z)`, `D₂.lift π ∘ Ψ = rot_a ∘ Ψ ∘ ψ` for a CONSTANT `a`.
Copy of `nph2_const`; hypotheses on `A` (already the half gauge `A₂`): radial, odd, `dA = formAt half + g_s Ω`, and `half` is `Π`-invariant. -/
theorem nph4_const_half (P : Params) {half : Form2} (D₂ : GDat P half Pi actPi 1)
    (A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ)) (hA : ContDiffOn ℝ ∞ A {p | ‖p.2‖ < P.r1})
    (hrad : ∀ n X, A (n, X) (0, X) = 0)
    (hodd : ∀ (n X : E3) (w : E3 × E3), ‖X‖ < P.r1 → A (n, -X) (w.1, -w.2) = - A (n, X) w)
    (Fm : Fam)
    (hdA : ∀ p : E3 × E3, 0 < ‖p.2‖ → ‖p.2‖ < P.r1 → ∀ u v : E3 × E3,
        fderiv ℝ A p u v - fderiv ℝ A p v u =
          formAt half (chartF P Fm p.1 p.2) (fderiv ℝ (chartE6 P Fm) p u) (fderiv ℝ (chartE6 P Fm) p v) +
            2 * (1 / 2 : ℝ) * P.gs * solidAngleT p u v)
    (hG : ∀ (π : Pi) (y : HcircOpens) (v : Fin 2 → E6),
      half.val (actPihat (piHat π) y) (fun i => mfderiv 𝓘(ℝ, E6) 𝓘(ℝ, E6) (actPihat (piHat π)) y (v i)) = half.val y v)
    {Ψ : E3 × C2 → D₂.P} (hΨ : LSol P (1 / 2 : ℝ) D₂ A Fm (tubeDom P) Ψ)
    (g : coreGroup) (L : C2 →L[ℝ] C2)
    (hL1 : ∀ z, sqNorm (L z) = sqNorm z) (hL2 : ∀ z, L (Complex.I • z) = Complex.I • L z)
    (hL4 : ∀ z, xh (L z) = Matrix.mulVec ((rho g : SO3) : Matrix (Fin 3) (Fin 3) ℝ) (xh z))
    (π : Pi) (hπ : π.1 = Phi Fm * g.1 * (Phi Fm)⁻¹) :
    ∃ a : ℝ, ∀ q ∈ tubeDom P, D₂.lift π (Ψ q) = D₂.rot a (Ψ (coreN g.1 q.1, L q.2)) := by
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
  let h : Pihat := piHat π
  have hh : h.1 = Phi Fm * g.1 * (Phi Fm)⁻¹ := hπ
  have hf : ContMDiffOn 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) ∞ (fun q => Ψ (ψ q)) (tubeDom P) :=
    hΨ.1.comp hψc.contMDiff.contMDiffOn hψmaps
  have hg2 : ContMDiffOn 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) ∞ (fun q => D₂.lift π (Ψ q)) (tubeDom P) :=
    (D₂.lift_smooth π).comp_contMDiffOn hΨ.1
  have hp : ∀ q ∈ tubeDom P, D₂.proj (D₂.lift π (Ψ q)) = D₂.proj (Ψ (ψ q)) := by
    intro q hq
    apply Subtype.ext
    have hqL : ψ q ∈ tubeDom P := hψmaps q hq
    rw [hΨ.2.1 _ hqL, D₂.proj_lift]
    show ((actPihat (piHat π) (D₂.proj (Ψ q)) : HcircOpens) : H) = _
    rw [actPihat_apply_coe, hΨ.2.1 q hq]
    symm
    show chartF P Fm (coreN g.1 q.1) (P.gs • Xt (L q.2)) = ((piHat π).1 : H → H) (nphPhi P Fm q)
    unfold nphPhi
    rw [nph4_Xt_L g L hL4]
    have h1 : ∀ y : H, (Phi Fm)⁻¹ (Phi Fm y) = y := fun y => by simp
    have hh' : ((piHat π).1 : Equiv.Perm H) = Phi Fm * g.1 * (Phi Fm)⁻¹ := hπ
    rw [hh', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    unfold chartF
    rw [h1, stab_prodChart g.2]
    congr 1
    simp [prodChart]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp
  have hθ : ∀ q ∈ tubeDom P, ∀ v : E3 × C2,
      D₂.θ.val (D₂.lift π (Ψ q)) ![mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (fun q => D₂.lift π (Ψ q)) q v] =
        D₂.θ.val (Ψ (ψ q)) ![mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (fun q => Ψ (ψ q)) q v] := by
    intro q hq v
    have hlift : MDifferentiableAt 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) Ψ q :=
      (hΨ.1.contMDiffAt (hS.mem_nhds hq)).mdifferentiableAt (by simp)
    have hliftψ : MDifferentiableAt 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) Ψ (ψ q) :=
      (hΨ.1.contMDiffAt (hS.mem_nhds (hψmaps q hq))).mdifferentiableAt (by simp)
    have hlh : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) (D₂.lift π) (Ψ q) :=
      ((D₂.lift_smooth π) _).mdifferentiableAt (by simp)
    have hψm : MDifferentiableAt 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E3 × C2) ψ q :=
      (hψc.contMDiff q).mdifferentiableAt (by simp)
    have e2 : mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (fun q => D₂.lift π (Ψ q)) q v =
        mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (D₂.lift π) (Ψ q) (mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) Ψ q v) := by
      have := mfderiv_comp (I := 𝓘(ℝ, E3 × C2)) (I' := 𝓘(ℝ, E7)) (I'' := 𝓘(ℝ, E7)) q hlh hlift
      exact congrArg (fun T => T v) this
    have e1 : mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (fun q => Ψ (ψ q)) q v =
        mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) Ψ (ψ q) (fderiv ℝ ψ q v) := by
      have := mfderiv_comp (I := 𝓘(ℝ, E3 × C2)) (I' := 𝓘(ℝ, E3 × C2)) (I'' := 𝓘(ℝ, E7)) q hliftψ hψm
      rw [mfderiv_eq_fderiv] at this
      exact congrArg (fun T => T v) this
    have hw1 : (((1 : Pi →* ℤˣ) π : ℤˣ) : ℤ) = 1 := by simp
    rw [e1, e2, npd4_theta_lift D₂ π _ _, hw1, Int.cast_one, one_mul, hΨ.2.2 q hq v,
      hΨ.2.2 (ψ q) (hψmaps q hq) _, hψd]
    have hnorm : ‖P.gs • Xt q.2‖ < P.r1 := by
      rw [norm_smul, npd_norm_Xt, Real.norm_of_nonneg hgs.le]; exact hq.2
    have hinv := nph2_A_invariant P A hA hrad hodd (2 * (1 / 2 : ℝ) * P.gs) Fm hdA g.2 h hh
      (fun y v => hG π y v) (q.1, P.gs • Xt q.2) hnorm (v.1, P.gs • fderiv ℝ Xt q.2 v.2)
    rw [nph2T_fderiv_apply g.2] at hinv
    simp only [nph2T] at hinv
    unfold nphOmegaK
    rw [nph2_theta_L L hL1 hL2, nph2_Xt_L' g L hL4, nph2_dXt_L g L hL4]
    simp only [map_smul] at hinv ⊢
    rw [← hinv]
  obtain ⟨c, hc⟩ := nph_unique_gen P D₂ hS (tubeDom_isPreconnected P) hf hg2 hp hθ
  exact ⟨c, hc⟩

/-- `half` is `Π`-invariant when `F' = 2 • half` is `Π̂`-equivariant (`w = 1` on `Π`). -/
theorem nph4_half_invariant {half F' : Form2} (hhalf : F' = (2 : ℝ) • half) (heq : FormEquivariant F')
    (π : Pi) (y : HcircOpens) (v : Fin 2 → E6) :
    half.val (actPihat (piHat π) y) (fun i => mfderiv 𝓘(ℝ, E6) 𝓘(ℝ, E6) (actPihat (piHat π)) y (v i)) = half.val y v := by
  have h := heq (piHat π) y v
  have hw : wPihat (piHat π) = 1 := by simp [wPihat, show (piHat π).1 ∈ Pi from π.2]
  rw [hw, hhalf] at h
  simp at h
  change (2 : ℝ) * _ = (2 : ℝ) * half.val y v at h
  linarith

/-- **H2: the half chart.** For `A` with `dA = formAt F' + 2 g_s Ω` (the gauge of the bulk chart), there is a lift `Ψ` of `Φ_F` to the half
bundle `D₂` of `DB` with `Ψ^*θ₂ = ½ ω` (i.e. `LSol P (1/2) D₂ (A/2)`) and `Ψ(n, e^{iα} z) = rot_{2α} Ψ(n, z)`. -/
theorem nph4_exists_lift_half (P : Params) {half F' : Form2} (DB : DoubledBulk P half F') (hhalf : F' = (2 : ℝ) • half)
    (A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ)) (hA : ContDiffOn ℝ ∞ A {p | ‖p.2‖ < P.r1}) (Fm : Fam)
    (hdA : ∀ p : E3 × E3, 0 < ‖p.2‖ → ‖p.2‖ < P.r1 → ∀ u v : E3 × E3,
        fderiv ℝ A p u v - fderiv ℝ A p v u =
          formAt F' (chartF P Fm p.1 p.2) (fderiv ℝ (chartE6 P Fm) p u) (fderiv ℝ (chartE6 P Fm) p v) +
            2 * P.gs * solidAngleT p u v) :
    ∃ Ψ : E3 × C2 → DB.D₂.P, LSol P (1 / 2 : ℝ) DB.D₂ ((1 / 2 : ℝ) • A) Fm (tubeDom P) Ψ ∧
      ∀ q ∈ tubeDom P, ∀ α : ℝ, Ψ (q.1, Complex.exp (α * Complex.I) • q.2) = DB.D₂.rot (2 * α) (Ψ q) := by
  obtain ⟨Ψ, hΨ, hc⟩ := nph_exists_lift (κ := (1 / 2 : ℝ)) P DB.D₂ ((1 / 2 : ℝ) • A) (hA.const_smul (1 / 2 : ℝ)) Fm
    (nph4_half_curv P hhalf A hA Fm hdA)
  refine ⟨Ψ, hΨ, fun q hq α => ?_⟩
  rw [hc q hq α]
  congr 1
  ring

end NPH4
end EinsteinSmallDiameter.Construction.PrequantumCert
