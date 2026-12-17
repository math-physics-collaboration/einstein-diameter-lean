import EinsteinSmallDiameter.Construction.NearPlaneHard2Aux6
import EinsteinSmallDiameter.Construction.NearPlaneDoubled2
import EinsteinSmallDiameter.Construction.NearPlaneDoubledAux4

/-!
# The second half-bundle chart (stage H4)

For a reflection `g_F ∈ Π̂ ∖ Π` of the base plane of `F` and `π₀ ∈ Π` with `π̂₀ = g_F σ̂`, `Ψ' q = D₂.lift π₀⁻¹ (Ψ (n, J z))` lies over `σ̂ (Φ_F q)`
(`nph4_second_proj`, i.e. `DblCompat D₂ (Ψ q) (Ψ' q)`), is smooth and has `θ₂`-velocity `−ω_κ` (`nph4_second_theta`).
-/
open scoped ContDiff Manifold
open Topology ComplexConjugate
namespace EinsteinSmallDiameter.Construction.PrequantumCert
open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction AHEndModel
namespace NPH4

/-- `σ̂ ∉ Π`: `w σ̂ = −1`. -/
theorem nph4_wPihat_sigmaHat : wPihat sigmaHat = -1 := by
  have h : sigmaHat.1 ∉ Pi := sigma_not_mem_Pi
  classical simp only [wPihat, MonoidHom.coe_mk, OneHom.coe_mk, if_neg h]

/-- `g_F σ̂ ∈ Π` for a reflection `g_F` of `Π̂ ∖ Π`. -/
theorem nph4_gF_sigma_mem {gF : Pihat} (hw : wPihat gF = -1) : (gF * sigmaHat).1 ∈ Pi := by
  by_contra h
  have h1 : wPihat (gF * sigmaHat) = -1 := by
    classical simp only [wPihat, MonoidHom.coe_mk, OneHom.coe_mk, if_neg h]
  rw [map_mul, hw, nph4_wPihat_sigmaHat] at h1
  exact absurd h1 (by decide)

/-- `π₀ ∈ Π` with `π̂₀ = g_F σ̂` exists. -/
theorem nph4_exists_pi0 {gF : Pihat} (hw : wPihat gF = -1) : ∃ π₀ : Pi, piHat π₀ = gF * sigmaHat :=
  ⟨⟨(gF * sigmaHat).1, nph4_gF_sigma_mem hw⟩, Subtype.ext rfl⟩

/-- **H4, base part:** `Ψ' q = D₂.lift π₀⁻¹ (Ψ (n, J z))` lies over `σ̂ (Φ_F q)`. -/
theorem nph4_second_proj (P : Params) {half : Form2} (D₂ : GDat P half Pi actPi 1) (Fm : Fam)
    {Ψ : E3 × C2 → D₂.P} {A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ)} {κ : ℝ}
    (hΨ : LSol P κ D₂ A Fm (tubeDom P) Ψ) (gF : Pihat) (hwF : wPihat gF = -1)
    (hgF : ∀ n X : E3, gF.1 (chartF P Fm n X) = chartF P Fm n (-X)) (π₀ : Pi) (hπ₀ : piHat π₀ = gF * sigmaHat)
    {q : E3 × C2} (hq : q ∈ tubeDom P) :
    DblCompat D₂ (Ψ q) (D₂.lift π₀⁻¹ (Ψ (q.1, Jq q.2))) := by
  unfold DblCompat
  apply Subtype.ext
  rw [D₂.proj_lift]
  show ((actPihat (piHat π₀⁻¹) (D₂.proj (Ψ (q.1, Jq q.2))) : HcircOpens) : H) = ((actPihat sigmaHat (D₂.proj (Ψ q)) : HcircOpens) : H)
  rw [actPihat_apply_coe, actPihat_apply_coe, hΨ.2.1 (q.1, Jq q.2) (npd_Jf_maps P hq), hΨ.2.1 q hq]
  have hJ : nphPhi P Fm (q.1, Jq q.2) = gF.1 (nphPhi P Fm q) := by
    unfold nphPhi
    rw [hgF, show (Jq q.2) = Jq q.2 from rfl]
    simp only [npd_Xt_J, smul_neg]
  have e : piHat π₀⁻¹ = (piHat π₀)⁻¹ := Subtype.ext rfl
  rw [hJ, e, hπ₀, mul_inv_rev]
  show (sigma⁻¹ * (gF.1)⁻¹) (gF.1 (nphPhi P Fm q)) = sigma (nphPhi P Fm q)
  rw [Equiv.Perm.mul_apply, sigma_inv]; simp


/-- **H4, smoothness and connection of the second chart** `Ψ' q = D₂.lift π₀⁻¹ (Ψ (n, J z))`: smooth on the tube, and
`θ₂(dΨ' v) = −ω_κ(v)` (`J^*θ_model = −θ_model`, `Xt ∘ J = −Xt`, `A` odd, `lift` preserves `θ₂`, `w = 1` on `Π`). -/
theorem nph4_second_theta (P : Params) {half : Form2} (D₂ : GDat P half Pi actPi 1) (Fm : Fam)
    {Ψ : E3 × C2 → D₂.P} {A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ)} {κ : ℝ}
    (hΨ : LSol P κ D₂ A Fm (tubeDom P) Ψ)
    (hodd : ∀ (n X : E3) (w : E3 × E3), ‖X‖ < P.r1 → A (n, -X) (w.1, -w.2) = - A (n, X) w) (π₀ : Pi) :
    ContMDiffOn 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) ∞ (fun q : E3 × C2 => D₂.lift π₀⁻¹ (Ψ (q.1, Jq q.2))) (tubeDom P) ∧
    ∀ q ∈ tubeDom P, ∀ v : E3 × C2,
      D₂.θ.val (D₂.lift π₀⁻¹ (Ψ (q.1, Jq q.2)))
        ![mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (fun q : E3 × C2 => D₂.lift π₀⁻¹ (Ψ (q.1, Jq q.2))) q v] =
        - nphOmegaK P κ A q v := by
  have hS := npd_isOpen_tubeDom P
  have hΨJ : ContMDiffOn 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) ∞ (fun q : E3 × C2 => Ψ (q.1, Jq q.2)) (tubeDom P) :=
    hΨ.1.comp npdJf.contMDiff.contMDiffOn (fun q hq => npd_Jf_maps P hq)
  refine ⟨(D₂.lift_smooth π₀⁻¹).comp_contMDiffOn hΨJ, fun q hq v => ?_⟩
  have hJc : ContMDiff 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E3 × C2) ∞ npdJf := npdJf.contMDiff
  have hJ : MDifferentiableAt 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E3 × C2) npdJf q := (hJc q).mdifferentiableAt (by simp)
  have hJd : mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E3 × C2) npdJf q v = npdJf v := by
    rw [mfderiv_eq_fderiv, npdJf.fderiv]; rfl
  have hL : MDifferentiableAt 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) Ψ (npdJf q) :=
    (hΨ.1.contMDiffAt (hS.mem_nhds (npd_Jf_maps P hq))).mdifferentiableAt (by simp)
  have hD : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) (D₂.lift π₀⁻¹) (Ψ (npdJf q)) :=
    ((D₂.lift_smooth π₀⁻¹) _).mdifferentiableAt (by simp)
  have e1 : mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (fun q : E3 × C2 => Ψ (q.1, Jq q.2)) q v =
      mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) Ψ (npdJf q) (npdJf v) := by
    have := mfderiv_comp (I := 𝓘(ℝ, E3 × C2)) (I' := 𝓘(ℝ, E3 × C2)) (I'' := 𝓘(ℝ, E7)) q hL hJ
    have h2 : mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (fun q : E3 × C2 => Ψ (q.1, Jq q.2)) q v =
        mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) Ψ (npdJf q) (mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E3 × C2) npdJf q v) :=
      congrArg (fun L => L v) this
    rw [hJd] at h2
    exact h2
  have hΨJd : MDifferentiableAt 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (fun q : E3 × C2 => Ψ (q.1, Jq q.2)) q :=
    (hΨJ.contMDiffAt (hS.mem_nhds hq)).mdifferentiableAt (by simp)
  have e2 : mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (fun q : E3 × C2 => D₂.lift π₀⁻¹ (Ψ (q.1, Jq q.2))) q v =
      mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (D₂.lift π₀⁻¹) (Ψ (npdJf q))
        (mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (fun q : E3 × C2 => Ψ (q.1, Jq q.2)) q v) := by
    have := mfderiv_comp (I := 𝓘(ℝ, E3 × C2)) (I' := 𝓘(ℝ, E7)) (I'' := 𝓘(ℝ, E7)) q hD hΨJd
    exact congrArg (fun L => L v) this
  have hw1 : (((1 : Pi →* ℤˣ) π₀⁻¹ : ℤˣ) : ℤ) = 1 := by simp
  have L1 := hΨ.2.2 (npdJf q) (npd_Jf_maps P hq) (npdJf v)
  have hX : ‖P.gs • Xt q.2‖ < P.r1 := by
    rw [norm_smul, npd_norm_Xt, Real.norm_of_nonneg P.gs_pos.le]; exact hq.2
  have hodd' := hodd q.1 (P.gs • Xt q.2) (v.1, P.gs • fderiv ℝ Xt q.2 v.2) hX
  show D₂.θ.val (D₂.lift π₀⁻¹ (Ψ (npdJf q))) ![mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7)
    (fun q : E3 × C2 => D₂.lift π₀⁻¹ (Ψ (q.1, Jq q.2))) q v] = _
  rw [e2, e1, npd4_theta_lift D₂ π₀⁻¹ _ _, hw1, Int.cast_one, one_mul, L1]
  unfold nphOmegaK
  simp only [npdJf_apply, npd_theta_J, npd_Xt_J, npd_fderiv_Xt_J, smul_neg]
  simp only [] at hodd'
  rw [hodd']
  ring

end NPH4
end EinsteinSmallDiameter.Construction.PrequantumCert
