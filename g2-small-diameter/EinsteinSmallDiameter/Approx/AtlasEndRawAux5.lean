import EinsteinSmallDiameter.Approx.AtlasEndRawAux4

/-!
# Phi1RefReadingEnd4: the model reading of the hyperkähler triple along `ghF`
Along `ghF` (`x = x₀ + κ ghX3 w`, `θ(D ghF e₀) = κ`, `θ(D ghF e_{i+1}) = κ α_i(x)` with the Dirac potential
`α_i(y) = θ(hopf y)(D hopf(y) eᵢ)`, `dx_j(D ghF e_a) = κ δ_{a,j+1}`), `κ⁻² W_j^TN(D ghF e_a, D ghF e_b)` is an explicit
polynomial in `1, V(x), α_i(x)` with constant coefficients (`main_abG`).
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame AHEndAux

local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- the standard basis of `E4` (`e4G 0` is the circle direction). -/
noncomputable def e4G (a : Fin 4) : E4 := EuclideanSpace.single a 1

theorem e4_zeroG : e4G 0 = e0G := rfl

theorem e4_ofLp0G (a : Fin 4) : (e4G a).ofLp 0 = if a = 0 then 1 else 0 := by
  simp [e4G, PiLp.single_apply, eq_comm]

theorem ghX3_e4_applyG (a : Fin 4) (k : Fin 3) : (ghX3 (e4G a)) k = if a = k.succ then 1 else 0 := by
  fin_cases k <;> fin_cases a <;> simp [ghX3, e4G, PiLp.single_apply, Fin.succ] <;> rfl

theorem theta_phaseG (z v : C2) (φ : ℂ) (hφ : ‖φ‖ = 1) : theta (φ • z) (φ • v) = theta z v := by
  have h1 : Complex.normSq φ = 1 := by
    rw [Complex.normSq_eq_norm_sq, hφ]; norm_num
  unfold theta sqNorm
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.normSq_mul, h1, one_mul]
  have e1 : ∀ a b : ℂ, conj (φ * a) * (φ * b) = (conj φ * φ) * (conj a * b) := fun a b ↦ by
    simp only [map_mul]; ring
  have e2 : conj φ * φ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hφ]; norm_num
  rw [e1, e1, e2, one_mul, one_mul]

theorem ghF_eq_phaseG (P : Params) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) (w : E4) :
    ghF P north x₀ ψ₀ s w = Complex.exp (Complex.I * (((ψ₀ + ghκ P s * w.ofLp 0) / 4 : ℝ) : ℂ)) •
      ghHopf north (x₀ + ghκ P s • ghX3 w) := rfl

theorem ghF_dir_xG (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) (u' : E4) (hu' : u'.ofLp 0 = 0) :
    _root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w u' =
      Complex.exp (Complex.I * (((ψ₀ + ghκ P s * w.ofLp 0) / 4 : ℝ) : ℂ)) •
        _root_.fderiv ℝ (ghHopf north) (x₀ + ghκ P s • ghX3 w) (ghκ P s • ghX3 u') := by
  set κ := ghκ P s with hκ
  set x := x₀ + κ • ghX3 w with hx
  set Φ := Complex.exp (Complex.I * (((ψ₀ + κ * w.ofLp 0) / 4 : ℝ) : ℂ)) with hΦ
  have hF : DifferentiableAt ℝ (ghF P north x₀ ψ₀ s) w :=
    ((u1_contDiffAt_ghFG P AH north x₀ ψ₀ s hi h w hw.le).differentiableAt (by simp))
  have hH : DifferentiableAt ℝ (ghHopf north) x :=
    ((u1_contDiffAt_hopfG north x (u1_hcG P AH north x₀ s hi h w hw.le)).differentiableAt (by simp))
  have hline : ∀ t : ℝ, ghF P north x₀ ψ₀ s (w + t • u') = Φ • ghHopf north (x + t • (κ • ghX3 u')) := by
    intro t
    have h3 : ghX3 (w + t • u') = ghX3 w + t • ghX3 u' := by rw [map_add, map_smul]
    have h0 : (w + t • u').ofLp 0 = w.ofLp 0 := by
      rw [u1_E4_addG, prc_E4_smul, hu']; ring
    rw [ghF_eq_phaseG, h3, h0]
    congr 2
    rw [hx, smul_add, smul_comm κ t]; abel
  have hl : HasDerivAt (fun t : ℝ ↦ x + t • (κ • ghX3 u')) (κ • ghX3 u') 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (κ • ghX3 u')).const_add x
  have hHd : HasFDerivAt (ghHopf north) (_root_.fderiv ℝ (ghHopf north) x) (x + (0 : ℝ) • (κ • ghX3 u')) := by
    simpa using hH.hasFDerivAt
  have h1 := (hHd.comp_hasDerivAt (0 : ℝ) hl).const_smul Φ
  have hl2 : HasDerivAt (fun t : ℝ ↦ w + t • u') u' 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u').const_add w
  have hFd : HasFDerivAt (ghF P north x₀ ψ₀ s) (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w) (w + (0 : ℝ) • u') := by
    simpa using hF.hasFDerivAt
  have h2 := hFd.comp_hasDerivAt (0 : ℝ) hl2
  have hfun : (ghF P north x₀ ψ₀ s ∘ fun t : ℝ ↦ w + t • u') =
      Φ • (ghHopf north ∘ fun t : ℝ ↦ x + t • (κ • ghX3 u')) := by
    funext t; exact hline t
  rw [hfun] at h2
  exact h2.unique h1

/-- the Dirac potential `α_i(y) = θ(hopf y)(D hopf(y) eᵢ)`. -/
noncomputable def alphaFG (north : Bool) (y : E3) (i : Fin 3) : ℝ :=
  theta (ghHopf north y) (_root_.fderiv ℝ (ghHopf north) y (EuclideanSpace.single i 1))

theorem ghF_theta_xG (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) (i : Fin 3) :
    theta (ghF P north x₀ ψ₀ s w) (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w (e4G i.succ)) =
      ghκ P s * alphaFG north (x₀ + ghκ P s • ghX3 w) i := by
  have h0 : (e4G i.succ).ofLp 0 = 0 := by rw [e4_ofLp0G]; simp [Fin.succ_ne_zero]
  have h3 : ghX3 (e4G i.succ) = EuclideanSpace.single i 1 := by
    ext k
    rw [ghX3_e4_applyG]
    simp [PiLp.single_apply, Fin.succ_inj, eq_comm]
  rw [ghF_dir_xG P AH north x₀ ψ₀ s hi h hw _ h0, h3, ghF_eq_phaseG, map_smul]
  set Φ := Complex.exp (Complex.I * (((ψ₀ + ghκ P s * w.ofLp 0) / 4 : ℝ) : ℂ)) with hΦ
  rw [theta_phaseG _ _ Φ (by rw [hΦ, Complex.norm_exp]; simp), theta_smul'G]
  rfl

theorem ghF_theta_0G (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) :
    theta (ghF P north x₀ ψ₀ s w) (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w (e4G 0)) = ghκ P s := by
  have hF : DifferentiableAt ℝ (ghF P north x₀ ψ₀ s) w :=
    ((u1_contDiffAt_ghFG P AH north x₀ ψ₀ s hi h w hw.le).differentiableAt (by simp))
  have hzpos : 0 < sqNorm (ghF P north x₀ ψ₀ s w) := by
    have := (ghF_sqNorm_boundsG P AH north x₀ ψ₀ s hi h hw.le).1
    have := h.2.1; have := AH.two_lt_R₁; linarith
  rw [e4_zeroG, ghF_dpsiG P north x₀ ψ₀ s w hF, theta_circleG _ hzpos]
  ring

/-- the model row `θ̂_a = κ⁻¹ θ(D ghF e_a)`. -/
noncomputable def thHatG (north : Bool) (y : E3) : Fin 4 → ℝ := ![1, alphaFG north y 0, alphaFG north y 1, alphaFG north y 2]

theorem ghF_theta_hatG (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) (a : Fin 4) :
    theta (ghF P north x₀ ψ₀ s w) (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w (e4G a)) =
      ghκ P s * thHatG north (x₀ + ghκ P s • ghX3 w) a := by
  fin_cases a
  · simpa [thHatG] using ghF_theta_0G P AH north x₀ ψ₀ s hi h hw
  · simpa [thHatG] using ghF_theta_xG P AH north x₀ ψ₀ s hi h hw 0
  · simpa [thHatG] using ghF_theta_xG P AH north x₀ ψ₀ s hi h hw 1
  · simpa [thHatG] using ghF_theta_xG P AH north x₀ ψ₀ s hi h hw 2

theorem ghF_dx_basisG (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) (a : Fin 4) (k : Fin 3) :
    dx k (ghF P north x₀ ψ₀ s w) (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w (e4G a)) =
      ghκ P s * (if a = k.succ then 1 else 0) := by
  rw [ghF_dxG P AH north x₀ ψ₀ s hi h hw, ghX3_e4_applyG]

/-- **the model reading**: `κ⁻² W_j^TN(D ghF e_a, D ghF e_b)` in terms of `1, V(x), α_i(x)`. -/
theorem main_abG (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) (j : Fin 3) (a b : Fin 4) :
    (ghκ P s)⁻¹ ^ 2 * WTN j (ghF P north x₀ ψ₀ s w) (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w (e4G a))
        (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w (e4G b)) =
      (thHatG north (x₀ + ghκ P s • ghX3 w) a * (if b = j.succ then 1 else 0) -
          thHatG north (x₀ + ghκ P s • ghX3 w) b * (if a = j.succ then 1 else 0)) -
        Vfun (ghF P north x₀ ψ₀ s w) *
          ((if a = (j + 1).succ then 1 else 0) * (if b = (j + 2).succ then 1 else 0) -
            (if b = (j + 1).succ then 1 else 0) * (if a = (j + 2).succ then 1 else 0)) := by
  have hκ := (ghκ_posG P h.1).ne'
  unfold WTN
  rw [ghF_theta_hatG P AH north x₀ ψ₀ s hi h hw a, ghF_theta_hatG P AH north x₀ ψ₀ s hi h hw b,
    ghF_dx_basisG P AH north x₀ ψ₀ s hi h hw a j, ghF_dx_basisG P AH north x₀ ψ₀ s hi h hw b j,
    ghF_dx_basisG P AH north x₀ ψ₀ s hi h hw a (j + 1), ghF_dx_basisG P AH north x₀ ψ₀ s hi h hw b (j + 1),
    ghF_dx_basisG P AH north x₀ ψ₀ s hi h hw a (j + 2), ghF_dx_basisG P AH north x₀ ψ₀ s hi h hw b (j + 2)]
  field_simp

end Phi1RR2
end Approx
end EinsteinSmallDiameter
