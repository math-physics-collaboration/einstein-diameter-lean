import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# `ChartNormAT`: the abstract Koszul step of `bt_chart_norm` (`ChartNorm*`)

A matrix-valued coframe `Λ : V → End V` (the scaled reading `ρ⁻¹ (θ,e)∘dΦ`) whose pulled-back metric
`Ŝ = Λ^† G Λ` and whose exterior derivative `dΛ = Cst(Λ·,Λ·)` are controlled has controlled first and
second derivatives (Koszul formula, in the duality form: no explicit inverse is used).
-/

open scoped InnerProductSpace
open Filter

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace EinsteinSmallDiameter
namespace Approx
namespace ChartNorm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Pointwise algebra: `N` with `⟪N a b, Y c⟫ + ⟪N a c, Y b⟫ = s` and `⟪N a b - N b a, Y c⟫ = q`
is bounded by `s, q` (and `1/κ`, `κ` the lower bound of `Y`). -/
theorem koszul_bound (Y : V →L[ℝ] V) {κ : ℝ} (hκ : 0 < κ) (hY : ∀ c, κ * ‖c‖ ≤ ‖Y c‖)
    (N : V → V → V) (s q : V → V → V → ℝ) {σ σ' : ℝ} (hσ0 : 0 ≤ σ) (hσ0' : 0 ≤ σ')
    (hs : ∀ a b c, ⟪N a b, Y c⟫_ℝ + ⟪N a c, Y b⟫_ℝ = s a b c)
    (hq : ∀ a b c, ⟪N a b - N b a, Y c⟫_ℝ = q a b c)
    (hσ : ∀ a b c, |s a b c| ≤ σ * ‖a‖ * ‖b‖ * ‖c‖)
    (hσ' : ∀ a b c, |q a b c| ≤ σ' * ‖a‖ * ‖b‖ * ‖c‖) (a b : V) :
    ‖N a b‖ ≤ 3 * (σ + σ') / (2 * κ) * ‖a‖ * ‖b‖ := by
  have hinj : Function.Injective (Y : V →ₗ[ℝ] V) := by
    refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
    have := hY c
    have hc' : Y c = 0 := hc
    rw [hc', norm_zero] at this
    have : ‖c‖ ≤ 0 := by nlinarith [norm_nonneg c]
    exact norm_le_zero_iff.1 this
  have hsurj : Function.Surjective (Y : V →ₗ[ℝ] V) := LinearMap.injective_iff_surjective.1 hinj
  obtain ⟨c, hc⟩ := hsurj (N a b)
  have hc' : Y c = N a b := hc
  -- the identity for T
  have T : ∀ x y z, ⟪N x y, Y z⟫_ℝ = ⟪N x y, Y z⟫_ℝ := fun _ _ _ => rfl
  have key : 2 * ⟪N a b, Y c⟫_ℝ = s a b c + s b c a - s c a b + q a b c - q a c b - q b c a := by
    have h1 := hs a b c
    have h2 := hs b c a
    have h3 := hs c a b
    have h4 := hq a b c
    have h5 := hq a c b
    have h6 := hq b c a
    simp only [inner_sub_left] at h4 h5 h6
    linarith
  have hb : ‖N a b‖ ^ 2 = ⟪N a b, Y c⟫_ℝ := by
    rw [hc', real_inner_self_eq_norm_sq]
  have hcn : ‖c‖ ≤ ‖N a b‖ / κ := by
    rw [le_div_iff₀ hκ, mul_comm]
    have := hY c
    rwa [hc'] at this
  have hbound : 2 * ‖N a b‖ ^ 2 ≤ 3 * (σ + σ') * ‖a‖ * ‖b‖ * ‖c‖ := by
    rw [hb, key]
    have e1 := hσ a b c
    have e2 := hσ b c a
    have e3 := hσ c a b
    have e4 := hσ' a b c
    have e5 := hσ' a c b
    have e6 := hσ' b c a
    have a1 := (abs_le.1 e1)
    have a2 := (abs_le.1 e2)
    have a3 := (abs_le.1 e3)
    have a4 := (abs_le.1 e4)
    have a5 := (abs_le.1 e5)
    have a6 := (abs_le.1 e6)
    nlinarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, a6.1, a6.2]
  have hRHS : 0 ≤ 3 * (σ + σ') / (2 * κ) * ‖a‖ * ‖b‖ := by positivity
  by_cases hz : ‖N a b‖ = 0
  · rw [hz]; exact hRHS
  · have hpos : 0 < ‖N a b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    have h1 : 3 * (σ + σ') * ‖a‖ * ‖b‖ * ‖c‖ ≤ 3 * (σ + σ') * ‖a‖ * ‖b‖ * (‖N a b‖ / κ) := by
      gcongr
    have h2 : 2 * ‖N a b‖ ^ 2 ≤ 3 * (σ + σ') * ‖a‖ * ‖b‖ * (‖N a b‖ / κ) := hbound.trans h1
    have h3 : 2 * ‖N a b‖ ≤ 3 * (σ + σ') * ‖a‖ * ‖b‖ / κ := by
      have : ‖N a b‖ * (2 * ‖N a b‖) ≤ ‖N a b‖ * (3 * (σ + σ') * ‖a‖ * ‖b‖ / κ) := by
        calc ‖N a b‖ * (2 * ‖N a b‖) = 2 * ‖N a b‖ ^ 2 := by ring
          _ ≤ _ := h2
          _ = _ := by ring
      exact le_of_mul_le_mul_left this hpos
    calc ‖N a b‖ ≤ 3 * (σ + σ') * ‖a‖ * ‖b‖ / κ / 2 := by linarith
      _ = _ := by ring


/-- The hypotheses of the abstract Koszul step. -/
structure KData (U : Set V) (Λ G Sh : V → V →L[ℝ] V) (Cst : V → V →L[ℝ] V →L[ℝ] V) (M μ : ℝ) : Prop where
  isOpen : IsOpen U
  hM : 0 < M
  hμ : 0 < μ
  cΛ : ContDiffOn ℝ 2 Λ U
  cG : ContDiffOn ℝ 2 G U
  cS : ContDiffOn ℝ 2 Sh U
  cC : ContDiffOn ℝ 1 Cst U
  hSdef : ∀ p ∈ U, ∀ u v, ⟪u, Sh p v⟫_ℝ = ⟪Λ p u, G p (Λ p v)⟫_ℝ
  hGsa : ∀ p ∈ U, ∀ u v, ⟪u, G p v⟫_ℝ = ⟪G p u, v⟫_ℝ
  hlow : ∀ p ∈ U, ∀ u, μ * ‖u‖ ^ 2 ≤ ⟪u, Sh p u⟫_ℝ
  hstr : ∀ p ∈ U, ∀ u v, fderiv ℝ Λ p u v - fderiv ℝ Λ p v u = Cst p (Λ p u) (Λ p v)
  bΛ : ∀ p ∈ U, ‖Λ p‖ ≤ M
  bG : ∀ p ∈ U, ‖G p‖ ≤ M
  bDG : ∀ p ∈ U, ‖fderiv ℝ G p‖ ≤ M
  bDS : ∀ p ∈ U, ‖fderiv ℝ Sh p‖ ≤ M
  bD2S : ∀ p ∈ U, ∀ e a c, ‖fderiv ℝ (fderiv ℝ Sh) p e a c‖ ≤ M * ‖e‖ * ‖a‖ * ‖c‖
  bC : ∀ p ∈ U, ‖Cst p‖ ≤ M
  bDC : ∀ p ∈ U, ∀ e a b, ‖fderiv ℝ Cst p e a b‖ ≤ M * ‖e‖ * ‖a‖ * ‖b‖
  bD2G : ∀ p ∈ U, ∀ e a x, ‖fderiv ℝ (fderiv ℝ G) p e a x‖ ≤ M * (1 + ‖fderiv ℝ Λ p‖) * ‖e‖ * ‖a‖ * ‖x‖

section Stage
variable {U : Set V} {Λ G Sh : V → V →L[ℝ] V} {Cst : V → V →L[ℝ] V →L[ℝ] V} {M μ : ℝ}

theorem KData.dΛ (K : KData U Λ G Sh Cst M μ) {p : V} (hp : p ∈ U) : DifferentiableAt ℝ Λ p :=
  (K.cΛ.contDiffAt (K.isOpen.mem_nhds hp)).differentiableAt (by norm_num)
theorem KData.dG (K : KData U Λ G Sh Cst M μ) {p : V} (hp : p ∈ U) : DifferentiableAt ℝ G p :=
  (K.cG.contDiffAt (K.isOpen.mem_nhds hp)).differentiableAt (by norm_num)
theorem KData.dS (K : KData U Λ G Sh Cst M μ) {p : V} (hp : p ∈ U) : DifferentiableAt ℝ Sh p :=
  (K.cS.contDiffAt (K.isOpen.mem_nhds hp)).differentiableAt (by norm_num)
theorem KData.dC (K : KData U Λ G Sh Cst M μ) {p : V} (hp : p ∈ U) : DifferentiableAt ℝ Cst p :=
  (K.cC.contDiffAt (K.isOpen.mem_nhds hp)).differentiableAt (by norm_num)
theorem KData.ddΛ (K : KData U Λ G Sh Cst M μ) {p : V} (hp : p ∈ U) : DifferentiableAt ℝ (fderiv ℝ Λ) p :=
  ((K.cΛ.contDiffAt (K.isOpen.mem_nhds hp)).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
theorem KData.ddG (K : KData U Λ G Sh Cst M μ) {p : V} (hp : p ∈ U) : DifferentiableAt ℝ (fderiv ℝ G) p :=
  ((K.cG.contDiffAt (K.isOpen.mem_nhds hp)).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
theorem KData.ddS (K : KData U Λ G Sh Cst M μ) {p : V} (hp : p ∈ U) : DifferentiableAt ℝ (fderiv ℝ Sh) p :=
  ((K.cS.contDiffAt (K.isOpen.mem_nhds hp)).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

/-- differentiating `⟪b, Ŝ c⟫ = ⟪Λ b, GΛ c⟫`. -/
theorem KData.id1 (K : KData U Λ G Sh Cst M μ) {p : V} (hp : p ∈ U) (a b c : V) :
    ⟪b, fderiv ℝ Sh p a c⟫_ℝ = ⟪fderiv ℝ Λ p a b, G p (Λ p c)⟫_ℝ + ⟪fderiv ℝ Λ p a c, G p (Λ p b)⟫_ℝ +
      ⟪Λ p b, fderiv ℝ G p a (Λ p c)⟫_ℝ := by
  have hev : (fun q => ⟪b, Sh q c⟫_ℝ) =ᶠ[nhds p] (fun q => ⟪Λ q b, G q (Λ q c)⟫_ℝ) := by
    filter_upwards [K.isOpen.mem_nhds hp] with q hq using K.hSdef q hq b c
  have h : fderiv ℝ (fun q => ⟪b, Sh q c⟫_ℝ) p a = fderiv ℝ (fun q => ⟪Λ q b, G q (Λ q c)⟫_ℝ) p a := by
    rw [hev.fderiv_eq]
  have dS' : DifferentiableAt ℝ (fun q => Sh q c) p := (K.dS hp).clm_apply (differentiableAt_const c : DifferentiableAt ℝ (fun _ : V => c) p)
  have dΛb : DifferentiableAt ℝ (fun q => Λ q b) p := (K.dΛ hp).clm_apply (differentiableAt_const b : DifferentiableAt ℝ (fun _ : V => b) p)
  have dΛc : DifferentiableAt ℝ (fun q => Λ q c) p := (K.dΛ hp).clm_apply (differentiableAt_const c : DifferentiableAt ℝ (fun _ : V => c) p)
  have dGΛ : DifferentiableAt ℝ (fun q => G q (Λ q c)) p := (K.dG hp).clm_apply dΛc
  rw [fderiv_inner_apply ℝ (differentiableAt_const b : DifferentiableAt ℝ (fun _ : V => b) p) dS',
    fderiv_inner_apply ℝ dΛb dGΛ] at h
  rw [fderiv_clm_apply (K.dΛ hp) (differentiableAt_const b : DifferentiableAt ℝ (fun _ : V => b) p)] at h
  rw [fderiv_clm_apply (K.dG hp) dΛc] at h
  rw [fderiv_clm_apply (K.dΛ hp) (differentiableAt_const c : DifferentiableAt ℝ (fun _ : V => c) p)] at h
  rw [fderiv_clm_apply (K.dS hp) (differentiableAt_const c : DifferentiableAt ℝ (fun _ : V => c) p)] at h
  simp only [fderiv_fun_const, fderiv_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, inner_zero_right, inner_add_right,
    inner_add_left, map_zero, inner_zero_left, ContinuousLinearMap.zero_apply] at h
  have hsa := K.hGsa p hp (Λ p b) (fderiv ℝ Λ p a c)
  rw [real_inner_comm (fderiv ℝ Λ p a c)] at hsa
  linarith


theorem fd_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : V → V →L[ℝ] F} {p : V}
    (hf : DifferentiableAt ℝ f p) (c e : V) :
    fderiv ℝ (fun q => f q c) p e = fderiv ℝ f p e c := by
  rw [fderiv_clm_apply hf (differentiableAt_const c : DifferentiableAt ℝ (fun _ : V => c) p)]
  simp

theorem da_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : V → V →L[ℝ] F} {p : V}
    (hf : DifferentiableAt ℝ f p) (c : V) : DifferentiableAt ℝ (fun q => f q c) p :=
  hf.clm_apply (differentiableAt_const c : DifferentiableAt ℝ (fun _ : V => c) p)

/-- differentiating `id1` once more. -/
theorem KData.id2 (K : KData U Λ G Sh Cst M μ) {p : V} (hp : p ∈ U) (e a b c : V) :
    ⟪b, fderiv ℝ (fderiv ℝ Sh) p e a c⟫_ℝ =
      ⟪fderiv ℝ (fderiv ℝ Λ) p e a b, G p (Λ p c)⟫_ℝ +
        ⟪fderiv ℝ Λ p a b, fderiv ℝ G p e (Λ p c) + G p (fderiv ℝ Λ p e c)⟫_ℝ +
      (⟪fderiv ℝ (fderiv ℝ Λ) p e a c, G p (Λ p b)⟫_ℝ +
        ⟪fderiv ℝ Λ p a c, fderiv ℝ G p e (Λ p b) + G p (fderiv ℝ Λ p e b)⟫_ℝ) +
      (⟪fderiv ℝ Λ p e b, fderiv ℝ G p a (Λ p c)⟫_ℝ +
        ⟪Λ p b, fderiv ℝ (fderiv ℝ G) p e a (Λ p c) + fderiv ℝ G p a (fderiv ℝ Λ p e c)⟫_ℝ) := by
  have hev : (fun q => ⟪b, fderiv ℝ Sh q a c⟫_ℝ) =ᶠ[nhds p]
      (fun q => ⟪fderiv ℝ Λ q a b, G q (Λ q c)⟫_ℝ + ⟪fderiv ℝ Λ q a c, G q (Λ q b)⟫_ℝ +
        ⟪Λ q b, fderiv ℝ G q a (Λ q c)⟫_ℝ) := by
    filter_upwards [K.isOpen.mem_nhds hp] with q hq using K.id1 hq a b c
  have h : fderiv ℝ (fun q => ⟪b, fderiv ℝ Sh q a c⟫_ℝ) p e =
      fderiv ℝ (fun q => ⟪fderiv ℝ Λ q a b, G q (Λ q c)⟫_ℝ + ⟪fderiv ℝ Λ q a c, G q (Λ q b)⟫_ℝ +
        ⟪Λ q b, fderiv ℝ G q a (Λ q c)⟫_ℝ) p e := by
    rw [hev.fderiv_eq]
  have dΛ := K.dΛ hp
  have ddΛ := K.ddΛ hp
  have dG := K.dG hp
  have ddG := K.ddG hp
  have ddS := K.ddS hp
  have dΛa : DifferentiableAt ℝ (fun q => fderiv ℝ Λ q a) p := da_apply ddΛ a
  have dΛab : DifferentiableAt ℝ (fun q => fderiv ℝ Λ q a b) p := da_apply dΛa b
  have dΛac : DifferentiableAt ℝ (fun q => fderiv ℝ Λ q a c) p := da_apply dΛa c
  have dΛb : DifferentiableAt ℝ (fun q => Λ q b) p := da_apply dΛ b
  have dΛc : DifferentiableAt ℝ (fun q => Λ q c) p := da_apply dΛ c
  have dGΛc : DifferentiableAt ℝ (fun q => G q (Λ q c)) p := dG.clm_apply dΛc
  have dGΛb : DifferentiableAt ℝ (fun q => G q (Λ q b)) p := dG.clm_apply dΛb
  have dGa : DifferentiableAt ℝ (fun q => fderiv ℝ G q a) p := da_apply ddG a
  have dGaΛ : DifferentiableAt ℝ (fun q => fderiv ℝ G q a (Λ q c)) p := dGa.clm_apply dΛc
  have dSa : DifferentiableAt ℝ (fun q => fderiv ℝ Sh q a) p := da_apply ddS a
  have dSac : DifferentiableAt ℝ (fun q => fderiv ℝ Sh q a c) p := da_apply dSa c
  rw [fderiv_inner_apply ℝ (differentiableAt_const b : DifferentiableAt ℝ (fun _ : V => b) p) dSac] at h
  have i1 : DifferentiableAt ℝ (fun q => ⟪fderiv ℝ Λ q a b, G q (Λ q c)⟫_ℝ) p := dΛab.inner ℝ dGΛc
  have i2 : DifferentiableAt ℝ (fun q => ⟪fderiv ℝ Λ q a c, G q (Λ q b)⟫_ℝ) p := dΛac.inner ℝ dGΛb
  have i3 : DifferentiableAt ℝ (fun q => ⟪Λ q b, fderiv ℝ G q a (Λ q c)⟫_ℝ) p := dΛb.inner ℝ dGaΛ
  have i12 : DifferentiableAt ℝ (fun q => ⟪fderiv ℝ Λ q a b, G q (Λ q c)⟫_ℝ + ⟪fderiv ℝ Λ q a c, G q (Λ q b)⟫_ℝ) p :=
    i1.fun_add i2
  rw [fderiv_fun_add i12 i3, fderiv_fun_add i1 i2, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply] at h
  rw [fderiv_inner_apply ℝ dΛab dGΛc, fderiv_inner_apply ℝ dΛac dGΛb, fderiv_inner_apply ℝ dΛb dGaΛ] at h
  rw [fderiv_clm_apply dG dΛc, fderiv_clm_apply dG dΛb, fderiv_clm_apply dGa dΛc] at h
  have e1 : fderiv ℝ (fun q => fderiv ℝ Sh q a c) p e = fderiv ℝ (fderiv ℝ Sh) p e a c := by
    rw [fd_apply dSa c, fd_apply ddS a]
  have e2 : fderiv ℝ (fun q => fderiv ℝ Λ q a b) p e = fderiv ℝ (fderiv ℝ Λ) p e a b := by
    rw [fd_apply dΛa b, fd_apply ddΛ a]
  have e3 : fderiv ℝ (fun q => fderiv ℝ Λ q a c) p e = fderiv ℝ (fderiv ℝ Λ) p e a c := by
    rw [fd_apply dΛa c, fd_apply ddΛ a]
  have e4 : fderiv ℝ (fun q => Λ q c) p e = fderiv ℝ Λ p e c := fd_apply dΛ c e
  have e5 : fderiv ℝ (fun q => Λ q b) p e = fderiv ℝ Λ p e b := fd_apply dΛ b e
  have e6 : fderiv ℝ (fun q => fderiv ℝ G q a) p e = fderiv ℝ (fderiv ℝ G) p e a := fd_apply ddG a e
  simp only [e1, e2, e3, e4, e5, e6, fderiv_fun_const, fderiv_const, Pi.zero_apply,
    ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp',
    Function.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, inner_zero_right,
    inner_add_right, inner_add_left, map_zero, inner_zero_left] at h
  simp only [inner_add_right]
  linarith


theorem nrm_apply2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (T : V →L[ℝ] V →L[ℝ] F) (x y : V) :
    ‖T x y‖ ≤ ‖T‖ * ‖x‖ * ‖y‖ := by
  calc ‖T x y‖ ≤ ‖T x‖ * ‖y‖ := (T x).le_opNorm y
    _ ≤ (‖T‖ * ‖x‖) * ‖y‖ := by gcongr; exact T.le_opNorm x

theorem inner_le_nrm (u w : V) : |⟪u, w⟫_ℝ| ≤ ‖u‖ * ‖w‖ := abs_real_inner_le_norm u w

/-- `Y = GΛ` is bounded below. -/
theorem KData.hY (K : KData U Λ G Sh Cst M μ) {p : V} (hp : p ∈ U) (c : V) :
    (μ / M) * ‖c‖ ≤ ‖G p (Λ p c)‖ := by
  have hM := K.hM
  have h1 := K.hlow p hp c
  rw [K.hSdef p hp] at h1
  have h2 : ⟪Λ p c, G p (Λ p c)⟫_ℝ ≤ ‖Λ p c‖ * ‖G p (Λ p c)‖ := (le_abs_self _).trans (inner_le_nrm _ _)
  have h3 : ‖Λ p c‖ ≤ M * ‖c‖ := ((Λ p).le_opNorm c).trans (by gcongr; exact K.bΛ p hp)
  by_cases hc : ‖c‖ = 0
  · rw [hc]; simp
  have hcp : 0 < ‖c‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hc)
  rw [div_mul_eq_mul_div, div_le_iff₀ hM]
  have h4 : μ * ‖c‖ ^ 2 ≤ M * ‖c‖ * ‖G p (Λ p c)‖ := by
    calc μ * ‖c‖ ^ 2 ≤ ⟪Λ p c, G p (Λ p c)⟫_ℝ := h1
      _ ≤ ‖Λ p c‖ * ‖G p (Λ p c)‖ := h2
      _ ≤ (M * ‖c‖) * ‖G p (Λ p c)‖ := by gcongr
  have h5 : ‖c‖ * (μ * ‖c‖) ≤ ‖c‖ * (‖G p (Λ p c)‖ * M) := by nlinarith
  exact le_of_mul_le_mul_left h5 hcp

/-- The constant of the first-order bound. -/
noncomputable def K1 (M μ : ℝ) : ℝ := 3 * ((M + M ^ 3) + M ^ 5) / (2 * (μ / M))

theorem KData.stage1 (K : KData U Λ G Sh Cst M μ) {p : V} (hp : p ∈ U) (a b : V) :
    ‖fderiv ℝ Λ p a b‖ ≤ K1 M μ * ‖a‖ * ‖b‖ := by
  have hM := K.hM
  have hκ : 0 < μ / M := div_pos K.hμ hM
  have hbΛ := K.bΛ p hp
  have hbG := K.bG p hp
  have hΛx : ∀ x, ‖Λ p x‖ ≤ M * ‖x‖ := fun x => ((Λ p).le_opNorm x).trans (by gcongr)
  have hYx : ∀ x, ‖G p (Λ p x)‖ ≤ M * (M * ‖x‖) := fun x =>
    ((G p).le_opNorm _).trans (by gcongr; exact hΛx x)
  have hk := koszul_bound (G p ∘L Λ p) hκ (fun c => K.hY hp c)
    (fun a b => fderiv ℝ Λ p a b)
    (fun a b c => ⟪b, fderiv ℝ Sh p a c⟫_ℝ - ⟪Λ p b, fderiv ℝ G p a (Λ p c)⟫_ℝ)
    (fun a b c => ⟪Cst p (Λ p a) (Λ p b), G p (Λ p c)⟫_ℝ)
    (σ := M + M ^ 3) (σ' := M ^ 5) (by positivity) (by positivity)
    (fun a b c => by
      have := K.id1 hp a b c
      simp only [ContinuousLinearMap.coe_comp', Function.comp_apply]
      linarith)
    (fun a b c => by
      simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ← inner_sub_left, K.hstr p hp])
    (fun a b c => by
      refine (abs_sub _ _).trans ?_
      have e1 : |⟪b, fderiv ℝ Sh p a c⟫_ℝ| ≤ M * ‖a‖ * ‖b‖ * ‖c‖ := by
        refine (inner_le_nrm _ _).trans ?_
        have : ‖fderiv ℝ Sh p a c‖ ≤ M * ‖a‖ * ‖c‖ := by
          refine (nrm_apply2 (fderiv ℝ Sh p) a c).trans ?_
          gcongr; exact K.bDS p hp
        calc ‖b‖ * ‖fderiv ℝ Sh p a c‖ ≤ ‖b‖ * (M * ‖a‖ * ‖c‖) := by gcongr
          _ = _ := by ring
      have e2 : |⟪Λ p b, fderiv ℝ G p a (Λ p c)⟫_ℝ| ≤ M ^ 3 * ‖a‖ * ‖b‖ * ‖c‖ := by
        refine (inner_le_nrm _ _).trans ?_
        have : ‖fderiv ℝ G p a (Λ p c)‖ ≤ M * ‖a‖ * (M * ‖c‖) := by
          refine (nrm_apply2 (fderiv ℝ G p) a (Λ p c)).trans ?_
          have := hΛx c
          have := K.bDG p hp
          gcongr
        calc ‖Λ p b‖ * ‖fderiv ℝ G p a (Λ p c)‖ ≤ (M * ‖b‖) * (M * ‖a‖ * (M * ‖c‖)) := by
              gcongr; exact hΛx b
          _ = _ := by ring
      nlinarith [e1, e2])
    (fun a b c => by
      refine (inner_le_nrm _ _).trans ?_
      have h1 : ‖Cst p (Λ p a) (Λ p b)‖ ≤ M * (M * ‖a‖) * (M * ‖b‖) := by
        refine (nrm_apply2 (Cst p) _ _).trans ?_
        have := K.bC p hp
        have := hΛx a
        have := hΛx b
        gcongr
      calc ‖Cst p (Λ p a) (Λ p b)‖ * ‖G p (Λ p c)‖ ≤ (M * (M * ‖a‖) * (M * ‖b‖)) * (M * (M * ‖c‖)) := by
            gcongr; exact hYx c
        _ = _ := by ring) a b
  unfold K1
  convert hk using 2


/-- differentiating the structure equation. -/
theorem KData.id3 (K : KData U Λ G Sh Cst M μ) {p : V} (hp : p ∈ U) (e a b : V) :
    fderiv ℝ (fderiv ℝ Λ) p e a b - fderiv ℝ (fderiv ℝ Λ) p e b a =
      fderiv ℝ Cst p e (Λ p a) (Λ p b) + Cst p (fderiv ℝ Λ p e a) (Λ p b) +
        Cst p (Λ p a) (fderiv ℝ Λ p e b) := by
  have hev : (fun q => fderiv ℝ Λ q a b - fderiv ℝ Λ q b a) =ᶠ[nhds p]
      (fun q => Cst q (Λ q a) (Λ q b)) := by
    filter_upwards [K.isOpen.mem_nhds hp] with q hq using K.hstr q hq a b
  have h : fderiv ℝ (fun q => fderiv ℝ Λ q a b - fderiv ℝ Λ q b a) p e =
      fderiv ℝ (fun q => Cst q (Λ q a) (Λ q b)) p e := by rw [hev.fderiv_eq]
  have dΛ := K.dΛ hp
  have ddΛ := K.ddΛ hp
  have dC := K.dC hp
  have dΛa : DifferentiableAt ℝ (fun q => fderiv ℝ Λ q a) p := da_apply ddΛ a
  have dΛb' : DifferentiableAt ℝ (fun q => fderiv ℝ Λ q b) p := da_apply ddΛ b
  have dΛab : DifferentiableAt ℝ (fun q => fderiv ℝ Λ q a b) p := da_apply dΛa b
  have dΛba : DifferentiableAt ℝ (fun q => fderiv ℝ Λ q b a) p := da_apply dΛb' a
  have dΛa0 : DifferentiableAt ℝ (fun q => Λ q a) p := da_apply dΛ a
  have dΛb0 : DifferentiableAt ℝ (fun q => Λ q b) p := da_apply dΛ b
  have dCa : DifferentiableAt ℝ (fun q => Cst q (Λ q a)) p := dC.clm_apply dΛa0
  rw [fderiv_fun_sub dΛab dΛba, fderiv_clm_apply dCa dΛb0, fderiv_clm_apply dC dΛa0] at h
  have e1 : fderiv ℝ (fun q => fderiv ℝ Λ q a b) p e = fderiv ℝ (fderiv ℝ Λ) p e a b := by
    rw [fd_apply dΛa b, fd_apply ddΛ a]
  have e2 : fderiv ℝ (fun q => fderiv ℝ Λ q b a) p e = fderiv ℝ (fderiv ℝ Λ) p e b a := by
    rw [fd_apply dΛb' a, fd_apply ddΛ b]
  have e3 : fderiv ℝ (fun q => Λ q a) p e = fderiv ℝ Λ p e a := fd_apply dΛ a e
  have e4 : fderiv ℝ (fun q => Λ q b) p e = fderiv ℝ Λ p e b := fd_apply dΛ b e
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp',
    Function.comp_apply, ContinuousLinearMap.flip_apply, e1, e2, e3, e4] at h
  rw [h]; abel

noncomputable def S2 (M K : ℝ) : ℝ :=
  (M + 2 * K * M ^ 2 + 2 * K ^ 2 * M + K * M ^ 2 + M ^ 3 * (1 + K) + M ^ 2 * K)

noncomputable def Q2 (M K : ℝ) : ℝ := (M ^ 3 + 2 * M ^ 2 * K) * M ^ 2

theorem KData.stage2 (K : KData U Λ G Sh Cst M μ) {p : V} (hp : p ∈ U) (e a b : V) :
    ‖fderiv ℝ (fderiv ℝ Λ) p e a b‖ ≤
      3 * ((S2 M (K1 M μ) + Q2 M (K1 M μ))) / (2 * (μ / M)) * ‖e‖ * ‖a‖ * ‖b‖ := by
  have hM := K.hM
  have hκ : 0 < μ / M := div_pos K.hμ hM
  set k := K1 M μ with hk
  have hk0 : 0 ≤ k := by
    have : 0 ≤ 3 * ((M + M ^ 3) + M ^ 5) := by positivity
    exact div_nonneg this (by positivity)
  have hbΛ := K.bΛ p hp
  have hbG := K.bG p hp
  have hn : ∀ x y, ‖fderiv ℝ Λ p x y‖ ≤ k * ‖x‖ * ‖y‖ := fun x y => K.stage1 hp x y
  have hΛx : ∀ x, ‖Λ p x‖ ≤ M * ‖x‖ := fun x => ((Λ p).le_opNorm x).trans (by gcongr)
  have hGx : ∀ x, ‖G p x‖ ≤ M * ‖x‖ := fun x => ((G p).le_opNorm x).trans (by gcongr)
  have hYx : ∀ x, ‖G p (Λ p x)‖ ≤ M * (M * ‖x‖) := fun x =>
    ((G p).le_opNorm _).trans (by gcongr; exact hΛx x)
  have hDG : ∀ x y, ‖fderiv ℝ G p x y‖ ≤ M * ‖x‖ * ‖y‖ := fun x y =>
    (nrm_apply2 (fderiv ℝ G p) x y).trans (by gcongr; exact K.bDG p hp)
  have hDGΛ : ∀ x y, ‖fderiv ℝ G p x (Λ p y)‖ ≤ M * ‖x‖ * (M * ‖y‖) := fun x y =>
    (hDG x _).trans (by gcongr; exact hΛx y)
  have hk2 := koszul_bound (G p ∘L Λ p) hκ (fun c => K.hY hp c)
    (fun a b => fderiv ℝ (fderiv ℝ Λ) p e a b)
    (fun a b c => ⟪b, fderiv ℝ (fderiv ℝ Sh) p e a c⟫_ℝ -
      (⟪fderiv ℝ Λ p a b, fderiv ℝ G p e (Λ p c) + G p (fderiv ℝ Λ p e c)⟫_ℝ +
        ⟪fderiv ℝ Λ p a c, fderiv ℝ G p e (Λ p b) + G p (fderiv ℝ Λ p e b)⟫_ℝ +
      (⟪fderiv ℝ Λ p e b, fderiv ℝ G p a (Λ p c)⟫_ℝ +
        ⟪Λ p b, fderiv ℝ (fderiv ℝ G) p e a (Λ p c) + fderiv ℝ G p a (fderiv ℝ Λ p e c)⟫_ℝ)))
    (fun a b c => ⟪fderiv ℝ Cst p e (Λ p a) (Λ p b) + Cst p (fderiv ℝ Λ p e a) (Λ p b) +
        Cst p (Λ p a) (fderiv ℝ Λ p e b), G p (Λ p c)⟫_ℝ)
    (σ := S2 M k * ‖e‖) (σ' := Q2 M k * ‖e‖) (by unfold S2; positivity) (by unfold Q2; positivity)
    (fun a b c => by
      have := K.id2 hp e a b c
      simp only [ContinuousLinearMap.coe_comp', Function.comp_apply]
      linarith)
    (fun a b c => by
      simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ← inner_sub_left, K.id3 hp e a b])
    (fun a b c => by
      have hP : 0 ≤ ‖e‖ * ‖a‖ * ‖b‖ * ‖c‖ := by positivity
      set P := ‖e‖ * ‖a‖ * ‖b‖ * ‖c‖ with hPdef
      have t0 : |⟪b, fderiv ℝ (fderiv ℝ Sh) p e a c⟫_ℝ| ≤ M * P := by
        refine (inner_le_nrm _ _).trans ?_
        calc ‖b‖ * ‖fderiv ℝ (fderiv ℝ Sh) p e a c‖ ≤ ‖b‖ * (M * ‖e‖ * ‖a‖ * ‖c‖) := by
              gcongr; exact K.bD2S p hp e a c
          _ = M * P := by rw [hPdef]; ring
      have t1 : |⟪fderiv ℝ Λ p a b, fderiv ℝ G p e (Λ p c)⟫_ℝ| ≤ (k * M * M) * P := by
        refine (inner_le_nrm _ _).trans ?_
        calc ‖fderiv ℝ Λ p a b‖ * ‖fderiv ℝ G p e (Λ p c)‖ ≤ (k * ‖a‖ * ‖b‖) * (M * ‖e‖ * (M * ‖c‖)) := by
              gcongr
              · exact hn a b
              · exact hDGΛ e c
          _ = (k * M * M) * P := by rw [hPdef]; ring
      have t2 : |⟪fderiv ℝ Λ p a b, G p (fderiv ℝ Λ p e c)⟫_ℝ| ≤ (k * k * M) * P := by
        refine (inner_le_nrm _ _).trans ?_
        calc ‖fderiv ℝ Λ p a b‖ * ‖G p (fderiv ℝ Λ p e c)‖ ≤ (k * ‖a‖ * ‖b‖) * (M * (k * ‖e‖ * ‖c‖)) := by
              gcongr
              · exact hn a b
              · exact (hGx _).trans (by gcongr; exact hn e c)
          _ = (k * k * M) * P := by rw [hPdef]; ring
      have t3 : |⟪fderiv ℝ Λ p a c, fderiv ℝ G p e (Λ p b)⟫_ℝ| ≤ (k * M * M) * P := by
        refine (inner_le_nrm _ _).trans ?_
        calc ‖fderiv ℝ Λ p a c‖ * ‖fderiv ℝ G p e (Λ p b)‖ ≤ (k * ‖a‖ * ‖c‖) * (M * ‖e‖ * (M * ‖b‖)) := by
              gcongr
              · exact hn a c
              · exact hDGΛ e b
          _ = (k * M * M) * P := by rw [hPdef]; ring
      have t4 : |⟪fderiv ℝ Λ p a c, G p (fderiv ℝ Λ p e b)⟫_ℝ| ≤ (k * k * M) * P := by
        refine (inner_le_nrm _ _).trans ?_
        calc ‖fderiv ℝ Λ p a c‖ * ‖G p (fderiv ℝ Λ p e b)‖ ≤ (k * ‖a‖ * ‖c‖) * (M * (k * ‖e‖ * ‖b‖)) := by
              gcongr
              · exact hn a c
              · exact (hGx _).trans (by gcongr; exact hn e b)
          _ = (k * k * M) * P := by rw [hPdef]; ring
      have t5 : |⟪fderiv ℝ Λ p e b, fderiv ℝ G p a (Λ p c)⟫_ℝ| ≤ (k * M * M) * P := by
        refine (inner_le_nrm _ _).trans ?_
        calc ‖fderiv ℝ Λ p e b‖ * ‖fderiv ℝ G p a (Λ p c)‖ ≤ (k * ‖e‖ * ‖b‖) * (M * ‖a‖ * (M * ‖c‖)) := by
              gcongr
              · exact hn e b
              · exact hDGΛ a c
          _ = (k * M * M) * P := by rw [hPdef]; ring
      have t6 : |⟪Λ p b, fderiv ℝ (fderiv ℝ G) p e a (Λ p c)⟫_ℝ| ≤ (M * M * (1 + k) * M) * P := by
        refine (inner_le_nrm _ _).trans ?_
        calc ‖Λ p b‖ * ‖fderiv ℝ (fderiv ℝ G) p e a (Λ p c)‖ ≤
            (M * ‖b‖) * (M * (1 + ‖fderiv ℝ Λ p‖) * ‖e‖ * ‖a‖ * (M * ‖c‖)) := by
              gcongr
              · exact hΛx b
              · refine (K.bD2G p hp e a _).trans ?_
                gcongr
                exact hΛx c
          _ ≤ (M * ‖b‖) * (M * (1 + k) * ‖e‖ * ‖a‖ * (M * ‖c‖)) := by
              have : ‖fderiv ℝ Λ p‖ ≤ k := by
                refine ContinuousLinearMap.opNorm_le_bound _ hk0 fun x => ?_
                refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
                have := hn x y
                nlinarith [this]
              gcongr
          _ = (M * M * (1 + k) * M) * P := by rw [hPdef]; ring
      have t7 : |⟪Λ p b, fderiv ℝ G p a (fderiv ℝ Λ p e c)⟫_ℝ| ≤ (M * M * k) * P := by
        refine (inner_le_nrm _ _).trans ?_
        calc ‖Λ p b‖ * ‖fderiv ℝ G p a (fderiv ℝ Λ p e c)‖ ≤ (M * ‖b‖) * (M * ‖a‖ * (k * ‖e‖ * ‖c‖)) := by
              gcongr
              · exact hΛx b
              · exact (hDG a _).trans (by gcongr; exact hn e c)
          _ = (M * M * k) * P := by rw [hPdef]; ring
      simp only [inner_add_right]
      have hSP : S2 M k * ‖e‖ * ‖a‖ * ‖b‖ * ‖c‖ = S2 M k * P := by rw [hPdef]; ring
      rw [hSP]
      unfold S2
      rw [abs_le] at t0 t1 t2 t3 t4 t5 t6 t7 ⊢
      constructor <;> nlinarith [t0.1, t0.2, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2, t7.1, t7.2])
    (fun a b c => by
      have hP : 0 ≤ ‖e‖ * ‖a‖ * ‖b‖ * ‖c‖ := by positivity
      set P := ‖e‖ * ‖a‖ * ‖b‖ * ‖c‖ with hPdef
      have hnop : ‖fderiv ℝ Λ p‖ ≤ k := by
        refine ContinuousLinearMap.opNorm_le_bound _ hk0 fun x => ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
        have := hn x y
        nlinarith [this]
      refine (inner_le_nrm _ _).trans ?_
      have h1 : ‖fderiv ℝ Cst p e (Λ p a) (Λ p b)‖ ≤ M * ‖e‖ * (M * ‖a‖) * (M * ‖b‖) := by
        refine (K.bDC p hp e _ _).trans ?_
        gcongr
        · exact hΛx a
        · exact hΛx b
      have h2 : ‖Cst p (fderiv ℝ Λ p e a) (Λ p b)‖ ≤ M * (k * ‖e‖ * ‖a‖) * (M * ‖b‖) := by
        refine (nrm_apply2 (Cst p) _ _).trans ?_
        have := K.bC p hp
        have := hn e a
        have := hΛx b
        gcongr
      have h3 : ‖Cst p (Λ p a) (fderiv ℝ Λ p e b)‖ ≤ M * (M * ‖a‖) * (k * ‖e‖ * ‖b‖) := by
        refine (nrm_apply2 (Cst p) _ _).trans ?_
        have := K.bC p hp
        have := hn e b
        have := hΛx a
        gcongr
      have h4 : ‖fderiv ℝ Cst p e (Λ p a) (Λ p b) + Cst p (fderiv ℝ Λ p e a) (Λ p b) +
          Cst p (Λ p a) (fderiv ℝ Λ p e b)‖ ≤
          (M * M * M + M * M * k + M * M * k) * (‖e‖ * ‖a‖ * ‖b‖) := by
        refine (norm_add₃_le).trans ?_
        nlinarith [h1, h2, h3]
      calc ‖fderiv ℝ Cst p e (Λ p a) (Λ p b) + Cst p (fderiv ℝ Λ p e a) (Λ p b) +
          Cst p (Λ p a) (fderiv ℝ Λ p e b)‖ * ‖G p (Λ p c)‖ ≤
          ((M * M * M + M * M * k + M * M * k) * (‖e‖ * ‖a‖ * ‖b‖)) * (M * (M * ‖c‖)) := by
            gcongr; exact hYx c
        _ = Q2 M k * ‖e‖ * ‖a‖ * ‖b‖ * ‖c‖ := by unfold Q2; ring) a b
  convert hk2 using 2
  ring

end Stage




end ChartNorm
end Approx
end EinsteinSmallDiameter
