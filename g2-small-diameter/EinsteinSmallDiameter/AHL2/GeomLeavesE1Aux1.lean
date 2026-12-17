import EinsteinSmallDiameter.AHL2.Defs

/-!
# Lemmas GE1 (`gen_smooth`), GE2 (`inner_dparam`), GE3 (`gen_param`), copy-adapted from
`AHClassical/TransferEaAux2.lean`, `TransferEaAux4.lean`, `TransferEaAux3.lean`.
-/

open scoped ContDiff Manifold ComplexConjugate
open Bundle

namespace EinsteinSmallDiameter.AHL2.GeomLeavesE1Aux1

open EinsteinSmallDiameter.AHL2 EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (G : AtiyahHitchinGeometry)

theorem gen_smooth (j : Fin 3) :
    ContMDiff 𝓘₄ (𝓘(ℝ, E4).tangent) ∞ (fun y ↦ (⟨y, gen G j y⟩ : TangentBundle 𝓘₄ G.Y)) := by
  set F : ℝ × G.Y → G.Y := fun p => G.rot (rotSO3 j p.1) p.2 with hFdef
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘₄) 𝓘₄ ∞ F := G.rot_gen_smooth j
  have hTF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E4)).tangent 𝓘(ℝ, E4).tangent ∞ (tangentMap (𝓘(ℝ, ℝ).prod 𝓘₄) 𝓘₄ F) :=
    hF.contMDiff_tangentMap (m := ∞) (by simp)
  have hσ : ContMDiff 𝓘₄ (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E4)).tangent ∞
      (fun y : G.Y => (⟨((0:ℝ), y), ((1:ℝ), (0 : TangentSpace 𝓘₄ y))⟩ : TangentBundle (𝓘(ℝ, ℝ).prod 𝓘₄) (ℝ × G.Y))) := by
    have := (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := 𝓘₄) (M' := G.Y) (n := ∞))
    have h2 : ContMDiff 𝓘₄ (𝓘(ℝ, ℝ).tangent.prod 𝓘(ℝ, E4).tangent) ∞
        (fun y : G.Y => ((⟨(0:ℝ), (1:ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ),
          (⟨y, (0 : TangentSpace 𝓘₄ y)⟩ : TangentBundle 𝓘₄ G.Y))) :=
      contMDiff_const.prodMk (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘₄ : G.Y → Type _))
    exact this.comp h2
  have hxi : ∀ y, gen G j y = mfderiv (𝓘(ℝ, ℝ).prod 𝓘₄) 𝓘₄ F ((0:ℝ), y) ((1:ℝ), (0 : TangentSpace 𝓘₄ y)) := by
    intro y
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘₄) (fun s : ℝ => (s, y)) 0
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] TangentSpace 𝓘₄ y)) :=
      (hasMFDerivAt_id (x := (0:ℝ))).prodMk (hasMFDerivAt_const (c := y) (x := (0:ℝ)))
    have h2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘₄) 𝓘₄ F (0, y) :=
      (hF.mdifferentiable (by simp)) _
    have := (h2.hasMFDerivAt.comp (0:ℝ) h1).mfderiv
    unfold gen
    have e : (fun s : ℝ => G.rot (rotSO3 j s) y) = F ∘ fun s : ℝ => (s, y) := rfl
    rw [e, this]
    rfl
  have hmain : (fun y ↦ (⟨y, gen G j y⟩ : TangentBundle 𝓘₄ G.Y)) =
      fun y => tangentMap (𝓘(ℝ, ℝ).prod 𝓘₄) 𝓘₄ F ⟨((0:ℝ), y), ((1:ℝ), (0 : TangentSpace 𝓘₄ y))⟩ := by
    funext y
    have h0 : F (0, y) = y := by
      show G.rot (rotSO3 j 0) y = y
      rw [AHXiAux2.rotSO3_zero, G.rot_one]
    simp only [tangentMap]
    exact Bundle.TotalSpace.ext h0.symm (heq_of_eq (hxi y))
  rw [hmain]
  exact hTF.comp hσ


theorem decomp (v : C2) : v = v.1.re • basis 0 + v.1.im • basis 1 + v.2.re • basis 2 + v.2.im • basis 3 := by
  ext <;> simp [basis]

theorem dtF_add (z v w : C2) : dtF z (v + w) = dtF z v + dtF z w := by
  simp only [dtF, Prod.fst_add, Prod.snd_add, mul_add, Complex.add_re]; ring

theorem dtF_smul (z : C2) (r : ℝ) (v : C2) : dtF z (r • v) = r * dtF z v := by
  simp only [dtF, Prod.smul_fst, Prod.smul_snd, Complex.real_smul]
  have : conj z.1 * ((r : ℂ) * v.1) + conj z.2 * ((r : ℂ) * v.2) =
      (r : ℂ) * (conj z.1 * v.1 + conj z.2 * v.2) := by ring
  rw [this, Complex.re_ofReal_mul]; ring

theorem sigma1_add (z v w : C2) : sigma1 z (v + w) = sigma1 z v + sigma1 z w := by
  simp only [sigma1]
  have : z.1 * (v + w).2 - z.2 * (v + w).1 = (z.1 * v.2 - z.2 * v.1) + (z.1 * w.2 - z.2 * w.1) := by
    simp only [Prod.fst_add, Prod.snd_add]; ring
  rw [this, Complex.add_im]; ring

theorem sigma1_smul (z : C2) (r : ℝ) (v : C2) : sigma1 z (r • v) = r * sigma1 z v := by
  simp only [sigma1]
  have : z.1 * (r • v).2 - z.2 * (r • v).1 = (r : ℂ) * (z.1 * v.2 - z.2 * v.1) := by
    simp only [Prod.smul_fst, Prod.smul_snd, Complex.real_smul]; ring
  rw [this, Complex.im_ofReal_mul]; ring

theorem sigma2_add (z v w : C2) : sigma2 z (v + w) = sigma2 z v + sigma2 z w := by
  simp only [sigma2]
  have : z.1 * (v + w).2 - z.2 * (v + w).1 = (z.1 * v.2 - z.2 * v.1) + (z.1 * w.2 - z.2 * w.1) := by
    simp only [Prod.fst_add, Prod.snd_add]; ring
  rw [this, Complex.add_re]; ring

theorem sigma2_smul (z : C2) (r : ℝ) (v : C2) : sigma2 z (r • v) = r * sigma2 z v := by
  simp only [sigma2]
  have : z.1 * (r • v).2 - z.2 * (r • v).1 = (r : ℂ) * (z.1 * v.2 - z.2 * v.1) := by
    simp only [Prod.smul_fst, Prod.smul_snd, Complex.real_smul]; ring
  rw [this, Complex.re_ofReal_mul]; ring

theorem sigma3_add (z v w : C2) : sigma3 z (v + w) = sigma3 z v + sigma3 z w := by
  simp only [sigma3, Prod.fst_add, Prod.snd_add, mul_add, Complex.add_im]; ring

theorem sigma3_smul (z : C2) (r : ℝ) (v : C2) : sigma3 z (r • v) = r * sigma3 z v := by
  simp only [sigma3, Prod.smul_fst, Prod.smul_snd, Complex.real_smul]
  have : conj z.1 * ((r : ℂ) * v.1) + conj z.2 * ((r : ℂ) * v.2) =
      (r : ℂ) * (conj z.1 * v.1 + conj z.2 * v.2) := by ring
  rw [this, Complex.im_ofReal_mul]; ring

theorem gT_add_left (z u v w : C2) : gT z (u + v) w = gT z u w + gT z v w := by
  simp only [gT, classicalMetric, dtF_add, sigma1_add, sigma2_add, sigma3_add]
  ring

theorem gT_add_right (z u v w : C2) : gT z u (v + w) = gT z u v + gT z u w := by
  simp only [gT, classicalMetric, dtF_add, sigma1_add, sigma2_add, sigma3_add]
  ring

theorem gT_smul_left (z : C2) (r : ℝ) (v w : C2) : gT z (r • v) w = r * gT z v w := by
  simp only [gT, classicalMetric, dtF_smul, sigma1_smul, sigma2_smul, sigma3_smul]
  ring

theorem gT_smul_right (z : C2) (r : ℝ) (v w : C2) : gT z v (r • w) = r * gT z v w := by
  simp only [gT, classicalMetric, dtF_smul, sigma1_smul, sigma2_smul, sigma3_smul]
  ring


theorem inner_dparam_eq {z : C2} (hz : Real.pi < sqNorm z)
    (pullMetric_eq : ∀ {z : C2}, Real.pi < sqNorm z → pullMetric G.param z = gTmat z) (v w : C2) :
    @inner ℝ (TangentSpace 𝓘₄ (G.param z)) _ (mfderiv 𝓘(ℝ, C2) 𝓘₄ G.param z v)
      (mfderiv 𝓘(ℝ, C2) 𝓘₄ G.param z w) = gT z v w := by
  set L : C2 →L[ℝ] TangentSpace 𝓘₄ (G.param z) := mfderiv 𝓘(ℝ, C2) 𝓘₄ G.param z with hLdef
  have hpm : ∀ c d : Fin 4, @inner ℝ (TangentSpace 𝓘₄ (G.param z)) _ (L (basis c)) (L (basis d)) =
      gT z (basis c) (basis d) := fun c d ↦ congrFun (congrFun (pullMetric_eq hz) c) d
  have hadd : ∀ a b : C2, L (a + b) = L a + L b := fun a b ↦ L.map_add a b
  have hsm : ∀ (r : ℝ) (a : C2), L (r • a) = r • L a := fun r a ↦ L.map_smul r a
  show @inner ℝ (TangentSpace 𝓘₄ (G.param z)) _ (L v) (L w) = gT z v w
  rw [decomp v, decomp w]
  simp only [hadd, hsm, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, gT_add_left, gT_add_right, gT_smul_left, gT_smul_right, hpm]
  ring


theorem Ls_zero (j : Fin 3) (z : C2) : Ls j 0 z = z := by
  simp [Ls]

theorem isOpen_principal : IsOpen {z : C2 | Real.pi < sqNorm z} := by
  have : Continuous sqNorm := by
    unfold sqNorm
    fun_prop
  exact isOpen_lt continuous_const this

theorem gen_param
    (Ls_spec : ∀ (j : Fin 3) (s : ℝ), ∃ L : C2 →L[ℝ] C2, (∀ z, L z = Ls j s z) ∧
      (∀ z, sqNorm (L z) = sqNorm z) ∧
      (∀ z, L (Complex.I • z) = Complex.I • L z) ∧ (∀ z, L (Jq z) = Jq (L z)) ∧
      ∀ z, xh (L z) = Matrix.mulVec ((rotSO3 j s : SO3) : Matrix (Fin 3) (Fin 3) ℝ) (xh z))
    (hasDerivAt_Ls : ∀ (j : Fin 3) (z : C2), HasDerivAt (fun s ↦ Ls j s z) (Xgen j z) 0)
    {z : C2} (hz : Real.pi < sqNorm z) (j : Fin 3) :
    gen G j (G.param z) = mfderiv 𝓘(ℝ, C2) 𝓘₄ G.param z (Xgen j z) := by
  have hmd : MDifferentiableAt 𝓘(ℝ, C2) 𝓘₄ G.param z :=
    (G.param_smooth.contMDiffAt (isOpen_principal.mem_nhds hz)).mdifferentiableAt (by simp)
  have hf : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, C2) (fun s ↦ Ls j s z) 0
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Xgen j z)) := by
    rw [hasMFDerivAt_iff_hasFDerivAt]
    exact (hasDerivAt_Ls j z).hasFDerivAt
  have hmd0 : MDifferentiableAt 𝓘(ℝ, C2) 𝓘₄ G.param (Ls j 0 z) := by
    rw [Ls_zero]; exact hmd
  have hc := hmd0.hasMFDerivAt.comp (0 : ℝ) hf
  have heq : (fun s : ℝ ↦ G.rot (rotSO3 j s) (G.param z)) = G.param ∘ fun s ↦ Ls j s z := by
    funext s
    obtain ⟨L, hL1, hL2, hL3, hL4, hL5⟩ := Ls_spec j s
    have := G.param_rot L (rotSO3 j s) hL2 hL3 hL4 hL5 z hz
    simp only [Function.comp]
    rw [← this, hL1]
  unfold gen
  rw [heq, hc.mfderiv]
  have h1 : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Xgen j z)) (1 : ℝ) = Xgen j z := by simp
  show (mfderiv 𝓘(ℝ, C2) 𝓘₄ G.param (Ls j 0 z))
    ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Xgen j z)) (1 : ℝ)) = _
  rw [h1, Ls_zero]


theorem pullMetric_eq {z : C2} (hz : Real.pi < sqNorm z) : pullMetric G.param z = gTmat z := by
  obtain ⟨hk0, hk1, hK⟩ := CoeffLeaves.kOf_spec hz
  funext a b
  exact G.metric_eq (kOf (sqNorm z)) hk0 hk1 z hK.symm a b

end EinsteinSmallDiameter.AHL2.GeomLeavesE1Aux1
