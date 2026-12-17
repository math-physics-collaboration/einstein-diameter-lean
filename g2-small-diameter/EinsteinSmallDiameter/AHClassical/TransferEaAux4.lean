import EinsteinSmallDiameter.AHClassical.ToDataDefs

/-!
# Part 4: lemma E2 (`frame_inner`)

The push-forward of `fT` by `d param_z` is orthonormal: both `⟨d param v, d param w⟩` and `gT z v w` are
bilinear in `(v, w)`, and agree on the real basis of `ℂ²` (E1 `pullMetric_eq`). Lemma D3 (`frame_orthonormal`)
and E1 are explicit hypotheses.
-/

open scoped ContDiff Manifold ComplexConjugate
open Bundle

namespace EinsteinSmallDiameter.AHClassical.TransferEaAux4

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel

local notation "𝓘₄" => 𝓘(ℝ, E4)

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

variable (Q : AtiyahHitchinClassical)

theorem inner_dparam_eq {z : C2} (hz : Real.pi < sqNorm z)
    (pullMetric_eq : ∀ {z : C2}, Real.pi < sqNorm z → pullMetric Q.param z = gTmat z) (v w : C2) :
    @inner ℝ (TangentSpace 𝓘₄ (Q.param z)) _ (mfderiv 𝓘(ℝ, C2) 𝓘₄ Q.param z v)
      (mfderiv 𝓘(ℝ, C2) 𝓘₄ Q.param z w) = gT z v w := by
  set L : C2 →L[ℝ] TangentSpace 𝓘₄ (Q.param z) := mfderiv 𝓘(ℝ, C2) 𝓘₄ Q.param z with hLdef
  have hpm : ∀ c d : Fin 4, @inner ℝ (TangentSpace 𝓘₄ (Q.param z)) _ (L (basis c)) (L (basis d)) =
      gT z (basis c) (basis d) := fun c d ↦ congrFun (congrFun (pullMetric_eq hz) c) d
  have hadd : ∀ a b : C2, L (a + b) = L a + L b := fun a b ↦ L.map_add a b
  have hsm : ∀ (r : ℝ) (a : C2), L (r • a) = r • L a := fun r a ↦ L.map_smul r a
  show @inner ℝ (TangentSpace 𝓘₄ (Q.param z)) _ (L v) (L w) = gT z v w
  rw [decomp v, decomp w]
  simp only [hadd, hsm, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, gT_add_left, gT_add_right, gT_smul_left, gT_smul_right, hpm]
  ring

theorem frame_inner
    (pullMetric_eq : ∀ {z : C2}, Real.pi < sqNorm z → pullMetric Q.param z = gTmat z)
    (frame_orthonormal : ∀ {z : C2}, Real.pi < sqNorm z → ∀ a b : Fin 4,
      gT z (fT a z) (fT b z) = if a = b then 1 else 0)
    {z : C2} (hz : Real.pi < sqNorm z) (a b : Fin 4) :
    @inner ℝ (TangentSpace 𝓘₄ (Q.param z)) _ (frameY Q z a) (frameY Q z b) = if a = b then 1 else 0 := by
  unfold frameY
  rw [inner_dparam_eq Q hz pullMetric_eq]
  exact frame_orthonormal hz a b

end EinsteinSmallDiameter.AHClassical.TransferEaAux4
