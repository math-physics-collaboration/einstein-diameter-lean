import EinsteinSmallDiameter.Existence.CoreAsdAux4
import EinsteinSmallDiameter.Existence.CoreY

/-!
# The regularised subsolution inequality

`subsol_poly` (real inequality), `h_deriv` (derivatives of `s ↦ (s+κ²)^{1/4}`), and `subsol_gen`
(generic over a 4-manifold): for a closed anti-self-dual 2-form with `F = |ν|²-frame norm`,
`-(512 B) (v_κ - κ^{1/2}) ≤ Δ v_κ`, `v_κ = (F + κ²)^{1/4}`, `B` a bound of the curvature at `x`.
-/

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle Filter CovariantDerivative
set_option linter.unusedSectionVars false

namespace EinsteinSmallDiameter
namespace Existence
namespace AsdAux
open Construction Form4

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold 𝓘(ℝ, E4) ∞ M]
  [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E4) ∞ E4 (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x)]

theorem subsol_poly {z ρ f P G D Q : ℝ} (hρ : 0 < ρ) (hzρ : ρ ≤ z) (hf : f = z ^ 4 - ρ ^ 4)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hG : G ≤ 8 / 3 * f * P) (hD : 2 * P - 2 * Q * f ≤ D) :
    -(2 * Q) * (z - ρ) ≤ (1 / 4) * (1 / z ^ 3) * D - (3 / 16) * (1 / z ^ 7) * G := by
  have hz : 0 < z := lt_of_lt_of_le hρ hzρ
  have hf0 : 0 ≤ f := by rw [hf]; nlinarith [pow_le_pow_left₀ hρ.le hzρ 4]
  have hfz : f ≤ z ^ 4 := by rw [hf]; nlinarith [pow_pos hρ 4]
  have h3 : 0 < z ^ 3 := by positivity
  have h7 : 0 < z ^ 7 := by positivity
  -- f / z^3 ≤ 4 (z - ρ)
  have hkey : f ≤ 4 * (z - ρ) * z ^ 3 := by
    rw [hf]
    have : z ^ 4 - ρ ^ 4 = (z - ρ) * (z ^ 3 + z ^ 2 * ρ + z * ρ ^ 2 + ρ ^ 3) := by ring
    rw [this]
    have hs : z ^ 3 + z ^ 2 * ρ + z * ρ ^ 2 + ρ ^ 3 ≤ 4 * z ^ 3 := by
      have a1 : z ^ 2 * ρ ≤ z ^ 3 := by nlinarith [sq_nonneg z]
      have a2 : z * ρ ^ 2 ≤ z ^ 3 := by nlinarith [mul_pos hz hz]
      have a3 : ρ ^ 3 ≤ z ^ 3 := pow_le_pow_left₀ hρ.le hzρ 3
      linarith
    nlinarith [sub_nonneg.2 hzρ]
  -- the estimate
  have e1 : (1 / 4) * (1 / z ^ 3) * D ≥ (1 / 4) * (1 / z ^ 3) * (2 * P - 2 * Q * f) := by
    apply mul_le_mul_of_nonneg_left hD; positivity
  have e2 : (3 / 16) * (1 / z ^ 7) * G ≤ (3 / 16) * (1 / z ^ 7) * (8 / 3 * f * P) := by
    apply mul_le_mul_of_nonneg_left hG; positivity
  have e3 : (1 / 4) * (1 / z ^ 3) * (2 * P - 2 * Q * f) - (3 / 16) * (1 / z ^ 7) * (8 / 3 * f * P)
      = P / (2 * z ^ 3) * (1 - f / z ^ 4) - Q * f / (2 * z ^ 3) := by
    field_simp; ring
  have e4 : 0 ≤ P / (2 * z ^ 3) * (1 - f / z ^ 4) := by
    apply mul_nonneg (by positivity)
    rw [sub_nonneg, div_le_one (by positivity)]; exact hfz
  have e5 : Q * f / (2 * z ^ 3) ≤ 2 * Q * (z - ρ) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hkey hQ]
  linarith


theorem h_deriv1 {κ : ℝ} (t : ℝ) (ht : 0 < t + κ ^ 2) :
    HasDerivAt (fun s : ℝ => (s + κ ^ 2) ^ (1 / 4 : ℝ))
      (1 * (1 / 4 : ℝ) * (t + κ ^ 2) ^ ((1 / 4 : ℝ) - 1)) t := by
  have h1 : HasDerivAt (fun s : ℝ => s + κ ^ 2) 1 t := (hasDerivAt_id t).add_const _
  exact h1.rpow_const (Or.inl ht.ne')

theorem h_deriv2 {κ : ℝ} (t : ℝ) (ht : 0 < t + κ ^ 2) :
    deriv (deriv (fun s : ℝ => (s + κ ^ 2) ^ (1 / 4 : ℝ))) t =
      (1 * (1 / 4 : ℝ)) * (1 * ((1 / 4 : ℝ) - 1) * (t + κ ^ 2) ^ ((1 / 4 : ℝ) - 1 - 1)) := by
  have hev : deriv (fun s : ℝ => (s + κ ^ 2) ^ (1 / 4 : ℝ)) =ᶠ[nhds t]
      fun s => 1 * (1 / 4 : ℝ) * (s + κ ^ 2) ^ ((1 / 4 : ℝ) - 1) := by
    have : ∀ᶠ s in nhds t, 0 < s + κ ^ 2 :=
      (continuous_id.add continuous_const).continuousAt.eventually (lt_mem_nhds ht)
    filter_upwards [this] with s hs
    exact (h_deriv1 s hs).deriv
  rw [hev.deriv_eq]
  have h1 : HasDerivAt (fun s : ℝ => s + κ ^ 2) 1 t := (hasDerivAt_id t).add_const _
  have h2 := (h1.rpow_const (p := (1 / 4 : ℝ) - 1) (Or.inl ht.ne')).const_mul (1 * (1 / 4 : ℝ))
  exact h2.deriv


theorem frameSq_nonneg (ν : TauCeti.SmoothForm 𝓘₄ M ℝ 2) (y : M)
    (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ y)) : 0 ≤ frameSq ν y b := by
  unfold frameSq; positivity

set_option maxHeartbeats 800000 in
/-- **Regularised subsolution inequality**, generic form. -/
theorem subsol_gen (o : TauCeti.Manifold.Orientation 𝓘₄ M (Fin 4)) (ν : TauCeti.SmoothForm 𝓘₄ M ℝ 2)
    (hclosed : TauCeti.mextDerivₗ 𝓘₄ 2 ν = 0)
    (hasd : TauCeti.SmoothForm.hodgeStar o (show 2 + 2 = 4 by norm_num) ν = -ν)
    {F : M → ℝ}
    (hF : ∀ y, ∃ b' : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ y), F y = frameSq ν y b')
    (hFs : ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ F) {κ : ℝ} (hκ : 0 < κ) (x : M) {B : ℝ}
    (hB : ∀ u v w : TangentSpace 𝓘₄ x,
      ‖(leviCivitaConnection 𝓘₄ M).curvatureTensor x u v w‖ ≤ B * ‖u‖ * ‖v‖ * ‖w‖) :
    -(512 * B) * ((F x + κ ^ 2) ^ (1 / 4 : ℝ) - κ ^ (1 / 2 : ℝ)) ≤
      TauCeti.Manifold.laplaceBeltrami 𝓘₄ (fun y => (F y + κ ^ 2) ^ (1 / 4 : ℝ)) x := by
  -- an oriented orthonormal basis
  obtain ⟨b0, hb0, hb0o⟩ := TauCeti.Manifold.Orientation.exists_basis_orientationAt_eq_and_orthonormal
    o x
  let b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ x) := b0.toOrthonormalBasis hb0o
  have hb : b.toBasis.orientation = o.orientationAt x := by
    simpa [b, Module.Basis.toBasis_toOrthonormalBasis] using hb0
  have hB0 : 0 ≤ B := by
    have := hB (b 0) (b 0) (b 0)
    simp only [OrthonormalBasis.norm_eq_one, mul_one] at this
    exact (norm_nonneg _).trans this
  obtain ⟨b1, hb1⟩ := hF x
  have hFx : F x = frameSq ν x b := by rw [hb1, frameSq_eq ν x b1 b]
  have hf0 : ∀ y, 0 ≤ F y := fun y => by
    obtain ⟨b', hb'⟩ := hF y; rw [hb']; exact frameSq_nonneg ν y b'
  obtain ⟨hL, hG⟩ := laplace_gen ν hF hFs x b
  -- notation
  set nn : Fin 4 → Fin 4 → ℝ := fun a d => ν.val x ![b a, b d] with hnn
  set T : Fin 4 → Fin 4 → Fin 4 → ℝ := fun c a d => covForm ν.val x (b c) ![b a, b d] with hT
  set R : Fin 4 → Fin 4 → ℝ := fun a d => ∑ c, (formCov M 2).secondCovariantDerivative
    (leviCivitaConnection 𝓘₄ M) (toMult ν.val) x (b c) (b c) ![b a, b d] with hR
  set f : ℝ := F x with hf
  set Pc : ℝ := ∑ c, ∑ a, ∑ d, (T c a d) ^ 2 with hPc
  have hPc0 : 0 ≤ Pc := by positivity
  -- Kato
  have hasdx := (asd_frame_gen o ν hasd x b hb)
  have hnnanti : ∀ p q, nn p q = -nn q p := fun p q => by
    have := (ν.val x).toAlternatingMap.map_swap ![b p, b q] (i := 0) (j := 1) (by decide)
    have e : (![b p, b q] ∘ Equiv.swap (0 : Fin 2) 1) = ![b q, b p] := by
      funext i; fin_cases i <;> simp
    rw [e] at this
    have h2 : ν.val x ![b q, b p] = - ν.val x ![b p, b q] := this
    show ν.val x ![b p, b q] = - ν.val x ![b q, b p]
    linarith
  have hTanti : ∀ a p q, T a p q = -T a q p := fun a p q => by
    have := covForm_antisym ν x (b a) (b p) (b q)
    show covForm ν.val x (b a) ![b p, b q] = - covForm ν.val x (b a) ![b q, b p]
    linarith
  have hTcyc : ∀ a p q, T a p q + T p q a + T q a p = 0 := fun a p q =>
    closed_cyc ν hclosed x (b a) (b p) (b q)
  have hTasd : ∀ a, T a 0 1 = -T a 2 3 ∧ T a 0 2 = T a 1 3 ∧ T a 0 3 = -T a 1 2 :=
    fun a => hasdx.2 (b a)
  have htrace := trace_of_asd_cyc T hTanti hTasd hTcyc
  have hkato := kato_asd nn T hnnanti hasdx.1 hTanti hTasd hTcyc htrace
  have hsumf : (∑ p, ∑ q, nn p q ^ 2) = f := by rw [hFx]; rfl
  have hGle : ‖TauCeti.Manifold.mgradient 𝓘₄ F x‖ ^ 2 ≤ 8 / 3 * f * Pc := by
    rw [hG]
    have e : ∑ c, (2 * ∑ a, ∑ d, ν.val x ![b a, b d] * covForm ν.val x (b c) ![b a, b d]) ^ 2 =
        4 * ∑ c, (∑ a, ∑ d, T c a d * nn a d) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have : ∑ a, ∑ d, ν.val x ![b a, b d] * covForm ν.val x (b c) ![b a, b d] =
          ∑ a, ∑ d, T c a d * nn a d := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
        simp only [hT, hnn]; ring
      rw [this]; ring
    rw [e]
    rw [hsumf] at hkato
    have : Pc = ∑ a, ∑ p, ∑ q, T a p q ^ 2 := rfl
    nlinarith [hkato]
  -- rough Laplacian
  have hrough := rough_gen o ν hclosed hasd x b hb hB
  rw [← hFx] at hrough
  have hS : -(256 * B * f) ≤ ∑ a, ∑ d, nn a d * R a d := by
    have hcs : (∑ a, ∑ d, nn a d * R a d) ^ 2 ≤ f * ((256 * B) ^ 2 * f) := by
      have h1 : (∑ a, ∑ d, nn a d * R a d) ^ 2 ≤
          (∑ a, ∑ d, nn a d ^ 2) * (∑ a, ∑ d, R a d ^ 2) := by
        have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4 × Fin 4))
          (fun pq => nn pq.1 pq.2) (fun pq => R pq.1 pq.2)
        simpa [Fintype.sum_prod_type] using this
      calc _ ≤ _ := h1
        _ ≤ f * ((256 * B) ^ 2 * f) := by
          rw [hsumf]
          exact mul_le_mul_of_nonneg_left hrough (by rw [hFx]; exact frameSq_nonneg ν x b)
    have hf0' : 0 ≤ f := hf0 x
    have : (∑ a, ∑ d, nn a d * R a d) ^ 2 ≤ (256 * B * f) ^ 2 := by nlinarith
    exact (abs_le_of_sq_le_sq' this (by positivity)).1
  have hDge : 2 * Pc - 2 * (256 * B) * f ≤ TauCeti.Manifold.laplaceBeltrami 𝓘₄ F x := by
    rw [hL]
    have : (2 * ∑ c, ∑ a, ∑ d, (covForm ν.val x (b c) ![b a, b d]) ^ 2) = 2 * Pc := rfl
    have h2 : (2 * ∑ a, ∑ d, ν.val x ![b a, b d] *
        ∑ c, (formCov M 2).secondCovariantDerivative (leviCivitaConnection 𝓘₄ M)
          (toMult ν.val) x (b c) (b c) ![b a, b d]) = 2 * ∑ a, ∑ d, nn a d * R a d := rfl
    rw [this, h2]
    nlinarith
  -- the chain rule
  set w : ℝ := f + κ ^ 2 with hw
  have hw0 : 0 < w := by have := hf0 x; positivity
  set z : ℝ := w ^ (1 / 4 : ℝ) with hz
  set ρ : ℝ := κ ^ (1 / 2 : ℝ) with hρ
  have hz0 : 0 < z := Real.rpow_pos_of_pos hw0 _
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hκ _
  have hz4 : z ^ 4 = w := by
    rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul hw0.le]; norm_num
  have hρ4 : ρ ^ 4 = κ ^ 2 := by
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul hκ.le]; norm_num
  have hρz : ρ ≤ z := by
    have : ρ ^ 4 ≤ z ^ 4 := by rw [hz4, hρ4, hw]; linarith [hf0 x]
    exact le_of_pow_le_pow_left₀ (by norm_num) hz0.le this
  have hfz : f = z ^ 4 - ρ ^ 4 := by rw [hz4, hρ4, hw]; ring
  have hs : IsOpen (Set.Ioi (-(κ ^ 2))) := isOpen_Ioi
  have hh : ContDiffOn ℝ 2 (fun s : ℝ => (s + κ ^ 2) ^ (1 / 4 : ℝ)) (Set.Ioi (-(κ ^ 2))) := by
    intro t ht
    have : 0 < t + κ ^ 2 := by simp only [Set.mem_Ioi] at ht; linarith
    exact (ContDiffAt.rpow_const_of_ne (contDiffAt_id.add contDiffAt_const) this.ne').contDiffWithinAt
  have hcomp := TauCeti.Manifold.laplaceBeltrami_comp (I := 𝓘₄) hs hh (hFs.of_le (by norm_num))
    (fun y => by
      simp only [Set.mem_Ioi]; have := hf0 y; nlinarith [sq_nonneg κ]) x
  have e1 : w ^ ((1 / 4 : ℝ) - 1) = 1 / z ^ 3 := by
    rw [Real.rpow_sub hw0, Real.rpow_one]
    show z / w = 1 / z ^ 3
    rw [← hz4]; field_simp
  have e2 : w ^ ((1 / 4 : ℝ) - 1 - 1) = 1 / z ^ 7 := by
    rw [Real.rpow_sub hw0, Real.rpow_sub hw0, Real.rpow_one]
    show z / w / w = 1 / z ^ 7
    rw [← hz4]; field_simp
  have hd1 : deriv (fun s : ℝ => (s + κ ^ 2) ^ (1 / 4 : ℝ)) f =
      1 * (1 / 4 : ℝ) * (1 / z ^ 3) := by
    rw [(h_deriv1 f (by rw [← hw]; exact hw0)).deriv, ← e1]
  have hd2 := h_deriv2 (κ := κ) f (by rw [← hw]; exact hw0)
  change deriv (deriv _) f = _ at hd2
  rw [← hw, e2] at hd2
  have hcomp' : TauCeti.Manifold.laplaceBeltrami 𝓘₄ (fun y => (F y + κ ^ 2) ^ (1 / 4 : ℝ)) x =
      deriv (fun s : ℝ => (s + κ ^ 2) ^ (1 / 4 : ℝ)) f * TauCeti.Manifold.laplaceBeltrami 𝓘₄ F x +
        deriv (deriv (fun s : ℝ => (s + κ ^ 2) ^ (1 / 4 : ℝ))) f *
          ‖TauCeti.Manifold.mgradient 𝓘₄ F x‖ ^ 2 := hcomp
  rw [hcomp', hd1, hd2]
  have hpoly := subsol_poly (z := z) (ρ := ρ) (f := f) (P := Pc)
    (G := ‖TauCeti.Manifold.mgradient 𝓘₄ F x‖ ^ 2)
    (D := TauCeti.Manifold.laplaceBeltrami 𝓘₄ F x) (Q := 256 * B) hρ0 hρz hfz hPc0
    (by positivity) hGle hDge
  have e3 : (1 * (1 / 4 : ℝ)) * (1 * ((1 / 4 : ℝ) - 1) * (1 / z ^ 7)) =
      -(3 / 16) * (1 / z ^ 7) := by ring
  rw [e3]
  show -(512 * B) * (z - ρ) ≤ _
  linarith [hpoly]

end AsdAux
end Existence
end EinsteinSmallDiameter
