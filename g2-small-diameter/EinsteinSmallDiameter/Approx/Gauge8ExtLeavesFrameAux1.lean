import EinsteinSmallDiameter.Approx.Gauge8ExtDefs

/-!
# Helper 1: generic Leibniz bound for bilinear expressions and for `Σ c_{ij} α_i ∧ α_j`
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX
namespace JFAux

open Construction Construction.PrequantumCert Nil EndDefs

/-- Generic Leibniz bound at a point of an open set, with the sharp `2^k` from `Σ choose = 2^k`. -/
theorem bil_jets {D E F G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) {β : ℝ} (hβ : 0 ≤ β) (hB : ∀ e f, ‖B e f‖ ≤ β * ‖e‖ * ‖f‖)
    {f : D → E} {g : D → F} {U : Set D} {ξ : D} {k : ℕ} {Bf Bg L : ℝ}
    (hU : IsOpen U) (hξ : ξ ∈ U) (hL : 0 < L)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (hBf : ∀ m ≤ k, ‖iteratedFDeriv ℝ m f ξ‖ ≤ Bf * L ^ (-(m : ℤ)))
    (hBg : ∀ m ≤ k, ‖iteratedFDeriv ℝ m g ξ‖ ≤ Bg * L ^ (-(m : ℤ))) :
    ‖iteratedFDeriv ℝ k (fun y => B (f y) (g y)) ξ‖ ≤ β * Bf * Bg * 2 ^ k * L ^ (-(k : ℤ)) := by
  have hBn : ‖B‖ ≤ β := B.opNorm_le_bound₂ hβ hB
  have hk : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have h1 := B.norm_iteratedFDerivWithin_le_of_bilinear hf hg hU.uniqueDiffOn hξ hk
  rw [iteratedFDerivWithin_of_isOpen k hU hξ] at h1
  have h2 : ∀ m, iteratedFDerivWithin ℝ m f U ξ = iteratedFDeriv ℝ m f ξ := fun m =>
    iteratedFDerivWithin_of_isOpen m hU hξ
  have h3 : ∀ m, iteratedFDerivWithin ℝ m g U ξ = iteratedFDeriv ℝ m g ξ := fun m =>
    iteratedFDerivWithin_of_isOpen m hU hξ
  simp only [h2, h3] at h1
  refine h1.trans ?_
  have hsum : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f ξ‖ *
      ‖iteratedFDeriv ℝ (k - i) g ξ‖ ≤ Bf * Bg * 2 ^ k * L ^ (-(k : ℤ)) := by
    calc _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (Bf * Bg * L ^ (-(k : ℤ))) := by
          apply Finset.sum_le_sum
          intro i hi
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have a1 := hBf i hik
          have a2 := hBg (k - i) (Nat.sub_le _ _)
          have hz : L ^ (-(i : ℤ)) * L ^ (-((k - i : ℕ) : ℤ)) = L ^ (-(k : ℤ)) := by
            rw [← zpow_add₀ hL.ne']
            congr 1
            rw [Nat.cast_sub hik]; ring
          have n1 := norm_nonneg (iteratedFDeriv ℝ i f ξ)
          have n2 := norm_nonneg (iteratedFDeriv ℝ (k - i) g ξ)
          have hc : (0 : ℝ) ≤ k.choose i := by positivity
          calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f ξ‖ * ‖iteratedFDeriv ℝ (k - i) g ξ‖
              = (k.choose i : ℝ) * (‖iteratedFDeriv ℝ i f ξ‖ * ‖iteratedFDeriv ℝ (k - i) g ξ‖) := by ring
            _ ≤ (k.choose i : ℝ) * ((Bf * L ^ (-(i : ℤ))) * (Bg * L ^ (-((k - i : ℕ) : ℤ)))) := by
                gcongr
                exact le_trans n1 a1
            _ = _ := by rw [← hz]; ring
      _ = Bf * Bg * 2 ^ k * L ^ (-(k : ℤ)) := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
  calc ‖B‖ * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f ξ‖ *
      ‖iteratedFDeriv ℝ (k - i) g ξ‖ ≤ β * (Bf * Bg * 2 ^ k * L ^ (-(k : ℤ))) := by
        have h0 : 0 ≤ Bf * Bg * 2 ^ k * L ^ (-(k : ℤ)) := le_trans (Finset.sum_nonneg (fun i _ => by positivity)) hsum
        calc _ ≤ ‖B‖ * (Bf * Bg * 2 ^ k * L ^ (-(k : ℤ))) := by gcongr
          _ ≤ _ := by gcongr
    _ = _ := by ring

theorem norm_wedgeNX_le (a b : NX →L[ℝ] ℝ) : ‖wedgeNX a b‖ ≤ 2 * ‖a‖ * ‖b‖ := by
  have h := ContinuousAlternatingMap.norm_wedge_le
    (ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) a)
    (ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) b)
  simp only [ContinuousAlternatingMap.norm_ofSubsingleton] at h
  unfold wedgeNX
  refine h.trans (le_of_eq ?_)
  norm_num [Nat.choose]

/-- `wedgeNX` as a continuous bilinear map. -/
noncomputable def wedgeB : (NX →L[ℝ] ℝ) →L[ℝ] (NX →L[ℝ] ℝ) →L[ℝ] (NX [⋀^Fin 2]→L[ℝ] ℝ) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun a b => wedgeNX a b)
      (fun a a' b => by
        unfold wedgeNX
        have : ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (a + a') =
          ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) a +
            ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) a' := by ext; rfl
        rw [this, ContinuousAlternatingMap.wedge_add_left])
      (fun c a b => by
        unfold wedgeNX
        have : ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (c • a) =
          c • ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) a := by ext; rfl
        rw [this, ContinuousAlternatingMap.wedge_smul_left])
      (fun a b b' => by
        unfold wedgeNX
        have : ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (b + b') =
          ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) b +
            ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) b' := by ext; rfl
        rw [this, ContinuousAlternatingMap.wedge_add_right])
      (fun c a b => by
        unfold wedgeNX
        have : ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (c • b) =
          c • ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) b := by ext; rfl
        rw [this, ContinuousAlternatingMap.wedge_smul_right]))
    2 (fun a b => norm_wedgeNX_le a b)

theorem wedgeB_apply (a b : NX →L[ℝ] ℝ) : wedgeB a b = wedgeNX a b := rfl

theorem contDiffOn_bil {D E F G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →L[ℝ] F →L[ℝ] G) {f : D → E} {g : D → F}
    {U : Set D} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun y => B (f y) (g y)) U :=
  B.isBoundedBilinearMap.contDiff.comp_contDiffOn (hf.prodMk hg)

/-- **JF4 core.** -/
theorem jets_wedge_sum_aux (k : ℕ) (c : Fin 6 → Fin 6 → NX → ℝ) (α : Fin 6 → NX → (NX →L[ℝ] ℝ))
    (U : Set NX) (ξ : NX) (A B L : ℝ) (hU : IsOpen U) (hξ : ξ ∈ U) (hL : 0 < L) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : ∀ i j, ContDiffOn ℝ ∞ (c i j) U) (hα : ∀ i, ContDiffOn ℝ ∞ (α i) U)
    (hcb : ∀ i j, ∀ m ≤ k, ‖iteratedFDeriv ℝ m (c i j) ξ‖ ≤ B * L ^ (-(m : ℤ)))
    (hαb : ∀ i, ∀ m ≤ k, ‖iteratedFDeriv ℝ m (α i) ξ‖ ≤ A * L ^ (-(m : ℤ))) :
    ‖iteratedFDeriv ℝ k (fun η ↦ ∑ i : Fin 6, ∑ j : Fin 6, c i j η • wedgeNX (α i η) (α j η)) ξ‖ ≤
      (72 * 4 ^ k) * B * A ^ 2 * L ^ (-(k : ℤ)) := by
  have hterm : ∀ i j : Fin 6, ContDiffOn ℝ ∞ (fun η => wedgeB (α i η) (α j η)) U := fun i j =>
    contDiffOn_bil wedgeB (hα i) (hα j)
  have hbd : ∀ i j : Fin 6, ∀ m ≤ k, ‖iteratedFDeriv ℝ m (fun η => wedgeB (α i η) (α j η)) ξ‖ ≤
      (2 * A * A * 2 ^ k) * L ^ (-(m : ℤ)) := by
    intro i j m hm
    have := bil_jets wedgeB (by norm_num : (0:ℝ) ≤ 2) (fun a b => by rw [wedgeB_apply]; exact norm_wedgeNX_le a b) (f := α i) (g := α j) (k := m) (Bf := A) (Bg := A) hU hξ hL (hα i) (hα j)
      (fun n hn => hαb i n (hn.trans hm)) (fun n hn => hαb j n (hn.trans hm))
    refine this.trans ?_
    have h2m : (2 : ℝ) ^ m ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hm
    have hLp : 0 ≤ L ^ (-(m : ℤ)) := by positivity
    gcongr
  have hij : ∀ i j : Fin 6, ‖iteratedFDeriv ℝ k (fun η => c i j η • wedgeNX (α i η) (α j η)) ξ‖ ≤
      (2 * 4 ^ k) * B * A ^ 2 * L ^ (-(k : ℤ)) := by
    intro i j
    have := bil_jets (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (NX [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (NX [⋀^Fin 2]→L[ℝ] ℝ))
      (by norm_num : (0:ℝ) ≤ 1) (fun a b => by simpa using norm_smul_le a b)
      (f := c i j) (g := fun η => wedgeB (α i η) (α j η)) (k := k) (Bf := B) (Bg := 2 * A * A * 2 ^ k)
      hU hξ hL (hc i j) (hterm i j) (hcb i j) (hbd i j)
    simp only [ContinuousLinearMap.lsmul_apply, wedgeB_apply] at this
    refine this.trans ?_
    refine le_of_eq ?_
    have : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
    rw [this]; ring
  have hcd : ∀ i j : Fin 6, ContDiffAt ℝ k (fun η => c i j η • wedgeNX (α i η) (α j η)) ξ := by
    intro i j
    have : ContDiffOn ℝ ∞ (fun η => c i j η • wedgeB (α i η) (α j η)) U :=
      contDiffOn_bil (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (NX [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (NX [⋀^Fin 2]→L[ℝ] ℝ)) (hc i j) (hterm i j)
    have h2 := (this.contDiffAt (hU.mem_nhds hξ)).of_le (show (k : WithTop ℕ∞) ≤ ∞ by exact_mod_cast le_top)
    exact h2
  have hcd1 : ∀ i : Fin 6, ContDiffAt ℝ k (fun η => ∑ j : Fin 6, c i j η • wedgeNX (α i η) (α j η)) ξ :=
    fun i => ContDiffAt.sum (fun j _ => hcd i j)
  have hin : ∀ i : Fin 6, ‖iteratedFDeriv ℝ k (fun η => ∑ j : Fin 6, c i j η • wedgeNX (α i η) (α j η)) ξ‖ ≤
      6 * ((2 * 4 ^ k) * B * A ^ 2 * L ^ (-(k : ℤ))) := by
    intro i
    rw [iteratedFDeriv_fun_sum_apply (fun j _ => hcd i j)]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (fun j _ => hij i j)).trans (le_of_eq ?_)
    simp
  rw [iteratedFDeriv_fun_sum_apply (fun i _ => hcd1 i)]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _ => hin i)).trans (le_of_eq ?_)
  simp
  ring

end JFAux
end GaugeExtX
end Approx
end EinsteinSmallDiameter
