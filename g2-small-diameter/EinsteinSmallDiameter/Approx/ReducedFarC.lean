import EinsteinSmallDiameter.Approx.ReducedFarB

/-!
# `kdf_dk_frame`, part 2: the differential of `k_a`
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil BulkTorsion

/-- `d(e^i∧e^j∧e^k)` at `p` (the same computation as in `bt_d_fcE`). -/
theorem rfc_d_kE (I : ConstructionInput) (p : BulkCover I.D) (a b d : Fin 6) :
    (atPoint (TauCeti.mextDeriv (kE I.D a b d)) p : Alt 4) =
      pullAlt (cofr I p) (D3s (dstd (Scales.mt I.P) a) (dstd (Scales.mt I.P) b) (dstd (Scales.mt I.P) d)
        (e1s a.succ) (e1s b.succ) (e1s d.succ)) := by
  have h3 := bt_leib3 (coframeCover I.D a) (coframeCover I.D b) (coframeCover I.D d) (kcoframe_smooth I.D a)
    (kcoframe_smooth I.D b) (kcoframe_smooth I.D d) p
  have h0 : kE I.D a b d = TauCeti.RoughForm.wedge (coframeCover I.D a)
      (TauCeti.RoughForm.wedge (coframeCover I.D b) (coframeCover I.D d)) := rfl
  have e2 : ∀ k : Fin 6, (atPoint (TauCeti.mextDeriv (coframeCover I.D k)) p : Alt 2) =
      pullAlt (cofr I p) (dstd (Scales.mt I.P) k) := fun k => bt_d_eC I p k
  have e4 : ∀ k : Fin 6, (atPoint (coframeCover I.D k) p : Alt 1) = pullAlt (cofr I p) (e1s k.succ) :=
    fun k => (pullAlt_cofr_e1s I p k.succ).symm
  rw [h0, h3, bt_pull_D3s, e2, e2, e2, e4, e4, e4]

/-- **`d k_a = cofr^* s`** with `s = rfbS a (F_frame) m̃`. -/
theorem rfc_dk (I : ConstructionInput) (a : Fin 7) (p : BulkCover I.D) :
    (atPoint (TauCeti.mextDeriv (fun q : BulkCover I.D => kForm I a q :
        TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ 3)) p : Alt 4) =
      pullAlt (cofr I p) (rfbS a (frameExp I.P (bulkProj I.D p) (Fval I (bulkProj I.D p))) (Scales.mt I.P)) := by
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by fin_cases a <;> simp
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have e : (fun q : BulkCover I.D => kForm I 0 q : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ 3) =
        kTh I.D 0 5 := funext fun q => (bt_kTh_ev I 0 5 q).symm
    rw [e]; exact bt_d_kTh I p 0 5
  · have e : (fun q : BulkCover I.D => kForm I 1 q : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ 3) =
        kTh I.D 1 3 := funext fun q => (bt_kTh_ev I 1 3 q).symm
    rw [e]; exact bt_d_kTh I p 1 3
  · have e : (fun q : BulkCover I.D => kForm I 2 q : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ 3) =
        kTh I.D 2 4 := funext fun q => (bt_kTh_ev I 2 4 q).symm
    rw [e]; exact bt_d_kTh I p 2 4
  · have e : (fun q : BulkCover I.D => kForm I 3 q : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ 3) =
        kE I.D 0 1 2 := funext fun q => (bt_kE_ev I 0 1 2 q).symm
    rw [e]; exact rfc_d_kE I p 0 1 2
  · have e : (fun q : BulkCover I.D => kForm I 4 q : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ 3) =
        kE I.D 0 3 4 := funext fun q => (bt_kE_ev I 0 3 4 q).symm
    rw [e]; exact rfc_d_kE I p 0 3 4
  · have e : (fun q : BulkCover I.D => kForm I 5 q : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ 3) =
        kE I.D 2 3 5 := funext fun q => (bt_kE_ev I 2 3 5 q).symm
    rw [e]; exact rfc_d_kE I p 2 3 5
  · have e : (fun q : BulkCover I.D => kForm I 6 q : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ 3) =
        kE I.D 1 4 5 := funext fun q => (bt_kE_ev I 1 4 5 q).symm
    rw [e]; exact rfc_d_kE I p 1 4 5

/-- **`kdf_dk_frame`**: `d k_a = cofr^* s`, `‖s‖ ≤ C(‖F_frame − F₀s‖ + m̃)`. -/
theorem rfc_dk_frame : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : ConstructionInput) (a : Fin 7) (p : BulkCover I.D),
    ∃ s : Alt 4, atPoint (TauCeti.mextDeriv (fun q : BulkCover I.D => kForm I a q :
        TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ 3)) p = pullAlt (cofr I p) s ∧
      ‖s‖ ≤ C * (‖frameExp I.P (bulkProj I.D p) (Fval I (bulkProj I.D p)) - F0s (Scales.mt I.P)‖ +
        Scales.mt I.P) := by
  obtain ⟨C, hC0, hC⟩ := rfb_S_bound
  refine ⟨C, hC0, fun I a p => ⟨_, rfc_dk I a p, ?_⟩⟩
  have := hC a (frameExp I.P (bulkProj I.D p) (Fval I (bulkProj I.D p))) (Scales.mt I.P)
  rwa [abs_of_pos (mt_pos I.P)] at this

end Approx
end EinsteinSmallDiameter
