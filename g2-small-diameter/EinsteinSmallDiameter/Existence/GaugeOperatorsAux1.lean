import EinsteinSmallDiameter.G2.HodgeCheck

/-!
# Finite checks behind `DΘ_{φ₀} = ∗₀ 𝖲` (lemma `fderiv_Theta_eq_star_opS`)

Integer index identities for the standard `φ = phiC`, `ψ = psiC`, `ε = eps7`, used by
`GaugeOperatorsAux.lean`. `Ac n l G` is the coefficient of the matrix entry `M n l` in
`∑_{ijk} G_{ijk} (D_M φ)_{ijk}`.
-/

namespace EinsteinSmallDiameter
namespace G2

/-- The coefficient of `M n l` in `∑_{ijk} G_{ijk} (D_Mφ₀)_{ijk}`. -/
def Ac (n l : Fin 7) (G : Fin 7 → Fin 7 → Fin 7 → ℤ) : ℤ :=
  sum7 (fun j => sum7 fun k => phiC n j k * G l j k) +
  sum7 (fun i => sum7 fun k => phiC i n k * G i l k) +
  sum7 (fun i => sum7 fun j => phiC i j n * G i j l)

/-- `⟪D_Mφ₀, φ₀⟫` has `M n l`-coefficient `18 δ_{nl}` (before the factor `1/6`). -/
theorem Ac_phi (n l : Fin 7) : Ac n l phiC = 18 * dl n l := by
  revert n l; decide +kernel

/-- `⟪D_Mφ₀, ι_mψ₀⟫` has `M n l`-coefficient `12 φ_{nml}` (before the factor `1/6`). -/
theorem Ac_psi (m n l : Fin 7) : Ac n l (fun i j k => psiC m i j k) = 12 * phiC n m l := by
  revert m n l; decide +kernel

/-- Closed form of `∑_{ijk} ψ_{mijk} ε_{ijkabcd}` (`∗ι_mψ = -e^m ∧ φ`). -/
def Wc (m a b c d : Fin 7) : ℤ :=
  dl m a * phiC b c d - dl m b * phiC a c d + dl m c * phiC a b d - dl m d * phiC a b c

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem psi_eps_0 : ∀ a b c d : Fin 7, a < b → b < c → c < d →
    sum7 (fun i => sum7 fun j => sum7 fun k => psiC 0 i j k * eps7 i j k a b c d) =
      6 * Wc 0 a b c d := by decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem psi_eps_1 : ∀ a b c d : Fin 7, a < b → b < c → c < d →
    sum7 (fun i => sum7 fun j => sum7 fun k => psiC 1 i j k * eps7 i j k a b c d) =
      6 * Wc 1 a b c d := by decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem psi_eps_2 : ∀ a b c d : Fin 7, a < b → b < c → c < d →
    sum7 (fun i => sum7 fun j => sum7 fun k => psiC 2 i j k * eps7 i j k a b c d) =
      6 * Wc 2 a b c d := by decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem psi_eps_3 : ∀ a b c d : Fin 7, a < b → b < c → c < d →
    sum7 (fun i => sum7 fun j => sum7 fun k => psiC 3 i j k * eps7 i j k a b c d) =
      6 * Wc 3 a b c d := by decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem psi_eps_4 : ∀ a b c d : Fin 7, a < b → b < c → c < d →
    sum7 (fun i => sum7 fun j => sum7 fun k => psiC 4 i j k * eps7 i j k a b c d) =
      6 * Wc 4 a b c d := by decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem psi_eps_5 : ∀ a b c d : Fin 7, a < b → b < c → c < d →
    sum7 (fun i => sum7 fun j => sum7 fun k => psiC 5 i j k * eps7 i j k a b c d) =
      6 * Wc 5 a b c d := by decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem psi_eps_6 : ∀ a b c d : Fin 7, a < b → b < c → c < d →
    sum7 (fun i => sum7 fun j => sum7 fun k => psiC 6 i j k * eps7 i j k a b c d) =
      6 * Wc 6 a b c d := by decide +kernel

/-- `∑_{ijk} ψ_{mijk} ε_{ijkabcd} = 6 W_m(abcd)` for increasing `a<b<c<d`. -/
theorem psi_eps (m a b c d : Fin 7) (h1 : a < b) (h2 : b < c) (h3 : c < d) :
    sum7 (fun i => sum7 fun j => sum7 fun k => psiC m i j k * eps7 i j k a b c d) =
      6 * Wc m a b c d := by
  fin_cases m
  · exact psi_eps_0 a b c d h1 h2 h3
  · exact psi_eps_1 a b c d h1 h2 h3
  · exact psi_eps_2 a b c d h1 h2 h3
  · exact psi_eps_3 a b c d h1 h2 h3
  · exact psi_eps_4 a b c d h1 h2 h3
  · exact psi_eps_5 a b c d h1 h2 h3
  · exact psi_eps_6 a b c d h1 h2 h3

/-- The coefficient of `M n l` in `Q_J = (D_Mψ₀)(e_J)`. -/
def Rc (n l a b c d : Fin 7) : ℤ :=
  dl l a * psiC n b c d + dl l b * psiC a n c d + dl l c * psiC a b n d + dl l d * psiC a b c n

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem gauge_check_0 : ∀ l a b c d : Fin 7, a < b → b < c → c < d →
    -Ac 0 l (fun i j k => eps7 i j k a b c d) - 6 * dl 0 l * psiC a b c d +
      6 * sum7 (fun m => phiC 0 m l * Wc m a b c d) = -6 * Rc 0 l a b c d := by decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem gauge_check_1 : ∀ l a b c d : Fin 7, a < b → b < c → c < d →
    -Ac 1 l (fun i j k => eps7 i j k a b c d) - 6 * dl 1 l * psiC a b c d +
      6 * sum7 (fun m => phiC 1 m l * Wc m a b c d) = -6 * Rc 1 l a b c d := by decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem gauge_check_2 : ∀ l a b c d : Fin 7, a < b → b < c → c < d →
    -Ac 2 l (fun i j k => eps7 i j k a b c d) - 6 * dl 2 l * psiC a b c d +
      6 * sum7 (fun m => phiC 2 m l * Wc m a b c d) = -6 * Rc 2 l a b c d := by decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem gauge_check_3 : ∀ l a b c d : Fin 7, a < b → b < c → c < d →
    -Ac 3 l (fun i j k => eps7 i j k a b c d) - 6 * dl 3 l * psiC a b c d +
      6 * sum7 (fun m => phiC 3 m l * Wc m a b c d) = -6 * Rc 3 l a b c d := by decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem gauge_check_4 : ∀ l a b c d : Fin 7, a < b → b < c → c < d →
    -Ac 4 l (fun i j k => eps7 i j k a b c d) - 6 * dl 4 l * psiC a b c d +
      6 * sum7 (fun m => phiC 4 m l * Wc m a b c d) = -6 * Rc 4 l a b c d := by decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem gauge_check_5 : ∀ l a b c d : Fin 7, a < b → b < c → c < d →
    -Ac 5 l (fun i j k => eps7 i j k a b c d) - 6 * dl 5 l * psiC a b c d +
      6 * sum7 (fun m => phiC 5 m l * Wc m a b c d) = -6 * Rc 5 l a b c d := by decide +kernel

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem gauge_check_6 : ∀ l a b c d : Fin 7, a < b → b < c → c < d →
    -Ac 6 l (fun i j k => eps7 i j k a b c d) - 6 * dl 6 l * psiC a b c d +
      6 * sum7 (fun m => phiC 6 m l * Wc m a b c d) = -6 * Rc 6 l a b c d := by decide +kernel

/-- The finite check: the coefficient identity behind `∗₀ 𝖲 D_Mφ₀ = D_Mψ₀`. -/
theorem gauge_check (n l a b c d : Fin 7) (h1 : a < b) (h2 : b < c) (h3 : c < d) :
    -Ac n l (fun i j k => eps7 i j k a b c d) - 6 * dl n l * psiC a b c d +
      6 * sum7 (fun m => phiC n m l * Wc m a b c d) = -6 * Rc n l a b c d := by
  fin_cases n
  · exact gauge_check_0 l a b c d h1 h2 h3
  · exact gauge_check_1 l a b c d h1 h2 h3
  · exact gauge_check_2 l a b c d h1 h2 h3
  · exact gauge_check_3 l a b c d h1 h2 h3
  · exact gauge_check_4 l a b c d h1 h2 h3
  · exact gauge_check_5 l a b c d h1 h2 h3
  · exact gauge_check_6 l a b c d h1 h2 h3

end G2
end EinsteinSmallDiameter
