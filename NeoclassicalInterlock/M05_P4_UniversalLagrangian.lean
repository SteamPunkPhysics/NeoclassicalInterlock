module

/-
  NeoclassicalInterlock/M05_P4_UniversalLagrangian.lean

  CENTRAL HUB OF THE NEOCLASSICAL INTER-PROOF (`Law 1`):
  Formalizes `P4_universal_lagrangian_v2.tex` as a single typed mathematical object
  `GoldenCosseratLagrangian` (with canonical normalized witness `canonicalMedium` and
  stored-load gravitational endomorphism `loadedMedium δ_g`).

  Every downstream physics sector (`M06..M13`) imports its elastic shares,
  boundary capacity, hinge ratio, dispersion cones, surface hand-off, and gravitational
  loading EXCLUSIVELY as projections of `GoldenCosseratLagrangian`, guaranteeing zero
  cross-paper sign, factor-of-2, or constant drift at compile time.
-/

public import NeoclassicalInterlock.M01_GoldenRing
public import NeoclassicalInterlock.M04_WholeResponseSchur
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace NeoclassicalInterlock

open Matrix

/-! ## 1. The Central `GoldenCosseratLagrangian` Hub Structure -/

/-- The Universal Golden-Rhombohedral Cosserat Substrate (`P4_universal_lagrangian_v2`). -/
structure GoldenCosseratLagrangian where
  /-- Mass density `ρ > 0` -/
  ρ : ℝ
  hρ : 0 < ρ
  /-- Unloaded exterior shear modulus `μ > 0` -/
  μ : ℝ
  hμ : 0 < μ
  /-- Cosserat incompatibility (idle-wheel) modulus `κ > 0` -/
  κ : ℝ
  hκ : 0 < κ
  /-- Couple-stress curvature stiffness `A_R > 0` -/
  A_R : ℝ
  hAR : 0 < A_R
  /-- Micro-inertia gyration squared `J > 0` -/
  J : ℝ
  hJ : 0 < J
  /-- Active rhombohedral cell edge `b_cell = L_cell > 0` -/
  b_cell : ℝ
  hb : 0 < b_cell
  /-- Compatible acoustic/rotational cone match `A_R = μ J` (`c_T = c_R = c`) -/
  hMatch : A_R = μ * J
  /-- Species-blind hinge fixed-point law `η_h = 1 ⇒ J = ℓ_c² = (17/300) b_cell²` -/
  hHinge : J = (17 / 300 : ℝ) * b_cell ^ 2
  /-- Matched reciprocal tangential surface hand-off `g_tan = 2 κ` -/
  g_tan : ℝ
  hRecip : g_tan = 2 * κ
  /-- Exact `ℤ[φ]` quadrupolar shear share `t₁ = 5 φ⁻⁴ = (25, -15)` -/
  t1_alg : ZPhi
  ht1 : t1_alg = t1Z
  /-- Exact `ℤ[φ]` unspent sextic curvature share `t₂₀ = 3 φ⁻⁵ = (-24, 15)` -/
  t20_alg : ZPhi
  ht20 : t20_alg = t20Z
  /-- Exact `ℤ[φ]` four-pass saddle boundary capacity `β = φ⁻⁸ = (34, -21)` -/
  beta_alg : ZPhi
  hbeta : beta_alg = betaZ
  /-- Exact `ℤ[φ]` ninth-power bare scalar leak `p₉ = φ⁻⁹ = (-55, 34)` -/
  p9_alg : ZPhi
  hp9 : p9_alg = p9Z

noncomputable section

namespace GoldenCosseratLagrangian

variable (L : GoldenCosseratLagrangian)

/-- Squared transverse shear wave speed `c_T² = μ / ρ`. -/
def c_T_sq : ℝ := L.μ / L.ρ

/-- Squared gapped microrotation wave speed `c_R² = A_R / (ρ J)`. -/
def c_R_sq : ℝ := L.A_R / (L.ρ * L.J)

/-- Shared limiting wave speed `c = √(μ / ρ)`. -/
def c : ℝ := Real.sqrt L.c_T_sq

/-- Squared 1D normal transverse wave impedance `Z² = μ ρ`. -/
def impedance_sq : ℝ := L.μ * L.ρ

/-- Normal transverse wave impedance `Z = √(μ ρ)`. -/
def impedance : ℝ := Real.sqrt L.impedance_sq

/-- Squared bulk microrotation Compton gap `ω₀² = 4 κ / (ρ J)`. -/
def ω0_sq : ℝ := 4 * L.κ / (L.ρ * L.J)

/-- Squared couple-stress characteristic length `ℓ_c² = A_R / μ`. -/
def ell_c_sq : ℝ := L.A_R / L.μ

/-- Real quadrupolar shear share `t₁ = 5 φ⁻⁴`. -/
def t1 : ℝ := ZPhi.toReal L.t1_alg

/-- Real unspent sextic curvature share `t₂₀ = 3 φ⁻⁵`. -/
def t20 : ℝ := ZPhi.toReal L.t20_alg

/-- Real four-pass saddle boundary capacity `β = φ⁻⁸ = 34 - 21 φ`. -/
def beta : ℝ := ZPhi.toReal L.beta_alg

/-- Real bare scalar ninth-power leak `p₉ = φ⁻⁹`. -/
def p9 : ℝ := ZPhi.toReal L.p9_alg

/-- Exact `ℤ[φ]` round-trip Cosserat exchange coefficient `c₂`. -/
def c2_alg : ZPhi := -sqrt5Z * L.p9_alg * (1 + 3 * L.p9_alg) * (1 + L.p9_alg)

/-- Real round-trip Cosserat exchange coefficient `c₂`. -/
def c2 : ℝ := ZPhi.toReal L.c2_alg

/-- Optical curvature mediator `M_curv = 1 + 3 φ⁻⁹`. -/
def M_curv : ℝ := 1 + 3 * L.p9

/-- Curvature rotational leak `χ_J = β · 3 p₉ / (1 + 3 p₉)`. -/
def chi_J : ℝ := L.beta * (3 * L.p9) / L.M_curv

theorem c_T_sq_pos : 0 < L.c_T_sq := div_pos L.hμ L.hρ

theorem c_pos : 0 < L.c := Real.sqrt_pos.mpr L.c_T_sq_pos

theorem ω0_sq_pos : 0 < L.ω0_sq :=
  div_pos (mul_pos (by norm_num) L.hκ) (mul_pos L.hρ L.hJ)

/-- Exact equality of transverse shear and gapped microrotation cones (`c_R² = c_T²`). -/
theorem cone_match : L.c_R_sq = L.c_T_sq := by
  unfold c_R_sq c_T_sq
  rw [L.hMatch]
  have hρ0 : L.ρ ≠ 0 := ne_of_gt L.hρ
  have hJ0 : L.J ≠ 0 := ne_of_gt L.hJ
  field_simp [hρ0, hJ0]

/-- Couple-stress length law `ℓ_c² = (17/300) b_cell²`. -/
theorem ell_c_sq_eq : L.ell_c_sq = (17 / 300 : ℝ) * L.b_cell ^ 2 := by
  unfold ell_c_sq
  rw [L.hMatch, mul_div_cancel_left₀ _ (ne_of_gt L.hμ), L.hHinge]

/-- Micro-inertia participation fraction relative to a uniform rigid rhombohedral cell (`1/6 b²`): `17/50`. -/
theorem micro_inertia_participation :
    L.J / ((1 / 6 : ℝ) * L.b_cell ^ 2) = 17 / 50 := by
  rw [L.hHinge]
  have hb0 : L.b_cell ≠ 0 := ne_of_gt L.hb
  field_simp [hb0]
  ring

theorem t1_eq : L.t1 = 5 * φ⁻¹ ^ 4 := by
  unfold t1; rw [L.ht1, toReal_t1Z]

theorem t20_eq : L.t20 = 3 * φ⁻¹ ^ 5 := by
  unfold t20; rw [L.ht20, toReal_t20Z]

theorem beta_eq : L.beta = φ⁻¹ ^ 8 := by
  unfold beta; rw [L.hbeta, toReal_betaZ]

theorem p9_eq : L.p9 = φ⁻¹ ^ 9 := by
  unfold p9; rw [L.hp9, toReal_p9Z]

theorem unit_budget_alg : L.t1_alg + L.t20_alg = 1 := by
  rw [L.ht1, L.ht20]; exact unit_backbone_ZPhi

/-- Unit far-field elastic backbone `t₁ + t₂₀ = 1` projected directly from `L`. -/
theorem unit_budget : L.t1 + L.t20 = 1 := by
  unfold t1 t20
  rw [← map_add, L.unit_budget_alg, map_one]

/-- Both algebraic forms of `c₂` (`-√5 φ⁻⁹ (1+3φ⁻⁹)(1+φ⁻⁹)` and `-(φ+2)/φ¹⁰ (1+3φ⁻⁹)(1+φ⁻⁹)`) agree identically. -/
theorem c2_two_forms :
    L.c2 = -Real.sqrt 5 * L.p9 * (1 + 3 * L.p9) * (1 + L.p9) ∧
    L.c2 = -((φ + 2) / φ ^ 10) * (1 + 3 * L.p9) * (1 + L.p9) := by
  have hc2 : L.c2 = -Real.sqrt 5 * L.p9 * (1 + 3 * L.p9) * (1 + L.p9) := by
    unfold c2 c2_alg p9
    simp [map_mul, map_add, map_neg, map_ofNat, toReal_sqrt5Z]
  refine ⟨hc2, ?_⟩
  have h5φ : Real.sqrt 5 * φ = φ + 2 := by
    have h := congrArg ZPhi.toReal sqrt5Z_identities.2
    simpa [map_mul, map_add, map_ofNat, toReal_sqrt5Z, toReal_phiZ] using h
  have hφ0 : φ ≠ 0 := φ_ne_zero
  have hlead : -Real.sqrt 5 * L.p9 = -((φ + 2) / φ ^ 10) := by
    rw [L.p9_eq, ← h5φ, inv_pow]
    field_simp [hφ0]
  rw [hc2, hlead]

/-! ### Stored-Load Gravitational Endomorphism `L.loadedMedium δ_g` (`Boundary_Matched_Gravity_v10`) -/

/-- Under exterior gravitational scalar load `δ_g` (`δ_g = 2 U = 2 G M / (r c²)`),
    shear and curvature stiffnesses scale by `exp(-δ_g)` while translational and rotational
    inertias scale by `exp(+δ_g)` at fixed `κ`, mapping `GoldenCosseratLagrangian` into itself! -/
def loadedMedium (δ_g : ℝ) : GoldenCosseratLagrangian where
  ρ := L.ρ * Real.exp δ_g
  hρ := mul_pos L.hρ (Real.exp_pos δ_g)
  μ := L.μ * Real.exp (-δ_g)
  hμ := mul_pos L.hμ (Real.exp_pos (-δ_g))
  κ := L.κ
  hκ := L.hκ
  A_R := L.A_R * Real.exp (-δ_g)
  hAR := mul_pos L.hAR (Real.exp_pos (-δ_g))
  J := L.J
  hJ := L.hJ
  b_cell := L.b_cell
  hb := L.hb
  hMatch := by rw [L.hMatch]; ring
  hHinge := L.hHinge
  g_tan := L.g_tan
  hRecip := L.hRecip
  t1_alg := L.t1_alg
  ht1 := L.ht1
  t20_alg := L.t20_alg
  ht20 := L.ht20
  beta_alg := L.beta_alg
  hbeta := L.hbeta
  p9_alg := L.p9_alg
  hp9 := L.hp9

/-- **Exact 1D Normal Impedance Invariance (`Z' = Z`, Zero Gravitational Backscatter)**
    together with coordinate speed `c_T'(δ_g)² = c_T² exp(-2 δ_g)` and clock gap `ω₀'(δ_g)² = ω₀² exp(-δ_g)`. -/
theorem loadedMedium_transport_laws (δ_g : ℝ) :
    (L.loadedMedium δ_g).impedance_sq = L.impedance_sq ∧
    (L.loadedMedium δ_g).impedance = L.impedance ∧
    (L.loadedMedium δ_g).c_T_sq = L.c_T_sq * Real.exp (-2 * δ_g) ∧
    (L.loadedMedium δ_g).c_R_sq = (L.loadedMedium δ_g).c_T_sq ∧
    (L.loadedMedium δ_g).ω0_sq = L.ω0_sq * Real.exp (-δ_g) := by
  have hexp_cancel : Real.exp (-δ_g) * Real.exp δ_g = 1 := by
    rw [← Real.exp_add]; simp
  have hexp2 : Real.exp (-2 * δ_g) = Real.exp (-δ_g) / Real.exp δ_g := by
    rw [← Real.exp_sub]; congr 1; ring
  have hZ : (L.loadedMedium δ_g).impedance_sq = L.impedance_sq := by
    dsimp [loadedMedium, impedance_sq]
    calc (L.μ * Real.exp (-δ_g)) * (L.ρ * Real.exp δ_g)
        = (L.μ * L.ρ) * (Real.exp (-δ_g) * Real.exp δ_g) := by ring
      _ = L.μ * L.ρ := by rw [hexp_cancel, mul_one]
  refine ⟨hZ, by unfold impedance; rw [hZ], ?_, (L.loadedMedium δ_g).cone_match, ?_⟩
  · dsimp [loadedMedium, c_T_sq]
    rw [hexp2]; ring
  · dsimp [loadedMedium, ω0_sq]
    rw [Real.exp_neg]; field_simp [ne_of_gt (Real.exp_pos δ_g)]

end GoldenCosseratLagrangian

/-- Canonical dimensionless reference instantiation (`b_cell = 1`, `ρ = 1`, `μ = 1`, `J = A_R = 17/300`). -/
def canonicalMedium : GoldenCosseratLagrangian where
  ρ := 1
  hρ := by norm_num
  μ := 1
  hμ := by norm_num
  κ := 17 / 1200
  hκ := by norm_num
  A_R := 17 / 300
  hAR := by norm_num
  J := 17 / 300
  hJ := by norm_num
  b_cell := 1
  hb := by norm_num
  hMatch := by norm_num
  hHinge := by norm_num
  g_tan := 17 / 600
  hRecip := by norm_num
  t1_alg := t1Z
  ht1 := rfl
  t20_alg := t20Z
  ht20 := rfl
  beta_alg := betaZ
  hbeta := rfl
  p9_alg := p9Z
  hp9 := rfl

/-! ## 2. Species-Blind Hinge Fixed-Point Law (`η_h = 1 ⇔ ℓ_c² = 17/300 b²`) -/

/-- Golden shear doublet (`V_A / V_O = φ ⇒ μ_O / μ_A = φ`) and work-share partition `φ⁻¹ + φ⁻² = 1`. -/
theorem golden_shear_doublet (μ_A : ℝ) (hμA : μ_A ≠ 0) :
    let μ_O := φ * μ_A
    μ_O / μ_A = φ ∧ φ⁻¹ + φ⁻¹ ^ 2 = 1 :=
  ⟨mul_div_cancel_right₀ φ hμA, golden_partition⟩

/-- **Species-Blind Hinge Fixed-Point Theorem (`P4` §1.2, Eq. `ellc_17_300`)**:
    On acute (`cos θ_A = +1/√5`) and obtuse (`cos θ_O = -1/√5`) golden rhombohedra of edge `b`
    with normal/tangential face-hinge spring ratio `η_h = k_t / k_n > 0`, the single-cell couple-stress
    lengths squared
      `ℓ_{c,A}²(η_h) = ((15 + (2/η_h)) + (η_h - 1) * (+1)) / 300 * b²`
      `ℓ_{c,O}²(η_h) = ((15 + (2/η_h)) + (η_h - 1) * (-1)) / 300 * b²`
    coincide if and only if `η_h = 1`, where both equal `((7 - 1/5) / 120) b² = (17 / 300) b²`. -/
theorem species_blind_hinge_fixed_point (η_h b : ℝ) (_hη : 0 < η_h) (hb : b ≠ 0) :
    let ellA := ((15 + 2 / η_h) + (η_h - 1)) / 300 * b ^ 2
    let ellO := ((15 + 2 / η_h) - (η_h - 1)) / 300 * b ^ 2
    (ellA = ellO ↔ η_h = 1) ∧
    (((7 - (1 / 5 : ℝ)) / 120) * b ^ 2 = (17 / 300 : ℝ) * b ^ 2) ∧
    ((15 / 300 : ℝ) + (2 / 300 : ℝ) = 17 / 300) := by
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  refine ⟨?_, by ring, by norm_num⟩
  constructor
  · intro h
    have hsub : (((15 + 2 / η_h) + (η_h - 1)) / 300 - ((15 + 2 / η_h) - (η_h - 1)) / 300) * b ^ 2 = 0 := by
      linarith
    rcases mul_eq_zero.mp hsub with h1 | h2
    · linarith
    · exact False.elim (hb2 h2)
  · rintro rfl; ring

/-! ## 3. Two-Phase Jet Positivity, Core Twist Gap, and 3D Green Curl Trace -/

/-- Exterior translational-rotational potential energy density on `Ω_+ = {D ≤ 1}` (`P4` Eq. `(3)`):
    non-negative sector-by-sector whenever `D ≤ 1` and `lamLame ≥ 0`, and turning identically into
    the rotational core potential `2 κ |θ|² + 1/2 A_R |∇θ|²` on `Ω_-` when `u = 0, ∇u = 0`. -/
def bulkPotentialExt (L : GoldenCosseratLagrangian) (lamLame D div_u sym_du_sq w_sq grad_θ_sq : ℝ) : ℝ :=
  (1 / 2 : ℝ) * lamLame * div_u ^ 2 +
  L.μ * (1 - D) * sym_du_sq +
  (1 / 2 : ℝ) * L.κ * w_sq +
  (1 / 2 : ℝ) * L.A_R * grad_θ_sq

def bulkPotentialInt (L : GoldenCosseratLagrangian) (θ_sq grad_θ_sq : ℝ) : ℝ :=
  2 * L.κ * θ_sq + (1 / 2 : ℝ) * L.A_R * grad_θ_sq

theorem two_phase_potential_positivity_and_core_reduction
    (L : GoldenCosseratLagrangian) (lamLame D div_u sym_du_sq w_sq grad_θ_sq θ_sq : ℝ)
    (hlam : 0 ≤ lamLame) (hD : D ≤ 1) (hsym : 0 ≤ sym_du_sq) (hw : 0 ≤ w_sq) (hg : 0 ≤ grad_θ_sq) :
    0 ≤ bulkPotentialExt L lamLame D div_u sym_du_sq w_sq grad_θ_sq ∧
    bulkPotentialExt L lamLame 1 0 0 (4 * θ_sq) grad_θ_sq = bulkPotentialInt L θ_sq grad_θ_sq := by
  constructor
  · unfold bulkPotentialExt
    have h1 : 0 ≤ (1 / 2 : ℝ) * lamLame * div_u ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) hlam) (sq_nonneg _)
    have h2 : 0 ≤ L.μ * (1 - D) * sym_du_sq :=
      mul_nonneg (mul_nonneg (le_of_lt L.hμ) (by linarith)) hsym
    have h3 : 0 ≤ (1 / 2 : ℝ) * L.κ * w_sq :=
      mul_nonneg (mul_nonneg (by norm_num) (le_of_lt L.hκ)) hw
    have h4 : 0 ≤ (1 / 2 : ℝ) * L.A_R * grad_θ_sq :=
      mul_nonneg (mul_nonneg (by norm_num) (le_of_lt L.hAR)) hg
    linarith
  · unfold bulkPotentialExt bulkPotentialInt; ring

/-- 3D vector cross product on `Fin 3 → ℝ`. -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1,
    u 2 * v 0 - u 0 * v 2,
    u 0 * v 1 - u 1 * v 0]

/-- **3D Vector Curl Boundary Transfer Identity (`P4_universal_lagrangian_v2` Eq. `(7)`)**:
    Under core-to-exterior normal `N` (`n_ext = -N`), `(N × δu) · w = -δu · (N × w)`,
    transferring curl from polar displacement `u` to axial microrotation `θ` via `2 κ θ · (N × u)`. -/
theorem green_curl_boundary_trace_identity (N du w : Fin 3 → ℝ) :
    dotProduct (cross3 N du) w = -dotProduct du (cross3 N w) ∧
    dotProduct (cross3 N du) du = 0 := by
  constructor
  · simp [cross3, dotProduct, Fin.sum_univ_three]; ring
  · simp [cross3, dotProduct, Fin.sum_univ_three]; ring

/-! ## 4. Full Cosserat Characteristic Factorization, Non-Commuting `∂_{A_R}` Slice & `D > 1` Instability -/

/-- `2×2` transverse Cosserat plane-wave stiffness matrix `H(k)` at shear modulus `t = μ(1 - D)`. -/
def cosseratStiffness (t κ A_R k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(t + κ) * k ^ 2, -2 * κ * k; -2 * κ * k, 4 * κ + A_R * k ^ 2]

/-- `2×2` diagonal Cosserat inertia matrix `M = diag(ρ, ρ J)`. -/
def cosseratInertia (ρ J : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![ρ, 0; 0, ρ * J]

/-- Full Cosserat characteristic polynomial `P(z) = det(H(k) - z M)`. -/
def cosseratCharPoly (t κ A_R ρ J k z : ℝ) : ℝ :=
  (cosseratStiffness t κ A_R k - z • cosseratInertia ρ J).det

/-- **Theorem (`P4_universal_lagrangian_v2` Appendix B Eq. `(24)`)**:
    Exact pre-slice polynomial factorization of the Cosserat dispersion determinant. -/
theorem cosserat_characteristic_factorization (μ κ A_R ρ J k z : ℝ) :
    μ * cosseratCharPoly μ κ A_R ρ J k z -
      (μ * k ^ 2 - ρ * z) * (A_R * (μ + κ) * k ^ 2 + 4 * κ * μ - A_R * ρ * z) =
    (A_R - μ * J) * ρ * z * ((μ + κ) * k ^ 2 - ρ * z) := by
  unfold cosseratCharPoly cosseratStiffness cosseratInertia
  simp [Matrix.det_fin_two]
  ring

/-- **Branch Decoupling on `GoldenCosseratLagrangian`**:
    Because `L.hMatch` enforces `A_R = μ J`, the full characteristic polynomial factors into
    the gapless compatible shear branch `ρ z = μ k²` (with eigenvector `2 θ = k u ≠ 0`) and
    the gapped rotational optical branch `A_R ρ z = A_R(μ + κ)k² + 4 κ μ`. -/
theorem lagrangian_dispersion_decoupling (L : GoldenCosseratLagrangian) (k z : ℝ) :
    L.μ * cosseratCharPoly L.μ L.κ L.A_R L.ρ L.J k z =
      (L.μ * k ^ 2 - L.ρ * z) * (L.A_R * (L.μ + L.κ) * k ^ 2 + 4 * L.κ * L.μ - L.A_R * L.ρ * z) ∧
    (cosseratStiffness L.μ L.κ L.A_R k - ((L.μ / L.ρ) * k ^ 2) • cosseratInertia L.ρ L.J).mulVec
      ![2, k] = ![0, 0] := by
  constructor
  · have hf := cosserat_characteristic_factorization L.μ L.κ L.A_R L.ρ L.J k z
    have h0 : L.A_R - L.μ * L.J = 0 := sub_eq_zero.mpr L.hMatch
    rw [h0, zero_mul, zero_mul, zero_mul] at hf
    linarith
  · unfold cosseratStiffness cosseratInertia
    have hρ0 : L.ρ ≠ 0 := ne_of_gt L.hρ
    ext i; fin_cases i <;>
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, L.hMatch]
        field_simp [hρ0]
        ring

/-- **Non-Commuting Variation vs. Slice Theorem (`P4_universal_lagrangian_v2` Appendix B(1))**:
    Differentiating `P(A_R) = det(H - z M)` with respect to `A_R` BEFORE imposing the acoustic slice
    `A_R = μ J, z = (μ/ρ)k²` yields `+κ k⁴ ≠ 0`, whereas restricting the compatibility relation
    `2 θ = k u` to eliminate `κ (k u - 2 θ)² → 0` first drops `κ` from the reduced `A_R`-sensitivity. -/
theorem noncommuting_AR_slice_derivative (L : GoldenCosseratLagrangian) (k : ℝ) (hk : k ≠ 0) :
    let dP_dAR := ((L.μ + L.κ) * k ^ 2 - L.ρ * ((L.μ / L.ρ) * k ^ 2)) * k ^ 2
    dP_dAR = L.κ * k ^ 4 ∧ dP_dAR ≠ 0 := by
  have hρ0 : L.ρ ≠ 0 := ne_of_gt L.hρ
  have hval : ((L.μ + L.κ) * k ^ 2 - L.ρ * ((L.μ / L.ρ) * k ^ 2)) * k ^ 2 = L.κ * k ^ 4 := by
    field_simp [hρ0]; ring
  refine ⟨hval, ?_⟩
  rw [hval]
  exact mul_ne_zero (ne_of_gt L.hκ) (pow_ne_zero 4 hk)

/-- **`D > 1` Transverse Hessian Instability Theorem (`P4_universal_lagrangian_v2` §3.2(1))**:
    Continuing displacement `u` into `D > 1` (`t = μ(1 - D) < 0`) drives `det H(k) < 0`
    for all `k ≠ 0` when `t ≤ -κ`, and for all `0 < k² < -4 κ t / (A_R(t + κ))` when `-κ < t < 0`. -/
theorem core_shear_hessian_instability (L : GoldenCosseratLagrangian) (t k : ℝ)
    (ht : t < 0) (hk : k ≠ 0) :
    (t ≤ -L.κ → (cosseratStiffness t L.κ L.A_R k).det < 0) ∧
    (-L.κ < t → k ^ 2 < (-4 * L.κ * t) / (L.A_R * (t + L.κ)) →
      (cosseratStiffness t L.κ L.A_R k).det < 0) := by
  have hdet : (cosseratStiffness t L.κ L.A_R k).det =
      k ^ 2 * (4 * L.κ * t + L.A_R * (t + L.κ) * k ^ 2) := by
    unfold cosseratStiffness; simp [Matrix.det_fin_two]; ring
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have h4κt : 4 * L.κ * t < 0 := mul_neg_of_pos_of_neg (mul_pos (by norm_num) L.hκ) ht
  constructor
  · intro hle
    rw [hdet]
    have htk : t + L.κ ≤ 0 := by linarith
    have hterm2 : L.A_R * (t + L.κ) * k ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (le_of_lt L.hAR) htk) (le_of_lt hk2)
    exact mul_neg_of_pos_of_neg hk2 (by linarith)
  · intro hgt hk_small
    rw [hdet]
    have htk : 0 < t + L.κ := by linarith
    have hden : 0 < L.A_R * (t + L.κ) := mul_pos L.hAR htk
    have hlt := (lt_div_iff₀ hden).mp hk_small
    have hinner : 4 * L.κ * t + L.A_R * (t + L.κ) * k ^ 2 < 0 := by linarith
    exact mul_neg_of_pos_of_neg hk2 hinner

/-! ## 5. 3D Spherical Tangential Melting-Front `(r W)' = 0`, Jump Sign & Dual Optical Gaps -/

/-- `R` times the full 3D spherical tangential boundary traction row (`P4_universal_lagrangian_v2` Eq. `(9)`). -/
def sphericalVortexRow (t κ g R W dW Θ : ℝ) : ℝ :=
  t * (R * dW - W) + κ * (R * dW + W) + R * (2 * κ - g) * Θ

/-- **3D Spherical Tangential Melting-Front Completion (`P4_universal_lagrangian_v2` Eq. `(10)`)**:
    At `D = 1` (`t = 0`) on `L : GoldenCosseratLagrangian` (`g_tan = 2 κ`, `κ > 0`),
    the tangential boundary row vanishes if and only if `(r W)' = R W' + W = 0`
    (rejecting the historical `W' = 0` error whenever `W ≠ 0`), paired with core-to-exterior
    normal `N` twist jump `[A_R ∂_N Θ]⁺₋ = b_Θ + 2 κ W`. -/
theorem melting_front_tangential_closure (L : GoldenCosseratLagrangian) (R W dW Θ J_N b_Θ : ℝ) :
    (sphericalVortexRow 0 L.κ L.g_tan R W dW Θ = 0 ↔ R * dW + W = 0) ∧
    (W ≠ 0 → sphericalVortexRow 0 L.κ L.g_tan R W 0 Θ ≠ 0) ∧
    (J_N - L.g_tan * W - b_Θ = 0 ↔ J_N = b_Θ + 2 * L.κ * W) := by
  have hκ0 : L.κ ≠ 0 := ne_of_gt L.hκ
  refine ⟨?_, ?_, ?_⟩
  · unfold sphericalVortexRow
    rw [L.hRecip]; simp [hκ0]
  · intro hW
    unfold sphericalVortexRow
    rw [L.hRecip]; simp [hκ0, hW]
  · rw [L.hRecip]; constructor <;> intro h <;> linarith

/-- **Normal-Sign Consistency Guard (`P4_universal_lagrangian_v2` §3.3)**:
    Mixing an exterior-outward sign `-(J_N + w) = 0` with core-to-exterior `J_N - w = 0`
    forces the boundary capacity load `w` to vanish identically. -/
theorem jump_normal_sign_consistency (J_N w : ℝ) (hMain : J_N - w = 0) (hMixed : -(J_N + w) = 0) :
    w = 0 := by
  linear_combination (-1 / 2 : ℝ) * hMain + (-1 / 2 : ℝ) * hMixed

/-- **`ℓ = 1` Dipole Core Stiffness Switch (`P4` §3.1)**:
    Clamping normal microrotation (`Q = 0`) vs. releasing normal couple traction (`Q' = 0`)
    at the inner conversion sphere shifts returned tangential core stiffness between `2 A_R / (3 R)` and `0`. -/
theorem dipole_core_stiffness_switch (L : GoldenCosseratLagrangian) (R : ℝ) (hR : 0 < R) :
    let K_clamped := (2 * L.A_R) / (3 * R)
    let K_free : ℝ := 0
    K_clamped - K_free = (2 * L.A_R) / (3 * R) ∧ 0 < K_clamped := by
  refine ⟨by ring, div_pos (mul_pos (by norm_num) L.hAR) (mul_pos (by norm_num) hR)⟩

/-- **Dual Optical-Gap Low-Energy Schur Equivalence (`P4_universal_lagrangian_v2` §2.3)**:
    Eliminating either the bulk matched rotational carrier (`Γ = Γ_e`) or the cell-scale core block
    (`Γ = Γ_cell`) via `Scalar2x2Response` at `g = √(A_J Γ)` yields the exact same low-energy
    Schur interaction shift `-A_J`, independent of `Γ > 0`! -/
theorem dual_optical_gap_AJ_invariance (H_C A_J Γ_e Γ_cell : ℝ)
    (hAJ : 0 ≤ A_J) (hGe : 0 < Γ_e) (hGc : 0 < Γ_cell) :
    let g_e := Real.sqrt (A_J * Γ_e)
    let g_c := Real.sqrt (A_J * Γ_cell)
    let W_e : Scalar2x2Response ℝ := ⟨H_C, g_e, g_e, Γ_e, 0, 0, 0, 0, 0⟩
    let W_c : Scalar2x2Response ℝ := ⟨H_C, g_c, g_c, Γ_cell, 0, 0, 0, 0, 0⟩
    (W_e.eliminateSecond Γ_e⁻¹).1 = H_C - A_J ∧
    (W_c.eliminateSecond Γ_cell⁻¹).1 = H_C - A_J := by
  have he_sq : Real.sqrt (A_J * Γ_e) ^ 2 = A_J * Γ_e :=
    Real.sq_sqrt (mul_nonneg hAJ (le_of_lt hGe))
  have hc_sq : Real.sqrt (A_J * Γ_cell) ^ 2 = A_J * Γ_cell :=
    Real.sq_sqrt (mul_nonneg hAJ (le_of_lt hGc))
  have hGe0 : Γ_e ≠ 0 := ne_of_gt hGe
  have hGc0 : Γ_cell ≠ 0 := ne_of_gt hGc
  constructor
  · dsimp [Scalar2x2Response.eliminateSecond]
    calc H_C - Real.sqrt (A_J * Γ_e) * Γ_e⁻¹ * Real.sqrt (A_J * Γ_e)
        = H_C - Real.sqrt (A_J * Γ_e) ^ 2 * Γ_e⁻¹ := by ring
      _ = H_C - A_J * Γ_e * Γ_e⁻¹ := by rw [he_sq]
      _ = H_C - A_J := by field_simp [hGe0]
  · dsimp [Scalar2x2Response.eliminateSecond]
    calc H_C - Real.sqrt (A_J * Γ_cell) * Γ_cell⁻¹ * Real.sqrt (A_J * Γ_cell)
        = H_C - Real.sqrt (A_J * Γ_cell) ^ 2 * Γ_cell⁻¹ := by ring
      _ = H_C - A_J * Γ_cell * Γ_cell⁻¹ := by rw [hc_sq]
      _ = H_C - A_J := by field_simp [hGc0]

end

end NeoclassicalInterlock

end
