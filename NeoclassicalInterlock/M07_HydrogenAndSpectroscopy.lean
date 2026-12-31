module

/-
  NeoclassicalInterlock/M07_HydrogenAndSpectroscopy.lean

  Hydrogen 1s Ground-State Closure, Laboratory Spectroscopy & Aiming Kinematics
  (`P_hydrogen_1s_v2`, `P_fingerprints_v2`, `P_aiming_problem_v2`)
  consuming `GoldenCosseratLagrangian`, `M06_AlphaAndConversion`, `M04_WholeResponseSchur`,
  and `M02_HarmonicsAndDesign`:
  - Exact radial 3D Schrödinger ground-state derivative identity `(-ħ²/2m_e)(R'' + 2/r R') - C ħ c / r R = E₁(C) R`
    discharged via genuine Mathlib `HasDerivAt` calculus (`E₁(C) = -1/2 m_e c² C²`, `a_C = ħ/(m_e c C)`).
  - Exact `1s` interior carrier-action antiderivative `∫₀^{u_r} 4 u² e^{-2u} du = 1 - e^{-2u_r}(1 + 2u_r + 2u_r²)`
    and certified rational bracket `323323 / 10^6 < 1 - 5 e⁻² < 323324 / 10^6` via `Real.exp_neg_one_gt_d9`/`lt_d9`.
  - Gordon/Pauli spin-curl velocity `v_φ(r, ϑ) = C c sin ϑ` (`-n'/n = 2/a_C` radially constant with `0` phase current),
    Congruence Point I (`v_eq(C) = α c ⇔ C = α`), `c_T(a₀) = α c` from `L.unit_budget`, `Mach(a₀, π/2) = 1`,
    and line-vortex `1/r` contrast.
  - Spatial mass-squared relativistic clock resummation `ε + ε²/(2 m_e c²) = E_NR` and exterior 4-part Schur
    twist return `S_θ(k, z)` via `Scalar2x2Response.eliminateSecond`.
  - Rank-4 bulk isotropy (`l = 1..5 ∈ forbIList`), Wigner-Eckart `H₆` `4f` hierarchy (`4f_{5/2} = 0`,
    `4f_{7/2}` ratios `(4/7, 1/4, 9/28)`), zero-trace signed Zeeman `d_{F, |m|}` tables, clamped vs. free
    boundary shell width ratio `√φ`, and orientation-free Sanner `¹⁷¹Yb⁺` `(1, 14, 350)` moment lower bound.
  - Phased-array clock-synchronization relabeling invariance (`P_aiming_problem_v2` Eq. `(8)–(10)`),
    3-sector acceleration-gradient decomposition `M = (1/3)(tr M) I₃ + S + W`, and two-material rank-5 parity matrix.
-/

public import NeoclassicalInterlock.M02_HarmonicsAndDesign
public import NeoclassicalInterlock.M06_AlphaAndConversion
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace NeoclassicalInterlock

open Matrix

noncomputable section

/-! ## 1. Exact `1s` Radial Schrödinger Ground-State & Interior Action Calculus (`P_hydrogen_1s_v2`) -/

/-- Unnormalized radial `1s` envelope `R_C(r) = exp(-r / a_C)`. -/
def radial1s (a_C r : ℝ) : ℝ := Real.exp (-r / a_C)

theorem hasDerivAt_radial1s (a_C r : ℝ) :
    HasDerivAt (radial1s a_C) (-(1 / a_C) * radial1s a_C r) r := by
  unfold radial1s
  have hlin : HasDerivAt (fun x : ℝ => -x / a_C) (-(1 / a_C)) r := by
    simpa [neg_div, one_div] using (hasDerivAt_id r).neg.div_const a_C
  simpa [mul_comm] using hlin.exp

theorem hasDerivAt_radial1s_deriv (a_C r : ℝ) :
    HasDerivAt (fun x => -(1 / a_C) * radial1s a_C x) ((1 / a_C) ^ 2 * radial1s a_C r) r := by
  have h1 := (hasDerivAt_radial1s a_C r).const_mul (-(1 / a_C))
  convert h1 using 1
  ring

/-- **Theorem (`P_hydrogen_1s_v2` Theorem 4.1 Exact Conditional `1s` Closure)**:
    At Bohr-like scale `a_C = ħ / (m_e c C)` (`C > 0`), the genuine first and second derivatives
    `R' = -(1/a_C) R` and `R'' = (1/a_C)² R` of `radial1s a_C` satisfy the 3D radial Schrödinger
    eigenvalue identity `-(ħ² / (2 m_e))(R'' + (2 / r) R') - (C ħ c / r) R = E₁(C) R`
    pointwise for every `r ≠ 0`, with `E₁(C) = -1/2 m_e c² C²` and exact virial ratios. -/
theorem hydrogen_1s_radial_closure (hbar m_e c C r : ℝ)
    (hhbar : 0 < hbar) (hme : 0 < m_e) (hc : 0 < c) (hC : 0 < C) (hr : r ≠ 0) :
    let a_C := hbar / (m_e * c * C)
    let E1  := -(1 / 2 : ℝ) * m_e * c ^ 2 * C ^ 2
    let R   := radial1s a_C r
    let dR  := -(1 / a_C) * R
    let ddR := (1 / a_C) ^ 2 * R
    let V_avg := -m_e * c ^ 2 * C ^ 2
    let T_avg := (1 / 2 : ℝ) * m_e * c ^ 2 * C ^ 2
    HasDerivAt (radial1s a_C) dR r ∧
    HasDerivAt (fun x => -(1 / a_C) * radial1s a_C x) ddR r ∧
    (-(hbar ^ 2 / (2 * m_e)) * (ddR + (2 / r) * dR) + (-C * hbar * c / r) * R = E1 * R) ∧
    V_avg = 2 * E1 ∧ T_avg = -E1 ∧ T_avg + V_avg = E1 := by
  intro a_C E1 R dR ddR V_avg T_avg
  refine ⟨hasDerivAt_radial1s a_C r, hasDerivAt_radial1s_deriv a_C r, ?_, by ring, by ring, by ring⟩
  dsimp only [a_C, E1, dR, ddR]
  have hhb0 : hbar ≠ 0 := ne_of_gt hhbar
  have hme0 : m_e ≠ 0 := ne_of_gt hme
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hC0 : C ≠ 0 := ne_of_gt hC
  field_simp [hhb0, hme0, hc0, hC0, hr]
  ring

/-- Cumulative normalized `1s` radial carrier action `F_{1s}(u) = 1 - e^{-2u}(1 + 2u + 2u²)`. -/
def action1sCDF (u : ℝ) : ℝ :=
  1 - Real.exp (-2 * u) * (1 + 2 * u + 2 * u ^ 2)

/-- **Exact `1s` Interior Carrier-Action Antiderivative & Certified `32.33%` Enclosure
    (`P_hydrogen_1s_v2` Eq. `(16)`)**:
    (1) `F_{1s}(0) = 0` and `d/du F_{1s}(u) = 4 u² e^{-2u}` for all `u ∈ ℝ`;
    (2) `F_{1s}(1) = 1 - 5 e⁻² ∈ (323323 / 10^6, 323324 / 10^6)`. -/
theorem hydrogen_1s_interior_action_and_bounds :
    action1sCDF 0 = 0 ∧
    (∀ u : ℝ, HasDerivAt action1sCDF (4 * u ^ 2 * Real.exp (-2 * u)) u) ∧
    action1sCDF 1 = 1 - 5 * Real.exp (-2) ∧
    (323323 / 1000000 : ℝ) < action1sCDF 1 ∧
    action1sCDF 1 < (323324 / 1000000 : ℝ) := by
  have h0 : action1sCDF 0 = 0 := by unfold action1sCDF; simp
  have hderiv : ∀ u : ℝ, HasDerivAt action1sCDF (4 * u ^ 2 * Real.exp (-2 * u)) u := by
    intro u
    unfold action1sCDF
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-2 * x)) (-2 * Real.exp (-2 * u)) u := by
      have hlin : HasDerivAt (fun x : ℝ => -2 * x) (-2) u := by
        simpa using (hasDerivAt_id u).const_mul (-2 : ℝ)
      simpa [mul_comm] using hlin.exp
    have hpoly : HasDerivAt (fun x : ℝ => 1 + 2 * x + 2 * x ^ 2) (2 + 4 * u) u := by
      have h1 : HasDerivAt (fun x : ℝ => 1 + 2 * x) 2 u := by
        simpa using ((hasDerivAt_id u).const_mul (2 : ℝ)).const_add (1 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (4 * u) u := by
        convert ((hasDerivAt_pow 2 u).const_mul (2 : ℝ)) using 1; ring
      have hfn : (fun x : ℝ => 1 + 2 * x + 2 * x ^ 2) =
          ((fun x : ℝ => 1 + 2 * x) + (fun x : ℝ => 2 * x ^ 2)) := by
        ext x; simp
      rw [hfn]
      exact h1.add h2
    have hprod := hexp.mul hpoly
    have hsub := (hasDerivAt_const u (1 : ℝ)).sub hprod
    convert hsub using 1
    ring
  have h1 : action1sCDF 1 = 1 - 5 * Real.exp (-2) := by
    unfold action1sCDF; norm_num; ring
  have hexp2 : Real.exp (-2) = Real.exp (-1) ^ 2 := by
    rw [sq, ← Real.exp_add]; norm_num
  have he_lo := Real.exp_neg_one_gt_d9
  have he_hi := Real.exp_neg_one_lt_d9
  have he_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  refine ⟨h0, hderiv, h1, ?_, ?_⟩
  · rw [h1, hexp2]; nlinarith
  · rw [h1, hexp2]; nlinarith

/-! ## 2. Gordon Spin-Curl Whirl, Sonic Horizon `Mach(a₀) = 1` & Relativistic Clock Resummation -/

/-- **Gordon Spin-Curl Velocity, Congruence Point I (`C = α`), & Bohr Sonic Horizon (`P_hydrogen_1s_v2` §3)**:
    On `L : GoldenCosseratLagrangian`:
    (1) logarithmic density slope `-n'(r) / n(r) = 2 / a_C` is independent of `r`, yielding radially
        uniform Pauli spin-curl velocity `v_φ(r, ϑ) = C c sin ϑ` with zero orbital phase current;
    (2) matching `v_eq(C) = C c` to boundary feed `α c` uniquely pins `C = α`;
    (3) at `u_r = 1` (`r = a₀`), `L.unit_budget` (`t₁ + t₂₀ = 1`) locks `D(1; α) = 1 - α²`,
        `c_T(a₀) = α L.c`, and equatorial Mach number `v_φ(a₀, π/2) / c_T(a₀) = 1`;
    (4) radially uniform `α L.c` crosses `1/r` quantized line circulation `α L.c (a₀ / r)` solely at `r = a₀`. -/
theorem gordon_spin_curl_and_bohr_sonic_horizon
    (L : GoldenCosseratLagrangian) (α C hbar m_e a_0 r ϑ : ℝ)
    (hα : 0 < α) (hhbar : 0 < hbar) (hme : 0 < m_e) (hC : 0 < C)
    (ha0 : 0 < a_0) (hr : 0 < r) :
    let c := L.c
    let a_C := hbar / (m_e * c * C)
    let logSlope := 2 / a_C
    let v_phi := (hbar / (2 * m_e)) * logSlope * Real.sin ϑ
    let c_T_a0 := c * Real.sqrt (1 - deficitProfile L 1 α)
    HasDerivAt (fun x => Real.exp (-2 * x / a_C)) (-logSlope * Real.exp (-2 * r / a_C)) r ∧
    v_phi = C * c * Real.sin ϑ ∧
    (C * c = α * c ↔ C = α) ∧
    1 - deficitProfile L 1 α = α ^ 2 ∧
    c_T_a0 = α * c ∧
    (α * c * Real.sin (Real.pi / 2)) / c_T_a0 = 1 ∧
    (α * c * (a_0 / r) = α * c ↔ r = a_0) := by
  intro c a_C logSlope v_phi c_T_a0
  have hc_pos : 0 < c := L.c_pos
  have hc0 : c ≠ 0 := ne_of_gt hc_pos
  have hhb0 : hbar ≠ 0 := ne_of_gt hhbar
  have hme0 : m_e ≠ 0 := ne_of_gt hme
  have hC0 : C ≠ 0 := ne_of_gt hC
  have hα0 : α ≠ 0 := ne_of_gt hα
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hD1 : 1 - deficitProfile L 1 α = α ^ 2 := by
    unfold deficitProfile runningT2
    simp only [one_pow, div_one]
    linarith [L.unit_budget]
  have hcT : c_T_a0 = α * c := by
    dsimp only [c_T_a0]
    rw [hD1, Real.sqrt_sq (le_of_lt hα)]
    ring
  refine ⟨?_, ?_, ?_, hD1, hcT, ?_, ?_⟩
  · dsimp only [logSlope]
    have hlin : HasDerivAt (fun x : ℝ => -2 * x / a_C) (-(2 / a_C)) r := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        ((hasDerivAt_id r).const_mul (-2 : ℝ)).div_const a_C
    simpa [mul_comm] using hlin.exp
  · dsimp only [v_phi, logSlope, a_C]
    field_simp [hhb0, hme0, hc0, hC0]
  · exact mul_right_cancel₀ hc0 |> fun h => ⟨h, fun h' => by rw [h']⟩
  · rw [hcT, Real.sin_pi_div_two, mul_one]
    exact div_self (mul_ne_zero hα0 hc0)
  · constructor
    · intro h
      have h1 : a_0 / r = 1 := mul_left_cancel₀ (mul_ne_zero hα0 hc0) (by linarith)
      exact ((div_eq_one_iff_eq hr0).mp h1).symm
    · rintro rfl
      rw [div_self (ne_of_gt ha0), mul_one]

/-- **Prescription I Spatial Mass-Squared Relativistic Clock Resummation (`P_hydrogen_1s_v2` Eq. `(7)`)**:
    Keeping `V(r)` purely in the spatial gap shift solves `ε + ε² / (2 m c²) = E_NR`
    via `ε = m c² (√(1 + 2 E_NR / (m c²)) - 1)`, reproducing the exact point-Dirac `1s_{1/2}`
    binding energy `m c² (√(1 - (Z α)²) - 1)` at `E_NR = -1/2 m c² (Z α)²`. -/
theorem spatial_gap_clock_resummation (m c2 E_NR Z α : ℝ)
    (hm : 0 < m) (hc2 : 0 < c2) (hbound : 0 ≤ 1 + 2 * E_NR / (m * c2)) :
    let ε := m * c2 * (Real.sqrt (1 + 2 * E_NR / (m * c2)) - 1)
    ε + ε ^ 2 / (2 * m * c2) = E_NR ∧
    (E_NR = -(1 / 2 : ℝ) * m * c2 * (Z * α) ^ 2 →
      1 + 2 * E_NR / (m * c2) = 1 - (Z * α) ^ 2) := by
  intro ε
  have hmc0 : m * c2 ≠ 0 := mul_ne_zero (ne_of_gt hm) (ne_of_gt hc2)
  have hsq : Real.sqrt (1 + 2 * E_NR / (m * c2)) ^ 2 = 1 + 2 * E_NR / (m * c2) :=
    Real.sq_sqrt hbound
  refine ⟨?_, ?_⟩
  · dsimp only [ε]
    have hexp : m * c2 * (Real.sqrt (1 + 2 * E_NR / (m * c2)) - 1) +
        (m * c2 * (Real.sqrt (1 + 2 * E_NR / (m * c2)) - 1)) ^ 2 / (2 * m * c2) =
        (m * c2 / 2) * (Real.sqrt (1 + 2 * E_NR / (m * c2)) ^ 2 - 1) := by
      field_simp [ne_of_gt hm, ne_of_gt hc2]
      ring
    rw [hexp, hsq]
    field_simp [ne_of_gt hm, ne_of_gt hc2]
    ring
  · intro hE; rw [hE]
    field_simp [ne_of_gt hm, ne_of_gt hc2]
    ring

/-- **Exterior 4-Part Schur Twist Transparency Kernel (`P_hydrogen_1s_v2` Eq. `(17)`)**:
    Eliminating transverse displacement `u` from `[H(k) - z M]` via `Scalar2x2Response.eliminateSecond`
    (orienting `(θ, u)` so `u` is the eliminated second coordinate) returns the exact effective
    exterior twist stiffness `S_θ(k, z) = 4 κ + A_R k² - ρ J z - 4 κ² k² / ((t + κ) k² - ρ z)`. -/
theorem exterior_schur_twist_stiffness (L : GoldenCosseratLagrangian) (t k z : ℝ)
    (hpiv : (t + L.κ) * k ^ 2 - L.ρ * z ≠ 0) :
    let piv := (t + L.κ) * k ^ 2 - L.ρ * z
    let W : Scalar2x2Response ℝ :=
      ⟨4 * L.κ + L.A_R * k ^ 2 - L.ρ * L.J * z, -2 * L.κ * k,
       -2 * L.κ * k, piv, 0, 0, 1, 0, 0⟩
    piv⁻¹ * piv = 1 ∧
    (W.eliminateSecond piv⁻¹).1 =
      4 * L.κ + L.A_R * k ^ 2 - L.ρ * L.J * z - (4 * L.κ ^ 2 * k ^ 2) / piv := by
  intro piv W
  refine ⟨inv_mul_cancel₀ hpiv, ?_⟩
  dsimp only [W, Scalar2x2Response.eliminateSecond]
  field_simp [hpiv]
  ring

/-- **Dual Optical Gap Separation & Universal Low-Energy Static Ratio
    (`P_cosserat_planck_schur_spectroscopy_v3` §2)**:
    Across the bulk carrier (`g_e, Γ_e` with `ħ ω₀ = m_e c²`) and the Schur-eliminated sub-cell core
    block (`g_cell = λ g_e, Γ_cell = λ² Γ_e` with `ħ c / L_cell ≈ 1518.16 MeV`), the low-energy
    static Schur coupling ratio `g_cell² / Γ_cell = g_e² / Γ_e` (`= A_J`) is strictly invariant
    for every scale factor `λ ≠ 0`, while the optical gaps separate whenever `λ² ≠ 1`. -/
theorem dual_optical_gap_low_energy_invariance (g_e Γ_e lam : ℝ)
    (hΓ : Γ_e ≠ 0) (hlam : lam ≠ 0) :
    let g_cell := lam * g_e
    let Γ_cell := lam ^ 2 * Γ_e
    g_cell ^ 2 / Γ_cell = g_e ^ 2 / Γ_e ∧
    (lam ^ 2 ≠ 1 → Γ_cell ≠ Γ_e) := by
  intro g_cell Γ_cell
  refine ⟨?_, ?_⟩
  · dsimp [g_cell, Γ_cell]; field_simp [hΓ, hlam]
  · intro h1 heq
    apply h1
    dsimp [Γ_cell] at heq
    exact mul_right_cancel₀ hΓ (heq.trans (one_mul Γ_e).symm)

/-! ## 3. Rank-4 Isotropy, Wigner-Eckart `4f` Hierarchy, Shell Widths & Sanner `¹⁷¹Yb⁺` Bound -/

/-- **Rank-4 Bulk Isotropy & Isolated `2ℓ < 6` / `2j < 6` Selection Rule (`P_fingerprints_v2` Theorem 1.1)**:
    `burnsideI l = 0` for all `l ∈ {1, 2, 3, 4, 5}`, certifying zero anisotropic icosahedral harmonics
    across `l = 2, 4` (rank-4 elasticity) and all isolated angular blocks with `2j < 6` (`s, p, d` and `4f_{5/2}`). -/
theorem rank4_isotropy_and_sub_rank6_null :
    burnsideI 1 = 0 ∧ burnsideI 2 = 0 ∧ burnsideI 3 = 0 ∧ burnsideI 4 = 0 ∧ burnsideI 5 = 0 ∧
    burnsideI 6 = 60 ∧
    2 * 0 < 6 ∧ 2 * 1 < 6 ∧ 2 * 2 < 6 ∧ (5 : ℕ) < 6 := by
  decide

/-- **Exact `H₆` Critical Values, Hydrogen `4f` `(j, F)` Ratios `(0, 4/7, 1/4, 9/28)`,
    Zero-Trace Signed Zeeman `d_{F, |m|}` Tables & `√φ` Shell-Width Ratio (`P_fingerprints_v2` §1–2)**. -/
theorem hydrogen_4f_hyperfine_and_zeeman_hierarchy (T_H m_H_sq : ℝ)
    (hTH : 0 < T_H) (hmH : 0 < m_H_sq) :
    let b6 : ℚ := 32 / 3003
    let span_orb : ℚ := (4 - (-3)) * b6
    let span_4f5_2 : ℚ := 0
    let span_4f7_2 : ℚ := (1 - (-3)) * b6
    let span_F3 : ℚ := (1 - (-3 / 4)) * b6
    let span_F4 : ℚ := (1 - (-5 / 4)) * b6
    -- Critical values of `P₆`, `H₆ = P₆ - 6/7`, `A = H₆ / (32/175)`, and `c₆ / c₀ = -35/96`
    ((26 / 25 : ℚ) - 6 / 7 = 32 / 175 ∧ (34 / 45 : ℚ) - 6 / 7 = -32 / 315 ∧
     (4 / 5 : ℚ) - 6 / 7 = -2 / 35 ∧ (-5 / 32 : ℚ) / (3 / 7) = -35 / 96) ∧
    -- Traceless multiplicity sums on orbital `f` (`3+4=7`), `4f_{7/2}` (`6+2=8`), `F=3` (`3+4=7`), `F=4` (`5+4=9`)
    (3 * (4 : ℚ) + 4 * (-3) = 0 ∧ 6 * (1 : ℚ) + 2 * (-3) = 0 ∧
     3 * (1 : ℚ) + 4 * (-3 / 4) = 0 ∧ 5 * (1 : ℚ) + 4 * (-5 / 4) = 0) ∧
    -- Exact span ratios `(1, 0, 4/7, 1/4, 9/28)` and `4f` radial bracket `[121/16 - 9] = -23/16`
    (span_orb = 32 / 429 ∧ span_4f5_2 / span_orb = 0 ∧
     span_4f7_2 / span_orb = 4 / 7 ∧ span_F3 / span_orb = 1 / 4 ∧
     span_F4 / span_orb = 9 / 28 ∧ ((11 / 4 : ℚ) ^ 2 - 9) * (-35 / 96) = 805 / 1536) ∧
    -- Zero-trace signed Zeeman sublevel coefficients `d_{F, |m_F|}` (`F = 3` and `F = 4`)
    ((1 / 7 : ℚ) + 2 * (-3 / 28 + 3 / 70 - 1 / 140) = 0 ∧
     (1 / 7 : ℚ) - (-3 / 28) = 1 / 4 ∧
     (1 / 7 : ℚ) + 2 * (-1 / 140 - 11 / 70 + 17 / 140 - 1 / 35) = 0 ∧
     (1 / 7 : ℚ) - (-11 / 70) = 3 / 10) ∧
    -- Clamped vs. freely relaxed two-port boundary shell widths (`b = φ⁻¹ m_H² ⇒ ξ_free = √φ ξ_H`)
    (let b := φ⁻¹ * m_H_sq
     let xi_clamp := Real.sqrt (T_H / (m_H_sq + b))
     let xi_free  := Real.sqrt (T_H / m_H_sq)
     m_H_sq + b = φ * m_H_sq ∧ xi_free = Real.sqrt φ * xi_clamp) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hsum : m_H_sq + φ⁻¹ * m_H_sq = φ * m_H_sq := by
    rw [φ_inv_eq_sub_one]; ring
  refine ⟨hsum, ?_⟩
  rw [hsum, ← Real.sqrt_mul (le_of_lt φ_pos)]
  congr 1
  have hm0 : m_H_sq ≠ 0 := ne_of_gt hmH
  have hφ0 : φ ≠ 0 := φ_ne_zero
  field_simp [hm0, hφ0]

/-- **Orientation-Free Sanner `¹⁷¹Yb⁺` E3 Harmonic-`3..6` Lower Bound (`P_fingerprints_v2` Theorem 3.1)**:
    (1) Both the isotropic Casimir weights `[1/13, 2/13, ..., 2/13]` and the fivefold-aligned weights
        `[11/25, 0, 0, 0, 0, 14/25, 0]` yield the universal `I`-invariant moments `(1, 14, 350)`,
        locking total squared harmonic norm `N = 1 / w₀(fivefold) = 25 / 11`;
    (2) For ANY nonnegative weight distribution `w : Fin 7 → ℝ` satisfying `∑ w_m = 1`,
        `∑ m² w_m = 14`, `∑ m⁴ w_m = 350` and ANY sidereal harmonic profile `g : Fin 7 → ℝ`
        satisfying the quartic minorant `g_m ≥ -(2965633 / 10^9) m² + (20429576 / 10^11) m⁴`,
        the Parseval `k = 3..6` squared RMS ratio `(1/49)(25/11) ∑ w_m g_m` strictly exceeds
        `(372928 / 10^7)²` (and under the `±0.05°` box minorant `-3/1000 m² + 2/10000 m⁴`,
        strictly exceeds `(36 / 1000)²`). -/
theorem sanner_yb171_orientation_free_moment_bound
    (w g g_box : Fin 7 → ℝ)
    (_hw_sum : Finset.univ.sum w = 1)
    (hw_m2 : Finset.univ.sum (fun m : Fin 7 => ((m.val : ℝ) ^ 2) * w m) = 14)
    (hw_m4 : Finset.univ.sum (fun m : Fin 7 => ((m.val : ℝ) ^ 4) * w m) = 350)
    (hw_nonneg : ∀ m : Fin 7, 0 ≤ w m)
    (hg_min : ∀ m : Fin 7,
      -(2965633 / 1000000000 : ℝ) * (m.val : ℝ) ^ 2 +
       (20429576 / 100000000000 : ℝ) * (m.val : ℝ) ^ 4 ≤ g m)
    (hg_box : ∀ m : Fin 7,
      -(3 / 1000 : ℝ) * (m.val : ℝ) ^ 2 + (2 / 10000 : ℝ) * (m.val : ℝ) ^ 4 ≤ g_box m) :
    let w_iso : Fin 7 → ℚ := ![1 / 13, 2 / 13, 2 / 13, 2 / 13, 2 / 13, 2 / 13, 2 / 13]
    let w_five : Fin 7 → ℚ := ![11 / 25, 0, 0, 0, 0, 14 / 25, 0]
    (Finset.univ.sum w_iso = 1 ∧
     Finset.univ.sum (fun m : Fin 7 => ((m.val : ℚ) ^ 2) * w_iso m) = 14 ∧
     Finset.univ.sum (fun m : Fin 7 => ((m.val : ℚ) ^ 4) * w_iso m) = 350) ∧
    (Finset.univ.sum w_five = 1 ∧
     Finset.univ.sum (fun m : Fin 7 => ((m.val : ℚ) ^ 2) * w_five m) = 14 ∧
     Finset.univ.sum (fun m : Fin 7 => ((m.val : ℚ) ^ 4) * w_five m) = 350 ∧
     (1 : ℚ) / (w_five 0) = 25 / 11) ∧
    ((372928 / 10000000 : ℝ) ^ 2 <
      (1 / 49 : ℝ) * (25 / 11) * Finset.univ.sum (fun m : Fin 7 => w m * g m)) ∧
    ((36 / 1000 : ℝ) ^ 2 <
      (1 / 49 : ℝ) * (25 / 11) * Finset.univ.sum (fun m : Fin 7 => w m * g_box m)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_succ]; norm_num
  · simp [Fin.sum_univ_succ]; norm_num
  · have hsum_ge :
        -(2965633 / 1000000000 : ℝ) * 14 + (20429576 / 100000000000 : ℝ) * 350 ≤
          Finset.univ.sum (fun m : Fin 7 => w m * g m) := by
      have hterm : ∀ m ∈ (Finset.univ : Finset (Fin 7)),
          w m * (-(2965633 / 1000000000 : ℝ) * (m.val : ℝ) ^ 2 +
                  (20429576 / 100000000000 : ℝ) * (m.val : ℝ) ^ 4) ≤ w m * g m :=
        fun m _ => mul_le_mul_of_nonneg_left (hg_min m) (hw_nonneg m)
      have hle := Finset.sum_le_sum hterm
      have hlin : Finset.univ.sum (fun m : Fin 7 =>
          w m * (-(2965633 / 1000000000 : ℝ) * (m.val : ℝ) ^ 2 +
                  (20429576 / 100000000000 : ℝ) * (m.val : ℝ) ^ 4)) =
          -(2965633 / 1000000000 : ℝ) *
            Finset.univ.sum (fun m : Fin 7 => ((m.val : ℝ) ^ 2) * w m) +
           (20429576 / 100000000000 : ℝ) *
            Finset.univ.sum (fun m : Fin 7 => ((m.val : ℝ) ^ 4) * w m) := by
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; ring
      rw [hlin, hw_m2, hw_m4] at hle
      exact hle
    linarith
  · have hsum_ge :
        -(3 / 1000 : ℝ) * 14 + (2 / 10000 : ℝ) * 350 ≤
          Finset.univ.sum (fun m : Fin 7 => w m * g_box m) := by
      have hterm : ∀ m ∈ (Finset.univ : Finset (Fin 7)),
          w m * (-(3 / 1000 : ℝ) * (m.val : ℝ) ^ 2 + (2 / 10000 : ℝ) * (m.val : ℝ) ^ 4) ≤
            w m * g_box m :=
        fun m _ => mul_le_mul_of_nonneg_left (hg_box m) (hw_nonneg m)
      have hle := Finset.sum_le_sum hterm
      have hlin : Finset.univ.sum (fun m : Fin 7 =>
          w m * (-(3 / 1000 : ℝ) * (m.val : ℝ) ^ 2 + (2 / 10000 : ℝ) * (m.val : ℝ) ^ 4)) =
          -(3 / 1000 : ℝ) *
            Finset.univ.sum (fun m : Fin 7 => ((m.val : ℝ) ^ 2) * w m) +
           (2 / 10000 : ℝ) *
            Finset.univ.sum (fun m : Fin 7 => ((m.val : ℝ) ^ 4) * w m) := by
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; ring
      rw [hlin, hw_m2, hw_m4] at hle
      exact hle
    linarith

/-! ## 4. Phased-Array Clock Relabeling Null & Tomography Sector Decomposition (`P_aiming_problem_v2`) -/

/-- **Phased-Array Clock-Synchronization Relabeling Invariance (`P_aiming_problem_v2` Eq. `(8)–(10)`)**:
    Under any clock-convention relabeling `(t_i, T_{ia}) ↦ (t_i + σ_i, T_{ia} + σ_a - σ_i)`,
    narrowband receiver power `|∑_i w_i exp(i ω (t_i + T_{ia} + u_i))|²` is identically invariant. -/
theorem phased_array_clock_relabeling_invariance {ι : Type*} (S : Finset ι)
    (w_re w_im t T u σ : ι → ℝ) (ω σ_a : ℝ) :
    let ampRe (t' T' : ι → ℝ) := S.sum (fun i =>
      w_re i * Real.cos (ω * (t' i + T' i + u i)) - w_im i * Real.sin (ω * (t' i + T' i + u i)))
    let ampIm (t' T' : ι → ℝ) := S.sum (fun i =>
      w_re i * Real.sin (ω * (t' i + T' i + u i)) + w_im i * Real.cos (ω * (t' i + T' i + u i)))
    let t_new := fun i => t i + σ i
    let T_new := fun i => T i + σ_a - σ i
    ampRe t_new T_new ^ 2 + ampIm t_new T_new ^ 2 = ampRe t T ^ 2 + ampIm t T ^ 2 := by
  intro ampRe ampIm t_new T_new
  have harg : ∀ i, ω * (t_new i + T_new i + u i) = ω * (t i + T i + u i) + ω * σ_a := by
    intro i; dsimp [t_new, T_new]; ring
  have hRe : ampRe t_new T_new =
      Real.cos (ω * σ_a) * ampRe t T - Real.sin (ω * σ_a) * ampIm t T := by
    dsimp [ampRe, ampIm]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [harg i, Real.cos_add, Real.sin_add]
    ring
  have hIm : ampIm t_new T_new =
      Real.sin (ω * σ_a) * ampRe t T + Real.cos (ω * σ_a) * ampIm t T := by
    dsimp [ampRe, ampIm]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [harg i, Real.cos_add, Real.sin_add]
    ring
  rw [hRe, hIm]
  have hsc := Real.sin_sq_add_cos_sq (ω * σ_a)
  nlinarith [hsc]

/-- Explicit `3×3` matrix trace `A₀₀ + A₁₁ + A₂₂`. -/
def matTrace3 (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  A 0 0 + A 1 1 + A 2 2

/-- **Three-Sector Spatial Acceleration-Gradient Decomposition & Two-Material Rank-5 Parity Matrix
    (`P_aiming_problem_v2` Eq. `(5)` & §3)**:
    (1) Every `3×3` acceleration gradient `M` splits uniquely into isotropic `(1/3)(tr M) I₃`,
        symmetric traceless tide `S`, and antisymmetric curl `W`, with Frobenius orthogonality `tr(Sᵀ W) = 0`;
    (2) Four `(±B₀, ±Ω)` sign reversals across two materials of distinct `χ₁ ≠ χ₂` form an invertible
        `5×5` design matrix (`P5 * P5inv = I₅`, `P5.det ≠ 0`), isolating universal odd-odd response cleanly. -/
theorem acceleration_gradient_sectors_and_rank5_parity (M : Matrix (Fin 3) (Fin 3) ℝ)
    (χ1 χ2 : ℝ) (hχ : χ1 ≠ χ2) :
    let div_a := matTrace3 M
    let S := (1 / 2 : ℝ) • (M + M.transpose) - ((1 / 3 : ℝ) * div_a) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let W := (1 / 2 : ℝ) • (M - M.transpose)
    let P5 : Matrix (Fin 5) (Fin 5) ℝ :=
      !![1,  1,  1,  1,  χ1;
         1,  1, -1, -1, -χ1;
         1, -1,  1, -1, -χ1;
         1, -1, -1,  1,  χ1;
         1,  1,  1,  1,  χ2]
    let dχ := χ2 - χ1
    let P5inv : Matrix (Fin 5) (Fin 5) ℝ :=
      !![1 / 4, 1 / 4, 1 / 4, 1 / 4, 0;
         1 / 4, 1 / 4, -1 / 4, -1 / 4, 0;
         1 / 4, -1 / 4, 1 / 4, -1 / 4, 0;
         (3 * χ1 + χ2) / (4 * dχ), -1 / 4, -1 / 4, 1 / 4, -χ1 / dχ;
         -1 / dχ, 0, 0, 0, 1 / dχ]
    M = ((1 / 3 : ℝ) * div_a) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + S + W ∧
    S.transpose = S ∧
    matTrace3 S = 0 ∧
    W.transpose = -W ∧
    matTrace3 (S.transpose * W) = 0 ∧
    P5 * P5inv = 1 ∧
    P5.det ≠ 0 := by
  intro div_a S W P5 dχ P5inv
  have hdχ : dχ ≠ 0 := sub_ne_zero.mpr hχ.symm
  have hmul : P5 * P5inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P5, P5inv, Matrix.mul_apply, Fin.sum_univ_succ] <;>
      field_simp [hdχ] <;>
      ring
  have hdet_ne : P5.det ≠ 0 := by
    intro h0
    have hd := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
    exact zero_ne_one hd
  refine ⟨?_, ?_, ?_, ?_, ?_, hmul, hdet_ne⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, W, div_a, matTrace3] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, div_a, matTrace3] <;> ring
  · simp [S, div_a, matTrace3]; ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [W] <;> ring
  · simp [S, W, div_a, matTrace3, Matrix.mul_apply, Fin.sum_univ_three]; ring

end

end NeoclassicalInterlock

end
