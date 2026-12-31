module

/-
  NeoclassicalInterlock/M09_RelativityAndFresnel.lean

  Constructive Cosserat Relativity, Single-Elimination Split-Complex Schur Contraction,
  Fizeau-Lorentz-Zeeman Carried-Compliance Drag, Complete Ideal-Fluid Bubbly-Liquid Compliance Custody,
  Open-Gas CMB Operators (`Branch F` vs. `D_C`), Simultaneity Isolation, and Phased-Array Minkowski Closure
  (`Mechanical_Constancy_v2`, `Fresnel_Mechanics_v2`, `Simultaneity_Exception_v2`,
   `Phased_Array_Simultaneity_v2`, `Michelson_Morley_Gas_Remainder_v2`, `P_bridge_v2`, `P_roadmap_engineering_v2`)
  consuming `GoldenCosseratLagrangian` and `M04_WholeResponseSchur`:
  - Moving-resonator round-trip phase-closure uniqueness: preserving angle-independent round-trip phase
    `Φ(θ) = 2 k r(θ) √(1 - β² sin² θ) / (1 - β²) = Φ_*` uniquely locks `r(θ) = a_⊥ √(1 - β²) / √(1 - β² sin² θ)`
    (`a_∥ / a_⊥ = 1 / γ` and `T = γ T₀` at `a_⊥ = R₀`).
  - Lorentz contraction as ONE `Scalar2x2Response` Schur elimination in `splitComplexInst` (`j² = +1`)
    on `(R γ, R γ β)` returning `E = R / γ` (harmonic mean of `R γ (1 ± β)` = `4/5` at `β = 3/5`, whereas
    a second elimination gives `R / γ² = 16/25 ≠ R / γ`, breaking closure).
  - Full-spectrum moving-boundary spatial-phase pencil (`2 i γ ω v F_X` convective term cancelled by
    `exp(i γ ω v X / c²)`, manufacturing de Broglie `k = γ β ω₀ / c`, `ω/k = c²/v`, vs Galilean `k = 0`).
  - Two exact golden boosts (`β₁ = 1/√5, γ₁² = 5/4` vs `β₂ = φ⁻¹, γ₂² = φ`, relative speed `φ⁻³ = 2 φ - 3`).
  - Bound-arm shared-closure vacuum Michelson-Morley null (`0`), three-form Fizeau-Lorentz-Zeeman
    carried-compliance drag `1 - 1/n² + (ω/n) n' = n_g / n - 1/n²`, cold-plasma zero-drag control,
    reduced `4 × 4` unit-wavenumber variable-volume bubbly-liquid determinant and `f_drag` dilute-limit proof
    (`ideal_fluid_bubble_full_compliance_share`, taking the manuscript's `(A1)–(A5)` elimination to `M(V, U)` as background), and exact `O(b²)` boost of `D_C` (`0` rotating beat,
    common-mode shift) vs. `D_F` (`Branch F`: `8953/1000..8954/1000` km/s air, `3094/1000..3095/1000` km/s He,
    and 1887 Cleveland `0.0341..0.0342` fringe shift).
  - Pure simultaneity isolation (`t - τ = -v x / c²`, `γ²` remote baseline split, `1/(1 + β)` one-way transit,
    Bell-string `(1 + β)/(1 - β)` asymmetry) and phased-array causal steering fork / four-way `α_w = w / c²`
    Minkowski-package closure identity.
-/

public import NeoclassicalInterlock.M05_P4_UniversalLagrangian
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

namespace NeoclassicalInterlock

open Matrix

noncomputable section

/-! ## 1. Round-Trip Phase Closure Uniqueness & Single-Elimination Split-Complex Schur Contraction -/

/-- **Moving-Resonator Round-Trip Phase-Closure Uniqueness (`Mechanical_Constancy_v2` §2)**:
    For `0 ≤ β² < 1` (`γ = 1 / √(1 - β²)`), requiring the directional two-way ray phase
    `2 k r(θ) √(1 - β² sin² θ) / (1 - β²)` to equal a constant `Φ_*` independent of angle `θ`
    uniquely determines the oblate profile `r(θ) = a_⊥ √(1 - β²) / √(1 - β² sin² θ)` with
    longitudinal-to-transverse aspect ratio `r(0) / r(π/2) = √(1 - β²) = 1 / γ`. -/
theorem round_trip_phase_closure_uniqueness (k β a_perp θ : ℝ)
    (hk : k ≠ 0) (hβ : β ^ 2 < 1) :
    let γ := 1 / Real.sqrt (1 - β ^ 2)
    let Φ_star := 2 * k * a_perp / Real.sqrt (1 - β ^ 2)
    let denom := fun α : ℝ => Real.sqrt (1 - β ^ 2 * Real.sin α ^ 2)
    let r_profile := fun α : ℝ => a_perp * Real.sqrt (1 - β ^ 2) / denom α
    0 < denom θ ∧
    (∀ r_θ : ℝ, 2 * k * r_θ * denom θ / (1 - β ^ 2) = Φ_star ↔ r_θ = r_profile θ) ∧
    (a_perp ≠ 0 → r_profile 0 / r_profile (Real.pi / 2) = 1 / γ) := by
  intro γ Φ_star denom r_profile
  have h1mβ2 : 0 < 1 - β ^ 2 := by linarith
  have hsin_le : β ^ 2 * Real.sin θ ^ 2 ≤ β ^ 2 := by
    have hs1 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
    nlinarith [sq_nonneg β, hs1]
  have hden_pos : 0 < denom θ := Real.sqrt_pos.mpr (by linarith)
  have hden_ne : denom θ ≠ 0 := ne_of_gt hden_pos
  have hsqrt_pos : 0 < Real.sqrt (1 - β ^ 2) := Real.sqrt_pos.mpr h1mβ2
  have hsqrt_ne : Real.sqrt (1 - β ^ 2) ≠ 0 := ne_of_gt hsqrt_pos
  have h1m_ne : 1 - β ^ 2 ≠ 0 := ne_of_gt h1mβ2
  have hsq : Real.sqrt (1 - β ^ 2) ^ 2 = 1 - β ^ 2 := Real.sq_sqrt (le_of_lt h1mβ2)
  refine ⟨hden_pos, ?_, ?_⟩
  · intro r_θ
    dsimp only [Φ_star, r_profile]
    constructor
    · intro h
      rw [div_eq_div_iff h1m_ne hsqrt_ne] at h
      have hfac : (2 * k * Real.sqrt (1 - β ^ 2)) *
          (r_θ * denom θ - a_perp * Real.sqrt (1 - β ^ 2)) = 0 := by
        linear_combination h - 2 * k * a_perp * hsq
      have hpre_ne : 2 * k * Real.sqrt (1 - β ^ 2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hk) hsqrt_ne
      have h2 : r_θ * denom θ = a_perp * Real.sqrt (1 - β ^ 2) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hpre_ne)
      exact (eq_div_iff hden_ne).mpr h2
    · rintro rfl
      rw [div_eq_div_iff h1m_ne hsqrt_ne]
      have hcancel : 2 * k * (a_perp * Real.sqrt (1 - β ^ 2) / denom θ) * denom θ *
          Real.sqrt (1 - β ^ 2) = 2 * k * a_perp * Real.sqrt (1 - β ^ 2) ^ 2 := by
        field_simp [hden_ne]
      rw [hcancel, hsq]
  · intro ha
    dsimp only [r_profile, denom, γ]
    rw [Real.sin_zero, Real.sin_pi_div_two]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
      Real.sqrt_one, div_one, one_pow, mul_one]
    field_simp [ha, hsqrt_ne]

/-- **Lorentz Contraction as ONE Split-Complex `Scalar2x2Response` Schur Elimination (`Mechanical_Constancy_v2` §2)**:
    In the hyperbolic split-complex carrier `splitComplexInst ℝ` (`j² = +1`), left multiplication by
    `(R γ, R γ β)` (`γ² (1 - β²) = 1`) has `2×2` matrix `[[R γ, R γ β], [R γ β, R γ]]` of norm `R²`.
    Performing **one** `Scalar2x2Response.eliminateSecond` elimination yields `E = R / γ`, equal to the
    harmonic mean of the forward/backward Doppler arms `R γ (1 ± β)` (`4/5` at `β = 3/5`), whereas a
    second elimination yields `R / γ² = 16/25 ≠ R / γ` for `β ≠ 0`, breaking phase closure! -/
theorem split_complex_single_schur_lorentz_contraction (R β γ : ℝ)
    (hR : R ≠ 0) (hγ : γ ≠ 0) (hrel : γ ^ 2 * (1 - β ^ 2) = 1) :
    let cavPair : QuadElem ℝ (splitComplexInst ℝ) := ⟨R * γ, R * γ * β⟩
    let W : Scalar2x2Response ℝ := ⟨R * γ, R * γ * β, R * γ * β, R * γ, 1, 0, 1, 0, 0⟩
    let dPlus  := R * γ * (1 + β)
    let dMinus := R * γ * (1 - β)
    QuadElem.mulMatrix cavPair = !![R * γ, R * γ * β; R * γ * β, R * γ] ∧
    QuadElem.norm cavPair = R ^ 2 ∧
    (W.eliminateSecond (R * γ)⁻¹).1 = R / γ ∧
    2 / ((1 / dPlus) + (1 / dMinus)) = R / γ ∧
    (β ≠ 0 → (R / γ) / γ ≠ R / γ) ∧
    (let W35 : Scalar2x2Response ℚ := ⟨5 / 4, 3 / 4, 3 / 4, 5 / 4, 1, 0, 1, 0, 0⟩
     (W35.eliminateSecond (4 / 5)).1 = 4 / 5 ∧ (4 / 5 : ℚ) * (4 / 5) = 16 / 25 ∧ (4 / 5 : ℚ) ≠ 16 / 25) := by
  intro cavPair W dPlus dMinus
  have h1mβ2 : 1 - β ^ 2 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hrel; exact zero_ne_one hrel
  have h1p : 1 + β ≠ 0 := fun h0 => h1mβ2 (by linear_combination (1 - β) * h0)
  have h1m : 1 - β ≠ 0 := fun h0 => h1mβ2 (by linear_combination (1 + β) * h0)
  have hRγ : R * γ ≠ 0 := mul_ne_zero hR hγ
  refine ⟨?_, ?_, ?_, ?_, ?_, by norm_num [Scalar2x2Response.eliminateSecond]⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [cavPair, QuadElem.mulMatrix]
  · dsimp [cavPair, QuadElem.norm, splitComplexInst]
    linear_combination R ^ 2 * hrel
  · dsimp [W, Scalar2x2Response.eliminateSecond]
    field_simp [hR, hγ]
    linear_combination hrel
  · dsimp [dPlus, dMinus]
    field_simp [hR, hγ, h1p, h1m]
    linear_combination 2 * hrel
  · intro hβ0 heq
    have hγ1 : γ = 1 := by
      field_simp [hR, hγ] at heq
      linarith
    rw [hγ1, one_pow, one_mul] at hrel
    exact hβ0 (sq_eq_zero_iff.mp (by linarith))

/-! ## 2. Moving-Boundary Convective Pencil, De Broglie Matter Waves & Two Golden Boosts -/

/-- **Moving-Boundary Spatial-Phase Pencil & De Broglie Matter-Wave Manufacture
    (`Mechanical_Constancy_v2` §4 Theorem 4.1, `P_bridge_v2` Eq. `(1)`)**:
    In `X = γ(x - v t)` (`γ²(1 - (v/c)²) = 1`), dressing the translating carrier with the
    clock-skew spatial phase `α_skew = γ ω v / c²` cancels the convective first-derivative
    coefficient `2 γ v ω - 2 c² α_skew` identically to `0` and reduces the interior operator
    squared frequency `effFreqSq = ω² + 2 γ ω v α_skew - c² α_skew²` to `(γ ω)²`. Positive
    rest-mode matching `(γ ω)² = ω₀²` yields time-dilated `ω = ω₀ / γ = ω_lab - v k_dB`,
    while transforming `ω₀ τ_Lor` into `(x, t)` produces `ω_lab = γ ω₀` and `k_dB = γ (v/c) ω₀ / c`. -/
theorem moving_boundary_pencil_and_de_broglie_manufacture
    (c v γ ω ω0 t x : ℝ) (hc : c ≠ 0) (hv : v ≠ 0) (hω0 : ω0 ≠ 0)
    (hγ : γ ^ 2 * (1 - (v / c) ^ 2) = 1) :
    let α_skew := γ * ω * v / c ^ 2
    let convectiveCoeff := 2 * γ * v * ω - 2 * c ^ 2 * α_skew
    let effFreqSq := ω ^ 2 + 2 * γ * ω * v * α_skew - c ^ 2 * α_skew ^ 2
    let τ_Lor := γ * (t - v * x / c ^ 2)
    let ω_lab := γ * ω0
    let k_dB  := γ * (v / c) * ω0 / c
    convectiveCoeff = 0 ∧
    effFreqSq = (γ * ω) ^ 2 ∧
    (effFreqSq = ω0 ^ 2 → 0 < γ * ω → 0 < ω0 → ω = ω0 / γ) ∧
    ω0 * τ_Lor = ω_lab * t - k_dB * x ∧
    (ω_lab / k_dB) * v = c ^ 2 ∧
    ω_lab ^ 2 - c ^ 2 * k_dB ^ 2 = ω0 ^ 2 ∧
    ω_lab - v * k_dB = ω0 / γ := by
  intro α_skew convectiveCoeff effFreqSq τ_Lor ω_lab k_dB
  have hn : γ ≠ 0 := by
    intro hz
    simp [hz] at hγ
  have he : effFreqSq = (γ * ω) ^ 2 := by
    calc
      effFreqSq = ω ^ 2 + γ ^ 2 * ω ^ 2 * (v / c) ^ 2 := by
        dsimp [effFreqSq, α_skew]
        field_simp [hc]
        ring
      _ = (γ * ω) ^ 2 := by linear_combination -ω ^ 2 * hγ
  refine ⟨?_, he, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [convectiveCoeff, α_skew]
    field_simp [hc]
    ring
  · intro hm hp h0
    rw [he, sq_eq_sq_iff_eq_or_eq_neg] at hm
    rw [eq_div_iff hn, mul_comm]
    exact hm.resolve_right (by linarith)
  · dsimp [τ_Lor, ω_lab, k_dB]
    field_simp [hc]
  · dsimp [ω_lab, k_dB]
    field_simp [hc, hv, hω0, hn]
  · dsimp [ω_lab, k_dB]
    have hx : (γ * ω0) ^ 2 - c ^ 2 * (γ * (v / c) * ω0 / c) ^ 2 =
        ω0 ^ 2 * (γ ^ 2 * (1 - (v / c) ^ 2)) := by field_simp [hc]
    rw [hx, hγ, mul_one]
  · rw [eq_div_iff hn]
    dsimp [ω_lab, k_dB]
    linear_combination ω0 * hγ

/-- **Two Exact Golden Boosts (`P_bridge_v2` §2.2)**:
    (1) Golden-rapidity cavity boost: Doppler factor `k_D = φ ⇒ β₁ = 1/√5`, `γ₁² = 5/4`, `γ₁ β₁ = 1/2`;
    (2) Golden-contraction boost: `β₂ = φ⁻¹ ⇒ γ₂² = φ`, `k_D² = (1 + φ⁻¹)/(1 - φ⁻¹) = φ³`;
    (3) Relativistic relative speed `(β₂ - β₁) / (1 - β₁ β₂)` equals `φ⁻³ = 2 φ - 3`. -/
theorem two_golden_boosts_and_relative_speed :
    let β1 := 1 / Real.sqrt 5
    let β2 := φ⁻¹
    -- Boost 1 (`β₁ = 1 / √5`):
    (1 / (1 - β1 ^ 2) = (5 / 4 : ℝ) ∧
     (1 + β1) / (1 - β1) = φ ^ 2 ∧
     (5 / 4 : ℝ) * β1 ^ 2 = (1 / 2 : ℝ) ^ 2) ∧
    -- Boost 2 (`β₂ = φ⁻¹`):
    (1 / (1 - β2 ^ 2) = φ ∧
     (1 + β2) / (1 - β2) = φ ^ 3) ∧
    -- Relative velocity `β_rel = φ⁻³ = 2 φ - 3`:
    ((β2 - β1) / (1 - β1 * β2) = φ⁻¹ ^ 3 ∧
     φ⁻¹ ^ 3 = 2 * φ - 3) := by
  intro β1 β2
  have hs5 : Real.sqrt 5 ^ 2 = 5 := sqrt5_sq
  have hs5_ne : Real.sqrt 5 ≠ 0 := ne_of_gt sqrt5_pos
  have hφ_ne : φ ≠ 0 := φ_ne_zero
  have hφ2 := φ_sq
  have hφinv := φ_inv_eq_sub_one
  have h2φ : 2 * φ - 1 = Real.sqrt 5 := by unfold φ; ring
  have h1mβ1 : 1 - β1 ≠ 0 := by
    dsimp [β1]
    intro h
    have : Real.sqrt 5 = 1 := by field_simp [hs5_ne] at h; linarith
    nlinarith [hs5, this]
  have h1mβ2 : 1 - β2 ≠ 0 := by
    dsimp [β2]; rw [hφinv]
    intro h
    have : φ = 2 := by linarith
    nlinarith [hφ2, this]
  have h1mβ12 : 1 - β1 * β2 ≠ 0 := by
    dsimp [β1, β2]; rw [hφinv]
    intro h
    have h1 : Real.sqrt 5 - (φ - 1) = 0 := by field_simp [hs5_ne] at h; linarith
    nlinarith [h2φ, h1, hs5]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · dsimp [β1]; rw [one_div_pow, hs5]; norm_num
  · rw [div_eq_iff h1mβ1]
    have h1p : 1 + β1 = (Real.sqrt 5 + 1) / Real.sqrt 5 := by dsimp [β1]; field_simp [hs5_ne]
    have h1m : 1 - β1 = (Real.sqrt 5 - 1) / Real.sqrt 5 := by dsimp [β1]; field_simp [hs5_ne]
    rw [h1p, h1m]; field_simp [hs5_ne]
    rw [← h2φ]; linear_combination -2 * φ * hφ2
  · dsimp [β1]; rw [one_div_pow, hs5]; norm_num
  · dsimp [β2]; rw [hφinv]
    have hden : 1 - (φ - 1) ^ 2 = φ - 1 := by linear_combination -hφ2
    have hden_ne : φ - 1 ≠ 0 := by linarith [φ_gt_one]
    rw [hden, div_eq_iff hden_ne]
    linear_combination -hφ2
  · rw [div_eq_iff h1mβ2]
    have h1p : 1 + β2 = φ := by dsimp [β2]; rw [hφinv]; ring
    have h1m : 1 - β2 = 2 - φ := by dsimp [β2]; rw [hφinv]; ring
    rw [h1p, h1m]
    linear_combination (φ ^ 2 - φ) * hφ2
  · have hcube : φ⁻¹ ^ 3 = 2 * φ - 3 := by
      rw [hφinv]; linear_combination (φ - 2) * hφ2
    have hnum : β2 - β1 = ((φ - 1) * Real.sqrt 5 - 1) / Real.sqrt 5 := by
      dsimp [β1, β2]; rw [hφinv]; field_simp [hs5_ne]
    have hden : 1 - β1 * β2 = (Real.sqrt 5 - (φ - 1)) / Real.sqrt 5 := by
      dsimp [β1, β2]; rw [hφinv]; field_simp [hs5_ne]
    rw [hcube, div_eq_iff h1mβ12, hnum, hden]
    field_simp [hs5_ne]
    rw [← h2φ]; ring
  · rw [hφinv]; linear_combination (φ - 2) * hφ2

/-! ## 3. Fizeau-Lorentz-Zeeman Drag, Cold-Plasma Control & Open-Gas CMB Branches `F / H / D_C` -/

/-- **Three-Form Fizeau-Lorentz-Zeeman Drag, Cold-Plasma Zero-Drag Control & Bubble-Slip Resonance Invariance
    (`Fresnel_Mechanics_v2` Eq. `(5)–(8)` & Appendix A)**:
    (1) With `C_vac = 1`, `C_soft = χ = n² - 1`, `C_tot = n²`, `χ' = 2 n dn_dω`, and `n_g = n + ω dn_dω`,
        `C_soft / C_tot + (ω / 2) C_soft' / C_tot = 1 - 1 / n² + (ω / n) dn_dω = n_g / n - 1 / n²`;
    (2) For a collisionless cold plasma (`n² = 1 - ω_p² / ω²`, `χ' = 2 ω_p² / ω³`), total drag vanishes identically (`= 0`);
    (3) Across the entire two-parameter `(q, μ_imp)` two-fluid drifting-bubble closure family (`M₀, N₀ ≠ 0`),
        `M₀` and `N₀` cancel out of the dispersive derivative, preserving `f_res = (ω / 2) C_g' / C` invariantly,
        while at `C_g' = 0` no-slip `(1, 0)` gives `α_void / 2` and sphere slip `(3, 1/2)` gives
        `α_void (11 - 2 α_void) / (4 (1 + 2 α_void))` (via `(a + b)² (3 a + b) = 1 + 2 a` on `a + b = 1`). -/
theorem fresnel_carried_compliance_and_bubble_separation
    (n dn_dω ω ωp2 C Cg_prime M0 N0 α_void : ℝ)
    (hn : n ≠ 0) (hω : ω ≠ 0) (hC : C ≠ 0) (hM0 : M0 ≠ 0) (hN0 : N0 ≠ 0) :
    let χ := n ^ 2 - 1
    let χ_prime := 2 * n * dn_dω
    let n_g := n + ω * dn_dω
    -- (1) Optical three-form equivalence:
    (χ / n ^ 2 + (ω / 2) * (χ_prime / n ^ 2) = 1 - 1 / n ^ 2 + (ω / n) * dn_dω ∧
     1 - 1 / n ^ 2 + (ω / n) * dn_dω = n_g / n - 1 / n ^ 2) ∧
    -- (2) Cold-plasma zero-drag safeguard (`n² = 1 - ω_p² / ω²`):
    (1 - ωp2 / ω ^ 2 ≠ 0 →
      (-(ωp2 / ω ^ 2)) / (1 - ωp2 / ω ^ 2) +
        (ω / 2) * ((2 * ωp2 / ω ^ 3) / (1 - ωp2 / ω ^ 2)) = 0) ∧
    -- (3) `(q, μ_imp)` cancellation in `f_res` + added-mass cubic identity:
    (((M0 * N0) * (ω * Cg_prime)) / (2 * (M0 * N0) * C) = (ω / 2) * (Cg_prime / C) ∧
     (let b_liq := 1 - α_void
      3 * α_void ^ 3 + 7 * α_void ^ 2 * b_liq + 5 * α_void * b_liq ^ 2 + b_liq ^ 3 = 1 + 2 * α_void)) := by
  intro χ χ_prime n_g
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · dsimp [χ, χ_prime]; field_simp [hn]
  · dsimp [n_g]; field_simp [hn]; ring
  · intro hnp
    field_simp [hω, hnp]; ring
  · field_simp [hC, hM0, hN0]
  · ring

/-- **Bound-Arm Vacuum MMX Null, Exact `O(b²)` Co-Moving Isotropy of `D_C`, & Staked CMB Open-Gas Wind
    (`Fresnel_Mechanics_v2` Theorem 6.1, `P_bridge_v2` §4.2)**:
    (1) Under Lorentz boost `ω = γ(ω' + b k_x')`, `k_x = γ(k_x' + b ω')`, `k_⊥ = k_⊥'` (`γ²(1 - b²) = 1`),
        the 3D vector carried-compliance operator `D_C = k_x² + k_⊥² - ω² - χ (ω - b k_x)²` collapses
        EXACTLY to `k_x'² + k_⊥'² - (1 + χ(1 - b²)) ω'²` (zero directional arm beat! At vacuum `χ = 0`,
        exact vacuum MMX null `= 0`), while `D_F = k_x² + k_⊥² - (1 + χ)(ω - (χ/(1+χ)) b k_x)²` differs from
        `D_C` by the exact longitudinal stiffness term `+(χ / (1 + χ)) b² k_x²`;
    (2) At staked CMB dipole speed `v_CMB = 36982 / 100` km/s (`369.82 km/s`), `Branch F` (`v √(n² - 1)`)
        and the 1887 Cleveland July air fringe shift (`L = 11 m, λ₀ = 589 nm, v_July = 374.5 km/s`)
        satisfy certified rational brackets:
        - STP Air (`n = 1000293 / 10^6`): `Branch F ∈ (8953/1000, 8954/1000)` km/s;
        - 1887 Cleveland July Air Fringe (`Michelson_Morley_Gas_Remainder_v2`): `ΔN_F ∈ (341/10000, 342/10000)`;
        - Helium (`n = 1000035 / 10^6`): `Branch F ∈ (3094/1000, 3095/1000)` km/s. -/
theorem second_order_gas_operators_and_cmb_wind_bounds
    (ω' kx' kperp b γ χ : ℝ) (hγ : γ ^ 2 * (1 - b ^ 2) = 1) (hn2 : 1 + χ ≠ 0) :
    let ω  := γ * (ω' + b * kx')
    let kx := γ * (kx' + b * ω')
    let DC := kx ^ 2 + kperp ^ 2 - ω ^ 2 - χ * (ω - b * kx) ^ 2
    let f  := χ / (1 + χ)
    let DF := kx ^ 2 + kperp ^ 2 - (1 + χ) * (ω - f * b * kx) ^ 2
    -- Exact co-moving isotropy of `D_C` and `D_F - D_C` directional split:
    ω - b * kx = ω' / γ ∧
    DC = kx' ^ 2 + kperp ^ 2 - (1 + χ * (1 - b ^ 2)) * ω' ^ 2 ∧
    (χ = 0 → DC = kx' ^ 2 + kperp ^ 2 - ω' ^ 2) ∧
    DF - DC = (χ / (1 + χ)) * b ^ 2 * kx ^ 2 ∧
    -- Staked CMB open-gas wind & 1887 Cleveland fringe rational bounds:
    (let v_CMB  : ℝ := 36982 / 100
     let v_July : ℝ := 3745 / 10
     let c_kms  : ℝ := 299792458 / 1000
     let n_air  : ℝ := 1000293 / 1000000
     let n_He   : ℝ := 1000035 / 1000000
     let dN_1887 : ℝ := 2 * 11 * (n_air ^ 2 - 1) / (n_air * (589 / 1000000000)) * (v_July / c_kms) ^ 2
     (8953 / 1000 : ℝ) < v_CMB * Real.sqrt (n_air ^ 2 - 1) ∧
     v_CMB * Real.sqrt (n_air ^ 2 - 1) < (8954 / 1000 : ℝ) ∧
     (341 / 10000 : ℝ) < dN_1887 ∧
     dN_1887 < (342 / 10000 : ℝ) ∧
     (3094 / 1000 : ℝ) < v_CMB * Real.sqrt (n_He ^ 2 - 1) ∧
     v_CMB * Real.sqrt (n_He ^ 2 - 1) < (3095 / 1000 : ℝ)) := by
  intro ω kx DC f DF
  have hγ_ne : γ ≠ 0 := fun h0 => by rw [h0, zero_pow (by decide), zero_mul] at hγ; exact zero_ne_one hγ
  have hdop : ω - b * kx = ω' / γ := by
    dsimp [ω, kx]
    field_simp [hγ_ne]
    linear_combination ω' * hγ
  refine ⟨hdop, ?_, ?_, ?_, ?_⟩
  · dsimp [DC]
    rw [hdop]
    have hinv : kx ^ 2 - ω ^ 2 = kx' ^ 2 - ω' ^ 2 := by
      dsimp [ω, kx]
      linear_combination (kx' ^ 2 - ω' ^ 2) * hγ
    have hγ2_inv : (ω' / γ) ^ 2 = ω' ^ 2 * (1 - b ^ 2) := by
      field_simp [hγ_ne]
      linear_combination -ω' ^ 2 * hγ
    rw [hγ2_inv]; linarith [hinv]
  · intro hχ0
    dsimp [DC]
    rw [hχ0]
    have hinv : kx ^ 2 - ω ^ 2 = kx' ^ 2 - ω' ^ 2 := by
      dsimp [ω, kx]; linear_combination (kx' ^ 2 - ω' ^ 2) * hγ
    linarith [hinv]
  · dsimp [DF, DC, f]
    field_simp [hn2]; ring
  · dsimp only
    have hsq_lt : ∀ (a v x b_hi : ℝ), 0 ≤ a → 0 < v → 0 ≤ x →
        a ^ 2 < v ^ 2 * x → v ^ 2 * x < b_hi ^ 2 → 0 ≤ b_hi →
        a < v * Real.sqrt x ∧ v * Real.sqrt x < b_hi := by
      intro a v x b_hi ha hv hx h1 h2 hb
      have hvx : v * Real.sqrt x = Real.sqrt (v ^ 2 * x) := by
        rw [Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq (le_of_lt hv)]
      rw [hvx]
      exact ⟨by rw [← Real.sqrt_sq ha]; exact Real.sqrt_lt_sqrt (sq_nonneg a) h1,
             by rw [← Real.sqrt_sq hb]; exact Real.sqrt_lt_sqrt (mul_nonneg (sq_nonneg v) hx) h2⟩
    obtain ⟨haF1, haF2⟩ := hsq_lt (8953 / 1000) (36982 / 100) ((1000293 / 1000000) ^ 2 - 1) (8954 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨hhF1, hhF2⟩ := hsq_lt (3094 / 1000) (36982 / 100) ((1000035 / 1000000) ^ 2 - 1) (3095 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨haF1, haF2, by norm_num, by norm_num, hhF1, hhF2⟩

/-- **Reduced `4 × 4` Ideal-Fluid Variable-Volume Bubbly-Liquid Dispersion Pencil & `f_drag` Dilute Limit
    (`Fresnel_Mechanics_v2` §2.2 & Appendix A Theorem A.1)**:
    In the manuscript background, eliminating Rayleigh-Plesset translational Bernoulli slip `(A4)` across
    linearized gas/liquid continuity `(A1)–(A2)`, variable-volume Kelvin impulse `(A3)`, and mixture momentum
    `(A5)` at unit wavenumber `k = 1` (`V = ω / k`) yields the explicit reduced `4 × 4` dispersion matrix
    `M(V, U)` below. Starting directly from this explicit `4 × 4` matrix `M(V, U)` at rest speed
    `C_A ρ (C_g + C_l) V₀² = C_A + α`, this theorem proves:
    (1) `(M V 0).det = V² (C_A ρ (C_g + C_l) V² - (C_A + α))` vanishes at `V = V₀` with genuine `V`-derivative
        `dV0 = 2 (C_A + α) V₀ ≠ 0`;
    (2) `U ↦ (M V₀ U).det` has genuine `HasDerivAt` slope `dU0` at `U = 0` yielding the exact closed-form
        implicit-slope drag ratio `-dU0 / dV0 = f_drag C_A s_imp s_bern α` for ALL `(C_A, α, s_imp, s_bern)`:
        `-dU0 / dV0 = ((s_imp + s_bern)/2) (C_g / (C_g + C_l)) + (V₀ / 2)(Cg' / (C_g + C_l))`
        `+ α (2 + C_A - s_imp (C_A + 1)(C_A + α)) / (2 (C_A + α))`;
    (3) Guarded spherical specialization `(s_imp, s_bern) = (1, 1)` at `C_A = 1 / 2` (`1 + 2 α ≠ 0`) gives
        `f_drag (1/2) 1 1 α = C_g / (C_g + C_l) + (V₀ / 2)(Cg' / (C_g + C_l)) + α (7 - 6 α) / (4 (1 + 2 α))`,
        while holding `(V₀, C_A, C_g, C_l, Cg', s_imp, s_bern)` fixed as `α → 0` (`C_A ≠ 0`), the scalar drag
        coefficient `f_drag C_A s_imp s_bern` converges (`Filter.Tendsto`) to
        `((s_imp + s_bern) / 2)(C_g / (C_g + C_l)) + (V₀ / 2)(Cg' / (C_g + C_l))` (`C_g / C` at `(1, 1)`,
        half-share `C_g / (2 C)` at `(1, 0)` and `(0, 1)`, `0` at `(0, 0)`, and universal resonance `(V₀/2) Cg'/C`). -/
private lemma det_fin_four_explicit {R : Type*} [CommRing R]
    (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : R) :
    (!![a00, a01, a02, a03;
        a10, a11, a12, a13;
        a20, a21, a22, a23;
        a30, a31, a32, a33] : Matrix (Fin 4) (Fin 4) R).det =
      a00 * (a11 * (a22 * a33 - a23 * a32) -
             a12 * (a21 * a33 - a23 * a31) +
             a13 * (a21 * a32 - a22 * a31)) -
      a01 * (a10 * (a22 * a33 - a23 * a32) -
             a12 * (a20 * a33 - a23 * a30) +
             a13 * (a20 * a32 - a22 * a30)) +
      a02 * (a10 * (a21 * a33 - a23 * a31) -
             a11 * (a20 * a33 - a23 * a30) +
             a13 * (a20 * a31 - a21 * a30)) -
      a03 * (a10 * (a21 * a32 - a22 * a31) -
             a11 * (a20 * a32 - a22 * a30) +
             a12 * (a20 * a31 - a21 * a30)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  ring

theorem ideal_fluid_bubble_full_compliance_share
    (V0 α ρ C_A C_g C_l Cg' s_imp s_bern : ℝ)
    (hV0 : V0 ≠ 0) (hα : α ≠ 0) (hCA : C_A ≠ 0) (hCAα : C_A + α ≠ 0) (hC : C_g + C_l ≠ 0)
    (hrest : C_A * ρ * (C_g + C_l) * V0 ^ 2 = C_A + α) :
    let M : ℝ → ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun V U =>
      let Dg := U - V
      let Dl := -V
      let CgU := C_g - U * Cg'
      let b := 1 - α
      !![Dg, α - s_bern * C_A * ρ * U * CgU * Dg, s_bern * C_A * ρ * U * CgU * Dg, CgU * Dg;
         -Dl, 0, b, C_l * Dl;
         0, C_A * Dg + C_A * s_imp * U * (CgU / α) * Dg * s_bern * C_A * ρ * U,
            -C_A * Dg - Dl - C_A * s_imp * U * (CgU / α) * Dg * s_bern * C_A * ρ * U,
            -C_A * s_imp * U * (CgU / α) * Dg;
         C_A * ρ * Dg * s_imp * U, C_A * ρ * Dg * α, b * ρ * Dl - C_A * ρ * Dg * α, 1]
    let dV0 := 2 * (C_A + α) * V0
    let dU0 := C_A * V0 *
      (C_A * C_g * V0 ^ 2 * α * ρ * s_imp + C_A * C_l * V0 ^ 2 * α * ρ * s_imp +
       C_g * V0 ^ 2 * α * ρ * s_imp - C_g * V0 ^ 2 * ρ * s_bern -
       C_g * V0 ^ 2 * ρ * s_imp - 2 * C_g * V0 ^ 2 * ρ - Cg' * V0 ^ 3 * ρ +
       C_l * V0 ^ 2 * α * ρ * s_imp - 2 * C_l * V0 ^ 2 * ρ - α + 2)
    let f_drag : ℝ → ℝ → ℝ → ℝ → ℝ := fun ca si sb a =>
      ((si + sb) / 2) * (C_g / (C_g + C_l)) + (V0 / 2) * (Cg' / (C_g + C_l)) +
        a * (2 + ca - si * (ca + 1) * (ca + a)) / (2 * (ca + a))
    (∀ V : ℝ, (M V 0).det = V ^ 2 * (C_A * ρ * (C_g + C_l) * V ^ 2 - (C_A + α))) ∧
    (M V0 0).det = 0 ∧
    dV0 ≠ 0 ∧
    HasDerivAt (fun V : ℝ => (M V 0).det) dV0 V0 ∧
    HasDerivAt (fun U : ℝ => (M V0 U).det) dU0 0 ∧
    -dU0 / dV0 = f_drag C_A s_imp s_bern α ∧
    (1 + 2 * α ≠ 0 →
      f_drag (1 / 2) 1 1 α =
        C_g / (C_g + C_l) + (V0 / 2) * (Cg' / (C_g + C_l)) +
          α * (7 - 6 * α) / (4 * (1 + 2 * α))) ∧
    Filter.Tendsto (f_drag C_A s_imp s_bern) (nhds 0)
      (nhds (((s_imp + s_bern) / 2) * (C_g / (C_g + C_l)) + (V0 / 2) * (Cg' / (C_g + C_l)))) := by
  intro M dV0 dU0 f_drag
  have hD0 : ∀ V : ℝ, (M V 0).det = V ^ 2 * (C_A * ρ * (C_g + C_l) * V ^ 2 - (C_A + α)) := by
    intro V
    dsimp only [M]
    rw [det_fin_four_explicit]
    ring
  have hD0_V0 : (M V0 0).det = 0 := by
    rw [hD0 V0, hrest, sub_self, mul_zero]
  have hdV0_ne : dV0 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hCAα) hV0
  have hderivV : HasDerivAt (fun V : ℝ => (M V 0).det) dV0 V0 := by
    have hfn : (fun V : ℝ => (M V 0).det) =
        (fun V : ℝ => C_A * ρ * (C_g + C_l) * V ^ 4 - (C_A + α) * V ^ 2) := by
      ext V; rw [hD0 V]; ring
    rw [hfn]
    have h4 : HasDerivAt (fun V : ℝ => C_A * ρ * (C_g + C_l) * V ^ 4)
        (C_A * ρ * (C_g + C_l) * (4 * V0 ^ 3)) V0 := by
      simpa using (hasDerivAt_pow 4 V0).const_mul (C_A * ρ * (C_g + C_l))
    have h2 : HasDerivAt (fun V : ℝ => (C_A + α) * V ^ 2) ((C_A + α) * (2 * V0 ^ 1)) V0 := by
      simpa using (hasDerivAt_pow 2 V0).const_mul (C_A + α)
    convert h4.sub h2 using 1
    dsimp [dV0]
    linear_combination -4 * V0 * hrest
  let rem_a : ℝ → ℝ := fun U =>
    -C_A ^ 3 * C_l * Cg' * U ^ 4 * V0 * s_bern * s_imp ^ 2 * α * ρ ^ 2 +
    C_A ^ 2 * C_g * C_l * V0 ^ 4 * s_bern * s_imp * ρ ^ 2 -
    C_A ^ 2 * C_g * V0 ^ 2 * s_bern * s_imp * ρ -
    C_A ^ 2 * C_g * V0 ^ 2 * s_imp ^ 2 * α ^ 2 * ρ +
    C_A ^ 2 * C_g * V0 ^ 2 * s_imp ^ 2 * α * ρ -
    2 * C_A ^ 2 * C_g * V0 ^ 2 * s_imp * α ^ 2 * ρ -
    2 * C_A ^ 2 * C_l * V0 ^ 2 * s_imp * α ^ 2 * ρ -
    C_A ^ 2 * Cg' * V0 ^ 3 * s_imp * α ^ 2 * ρ +
    C_A * C_g * V0 ^ 2 * s_bern * α * ρ -
    C_A * C_g * V0 ^ 2 * s_imp * α ^ 2 * ρ +
    C_A * C_g * V0 ^ 2 * s_imp * α * ρ +
    C_A * C_g * V0 ^ 2 * α * ρ -
    C_A * C_l * V0 ^ 2 * s_imp * α ^ 2 * ρ +
    C_A * C_l * V0 ^ 2 * α * ρ +
    C_A * Cg' * V0 ^ 3 * s_bern * α * ρ -
    C_A * Cg' * V0 ^ 3 * s_imp * α ^ 2 * ρ +
    C_A * Cg' * V0 ^ 3 * s_imp * α * ρ +
    2 * C_A * Cg' * V0 ^ 3 * α * ρ + C_A * α ^ 2 - C_A * α +
    U ^ 3 * (C_A ^ 3 * C_g * C_l * V0 * s_bern * s_imp ^ 2 * α * ρ ^ 2 +
      2 * C_A ^ 3 * C_l * Cg' * V0 ^ 2 * s_bern * s_imp ^ 2 * α * ρ ^ 2 -
      C_A ^ 2 * C_l * Cg' * V0 ^ 2 * s_bern * s_imp * ρ ^ 2 -
      C_A ^ 2 * Cg' * s_bern * s_imp * α * ρ + C_A ^ 2 * Cg' * s_bern * s_imp * ρ +
      C_A ^ 2 * Cg' * s_imp ^ 2 * α ^ 2 * ρ - C_A ^ 2 * Cg' * s_imp ^ 2 * α * ρ) +
    U ^ 2 * (-2 * C_A ^ 3 * C_g * C_l * V0 ^ 2 * s_bern * s_imp ^ 2 * α * ρ ^ 2 -
      C_A ^ 3 * C_l * Cg' * V0 ^ 3 * s_bern * s_imp ^ 2 * α * ρ ^ 2 +
      C_A ^ 2 * C_g * C_l * V0 ^ 2 * s_bern * s_imp * ρ ^ 2 +
      C_A ^ 2 * C_g * s_bern * s_imp * α * ρ - C_A ^ 2 * C_g * s_bern * s_imp * ρ -
      C_A ^ 2 * C_g * s_imp ^ 2 * α ^ 2 * ρ + C_A ^ 2 * C_g * s_imp ^ 2 * α * ρ +
      2 * C_A ^ 2 * C_l * Cg' * V0 ^ 3 * s_bern * s_imp * ρ ^ 2 +
      C_A ^ 2 * Cg' * V0 * s_bern * s_imp * α * ρ -
      2 * C_A ^ 2 * Cg' * V0 * s_bern * s_imp * ρ -
      2 * C_A ^ 2 * Cg' * V0 * s_imp ^ 2 * α ^ 2 * ρ +
      2 * C_A ^ 2 * Cg' * V0 * s_imp ^ 2 * α * ρ -
      C_A ^ 2 * Cg' * V0 * s_imp * α ^ 2 * ρ) +
    U * (C_A ^ 3 * C_g * C_l * V0 ^ 3 * s_bern * s_imp ^ 2 * α * ρ ^ 2 -
      2 * C_A ^ 2 * C_g * C_l * V0 ^ 3 * s_bern * s_imp * ρ ^ 2 -
      C_A ^ 2 * C_g * V0 * s_bern * s_imp * α * ρ +
      2 * C_A ^ 2 * C_g * V0 * s_bern * s_imp * ρ +
      2 * C_A ^ 2 * C_g * V0 * s_imp ^ 2 * α ^ 2 * ρ -
      2 * C_A ^ 2 * C_g * V0 * s_imp ^ 2 * α * ρ +
      C_A ^ 2 * C_g * V0 * s_imp * α ^ 2 * ρ -
      C_A ^ 2 * C_l * Cg' * V0 ^ 4 * s_bern * s_imp * ρ ^ 2 +
      C_A ^ 2 * C_l * V0 * s_imp * α ^ 2 * ρ +
      C_A ^ 2 * Cg' * V0 ^ 2 * s_bern * s_imp * ρ +
      C_A ^ 2 * Cg' * V0 ^ 2 * s_imp ^ 2 * α ^ 2 * ρ -
      C_A ^ 2 * Cg' * V0 ^ 2 * s_imp ^ 2 * α * ρ +
      2 * C_A ^ 2 * Cg' * V0 ^ 2 * s_imp * α ^ 2 * ρ -
      C_A * Cg' * V0 ^ 2 * s_bern * α * ρ +
      C_A * Cg' * V0 ^ 2 * s_imp * α ^ 2 * ρ -
      C_A * Cg' * V0 ^ 2 * s_imp * α * ρ -
      C_A * Cg' * V0 ^ 2 * α * ρ)
  have hdetU : ∀ U : ℝ, (M V0 U).det = U * dU0 + U ^ 2 * (rem_a U / α) := by
    intro U
    dsimp only [M]
    rw [det_fin_four_explicit]
    dsimp only [dU0, rem_a]
    field_simp [hα]
    linear_combination α * V0 ^ 2 * hrest
  have hderivU : HasDerivAt (fun U : ℝ => (M V0 U).det) dU0 0 := by
    have hfn : (fun U : ℝ => (M V0 U).det) =
        (fun U : ℝ => U * dU0 + U ^ 2 * (rem_a U / α)) := funext hdetU
    rw [hfn]
    have hrem_diff : DifferentiableAt ℝ (fun U : ℝ => rem_a U / α) 0 := by
      dsimp [rem_a]; fun_prop
    have hu1 : HasDerivAt (fun U : ℝ => U * dU0) dU0 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const dU0
    have hu2 : HasDerivAt (fun U : ℝ => U ^ 2 * (rem_a U / α)) 0 0 := by
      convert ((hasDerivAt_pow 2 (0 : ℝ)).mul hrem_diff.hasDerivAt) using 1
      ring
    convert hu1.add hu2 using 1
    ring
  have hratio : -dU0 / dV0 = f_drag C_A s_imp s_bern α := by
    have h2CAα : 2 * (C_A + α) ≠ 0 := mul_ne_zero (by norm_num) hCAα
    have hdU0_poly : (-dU0) * (C_g + C_l) =
        (s_imp + s_bern) * C_g * (C_A + α) * V0 +
        V0 ^ 2 * Cg' * (C_A + α) +
        α * (2 + C_A - s_imp * (C_A + 1) * (C_A + α)) * (C_g + C_l) * V0 := by
      dsimp only [dU0]
      linear_combination
        -V0 * ((C_g + C_l) * (C_A + 1) * α * s_imp -
               (2 + s_imp + s_bern) * C_g - 2 * C_l - Cg' * V0) * hrest
    have hrhs_poly : (f_drag C_A s_imp s_bern α * dV0) * (C_g + C_l) =
        (s_imp + s_bern) * C_g * (C_A + α) * V0 +
        V0 ^ 2 * Cg' * (C_A + α) +
        α * (2 + C_A - s_imp * (C_A + 1) * (C_A + α)) * (C_g + C_l) * V0 := by
      dsimp only [f_drag, dV0]
      field_simp [hC, h2CAα, hCAα]
    rw [div_eq_iff hdV0_ne]
    exact mul_right_cancel₀ hC (hdU0_poly.trans hrhs_poly.symm)
  have hfull : 1 + 2 * α ≠ 0 →
      f_drag (1 / 2) 1 1 α =
        C_g / (C_g + C_l) + (V0 / 2) * (Cg' / (C_g + C_l)) +
          α * (7 - 6 * α) / (4 * (1 + 2 * α)) := by
    intro h12α
    dsimp only [f_drag]
    have hhalf : (1 / 2 : ℝ) + α ≠ 0 := fun h0 => h12α (by linarith)
    field_simp [hC, h12α, hhalf]
    ring
  have hlim : Filter.Tendsto (f_drag C_A s_imp s_bern) (nhds 0)
      (nhds (((s_imp + s_bern) / 2) * (C_g / (C_g + C_l)) + (V0 / 2) * (Cg' / (C_g + C_l)))) := by
    have hcont : ContinuousAt (f_drag C_A s_imp s_bern) 0 := by
      dsimp only [f_drag]
      refine (continuousAt_const.add continuousAt_const).add ?_
      refine ContinuousAt.div ?_ ?_ (mul_ne_zero (by norm_num) (by simpa using hCA))
      · exact continuousAt_id.mul (continuousAt_const.sub
          (continuousAt_const.mul (continuousAt_const.add continuousAt_id)))
      · exact continuousAt_const.mul (continuousAt_const.add continuousAt_id)
    convert hcont.tendsto using 2
    dsimp only [f_drag]
    simp
  exact ⟨hD0, hD0_V0, hdV0_ne, hderivV, hderivU, hratio, hfull, hlim⟩

/-! ## 4. Pure Simultaneity Isolation & Phased-Array Minkowski-Package Closure -/

/-- **Pure Simultaneity Isolation, `γ²` Remote Baseline Split, Unidirectional `1/(1 + β)` Transit,
    and Co-Moving Bell-String Asymmetry (`Simultaneity_Exception_v2` Theorems 2.1, 3.1 & 4.1)**:
    Under `γ² (1 - (v / c)²) = 1` (`c ≠ 0`):
    (1) Special-relativity `(x_SR, t_SR)` and preferred-foliation `(ξ_LET, τ_LET)` coordinates agree
        identically on spatial contraction (`x_SR = ξ_LET = γ (X - v T)`) and differ solely by the
        position-dependent clock offset `t_SR - τ_LET = -v x_SR / c²`;
    (2) Every closed spatial round trip (`x_end = x_start`) cancels `-v Δx / c²` identically (`Δt_SR = Δτ_LET`);
    (3) Equal-time remote separation `D ≠ 0` splits by `γ²`: `ξ(τ = 0) = γ D` vs. `x(t = 0) = D / γ`;
    (4) Unidirectional `c`-signal transit across co-moving separation `L'` obeys `t'_SR / t'_LET = 1 / (1 + v/c)`,
        and a co-moving Bell-spaceship baseline `L₀` has forward/backward transit ratio `(1 + v/c)/(1 - v/c)`
        while preserving invariant round-trip sum `t_fwd + t_bwd = 2 L₀ / c`. -/
theorem simultaneity_isolation_and_gamma_sq_projection
    (c v γ X T D L' L0 : ℝ) (hc : c ≠ 0) (hγ : γ ^ 2 * (1 - (v / c) ^ 2) = 1) :
    let β := v / c
    let x_SR := γ * (X - v * T)
    let t_SR := γ * (T - v * X / c ^ 2)
    let ξ_LET := γ * (X - v * T)
    let τ_LET := T / γ
    x_SR = ξ_LET ∧
    t_SR - τ_LET = -v * x_SR / c ^ 2 ∧
    (∀ t1 t2 τ1 τ2 x0 : ℝ,
      t1 - τ1 = -v * x0 / c ^ 2 → t2 - τ2 = -v * x0 / c ^ 2 → t2 - t1 = τ2 - τ1) ∧
    (D ≠ 0 → (γ * D) / (D / γ) = γ ^ 2) ∧
    (L' ≠ 0 → 1 + β ≠ 0 → (L' / c) / (L' * (1 + β) / c) = 1 / (1 + β)) ∧
    (L0 ≠ 0 → 1 - β ^ 2 ≠ 0 →
      let t_fwd := (L0 / c) * (1 + β)
      let t_bwd := (L0 / c) * (1 - β)
      t_fwd / t_bwd = (1 + β) / (1 - β) ∧ t_fwd + t_bwd = 2 * L0 / c) := by
  intro β x_SR t_SR ξ_LET τ_LET
  have hγ_ne : γ ≠ 0 := fun h0 => by rw [h0, zero_pow (by decide), zero_mul] at hγ; exact zero_ne_one hγ
  have hγc : γ ^ 2 * (c ^ 2 - v ^ 2) = c ^ 2 := by
    calc γ ^ 2 * (c ^ 2 - v ^ 2)
        = (γ ^ 2 * (1 - (v / c) ^ 2)) * c ^ 2 := by field_simp [hc]
      _ = 1 * c ^ 2 := by rw [hγ]
      _ = c ^ 2 := one_mul _
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [t_SR, τ_LET, x_SR]
    field_simp [hc, hγ_ne]
    linear_combination T * hγc
  · intro t1 t2 τ1 τ2 x0 h1 h2; linarith
  · intro hD; field_simp [hD, hγ_ne]
  · intro hL' h1p; field_simp [hc, hL', h1p]
  · intro hL0 h1mβ2
    have h1m : 1 - β ≠ 0 := fun h0 => h1mβ2 (by linear_combination (1 + β) * h0)
    dsimp only
    refine ⟨?_, by ring⟩
    field_simp [hc, hL0, h1m]

/-- **Phased-Array Steering Fork & Four-Way Minkowski-Package Closure Identity
    (`Phased_Array_Simultaneity_v2` Theorems 2.1 & 4.1)**:
    (1) Physical emission-schedule fork: broadside absolute-simultaneity firing (`ΔT_AS = 0`) vs.
        reified Einstein-simultaneity firing (`Δt_E = 0 ⇔ ΔT_RS = γ (v / c²) Δx'`) produces the
        dimensionless acoustic beam-steering offset `c_s (ΔT_RS / (Δx' / γ)) = γ² (v / c)(c_s / c)`;
    (2) Four-way `α_w = w / c²` synchronization-shear closure on `t_E = τ - α_w x_w`:
        simultaneous-slice tilt `-Δt_E / Δx_w |_{Δτ=0}`, Einstein-slice tilt `Δτ / Δx_w |_{Δt_E=0}`,
        slowness shift `1 / ν_τ - 1 / ν_E`, and wavenumber shift `(k_τ - k_E) / ω_τ` all equal `α_w`;
    (3) On preferred-slice light speeds `c_+ = c / (1 + w/c)` and `c_- = -c / (1 - w/c)`, the same
        shear `α_w = w / c²` restores isotropic `ν_{E,+} = +c`, `ν_{E,-} = -c` and satisfies exact
        complementarity `-(Δx_w / 2)(1 / c_+ - 1 / (-c_-)) = -w Δx_w / c²`. -/
theorem phased_array_steering_fork_and_minkowski_closure
    (c v γ c_s dx' w dx_w ν_τ ω_τ k_τ : ℝ)
    (hc : c ≠ 0) (hγ : γ ≠ 0) (hdx' : dx' ≠ 0) (hdxw : dx_w ≠ 0)
    (hν : ν_τ ≠ 0) (_h1m : 1 - (w / c ^ 2) * ν_τ ≠ 0) (hω : ω_τ ≠ 0)
    (h1pw : 1 + w / c ≠ 0) (h1mw : 1 - w / c ≠ 0) :
    let dT_RS := γ * (v / c ^ 2) * dx'
    let sin_dθ_RS := c_s * dT_RS / (dx' / γ)
    let α_w := w / c ^ 2
    let ν_E := ν_τ / (1 - α_w * ν_τ)
    let k_E := k_τ - α_w * ω_τ
    let c_plus := c / (1 + w / c)
    let c_minus := -c / (1 - w / c)
    sin_dθ_RS = γ ^ 2 * (v / c) * (c_s / c) ∧
    (-(-α_w * dx_w) / dx_w = α_w ∧
     (α_w * dx_w) / dx_w = α_w ∧
     1 / ν_τ - 1 / ν_E = α_w ∧
     (k_τ - k_E) / ω_τ = α_w) ∧
    (c_plus / (1 - α_w * c_plus) = c ∧
     c_minus / (1 - α_w * c_minus) = -c ∧
     -(dx_w / 2) * (1 / c_plus - 1 / (-c_minus)) = -w * dx_w / c ^ 2) := by
  intro dT_RS sin_dθ_RS α_w ν_E k_E c_plus c_minus
  have hcpw : c + w ≠ 0 := fun h0 => h1pw (by field_simp [hc]; linarith)
  have hwpc : w + c ≠ 0 := fun h0 => hcpw (by linarith)
  have hcmw : c - w ≠ 0 := fun h0 => h1mw (by field_simp [hc]; linarith)
  have hnwpc : -w + c ≠ 0 := fun h0 => hcmw (by linarith)
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · dsimp [sin_dθ_RS, dT_RS]; field_simp [hc, hγ, hdx']
  · field_simp [hdxw]
  · field_simp [hdxw]
  · dsimp [ν_E]; field_simp [hν]; ring
  · dsimp [k_E]; field_simp [hω]; ring
  · dsimp [c_plus, α_w]
    have hden : 1 - w / c ^ 2 * (c / (1 + w / c)) = 1 / (1 + w / c) := by
      field_simp [hc, h1pw, hcpw, hwpc]; ring
    rw [hden]; field_simp [hc, h1pw, hcpw, hwpc]
  · dsimp [c_minus, α_w]
    have hden : 1 - w / c ^ 2 * (-c / (1 - w / c)) = 1 / (1 - w / c) := by
      field_simp [hc, h1mw, hcmw, hnwpc]; ring
    rw [hden]; field_simp [hc, h1mw, hcmw, hnwpc]
  · dsimp [c_plus, c_minus]
    field_simp [hc, h1pw, h1mw, hcpw, hwpc, hcmw, hnwpc]; ring

end

end NeoclassicalInterlock

end
