module

/-
  NeoclassicalInterlock/M06_AlphaAndConversion.lean

  Fine-Structure Saturation Closure & Exact Sextic Conversion Front (`P_alpha_v5`, `P1 v2`, `P2 v2`)
  consuming `L : GoldenCosseratLagrangian` (`Law 1: Zero-Redefinition Discipline`):
  - Four `ℤ[φ]` primitives & golden-hexecontahedron 60-cell cluster hinge-gap syzygy
    `25 φ⁶ = (φ + 2)(φ¹⁰ + 1)` (`t₁ - (φ + 2)/5 = (φ + 2)/(5 φ¹⁰)`) and `3 φ¹¹ = φ⁹ + φ¹³`.
  - Delivered couple-traction flux `alphaFlux L x` projected strictly from `L.{t1, t20, p9, c2}`.
  - `zero_roots_when_capacity_rounded_or_odd_passes`: rounding `φ⁸ → 47` (`β → 0`) leaves
    zero physical roots on `(0, √t₂₀]`; odd saddle-pass counts `c = 2k + 1` likewise yield zero roots.
  - Physical exclusion of the formal continuation crossing `x₂ ≈ 0.8625 > √t₂₀` via overdrawn
    negative sextic occupancy `t₂(x) = L.t20 - x² < 0`.
  - Global existence, uniqueness (`∃! α ∈ (0, √t₂₀]`), and certified 15-digit rational enclosure
    `137035999084860 / 10^12 < α⁻¹ < 137035999084862 / 10^12` proved directly from exact `QPhi`
    polynomial sign certificates with zero floating-point inputs.
  - Certified rational enclosures for all three running-budget / round-trip counterfactual controls:
    double depletion (`+70.38 ppm`), unspent budget (`-70.36 ppm`), and `c₂ → 0` (`-1.65 ppm`).
  - Global uniqueness (`∃! u_c > 0`) and 12-digit rational enclosure of the exact sextic conversion
    radius `u_c⁶ - t₁ u_c² - (t₂₀ - α²) = 0` (`a₀ - R_Σ ≈ 0.6205752 fm` inward from `a₀`).
-/

public import NeoclassicalInterlock.M05_P4_UniversalLagrangian
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace NeoclassicalInterlock

noncomputable section

/-! ## 1. Couple-Traction Flux & Rational Factor Enclosures From `GoldenCosseratLagrangian` -/

/-- Exact `ℤ[φ]` transmission prefactor `C₀ = φ⁻¹ (1 + 3 φ⁻⁹) = (266, -164)`. -/
def C0_alg (L : GoldenCosseratLagrangian) : ZPhi :=
  phiInvZ * (1 + 3 * L.p9_alg)

/-- Exact `ℤ[φ]` zero-feed reference deficit slope `a₁ = 4 t₁ + 6 t₂₀ = (-44, 30)`. -/
def a1_alg (L : GoldenCosseratLagrangian) : ZPhi :=
  4 * L.t1_alg + 6 * L.t20_alg

theorem C0_alg_canonical : C0_alg canonicalMedium = ⟨266, -164⟩ := by decide
theorem a1_alg_canonical : a1_alg canonicalMedium = ⟨-44, 30⟩ := by decide

/-- **Golden Hexecontahedron 60-Rhombohedron Hinge-Gap Syzygy & Four `ℤ[φ]` Primitives
    (`P_alpha_v5` §1–2, `10.5281/zenodo.20100312`)**:
    (1) In `ZPhi`, `5 φ⁻⁴ + 3 φ⁻⁵ = 1`, `3 φ¹¹ = φ⁹ + φ¹³`, and `25 φ⁶ = (φ + 2)(φ¹⁰ + 1)`;
    (2) Over `ℝ` on `canonicalMedium`, `t₁ + t₂₀ = 1`, `3 φ¹¹ = φ⁹ + φ¹³`, `25 φ⁶ = (φ + 2)(φ¹⁰ + 1)`,
        and the quadrupolar compliance share `t₁ = 5 φ⁻⁴` exceeds the 60-cell golden-hexecontahedron
        cluster ratio `(φ + 2) / 5` by the exact tenth-order hinge gap `(φ + 2) / (5 φ¹⁰)`. -/
theorem hexecontahedron_hinge_gap_and_primitives :
    (5 * phiInvZ ^ 4 + 3 * phiInvZ ^ 5 = 1 ∧
     3 * phiZ ^ 11 = phiZ ^ 9 + phiZ ^ 13 ∧
     25 * phiZ ^ 6 = (phiZ + 2) * (phiZ ^ 10 + 1)) ∧
    (canonicalMedium.t1 + canonicalMedium.t20 = 1 ∧
     3 * φ ^ 11 = φ ^ 9 + φ ^ 13 ∧
     25 * φ ^ 6 = (φ + 2) * (φ ^ 10 + 1) ∧
     canonicalMedium.t1 - (φ + 2) / 5 = (φ + 2) / (5 * φ ^ 10)) := by
  have h25 : 25 * φ ^ 6 = (φ + 2) * (φ ^ 10 + 1) := by
    have hfac : (φ + 2) * (φ ^ 10 + 1) - 25 * φ ^ 6 =
        (φ ^ 9 + 3 * φ ^ 8 + 4 * φ ^ 7 + 7 * φ ^ 6 + 11 * φ ^ 5 -
         7 * φ ^ 4 + 4 * φ ^ 3 - 3 * φ ^ 2 + φ - 2) * (φ ^ 2 - φ - 1) := by ring
    have hz : φ ^ 2 - φ - 1 = 0 := by linarith [φ_sq]
    linarith [hfac, show (φ ^ 9 + 3 * φ ^ 8 + 4 * φ ^ 7 + 7 * φ ^ 6 + 11 * φ ^ 5 -
         7 * φ ^ 4 + 4 * φ ^ 3 - 3 * φ ^ 2 + φ - 2) * (φ ^ 2 - φ - 1) = 0 by rw [hz, mul_zero]]
  refine ⟨⟨by decide, by decide, by decide⟩, ⟨canonicalMedium.unit_budget, ?_, h25, ?_⟩⟩
  · have h11 : φ ^ 9 + φ ^ 13 - 3 * φ ^ 11 =
        (φ ^ 11 + φ ^ 10 - φ ^ 9) * (φ ^ 2 - φ - 1) := by ring
    have hz : φ ^ 2 - φ - 1 = 0 := by linarith [φ_sq]
    linarith [h11, show (φ ^ 11 + φ ^ 10 - φ ^ 9) * (φ ^ 2 - φ - 1) = 0 by rw [hz, mul_zero]]
  · rw [canonicalMedium.t1_eq]
    have hφ0 : φ ≠ 0 := φ_ne_zero
    field_simp [hφ0]
    linarith [h25]

/-- Real transmission prefactor `C₀ = φ⁻¹ (1 + 3 p₉)`. -/
def C0_real (L : GoldenCosseratLagrangian) : ℝ :=
  φ⁻¹ * (1 + 3 * L.p9)

/-- Real zero-feed deficit slope `a₁ = 4 t₁ + 6 t₂₀`. -/
def a1_real (L : GoldenCosseratLagrangian) : ℝ :=
  4 * L.t1 + 6 * L.t20

theorem C0_real_eq_toReal (L : GoldenCosseratLagrangian) :
    C0_real L = ZPhi.toReal (C0_alg L) := by
  unfold C0_real C0_alg GoldenCosseratLagrangian.p9
  simp [map_mul, map_add, map_ofNat, toReal_phiInvZ]

theorem a1_real_eq_toReal (L : GoldenCosseratLagrangian) :
    a1_real L = ZPhi.toReal (a1_alg L) := by
  unfold a1_real a1_alg GoldenCosseratLagrangian.t1 GoldenCosseratLagrangian.t20
  simp [map_add, map_mul, map_ofNat]

/-- Running sextic curvature occupancy `t₂(x) = t₂₀ - x²`. -/
def runningT2 (L : GoldenCosseratLagrangian) (x : ℝ) : ℝ :=
  L.t20 - x ^ 2

/-- Transverse compliance deficit profile `D(u_r; x) = t₁ / u_r⁴ + t₂(x) / u_r⁶`. -/
def deficitProfile (L : GoldenCosseratLagrangian) (u_r x : ℝ) : ℝ :=
  L.t1 / u_r ^ 4 + runningT2 L x / u_r ^ 6

/-- Delivered couple-traction flux `F(x)` in the saturation equation `F(x) = β` (`P_alpha_v5` Eq. `(11)`). -/
def alphaFlux (L : GoldenCosseratLagrangian) (x : ℝ) : ℝ :=
  x * (4 * L.t1 + 6 * (L.t20 - x ^ 2)) * φ⁻¹ * (1 + 3 * L.p9) * (1 + L.c2 * x ^ 2) *
    Real.sqrt (1 - x ^ 2)

/-- Squared flux polynomial `P(u)` in `u = x²` (`F(x)² = P(x²)` whenever `x² ≤ 1`). -/
def alphaSqPoly (L : GoldenCosseratLagrangian) (u : ℝ) : ℝ :=
  (C0_real L) ^ 2 * u * (1 - u) * (a1_real L - 6 * u) ^ 2 * (1 + L.c2 * u) ^ 2

theorem alphaFlux_sq_eq_poly (L : GoldenCosseratLagrangian) (x : ℝ) (hx : x ^ 2 ≤ 1) :
    (alphaFlux L x) ^ 2 = alphaSqPoly L (x ^ 2) := by
  unfold alphaFlux alphaSqPoly C0_real a1_real
  have hsq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by linarith)
  calc (x * (4 * L.t1 + 6 * (L.t20 - x ^ 2)) * φ⁻¹ * (1 + 3 * L.p9) * (1 + L.c2 * x ^ 2) *
          Real.sqrt (1 - x ^ 2)) ^ 2
      = (x * (4 * L.t1 + 6 * (L.t20 - x ^ 2)) * φ⁻¹ * (1 + 3 * L.p9) * (1 + L.c2 * x ^ 2)) ^ 2 *
          (Real.sqrt (1 - x ^ 2) ^ 2) := by ring
    _ = (x * (4 * L.t1 + 6 * (L.t20 - x ^ 2)) * φ⁻¹ * (1 + 3 * L.p9) * (1 + L.c2 * x ^ 2)) ^ 2 *
          (1 - x ^ 2) := by rw [hsq]
    _ = (φ⁻¹ * (1 + 3 * L.p9)) ^ 2 * x ^ 2 * (1 - x ^ 2) *
          ((4 * L.t1 + 6 * L.t20) - 6 * x ^ 2) ^ 2 * (1 + L.c2 * x ^ 2) ^ 2 := by ring

/-- Certified rational bounds on `canonicalMedium` parameters deduced from `φ_mem_rat_interval`. -/
theorem canonicalMedium_param_bounds :
    (72 / 100 : ℝ) < canonicalMedium.t1 ∧ canonicalMedium.t1 < 73 / 100 ∧
    (27 / 100 : ℝ) < canonicalMedium.t20 ∧ canonicalMedium.t20 < 271 / 1000 ∧
    (21 / 1000 : ℝ) < canonicalMedium.beta ∧ canonicalMedium.beta < 22 / 1000 ∧
    (-31 / 1000 : ℝ) < canonicalMedium.c2 ∧ canonicalMedium.c2 < -30 / 1000 ∧
    (64 / 100 : ℝ) < C0_real canonicalMedium ∧ C0_real canonicalMedium < 65 / 100 ∧
    (4541 / 1000 : ℝ) < a1_real canonicalMedium ∧ a1_real canonicalMedium < 4542 / 1000 := by
  have ⟨hlo, hhi⟩ := φ_mem_rat_interval
  unfold phiRatLo at hlo
  unfold phiRatHi at hhi
  have ht1 : canonicalMedium.t1 = 25 - 15 * φ := by
    change ZPhi.toReal t1Z = _; rw [t1Z_coords]; simp; ring
  have ht20 : canonicalMedium.t20 = -24 + 15 * φ := by
    change ZPhi.toReal t20Z = _; rw [t20Z_coords]; simp
  have hbeta : canonicalMedium.beta = 34 - 21 * φ := by
    change ZPhi.toReal betaZ = _; rw [betaZ_coords]; simp; ring
  have hc2 : canonicalMedium.c2 = -2094668 + 1294576 * φ := by
    have hc : canonicalMedium.c2_alg = ⟨-2094668, 1294576⟩ := by decide
    unfold GoldenCosseratLagrangian.c2; rw [hc]; simp
  have hC0 : C0_real canonicalMedium = 266 - 164 * φ := by
    rw [C0_real_eq_toReal, C0_alg_canonical]; simp; ring
  have ha1 : a1_real canonicalMedium = -44 + 30 * φ := by
    rw [a1_real_eq_toReal, a1_alg_canonical]; simp
  rw [ht1, ht20, hbeta, hc2, hC0, ha1]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ## 2. Positivity, Companion-Rounding No-Root Theorem, and Continuation Exclusion -/

/-- Every factor of `alphaFlux canonicalMedium x` is strictly positive on the physical
    occupancy domain `x ∈ (0, √t₂₀]`. -/
theorem alphaFlux_pos_on_physical_domain (x : ℝ)
    (hx0 : 0 < x) (hxmax : x ≤ Real.sqrt canonicalMedium.t20) :
    0 < alphaFlux canonicalMedium x := by
  obtain ⟨ht1_lo, _, ht20_lo, ht20_hi, _, _, hc2_lo, hc2_hi, hC0_lo, _, _, _⟩ :=
    canonicalMedium_param_bounds
  have ht20_pos : 0 ≤ canonicalMedium.t20 := by linarith
  have hx2_le : x ^ 2 ≤ canonicalMedium.t20 := by
    have h1 : x ^ 2 ≤ Real.sqrt canonicalMedium.t20 ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hx0) hxmax 2
    rwa [Real.sq_sqrt ht20_pos] at h1
  have hG : 0 < 4 * canonicalMedium.t1 + 6 * (canonicalMedium.t20 - x ^ 2) := by linarith
  have hC2 : 0 < 1 + canonicalMedium.c2 * x ^ 2 := by nlinarith
  have h1mx2 : 0 < 1 - x ^ 2 := by linarith
  have hsqrt : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1mx2
  have hrewrite : alphaFlux canonicalMedium x =
      x * (4 * canonicalMedium.t1 + 6 * (canonicalMedium.t20 - x ^ 2)) *
        C0_real canonicalMedium * (1 + canonicalMedium.c2 * x ^ 2) * Real.sqrt (1 - x ^ 2) := by
    unfold alphaFlux C0_real; ring
  rw [hrewrite]
  exact mul_pos (mul_pos (mul_pos (mul_pos hx0 hG) (by linarith)) hC2) hsqrt

/-- **Companion-Rounding & Odd-Pass Zero-Root Theorem (`P_alpha_v5` §2)**:
    (1) Rounding `φ⁸ = 46.9787... → 47` drops the conjugate companion `β = 47 - φ⁸ → 0`
        and leaves ZERO physical roots on `(0, √t₂₀]`.
    (2) Any odd number `c = 2k + 1` of co-oriented saddle traversals makes capacity
        `(-φ⁻²)^c < 0` and likewise leaves ZERO physical roots on `(0, √t₂₀]`. -/
theorem zero_roots_when_capacity_rounded_or_odd_passes (k : ℕ) :
    (¬ ∃ x ∈ Set.Ioc 0 (Real.sqrt canonicalMedium.t20), alphaFlux canonicalMedium x = 0) ∧
    (¬ ∃ x ∈ Set.Ioc 0 (Real.sqrt canonicalMedium.t20),
        alphaFlux canonicalMedium x = (-(φ⁻¹ ^ 2)) ^ (2 * k + 1)) := by
  constructor
  · rintro ⟨x, ⟨hx0, hxmax⟩, hzero⟩
    linarith [alphaFlux_pos_on_physical_domain x hx0 hxmax]
  · rintro ⟨x, ⟨hx0, hxmax⟩, hodd⟩
    have hpos := alphaFlux_pos_on_physical_domain x hx0 hxmax
    have hφinv_pos : 0 < φ⁻¹ := inv_pos.mpr φ_pos
    have hneg : (-(φ⁻¹ ^ 2)) ^ (2 * k + 1) < 0 := by
      rw [Odd.neg_pow ⟨k, rfl⟩]
      exact neg_neg_of_pos (pow_pos (pow_pos hφinv_pos 2) _)
    linarith

/-- **Physical Exclusion of the Continuation Crossing (`x > √t₂₀`, e.g. `x₂ ≈ 0.8625`)**:
    Any candidate `x > √t₂₀` overdraws the rotational ceiling (`runningT2 canonicalMedium x < 0`),
    and at `x = 862488 / 10^6`, `runningT2 < -47 / 100 < 0`. -/
theorem continuation_root_excluded_by_negative_occupancy (x : ℝ)
    (hx : Real.sqrt canonicalMedium.t20 < x) :
    runningT2 canonicalMedium x < 0 ∧
    runningT2 canonicalMedium (862488 / 1000000) < -47 / 100 := by
  obtain ⟨_, _, ht20_lo, ht20_hi, _, _, _, _, _, _, _, _⟩ := canonicalMedium_param_bounds
  have hsqrt_nonneg : 0 ≤ Real.sqrt canonicalMedium.t20 := Real.sqrt_nonneg _
  have hsq : Real.sqrt canonicalMedium.t20 ^ 2 < x ^ 2 :=
    pow_lt_pow_left₀ hx hsqrt_nonneg (by decide)
  rw [Real.sq_sqrt (by linarith)] at hsq
  unfold runningT2
  refine ⟨by linarith, ?_⟩
  linarith only [ht20_hi]

/-! ## 3. Global Uniqueness and Certified 15-Digit Rational Enclosure of `α` -/

/-- On `[1/50, √t₂₀]`, `alphaFlux canonicalMedium x` stays strictly above `canonicalMedium.beta`
    (`F(x) > 3/100 > 22/1000 > β`), ruling out any root in `[1/50, √t₂₀]`. -/
theorem alphaFlux_gt_beta_above_one_fiftieth (x : ℝ)
    (hx_lo : (1 / 50 : ℝ) ≤ x) (hx_hi : x ≤ Real.sqrt canonicalMedium.t20) :
    canonicalMedium.beta < alphaFlux canonicalMedium x := by
  obtain ⟨ht1_lo, _, ht20_lo, ht20_hi, _, hbeta_hi, hc2_lo, hc2_hi, hC0_lo, _, _, _⟩ :=
    canonicalMedium_param_bounds
  have hx2_le : x ^ 2 ≤ canonicalMedium.t20 := by
    have h1 : x ^ 2 ≤ Real.sqrt canonicalMedium.t20 ^ 2 :=
      pow_le_pow_left₀ (by linarith) hx_hi 2
    rwa [Real.sq_sqrt (by linarith)] at h1
  have hG : (288 / 100 : ℝ) < 4 * canonicalMedium.t1 + 6 * (canonicalMedium.t20 - x ^ 2) := by
    linarith
  have hC2 : (99 / 100 : ℝ) < 1 + canonicalMedium.c2 * x ^ 2 := by
    have hx2_pos : 0 ≤ x ^ 2 := sq_nonneg x
    nlinarith
  have hsqrt : (84 / 100 : ℝ) < Real.sqrt (1 - x ^ 2) := by
    rw [show (84 / 100 : ℝ) = Real.sqrt ((84 / 100) ^ 2) from
      (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hrewrite : alphaFlux canonicalMedium x =
      x * (4 * canonicalMedium.t1 + 6 * (canonicalMedium.t20 - x ^ 2)) *
        C0_real canonicalMedium * (1 + canonicalMedium.c2 * x ^ 2) * Real.sqrt (1 - x ^ 2) := by
    unfold alphaFlux C0_real; ring
  rw [hrewrite]
  have hp1 : (1 / 50 : ℝ) * (288 / 100) <
      x * (4 * canonicalMedium.t1 + 6 * (canonicalMedium.t20 - x ^ 2)) := by
    nlinarith only [hx_lo, hG]
  have hp2 : (1 / 50 : ℝ) * (288 / 100) * (64 / 100) <
      x * (4 * canonicalMedium.t1 + 6 * (canonicalMedium.t20 - x ^ 2)) * C0_real canonicalMedium :=
    mul_lt_mul'' hp1 hC0_lo (by norm_num) (by norm_num)
  have hp3 : (1 / 50 : ℝ) * (288 / 100) * (64 / 100) * (99 / 100) <
      x * (4 * canonicalMedium.t1 + 6 * (canonicalMedium.t20 - x ^ 2)) *
        C0_real canonicalMedium * (1 + canonicalMedium.c2 * x ^ 2) :=
    mul_lt_mul'' hp2 hC2 (by norm_num) (by norm_num)
  have hp4 : (1 / 50 : ℝ) * (288 / 100) * (64 / 100) * (99 / 100) * (84 / 100) <
      x * (4 * canonicalMedium.t1 + 6 * (canonicalMedium.t20 - x ^ 2)) *
        C0_real canonicalMedium * (1 + canonicalMedium.c2 * x ^ 2) * Real.sqrt (1 - x ^ 2) :=
    mul_lt_mul'' hp3 hsqrt (by norm_num) (by norm_num)
  linarith

/-- Strict monotonicity of `alphaSqPoly canonicalMedium u` on `0 < u₁ < u₂ ≤ 1 / 2500`
    (`0 < x₁ < x₂ ≤ 1 / 50`) via telescoping factor Lipschitz bounds (zero calculus imports!). -/
theorem alphaSqPoly_strictMono_below_one_fiftieth (u₁ u₂ : ℝ)
    (hu₁ : 0 < u₁) (hlt : u₁ < u₂) (hu₂ : u₂ ≤ 1 / 2500) :
    alphaSqPoly canonicalMedium u₁ < alphaSqPoly canonicalMedium u₂ := by
  obtain ⟨_, _, _, _, _, _, hc2_lo, hc2_hi, hC0_lo, _, ha1_lo, ha1_hi⟩ :=
    canonicalMedium_param_bounds
  set a1 := a1_real canonicalMedium
  set c2 := canonicalMedium.c2
  set C0 := C0_real canonicalMedium
  let f1 := fun u : ℝ => 1 - u
  let f2 := fun u : ℝ => (a1 - 6 * u) ^ 2
  let f3 := fun u : ℝ => (1 + c2 * u) ^ 2
  let R := fun u : ℝ => f1 u * f2 u * f3 u
  have hd : 0 < u₂ - u₁ := by linarith
  have hu₁_le : u₁ ≤ 1 / 2500 := le_of_lt (lt_of_lt_of_le hlt hu₂)
  have hu₂_pos : 0 ≤ u₂ := le_of_lt (lt_trans hu₁ hlt)
  have hf1_bounds : ∀ u, 0 ≤ u → u ≤ 1 / 2500 → (24 / 25 : ℝ) < f1 u ∧ f1 u ≤ 1 := by
    intro u h0 h1; dsimp only [f1]; constructor <;> linarith
  have hf2_bounds : ∀ u, 0 ≤ u → u ≤ 1 / 2500 → (19 : ℝ) < f2 u ∧ f2 u < 22 := by
    intro u h0 h1; dsimp only [f2]
    have hlo : (44 / 10 : ℝ) < a1 - 6 * u := by linarith only [ha1_lo, h1]
    have hhi : a1 - 6 * u < 46 / 10 := by linarith only [ha1_hi, h0]
    exact ⟨by nlinarith only [hlo], by nlinarith only [hlo, hhi]⟩
  have hf3_bounds : ∀ u, 0 ≤ u → u ≤ 1 / 2500 → (99 / 100 : ℝ) < f3 u ∧ f3 u ≤ 1 := by
    intro u h0 h1; dsimp only [f3]
    have hlo : (999 / 1000 : ℝ) < 1 + c2 * u := by nlinarith only [hc2_lo, h0, h1]
    have hhi : 1 + c2 * u ≤ 1 := by nlinarith only [hc2_hi, h0]
    exact ⟨by nlinarith only [hlo], by nlinarith only [hlo, hhi]⟩
  obtain ⟨hf1_1_lo, hf1_1_hi⟩ := hf1_bounds u₁ (le_of_lt hu₁) hu₁_le
  obtain ⟨hf1_2_lo, _⟩ := hf1_bounds u₂ hu₂_pos hu₂
  obtain ⟨hf2_1_lo, hf2_1_hi⟩ := hf2_bounds u₁ (le_of_lt hu₁) hu₁_le
  obtain ⟨hf2_2_lo, hf2_2_hi⟩ := hf2_bounds u₂ hu₂_pos hu₂
  obtain ⟨_, _⟩ := hf3_bounds u₁ (le_of_lt hu₁) hu₁_le
  obtain ⟨hf3_2_lo, hf3_2_hi⟩ := hf3_bounds u₂ hu₂_pos hu₂
  have hR2_lo : (18 : ℝ) < R u₂ := by
    dsimp only [R]
    have h12 : (24 / 25 : ℝ) * 19 < f1 u₂ * f2 u₂ :=
      mul_lt_mul'' hf1_2_lo hf2_2_lo (by norm_num) (by norm_num)
    have h123 : (24 / 25 : ℝ) * 19 * (99 / 100) < f1 u₂ * f2 u₂ * f3 u₂ :=
      mul_lt_mul'' h12 hf3_2_lo (by norm_num) (by norm_num)
    linarith only [h123]
  have htele : R u₂ - R u₁ =
      (-(u₂ - u₁)) * (f2 u₂ * f3 u₂) +
      (-12 * (a1 - 3 * (u₁ + u₂)) * (u₂ - u₁)) * (f1 u₁ * f3 u₂) +
      (c2 * (2 + c2 * (u₁ + u₂)) * (u₂ - u₁)) * (f1 u₁ * f2 u₁) := by
    dsimp only [R, f1, f2, f3]; ring
  have ht1 : -(22 * (u₂ - u₁)) ≤ (-(u₂ - u₁)) * (f2 u₂ * f3 u₂) := by
    have h23 : f2 u₂ * f3 u₂ ≤ 22 * 1 :=
      mul_le_mul (le_of_lt hf2_2_hi) hf3_2_hi (by linarith only [hf3_2_lo]) (by norm_num)
    nlinarith only [hd, h23]
  have ht2 : -(56 * (u₂ - u₁)) ≤ (-12 * (a1 - 3 * (u₁ + u₂)) * (u₂ - u₁)) * (f1 u₁ * f3 u₂) := by
    have ha : a1 - 3 * (u₁ + u₂) < 46 / 10 := by linarith only [ha1_hi, hu₁, hu₂_pos]
    have hb : 0 ≤ f1 u₁ * f3 u₂ := mul_nonneg (by linarith only [hf1_1_lo]) (by linarith only [hf3_2_lo])
    have hc : f1 u₁ * f3 u₂ ≤ 1 := by
      calc f1 u₁ * f3 u₂ ≤ 1 * 1 :=
            mul_le_mul hf1_1_hi hf3_2_hi (by linarith only [hf3_2_lo]) (by norm_num)
        _ = 1 := by norm_num
    have hd1 : -56 * (u₂ - u₁) ≤ -12 * (a1 - 3 * (u₁ + u₂)) * (u₂ - u₁) := by nlinarith only [hd, ha]
    nlinarith only [hd, hb, hc, hd1]
  have ht3 : -(22 * (u₂ - u₁)) ≤ (c2 * (2 + c2 * (u₁ + u₂)) * (u₂ - u₁)) * (f1 u₁ * f2 u₁) := by
    have h2c_lo : 0 < 2 + c2 * (u₁ + u₂) := by nlinarith only [hc2_lo, hu₁, hu₂_pos, hu₁_le, hu₂]
    have h2c_hi : 2 + c2 * (u₁ + u₂) ≤ 2 := by nlinarith only [hc2_hi, hu₁, hu₂_pos]
    have hc2_prod : -(u₂ - u₁) ≤ c2 * (2 + c2 * (u₁ + u₂)) * (u₂ - u₁) := by
      have hc2_step : -1 ≤ c2 * (2 + c2 * (u₁ + u₂)) := by nlinarith only [hc2_lo, h2c_lo, h2c_hi]
      nlinarith only [hd, hc2_step]
    have hf12_pos : 0 ≤ f1 u₁ * f2 u₁ :=
      mul_nonneg (by linarith only [hf1_1_lo]) (by linarith only [hf2_1_lo])
    have hf12_hi : f1 u₁ * f2 u₁ ≤ 22 := by
      calc f1 u₁ * f2 u₁ ≤ 1 * 22 :=
            mul_le_mul hf1_1_hi (le_of_lt hf2_1_hi) (by linarith only [hf2_1_lo]) (by norm_num)
        _ = 22 := by norm_num
    nlinarith only [hd, hc2_prod, hf12_pos, hf12_hi]
  have hR_lip : -100 * (u₂ - u₁) ≤ R u₂ - R u₁ := by linarith only [htele, ht1, ht2, ht3]
  have hQ_diff : (17 : ℝ) * (u₂ - u₁) < u₂ * R u₂ - u₁ * R u₁ := by
    have hid : u₂ * R u₂ - u₁ * R u₁ = (u₂ - u₁) * R u₂ + u₁ * (R u₂ - R u₁) := by ring
    rw [hid]
    have hu1_lip : -(1 / 25 : ℝ) * (u₂ - u₁) ≤ u₁ * (R u₂ - R u₁) := by
      have h1 : u₁ * (-100 * (u₂ - u₁)) ≤ u₁ * (R u₂ - R u₁) :=
        mul_le_mul_of_nonneg_left hR_lip (le_of_lt hu₁)
      have h2 : -(1 / 25 : ℝ) * (u₂ - u₁) ≤ u₁ * (-100 * (u₂ - u₁)) := by
        nlinarith only [hd, hu₁_le]
      linarith only [h1, h2]
    nlinarith only [hd, hR2_lo, hu1_lip]
  have hC0_sq : 0 < C0 ^ 2 := sq_pos_of_pos (by linarith only [hC0_lo])
  have hpoly_eq : ∀ u, alphaSqPoly canonicalMedium u = C0 ^ 2 * (u * R u) := by
    intro u; unfold alphaSqPoly; dsimp only [R, f1, f2, f3, C0, a1, c2]; ring
  rw [hpoly_eq u₁, hpoly_eq u₂]
  nlinarith only [hd, hQ_diff, hC0_sq]

/-- Exact `QPhi` representation of `alphaSqPoly canonicalMedium u - canonicalMedium.beta²` for `u ∈ ℚ`. -/
def alphaSqDiffQPhi (u : ℚ) : QPhi :=
  let C0q := ZPhi.toQPhi (C0_alg canonicalMedium)
  let a1q := ZPhi.toQPhi (a1_alg canonicalMedium)
  let c2q := ZPhi.toQPhi canonicalMedium.c2_alg
  let bq  := ZPhi.toQPhi canonicalMedium.beta_alg
  let uq  : QPhi := QuadElem.ofScalar u
  C0q ^ 2 * uq * (1 - uq) * (a1q - QuadElem.ofScalar 6 * uq) ^ 2 * (1 + c2q * uq) ^ 2 - bq ^ 2

theorem toReal_ZPhi_toQPhi (z : ZPhi) : QPhi.toReal (ZPhi.toQPhi z) = ZPhi.toReal z := by
  simp [ZPhi.toQPhi, QPhi.toReal, ZPhi.toReal]

theorem alphaSqDiffQPhi_toReal (u : ℚ) :
    QPhi.toReal (alphaSqDiffQPhi u) = alphaSqPoly canonicalMedium (u : ℝ) - canonicalMedium.beta ^ 2 := by
  unfold alphaSqDiffQPhi alphaSqPoly GoldenCosseratLagrangian.c2 GoldenCosseratLagrangian.beta
  rw [C0_real_eq_toReal, a1_real_eq_toReal]
  simp only [map_sub, map_mul, map_add, map_pow, map_one, toReal_ZPhi_toQPhi, QuadElem.ofScalar,
    QPhi.toReal_mk, Rat.cast_ofNat]
  ring

/-- Lower 15-digit rational bracket endpoint for `α`. -/
def alphaRatLo : ℚ := 1000000000000 / 137035999084862

/-- Upper 15-digit rational bracket endpoint for `α`. -/
def alphaRatHi : ℚ := 1000000000000 / 137035999084860

theorem c2_alg_canonical : canonicalMedium.c2_alg = ⟨-2094668, 1294576⟩ := by decide
theorem beta_alg_canonical : canonicalMedium.beta_alg = ⟨34, -21⟩ := by decide
theorem t1_alg_canonical : canonicalMedium.t1_alg = ⟨25, -15⟩ := by decide
theorem t20_alg_canonical : canonicalMedium.t20_alg = ⟨-24, 15⟩ := by decide

theorem alphaSqDiff_sign_at_endpoints :
    alphaSqPoly canonicalMedium ((alphaRatLo : ℝ) ^ 2) < canonicalMedium.beta ^ 2 ∧
    canonicalMedium.beta ^ 2 < alphaSqPoly canonicalMedium ((alphaRatHi : ℝ) ^ 2) := by
  have hlo : 0 < QPhi.toReal (-alphaSqDiffQPhi (alphaRatLo ^ 2)) := by
    apply QPhi.toReal_pos_of_rat_bounds <;>
      · unfold alphaSqDiffQPhi
        rw [C0_alg_canonical, a1_alg_canonical, c2_alg_canonical, beta_alg_canonical]
        norm_num [alphaRatLo, ZPhi.toQPhi, QuadElem.ofScalar, goldenInst, pow_two, phiRatLo, phiRatHi]
  have hhi : 0 < QPhi.toReal (alphaSqDiffQPhi (alphaRatHi ^ 2)) := by
    apply QPhi.toReal_pos_of_rat_bounds <;>
      · unfold alphaSqDiffQPhi
        rw [C0_alg_canonical, a1_alg_canonical, c2_alg_canonical, beta_alg_canonical]
        norm_num [alphaRatHi, ZPhi.toQPhi, QuadElem.ofScalar, goldenInst, pow_two, phiRatLo, phiRatHi]
  rw [map_neg, alphaSqDiffQPhi_toReal, Rat.cast_pow] at hlo
  rw [alphaSqDiffQPhi_toReal, Rat.cast_pow] at hhi
  exact ⟨by linarith, by linarith⟩

/-- **Main Fine-Structure Closure Theorem (`P_alpha_v5` Theorem 3.3)**:
    On the entire physical occupancy domain `(0, √t₂₀]`, the zero-input saturation equation
    `alphaFlux canonicalMedium x = canonicalMedium.beta` possesses a UNIQUE root `α`, and its
    reciprocal satisfies `137035999084860 / 10^12 < α⁻¹ < 137035999084862 / 10^12`. -/
theorem alpha_closure_exists_unique_and_15digit_bracket :
    (∃! α : ℝ, α ∈ Set.Ioc 0 (Real.sqrt canonicalMedium.t20) ∧
      alphaFlux canonicalMedium α = canonicalMedium.beta) ∧
    (∀ α ∈ Set.Ioc 0 (Real.sqrt canonicalMedium.t20),
      alphaFlux canonicalMedium α = canonicalMedium.beta →
        (alphaRatLo : ℝ) < α ∧ α < (alphaRatHi : ℝ) ∧
        (137035999084860 / 1000000000000 : ℝ) < α⁻¹ ∧
        α⁻¹ < (137035999084862 / 1000000000000 : ℝ)) := by
  obtain ⟨_, _, ht20_lo, _, hbeta_lo, _, _, _, _, _, _, _⟩ := canonicalMedium_param_bounds
  have hsqrt_t20_gt : (1 / 50 : ℝ) < Real.sqrt canonicalMedium.t20 := by
    rw [show (1 / 50 : ℝ) = Real.sqrt ((1 / 50) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hlo_pos : (0 : ℝ) < (alphaRatLo : ℝ) := by norm_num [alphaRatLo]
  have hlo_lt_hi : (alphaRatLo : ℝ) < (alphaRatHi : ℝ) := by norm_num [alphaRatLo, alphaRatHi]
  have hhi_lt_50 : (alphaRatHi : ℝ) < 1 / 50 := by norm_num [alphaRatHi]
  obtain ⟨hP_lo, hP_hi⟩ := alphaSqDiff_sign_at_endpoints
  -- Existence in `(alphaRatLo, alphaRatHi)` by IVT on the continuous polynomial `x ↦ alphaSqPoly (x²)`:
  have hcont : Continuous (fun x : ℝ => alphaSqPoly canonicalMedium (x ^ 2)) := by
    unfold alphaSqPoly
    continuity
  have hivt := intermediate_value_Ioo (le_of_lt hlo_lt_hi) hcont.continuousOn ⟨hP_lo, hP_hi⟩
  rcases hivt with ⟨α₀, ⟨hα₀_lo, hα₀_hi⟩, hα₀_sq⟩
  have hα₀_dom : α₀ ∈ Set.Ioc 0 (Real.sqrt canonicalMedium.t20) :=
    ⟨by linarith, by linarith⟩
  have hα₀_flux_pos : 0 < alphaFlux canonicalMedium α₀ :=
    alphaFlux_pos_on_physical_domain α₀ hα₀_dom.1 hα₀_dom.2
  have hα₀_eq : alphaFlux canonicalMedium α₀ = canonicalMedium.beta := by
    have hsq_eq : (alphaFlux canonicalMedium α₀) ^ 2 = canonicalMedium.beta ^ 2 := by
      rw [alphaFlux_sq_eq_poly canonicalMedium α₀ (by nlinarith only [hα₀_dom.1, hα₀_hi, hhi_lt_50])]
      exact hα₀_sq
    nlinarith only [hsq_eq, hα₀_flux_pos, hbeta_lo]
  -- Uniqueness across all of `(0, √t₂₀]`:
  have huniq : ∀ y, (y ∈ Set.Ioc 0 (Real.sqrt canonicalMedium.t20) ∧
      alphaFlux canonicalMedium y = canonicalMedium.beta) → y = α₀ := by
    rintro y ⟨⟨hy0, hymax⟩, hy_eq⟩
    by_cases hy50 : (1 / 50 : ℝ) ≤ y
    · linarith [alphaFlux_gt_beta_above_one_fiftieth y hy50 hymax]
    · push Not at hy50
      have hy_sq : alphaSqPoly canonicalMedium (y ^ 2) = canonicalMedium.beta ^ 2 := by
        rw [← alphaFlux_sq_eq_poly canonicalMedium y (by nlinarith only [hy0, hy50]), hy_eq]
      rcases lt_trichotomy y α₀ with hlt | heq | hgt
      · have hu_lt : y ^ 2 < α₀ ^ 2 := pow_lt_pow_left₀ hlt (le_of_lt hy0) (by decide)
        have hP_lt := alphaSqPoly_strictMono_below_one_fiftieth (y ^ 2) (α₀ ^ 2)
          (sq_pos_of_pos hy0) hu_lt (by nlinarith only [hα₀_dom.1, hα₀_hi, hhi_lt_50])
        linarith only [hy_sq, hα₀_sq, hP_lt]
      · exact heq
      · have hu_gt : α₀ ^ 2 < y ^ 2 := pow_lt_pow_left₀ hgt (le_of_lt hα₀_dom.1) (by decide)
        have hP_gt := alphaSqPoly_strictMono_below_one_fiftieth (α₀ ^ 2) (y ^ 2)
          (sq_pos_of_pos hα₀_dom.1) hu_gt (by nlinarith only [hy0, hy50])
        linarith only [hy_sq, hα₀_sq, hP_gt]
  refine ⟨⟨α₀, ⟨hα₀_dom, hα₀_eq⟩, huniq⟩, ?_⟩
  intro α hdom heq
  have hsame : α = α₀ := huniq α ⟨hdom, heq⟩
  subst hsame
  refine ⟨hα₀_lo, hα₀_hi, ?_, ?_⟩
  · have h1 : (137035999084860 / 1000000000000 : ℝ) = (alphaRatHi : ℝ)⁻¹ := by
      norm_num [alphaRatHi]
    rw [h1]
    exact inv_strictAnti₀ hdom.1 hα₀_hi
  · have h2 : (137035999084862 / 1000000000000 : ℝ) = (alphaRatLo : ℝ)⁻¹ := by
      norm_num [alphaRatLo]
    rw [h2]
    exact inv_strictAnti₀ hlo_pos hα₀_lo

/-- Canonical fine-structure root `alphaCanonical` extracted from the unique physical root theorem. -/
def alphaCanonical : ℝ :=
  Classical.choose alpha_closure_exists_unique_and_15digit_bracket.1

theorem alphaCanonical_spec :
    alphaCanonical ∈ Set.Ioc 0 (Real.sqrt canonicalMedium.t20) ∧
    alphaFlux canonicalMedium alphaCanonical = canonicalMedium.beta ∧
    (alphaRatLo : ℝ) < alphaCanonical ∧ alphaCanonical < (alphaRatHi : ℝ) ∧
    (137035999084860 / 1000000000000 : ℝ) < alphaCanonical⁻¹ ∧
    alphaCanonical⁻¹ < (137035999084862 / 1000000000000 : ℝ) := by
  have hchoose := Classical.choose_spec alpha_closure_exists_unique_and_15digit_bracket.1
  have hbr := alpha_closure_exists_unique_and_15digit_bracket.2 alphaCanonical hchoose.1.1 hchoose.1.2
  exact ⟨hchoose.1.1, hchoose.1.2, hbr.1, hbr.2.1, hbr.2.2.1, hbr.2.2.2⟩

/-! ## 4. Three Running-Budget & Round-Trip Counterfactual Controls (`P_alpha_v5` Lemma 2.1 & Thm 3.2) -/

/-- Exact `QPhi` squared-flux residual for the unspent-budget control (`G = 4 t₁ + 6 t₂₀`, `-70.36 ppm`). -/
def unspentCtrlDiffQPhi (u : ℚ) : QPhi :=
  let C0q := ZPhi.toQPhi (C0_alg canonicalMedium)
  let a1q := ZPhi.toQPhi (a1_alg canonicalMedium)
  let c2q := ZPhi.toQPhi canonicalMedium.c2_alg
  let bq  := ZPhi.toQPhi canonicalMedium.beta_alg
  let uq  : QPhi := QuadElem.ofScalar u
  C0q ^ 2 * uq * (1 - uq) * a1q ^ 2 * (1 + c2q * uq) ^ 2 - bq ^ 2

/-- Exact `QPhi` squared-flux residual for the `c₂ → 0` control (`-1.65 ppm`). -/
def noC2CtrlDiffQPhi (u : ℚ) : QPhi :=
  let C0q := ZPhi.toQPhi (C0_alg canonicalMedium)
  let a1q := ZPhi.toQPhi (a1_alg canonicalMedium)
  let bq  := ZPhi.toQPhi canonicalMedium.beta_alg
  let uq  : QPhi := QuadElem.ofScalar u
  C0q ^ 2 * uq * (1 - uq) * (a1q - QuadElem.ofScalar 6 * uq) ^ 2 - bq ^ 2

/-- Exact `QPhi` squared-flux residual for the double-depletion control (`4 t₁ + 6(t₂ - x²)`, `+70.38 ppm`). -/
def doubleCtrlDiffQPhi (u a_ref_sq : ℚ) : QPhi :=
  let C0q := ZPhi.toQPhi (C0_alg canonicalMedium)
  let a1q := ZPhi.toQPhi (a1_alg canonicalMedium)
  let c2q := ZPhi.toQPhi canonicalMedium.c2_alg
  let bq  := ZPhi.toQPhi canonicalMedium.beta_alg
  let uq  : QPhi := QuadElem.ofScalar u
  C0q ^ 2 * uq * (1 - uq) * (a1q - QuadElem.ofScalar (6 * (a_ref_sq + u))) ^ 2 *
    (1 + c2q * uq) ^ 2 - bq ^ 2

/-- **Certified Counterfactual Control Brackets (`P_alpha_v5` Lemma 2.1 & Thm 3.2)**:
    Machine-checked sign changes certifying all three control shifts relative to `alphaCanonical`:
    - Unspent budget (`t₂₀` frozen): `α_unspent⁻¹ ∈ (137045642 / 10^6, 137045643 / 10^6)` (`-70.36 ppm`);
    - Omitting `c₂` (`c₂ = 0`): `α_noc2⁻¹ ∈ (137036225 / 10^6, 137036226 / 10^6)` (`-1.65 ppm`);
    - Double depletion (`t₂ - x²`): `α_double⁻¹ ∈ (137026354 / 10^6, 137026355 / 10^6)` (`+70.38 ppm`). -/
theorem running_budget_and_c2_control_certificates :
    QPhi.toReal (unspentCtrlDiffQPhi ((1000000 / 137045643 : ℚ) ^ 2)) < 0 ∧
    0 < QPhi.toReal (unspentCtrlDiffQPhi ((1000000 / 137045642 : ℚ) ^ 2)) ∧
    QPhi.toReal (noC2CtrlDiffQPhi ((1000000 / 137036226 : ℚ) ^ 2)) < 0 ∧
    0 < QPhi.toReal (noC2CtrlDiffQPhi ((1000000 / 137036225 : ℚ) ^ 2)) ∧
    QPhi.toReal (doubleCtrlDiffQPhi ((1000000 / 137026355 : ℚ) ^ 2) (alphaRatLo ^ 2)) < 0 ∧
    0 < QPhi.toReal (doubleCtrlDiffQPhi ((1000000 / 137026354 : ℚ) ^ 2) (alphaRatHi ^ 2)) := by
  have h1 : 0 < QPhi.toReal (-unspentCtrlDiffQPhi ((1000000 / 137045643 : ℚ) ^ 2)) := by
    apply QPhi.toReal_pos_of_rat_bounds <;>
      · unfold unspentCtrlDiffQPhi
        rw [C0_alg_canonical, a1_alg_canonical, c2_alg_canonical, beta_alg_canonical]
        norm_num [ZPhi.toQPhi, QuadElem.ofScalar, goldenInst, pow_two, phiRatLo, phiRatHi]
  have h2 : 0 < QPhi.toReal (unspentCtrlDiffQPhi ((1000000 / 137045642 : ℚ) ^ 2)) := by
    apply QPhi.toReal_pos_of_rat_bounds <;>
      · unfold unspentCtrlDiffQPhi
        rw [C0_alg_canonical, a1_alg_canonical, c2_alg_canonical, beta_alg_canonical]
        norm_num [ZPhi.toQPhi, QuadElem.ofScalar, goldenInst, pow_two, phiRatLo, phiRatHi]
  have h3 : 0 < QPhi.toReal (-noC2CtrlDiffQPhi ((1000000 / 137036226 : ℚ) ^ 2)) := by
    apply QPhi.toReal_pos_of_rat_bounds <;>
      · unfold noC2CtrlDiffQPhi
        rw [C0_alg_canonical, a1_alg_canonical, beta_alg_canonical]
        norm_num [ZPhi.toQPhi, QuadElem.ofScalar, goldenInst, pow_two, phiRatLo, phiRatHi]
  have h4 : 0 < QPhi.toReal (noC2CtrlDiffQPhi ((1000000 / 137036225 : ℚ) ^ 2)) := by
    apply QPhi.toReal_pos_of_rat_bounds <;>
      · unfold noC2CtrlDiffQPhi
        rw [C0_alg_canonical, a1_alg_canonical, beta_alg_canonical]
        norm_num [ZPhi.toQPhi, QuadElem.ofScalar, goldenInst, pow_two, phiRatLo, phiRatHi]
  have h5 : 0 < QPhi.toReal (-doubleCtrlDiffQPhi ((1000000 / 137026355 : ℚ) ^ 2) (alphaRatLo ^ 2)) := by
    apply QPhi.toReal_pos_of_rat_bounds <;>
      · unfold doubleCtrlDiffQPhi
        rw [C0_alg_canonical, a1_alg_canonical, c2_alg_canonical, beta_alg_canonical]
        norm_num [alphaRatLo, ZPhi.toQPhi, QuadElem.ofScalar, goldenInst, pow_two, phiRatLo, phiRatHi]
  have h6 : 0 < QPhi.toReal (doubleCtrlDiffQPhi ((1000000 / 137026354 : ℚ) ^ 2) (alphaRatHi ^ 2)) := by
    apply QPhi.toReal_pos_of_rat_bounds <;>
      · unfold doubleCtrlDiffQPhi
        rw [C0_alg_canonical, a1_alg_canonical, c2_alg_canonical, beta_alg_canonical]
        norm_num [alphaRatHi, ZPhi.toQPhi, QuadElem.ofScalar, goldenInst, pow_two, phiRatLo, phiRatHi]
  rw [map_neg] at h1 h3 h5
  exact ⟨by linarith, h2, by linarith, h4, by linarith, h6⟩

/-- **Eight-Digit Certified Rational Enclosure of the Layer-1 `g_clean` Root (`P_alpha_v5` §3)**:
    Before the second-order round-trip dressing `c₂`, the clean four-primitive Layer-1 balance
    `g_clean(x₁) = β` (`c₂ = 0`) crosses `0` strictly inside `x₁⁻¹ ∈ (137.0362252, 137.0362253)`. -/
theorem alpha_layer1_gclean_eight_digit_bracket :
    QPhi.toReal (noC2CtrlDiffQPhi ((10000000 / 1370362253 : ℚ) ^ 2)) < 0 ∧
    0 < QPhi.toReal (noC2CtrlDiffQPhi ((10000000 / 1370362252 : ℚ) ^ 2)) := by
  have h1 : 0 < QPhi.toReal (-noC2CtrlDiffQPhi ((10000000 / 1370362253 : ℚ) ^ 2)) := by
    apply QPhi.toReal_pos_of_rat_bounds <;>
      · unfold noC2CtrlDiffQPhi
        rw [C0_alg_canonical, a1_alg_canonical, beta_alg_canonical]
        norm_num [ZPhi.toQPhi, QuadElem.ofScalar, goldenInst, pow_two, phiRatLo, phiRatHi]
  have h2 : 0 < QPhi.toReal (noC2CtrlDiffQPhi ((10000000 / 1370362252 : ℚ) ^ 2)) := by
    apply QPhi.toReal_pos_of_rat_bounds <;>
      · unfold noC2CtrlDiffQPhi
        rw [C0_alg_canonical, a1_alg_canonical, beta_alg_canonical]
        norm_num [ZPhi.toQPhi, QuadElem.ofScalar, goldenInst, pow_two, phiRatLo, phiRatHi]
  rw [map_neg] at h1
  exact ⟨by linarith, h2⟩

/-! ## 5. Global Uniqueness and 12-Digit Rational Enclosure of the Sextic Conversion Front `u_c` -/

/-- Exact sextic conversion polynomial `u⁶ - t₁ u² - t₂(α)` locating `Σ = {D = 1}` (`P_alpha_v5` Eq. `(7)`). -/
def conversionSextic (L : GoldenCosseratLagrangian) (α u : ℝ) : ℝ :=
  u ^ 6 - L.t1 * u ^ 2 - runningT2 L α

/-- Lower 12-digit rational bound on `u_c = R_Σ / a₀`. -/
def ucRatLo : ℚ := 999988272828 / 1000000000000

/-- Upper 12-digit rational bound on `u_c = R_Σ / a₀`. -/
def ucRatHi : ℚ := 999988272829 / 1000000000000

/-- Exact `QPhi` evaluation helper for `u⁶ + a² - t₁ u² - t₂₀`. -/
def sexticCertQPhi (u a : ℚ) : QPhi :=
  QuadElem.ofScalar (u ^ 6 + a ^ 2) -
    QuadElem.ofScalar (u ^ 2) * ZPhi.toQPhi canonicalMedium.t1_alg -
    ZPhi.toQPhi canonicalMedium.t20_alg

theorem sexticCertQPhi_toReal (u a : ℚ) :
    QPhi.toReal (sexticCertQPhi u a) =
      (u : ℝ) ^ 6 - canonicalMedium.t1 * (u : ℝ) ^ 2 - (canonicalMedium.t20 - (a : ℝ) ^ 2) := by
  unfold sexticCertQPhi GoldenCosseratLagrangian.t1 GoldenCosseratLagrangian.t20
  simp only [map_sub, map_mul, toReal_ZPhi_toQPhi, QuadElem.ofScalar, QPhi.toReal_mk,
    Rat.cast_add, Rat.cast_pow]
  ring

/-- **Sextic Conversion Front Uniqueness & 12-Digit Enclosure (`P_alpha_v5` §3.3)**:
    (1) `conversionSextic canonicalMedium alphaCanonical u = 0` has a UNIQUE positive root `u_c ∈ (0, ∞)`;
    (2) `u_c` lies strictly inside `(999988272828 / 10^12, 999988272829 / 10^12)` (i.e. `u_c < 1`,
        inward from the Bohr reference sphere `u_r = 1` by `1 - u_c ≈ 1.1727 × 10⁻⁵`,
        corresponding to `0.6205752 fm` inward from `a₀ = 52917.721 fm`, NOT nuclear `0.62 fm`!). -/
theorem conversion_sextic_exists_unique_and_bracket :
    (∃! u_c : ℝ, 0 < u_c ∧ conversionSextic canonicalMedium alphaCanonical u_c = 0) ∧
    (∀ u_c : ℝ, 0 < u_c → conversionSextic canonicalMedium alphaCanonical u_c = 0 →
      (ucRatLo : ℝ) < u_c ∧ u_c < (ucRatHi : ℝ) ∧ u_c < 1) := by
  obtain ⟨ht1_lo, _, ht20_lo, _, _, _, _, _, _, _, _, _⟩ := canonicalMedium_param_bounds
  obtain ⟨hα_dom, _, hα_lo, hα_hi, _, _⟩ := alphaCanonical_spec
  have ht2_pos : 0 < runningT2 canonicalMedium alphaCanonical := by
    unfold runningT2
    have hα_lt : alphaCanonical < 1 / 100 := by
      have : (alphaRatHi : ℝ) < 1 / 100 := by norm_num [alphaRatHi]
      linarith
    have hα2 : alphaCanonical ^ 2 < (1 / 100 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hα_lt (le_of_lt hα_dom.1) (by decide)
    linarith
  -- Certify `conversionSextic u_lo < 0 < conversionSextic u_hi`:
  have hcert_lo : 0 < QPhi.toReal (-sexticCertQPhi ucRatLo alphaRatHi) := by
    apply QPhi.toReal_pos_of_rat_bounds <;>
      · unfold sexticCertQPhi
        rw [t1_alg_canonical, t20_alg_canonical]
        norm_num [ucRatLo, alphaRatHi, ZPhi.toQPhi, QuadElem.ofScalar, goldenInst, phiRatLo, phiRatHi]
  have hcert_hi : 0 < QPhi.toReal (sexticCertQPhi ucRatHi alphaRatLo) := by
    apply QPhi.toReal_pos_of_rat_bounds <;>
      · unfold sexticCertQPhi
        rw [t1_alg_canonical, t20_alg_canonical]
        norm_num [ucRatHi, alphaRatLo, ZPhi.toQPhi, QuadElem.ofScalar, goldenInst, phiRatLo, phiRatHi]
  rw [map_neg, sexticCertQPhi_toReal] at hcert_lo
  rw [sexticCertQPhi_toReal] at hcert_hi
  have hα2_hi : alphaCanonical ^ 2 < (alphaRatHi : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hα_hi (le_of_lt hα_dom.1) (by decide)
  have hα2_lo : (alphaRatLo : ℝ) ^ 2 < alphaCanonical ^ 2 :=
    pow_lt_pow_left₀ hα_lo (by norm_num [alphaRatLo]) (by decide)
  have hS_lo : conversionSextic canonicalMedium alphaCanonical (ucRatLo : ℝ) < 0 := by
    unfold conversionSextic runningT2; linarith
  have hS_hi : 0 < conversionSextic canonicalMedium alphaCanonical (ucRatHi : ℝ) := by
    unfold conversionSextic runningT2; linarith
  have hu_lt : (ucRatLo : ℝ) < (ucRatHi : ℝ) := by norm_num [ucRatLo, ucRatHi]
  have hcont : Continuous (conversionSextic canonicalMedium alphaCanonical) := by
    unfold conversionSextic runningT2; continuity
  rcases intermediate_value_Ioo (le_of_lt hu_lt) hcont.continuousOn ⟨hS_lo, hS_hi⟩ with
    ⟨u₀, ⟨hu₀_lo, hu₀_hi⟩, hu₀_eq⟩
  have hu₀_pos : 0 < u₀ := by
    have : (0 : ℝ) < (ucRatLo : ℝ) := by norm_num [ucRatLo]
    linarith
  -- Global uniqueness on `u > 0` via strict antitone decay of `D(u) = t₁ / u⁴ + t₂ / u⁶`:
  have hD_iff : ∀ u : ℝ, 0 < u →
      (conversionSextic canonicalMedium alphaCanonical u = 0 ↔
        deficitProfile canonicalMedium u alphaCanonical = 1) := by
    intro u hu
    have hu0 : u ≠ 0 := ne_of_gt hu
    unfold conversionSextic deficitProfile
    constructor <;> intro h
    · field_simp [hu0]; linarith
    · field_simp [hu0] at h; linarith
  have hD_strictAnti : ∀ a b : ℝ, 0 < a → a < b →
      deficitProfile canonicalMedium b alphaCanonical <
        deficitProfile canonicalMedium a alphaCanonical := by
    intro a b ha hab
    unfold deficitProfile
    have h4 : a ^ 4 < b ^ 4 := pow_lt_pow_left₀ hab (le_of_lt ha) (by decide)
    have h6 : a ^ 6 < b ^ 6 := pow_lt_pow_left₀ hab (le_of_lt ha) (by decide)
    have hd4 : canonicalMedium.t1 / b ^ 4 < canonicalMedium.t1 / a ^ 4 :=
      div_lt_div_of_pos_left (by linarith) (pow_pos ha 4) h4
    have hd6 : runningT2 canonicalMedium alphaCanonical / b ^ 6 <
        runningT2 canonicalMedium alphaCanonical / a ^ 6 :=
      div_lt_div_of_pos_left ht2_pos (pow_pos ha 6) h6
    linarith
  have huniq : ∀ y : ℝ, (0 < y ∧ conversionSextic canonicalMedium alphaCanonical y = 0) → y = u₀ := by
    rintro y ⟨hy_pos, hy_eq⟩
    have hDy : deficitProfile canonicalMedium y alphaCanonical = 1 := (hD_iff y hy_pos).mp hy_eq
    have hDu₀ : deficitProfile canonicalMedium u₀ alphaCanonical = 1 := (hD_iff u₀ hu₀_pos).mp hu₀_eq
    rcases lt_trichotomy y u₀ with hlt | heq | hgt
    · linarith [hD_strictAnti y u₀ hy_pos hlt]
    · exact heq
    · linarith [hD_strictAnti u₀ y hu₀_pos hgt]
  refine ⟨⟨u₀, ⟨hu₀_pos, hu₀_eq⟩, huniq⟩, ?_⟩
  intro u_c hpos heq
  have hsame : u_c = u₀ := huniq u_c ⟨hpos, heq⟩
  subst hsame
  have hhi_lt1 : (ucRatHi : ℝ) < 1 := by norm_num [ucRatHi]
  exact ⟨hu₀_lo, hu₀_hi, by linarith⟩

end

end NeoclassicalInterlock

end
