module

/-
  NeoclassicalInterlock/M08_BoundaryHopfAndGauge.lean

  Surface Hopf Two-Port Mechanics, Standard Model Z₆ Center Hypercharge Lock,
  Single-Core Triad String Tension, and Degree-35 Bernstein Proton Ring Passage Certificate
  (`P_boundary_mechanics_v2`, `P_gauge_v3`, `P_meta_wheelwork_v2`)
  consuming `GoldenCosseratLagrangian`, `M04_WholeResponseSchur`, and `M06_AlphaAndConversion`:
  - Two-port Hopf stiffness `K = [[κ_H, -h], [-h, m_H² + b + T_H k²]]`, exact rank-1 pole inverse,
    and 4-part `Scalar2x2Response` Schur susceptibility `χ(k) = Π₀ / (1 + ξ² k²)` (`36/23` & `6/5` witness).
  - Rank-3 Penrose-aligned Hopf equivalence (`375 T_H + 136 c₆ = 0`, `8 h + 3 u = 0`, `225 T_H + 34 h = 0`
    [`10 T_H + (68/45) h = 0`]), doubled counterfeit `(17u/150, -5u/16, -3u/8)` rejection, finite-`k`
    inverse-susceptibility slope `272 / 675 ≠ 544 / 675`, and 4-sign paired mixed-lever extraction.
  - Universal single-face golden softening `Π(0,0) / κ_H = φ⁻² = (2, -1)` in `ZPhi` and `ℝ`, plus
    strict independent-copy ceiling `α_A Π₀ / (a_bare + α_A κ_H) < φ⁻² < 1` (`a_bare > 0`), proving
    that galactic criticality `s → 1` requires collective inter-face softening.
  - Gauge sector: endpoint `det(ω₃ I₃) = 1` vs. nonzero common `U(1)` phase counterexample,
    Standard Model `ℤ₆` center hypercharge lock `t/3 + d/2 + Y ∈ ℤ` across all 9 SM multiplets,
    15-hinge icosahedral spin-singlet/triplet isotropy `(1/15) ∑ n_a n_aᵀ = (1/3) I₃`, and quadratic
    occupancy polarization `D[u + v] = D[u] + D[v] + 2 B(u, v)` (`D[2u] = 4 D[u]`).
  - Certified 8-digit rational enclosure `Real.log φ ∈ (48121182 / 10^8, 48121183 / 10^8)` and
    single-core triad string-tension enclosure `√T_nat ∈ (42608 / 100, 42609 / 100) ⊂ [420, 465]` MeV.
  - Proton ring passage threshold `3125 R_c⁴ = 1728 π²` (`R_c ∈ (152843 / 10^5, 152845 / 10^5)`):
    exact on-axis SOS inequality + constructive pure-integer degree-35 Bernstein positivity certificate
    (`N = 18`) + two-shell nucleon electromagnetic matrix inversion.
-/

public import NeoclassicalInterlock.M06_AlphaAndConversion
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace NeoclassicalInterlock

open Matrix

/-! ## 1. Three-Tier Shear Tower Coordinates in `ZPhi` (Consumed Across Hadronic & Gravity Sectors) -/

/-- Tier-1 structural head `λ₁ = 2(1 - φ⁻⁸) = (-66, 42)` in `ℤ[φ]`. -/
def lam1Z : ZPhi := 2 * (1 - betaZ)

/-- Tier-2 blind capture eigenvalue `λ₂ = λ₁ + 4 φ⁻¹⁴ + φ⁻¹⁹ = (-4391, 2715)` in `ℤ[φ]`. -/
def lam2Z : ZPhi := lam1Z + 4 * phiInvZ ^ 14 + phiInvZ ^ 19

/-- Tier-3 seven-rule boundary-return walk eigenvalue `λ₃ = λ₂ + 2 φ⁻²⁸ + 2 φ⁻³⁴ + 2 φ⁻⁴¹ + φ⁻⁴⁵ = (-2352661498, 1454024771)`. -/
def lam3Z : ZPhi :=
  lam2Z + 2 * phiInvZ ^ 28 + 2 * phiInvZ ^ 34 + 2 * phiInvZ ^ 41 + phiInvZ ^ 45

theorem shear_tier_coords_and_invariants :
    lam1Z = ⟨-66, 42⟩ ∧
    lam2Z = ⟨-4391, 2715⟩ ∧
    lam3Z = ⟨-2352661498, 1454024771⟩ ∧
    QuadElem.tr lam3Z = -3251298225 ∧
    QuadElem.norm lam3Z = -6379965395 := by
  decide

/-! ## 2. Two-Port Surface Hopf Matrix, Rank-3 Syzygies & Single-Face `φ⁻²` Softening -/

noncomputable section

/-- **Four-Part Schur Susceptibility Return of the Surface Hopf Phase (`P_boundary_mechanics_v2`,
    `Boundary_Matched_Gravity_v10` Eq. `(23)–(24)`)**:
    Eliminating tangential Hopf swirl `ψ_k` from `K_∂(k) = [[κ_H, -κ_H λ_H], [-κ_H λ_H, m_H² + κ_H λ_H² + T_H k²]]`
    via `Scalar2x2Response.eliminateSecond` updates all four bordered blocks `(S, s_e, q_e, d_e)` with
    `S(k) = κ_H - χ(k)` and `χ(k) = Π₀ / (1 + ξ² k²)` (witness `(2, 3, 5, 7) ⇒ χ(0) = 36/23, χ(1) = 6/5`). -/
theorem hopf_two_port_schur_susceptibility (κ_H lam_H mH2 T_H k s0 s1 q0 q1 d : ℝ)
    (hmH : 0 < mH2) (hκ : 0 < κ_H) (hTH : 0 ≤ T_H) :
    let h := κ_H * lam_H
    let b := κ_H * lam_H ^ 2
    let a11 := mH2 + b + T_H * k ^ 2
    let W : Scalar2x2Response ℝ := ⟨κ_H, -h, -h, a11, s0, s1, q0, q1, d⟩
    let Pi0 := h ^ 2 / (mH2 + b)
    let ξ2 := T_H / (mH2 + b)
    let χk := h ^ 2 / a11
    0 < a11 ∧
    (W.eliminateSecond a11⁻¹).1 = κ_H - χk ∧
    (W.eliminateSecond a11⁻¹).2.2.2 = d + q1 * a11⁻¹ * s1 ∧
    χk = Pi0 / (1 + ξ2 * k ^ 2) ∧
    ((2 * 3 : ℚ) ^ 2 / (5 + 2 * 3 ^ 2 + 7 * 0 ^ 2) = 36 / 23 ∧
     (2 * 3 : ℚ) ^ 2 / (5 + 2 * 3 ^ 2 + 7 * 1 ^ 2) = 6 / 5) := by
  intro h b a11 W Pi0 ξ2 χk
  have hb : 0 ≤ b := mul_nonneg (le_of_lt hκ) (sq_nonneg lam_H)
  have hmHb : 0 < mH2 + b := by linarith
  have ha11 : 0 < a11 := add_pos_of_pos_of_nonneg hmHb (mul_nonneg hTH (sq_nonneg k))
  have ha11_ne : a11 ≠ 0 := ne_of_gt ha11
  have hmHb_ne : mH2 + b ≠ 0 := ne_of_gt hmHb
  refine ⟨ha11, ?_, rfl, ?_, by norm_num⟩
  · dsimp only [W, Scalar2x2Response.eliminateSecond, χk]
    field_simp [ha11_ne]
  · dsimp only [χk, Pi0, ξ2, a11]
    field_simp [ha11_ne, hmHb_ne]

/-- **Rank-3 Penrose-Aligned Hopf Syzygies, Doubled Counterfeit Rejection, Finite-`k` Slope `272/675`,
    and Four-Sign Paired Mixed-Lever Extraction (`P_boundary_mechanics_v2` §3)**:
    Inheriting `(17 / 300)` directly from `canonicalMedium.ell_c_sq_eq` (`b_cell = 1`):
    (1) `375 T_H + 136 c₆ = 0 ∧ 8 h + 3 u = 0 ∧ 225 T_H + 34 h = 0` holds iff
        `(T_H, c₆, h) = ((17/300) u, -(5/32) u, -(3/8) u)` (`10 T_H + (68/45) h = 0` with `S₆(f) = 68/45`);
    (2) The doubled static counterfeit `(17u/150, -5u/16, -3u/8)` satisfies the first two syzygies
        yet fails the third (`51 u / 4 ≠ 0`) and doubles the finite-`k` inverse-susceptibility slope
        from `(272 / 675) / u` to `(544 / 675) / u`;
    (3) Four-sign paired energy probing `[W(x,y) - W(x,-y) - W(-x,y) + W(-x,-y)] / (4 x y) = -h`
        isolates the signed lever `-h` free of diagonal quadratic and linear background drifts. -/
theorem aligned_hopf_rank3_and_finite_k_discrimination (T_H c_6 h u M_static k : ℝ) :
    canonicalMedium.ell_c_sq = 17 / 300 ∧
    ((375 * T_H + 136 * c_6 = 0 ∧ 8 * h + 3 * u = 0 ∧ 225 * T_H + 34 * h = 0) ↔
      (T_H = (17 / 300) * u ∧ c_6 = -(5 / 32) * u ∧ h = -(3 / 8) * u)) ∧
    (10 * ((17 / 300 : ℝ) * u) + (-(3 / 8 : ℝ) * u) * (68 / 45) = 0) ∧
    (u ≠ 0 →
      375 * (17 * u / 150) + 136 * (-5 * u / 16) = 0 ∧
      8 * (-3 * u / 8) + 3 * u = 0 ∧
      225 * (17 * u / 150) + 34 * (-3 * u / 8) ≠ 0) ∧
    (u ≠ 0 → k ≠ 0 →
      let h_al := -(3 / 8 : ℝ) * u
      let T_al := (17 / 300 : ℝ) * u
      let T_db := (17 / 150 : ℝ) * u
      ((M_static + T_al * k ^ 2) / h_al ^ 2 - M_static / h_al ^ 2) / k ^ 2 = (272 / 675) / u ∧
      ((M_static + T_db * k ^ 2) / h_al ^ 2 - M_static / h_al ^ 2) / k ^ 2 = (544 / 675) / u ∧
      (M_static + T_al * k ^ 2) / h_al ^ 2 ≠ (M_static + T_db * k ^ 2) / h_al ^ 2) ∧
    (∀ a c e0 e1 e2 x y : ℝ, x ≠ 0 → y ≠ 0 →
      let W := fun p q : ℝ => (1 / 2 : ℝ) * a * p ^ 2 + (1 / 2 : ℝ) * c * q ^ 2 - h * p * q +
        e0 + e1 * p + e2 * q
      (W x y - W x (-y) - W (-x) y + W (-x) (-y)) / (4 * x * y) = -h) := by
  have hell : canonicalMedium.ell_c_sq = 17 / 300 := by
    have h1 := canonicalMedium.ell_c_sq_eq
    have hb1 : canonicalMedium.b_cell = 1 := rfl
    rw [hb1] at h1; linarith
  refine ⟨hell, ?_, by ring, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨e1, e2, e3⟩
      have hT : T_H = (17 / 300) * u := by linear_combination (1 / 225) * e3 - (17 / 900) * e2
      refine ⟨hT, ?_, ?_⟩
      · linear_combination (1 / 136) * e1 - (375 / 136) * hT
      · linear_combination (1 / 8) * e2
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨by ring, by ring, by ring⟩
  · intro hu
    refine ⟨by ring, by ring, ?_⟩
    intro hbad
    apply hu
    linear_combination (4 / 51) * hbad
  · intro hu hk
    dsimp only
    have hh0 : (-(3 / 8 : ℝ) * u) ≠ 0 := mul_ne_zero (by norm_num) hu
    have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
    refine ⟨?_, ?_, ?_⟩
    · field_simp [hh0, hu, hk2]; ring
    · field_simp [hh0, hu, hk2]; ring
    · intro heq
      have hdiff : ((M_static + (17 / 150 : ℝ) * u * k ^ 2) / (-(3 / 8 : ℝ) * u) ^ 2) -
          ((M_static + (17 / 300 : ℝ) * u * k ^ 2) / (-(3 / 8 : ℝ) * u) ^ 2) = 0 :=
        sub_eq_zero.mpr heq.symm
      have hval : ((M_static + (17 / 150 : ℝ) * u * k ^ 2) / (-(3 / 8 : ℝ) * u) ^ 2) -
          ((M_static + (17 / 300 : ℝ) * u * k ^ 2) / (-(3 / 8 : ℝ) * u) ^ 2) =
          ((272 / 675 : ℝ) * k ^ 2) / u := by
        field_simp [hh0, hu]; ring
      rw [hval] at hdiff
      exact (div_ne_zero (mul_ne_zero (by norm_num) hk2) hu) hdiff
  · intro a c e0 e1 e2 x y hx hy
    dsimp only
    field_simp [hx, hy]; ring

/-- **Universal Single-Face Golden Softening `Π(0,0) / κ_H = φ⁻²` & Independent-Copy Criticality No-Go
    (`P_boundary_mechanics_v2` §3, `Boundary_Matched_Gravity_v10` §5)**:
    (1) In `ZPhi`, `r = (-1, 1) = φ⁻¹` and `s = (2, -1) = φ⁻²` obey `r² + r = 1`, `s (1 + r) = r`, `1 - s = r`;
    (2) Over `ℝ`, for any `m_H² > 0` and `κ_H > 0` with `b = φ⁻¹ m_H²`, static softening `Π₀ / κ_H = b / (m_H² + b)`
        equals `φ⁻¹ ^ 2 = 2 - φ < 1` and `(κ_H - Π₀) / κ_H = φ⁻¹`;
    (3) Coupling an arbitrary positive density `α_A > 0` of independent clamped faces to bare bulk stiffness
        `a_bare > 0` yields `s = α_A Π₀ / (a_bare + α_A κ_H) < φ⁻¹ ^ 2 < 1` (never `1`!). -/
theorem single_face_golden_softening_and_copy_ceiling
    (mH2 κ_H a_bare α_A : ℝ) (hmH : 0 < mH2) (hκ : 0 < κ_H) (ha : 0 < a_bare) (hαA : 0 < α_A) :
    let rZ : ZPhi := phiInvZ
    let sZ : ZPhi := phiInvZ ^ 2
    let b := φ⁻¹ * mH2
    let Pi0 := κ_H * b / (mH2 + b)
    (rZ = ⟨-1, 1⟩ ∧ sZ = ⟨2, -1⟩ ∧ rZ ^ 2 + rZ = 1 ∧ sZ * (1 + rZ) = rZ ∧ 1 - sZ = rZ) ∧
    Pi0 / κ_H = φ⁻¹ ^ 2 ∧
    φ⁻¹ ^ 2 = 2 - φ ∧
    (κ_H - Pi0) / κ_H = φ⁻¹ ∧
    (α_A * Pi0) / (a_bare + α_A * κ_H) < φ⁻¹ ^ 2 ∧
    φ⁻¹ ^ 2 < 1 := by
  intro rZ sZ b Pi0
  have hZ : rZ = ⟨-1, 1⟩ ∧ sZ = ⟨2, -1⟩ ∧ rZ ^ 2 + rZ = 1 ∧ sZ * (1 + rZ) = rZ ∧ 1 - sZ = rZ := by
    decide
  have hφinv_pos : 0 < φ⁻¹ := inv_pos.mpr φ_pos
  have hb_pos : 0 < b := mul_pos hφinv_pos hmH
  have hden : 0 < mH2 + b := add_pos hmH hb_pos
  have hden_ne : mH2 + b ≠ 0 := ne_of_gt hden
  have hκ_ne : κ_H ≠ 0 := ne_of_gt hκ
  have hφ_ne : φ ≠ 0 := φ_ne_zero
  have hφinv2 : φ⁻¹ ^ 2 = 2 - φ := by
    rw [φ_inv_eq_sub_one]; nlinarith [φ_sq]
  have hratio : Pi0 / κ_H = φ⁻¹ ^ 2 := by
    dsimp only [Pi0, b]
    have h1 : 1 + φ⁻¹ = φ := by linarith [φ_inv_eq_sub_one]
    have hm_ne : mH2 ≠ 0 := ne_of_gt hmH
    calc (κ_H * (φ⁻¹ * mH2) / (mH2 + φ⁻¹ * mH2)) / κ_H
        = φ⁻¹ / (1 + φ⁻¹) := by field_simp [hκ_ne, hden_ne, hm_ne]
      _ = φ⁻¹ / φ := by rw [h1]
      _ = φ⁻¹ ^ 2 := by field_simp [hφ_ne]
  have hrem : (κ_H - Pi0) / κ_H = φ⁻¹ := by
    have h1 : (κ_H - Pi0) / κ_H = 1 - Pi0 / κ_H := by field_simp [hκ_ne]
    rw [h1, hratio, hφinv2, φ_inv_eq_sub_one]; ring
  have hPi0_eq : Pi0 = κ_H * φ⁻¹ ^ 2 := by
    have := (div_eq_iff hκ_ne).mp hratio
    linarith
  have hceil : (α_A * Pi0) / (a_bare + α_A * κ_H) < φ⁻¹ ^ 2 := by
    have htot_pos : 0 < a_bare + α_A * κ_H := add_pos ha (mul_pos hαA hκ)
    rw [div_lt_iff₀ htot_pos, hPi0_eq]
    have hφ2_pos : 0 < φ⁻¹ ^ 2 := sq_pos_of_pos hφinv_pos
    nlinarith [mul_pos ha hφ2_pos]
  have hlt1 : φ⁻¹ ^ 2 < 1 := by
    rw [hφinv2]; linarith [φ_gt_one]
  exact ⟨hZ, hratio, hφinv2, hrem, hceil, hlt1⟩

end

/-! ## 3. Gauge Sector: Endpoint vs. Pathwise `SU(3)`, SM `ℤ₆` Hypercharge Lock & 15-Hinge Singlet -/

/-- Eisenstein integer carrier `ℤ[ω₃]` (`ω₃² = -ω₃ - 1`, `ω₃³ = 1`, `ω₃ ≠ 1`). -/
def eisensteinInst : QuadInstance ℤ := ⟨-1, -1⟩

/-- **Endpoint `det = 1` vs. Pathwise `Tr H = 0` Counterexample (`P_gauge_v3` §1)**:
    In `ℤ[ω₃]` (`ω₃ = ⟨0, 1⟩`, `ω₃³ = 1, ω₃ ≠ 1`), the scalar `U(1)` center matrix `ω₃ • I₃`
    satisfies `det(ω₃ • I₃) = 1`, proving that endpoint `det U = 1` alone admits nonzero common
    phase winding unless pathwise tracelessness `Tr H(t) = 0` is enforced continuously. -/
theorem endpoint_det_one_does_not_exclude_common_phase :
    let ω3 : QuadElem ℤ eisensteinInst := QuadElem.gen
    let U3 : Matrix (Fin 3) (Fin 3) (QuadElem ℤ eisensteinInst) :=
      !![ω3, 0, 0; 0, ω3, 0; 0, 0, ω3]
    ω3 ≠ 1 ∧ ω3 ^ 3 = 1 ∧ U3.det = 1 := by
  refine ⟨by decide, by decide, ?_⟩
  have hdet : (!![QuadElem.gen, (0 : QuadElem ℤ eisensteinInst), 0;
                  0, QuadElem.gen, 0;
                  0, 0, QuadElem.gen] : Matrix (Fin 3) (Fin 3) (QuadElem ℤ eisensteinInst)).det =
              (QuadElem.gen : QuadElem ℤ eisensteinInst) ^ 3 := by
    simp [Matrix.det_fin_three, pow_three]; ring
  rw [hdet]
  decide

/-- Standard Model representation quantum numbers `(t, d, 6 Y)` (`t ∈ {0,1,2}` `SU(3)` triality,
    `d ∈ {0,1}` `SU(2)` duplicity, and `sixY = 6 Y ∈ ℤ`). -/
structure SMMultiplet where
  name : String
  t    : ℤ
  d    : ℤ
  sixY : ℤ
  deriving DecidableEq, Repr

/-- Complete 9-multiplet Standard Model chiral fermion, Higgs, and gauge boson table (`P_gauge_v3` §2). -/
def standardModelMultiplets : List SMMultiplet :=
  [ ⟨"Q_L", 1, 1,  1⟩,   -- (3, 2)_{+1/6}
    ⟨"u_R", 1, 0,  4⟩,   -- (3, 1)_{+2/3}
    ⟨"d_R", 1, 0, -2⟩,   -- (3, 1)_{-1/3}
    ⟨"L_L", 0, 1, -3⟩,   -- (1, 2)_{-1/2}
    ⟨"e_R", 0, 0, -6⟩,   -- (1, 1)_{-1}
    ⟨"nu_R", 0, 0, 0⟩,   -- (1, 1)_{0}
    ⟨"H",   0, 1,  3⟩,   -- (1, 2)_{+1/2}
    ⟨"G_mu", 0, 0, 0⟩,   -- (8, 1)_{0} (adjoint triality 0)
    ⟨"W_mu", 0, 0, 0⟩ ]  -- (1, 3)_{0} (adjoint duplicity 0)

/-- **Standard Model `ℤ₆` Center Hypercharge Lock (`P_gauge_v3` Theorem 2.1)**:
    Every multiplet in the Standard Model satisfies the faithful `SU(3) × SU(2) × U(1) / ℤ₆`
    center triviality congruence `2 t + 3 d + 6 Y ≡ 0 (mod 6)` (`t/3 + d/2 + Y ∈ ℤ`), uniquely
    locking fractional hypercharge `Y mod 1` from `(t mod 3, d mod 2)`. -/
theorem standard_model_Z6_hypercharge_lock :
    (standardModelMultiplets.all fun m => (2 * m.t + 3 * m.d + m.sixY) % 6 == 0) = true ∧
    (∀ t d sixY1 sixY2 : ℤ,
      (2 * t + 3 * d + sixY1) % 6 = 0 →
      (2 * t + 3 * d + sixY2) % 6 = 0 →
      (sixY1 - sixY2) % 6 = 0) := by
  refine ⟨by decide, ?_⟩
  intro t d y1 y2 h1 h2
  omega

/-- Twice the 15 icosahedral two-fold hinge unit axes in `ZPhi³` (`|2 n_a|² = 4` for all `15` axes). -/
def twoTimesHingeAxesQPhi : List (ZPhi × ZPhi × ZPhi) :=
  let p : ZPhi := ⟨0, 1⟩       -- φ
  let q : ZPhi := ⟨-1, 1⟩      -- φ⁻¹ = φ - 1
  let o : ZPhi := ⟨1, 0⟩       -- 1
  let z : ZPhi := ⟨0, 0⟩       -- 0
  [ (⟨2, 0⟩, z, z), (z, ⟨2, 0⟩, z), (z, z, ⟨2, 0⟩),
    (p, q, o), (p, -q, -o), (-p, q, -o), (-p, -q, o),
    (o, p, q), (-o, p, -q), (-o, -p, q), (o, -p, -q),
    (q, o, p), (-q, -o, p), (q, -o, -p), (-q, o, -p) ]

/-- **15-Hinge Icosahedral Isotropic Frame & Zero-Strain Spin-Singlet Selection (`P_gauge_v3`, `P_bridge_v2`)**:
    (1) All 15 icosahedral hinge vectors have unit norm (`|2 n_a|² = 4`) and isotropic second-moment tensor
        `∑_{a=1}^{15} (2 n_{a,i})(2 n_{a,j}) = 20 δ_{ij}`, i.e. `(1/15) ∑ n_a n_aᵀ = (1/3) I₃`;
    (2) Consequently, the 15-axis Heisenberg exchange average `W_spin = I₄ + (1/3)(σ₁ · σ₂)` in the
        two-spin `(↑↑, ↑↓, ↓↑, ↓↓)` basis annihilates the antisymmetric singlet `|↑↓⟩ - |↓↑⟩` (`0` strain)
        and projects onto the symmetric triplet with eigenvalue `4/3` (`2 W_spin = (8/3) P_triplet`). -/
theorem fifteen_hinge_isotropy_and_singlet_zero_strain :
    twoTimesHingeAxesQPhi.length = 15 ∧
    (twoTimesHingeAxesQPhi.all fun v =>
      v.1 * v.1 + v.2.1 * v.2.1 + v.2.2 * v.2.2 == (⟨4, 0⟩ : ZPhi)) = true ∧
    (twoTimesHingeAxesQPhi.foldl (fun acc v => acc + v.1 * v.1) 0 = (⟨20, 0⟩ : ZPhi) ∧
     twoTimesHingeAxesQPhi.foldl (fun acc v => acc + v.2.1 * v.2.1) 0 = (⟨20, 0⟩ : ZPhi) ∧
     twoTimesHingeAxesQPhi.foldl (fun acc v => acc + v.2.2 * v.2.2) 0 = (⟨20, 0⟩ : ZPhi) ∧
     twoTimesHingeAxesQPhi.foldl (fun acc v => acc + v.1 * v.2.1) 0 = (0 : ZPhi) ∧
     twoTimesHingeAxesQPhi.foldl (fun acc v => acc + v.1 * v.2.2) 0 = (0 : ZPhi) ∧
     twoTimesHingeAxesQPhi.foldl (fun acc v => acc + v.2.1 * v.2.2) 0 = (0 : ZPhi)) ∧
    (let sigmaDotSigma : Matrix (Fin 4) (Fin 4) ℚ :=
       !![1, 0, 0, 0; 0, -1, 2, 0; 0, 2, -1, 0; 0, 0, 0, 1]
     let W_spin : Matrix (Fin 4) (Fin 4) ℚ := 1 + (1 / 3 : ℚ) • sigmaDotSigma
     W_spin.mulVec ![0, 1, -1, 0] = ![0, 0, 0, 0] ∧
     W_spin.mulVec ![1, 0, 0, 0] = ![(4 / 3 : ℚ), 0, 0, 0] ∧
     W_spin.mulVec ![0, 1, 1, 0] = ![0, (4 / 3 : ℚ), (4 / 3 : ℚ), 0] ∧
     W_spin.mulVec ![0, 0, 0, 1] = ![0, 0, 0, (4 / 3 : ℚ)]) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.one_apply] <;> norm_num

/-- **Quadratic Occupancy Polarization Identity (`P_gauge_v3`)**:
    For any symmetric bilinear energy/occupancy pairing `B(u, v) = u ⬝ᵥ M v` (`Mᵀ = M`),
    `D(u) = B(u, u)` satisfies `D(u + v) = D(u) + D(v) + 2 B(u, v)` and `D(2 u) = 4 D(u)`
    (why a doubly wound `2 × (2π)` spinor frame quadruples single-turn quadratic core cost unless split). -/
theorem quadratic_occupancy_polarization {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    (M : Matrix n n R) (hSym : M.transpose = M) (u v : n → R) :
    let B := fun x y => dotProduct x (M.mulVec y)
    let D := fun x => B x x
    D (u + v) = D u + D v + 2 * B u v ∧
    D ((2 : R) • u) = 4 * D u := by
  intro B D
  have hcomm : dotProduct v (M.mulVec u) = dotProduct u (M.mulVec v) := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hSym, dotProduct_comm]
  constructor
  · dsimp only [D, B]
    simp only [mulVec_add, add_dotProduct, dotProduct_add]
    rw [hcomm]; ring
  · dsimp only [D, B]
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring

/-! ## 4. Certified `Real.log φ` Enclosure & Single-Core Triad String Tension (`426.082 MeV`) -/

noncomputable section

/-- **Certified 8-Digit Rational Enclosure of `ln φ` (`48121182 / 10^8 < Real.log φ < 48121183 / 10^8`)**:
    Proved directly from Mathlib's `Real.abs_log_sub_add_sum_range_le` at `y = 2 - φ = φ⁻²` (`1 - y = φ⁻¹`)
    with `n = 22` Taylor terms. -/
theorem log_phi_rat_bounds :
    (48121182 / 100000000 : ℝ) < Real.log φ ∧ Real.log φ < (48121183 / 100000000 : ℝ) := by
  obtain ⟨hφ_lo, hφ_hi⟩ := φ_mem_rat_interval
  unfold phiRatLo at hφ_lo
  unfold phiRatHi at hφ_hi
  set y : ℝ := 2 - φ
  let yLo : ℚ := 381966011250 / 1000000000000
  let yHi : ℚ := 381966011251 / 1000000000000
  have hy_lo : (yLo : ℝ) < y := by dsimp [y, yLo]; linarith
  have hy_hi : y < (yHi : ℝ) := by dsimp [y, yHi]; linarith
  have hy0 : 0 < y := lt_trans (by norm_num [yLo]) hy_lo
  have hy1 : y < 1 := lt_trans hy_hi (by norm_num [yHi])
  have habs : |y| = y := abs_of_pos hy0
  have habs1 : |y| < 1 := by rwa [habs]
  have h1my : 1 - y = φ⁻¹ := by dsimp [y]; linarith [φ_inv_eq_sub_one]
  have hlog : Real.log (1 - y) = -Real.log φ := by rw [h1my, Real.log_inv]
  have hseries := Real.abs_log_sub_add_sum_range_le habs1 22
  rw [hlog, habs, ← sub_eq_add_neg] at hseries
  obtain ⟨hsub_lo, hsub_hi⟩ := abs_sub_le_iff.mp hseries
  have hsum_lo : (Finset.sum (Finset.range 22) fun i => (yLo : ℝ) ^ (i + 1) / (i + 1)) ≤
      Finset.sum (Finset.range 22) fun i => y ^ (i + 1) / (i + 1) := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num [yLo]) (le_of_lt hy_lo) (i + 1)) (by positivity)
  have hsum_hi : (Finset.sum (Finset.range 22) fun i => y ^ (i + 1) / (i + 1)) ≤
      Finset.sum (Finset.range 22) fun i => (yHi : ℝ) ^ (i + 1) / (i + 1) := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (le_of_lt hy0) (le_of_lt hy_hi) (i + 1)) (by positivity)
  have herr_hi : y ^ 23 / (1 - y) ≤ (yHi : ℝ) ^ 23 / (1 - (yHi : ℝ)) := by
    have h1myHi : 0 < 1 - (yHi : ℝ) := by norm_num [yHi]
    have hden_le : 1 - (yHi : ℝ) ≤ 1 - y := by linarith
    calc y ^ 23 / (1 - y) ≤ (yHi : ℝ) ^ 23 / (1 - y) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_of_lt hy0) (le_of_lt hy_hi) 23) (by linarith)
      _ ≤ (yHi : ℝ) ^ 23 / (1 - (yHi : ℝ)) :=
          div_le_div_of_nonneg_left (pow_nonneg (by norm_num [yHi]) 23) h1myHi hden_le
  have hnum_lo : (48121182 / 100000000 : ℝ) <
      (Finset.sum (Finset.range 22) fun i => (yLo : ℝ) ^ (i + 1) / (i + 1)) -
        (yHi : ℝ) ^ 23 / (1 - (yHi : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [yLo, yHi]
  have hnum_hi :
      (Finset.sum (Finset.range 22) fun i => (yHi : ℝ) ^ (i + 1) / (i + 1)) +
        (yHi : ℝ) ^ 23 / (1 - (yHi : ℝ)) < (48121183 / 100000000 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [yHi]
  exact ⟨by linarith, by linarith⟩

/-- **Single-Core Triad String-Tension Formula & Certified Lattice-Band Enclosure
    (`P_gauge_v3` §4)**:
    (1) Algebraically, `T_nat = ((ħ c / L_cell) / MeV)² · (Λ_eff / (4 π))` with
        `L_cell = ħ / (φ R_m m_e c)` and `R_m² = (4 π² φ² / 5) α⁴ λ₃⁴⁷` cancels `ħ` identically to
        `T_nat = (π / 5) φ⁴ α⁴ λ₃⁴⁷ m_e(MeV)² (t₁ + 2 t₂₀ ln φ)`;
    (2) Evaluated on `canonicalMedium`, `alphaCanonical`, `lam3Z`, and CODATA-2022 `m_e` (exact SI `c, e`),
        `√T_nat` lies strictly inside `(42608 / 100, 42609 / 100)` MeV (`⊂ [420, 465]` MeV, `0` dials). -/
theorem single_core_triad_string_tension_in_lattice_band :
    (∀ hbar c m_e MeV_J Rm α lam3_47 Λ_eff : ℝ,
      hbar ≠ 0 → c ≠ 0 → m_e ≠ 0 → MeV_J ≠ 0 → Rm ≠ 0 →
      Rm ^ 2 = (4 * Real.pi ^ 2 * φ ^ 2 / 5) * α ^ 4 * lam3_47 →
      let L_cell := hbar / (φ * Rm * m_e * c)
      let me_MeV := m_e * c ^ 2 / MeV_J
      ((hbar * c / L_cell) / MeV_J) ^ 2 * (Λ_eff / (4 * Real.pi)) =
        (Real.pi / 5) * φ ^ 4 * α ^ 4 * lam3_47 * me_MeV ^ 2 * Λ_eff) ∧
    (let me_kg : ℚ := (91093837139 / 10000000000) * (1 / 10 ^ 31)
     let c_SI  : ℚ := 299792458
     let MeV_J : ℚ := (1602176634 / 1000000000) * (1 / 10 ^ 13)
     let me_MeV : ℝ := ((me_kg * c_SI ^ 2 / MeV_J : ℚ) : ℝ)
     let Λ_eff : ℝ := canonicalMedium.t1 + 2 * canonicalMedium.t20 * Real.log φ
     let lam3  : ℝ := ZPhi.toReal lam3Z
     let T_nat : ℝ := (Real.pi / 5) * φ ^ 4 * alphaCanonical ^ 4 * lam3 ^ 47 * me_MeV ^ 2 * Λ_eff
     (42608 / 100 : ℝ) < Real.sqrt T_nat ∧
     Real.sqrt T_nat < (42609 / 100 : ℝ) ∧
     (420 : ℝ) < Real.sqrt T_nat ∧ Real.sqrt T_nat < (465 : ℝ)) := by
  constructor
  · intro hbar c m_e MeV_J Rm α lam3_47 Λ_eff hhb hc hme hMeV hRm hRm2 L_cell me_MeV
    have hπ : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hφ : φ ≠ 0 := φ_ne_zero
    have hsimp : ((hbar * c / L_cell) / MeV_J) ^ 2 * (Λ_eff / (4 * Real.pi)) =
        φ ^ 2 * Rm ^ 2 * me_MeV ^ 2 * (Λ_eff / (4 * Real.pi)) := by
      dsimp only [L_cell, me_MeV]
      field_simp [hhb, hc, hme, hMeV, hRm, hπ, hφ]
    rw [hsimp, hRm2]
    field_simp [hπ]
  · dsimp only
    obtain ⟨hφ_lo30, hφ_hi30⟩ := φ_mem_rat_interval
    unfold phiRatLo at hφ_lo30
    unfold phiRatHi at hφ_hi30
    obtain ⟨hα_dom, _, hα_lo, hα_hi, _, _⟩ := alphaCanonical_spec
    obtain ⟨hln_lo, hln_hi⟩ := log_phi_rat_bounds
    have hπ_lo : (3141592653589793 / 10 ^ 15 : ℝ) < Real.pi :=
      lt_trans (by norm_num) Real.pi_gt_d20
    have hπ_hi : Real.pi < (3141592653589794 / 10 ^ 15 : ℝ) :=
      lt_trans Real.pi_lt_d20 (by norm_num)
    let pLo : ℚ := 1618033988749894848 / 10 ^ 18
    let pHi : ℚ := 1618033988749894849 / 10 ^ 18
    have hp_lo : (pLo : ℝ) < φ := by dsimp [pLo]; linarith
    have hp_hi : φ < (pHi : ℝ) := by dsimp [pHi]; linarith
    let l3Lo : ℚ := 1962282432934754 / 10 ^ 15
    let l3Hi : ℚ := 1962282432934755 / 10 ^ 15
    have hlam3_eq : ZPhi.toReal lam3Z = -2352661498 + 1454024771 * φ := by
      rw [shear_tier_coords_and_invariants.2.2.1]; simp
    have hl3_lo : (l3Lo : ℝ) < ZPhi.toReal lam3Z := by rw [hlam3_eq]; dsimp [l3Lo]; linarith
    have hl3_hi : ZPhi.toReal lam3Z < (l3Hi : ℝ) := by rw [hlam3_eq]; dsimp [l3Hi]; linarith
    have hl3_pos : 0 < ZPhi.toReal lam3Z := lt_trans (by norm_num [l3Lo]) hl3_lo
    have ht1_eq : canonicalMedium.t1 = 25 - 15 * φ := by
      change ZPhi.toReal t1Z = _; rw [t1Z_coords]; simp; ring
    have ht20_eq : canonicalMedium.t20 = -24 + 15 * φ := by
      change ZPhi.toReal t20Z = _; rw [t20Z_coords]; simp
    let t1Lo : ℚ := 729490168751 / 10 ^ 12
    let t1Hi : ℚ := 729490168752 / 10 ^ 12
    let t20Lo : ℚ := 270509831248 / 10 ^ 12
    let t20Hi : ℚ := 270509831249 / 10 ^ 12
    have ht1_lo : (t1Lo : ℝ) < canonicalMedium.t1 := by rw [ht1_eq]; dsimp [t1Lo]; linarith
    have ht1_hi : canonicalMedium.t1 < (t1Hi : ℝ) := by rw [ht1_eq]; dsimp [t1Hi]; linarith
    have ht20_lo : (t20Lo : ℝ) < canonicalMedium.t20 := by rw [ht20_eq]; dsimp [t20Lo]; linarith
    have ht20_hi : canonicalMedium.t20 < (t20Hi : ℝ) := by rw [ht20_eq]; dsimp [t20Hi]; linarith
    have ht20_pos : 0 < canonicalMedium.t20 := lt_trans (by norm_num [t20Lo]) ht20_lo
    have hln_pos : 0 < Real.log φ := lt_trans (by norm_num) hln_lo
    let LamLo : ℚ := t1Lo + 2 * t20Lo * (48121182 / 100000000)
    let LamHi : ℚ := t1Hi + 2 * t20Hi * (48121183 / 100000000)
    have hLam_lo : (LamLo : ℝ) < canonicalMedium.t1 + 2 * canonicalMedium.t20 * Real.log φ := by
      have hm := mul_lt_mul'' ht20_lo hln_lo (by norm_num [t20Lo]) (by norm_num)
      dsimp only [LamLo]; push_cast; linarith
    have hLam_hi : canonicalMedium.t1 + 2 * canonicalMedium.t20 * Real.log φ < (LamHi : ℝ) := by
      have hm := mul_lt_mul'' ht20_hi hln_hi (le_of_lt ht20_pos) (le_of_lt hln_pos)
      dsimp only [LamHi]; push_cast; linarith
    have hLam_pos : 0 < canonicalMedium.t1 + 2 * canonicalMedium.t20 * Real.log φ :=
      lt_trans (by norm_num [LamLo, t1Lo, t20Lo]) hLam_lo
    let meQ : ℚ := ((91093837139 / 10000000000) * (1 / 10 ^ 31)) * 299792458 ^ 2 /
      ((1602176634 / 1000000000) * (1 / 10 ^ 13))
    let TLo : ℚ := ((3141592653589793 / 10 ^ 15) / 5) * pLo ^ 4 * alphaRatLo ^ 4 *
      l3Lo ^ 47 * meQ ^ 2 * LamLo
    let THi : ℚ := ((3141592653589794 / 10 ^ 15) / 5) * pHi ^ 4 * alphaRatHi ^ 4 *
      l3Hi ^ 47 * meQ ^ 2 * LamHi
    have hp4_lo : ((pLo : ℝ) ^ 4) < φ ^ 4 := pow_lt_pow_left₀ hp_lo (by norm_num [pLo]) (by decide)
    have hp4_hi : φ ^ 4 < ((pHi : ℝ) ^ 4) := pow_lt_pow_left₀ hp_hi (le_of_lt φ_pos) (by decide)
    have ha4_lo : ((alphaRatLo : ℝ) ^ 4) < alphaCanonical ^ 4 :=
      pow_lt_pow_left₀ hα_lo (by norm_num [alphaRatLo]) (by decide)
    have ha4_hi : alphaCanonical ^ 4 < ((alphaRatHi : ℝ) ^ 4) :=
      pow_lt_pow_left₀ hα_hi (le_of_lt hα_dom.1) (by decide)
    have hl47_lo : ((l3Lo : ℝ) ^ 47) < (ZPhi.toReal lam3Z) ^ 47 :=
      pow_lt_pow_left₀ hl3_lo (by norm_num [l3Lo]) (by decide)
    have hl47_hi : (ZPhi.toReal lam3Z) ^ 47 < ((l3Hi : ℝ) ^ 47) :=
      pow_lt_pow_left₀ hl3_hi (le_of_lt hl3_pos) (by decide)
    have hme2_pos : (0 : ℝ) < ((meQ : ℝ) ^ 2) := by norm_num [meQ]
    have hT_lo : (TLo : ℝ) <
        (Real.pi / 5) * φ ^ 4 * alphaCanonical ^ 4 * (ZPhi.toReal lam3Z) ^ 47 *
          ((meQ : ℝ) ^ 2) * (canonicalMedium.t1 + 2 * canonicalMedium.t20 * Real.log φ) := by
      have h1 : ((3141592653589793 / 10 ^ 15 : ℝ) / 5) * (pLo : ℝ) ^ 4 < (Real.pi / 5) * φ ^ 4 :=
        mul_lt_mul'' (by linarith) hp4_lo (by norm_num) (by norm_num [pLo])
      have h2 := mul_lt_mul'' h1 ha4_lo (by norm_num [pLo]) (by norm_num [alphaRatLo])
      have h3 := mul_lt_mul'' h2 hl47_lo (by norm_num [pLo, alphaRatLo]) (by norm_num [l3Lo])
      have h4 := mul_lt_mul_of_pos_right h3 hme2_pos
      have h5 := mul_lt_mul'' h4 hLam_lo (by norm_num [pLo, alphaRatLo, l3Lo, meQ]) (by norm_num [LamLo, t1Lo, t20Lo])
      dsimp only [TLo]; push_cast; exact h5
    have hT_hi :
        (Real.pi / 5) * φ ^ 4 * alphaCanonical ^ 4 * (ZPhi.toReal lam3Z) ^ 47 *
          ((meQ : ℝ) ^ 2) * (canonicalMedium.t1 + 2 * canonicalMedium.t20 * Real.log φ) < (THi : ℝ) := by
      have hα_pos : 0 < alphaCanonical := hα_dom.1
      have h1 : (Real.pi / 5) * φ ^ 4 < ((3141592653589794 / 10 ^ 15 : ℝ) / 5) * (pHi : ℝ) ^ 4 :=
        mul_lt_mul'' (by linarith) hp4_hi (by positivity) (by positivity)
      have h2 := mul_lt_mul'' h1 ha4_hi (by positivity) (by positivity)
      have h3 := mul_lt_mul'' h2 hl47_hi (by positivity) (pow_nonneg (le_of_lt hl3_pos) 47)
      have h4 := mul_lt_mul_of_pos_right h3 hme2_pos
      have h5 := mul_lt_mul'' h4 hLam_hi (by positivity) (le_of_lt hLam_pos)
      dsimp only [THi]; push_cast; exact h5
    have hR_lo : (42608 / 100 : ℝ) ^ 2 < (TLo : ℝ) := by
      norm_num [TLo, pLo, alphaRatLo, l3Lo, meQ, LamLo, t1Lo, t20Lo]
    have hR_hi : (THi : ℝ) < (42609 / 100 : ℝ) ^ 2 := by
      norm_num [THi, pHi, alphaRatHi, l3Hi, meQ, LamHi, t1Hi, t20Hi]
    have hsqrt_lo : (42608 / 100 : ℝ) <
        Real.sqrt ((Real.pi / 5) * φ ^ 4 * alphaCanonical ^ 4 * (ZPhi.toReal lam3Z) ^ 47 *
          ((meQ : ℝ) ^ 2) * (canonicalMedium.t1 + 2 * canonicalMedium.t20 * Real.log φ)) := by
      rw [show (42608 / 100 : ℝ) = Real.sqrt ((42608 / 100) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_lt_sqrt (by norm_num) (lt_trans hR_lo hT_lo)
    have hsqrt_hi :
        Real.sqrt ((Real.pi / 5) * φ ^ 4 * alphaCanonical ^ 4 * (ZPhi.toReal lam3Z) ^ 47 *
          ((meQ : ℝ) ^ 2) * (canonicalMedium.t1 + 2 * canonicalMedium.t20 * Real.log φ)) <
        (42609 / 100 : ℝ) := by
      rw [show (42609 / 100 : ℝ) = Real.sqrt ((42609 / 100) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_lt_sqrt (by linarith [hR_lo, hT_lo]) (lt_trans hT_hi hR_hi)
    exact ⟨hsqrt_lo, hsqrt_hi, by linarith, by linarith⟩

end

/-! ## 5. Proton Ring Passage `3125 R_c⁴ = 1728 π²` & Constructive Degree-35 Bernstein Certificate -/

/-- Precomputed Pascal triangle `C(n, k)` up to `n = 38` as nested lists (`depth ≤ 38`). -/
def pascalTable (maxN : ℕ) : List (List ℤ) :=
  (List.range (maxN + 1)).foldl (fun rows n =>
    let prev := rows.getLastD []
    let row := (List.range (n + 1)).map fun k =>
      if k == 0 || k == n then (1 : ℤ)
      else prev.getD (k - 1) 0 + prev.getD k 0
    rows ++ [row]) []

/-- Precomputed dyadic powers `[2^0, 2^1, ..., 2^maxE]` (`depth ≤ 108`). -/
def pow2Table (maxE : ℕ) : List ℤ :=
  (List.range maxE).foldl (fun acc _ => acc ++ [2 * acc.getLastD 1]) [1]

/-- First stage of `coreShapeBernstein18`: exact `18`-element dyadic-scaled harmonic polynomials
    `(qq, pp, zz, qz)` on `r = R / 2` computed directly per coordinate (`0` nested `setIfInBounds` chains!). -/
def coreShapeHarmonics18 : List ℤ × List ℤ × List ℤ × List ℤ :=
  let N : ℕ := 18
  let S : ℕ := 107
  let C := pascalTable 38
  let P2 := pow2Table 108
  let binom (n k : ℕ) : ℤ := (C.getD n []).getD k 0
  let signPow (e : ℕ) : ℤ := if (e / 2) * 2 == e then 1 else -1
  let qq : List ℤ := (List.range N).map fun idx =>
    (List.range N).foldl (fun acc k0 =>
      let k := k0 + 1
      (List.range k).foldl (fun acc2 j0 =>
        let j := j0 + 1
        if j - 1 ≤ idx && idx ≤ k - 1 then
          let r := idx - (j - 1)
          let sh : ℕ := S - (4 * k + 2 * j - 1)
          let base : ℤ := signPow (k + j) * binom (2 * k) k * binom (2 * k + 1) (2 * j) *
            binom (2 * j) j * P2.getD sh 0
          let w := binom (k - j) r * signPow r
          acc2 + base * (2 * (j : ℤ)) * (2 * (j : ℤ) - 1) * w
        else acc2) acc) 0
  let pp : List ℤ := (List.range N).map fun idx =>
    (List.range N).foldl (fun acc k0 =>
      let k := k0 + 1
      (List.range k).foldl (fun acc2 j0 =>
        let j := j0 + 1
        if j - 1 ≤ idx && idx ≤ k - 1 then
          let r := idx - (j - 1)
          let sh : ℕ := S - (4 * k + 2 * j - 1)
          let base : ℤ := signPow (k + j) * binom (2 * k) k * binom (2 * k + 1) (2 * j) *
            binom (2 * j) j * P2.getD sh 0
          let w := binom (k - j) r * signPow r
          acc2 + base * (2 * (j : ℤ)) * w
        else acc2) acc) 0
  let qz : List ℤ := (List.range N).map fun idx =>
    (List.range N).foldl (fun acc k0 =>
      let k := k0 + 1
      (List.range k).foldl (fun acc2 j0 =>
        let j := j0 + 1
        if j - 1 ≤ idx && idx ≤ k - 1 then
          let r := idx - (j - 1)
          let h : ℕ := 2 * k + 1 - 2 * j
          let sh : ℕ := S - (4 * k + 2 * j - 1)
          let base : ℤ := signPow (k + j) * binom (2 * k) k * binom (2 * k + 1) (2 * j) *
            binom (2 * j) j * P2.getD sh 0
          let w := binom (k - j) r * signPow r
          acc2 + base * (2 * (j : ℤ)) * (h : ℤ) * w
        else acc2) acc) 0
  let zz : List ℤ := (List.range N).map fun idx =>
    (List.range N).foldl (fun acc k0 =>
      let k := k0 + 1
      (List.range k).foldl (fun acc2 j =>
        let h : ℕ := 2 * k + 1 - 2 * j
        if h ≥ 2 && j ≤ idx && idx + 1 ≤ k then
          let r := idx - j
          let sh : ℕ := S - (4 * k + 2 * j - 1)
          let base : ℤ := signPow (k + j) * binom (2 * k) k * binom (2 * k + 1) (2 * j) *
            binom (2 * j) j * P2.getD sh 0
          let w := binom (k - 1 - j) r * signPow r
          acc2 + base * (h : ℤ) * ((h : ℤ) - 1) * w
        else acc2) acc) 0
  (qq, pp, zz, qz)

/-- Exact evaluated 18-coordinate harmonic tuple `(qq, pp, zz, qz)`, checkpointed so the Lean kernel
    reduces stage 1 (`depth ≤ 38`) to flat integer literals before polynomial squaring in stage 2. -/
def coreShapeHarmonics18Expected : List ℤ × List ℤ × List ℤ × List ℤ :=
  ([69661972321677631721814160834560, 76628214423379254525515582668800,
    73140861138788668674065773363200, 62922493114813116718322496307200,
    47052849194271392532554317824000, 83578760762237270500578686926848,
    -355186065924260911071777049804800, 2340591898096129216279806266572800,
    -10105326178116317710899079230259200, 32634731620077971293392765714432000,
    -78590700253564551892912625984471040, 142072074417049806215798756160307200,
    -191776444348389465318027397182259200, 190556338606359337181359876836556800,
    -135363796606007903899058759221248000, 65133089890145142220036874185297920,
    -19052008571142769510359300048019200, 2567662449273781078115091886891200],
   [69661972321677631721814160834560, 48763396661578140412925077094400,
    32182882123163769831590933299200, 20947193156215142069242429440000,
    13040336378446261924864720896000, 13938386835965435972912381165568,
    -34189920399789183682023417446400, 220035704995576877581733776588800,
    -863657089943498299777210122240000, 2593231856867366412847250669568000,
    -5855011761252676167589322544906240, 10007874253190547667909777136025600,
    -12857572197442177245755253994291200, 12228958399745936191429282775040000,
    -8355416096996328752063213617152000, 3883675560000069452763892018360320,
    -1101678844214837490468717147897600, 144571002298523756182530946843200],
   [-139323944643355263443628321669120, -125391611084957394938440659763200,
    -105323743261952438505656706662400, -83869686271028258787564925747200,
    -60093185572717654457419038720000, -97517147598202706473491068092416,
    389375986324050094753800467251200, -2560627603091706093861540043161600,
    10968983268059816010676289352499200, -35227963476945337706240016384000000,
    84445712014817228060501948529377280, -152079948670240353883708533296332800,
    204634016545831642563782651176550400, -202785297006105273372789159611596800,
    143719212703004232651121972838400000, -69016765450145211672800766203658240,
    20153687415357607000828017195916800, -2712233451572304834297622833734400],
   [-3239677534991445487779840, 30651822745903126642295832576000,
    36248572621501072549105316659200, 34344873923163055044388768972800,
    13607020156808701514635385241600, 172964780542346437968897264058368,
    -1083416496510311607922751176704000, 5756823732756254210341427006668800,
    -22077175101268642235795699977420800, 63594452250011004590015395135488000,
    -138328591900327113940178587971747840, 227779768247188303639889847779328000,
    -282145970971888083058839964758835200, 258797766793412506089434476540723200,
    -170559538773738969478481427677184000, 76447921317803947943516036234833920,
    -20897394763336255553850574233120000, 2636893633473074144456022199464000])

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
theorem coreShapeHarmonics18_eq : coreShapeHarmonics18 = coreShapeHarmonics18Expected := by
  decide

/-- Stage 2 of `coreShapeBernstein18`: functional convolution & degree-35 Bernstein map (`depth ≤ 36`). -/
def coreShapeBernsteinFrom (H : List ℤ × List ℤ × List ℤ × List ℤ) : Bool × List ℤ :=
  let (qq, pp, zz, qz) := H
  let L35 : ℤ := 4011209802600
  let invBinom35 : List ℤ :=
    [4011209802600, 114605994360, 6741529080, 612866280, 76608285, 12356175,
     2471235, 596505, 170430, 56810, 21850, 9614, 4807, 2717, 1729, 1235, 988, 884,
     884, 988, 1235, 1729, 2717, 4807, 9614, 21850, 56810, 170430, 596505, 2471235,
     12356175, 76608285, 612866280, 6741529080, 114605994360, 4011209802600]
  let C := pascalTable 36
  let binom (n k : ℕ) : ℤ := (C.getD n []).getD k 0
  let invOk : Bool := (List.range 36).all fun j => invBinom35.getD j 0 * binom 35 j == L35
  let lapZero : Bool := invOk &&
    ((List.range 18).all fun i => qq.getD i 0 + pp.getD i 0 + zz.getD i 0 == 0)
  let polySq18 (a : List ℤ) : List ℤ :=
    (List.range 35).map fun m =>
      (List.range 18).foldl (fun s i =>
        if i ≤ m && m - i < 18 then s + a.getD i 0 * a.getD (m - i) 0 else s) 0
  let qq2 := polySq18 qq
  let pp2 := polySq18 pp
  let zz2 := polySq18 zz
  let qz2 := polySq18 qz
  let diagSum (i : ℕ) : ℤ :=
    if i < 35 then qq2.getD i 0 + pp2.getD i 0 + zz2.getD i 0 else 0
  let v : List ℤ := (List.range 36).map fun m =>
    if m == 0 then diagSum 0
    else diagSum m - diagSum (m - 1) + 2 * qz2.getD (m - 1) 0
  let bern : List ℤ := (List.range 36).map fun i =>
    (List.range (i + 1)).foldl (fun s j =>
      s + v.getD j 0 * (invBinom35.getD j 0 * binom i j)) 0
  (lapZero, bern)

/-- Constructive pure-integer `N = 18` (`2N + 1 = 37`, degree `35`) dyadic- & `L35`-scaled Bernstein
    polynomial of the circular vortex-ring squared Hessian `‖H‖²` on `r = R / 2` (`P_gauge_v3` §4). -/
def coreShapeBernstein18 : Bool × List ℤ :=
  coreShapeBernsteinFrom coreShapeHarmonics18

/-- Exact `2^216 = (2^54)^4` literal so kernel `decide` avoids 216-step `npowRec`. -/
def pow2_216 : ℤ := ((2 : ℤ) ^ 54) ^ 4

theorem pow2_216_eq : pow2_216 = (2 : ℤ) ^ 216 := by norm_num [pow2_216]

/-- Stage-2 Boolean check evaluated on `coreShapeHarmonics18Expected` (`depth ≤ 36`, `0` `native_decide`). -/
def coreShapeBernstein18Stage2Ok : Bool :=
  let res := coreShapeBernsteinFrom coreShapeHarmonics18Expected
  let DEN : ℤ := pow2_216 * 4011209802600
  let b := res.2
  res.1 &&
  (b.length == 36) &&
  ((List.range 35).all fun i =>
    decide (35 * (b.getD (i + 1) 0 - b.getD i 0) * 100000 > 22118 * DEN)) &&
  decide (b.getD 0 0 * 100000 ^ 2 > 52581 ^ 2 * DEN)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
theorem coreShapeBernstein18Stage2Ok_true : coreShapeBernstein18Stage2Ok = true := by
  decide

theorem coreShapeBernstein18AllOk_true :
    let res := coreShapeBernstein18
    let DEN : ℤ := (2 : ℤ) ^ 216 * 4011209802600
    let b := res.2
    res.1 = true ∧
    b.length = 36 ∧
    ((List.range 35).all fun i =>
      decide (35 * (b.getD (i + 1) 0 - b.getD i 0) * 100000 > 22118 * DEN)) = true ∧
    decide (b.getD 0 0 * 100000 ^ 2 > 52581 ^ 2 * DEN) = true := by
  have h2 := coreShapeBernstein18Stage2Ok_true
  unfold coreShapeBernstein18Stage2Ok at h2
  rw [← coreShapeHarmonics18_eq, pow2_216_eq] at h2
  change (let res := coreShapeBernstein18
          let DEN : ℤ := (2 : ℤ) ^ 216 * 4011209802600
          let b := res.2
          (res.1 && (b.length == 36) &&
            ((List.range 35).all fun i =>
              decide (35 * (b.getD (i + 1) 0 - b.getD i 0) * 100000 > 22118 * DEN)) &&
            decide (b.getD 0 0 * 100000 ^ 2 > 52581 ^ 2 * DEN))) = true at h2
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  rcases h2 with ⟨⟨⟨h1, hlen⟩, h3⟩, h4⟩
  exact ⟨h1, hlen, h3, h4⟩

/-- **Proton Ring Passage Threshold `3125 R_c⁴ = 1728 π²`, On-Axis SOS & Constructive Degree-35
    Bernstein Barrier Certificate (`P_gauge_v3` §4)**:
    (1) Exact on-axis SOS identity: `6912 (R² + z²)⁵ - 84375 R⁸ z² = 27 (4 z² - R²)² (16 z⁶ + 88 R² z⁴ + 203 R⁴ z² + 256 R⁶) ≥ 0`,
        proving the on-axis quadrupolar invariant `s(0, z) = 27 π² R⁴ z² / (4 (R² + z²)⁵)` peaks uniquely
        at `z = ±R / 2` with maximum `1728 π² / (3125 R⁴)`, crossing `1` at `3125 R_c⁴ = 1728 π²`
        (`R_c ∈ (152843 / 10^5, 152845 / 10^5)`);
    (2) Constructive `N = 18` degree-35 Bernstein certificate (`0` `native_decide`): Laplace trace
        `H_qq + H_pp + H_zz = 0`, all 35 consecutive Bernstein differences satisfy
        `35 (b_{i+1} - b_i) > 22118 / 100000 > 3 · 64 · 37² · 39 · 38 / 2³⁷` (monotone increasing on `[0, 1]`),
        `b₀ > (52581 / 100000)²`, and at `R ≤ 142 / 100` (`R_triad ≈ 1.404 < 1.42 < R_c`) the weakest-orientation
        total occupancy strictly exceeds `1`, trapping the `D_R = 0` origin inside a closed `D_R > 1` shell! -/
theorem proton_ring_passage_and_bernstein_certificate :
    (∀ R z : ℝ,
      6912 * (R ^ 2 + z ^ 2) ^ 5 - 84375 * R ^ 8 * z ^ 2 =
        27 * (4 * z ^ 2 - R ^ 2) ^ 2 *
          (16 * z ^ 6 + 88 * R ^ 2 * z ^ 4 + 203 * R ^ 4 * z ^ 2 + 256 * R ^ 6) ∧
      0 ≤ 6912 * (R ^ 2 + z ^ 2) ^ 5 - 84375 * R ^ 8 * z ^ 2) ∧
    ((152843 / 100000 : ℝ) ^ 4 < 1728 * Real.pi ^ 2 / 3125 ∧
     1728 * Real.pi ^ 2 / 3125 < (152845 / 100000 : ℝ) ^ 4) ∧
    (let res := coreShapeBernstein18
     let DEN : ℤ := (2 : ℤ) ^ 216 * 4011209802600
     let b := res.2
     res.1 = true ∧
     b.length = 36 ∧
     ((List.range 35).all fun i =>
       decide (35 * (b.getD (i + 1) 0 - b.getD i 0) * 100000 > 22118 * DEN)) = true ∧
     (3 * 64 * (37 : ℚ) ^ 2 * 39 * 38 / (2 : ℚ) ^ 37 < 22118 / 100000) ∧
     decide (b.getD 0 0 * 100000 ^ 2 > 52581 ^ 2 * DEN) = true ∧
     (let err : ℚ := 2 * (39 ^ 2 + 39 + 2) / (2 : ℚ) ^ 37
      let lo_sR4 : ℚ := 2 * (31415926 / 10000000) ^ 2 * (52581 / 100000 - err) ^ 2
      let r : ℚ := 142 / 100
      lo_sR4 > 5457 / 1000 ∧
      (729 / 1000) * lo_sR4 / r ^ 4 +
        (270 / 1000) * 4 * (236 / 1000) / ((5 / 4) * r ^ 2 + 237 / 1000) ^ 2 > 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R z
    have hid : 6912 * (R ^ 2 + z ^ 2) ^ 5 - 84375 * R ^ 8 * z ^ 2 =
        27 * (4 * z ^ 2 - R ^ 2) ^ 2 *
          (16 * z ^ 6 + 88 * R ^ 2 * z ^ 4 + 203 * R ^ 4 * z ^ 2 + 256 * R ^ 6) := by ring
    refine ⟨hid, ?_⟩
    rw [hid]
    have h1 : 0 ≤ (4 * z ^ 2 - R ^ 2) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ 16 * z ^ 6 + 88 * R ^ 2 * z ^ 4 + 203 * R ^ 4 * z ^ 2 + 256 * R ^ 6 := by
      have hz6 : 0 ≤ (z ^ 3) ^ 2 := sq_nonneg _
      have hRz : 0 ≤ (R * z ^ 2) ^ 2 := sq_nonneg _
      have hR2z : 0 ≤ (R ^ 2 * z) ^ 2 := sq_nonneg _
      have hR6 : 0 ≤ (R ^ 3) ^ 2 := sq_nonneg _
      linarith [show (z ^ 3) ^ 2 = z ^ 6 by ring, show (R * z ^ 2) ^ 2 = R ^ 2 * z ^ 4 by ring,
                show (R ^ 2 * z) ^ 2 = R ^ 4 * z ^ 2 by ring, show (R ^ 3) ^ 2 = R ^ 6 by ring]
    positivity
  · have hπ_lo : (3141592653 / 10 ^ 9 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d20
    have hπ_hi : Real.pi < (3141592654 / 10 ^ 9 : ℝ) := lt_trans Real.pi_lt_d20 (by norm_num)
    have hπ2_lo : (3141592653 / 10 ^ 9 : ℝ) ^ 2 < Real.pi ^ 2 :=
      pow_lt_pow_left₀ hπ_lo (by norm_num) (by decide)
    have hπ2_hi : Real.pi ^ 2 < (3141592654 / 10 ^ 9 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hπ_hi (le_of_lt Real.pi_pos) (by decide)
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨h1, h2, h3, h4⟩ := coreShapeBernstein18AllOk_true
    exact ⟨h1, h2, h3, by norm_num, h4, by norm_num⟩

/-- **Two-Shell Charge-Symmetric Nucleon Matrix Inversion & `⁴He` Neutral-Weak Symmetry (`P_gauge_v3`)**:
    Placing the like-quark pair on rms radius `b` and the odd quark on rms radius `d` gives
    charge-symmetric `(pair, lone)` rows `(+4/3, -1/3)` for the proton and `(-2/3, +2/3)` for the
    neutron (`4/3 - 1/3 = 1`, `-2/3 + 2/3 = 0`). Any pair `(r_p², r_n²)` uniquely determines
    `b² = r_p² + r_n² / 2` and `d² = r_p² + 2 r_n²` (`r_n² < 0 ⇔ d² < b²`), and across an
    isoscalar `p + n` pair (`⁴He`) the `(pair, lone)` valence difference `(2 b² + d²) - (d² + 2 b²)`
    cancels identically (`= 0`), whereas a flavor-pinned `(u, d)` assignment leaves `b² - d²`. -/
theorem two_shell_nucleon_matrix_inversion (rp2 rn2 : ℝ) :
    let M_charge : Matrix (Fin 2) (Fin 2) ℝ := !![4 / 3, -1 / 3; -2 / 3, 2 / 3]
    let M_inv    : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 1, 2]
    let b_sq := rp2 + rn2 / 2
    let d_sq := rp2 + 2 * rn2
    M_charge * M_inv = 1 ∧
    M_charge.mulVec ![b_sq, d_sq] = ![rp2, rn2] ∧
    (rn2 < 0 ↔ d_sq < b_sq) ∧
    ((2 * b_sq + d_sq) - (d_sq + 2 * b_sq) = 0 ∧
     (2 * b_sq + d_sq) - (b_sq + 2 * d_sq) = b_sq - d_sq) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · constructor <;> intro h <;> linarith
  · constructor <;> ring

/-- **Symmetric Equal-Area Three-Port Junction Orthogonal Reflection & Traceless Symmetric `K = 3 B - I₃`
    (`SU3_Volume_Preserving_Scattering_v2` Theorems 2.1 & 3.1, `doi:10.5281/zenodo.17333050`)**:
    Over `ℚ`, for the rank-1 equal-area junction projector `B = (1/3) J₃`, reflection `M = 2 B - I₃`,
    and traceless symmetric matrix `K = 3 B - I₃` (which under complex scalar extension `ℚ ↪ ℝ ↪ ℂ`
    embeds `M` into `SO(3) ⊂ SU(3)` with Hermitian physics generator `H = π K`, skew-Hermitian
    Lie-algebra element `i π K ∈ 𝔰𝔲(3)`, and `exp(i π K) = B - (I₃ - B) = M`):
    (1) `B * B = B` and `B 0 0 + B 1 1 + B 2 2 = 1`;
    (2) `M = (1/3) [[-1, 2, 2], [2, -1, 2], [2, 2, -1]]` satisfies `Mᵀ = M`, `M * M = I₃`,
        `Mᵀ * M = I₃`, and `det M = 1`, whereas common-mode sign reversal `-M` has `det(-M) = -1`;
    (3) `K = [[0, 1, 1], [1, 0, 1], [1, 1, 0]]` is symmetric and traceless (`K 0 0 + K 1 1 + K 2 2 = 0`)
        with minimal polynomial `(K - 2 I₃)(K + I₃) = 0`, spectral resolution `B - (I₃ - B) = M`,
        common-mode fixed vector `M *ᵥ [1, 1, 1] = [1, 1, 1]`, and differential half-turn plane
        `M *ᵥ [1, -1, 0] = -![1, -1, 0]`, `M *ᵥ [1, 1, -2] = -![1, 1, -2]`. -/
theorem acoustic_triple_junction_su3_and_traceless_generator :
    let B : Matrix (Fin 3) (Fin 3) ℚ :=
      !![1 / 3, 1 / 3, 1 / 3; 1 / 3, 1 / 3, 1 / 3; 1 / 3, 1 / 3, 1 / 3]
    let M : Matrix (Fin 3) (Fin 3) ℚ := (2 : ℚ) • B - 1
    let K : Matrix (Fin 3) (Fin 3) ℚ := (3 : ℚ) • B - 1
    B * B = B ∧
    B 0 0 + B 1 1 + B 2 2 = 1 ∧
    M = !![-1 / 3, 2 / 3, 2 / 3; 2 / 3, -1 / 3, 2 / 3; 2 / 3, 2 / 3, -1 / 3] ∧
    M.transpose = M ∧
    M * M = 1 ∧
    M.transpose * M = 1 ∧
    M.det = 1 ∧
    (-M).det = -1 ∧
    K = !![0, 1, 1; 1, 0, 1; 1, 1, 0] ∧
    K.transpose = K ∧
    K 0 0 + K 1 1 + K 2 2 = 0 ∧
    (K - (2 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)) * (K + 1) = 0 ∧
    B - (1 - B) = M ∧
    M.mulVec ![1, 1, 1] = ![1, 1, 1] ∧
    M.mulVec ![1, -1, 0] = -![1, -1, 0] ∧
    M.mulVec ![1, 1, -2] = -![1, 1, -2] := by
  intro B M K
  refine ⟨?_, by norm_num [B], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [B, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [M, B, Matrix.one_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [M, B, Matrix.one_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [M, B, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [M, B, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  · norm_num [M, B, Matrix.det_fin_three, Matrix.one_apply]
  · norm_num [M, B, Matrix.det_fin_three, Matrix.one_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [K, B, Matrix.one_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [K, B, Matrix.one_apply]
  · norm_num [K, B]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [K, B, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [M, B, Matrix.one_apply]
  · ext i; fin_cases i <;> norm_num [M, B, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.one_apply]
  · ext i; fin_cases i <;> norm_num [M, B, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.one_apply]
  · ext i; fin_cases i <;> norm_num [M, B, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.one_apply]

end NeoclassicalInterlock

end
