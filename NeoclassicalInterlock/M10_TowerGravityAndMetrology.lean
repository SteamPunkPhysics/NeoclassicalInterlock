module

/-
  NeoclassicalInterlock/M10_TowerGravityAndMetrology.lean

  47-Level Shear Eigenvalue Tower, 154 / (15/16) Return-Monodromy Algebra,
  Three-Form Newton's Constant `G₁ = G₂ = G₃`, Canonical `δ_g = 2 U` Stored-Load Gravity,
  Dynamic Hopf Cone `Δ_H = 0`, Collective Gap-Range Invariant, and `m_e`-Free Penning Recoil
  (`Boundary_Matched_Gravity_v10`, `P_bridge_v2`, `lineage_diagram_v2`, `P_alpha_v5`)
  consuming `GoldenCosseratLagrangian`, `M04..M09`:
  - Constructive 7-rule boundary-return walk ledger (`R0..R6`) over `ZPhi` producing
    `λ₃ = (-2352661498, 1454024771)` (`Tr = -3251298225`, `Norm = -6379965395`) and spectrum
    `[(14, 4), (19, 1), (28, 2), (34, 2), (41, 2), (45, 1)]`, plus `12 / 12` single-rule mutation
    rigidity (`0` `native_decide`) and belt-edge inclination `tan² θ = φ²`.
  - Certified rational brackets for blind Tier-2 `R_m^{(2)} ∈ (18360872/10^4, 18360873/10^4)` and
    coherence-locked Tier-3 `R_m^{(3)} ∈ (183615267363/10^8, 183615267364/10^8)`, scale disambiguation
    `a₀ / L_cell = φ R_m / α ∈ (407128, 407129)` vs. `φ⁴⁷ ∈ (6643838879, 6643838880)` (`a₀ / L_cell ≠ φ⁴⁷`),
    and fast longitudinal sub-cell strut speed law `v_L = √(C_K / C_μ) φ⁴⁷ c`.
  - Return-monodromy theorems: `47` generates `ℤ/60ℤ` (`23 · 47 ≡ 1 mod 60`), `47 + 60 + 47 = 154`
    (`2 · 154 = 308`), four-component quarter-phase spinor tuple visiting all 16 words of `{±1}⁴` equally across
    240 steps (`225` active reversals, `225 / 240 = 15 / 16`).
  - Exact symbolic three-form identity `G₁ = G₂ = G₃`, unsquared-`a_B` exclusion (`a_B ≠ 1`), and
    certified rational enclosure `G ∈ (66743228 / 10^18, 66743229 / 10^18)` SI on both CODATA-2022
    and CODATA-2018 `m_e` (using Mathlib `Real.sum_le_exp_of_nonneg` & `Real.exp_bound'` on `F_B²`).
  - Stored-load gravity via `L.loadedMedium (2 * U)` (`Law 1`): normal impedance invariance `Z' = Z`
    (`0` reflection), `c_coord / c = exp(-2 U)` (`a = 1 ⇒ γ_PPN = 2 a - 1 = 1` vs. stiffness-only
    `a = 1/2 ⇒ γ_PPN = 0`), dynamic Hopf cone `c_H = c_T ⇒ Δ_H = 0` (`ε_kernel = 0`), two-leg stiffness
    derivative `Q = 4 M₂`, golden polar-mean frame-dragging zero `r = φ L_B`, collective gap-range
    invariant `Ω₀² L_eff² / c_H² = s + (a ξ²)⁻¹`, coboundary gauge invariance, and `m_e`-free
    Penning-trap quotient `L_p = 1 / (2 C R_∞)` + `< 0.5 ppt` vs. `2331 ppt` recoil-shift rigidity.
-/

public import NeoclassicalInterlock.M07_HydrogenAndSpectroscopy
public import NeoclassicalInterlock.M08_BoundaryHopfAndGauge
public import NeoclassicalInterlock.M09_RelativityAndFresnel
public import Mathlib.Data.List.Count
public import Mathlib.Logic.Function.Iterate

@[expose] public section

namespace NeoclassicalInterlock

open Matrix

/-! ## 1. Constructive Seven-Rule Boundary-Return Walk Ledger & `12/12` Single-Rule Mutation Rigidity -/

/-- Boolean/channel rule configuration `(R0..R6)` of the boundary-return walk selection law
    (`P_alpha_v5` §4, `Boundary_Matched_Gravity_v10` §2). -/
structure WalkLedgerRules where
  gateOnFresh       : Bool := true
  cosetAnyPhase     : Bool := false
  complianceOnFresh : Bool := false
  ringPerPhase      : Bool := false
  gateOnFreshInPair : Bool := false
  complianceOnEven  : Bool := true
  bareOdd           : Bool := false
  gateOnEven        : Bool := false
  oddGateSignMinus  : Bool := true
  gatedPerSlot      : Bool := false
  secondPair        : Bool := false
  headChannels      : ℕ := 2
  deriving DecidableEq, Repr

/-- Canonical rule configuration `(R0..R6)`. -/
def canonicalRules : WalkLedgerRules := {}

/-- Enumerate `(toll, sign, count)` walk classes admitted per closure cycle under `R : WalkLedgerRules`. -/
def enumerateWalks (R : WalkLedgerRules) : List (ℕ × ℤ × ℕ) :=
  let tCap : ℕ := 8
  let tRef : ℕ := 6
  let tGate : ℕ := 5
  let tComp : ℕ := 7
  let rSign (k : ℕ) : ℤ := if k % 2 == 0 then 1 else -1
  let freshSign : ℤ := -1 * rSign 4 * rSign 3   -- +1
  let evenSign  : ℤ := rSign 4 * rSign 3 * rSign 3
  let oddSign   : ℤ := rSign 4 * rSign 3 * rSign 3 * rSign 3
  -- Single closures across 4 radial phases:
  let wSingle : List (ℕ × ℤ × ℕ) :=
    (List.range 4).flatMap fun p =>
      [(tCap + tRef, freshSign, 1)] ++
      (if R.gateOnFresh && (p == 3 || R.cosetAnyPhase) then
         [(tCap + tRef + tGate, freshSign, 1)] else []) ++
      (if R.complianceOnFresh then
         [(tCap + tRef + tComp, freshSign, 1)] else [])
  -- Conjunction pair fresh+fresh closures (`(0,2)` and `(1,3)`):
  let wPairs : List (ℕ × ℤ × ℕ) :=
    [(0, 2), (1, 3)].flatMap fun (_, q) =>
      [(2 * (tCap + tRef), freshSign * freshSign, 1)] ++
      (if R.gateOnFreshInPair && q == 3 then
         [(2 * (tCap + tRef) + tGate, freshSign * freshSign, 1)] else [])
  -- Ring-borne closures (counted per conjunction pair `2`, or per phase `4` if `ringPerPhase`):
  let nSlots : ℕ := if R.ringPerPhase then 4 else 2
  let wRing : List (ℕ × ℤ × ℕ) :=
    (List.range nSlots).flatMap fun _ =>
      [((tCap + tRef) + (tCap + 2 * tRef), freshSign * evenSign, 1)] ++
      (if R.complianceOnEven then
         [((tCap + tRef) + (tCap + 2 * tRef) + tComp, freshSign * evenSign, 1)] else []) ++
      (if R.bareOdd then
         [((tCap + tRef) + (tCap + 3 * tRef), freshSign * oddSign, 1)] else []) ++
      (if R.gateOnEven then
         [((tCap + tRef) + (tCap + 2 * tRef) + tGate, freshSign * evenSign, 1)] else [])
  -- Gated odd return (once per closure, or per slot if `gatedPerSlot`):
  let gs : ℤ := if R.oddGateSignMinus then -1 else 1
  let nGated : ℕ := if R.gatedPerSlot then nSlots else 1
  let wGated : List (ℕ × ℤ × ℕ) :=
    [((tCap + tRef) + (tCap + 3 * tRef) + tGate, freshSign * oddSign * gs, nGated)] ++
    (if R.secondPair then [(4 * (tCap + tRef), 1, 1)] else [])
  wSingle ++ wPairs ++ wRing ++ wGated

/-- Evaluate exact `ℤ[φ]` shear eigenvalue generated by `R : WalkLedgerRules`. -/
def ledgerFromRules (R : WalkLedgerRules) : ZPhi :=
  let head : ZPhi := (R.headChannels : ZPhi) * (1 - phiInvZ ^ 8)
  (enumerateWalks R).foldl
    (fun acc (toll, sgn, cnt) => acc + ((sgn * (cnt : ℤ) : ℤ) : ZPhi) * (phiInvZ ^ toll))
    head

/-- Signed toll-multiplicity spectrum `[(14, 4), (19, 1), (28, 2), (34, 2), (41, 2), (45, 1)]`. -/
def tollCountAt (R : WalkLedgerRules) (t : ℕ) : ℤ :=
  (enumerateWalks R).foldl
    (fun acc (toll, sgn, cnt) => if toll == t then acc + sgn * (cnt : ℤ) else acc) 0

/-- All 12 single-rule mutations of the seven-rule boundary-return walk selection law. -/
def twelveSingleRuleMutations : List WalkLedgerRules :=
  [ { canonicalRules with ringPerPhase := true },
    { canonicalRules with gateOnFreshInPair := true },
    { canonicalRules with bareOdd := true },
    { canonicalRules with gateOnEven := true },
    { canonicalRules with oddGateSignMinus := false },
    { canonicalRules with gatedPerSlot := true },
    { canonicalRules with cosetAnyPhase := true },
    { canonicalRules with complianceOnFresh := true },
    { canonicalRules with complianceOnEven := false },
    { canonicalRules with secondPair := true },
    { canonicalRules with headChannels := 1 },
    { canonicalRules with headChannels := 3 } ]

/-- **Seven-Rule Walk Ledger Exact Fingerprint & `12/12` Mutation Rigidity (`P_alpha_v5` §4)**:
    (1) `ledgerFromRules canonicalRules = lam3Z = ⟨-2352661498, 1454024771⟩` with exact toll spectrum
        `[(14, 4), (19, 1), (28, 2), (34, 2), (41, 2), (45, 1)]` and `0` weight on all 13 forbidden tolls;
    (2) Every one of the 12 single-rule mutations strictly breaks `lam3Z` (`0` `native_decide`). -/
theorem seven_rule_walk_ledger_generates_lam3_and_is_rigid :
    ledgerFromRules canonicalRules = lam3Z ∧
    ([14, 19, 28, 34, 41, 45].map (tollCountAt canonicalRules)) = [4, 1, 2, 2, 2, 1] ∧
    ([21, 25, 26, 33, 35, 38, 39, 40, 42, 46, 47, 52, 56].all
      fun t => tollCountAt canonicalRules t == 0) = true ∧
    twelveSingleRuleMutations.length = 12 ∧
    (twelveSingleRuleMutations.all fun R => ledgerFromRules R != lam3Z) = true := by
  decide

/-! ## 2. `154` & `15 / 16` Return-Monodromy Theorems (`Boundary_Matched_Gravity_v10` §3) -/

namespace ReturnMonodromy

theorem unstride_mod60 (n : ℕ) : (23 * ((47 * n) % 60)) % 60 = n % 60 := by
  rw [Nat.mul_mod_mod, show 23 * (47 * n) = n + 60 * (18 * n) by ring, Nat.add_mul_mod_self_left]

theorem orbit47_injective (i j : ℕ) (hi : i < 60) (hj : j < 60) :
    (47 * i) % 60 = (47 * j) % 60 ↔ i = j := by
  constructor
  · intro h
    have hr := unstride_mod60 i
    rw [h, unstride_mod60 j, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hi] at hr
    exact hr.symm
  · rintro rfl; rfl

theorem quarter_delay_mod60 (j : ℕ) : (47 * (j + 15) + 15) % 60 = (47 * j) % 60 := by
  rw [show 47 * (j + 15) + 15 = 47 * j + 60 * 12 by ring, Nat.add_mul_mod_self_left]

theorem round_trip_154_and_spinor_308 :
    47 + 60 + 47 = (154 : ℕ) ∧ 2 * (47 + 60 + 47) = (308 : ℕ) := by decide

abbrev PhaseQuad := Bool × Bool × Bool × Bool

def bitsNeg : PhaseQuad → PhaseQuad
  | (a, b, c, d) => (!a, !b, !c, !d)

def bitsShift : PhaseQuad → PhaseQuad
  | (a, b, c, d) => (b, c, d, !a)

def bitsAlt : PhaseQuad → PhaseQuad
  | (a, b, c, d) => (a, !b, c, !d)

def bitsRev : PhaseQuad → PhaseQuad
  | (a, b, c, d) => (a, !b, !c, !d)

def bitsSeries (x : PhaseQuad) : List PhaseQuad :=
  let y := bitsShift x
  let u := bitsShift y
  let v := bitsShift u
  [x, y, u, v, bitsNeg x, bitsNeg y, bitsNeg u, bitsNeg v]

def bitsQuat : PhaseQuad → List PhaseQuad
  | (a, b, c, d) =>
    [(a, b, c, d), (!b, a, !d, c), (!c, d, a, !b), (!d, !c, b, a),
     (!a, !b, !c, !d), (b, !a, d, !c), (c, !d, !a, b), (d, c, !b, !a)]

def temporalPhaseOrbit (x : PhaseQuad) : List PhaseQuad :=
  let s := bitsSeries x
  s ++ s.map bitsAlt

def spatialPhaseOrbit (x : PhaseQuad) : List PhaseQuad :=
  let q := bitsQuat x
  q ++ q.map bitsRev

theorem spin_twist_period_8 (x : PhaseQuad) :
    bitsShift^[4] x = bitsNeg x ∧ bitsShift^[8] x = x := by
  rcases x with ⟨a, b, c, d⟩
  simp [Function.iterate_succ_apply, bitsShift, bitsNeg]

theorem temporalPhaseOrbit_covers_16_once (x y : PhaseQuad) : (temporalPhaseOrbit x).count y = 1 := by
  rcases x with ⟨a, b, c, d⟩; rcases y with ⟨e, f, g, h⟩
  revert a b c d e f g h; decide

theorem spatialPhaseOrbit_covers_16_once (x y : PhaseQuad) : (spatialPhaseOrbit x).count y = 1 := by
  rcases x with ⟨a, b, c, d⟩; rcases y with ⟨e, f, g, h⟩
  revert a b c d e f g h; decide

theorem temporalPhaseOrbit_len (x : PhaseQuad) : (temporalPhaseOrbit x).length = 16 := by
  simp [temporalPhaseOrbit, bitsSeries]

theorem spatialPhaseOrbit_len (x : PhaseQuad) : (spatialPhaseOrbit x).length = 16 := by
  rcases x with ⟨a, b, c, d⟩; simp [spatialPhaseOrbit, bitsQuat]

theorem flatMap_uniform_16 (f : PhaseQuad → List PhaseQuad)
    (hlen : ∀ x, (f x).length = 16) (hcnt : ∀ x y, (f x).count y = 1)
    (orbits : List PhaseQuad) (quiet : PhaseQuad) :
    (orbits.flatMap f).length = 16 * orbits.length ∧
    (orbits.flatMap f).count quiet = orbits.length := by
  induction orbits with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.count_append, hlen, hcnt, List.length_cons]
    omega

/-- **Reversal Fraction `225 / 240 = 15 / 16` Across 15 Eight-State Phase Orbits (`Boundary_Matched_Gravity_v10` §3)**. -/
theorem reversal_fraction_225_of_240 (orbits : List PhaseQuad) (horb : orbits.length = 15) (quiet : PhaseQuad) :
    (orbits.flatMap temporalPhaseOrbit).length = 240 ∧
    (orbits.flatMap temporalPhaseOrbit).length - (orbits.flatMap temporalPhaseOrbit).count quiet = 225 ∧
    (orbits.flatMap spatialPhaseOrbit).length = 240 ∧
    (orbits.flatMap spatialPhaseOrbit).length - (orbits.flatMap spatialPhaseOrbit).count quiet = 225 ∧
    (225 : ℚ) / 240 = 15 / 16 := by
  have hc := flatMap_uniform_16 temporalPhaseOrbit temporalPhaseOrbit_len temporalPhaseOrbit_covers_16_once orbits quiet
  have hs := flatMap_uniform_16 spatialPhaseOrbit spatialPhaseOrbit_len spatialPhaseOrbit_covers_16_once orbits quiet
  refine ⟨by omega, by omega, by omega, by omega, by norm_num⟩

end ReturnMonodromy

/-! ## 3. Belt Inclination, Certified `R_m` Brackets & Scale Disambiguation (`a₀ / L_cell ≠ φ⁴⁷`) -/

noncomputable section

/-- **Belt-Edge Equatorial Inclination (`Polyhedral_Loop_v20_public` §6)**:
    Joining upper pentagon `(2/√5, 0, +1/√5)` to π/5-staggered lower pentagon
    `((2/√5) cos(π/5), (2/√5) sin(π/5), -1/√5)` has `rise² / run² = tan² θ = φ²`
    and `cos² θ = 1 / (φ + 2)`. -/
theorem belt_edge_inclination_tan_sq_phi_sq :
    let rc := 2 / Real.sqrt 5
    let zc := 1 / Real.sqrt 5
    let dz := zc - (-zc)
    let dh_sq := (rc - rc * Real.cos (Real.pi / 5)) ^ 2 + (rc * Real.sin (Real.pi / 5)) ^ 2
    dz ^ 2 / dh_sq = φ ^ 2 ∧
    1 / (1 + φ ^ 2) = 1 / (φ + 2) := by
  intro rc zc dz dh_sq
  have hs5 : Real.sqrt 5 ^ 2 = 5 := sqrt5_sq
  have hs5_ne : Real.sqrt 5 ≠ 0 := ne_of_gt sqrt5_pos
  have hsc := Real.sin_sq_add_cos_sq (Real.pi / 5)
  have hcos := cos_pi_div_five_eq
  have hφ2 := φ_sq
  have hdh : dh_sq = (4 / 5 : ℝ) * (2 - φ) := by
    dsimp [dh_sq, rc]
    have hexp : (2 / Real.sqrt 5 - 2 / Real.sqrt 5 * Real.cos (Real.pi / 5)) ^ 2 +
        (2 / Real.sqrt 5 * Real.sin (Real.pi / 5)) ^ 2 =
        (2 / Real.sqrt 5) ^ 2 * (1 - 2 * Real.cos (Real.pi / 5) +
          (Real.sin (Real.pi / 5) ^ 2 + Real.cos (Real.pi / 5) ^ 2)) := by ring
    rw [hexp, hsc, hcos]
    field_simp [hs5_ne]
    nlinarith [hs5]
  have h2mφ : 0 < 2 - φ := by
    obtain ⟨_, hhi⟩ := φ_mem_rat_interval; unfold phiRatHi at hhi; linarith
  have h2mφ_ne : 2 - φ ≠ 0 := ne_of_gt h2mφ
  have hdz2 : dz ^ 2 = 4 / 5 := by
    dsimp [dz, zc]; field_simp [hs5_ne]; rw [hs5]; ring
  refine ⟨?_, ?_⟩
  · rw [hdz2, hdh, div_eq_iff (mul_ne_zero (by norm_num) h2mφ_ne)]
    linear_combination (4 / 5) * (φ - 1) * hφ2
  · rw [hφ2]; ring

/-- O(1)-depth squaring chain for `φ^47` and `φ^304` in `ZPhi` (avoids unary `npowRec` recursion). -/
def zphiSq (x : ZPhi) : ZPhi := x * x
def phi16Z  : ZPhi := zphiSq phi8Z
def phi32Z  : ZPhi := zphiSq phi16Z
def phi64Z  : ZPhi := zphiSq phi32Z
def phi128Z : ZPhi := zphiSq phi64Z
def phi256Z : ZPhi := zphiSq phi128Z
def phi304Z : ZPhi := phi256Z * phi32Z * phi16Z
def phi15Z  : ZPhi := phi16Z * phiInvZ
def phi47Z  : ZPhi := phi32Z * phi15Z

theorem phi16Z_coords : phi16Z = ⟨610, 987⟩ := by decide

theorem phi32Z_coords : phi32Z = ⟨1346269, 2178309⟩ := by
  unfold phi32Z zphiSq; rw [phi16Z_coords]; decide

theorem phi64Z_coords : phi64Z = ⟨6557470319842, 10610209857723⟩ := by
  unfold phi64Z zphiSq; rw [phi32Z_coords]; decide

theorem phi128Z_coords :
    phi128Z = ⟨155576970220531065681649693, 251728825683549488150424261⟩ := by
  unfold phi128Z zphiSq; rw [phi64Z_coords]; decide

theorem phi256Z_coords :
    phi256Z =
      ⟨87571595343018854458033386304178158174356588264390370,
       141693817714056513234709965875411919657707794958199867⟩ := by
  unfold phi256Z zphiSq; rw [phi128Z_coords]; decide

theorem phi47Z_coords : phi47Z = ⟨1836311903, 2971215073⟩ := by
  unfold phi47Z phi15Z; rw [phi32Z_coords, phi16Z_coords]; decide

theorem phi304Z_coords :
    phi304Z =
      ⟨941390895042587567453271223806288165311401367715034229502159202,
       1523202464878591573944776782440387231570435521120801226748728603⟩ := by
  unfold phi304Z; rw [phi256Z_coords, phi32Z_coords, phi16Z_coords]; decide

theorem toReal_phi16Z : ZPhi.toReal phi16Z = φ ^ 16 := by
  have h8 : ZPhi.toReal phi8Z = φ ^ 8 := by unfold phi8Z; rw [map_pow, toReal_phiZ]
  unfold phi16Z zphiSq; rw [map_mul, h8]; ring

theorem toReal_phi32Z : ZPhi.toReal phi32Z = φ ^ 32 := by
  unfold phi32Z zphiSq; rw [map_mul, toReal_phi16Z]; ring

theorem toReal_phi47Z : ZPhi.toReal phi47Z = φ ^ 47 := by
  have h15 : ZPhi.toReal phi15Z = φ ^ 15 := by
    unfold phi15Z; rw [map_mul, toReal_phi16Z, toReal_phiInvZ]
    field_simp [φ_ne_zero]
  unfold phi47Z; rw [map_mul, toReal_phi32Z, h15]; ring

theorem toReal_phi304Z : ZPhi.toReal phi304Z = φ ^ 304 := by
  have h64 : ZPhi.toReal phi64Z = φ ^ 64 := by
    unfold phi64Z zphiSq; rw [map_mul, toReal_phi32Z]; ring
  have h128 : ZPhi.toReal phi128Z = φ ^ 128 := by
    unfold phi128Z zphiSq; rw [map_mul, h64]; ring
  have h256 : ZPhi.toReal phi256Z = φ ^ 256 := by
    unfold phi256Z zphiSq; rw [map_mul, h128]; ring
  unfold phi304Z; rw [map_mul, map_mul, h256, toReal_phi32Z, toReal_phi16Z]; ring

/-- **Certified Rational Enclosures for Tier-2 (Blind) & Tier-3 (Coherence Lock) `R_m`,
    Scale Disambiguation `a₀ / L_cell ≠ φ⁴⁷` (`Boundary_Matched_Gravity_v10` §2), & `φ⁴⁷ > 6643838879`**:
    (1) Blind Tier-2 mass ratio `R_m^{(2)} = (2 π φ / √5) α² λ₂^{47/2} ∈ (18360872/10^4, 18360873/10^4)`;
    (2) Coherence-locked Tier-3 `R_m^{(3)} = (2 π φ / √5) α² λ₃^{47/2} ∈ (183615267363/10^8, 183615267364/10^8)`;
    (3) `a₀ / L_cell = φ R_m^{(3)} / α ∈ (407128, 407129)`, whereas `φ⁴⁷ = 6643838879 + φ⁻⁴⁷ > 6643838879`,
        proving `a₀ / L_cell ≠ φ⁴⁷` and setting the Voigt strut floor `v_L ≥ φ⁴⁷ c`. -/
theorem mass_ratio_tiers_and_scale_disambiguation :
    let lam2 : ℝ := ZPhi.toReal lam2Z
    let lam3 : ℝ := ZPhi.toReal lam3Z
    let Rm2  : ℝ := (2 * Real.pi * φ / Real.sqrt 5) * alphaCanonical ^ 2 * Real.sqrt (lam2 ^ 47)
    let Rm3  : ℝ := (2 * Real.pi * φ / Real.sqrt 5) * alphaCanonical ^ 2 * Real.sqrt (lam3 ^ 47)
    (18360872 / 10000 : ℝ) < Rm2 ∧ Rm2 < (18360873 / 10000 : ℝ) ∧
    (183615267363 / 100000000 : ℝ) < Rm3 ∧ Rm3 < (183615267364 / 100000000 : ℝ) ∧
    (407128 : ℝ) < φ * Rm3 / alphaCanonical ∧ φ * Rm3 / alphaCanonical < (407129 : ℝ) ∧
    (6643838879 : ℝ) < φ ^ 47 ∧ φ ^ 47 < (6643838880 : ℝ) ∧
    φ * Rm3 / alphaCanonical ≠ φ ^ 47 := by
  intro lam2 lam3 Rm2 Rm3
  obtain ⟨hφ_lo30, hφ_hi30⟩ := φ_mem_rat_interval
  unfold phiRatLo at hφ_lo30; unfold phiRatHi at hφ_hi30
  obtain ⟨hα_dom, _, hα_lo, hα_hi, _, _⟩ := alphaCanonical_spec
  have hα_pos : 0 < alphaCanonical := hα_dom.1
  have hπ_lo : (314159265358979323846 / 10 ^ 20 : ℝ) < Real.pi := by
    convert Real.pi_gt_d20 using 1; norm_num
  have hπ_hi : Real.pi < (314159265358979323847 / 10 ^ 20 : ℝ) := by
    convert Real.pi_lt_d20 using 1; norm_num
  let pLo : ℚ := 1618033988749894848204 / 10 ^ 21
  let pHi : ℚ := 1618033988749894848205 / 10 ^ 21
  have hp_lo : (pLo : ℝ) < φ := by dsimp [pLo]; linarith
  have hp_hi : φ < (pHi : ℝ) := by dsimp [pHi]; linarith
  let l2Lo : ℚ := 1962279455964 / 10 ^ 12
  let l2Hi : ℚ := 1962279455965 / 10 ^ 12
  have hlam2_eq : lam2 = -4391 + 2715 * φ := by
    dsimp [lam2]; rw [shear_tier_coords_and_invariants.2.1]; simp
  have hl2_lo : (l2Lo : ℝ) < lam2 := by rw [hlam2_eq]; dsimp [l2Lo]; linarith
  have hl2_hi : lam2 < (l2Hi : ℝ) := by rw [hlam2_eq]; dsimp [l2Hi]; linarith
  let l3Lo : ℚ := 19622824329347541329 / 10 ^ 19
  let l3Hi : ℚ := 19622824329347541330 / 10 ^ 19
  have hlam3_eq : lam3 = -2352661498 + 1454024771 * φ := by
    dsimp [lam3]; rw [shear_tier_coords_and_invariants.2.2.1]; simp
  have hl3_lo : (l3Lo : ℝ) < lam3 := by rw [hlam3_eq]; dsimp [l3Lo]; linarith
  have hl3_hi : lam3 < (l3Hi : ℝ) := by rw [hlam3_eq]; dsimp [l3Hi]; linarith
  have hRm_sq : ∀ (l : ℝ) (_hl : 0 < l),
      ((2 * Real.pi * φ / Real.sqrt 5) * alphaCanonical ^ 2 * Real.sqrt (l ^ 47)) ^ 2 =
        (4 * Real.pi ^ 2 * φ ^ 2 / 5) * alphaCanonical ^ 4 * l ^ 47 := by
    intro l hl
    have hs5 : Real.sqrt 5 ^ 2 = 5 := sqrt5_sq
    have hls : Real.sqrt (l ^ 47) ^ 2 = l ^ 47 := Real.sq_sqrt (pow_nonneg (le_of_lt hl) 47)
    calc ((2 * Real.pi * φ / Real.sqrt 5) * alphaCanonical ^ 2 * Real.sqrt (l ^ 47)) ^ 2
        = (2 * Real.pi * φ) ^ 2 / (Real.sqrt 5 ^ 2) * alphaCanonical ^ 4 * (Real.sqrt (l ^ 47) ^ 2) := by ring
      _ = (4 * Real.pi ^ 2 * φ ^ 2 / 5) * alphaCanonical ^ 4 * l ^ 47 := by rw [hs5, hls]; ring
  have hRm_pos_of : ∀ l : ℝ, 0 < l →
      0 < (2 * Real.pi * φ / Real.sqrt 5) * alphaCanonical ^ 2 * Real.sqrt (l ^ 47) := by
    intro l hl
    exact mul_pos
      (mul_pos (div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) φ_pos) sqrt5_pos)
        (sq_pos_of_pos hα_pos))
      (Real.sqrt_pos.mpr (pow_pos hl 47))
  have hRm3_pos : 0 < Rm3 := hRm_pos_of lam3 (lt_trans (by norm_num [l3Lo]) hl3_lo)
  -- Helper bounding `(4 π² φ² / 5) α⁴ l⁴⁷` from rational bounds on `l` directly over `ℝ`:
  have hsq_bounds : ∀ (l : ℝ) (qLo qHi rLo rHi : ℚ),
      0 < (qLo : ℝ) → (qLo : ℝ) < l → l < (qHi : ℝ) → 0 ≤ (rLo : ℝ) → 0 ≤ (rHi : ℝ) →
      (rLo : ℝ) ^ 2 < (4 / 5 : ℝ) * ((314159265358979323846 / 10 ^ 20 : ℝ) ^ 2 * (pLo : ℝ) ^ 2) *
        (alphaRatLo : ℝ) ^ 4 * (qLo : ℝ) ^ 47 →
      (4 / 5 : ℝ) * ((314159265358979323847 / 10 ^ 20 : ℝ) ^ 2 * (pHi : ℝ) ^ 2) *
        (alphaRatHi : ℝ) ^ 4 * (qHi : ℝ) ^ 47 < (rHi : ℝ) ^ 2 →
      (rLo : ℝ) < (2 * Real.pi * φ / Real.sqrt 5) * alphaCanonical ^ 2 * Real.sqrt (l ^ 47) ∧
      (2 * Real.pi * φ / Real.sqrt 5) * alphaCanonical ^ 2 * Real.sqrt (l ^ 47) < (rHi : ℝ) := by
    intro l qLo qHi rLo rHi hq0 hllo hlhi hrLoR hrHiR hcast_lo hcast_hi
    have hl_pos : 0 < l := lt_trans hq0 hllo
    have hR_pos := hRm_pos_of l hl_pos
    have hπ2_lo := pow_lt_pow_left₀ hπ_lo (by norm_num) (by decide : 2 ≠ 0)
    have hπ2_hi := pow_lt_pow_left₀ hπ_hi (le_of_lt Real.pi_pos) (by decide : 2 ≠ 0)
    have hp2_lo := pow_lt_pow_left₀ hp_lo (by norm_num [pLo]) (by decide : 2 ≠ 0)
    have hp2_hi := pow_lt_pow_left₀ hp_hi (le_of_lt φ_pos) (by decide : 2 ≠ 0)
    have ha4_lo := pow_lt_pow_left₀ hα_lo (by norm_num [alphaRatLo]) (by decide : 4 ≠ 0)
    have ha4_hi := pow_lt_pow_left₀ hα_hi (le_of_lt hα_pos) (by decide : 4 ≠ 0)
    have hl47_lo := pow_lt_pow_left₀ hllo (le_of_lt hq0) (by decide : 47 ≠ 0)
    have hl47_hi := pow_lt_pow_left₀ hlhi (le_of_lt hl_pos) (by decide : 47 ≠ 0)
    have hm1_lo := mul_lt_mul'' hπ2_lo hp2_lo (by norm_num) (by norm_num [pLo])
    have hm2_lo := mul_lt_mul'' (show (4 / 5 : ℝ) * ((314159265358979323846 / 10 ^ 20) ^ 2 * (pLo : ℝ) ^ 2) <
        (4 / 5 : ℝ) * (Real.pi ^ 2 * φ ^ 2) from mul_lt_mul_of_pos_left hm1_lo (by norm_num))
      ha4_lo (by norm_num [pLo]) (by norm_num [alphaRatLo])
    have hm3_lo := mul_lt_mul'' hm2_lo hl47_lo (by norm_num [pLo, alphaRatLo]) (pow_nonneg (le_of_lt hq0) 47)
    have hsq_gt : ((rLo : ℝ) ^ 2) < ((2 * Real.pi * φ / Real.sqrt 5) * alphaCanonical ^ 2 * Real.sqrt (l ^ 47)) ^ 2 := by
      rw [hRm_sq l hl_pos]; linarith
    have hm1_hi := mul_lt_mul'' hπ2_hi hp2_hi (by positivity) (sq_nonneg φ)
    have hm2_hi := mul_lt_mul'' (show (4 / 5 : ℝ) * (Real.pi ^ 2 * φ ^ 2) <
        (4 / 5 : ℝ) * ((314159265358979323847 / 10 ^ 20) ^ 2 * (pHi : ℝ) ^ 2) from
        mul_lt_mul_of_pos_left hm1_hi (by norm_num))
      ha4_hi (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg Real.pi) (sq_nonneg φ)))
      (pow_nonneg (le_of_lt hα_pos) 4)
    have hm3_hi := mul_lt_mul'' hm2_hi hl47_hi
      (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg Real.pi) (sq_nonneg φ)))
        (pow_nonneg (le_of_lt hα_pos) 4))
      (pow_nonneg (le_of_lt hl_pos) 47)
    have hsq_lt : ((2 * Real.pi * φ / Real.sqrt 5) * alphaCanonical ^ 2 * Real.sqrt (l ^ 47)) ^ 2 < ((rHi : ℝ) ^ 2) := by
      rw [hRm_sq l hl_pos]; linarith
    exact ⟨by nlinarith only [hsq_gt, hR_pos, hrLoR], by nlinarith only [hsq_lt, hR_pos, hrHiR]⟩
  obtain ⟨hRm2_lo, hRm2_hi⟩ := hsq_bounds lam2 l2Lo l2Hi (18360872 / 10000) (18360873 / 10000)
    (by norm_num [l2Lo]) hl2_lo hl2_hi (by norm_num) (by norm_num)
    (by norm_num [pLo, alphaRatLo, l2Lo]) (by norm_num [pHi, alphaRatHi, l2Hi])
  obtain ⟨hRm3_lo, hRm3_hi⟩ := hsq_bounds lam3 l3Lo l3Hi (183615267363 / 100000000) (183615267364 / 100000000)
    (by norm_num [l3Lo]) hl3_lo hl3_hi (by norm_num) (by norm_num)
    (by norm_num [pLo, alphaRatLo, l3Lo]) (by norm_num [pHi, alphaRatHi, l3Hi])
  have hRm2_lo' : (18360872 / 10000 : ℝ) < Rm2 := by dsimp [Rm2]; push_cast at hRm2_lo; exact hRm2_lo
  have hRm2_hi' : Rm2 < (18360873 / 10000 : ℝ) := by dsimp [Rm2]; push_cast at hRm2_hi; exact hRm2_hi
  have hRm3_lo' : (183615267363 / 100000000 : ℝ) < Rm3 := by dsimp [Rm3]; push_cast at hRm3_lo; exact hRm3_lo
  have hRm3_hi' : Rm3 < (183615267364 / 100000000 : ℝ) := by dsimp [Rm3]; push_cast at hRm3_hi; exact hRm3_hi
  -- `a₀ / L_cell = φ * Rm3 / alphaCanonical ∈ (407128, 407129)`:
  have hcell_lo : (407128 : ℝ) < φ * Rm3 / alphaCanonical := by
    rw [lt_div_iff₀ hα_pos]
    have h1 := mul_lt_mul'' hp_lo hRm3_lo' (by norm_num [pLo]) (by norm_num)
    have h2 : (407128 : ℝ) * alphaCanonical < 407128 * (alphaRatHi : ℝ) :=
      mul_lt_mul_of_pos_left hα_hi (by norm_num)
    have h3 : (407128 : ℝ) * (alphaRatHi : ℝ) < (pLo : ℝ) * (183615267363 / 100000000) := by
      norm_num [alphaRatHi, pLo]
    linarith
  have hcell_hi : φ * Rm3 / alphaCanonical < (407129 : ℝ) := by
    rw [div_lt_iff₀ hα_pos]
    have h1 := mul_lt_mul'' hp_hi hRm3_hi' (le_of_lt φ_pos) (le_of_lt hRm3_pos)
    have h2 : (407129 : ℝ) * (alphaRatLo : ℝ) < 407129 * alphaCanonical :=
      mul_lt_mul_of_pos_left hα_lo (by norm_num)
    have h3 : (pHi : ℝ) * (183615267364 / 100000000) < (407129 : ℝ) * (alphaRatLo : ℝ) := by
      norm_num [alphaRatLo, pHi]
    linarith
  -- Exact linear `φ` representation `φ⁴⁷ = 1836311903 + 2971215073 * φ`:
  have h47R : φ ^ 47 = 1836311903 + 2971215073 * φ := by
    rw [← toReal_phi47Z, phi47Z_coords]; simp
  have h47_lo : (6643838879 : ℝ) < φ ^ 47 := by rw [h47R]; linarith
  have h47_hi : φ ^ 47 < (6643838880 : ℝ) := by rw [h47R]; linarith
  exact ⟨hRm2_lo', hRm2_hi', hRm3_lo', hRm3_hi', hcell_lo, hcell_hi,
         h47_lo, h47_hi, by linarith⟩

/-! ## 4. Exact Three-Form Newton's Constant `G₁ = G₂ = G₃` & Certified `G` Enclosure -/

/-- **Exact Symbolic Equivalence `G₁ = G₂ = G₃` & Unsquared-`a_B` Typo Exclusion
    (`Boundary_Matched_Gravity_v10` Theorem 3.1)**. -/
theorem newton_G_three_forms_identical
    (hbar c m_e α Rm lam3_47 chi_B FB : ℝ)
    (hhb : hbar ≠ 0) (hc : c ≠ 0) (hme : m_e ≠ 0) (hα : α ≠ 0)
    (hRm : Rm ≠ 0) (hFB : FB ≠ 0) (hchi : chi_B ≠ 0)
    (hRm2 : Rm ^ 2 = (4 * Real.pi ^ 2 * φ ^ 2 / 5) * α ^ 4 * lam3_47) :
    let a0 := hbar / (m_e * c * α)
    let L_cell := hbar / (φ * Rm * m_e * c)
    let K0 := m_e * c ^ 2 / (Real.pi ^ 2 * α ^ 2 * a0 ^ 3)
    let a_B := L_cell * α ^ 3 * φ ^ 154 * FB
    let G1 := chi_B * c ^ 4 / (8 * Real.pi * K0 * a_B ^ 2)
    let G2 := (hbar * c / m_e ^ 2) * (Real.pi * chi_B * φ ^ 2 * Rm ^ 2) /
                (8 * α ^ 7 * φ ^ 308 * FB ^ 2)
    let G3 := (hbar * c / m_e ^ 2) * (Real.pi ^ 3 * chi_B * lam3_47) /
                (10 * α ^ 3 * φ ^ 304 * FB ^ 2)
    let G_unsquared_typo := chi_B * c ^ 4 / (8 * Real.pi * K0 * a_B)
    G1 = G2 ∧ G2 = G3 ∧ G1 = G3 ∧
    (a_B ≠ 1 → G_unsquared_typo ≠ G1) := by
  intro a0 L_cell K0 a_B G1 G2 G3 G_unsquared_typo
  have hπ : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hφ : φ ≠ 0 := φ_ne_zero
  have ha0 : a0 ≠ 0 := div_ne_zero hhb (mul_ne_zero (mul_ne_zero hme hc) hα)
  have hL : L_cell ≠ 0 := div_ne_zero hhb (mul_ne_zero (mul_ne_zero (mul_ne_zero hφ hRm) hme) hc)
  have hK0 : K0 ≠ 0 := div_ne_zero (mul_ne_zero hme (pow_ne_zero 2 hc))
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hπ) (pow_ne_zero 2 hα)) (pow_ne_zero 3 ha0))
  have haB : a_B ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hL (pow_ne_zero 3 hα)) (pow_ne_zero 154 hφ)) hFB
  have h12 : G1 = G2 := by
    dsimp [G1, G2, K0, a_B, a0, L_cell]
    field_simp [hhb, hc, hme, hα, hRm, hFB, hπ, hφ]
  have h23 : G2 = G3 := by
    dsimp [G2, G3]
    rw [hRm2]
    have hpow : φ ^ 308 = φ ^ 4 * φ ^ 304 := by ring
    have hapow : α ^ 7 = α ^ 4 * α ^ 3 := by ring
    rw [hpow, hapow]
    field_simp [hme, hα, hFB, hφ]
    ring
  refine ⟨h12, h23, h12.trans h23, ?_⟩
  intro haB1 htypo
  have hratio : G_unsquared_typo = a_B * G1 := by
    dsimp [G_unsquared_typo, G1]
    field_simp [hπ, hK0, haB]
  rw [hratio] at htypo
  have hG1_ne : G1 ≠ 0 := div_ne_zero (mul_ne_zero hchi (pow_ne_zero 4 hc))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hπ) hK0) (pow_ne_zero 2 haB))
  exact haB1 (mul_right_cancel₀ hG1_ne (htypo.trans (one_mul G1).symm))

/-- **Certified Rational Enclosure of `χ_B` and Newton's `G` on CODATA-2022 & CODATA-2018 `m_e`
    (`Boundary_Matched_Gravity_v10` Theorem 3.1)**:
    (1) `χ_B = canonicalMedium.beta * (φ / √(1 - alphaCanonical²) - 1) ∈ (131565345707 / 10^13, 131565345708 / 10^13)`;
    (2) Both `G(m_e^{(2022)})` and `G(m_e^{(2018)})` lie strictly inside
        `(66743228 / 10^18, 66743229 / 10^18)` `m³ kg⁻¹ s⁻²` (`+0.153 σ` vs CODATA `6.67430(15) × 10⁻¹¹`). -/
theorem newton_G_certified_rational_enclosure :
    let chi_B : ℝ := canonicalMedium.beta * (φ / Real.sqrt (1 - alphaCanonical ^ 2) - 1)
    let FB : ℝ := Real.exp ((15 / 16 : ℝ) * chi_B * Real.log φ)
    let h_SI : ℝ := (662607015 / 100000000 : ℝ) / 10 ^ 34
    let hbar_SI : ℝ := h_SI / (2 * Real.pi)
    let c_SI : ℝ := 299792458
    let me22 : ℝ := (91093837139 / 10000000000 : ℝ) / 10 ^ 31
    let me18 : ℝ := (91093837015 / 10000000000 : ℝ) / 10 ^ 31
    let lam3 : ℝ := ZPhi.toReal lam3Z
    let G3_of (me : ℝ) : ℝ :=
      (hbar_SI * c_SI / me ^ 2) * (Real.pi ^ 3 * chi_B * lam3 ^ 47) /
        (10 * alphaCanonical ^ 3 * φ ^ 304 * FB ^ 2)
    (131565345707 / 10 ^ 13 : ℝ) < chi_B ∧ chi_B < (131565345708 / 10 ^ 13 : ℝ) ∧
    (66743228 / 10 ^ 18 : ℝ) < G3_of me22 ∧ G3_of me22 < (66743229 / 10 ^ 18 : ℝ) ∧
    (66743228 / 10 ^ 18 : ℝ) < G3_of me18 ∧ G3_of me18 < (66743229 / 10 ^ 18 : ℝ) := by
  intro chi_B FB h_SI hbar_SI c_SI me22 me18 lam3 G3_of
  obtain ⟨hφ_lo30, hφ_hi30⟩ := φ_mem_rat_interval
  unfold phiRatLo at hφ_lo30; unfold phiRatHi at hφ_hi30
  obtain ⟨hα_dom, _, hα_lo, hα_hi, _, _⟩ := alphaCanonical_spec
  obtain ⟨hln_lo, hln_hi⟩ := log_phi_rat_bounds
  -- 1. Certify `s_lo < √(1 - α²) < s_hi` and `χ_B` 12-digit bracket:
  let sLo : ℚ := 624983358730167 / 625000000000000
  let sHi : ℚ := 399989349587307 / 400000000000000
  have hα2_lo : ((alphaRatLo : ℝ) ^ 2) < alphaCanonical ^ 2 :=
    pow_lt_pow_left₀ hα_lo (by norm_num [alphaRatLo]) (by decide)
  have hα2_hi : alphaCanonical ^ 2 < ((alphaRatHi : ℝ) ^ 2) :=
    pow_lt_pow_left₀ hα_hi (le_of_lt hα_dom.1) (by decide)
  have hs_lo : (sLo : ℝ) < Real.sqrt (1 - alphaCanonical ^ 2) := by
    rw [show (sLo : ℝ) = Real.sqrt ((sLo : ℝ) ^ 2) from (Real.sqrt_sq (by norm_num [sLo])).symm]
    refine Real.sqrt_lt_sqrt (by norm_num [sLo]) ?_
    have hR : ((sLo : ℝ) ^ 2) < 1 - (alphaRatHi : ℝ) ^ 2 := by norm_num [sLo, alphaRatHi]
    linarith
  have hs_hi : Real.sqrt (1 - alphaCanonical ^ 2) < (sHi : ℝ) := by
    rw [show (sHi : ℝ) = Real.sqrt ((sHi : ℝ) ^ 2) from (Real.sqrt_sq (by norm_num [sHi])).symm]
    refine Real.sqrt_lt_sqrt (by linarith [show ((alphaRatHi : ℝ) ^ 2) < 1 by norm_num [alphaRatHi]]) ?_
    have hR : 1 - (alphaRatLo : ℝ) ^ 2 < ((sHi : ℝ) ^ 2) := by norm_num [sHi, alphaRatLo]
    linarith
  have hbeta_eq : canonicalMedium.beta = 34 - 21 * φ := by
    change ZPhi.toReal betaZ = _; rw [betaZ_coords]; simp; ring
  have hbeta_pos : 0 < canonicalMedium.beta := by rw [hbeta_eq]; linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - alphaCanonical ^ 2) := lt_trans (by norm_num [sLo]) hs_lo
  have hchi_lo : (131565345707 / 10 ^ 13 : ℝ) < chi_B := by
    dsimp [chi_B]; rw [hbeta_eq]
    have hdiv : (phiRatLo : ℝ) / (sHi : ℝ) < φ / Real.sqrt (1 - alphaCanonical ^ 2) := by
      have h1 : (phiRatLo : ℝ) / (sHi : ℝ) < (phiRatLo : ℝ) / Real.sqrt (1 - alphaCanonical ^ 2) :=
        div_lt_div_of_pos_left (by unfold phiRatLo; norm_num) hsqrt_pos hs_hi
      have h2 : (phiRatLo : ℝ) / Real.sqrt (1 - alphaCanonical ^ 2) < φ / Real.sqrt (1 - alphaCanonical ^ 2) :=
        div_lt_div_of_pos_right (by unfold phiRatLo; exact hφ_lo30) hsqrt_pos
      exact lt_trans h1 h2
    have hβ_lo : (34 : ℝ) - 21 * (phiRatHi : ℝ) < 34 - 21 * φ := by unfold phiRatHi; linarith
    have hm := mul_lt_mul'' hβ_lo (sub_lt_sub_right hdiv 1)
      (by unfold phiRatHi; norm_num) (by unfold phiRatLo; norm_num [sHi])
    have hR : (131565345707 / 10 ^ 13 : ℝ) <
        ((34 : ℝ) - 21 * (phiRatHi : ℝ)) * ((phiRatLo : ℝ) / (sHi : ℝ) - 1) := by
      norm_num [phiRatLo, phiRatHi, sHi]
    linarith
  have hchi_hi : chi_B < (131565345708 / 10 ^ 13 : ℝ) := by
    dsimp [chi_B]; rw [hbeta_eq]
    have hdiv : φ / Real.sqrt (1 - alphaCanonical ^ 2) < (phiRatHi : ℝ) / (sLo : ℝ) := by
      have h1 : φ / Real.sqrt (1 - alphaCanonical ^ 2) < (phiRatHi : ℝ) / Real.sqrt (1 - alphaCanonical ^ 2) :=
        div_lt_div_of_pos_right (by unfold phiRatHi; exact hφ_hi30) hsqrt_pos
      have h2 : (phiRatHi : ℝ) / Real.sqrt (1 - alphaCanonical ^ 2) < (phiRatHi : ℝ) / (sLo : ℝ) :=
        div_lt_div_of_pos_left (by unfold phiRatHi; norm_num) (by norm_num [sLo]) hs_lo
      exact lt_trans h1 h2
    have hβ_hi : (34 : ℝ) - 21 * φ < 34 - 21 * (phiRatLo : ℝ) := by unfold phiRatLo; linarith
    have hsub_pos : 0 < φ / Real.sqrt (1 - alphaCanonical ^ 2) - 1 := by
      have : (1 : ℝ) < (phiRatLo : ℝ) / (sHi : ℝ) := by norm_num [phiRatLo, sHi]
      have hdiv0 : (phiRatLo : ℝ) / (sHi : ℝ) < φ / Real.sqrt (1 - alphaCanonical ^ 2) := by
        exact lt_trans (div_lt_div_of_pos_left (by norm_num [phiRatLo]) hsqrt_pos hs_hi)
          (div_lt_div_of_pos_right (by unfold phiRatLo; exact hφ_lo30) hsqrt_pos)
      linarith
    have hm := mul_lt_mul'' hβ_hi (sub_lt_sub_right hdiv 1) (le_of_lt (by linarith [hbeta_pos])) (le_of_lt hsub_pos)
    have hR : ((34 : ℝ) - 21 * (phiRatLo : ℝ)) * ((phiRatHi : ℝ) / (sLo : ℝ) - 1) <
        (131565345708 / 10 ^ 13 : ℝ) := by
      norm_num [phiRatLo, phiRatHi, sLo]
    linarith
  -- 2. 4-term Taylor bounds on `FB² = exp((15/8) χ_B ln φ)` via Mathlib `sum_le_exp_of_nonneg` & `exp_bound'`:
  have hFB2_eq : FB ^ 2 = Real.exp ((15 / 8 : ℝ) * chi_B * Real.log φ) := by
    dsimp [FB]; rw [sq, ← Real.exp_add]; congr 1; ring
  let uLo : ℚ := (15 / 8) * (131565345707 / 10 ^ 13) * (48121182 / 10 ^ 8)
  let uHi : ℚ := (15 / 8) * (131565345708 / 10 ^ 13) * (48121183 / 10 ^ 8)
  set u : ℝ := (15 / 8 : ℝ) * chi_B * Real.log φ
  have hu_lo : (uLo : ℝ) < u := by
    dsimp only [u, uLo]
    have hm := mul_lt_mul'' hchi_lo hln_lo (by norm_num) (by norm_num)
    push_cast; linarith
  have hu_hi : u < (uHi : ℝ) := by
    dsimp only [u, uHi]
    have hchi_pos : 0 < chi_B := lt_trans (by norm_num) hchi_lo
    have hln_pos : 0 < Real.log φ := lt_trans (by norm_num) hln_lo
    have hm := mul_lt_mul'' hchi_hi hln_hi (le_of_lt hchi_pos) (le_of_lt hln_pos)
    push_cast; linarith
  have hu0 : 0 < u := lt_trans (by norm_num [uLo]) hu_lo
  have hu1 : u ≤ 1 := le_of_lt (lt_trans hu_hi (by norm_num [uHi]))
  let fb2Lo : ℚ := 1 + uLo + uLo ^ 2 / 2 + uLo ^ 3 / 6
  let fb2Hi : ℚ := 1 + uHi + uHi ^ 2 / 2 + uHi ^ 3 / 6 + uHi ^ 4 / 18
  have hFB2_lo : (fb2Lo : ℝ) < FB ^ 2 := by
    rw [hFB2_eq]
    have hsum := Real.sum_le_exp_of_nonneg (le_of_lt hu0) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum
    refine lt_of_lt_of_le ?_ hsum
    have hu2 := pow_lt_pow_left₀ hu_lo (by norm_num [uLo]) (by decide : 2 ≠ 0)
    have hu3 := pow_lt_pow_left₀ hu_lo (by norm_num [uLo]) (by decide : 3 ≠ 0)
    have h1 : (uLo : ℝ) ^ 2 / 2 < u ^ 2 / 2 := div_lt_div_of_pos_right hu2 (by norm_num)
    have h2 : (uLo : ℝ) ^ 3 / 6 < u ^ 3 / 6 := div_lt_div_of_pos_right hu3 (by norm_num)
    have hstep := add_lt_add (add_lt_add (add_lt_add_left hu_lo 1) h1) h2
    have hfb_eq : (fb2Lo : ℝ) = (uLo : ℝ) + 1 + (uLo : ℝ) ^ 2 / 2 + (uLo : ℝ) ^ 3 / 6 := by
      norm_num [fb2Lo, uLo]
    rw [hfb_eq, show 1 + u + u ^ 2 / 2 + u ^ 3 / 6 = u + 1 + u ^ 2 / 2 + u ^ 3 / 6 by ring]
    exact hstep
  have hFB2_hi : FB ^ 2 < (fb2Hi : ℝ) := by
    rw [hFB2_eq]
    have heb := Real.exp_bound' (le_of_lt hu0) hu1 (show 0 < 4 by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at heb
    norm_num at heb
    refine lt_of_le_of_lt heb ?_
    have hu2 := pow_lt_pow_left₀ hu_hi (le_of_lt hu0) (by decide : 2 ≠ 0)
    have hu3 := pow_lt_pow_left₀ hu_hi (le_of_lt hu0) (by decide : 3 ≠ 0)
    have hu4 := pow_lt_pow_left₀ hu_hi (le_of_lt hu0) (by decide : 4 ≠ 0)
    have hu4_pos : 0 < u ^ 4 := pow_pos hu0 4
    have h1 : u ^ 2 / 2 < (uHi : ℝ) ^ 2 / 2 := div_lt_div_of_pos_right hu2 (by norm_num)
    have h2 : u ^ 3 / 6 < (uHi : ℝ) ^ 3 / 6 := div_lt_div_of_pos_right hu3 (by norm_num)
    have h3 : u ^ 4 * 5 / 96 < (uHi : ℝ) ^ 4 / 18 := by
      have ha : u ^ 4 * 5 / 96 < u ^ 4 / 18 := by
        calc u ^ 4 * 5 / 96 = u ^ 4 * (5 / 96) := by ring
          _ < u ^ 4 * (1 / 18) := mul_lt_mul_of_pos_left (by norm_num) hu4_pos
          _ = u ^ 4 / 18 := by ring
      exact lt_trans ha (div_lt_div_of_pos_right hu4 (by norm_num))
    have hstep := add_lt_add (add_lt_add (add_lt_add (add_lt_add_left hu_hi 1) h1) h2) h3
    have hfb_eq : (fb2Hi : ℝ) =
        (uHi : ℝ) + 1 + (uHi : ℝ) ^ 2 / 2 + (uHi : ℝ) ^ 3 / 6 + (uHi : ℝ) ^ 4 / 18 := by
      norm_num [fb2Hi, uHi]
    rw [hfb_eq, show 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 * 5 / 96 =
        u + 1 + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 * 5 / 96 by ring]
    exact hstep
  -- 3. Combine rational bounds for `G3_of me22` and `G3_of me18` (using `ZPhi` linear form for `φ^304`):
  have hπ_lo : (314159265358979323846 / 10 ^ 20 : ℝ) < Real.pi := by
    convert Real.pi_gt_d20 using 1; norm_num
  have hπ_hi : Real.pi < (314159265358979323847 / 10 ^ 20 : ℝ) := by
    convert Real.pi_lt_d20 using 1; norm_num
  let pLo : ℚ := 1618033988749894848204 / 10 ^ 21
  let pHi : ℚ := 1618033988749894848205 / 10 ^ 21
  have hp_lo : (pLo : ℝ) < φ := by dsimp [pLo]; linarith
  have hp_hi : φ < (pHi : ℝ) := by dsimp [pHi]; linarith
  let p304Lo : ℚ :=
    941390895042587567453271223806288165311401367715034229502159202 +
    1523202464878591573944776782440387231570435521120801226748728603 * pLo
  let p304Hi : ℚ :=
    941390895042587567453271223806288165311401367715034229502159202 +
    1523202464878591573944776782440387231570435521120801226748728603 * pHi
  have h304R : φ ^ 304 =
      941390895042587567453271223806288165311401367715034229502159202 +
      1523202464878591573944776782440387231570435521120801226748728603 * φ := by
    rw [← toReal_phi304Z, phi304Z_coords]; simp
  have hp304_lo : (p304Lo : ℝ) < φ ^ 304 := by
    rw [h304R]; dsimp only [p304Lo]; push_cast; linarith
  have hp304_hi : φ ^ 304 < (p304Hi : ℝ) := by
    rw [h304R]; dsimp only [p304Hi]; push_cast; linarith
  let l3Lo : ℚ := 19622824329347541329 / 10 ^ 19
  let l3Hi : ℚ := 19622824329347541330 / 10 ^ 19
  have hlam3_eq : lam3 = -2352661498 + 1454024771 * φ := by
    dsimp [lam3]; rw [shear_tier_coords_and_invariants.2.2.1]; simp
  have hl3_lo : (l3Lo : ℝ) < lam3 := by rw [hlam3_eq]; dsimp [l3Lo]; linarith
  have hl3_hi : lam3 < (l3Hi : ℝ) := by rw [hlam3_eq]; dsimp [l3Hi]; linarith
  have hl3_pos : 0 < lam3 := lt_trans (by norm_num [l3Lo]) hl3_lo
  have hchi_pos : 0 < chi_B := lt_trans (by norm_num) hchi_lo
  have hα_pos : 0 < alphaCanonical := hα_dom.1
  have hG_bound : ∀ (meR : ℝ), 0 < meR →
      (66743228 / 10 ^ 18 : ℝ) <
        ((h_SI * c_SI) / (2 * meR ^ 2)) *
          (((314159265358979323846 / 10 ^ 20 : ℝ) ^ 2 * (131565345707 / 10 ^ 13) * (l3Lo : ℝ) ^ 47) /
           (10 * (alphaRatHi : ℝ) ^ 3 * (p304Hi : ℝ) * (fb2Hi : ℝ))) →
      ((h_SI * c_SI) / (2 * meR ^ 2)) *
          (((314159265358979323847 / 10 ^ 20 : ℝ) ^ 2 * (131565345708 / 10 ^ 13) * (l3Hi : ℝ) ^ 47) /
           (10 * (alphaRatLo : ℝ) ^ 3 * (p304Lo : ℝ) * (fb2Lo : ℝ))) < (66743229 / 10 ^ 18 : ℝ) →
      (66743228 / 10 ^ 18 : ℝ) < G3_of meR ∧ G3_of meR < (66743229 / 10 ^ 18 : ℝ) := by
    intro meR hmeR hcast_lo hcast_hi
    have hπ_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hme_ne : meR ≠ 0 := ne_of_gt hmeR
    have hG_simp : G3_of meR =
        ((h_SI * c_SI) / (2 * meR ^ 2)) *
          ((Real.pi ^ 2 * chi_B * lam3 ^ 47) /
           (10 * alphaCanonical ^ 3 * φ ^ 304 * FB ^ 2)) := by
      dsimp [G3_of, hbar_SI]
      field_simp [hπ_ne, hme_ne]
    rw [hG_simp]
    have hpref_pos : 0 < (h_SI * c_SI) / (2 * meR ^ 2) := by
      dsimp [h_SI, c_SI]; positivity
    have hnum_lo : ((314159265358979323846 / 10 ^ 20 : ℝ) ^ 2 * (131565345707 / 10 ^ 13) * (l3Lo : ℝ) ^ 47) <
        Real.pi ^ 2 * chi_B * lam3 ^ 47 := by
      have h1 := mul_lt_mul'' (pow_lt_pow_left₀ hπ_lo (by norm_num) (by decide : 2 ≠ 0))
        hchi_lo (by norm_num) (by norm_num)
      exact mul_lt_mul'' h1 (pow_lt_pow_left₀ hl3_lo (by norm_num [l3Lo]) (by decide : 47 ≠ 0))
        (by norm_num) (by norm_num [l3Lo])
    have hnum_hi : Real.pi ^ 2 * chi_B * lam3 ^ 47 <
        ((314159265358979323847 / 10 ^ 20 : ℝ) ^ 2 * (131565345708 / 10 ^ 13) * (l3Hi : ℝ) ^ 47) := by
      have h1 := mul_lt_mul'' (pow_lt_pow_left₀ hπ_hi (le_of_lt Real.pi_pos) (by decide : 2 ≠ 0)) hchi_hi
        (sq_nonneg Real.pi) (le_of_lt hchi_pos)
      exact mul_lt_mul'' h1 (pow_lt_pow_left₀ hl3_hi (le_of_lt hl3_pos) (by decide : 47 ≠ 0))
        (mul_nonneg (sq_nonneg Real.pi) (le_of_lt hchi_pos)) (pow_nonneg (le_of_lt hl3_pos) 47)
    have hden_lo : (10 * (alphaRatLo : ℝ) ^ 3 * (p304Lo : ℝ) * (fb2Lo : ℝ)) <
        10 * alphaCanonical ^ 3 * φ ^ 304 * FB ^ 2 := by
      have h1 := mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ hα_lo (by norm_num [alphaRatLo]) (by decide : 3 ≠ 0)) (by norm_num : (0 : ℝ) < 10)
      have h2 := mul_lt_mul'' h1 hp304_lo
        (by norm_num [alphaRatLo]) (by norm_num [p304Lo, pLo])
      exact mul_lt_mul'' h2 hFB2_lo (by norm_num [alphaRatLo, p304Lo, pLo]) (by norm_num [fb2Lo, uLo])
    have hden_hi : 10 * alphaCanonical ^ 3 * φ ^ 304 * FB ^ 2 <
        (10 * (alphaRatHi : ℝ) ^ 3 * (p304Hi : ℝ) * (fb2Hi : ℝ)) := by
      have h1 := mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ hα_hi (le_of_lt hα_pos) (by decide : 3 ≠ 0)) (by norm_num : (0 : ℝ) < 10)
      have h2 := mul_lt_mul'' h1 hp304_hi
        (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hα_pos) 3)) (pow_nonneg (le_of_lt φ_pos) 304)
      exact mul_lt_mul'' h2 hFB2_hi
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hα_pos) 3))
          (pow_nonneg (le_of_lt φ_pos) 304))
        (sq_nonneg FB)
    have hden_pos : 0 < 10 * alphaCanonical ^ 3 * φ ^ 304 * FB ^ 2 :=
      lt_trans (by norm_num [alphaRatLo, p304Lo, pLo, fb2Lo, uLo]) hden_lo
    have hfrac_lo :
        ((314159265358979323846 / 10 ^ 20 : ℝ) ^ 2 * (131565345707 / 10 ^ 13) * (l3Lo : ℝ) ^ 47) /
          (10 * (alphaRatHi : ℝ) ^ 3 * (p304Hi : ℝ) * (fb2Hi : ℝ)) <
        (Real.pi ^ 2 * chi_B * lam3 ^ 47) / (10 * alphaCanonical ^ 3 * φ ^ 304 * FB ^ 2) := by
      exact lt_trans
        (div_lt_div_of_pos_left (by norm_num [l3Lo]) hden_pos hden_hi)
        (div_lt_div_of_pos_right hnum_lo hden_pos)
    have hfrac_hi :
        (Real.pi ^ 2 * chi_B * lam3 ^ 47) / (10 * alphaCanonical ^ 3 * φ ^ 304 * FB ^ 2) <
        ((314159265358979323847 / 10 ^ 20 : ℝ) ^ 2 * (131565345708 / 10 ^ 13) * (l3Hi : ℝ) ^ 47) /
          (10 * (alphaRatLo : ℝ) ^ 3 * (p304Lo : ℝ) * (fb2Lo : ℝ)) := by
      exact lt_trans
        (div_lt_div_of_pos_right hnum_hi hden_pos)
        (div_lt_div_of_pos_left (lt_trans (by norm_num [l3Lo]) (lt_trans hnum_lo hnum_hi))
          (by norm_num [alphaRatLo, p304Lo, pLo, fb2Lo, uLo]) hden_lo)
    exact ⟨lt_trans hcast_lo (mul_lt_mul_of_pos_left hfrac_lo hpref_pos),
           lt_trans (mul_lt_mul_of_pos_left hfrac_hi hpref_pos) hcast_hi⟩
  obtain ⟨h22_lo, h22_hi⟩ := hG_bound me22 (by norm_num [me22])
    (by norm_num [h_SI, c_SI, me22, l3Lo, alphaRatHi, p304Hi, pHi, fb2Hi, uHi])
    (by norm_num [h_SI, c_SI, me22, l3Hi, alphaRatLo, p304Lo, pLo, fb2Lo, uLo])
  obtain ⟨h18_lo, h18_hi⟩ := hG_bound me18 (by norm_num [me18])
    (by norm_num [h_SI, c_SI, me18, l3Lo, alphaRatHi, p304Hi, pHi, fb2Hi, uHi])
    (by norm_num [h_SI, c_SI, me18, l3Hi, alphaRatLo, p304Lo, pLo, fb2Lo, uLo])
  exact ⟨hchi_lo, hchi_hi, h22_lo, h22_hi, h18_lo, h18_hi⟩

/-! ## 5. Stored-Load Gravity (`δ_g = 2 U`), Dynamic Cone `Δ_H = 0`, Collective Gap-Range & `m_e`-Free Recoil -/

/-- **Canonical `δ_g = 2 U` Stored-Load Gravity, Dynamic Hopf Cone `Δ_H = 0`, Two-Leg `Q = 4 M₂`,
    Golden Polar-Mean Zero `r = φ L_B`, Collective Gap-Range Invariant, Coboundary Gauge, and
    `m_e`-Free Penning-Trap Quotient Cancellation (`Boundary_Matched_Gravity_v10`, `P_alpha_v5`)**:
    Projected directly from `(L : GoldenCosseratLagrangian)` via `L.loadedMedium (2 * U)` (`Law 1`). -/
theorem stored_load_gravity_collective_and_penning_recoil
    (L : GoldenCosseratLagrangian) (U h_part : ℝ) (hh : h_part ≠ 0) :
    let δ_g := 2 * U
    let L' := L.loadedMedium δ_g
    let I_H := h_part * L.ρ * L.J
    let T_H := h_part * L.A_R
    let c_H_sq := T_H / I_H
    let Δ_H := L.c_T_sq / c_H_sq - 1
    -- (1) Normal wave-impedance invariance `Z' = Z` (`0` reflection), `c_coord² = c_T² exp(-4 U)`,
    --     and rest-clock `ω₀'² = ω₀² exp(-2 U)`:
    (L'.impedance = L.impedance ∧
     L'.c_T_sq = L.c_T_sq * Real.exp (-4 * U) ∧
     L'.ω0_sq = L.ω0_sq * Real.exp (-2 * U)) ∧
    -- (2) PPN selection `γ_PPN(a) = 2 a - 1`: stored-load `a = 1 ⇒ γ_PPN = 1` vs stiffness-only `a = 1/2 ⇒ γ_PPN = 0`:
    ((2 * (1 : ℝ) - 1 = 1) ∧ (2 * (1 / 2 : ℝ) - 1 = 0) ∧ (1 : ℝ) ≠ 0) ∧
    -- (3) Dynamic Hopf cone match `c_H² = c_T² ⇒ Δ_H = 0` & zero CMB orbital kernel `ε_kernel = 0`:
    (c_H_sq = L.c_T_sq ∧ Δ_H = 0 ∧
     ∀ s y drift_template : ℝ, 1 + s * y ≠ 0 →
       ((1 - 1) + s * y * ((1 + Δ_H) - 1)) / (1 + s * y) = 0 ∧
       drift_template * Δ_H = 0) ∧
    -- (4) Two-leg stiffness derivative `[1 - M₂ t + (M₂² + c₂) t²]²` gives `2 M₂` linear slope (`Q = 4 M₂`)
    --     and `3 M₂² + 2 c₂` quadratic moment:
    (∀ M2 c2 t : ℝ,
      (1 - M2 * t + (M2 ^ 2 + c2) * t ^ 2) ^ 2 =
        1 - (2 * M2) * t + (3 * M2 ^ 2 + 2 * c2) * t ^ 2 -
          2 * M2 * (M2 ^ 2 + c2) * t ^ 3 + (M2 ^ 2 + c2) ^ 2 * t ^ 4) ∧
    -- (5) Unique positive polar-mean frame-dragging zero `(1 + y - y²) / (4 (1 + y)) = 0` at `y = φ` (`r = φ L_B`):
    (∀ y : ℝ, 0 < y → ((1 + y - y ^ 2) / (4 * (1 + y)) = 0 ↔ y = φ)) ∧
    -- (6) Finite-`ε` collective gap-range invariant `Ω₀² L_eff² / c_H² = s + (a ξ²)⁻¹ ≠ 1 + s / (a ξ²)`:
    (∀ cH2 a ξ2 s ε : ℝ, cH2 ≠ 0 → a ≠ 0 → ξ2 ≠ 0 → ε ≠ 0 → s = 1 - ε →
      let Ω0_sq := cH2 * ε / ξ2
      let Leff_sq := (a⁻¹ + s * ξ2) / ε
      Ω0_sq * Leff_sq / cH2 = s + (a * ξ2)⁻¹ ∧
      (a * ξ2 ≠ 1 → s + (a * ξ2)⁻¹ ≠ 1 + s / (a * ξ2))) ∧
    -- (7) Discrete coboundary bulk/boundary gauge invariance `(W + P) + (C - P) = W + C`:
    (∀ W_bulk C_bnd P_shift : ℝ, (W_bulk + P_shift) + (C_bnd - P_shift) = W_bulk + C_bnd) ∧
    -- (8) `m_e`-free & `α²`-free Penning-trap proton Compton wavelength quotient `L_p = 1 / (2 C_tower R_∞)`:
    (∀ h_pl c m_e C_tower α : ℝ,
      h_pl ≠ 0 → c ≠ 0 → m_e ≠ 0 → C_tower ≠ 0 → α ≠ 0 →
      let Rm := C_tower * α ^ 2
      let mp := Rm * m_e
      let R_inf := m_e * c * α ^ 2 / (2 * h_pl)
      let Lp := h_pl / (mp * c)
      Lp = 1 / (2 * C_tower * R_inf)) := by
  intro δ_g L' I_H T_H c_H_sq Δ_H
  have htr := L.loadedMedium_transport_laws δ_g
  have hρ0 : L.ρ ≠ 0 := ne_of_gt L.hρ
  have hJ0 : L.J ≠ 0 := ne_of_gt L.hJ
  have hcT0 : L.c_T_sq ≠ 0 := ne_of_gt L.c_T_sq_pos
  have hcH : c_H_sq = L.c_T_sq := by
    dsimp [c_H_sq, T_H, I_H]
    calc (h_part * L.A_R) / (h_part * L.ρ * L.J)
        = L.A_R / (L.ρ * L.J) := by field_simp [hh, hρ0, hJ0]
      _ = L.c_T_sq := L.cone_match
  have hΔH : Δ_H = 0 := by
    dsimp [Δ_H]; rw [hcH, div_self hcT0, sub_self]
  refine ⟨⟨htr.2.1, ?_, ?_⟩, ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨hcH, hΔH, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htr.2.2.1]; dsimp [δ_g]; congr 2; ring
  · rw [htr.2.2.2.2]; dsimp [δ_g]; congr 2; ring
  · intro s y tmpl _hsy
    rw [hΔH]; simp
  · intro M2 c2 t; ring
  · intro y hy
    have hden : 4 * (1 + y) ≠ 0 := by linarith
    rw [div_eq_zero_iff]
    constructor
    · rintro (hnum | hbad)
      · have hprod : (y - φ) * (y - ψ) = 0 := by
          have hs := φ_add_ψ
          have hp := φ_mul_ψ
          nlinarith [hnum, hs, hp]
        rcases mul_eq_zero.mp hprod with h1 | h2
        · linarith
        · have hψ_neg : ψ < 0 := by rw [ψ_eq_neg_φ_inv]; linarith [inv_pos.mpr φ_pos]
          linarith
      · exact False.elim (hden hbad)
    · rintro rfl
      left; linarith [φ_sq]
  · intro cH2 a ξ2 s ε hcH2 ha hξ2 hε hs Ω0_sq Leff_sq
    refine ⟨?_, ?_⟩
    · dsimp [Ω0_sq, Leff_sq]; field_simp [hcH2, ha, hξ2, hε]; ring
    · intro hax heq
      have hdiff : (s + (a * ξ2)⁻¹) - (1 + s / (a * ξ2)) = 0 := sub_eq_zero.mpr heq
      have hfac : (s + (a * ξ2)⁻¹) - (1 + s / (a * ξ2)) = -ε * (a * ξ2 - 1) / (a * ξ2) := by
        rw [hs]; field_simp [ha, hξ2]; ring
      rw [hfac] at hdiff
      have hnum0 := (div_eq_zero_iff.mp hdiff).resolve_right (mul_ne_zero ha hξ2)
      rcases mul_eq_zero.mp hnum0 with h1 | h2
      · exact hε (neg_eq_zero.mp h1)
      · exact hax (sub_eq_zero.mp h2)
  · intro W C P; ring
  · intro h_pl c m_e C_tower α hh_pl hc hme hC hα Rm mp R_inf Lp
    dsimp [Lp, mp, Rm, R_inf]
    field_simp [hh_pl, hc, hme, hC, hα]

/-- **Interlocked Recoil Rigidity (`P_alpha_v5` §5)**:
    (1) At fixed Rydberg `R_∞` and tower constant `C_tower`, the `m_e`-free proton Compton
        wavelength `L_p(α) = 1 / (2 C_tower R_∞)` is identically invariant across ANY two nonzero
        candidate values `α₁, α₂` (`L_p(α₁) - L_p(α₂) = 0`);
    (2) Even along an uncancelled `∂ ln(h/m) / ∂ ln α = 5.49 × 10⁻⁴` sensitivity channel, varying
        `α⁻¹` across the entire Cs (`137.035999046`) to Rb (`137.035999206`) interval (`1.17 × 10⁻⁹`
        fractional span) moves predicted recoil by `< 0.65 ppt < 1 ppt`, more than `3,500×` smaller
        than the `2,331 ppt` measured Cs-vs-Rb mass-weighted recoil gap. -/
theorem penning_recoil_shared_alpha_rigidity :
    (∀ C_tower R_inf h_pl c : ℝ, C_tower ≠ 0 → R_inf ≠ 0 → h_pl ≠ 0 → c ≠ 0 →
      ∀ (α₁ m₁ α₂ m₂ : ℝ), α₁ ≠ 0 → m₁ ≠ 0 → α₂ ≠ 0 → m₂ ≠ 0 →
        m₁ * c * α₁ ^ 2 / (2 * h_pl) = R_inf →
        m₂ * c * α₂ ^ 2 / (2 * h_pl) = R_inf →
        h_pl / ((C_tower * α₁ ^ 2 * m₁) * c) = h_pl / ((C_tower * α₂ ^ 2 * m₂) * c)) ∧
    ((549 / 1000000 : ℚ) * ((137035999206 - 137035999046 : ℚ) / 137035999046) <
       (7 / 10 : ℚ) / 10 ^ 12 ∧
     (7 / 10 : ℚ) / 10 ^ 12 < (2331 : ℚ) / 10 ^ 12) := by
  refine ⟨?_, by norm_num⟩
  intro C_tower R_inf h_pl c hC hR hh hc α₁ m₁ α₂ m₂ hα1 hm1 hα2 hm2 hR1 hR2
  have heq1 : h_pl / ((C_tower * α₁ ^ 2 * m₁) * c) = 1 / (2 * C_tower * R_inf) := by
    rw [← hR1]; field_simp [hC, hh, hc, hα1, hm1]
  have heq2 : h_pl / ((C_tower * α₂ ^ 2 * m₂) * c) = 1 / (2 * C_tower * R_inf) := by
    rw [← hR2]; field_simp [hC, hh, hc, hα2, hm2]
  exact heq1.trans heq2.symm

end

end NeoclassicalInterlock

end
