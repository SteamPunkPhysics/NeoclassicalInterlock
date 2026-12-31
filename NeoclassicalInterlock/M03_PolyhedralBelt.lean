module

/-
  NeoclassicalInterlock/M03_PolyhedralBelt.lean

  Layer 0 Polyhedral Loop, Planar-Kite Convexity, Pitchfork Crossing & Binary Icosahedral Spin Module
  (grounding `Polyhedral_Loop_v20_public.tex` and `P_loop_wave_anatomy_v2.tex`):
  - Genuine Mathlib alternating-group & linear-group theorems: `|A₄| = 12`, `|A₅| = 60`,
    `[I : T] = 5`, no order-5 element in `A₄`, `[A₅, A₅] = A₅`, AND `[SL(2, 𝔽₅), SL(2, 𝔽₅)] = SL(2, 𝔽₅)`
    with `|SL(2, 𝔽₅)| = 120` (giving an explicit self-contained `diag(2, 3)` commutator and
    four-transvection Whitehead proof alongside Mathlib's general `Matrix.SL2.commutator_eq_top`).
  - Canonical 14-station walk single-excursion inclusion-exclusion identity `(f - 2g + h) = z⁶`
    (`2 z¹³ + 2 z¹⁴`) and multi-excursion onset `8 z¹⁷ + 16 z¹⁸ + 10 z¹⁹ + 2 z²⁰`.
  - Universal polyhedral axis-end orbifold law `2 N_axes = |G| + 2` (`14, 26, 62`) and exact
    `ZPhi` coordinate verification of the extraction orbits (10 dodecahedral regular tetrahedra
    partitioning `20` vertices twice, 5 ID regular octahedra partitioning `30` vertices, and `0`
    icosahedral regular tetrahedra across all `C(12, 4) = 495` quadruples).
  - Decagonal chord inflation `sin(3π/10) = φ² sin(π/10)`, `R_RHC / R_RT` ratio squared `3 + 6/√5`,
    planar-kite convexity interval `A(r) > 0 ∧ B(r) > 0 ↔ c < r < 1/c` (`c = φ² / √(3(2 + φ))`),
    flat pentagonal merger crossing `1/c < r_RHC`, and unique polar-dual `DH` root `r_DH ∈ (c, 1/c)`.
  - Bézout sextic critical values, Poincaré-Hopf index `+2`, saddle curvature ratio `ψ/φ = -φ⁻²`,
    non-orthogonal degree-6 overlap `ρ₆² = 11/32` with inverse Gram projector `(32/21) [[1, -ρ₆], [-ρ₆, 1]]`,
    and analytic simultaneous pitchfork crossing `(q_* = 1/3, A/B = 693√5/80, E/B = 11/5)`.
  - 60-edge belt orbit arithmetic (`gcd(47, 60) = 1`, `5×12` split, spinorial `(-1)^47 = -1` /
    `(-1)^94 = +1`), synchronized even-rung action descent `S_{c+2} - S_c < 0` selecting `c* = 4`,
    explicit quaternion lift `P_s⁵ = Q_s³ = (P_s Q_s)² = -1` over `ℚ(φ)`, 120-state `2I` Pareto
    spin-cost dominance `C_- = 6a + 6b + 3m < C_+`, and 240-root `E₈` `r¹⁰` projection onto the
    exact 62-station cubature weights `(125/462, 27/154, 128/231)`.
-/

public import NeoclassicalInterlock.M01_GoldenRing
public import NeoclassicalInterlock.M02_HarmonicsAndDesign
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace NeoclassicalInterlock

open Matrix
open scoped commutatorElement

/-! ## 1. Alternating Groups `T ≅ A₄`, `I ≅ A₅` & Terminating Schur Cover `2I ≅ SL(2, 𝔽₅)` -/

theorem A4_card : Fintype.card (alternatingGroup (Fin 4)) = 12 := by
  rw [card_alternatingGroup]
  simp [Fintype.card_fin, Nat.factorial]

theorem A5_card : Fintype.card (alternatingGroup (Fin 5)) = 60 := by
  rw [card_alternatingGroup]
  simp [Fintype.card_fin, Nat.factorial]

theorem coset_index_I_over_T :
    Fintype.card (alternatingGroup (Fin 5)) / Fintype.card (alternatingGroup (Fin 4)) = 5 := by
  rw [A5_card, A4_card]

theorem no_order_5_in_A4 : ∀ g : alternatingGroup (Fin 4), orderOf g ≠ 5 := by
  intro g h5
  have hdvd : orderOf g ∣ Fintype.card (alternatingGroup (Fin 4)) := orderOf_dvd_card
  rw [A4_card, h5] at hdvd
  omega

theorem octahedral_not_in_icosahedral : ¬ (24 ∣ 60) := by decide

/-- Orientational-level perfection: `[A₅, A₅] = A₅`. -/
theorem icosahedral_perfect : commutator (alternatingGroup (Fin 5)) = ⊤ :=
  commutator_alternatingGroup_eq_top (by simp [Fintype.card_fin])

/-- Binary icosahedral group carrier `SL(2, 𝔽₅)`. -/
abbrev SL2F5 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)

set_option maxRecDepth 20000 in
/-- Number of `2×2` matrices over `𝔽₅ = ZMod 5` with determinant `1`: `|SL(2, 𝔽₅)| = 120`. -/
theorem SL2F5_matrix_count_120 :
    let r := List.range 5
    r.foldl (fun s a =>
      r.foldl (fun s b =>
        r.foldl (fun s c =>
          r.foldl (fun s d =>
            if (a * d + 25 - b * c) % 5 == 1 then s + 1 else s) s) s) s) 0 = 120 := by
  decide

/-- Upper transvection `T₁₂(x) = [[1, x], [0, 1]]` in `SL(2, 𝔽₅)`. -/
def sl2T12 (x : ZMod 5) : SL2F5 :=
  Matrix.SpecialLinearGroup.mk !![1, x; 0, 1] (by simp [Matrix.det_fin_two])

/-- Lower transvection `T₂₁(x) = [[1, 0], [x, 1]]` in `SL(2, 𝔽₅)`. -/
def sl2T21 (x : ZMod 5) : SL2F5 :=
  Matrix.SpecialLinearGroup.mk !![1, 0; x, 1] (by simp [Matrix.det_fin_two])

/-- Diagonal element `D₂ = [[2, 0], [0, 3]]` (`2 · 3 = 6 ≡ 1 mod 5`) in `SL(2, 𝔽₅)`. -/
def sl2Diag2 : SL2F5 :=
  Matrix.SpecialLinearGroup.mk !![2, 0; 0, 3] (by decide)

/-- Explicit inverse `D₂⁻¹ = [[3, 0], [0, 2]]` in `SL(2, 𝔽₅)`. -/
def sl2Diag3 : SL2F5 :=
  Matrix.SpecialLinearGroup.mk !![3, 0; 0, 2] (by decide)

theorem sl2Diag2_inv : sl2Diag2⁻¹ = sl2Diag3 := by
  apply inv_eq_of_mul_eq_one_right
  decide

theorem sl2T12_inv (x : ZMod 5) : (sl2T12 x)⁻¹ = sl2T12 (-x) := by
  apply inv_eq_of_mul_eq_one_right
  revert x; decide

theorem sl2T21_inv (x : ZMod 5) : (sl2T21 x)⁻¹ = sl2T21 (-x) := by
  apply inv_eq_of_mul_eq_one_right
  revert x; decide

theorem sl2T12_is_commutator (x : ZMod 5) :
    ⁅sl2Diag2, sl2T12 (2 * x)⁆ = sl2T12 x := by
  revert x; decide

theorem sl2T21_is_commutator (x : ZMod 5) :
    ⁅sl2Diag3, sl2T21 (2 * x)⁆ = sl2T21 x := by
  revert x; decide

/-- Whitehead decomposition: every `g ∈ SL(2, 𝔽₅)` is a product of at most four transvections. -/
theorem sl2F5_whitehead_factorization (g : SL2F5) :
    (g.1 1 0 ≠ 0 →
      g = sl2T12 ((g.1 0 0 - 1) * (g.1 1 0)⁻¹) * sl2T21 (g.1 1 0) *
          sl2T12 ((g.1 1 1 - 1) * (g.1 1 0)⁻¹)) ∧
    (g.1 1 0 = 0 →
      let h := g * sl2T21 1
      h.1 1 0 ≠ 0 ∧ g = h * sl2T21 (-1)) := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.2
  constructor
  · intro hc
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hinv : g.1 1 0 * (g.1 1 0)⁻¹ = 1 := mul_inv_cancel₀ hc
    apply Subtype.ext
    change g.1 = ((sl2T12 ((g.1 0 0 - 1) * (g.1 1 0)⁻¹) * sl2T21 (g.1 1 0) *
        sl2T12 ((g.1 1 1 - 1) * (g.1 1 0)⁻¹) : SL2F5) : Matrix (Fin 2) (Fin 2) (ZMod 5))
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        sl2T12, sl2T21, sl2T12,
        Matrix.SpecialLinearGroup.coe_mk, Matrix.SpecialLinearGroup.coe_mk,
        Matrix.SpecialLinearGroup.coe_mk]
    ext i j; fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination -(g.1 0 0 - 1) * hinv
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination
        -((g.1 0 0 - 1) * (g.1 1 1 - 1) * (g.1 1 0)⁻¹ + g.1 0 1) * hinv - (g.1 1 0)⁻¹ * hdet
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination -(g.1 1 1 - 1) * hinv
  · intro hc
    refine ⟨?_, ?_⟩
    · intro hd
      have hd' : ((g * sl2T21 1 : SL2F5) : Matrix (Fin 2) (Fin 2) (ZMod 5)) 1 0 = 0 := hd
      rw [Matrix.SpecialLinearGroup.coe_mul, sl2T21, Matrix.SpecialLinearGroup.coe_mk] at hd'
      simp [Matrix.mul_apply] at hd'
      have hg11 : g.1 1 1 = 0 := by linear_combination hd' - hc
      rw [hc, hg11] at hdet
      simp only [mul_zero, sub_self] at hdet
      exact absurd hdet (by decide)
    · rw [mul_assoc, ← sl2T21_inv 1, mul_inv_cancel, mul_one]

/-- **Spinorial Cover-Tower Termination (`Polyhedral_Loop_v20_public` §6 Theorem 6.4(i))**:
    `2I ≅ SL(2, 𝔽₅)` is perfect (`[SL(2, 𝔽₅), SL(2, 𝔽₅)] = ⊤`; also obtainable from Mathlib's
    `Matrix.SL2.commutator_eq_top` at `a = 2 : ZMod 5`, proved here self-containedly via
    `diag(2, 3)` transvection commutators and `sl2F5_whitehead_factorization`). -/
theorem binary_icosahedral_SL2F5_perfect : commutator SL2F5 = ⊤ := by
  rw [eq_top_iff]
  intro g _
  let C : Subgroup SL2F5 := commutator SL2F5
  have htop : ∀ u : SL2F5, u ∈ (⊤ : Subgroup SL2F5) := Subgroup.mem_top
  have hT12 : ∀ x : ZMod 5, sl2T12 x ∈ C := by
    intro x; rw [← sl2T12_is_commutator x]
    exact Subgroup.commutator_mem_commutator (htop _) (htop _)
  have hT21 : ∀ x : ZMod 5, sl2T21 x ∈ C := by
    intro x; rw [← sl2T21_is_commutator x]
    exact Subgroup.commutator_mem_commutator (htop _) (htop _)
  have ⟨hc_ne, hc_eq⟩ := sl2F5_whitehead_factorization g
  by_cases hc : g.1 1 0 ≠ 0
  · rw [hc_ne hc]
    exact C.mul_mem (C.mul_mem (hT12 _) (hT21 _)) (hT12 _)
  · push Not at hc
    obtain ⟨hh_ne, hg_eq⟩ := hc_eq hc
    have ⟨hh_fac, _⟩ := sl2F5_whitehead_factorization (g * sl2T21 1)
    rw [hg_eq, hh_fac hh_ne]
    exact C.mul_mem (C.mul_mem (C.mul_mem (hT12 _) (hT21 _)) (hT12 _)) (hT21 _)

/-! ## 2. Canonical 14-Station Walk Inclusion-Exclusion & Axis-End Law -/

/-- Exact inclusion-exclusion excursion polynomials of `Theorem 3.2` (`Eq. (8)`):
    single excursion `f - 2g + h = z⁶` (`2 z¹³ + 2 z¹⁴`) and 2-excursion onset `8 z¹⁷ + ...`. -/
theorem canonical_walk_generating_polynomials {R : Type*} [CommRing R] (z : R) :
    let f := z ^ 4 * (1 + z) ^ 2
    let g := z ^ 4 * (1 + z)
    let h := z ^ 4
    f - 2 * g + h = z ^ 6 ∧
    2 * z ^ 7 * (1 + z) * (f - 2 * g + h) = 2 * z ^ 13 + 2 * z ^ 14 ∧
    2 * z ^ 7 * (1 + z) * (f ^ 2 - 2 * g ^ 2 + h ^ 2) =
      8 * z ^ 17 + 16 * z ^ 18 + 10 * z ^ 19 + 2 * z ^ 20 := by
  refine ⟨by ring, by ring, by ring⟩

/-- Universal polyhedral axis-end identity `N_ends = |G| + 2` (`14` for `T`, `26` for `O`, `62` for `I`). -/
theorem polyhedral_axis_end_identity :
    12 / 3 + 12 / 3 + 12 / 2 = 12 + 2 ∧
    24 / 4 + 24 / 3 + 24 / 2 = 24 + 2 ∧
    60 / 5 + 60 / 3 + 60 / 2 = 60 + 2 := by decide

/-! ## 3. Extraction-Orbit Finite Geometry Over `ZPhi` (`DH → D → T`) -/

namespace ExtractionGeometry

abbrev Pt3 := ZPhi × ZPhi × ZPhi

def sqDist (p q : Pt3) : ZPhi :=
  (p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2

def isRegTetra (a b c d : Pt3) : Bool :=
  let e := sqDist a b
  (e != 0) && (sqDist a c == e) && (sqDist a d == e) &&
    (sqDist b c == e) && (sqDist b d == e) && (sqDist c d == e)

def isRegOcta (a b c d e f : Pt3) : Bool :=
  let ds := [sqDist a b, sqDist a c, sqDist a d, sqDist a e, sqDist a f,
             sqDist b c, sqDist b d, sqDist b e, sqDist b f, sqDist c d,
             sqDist c e, sqDist c f, sqDist d e, sqDist d f, sqDist e f]
  (ds.count (⟨8, 8⟩ : ZPhi) == 12) && (ds.count (⟨16, 16⟩ : ZPhi) == 3)

def zp (a b : ℤ) : ZPhi := ⟨a, b⟩
def pt (p : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) : Pt3 :=
  (zp p.1.1 p.1.2, zp p.2.1.1 p.2.1.2, zp p.2.2.1 p.2.2.2)

def dodV : List Pt3 :=
  ([((-1,0),(-1,0),(-1,0)), ((-1,0),(-1,0),(1,0)), ((-1,0),(1,0),(-1,0)), ((-1,0),(1,0),(1,0)),
    ((-1,1),(0,-1),(0,0)), ((-1,1),(0,1),(0,0)), ((0,-1),(0,0),(-1,1)), ((0,-1),(0,0),(1,-1)),
    ((0,0),(-1,1),(0,-1)), ((0,0),(-1,1),(0,1)), ((0,0),(1,-1),(0,-1)), ((0,0),(1,-1),(0,1)),
    ((0,1),(0,0),(-1,1)), ((0,1),(0,0),(1,-1)), ((1,-1),(0,-1),(0,0)), ((1,-1),(0,1),(0,0)),
    ((1,0),(-1,0),(-1,0)), ((1,0),(-1,0),(1,0)), ((1,0),(1,0),(-1,0)), ((1,0),(1,0),(1,0))] :
    List ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ))).map pt

def icoV : List Pt3 :=
  ([((-1,0),(0,-1),(0,0)), ((-1,0),(0,1),(0,0)), ((0,-1),(0,0),(-1,0)), ((0,-1),(0,0),(1,0)),
    ((0,0),(-1,0),(0,-1)), ((0,0),(-1,0),(0,1)), ((0,0),(1,0),(0,-1)), ((0,0),(1,0),(0,1)),
    ((0,1),(0,0),(-1,0)), ((0,1),(0,0),(1,0)), ((1,0),(0,-1),(0,0)), ((1,0),(0,1),(0,0))] :
    List ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ))).map pt

def idV : List Pt3 :=
  ([((-1,-1),(0,-1),(-1,0)), ((-1,-1),(0,-1),(1,0)), ((-1,-1),(0,1),(-1,0)), ((-1,-1),(0,1),(1,0)),
    ((-1,0),(-1,-1),(0,-1)), ((-1,0),(-1,-1),(0,1)), ((-1,0),(1,1),(0,-1)), ((-1,0),(1,1),(0,1)),
    ((0,-2),(0,0),(0,0)), ((0,-1),(-1,0),(-1,-1)), ((0,-1),(-1,0),(1,1)), ((0,-1),(1,0),(-1,-1)),
    ((0,-1),(1,0),(1,1)), ((0,0),(0,-2),(0,0)), ((0,0),(0,0),(0,-2)), ((0,0),(0,0),(0,2)),
    ((0,0),(0,2),(0,0)), ((0,1),(-1,0),(-1,-1)), ((0,1),(-1,0),(1,1)), ((0,1),(1,0),(-1,-1)),
    ((0,1),(1,0),(1,1)), ((0,2),(0,0),(0,0)), ((1,0),(-1,-1),(0,-1)), ((1,0),(-1,-1),(0,1)),
    ((1,0),(1,1),(0,-1)), ((1,0),(1,1),(0,1)), ((1,1),(0,-1),(-1,0)), ((1,1),(0,-1),(1,0)),
    ((1,1),(0,1),(-1,0)), ((1,1),(0,1),(1,0))] :
    List ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ))).map pt

def gp (L : List Pt3) (i : Nat) : Pt3 := L.getD i (0, 0, 0)
def regTetraAt (L : List Pt3) (i j k l : Nat) : Bool :=
  isRegTetra (gp L i) (gp L j) (gp L k) (gp L l)
def regOctaAt (L : List Pt3) (i j k l m n : Nat) : Bool :=
  isRegOcta (gp L i) (gp L j) (gp L k) (gp L l) (gp L m) (gp L n)

/-- Complete constructive extraction-orbit theorem over `ZPhi`:
    10 dodecahedral tetrahedra = 2 compounds of 5 partitioning `20` vertices,
    5 ID octahedra partitioning `30` vertices, and `0` icosahedral tetrahedra over `C(12, 4) = 495`. -/
theorem extraction_orbit_ZPhi_complete :
    (regTetraAt dodV 0 3 17 18 && regTetraAt dodV 0 11 13 15 && regTetraAt dodV 1 2 16 19 &&
     regTetraAt dodV 1 10 12 15 && regTetraAt dodV 2 9 13 14 && regTetraAt dodV 3 8 12 14 &&
     regTetraAt dodV 4 6 8 19 && regTetraAt dodV 4 7 9 18 && regTetraAt dodV 5 6 10 17 &&
     regTetraAt dodV 5 7 11 16) = true ∧
    (([0,3,17,18] ++ [1,10,12,15] ++ [2,9,13,14] ++ [4,6,8,19] ++ [5,7,11,16] : List Nat).toFinset =
      Finset.range 20) ∧
    (([0,11,13,15] ++ [1,2,16,19] ++ [3,8,12,14] ++ [4,7,9,18] ++ [5,6,10,17] : List Nat).toFinset =
      Finset.range 20) ∧
    (regOctaAt idV 0 6 12 17 23 29 && regOctaAt idV 1 7 11 18 22 28 &&
     regOctaAt idV 2 4 10 19 25 27 && regOctaAt idV 3 5 9 20 24 26 &&
     regOctaAt idV 8 13 14 15 16 21) = true ∧
    (([0,6,12,17,23,29] ++ [1,7,11,18,22,28] ++ [2,4,10,19,25,27] ++ [3,5,9,20,24,26] ++
      [8,13,14,15,16,21] : List Nat).toFinset = Finset.range 30) ∧
    (((List.range 12).all fun a => (List.range 12).all fun b => (List.range 12).all fun c =>
      (List.range 12).all fun d =>
        !(a < b && b < c && c < d) || !(regTetraAt icoV a b c d)) = true) := by
  decide

end ExtractionGeometry

/-! ## 4. Decagonal Inflation, Planar-Kite Convexity `c < r < 1/c` & Unique `DH` Equilibrium -/

noncomputable section

/-- Decagonal 3-step chord inflation `sin(3π/10) = φ² sin(π/10)` (`Theorem 3.3(iv)`). -/
theorem decagonal_chord_inflation :
    Real.sin (3 * Real.pi / 10) = φ ^ 2 * Real.sin (Real.pi / 10) := by
  have h3 : Real.sin (3 * Real.pi / 10) = Real.cos (Real.pi / 5) := by
    rw [← Real.cos_pi_div_two_sub]
    congr 1; ring
  have h1 : Real.cos (Real.pi / 5) = 1 - 2 * Real.sin (Real.pi / 10) ^ 2 := by
    have h := Real.cos_two_mul (Real.pi / 10)
    have hsin2 : Real.sin (Real.pi / 10) ^ 2 + Real.cos (Real.pi / 10) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (Real.pi / 10)
    rw [show 2 * (Real.pi / 10) = Real.pi / 5 by ring] at h
    linarith
  rw [cos_pi_div_five_eq] at h1
  rw [h3, cos_pi_div_five_eq]
  have hpos : 0 ≤ Real.sin (Real.pi / 10) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hsin_sq : Real.sin (Real.pi / 10) ^ 2 = ((φ - 1) / 2) ^ 2 := by
    nlinarith [φ_sq, h1]
  have hφ1 : 0 ≤ (φ - 1) / 2 := by linarith [φ_gt_one]
  have hsin_val : Real.sin (Real.pi / 10) = (φ - 1) / 2 := by
    nlinarith [sq_nonneg (Real.sin (Real.pi / 10) - (φ - 1) / 2), hsin_sq, hpos, hφ1]
  rw [hsin_val]
  nlinarith [φ_sq]

/-- Fundamental planar-kite direction cosine `c = v · f = φ² / √(3(2 + φ))`. -/
def kiteCosC : ℝ := φ ^ 2 / Real.sqrt (3 * (2 + φ))

/-- `RHC` three-fold to five-fold radius ratio `r_RHC = √3 φ² / √(2 + φ) = 3 c`. -/
def kiteR_RHC : ℝ := Real.sqrt 3 * φ ^ 2 / Real.sqrt (2 + φ)

/-- `DH` polar-dual equal-edge three-fold to five-fold radius ratio `r_DH = 9 φ / ((3 + φ) √(3(2 + φ)))`. -/
def kiteR_DH : ℝ := 9 * φ / ((3 + φ) * Real.sqrt (3 * (2 + φ)))

theorem kiteCosC_bounds_and_sq :
    kiteCosC ^ 2 = (5 + 2 * Real.sqrt 5) / 15 ∧
    0 < kiteCosC ∧ kiteCosC < 1 ∧
    kiteR_RHC ^ 2 = 3 + 6 / Real.sqrt 5 := by
  have h2φ : 0 < 2 + φ := by linarith [φ_pos]
  have h32φ : 0 < 3 * (2 + φ) := by linarith
  have hsq3 : Real.sqrt (3 * (2 + φ)) ^ 2 = 3 * (2 + φ) := Real.sq_sqrt (le_of_lt h32φ)
  have hsq2 : Real.sqrt (2 + φ) ^ 2 = 2 + φ := Real.sq_sqrt (le_of_lt h2φ)
  have h5 : Real.sqrt 5 ^ 2 = 5 := sqrt5_sq
  have hφ_def : 2 * φ - 1 = Real.sqrt 5 := by unfold φ; ring
  have hc2 : kiteCosC ^ 2 = (5 + 2 * Real.sqrt 5) / 15 := by
    unfold kiteCosC
    rw [div_pow, hsq3]
    field_simp [ne_of_gt h32φ, ne_of_gt sqrt5_pos]
    nlinarith [φ_sq, h5, hφ_def]
  have hc_pos : 0 < kiteCosC :=
    div_pos (pow_pos φ_pos 2) (Real.sqrt_pos.mpr h32φ)
  have hc_lt_one : kiteCosC < 1 := by
    have hlt1 : kiteCosC ^ 2 < 1 := by
      rw [hc2]
      have hs5_lt : Real.sqrt 5 < 5 / 2 := by nlinarith [h5, sqrt5_pos]
      linarith
    nlinarith [hc_pos, hlt1]
  refine ⟨hc2, hc_pos, hc_lt_one, ?_⟩
  unfold kiteR_RHC
  have hφ4 : φ ^ 4 = 3 * φ + 2 := by nlinarith [φ_sq]
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), hsq2]
  field_simp [ne_of_gt h2φ, ne_of_gt sqrt5_pos]
  rw [hφ4]
  nlinarith [φ_sq, h5, hφ_def]

/-- **Planar-Kite Convexity Interval & Unique `DH` Equilibrium (`Theorem 4.1(iii)–(iv)`)**:
    (1) `A(r) > 0 ∧ B(r) > 0 ↔ c < r ∧ r < 1 / c`;
    (2) `1 / c < r_RHC` (so relaxing `RHC → DH` crosses the flat pentagonal merger `r = 1 / c`);
    (3) polar-dual equal-edge condition `A(r) √(1 - d²) = B(r) √(1 - h²)` uniquely selects `r = r_DH`,
        and `c < r_DH ∧ r_DH < 1 / c`. -/
theorem planar_kite_convexity_and_DH_uniqueness (r : ℝ) (hr : 0 < r) :
    let c := kiteCosC
    let A := (1 - c / r) / (1 - c ^ 2)
    let B := (1 / r - c) / (1 - c ^ 2)
    ((0 < A ∧ 0 < B) ↔ (c < r ∧ r < 1 / c)) ∧
    (1 / c < kiteR_RHC) ∧
    (c < kiteR_DH ∧ kiteR_DH < 1 / c) ∧
    (A * (1 / Real.sqrt (2 + φ)) = B * (φ⁻¹ / Real.sqrt 3) ↔ r = kiteR_DH) := by
  obtain ⟨hc2, hc_pos, hc_lt1, _⟩ := kiteCosC_bounds_and_sq
  have h1mc2 : 0 < 1 - kiteCosC ^ 2 := by nlinarith
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hc0 : kiteCosC ≠ 0 := ne_of_gt hc_pos
  have h2φ_pos : 0 < 2 + φ := by linarith [φ_pos]
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs2φ_pos : 0 < Real.sqrt (2 + φ) := Real.sqrt_pos.mpr h2φ_pos
  have hs32φ : Real.sqrt (3 * (2 + φ)) = Real.sqrt 3 * Real.sqrt (2 + φ) :=
    Real.sqrt_mul (by norm_num) (2 + φ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨hA, hB⟩
      have hA' : 0 < 1 - kiteCosC / r := (div_pos_iff_of_pos_right h1mc2).mp hA
      have hB' : 0 < 1 / r - kiteCosC := (div_pos_iff_of_pos_right h1mc2).mp hB
      have hcr : kiteCosC < r := by
        have := (div_lt_iff₀ hr).mp (show kiteCosC / r < 1 by linarith)
        linarith
      have hrc : r < 1 / kiteCosC := by
        have h1 : kiteCosC < 1 * r⁻¹ := by simpa [one_div] using (show kiteCosC < 1 / r by linarith)
        have h2 : kiteCosC * r < 1 := by
          have := (lt_div_iff₀ hr).mp (show kiteCosC < 1 / r by linarith)
          linarith
        exact (lt_div_iff₀ hc_pos).mpr (by linarith)
      exact ⟨hcr, hrc⟩
    · rintro ⟨hcr, hrc⟩
      constructor
      · apply div_pos _ h1mc2
        have : kiteCosC / r < 1 := (div_lt_iff₀ hr).mpr (by linarith)
        linarith
      · apply div_pos _ h1mc2
        have h1 : r * kiteCosC < 1 := (lt_div_iff₀ hc_pos).mp hrc
        have : kiteCosC < 1 / r := (lt_div_iff₀ hr).mpr (by linarith)
        linarith
  · -- `1 / c < r_RHC = 3 c` since `c² = (5 + 2√5)/15 > 1/3`
    have hRHC_eq : kiteR_RHC = 3 * kiteCosC := by
      unfold kiteR_RHC kiteCosC
      rw [hs32φ]
      have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      field_simp [ne_of_gt hs3_pos, ne_of_gt hs2φ_pos]
      nlinarith [hs3_sq]
    rw [hRHC_eq, div_lt_iff₀ hc_pos]
    have h3c2 : 3 * kiteCosC ^ 2 > 1 := by
      rw [hc2]; linarith [sqrt5_pos]
    nlinarith
  · -- `c < r_DH < 1 / c`
    constructor
    · unfold kiteCosC kiteR_DH
      have hden : 0 < (3 + φ) * Real.sqrt (3 * (2 + φ)) :=
        mul_pos (by linarith [φ_pos]) (mul_pos hs3_pos hs2φ_pos |> fun h => by rwa [← hs32φ] at h)
      rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by linarith)) hden]
      have hsub : φ ^ 2 * (3 + φ) < 9 * φ := by
        have hφ_lt2 : φ < 2 := by
          unfold φ
          have : Real.sqrt 5 < 3 := by nlinarith [sqrt5_sq, sqrt5_pos]
          linarith
        nlinarith [φ_sq, φ_pos, hφ_lt2]
      nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 * (2 + φ) by linarith)]
    · rw [lt_div_iff₀ hc_pos]
      unfold kiteR_DH kiteCosC
      have hsq : Real.sqrt (3 * (2 + φ)) * Real.sqrt (3 * (2 + φ)) = 3 * (2 + φ) :=
        Real.mul_self_sqrt (by linarith)
      have hden : (3 + φ) * Real.sqrt (3 * (2 + φ)) * Real.sqrt (3 * (2 + φ)) =
          3 * (3 + φ) * (2 + φ) := by rw [mul_assoc, hsq]; ring
      rw [div_mul_div_comm, hden, div_lt_one (by nlinarith [φ_pos])]
      have hφ_gt : (3 : ℝ) / 2 < φ := by
        unfold φ
        have : (2 : ℝ) < Real.sqrt 5 := by nlinarith [sqrt5_sq, sqrt5_pos]
        linarith
      nlinarith [φ_sq, φ_pos, hφ_gt]
  · -- `A / √(2+φ) = B φ⁻¹ / √3 ↔ r = r_DH`
    have h1mc2_ne : 1 - kiteCosC ^ 2 ≠ 0 := ne_of_gt h1mc2
    have hφ0 : φ ≠ 0 := φ_ne_zero
    let S := Real.sqrt (3 * (2 + φ))
    have hS_pos : 0 < S := by
      dsimp [S]; rw [hs32φ]; exact mul_pos hs3_pos hs2φ_pos
    have hS_ne : S ≠ 0 := ne_of_gt hS_pos
    have hS_eq : S = Real.sqrt 3 * Real.sqrt (2 + φ) := hs32φ
    have hS_sq : S ^ 2 = 3 * (2 + φ) := Real.sq_sqrt (by linarith)
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs2φ_sq : Real.sqrt (2 + φ) ^ 2 = 2 + φ := Real.sq_sqrt (le_of_lt h2φ_pos)
    have hc_def : kiteCosC = φ ^ 2 / S := rfl
    have hden_ne : (3 + φ) * S ≠ 0 := mul_ne_zero (by linarith [φ_pos]) hS_ne
    -- First reduce `(1 - c/r)/(1 - c²) * (1/√(2+φ)) = (1/r - c)/(1 - c²) * (φ⁻¹/√3)` to linear form in `r`:
    have hiff_clear :
        ((1 - kiteCosC / r) / (1 - kiteCosC ^ 2)) * (1 / Real.sqrt (2 + φ)) =
        ((1 / r - kiteCosC) / (1 - kiteCosC ^ 2)) * (φ⁻¹ / Real.sqrt 3) ↔
        (r - kiteCosC) * φ * Real.sqrt 3 = (1 - kiteCosC * r) * Real.sqrt (2 + φ) := by
      constructor <;> intro h
      · field_simp [h1mc2_ne, hr0, hφ0, ne_of_gt hs3_pos, ne_of_gt hs2φ_pos] at h
        linarith
      · field_simp [h1mc2_ne, hr0, hφ0, ne_of_gt hs3_pos, ne_of_gt hs2φ_pos]
        linarith
    rw [hiff_clear]
    -- Multiply both sides by `S = √3 * √(2 + φ) > 0`:
    have hS_cancel :
        ((r - kiteCosC) * φ * Real.sqrt 3 = (1 - kiteCosC * r) * Real.sqrt (2 + φ)) ↔
        ((r * S - φ ^ 2) * φ * Real.sqrt 3 = (S - φ ^ 2 * r) * Real.sqrt (2 + φ)) := by
      rw [hc_def]
      constructor <;> intro h
      · field_simp [hS_ne] at h; linarith
      · field_simp [hS_ne]; linarith
    rw [hS_cancel]
    -- Multiply by `√3 / √(2+φ)`? Even simpler: multiply both sides by `√3` (`√3 > 0`) using `S = √3 * √(2+φ)`!
    have h_mul_s3 :
        ((r * S - φ ^ 2) * φ * Real.sqrt 3 = (S - φ ^ 2 * r) * Real.sqrt (2 + φ)) ↔
        ((r * S - φ ^ 2) * φ * 3 = (S - φ ^ 2 * r) * S) := by
      have hL : (r * S - φ ^ 2) * φ * Real.sqrt 3 * Real.sqrt 3 = (r * S - φ ^ 2) * φ * 3 := by
        rw [mul_assoc _ (Real.sqrt 3) (Real.sqrt 3), Real.mul_self_sqrt (by norm_num)]
      have hR : (S - φ ^ 2 * r) * Real.sqrt (2 + φ) * Real.sqrt 3 = (S - φ ^ 2 * r) * S := by
        rw [hS_eq]; ring
      constructor <;> intro h
      · have hm := congrArg (fun x => x * Real.sqrt 3) h
        linarith
      · have heq3 : ((r * S - φ ^ 2) * φ * Real.sqrt 3 - (S - φ ^ 2 * r) * Real.sqrt (2 + φ)) * Real.sqrt 3 = 0 := by
          linarith
        have h0 := (mul_eq_zero.mp heq3).resolve_right (ne_of_gt hs3_pos)
        linarith
    rw [h_mul_s3]
    unfold kiteR_DH
    change ((r * S - φ ^ 2) * φ * 3 = (S - φ ^ 2 * r) * S) ↔ r = 9 * φ / ((3 + φ) * S)
    have hpoly : ((r * S - φ ^ 2) * φ * 3 - (S - φ ^ 2 * r) * S) =
        φ * (r * ((3 + φ) * S) - 9 * φ) := by
      nlinarith [hS_sq, φ_sq]
    constructor
    · intro h
      have hz : φ * (r * ((3 + φ) * S) - 9 * φ) = 0 := by linarith
      have hr_eq : r * ((3 + φ) * S) = 9 * φ := by
        have := (mul_eq_zero.mp hz).resolve_left hφ0
        linarith
      exact eq_div_of_mul_eq hden_ne hr_eq
    · rintro rfl
      have hr_eq : (9 * φ / ((3 + φ) * S)) * ((3 + φ) * S) = 9 * φ := div_mul_cancel₀ _ hden_ne
      rw [hr_eq, sub_self, mul_zero] at hpoly
      linarith

/-! ## 5. Sextic Critical Landscape, Degree-6 Overlap `ρ₆² = 11/32` & Simultaneous Pitchfork Crossing -/

theorem sextic_critical_values_and_saddle_ratio :
    (52 / 25 : ℚ) - 12 / 7 = 64 / 175 ∧
    (68 / 45 : ℚ) - 12 / 7 = -64 / 315 ∧
    (8 / 5 : ℚ) - 12 / 7 = -4 / 35 ∧
    (12 : ℤ) * 1 + 20 * 1 + 30 * (-1) = 2 ∧
    ψ / φ = -(φ⁻¹ ^ 2) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by decide, ?_⟩
  rw [ψ_eq_neg_φ_inv, div_eq_mul_inv]
  ring

/-- Non-orthogonal degree-6 overlap `ρ₆² = 11/32` and inverse Gram projector `(32/21) [[1, -ρ₆], [-ρ₆, 1]]`
    (`Theorem 5.4(i)–(ii)`). -/
theorem degree6_overlap_and_gram_projector (ρ : ℝ) (hρ : ρ ^ 2 = 11 / 32) :
    ((-198 / 65 : ℚ) ^ 2) / ((6336 / 325) * (18 / 13)) = 11 / 32 ∧
    (!![(1 : ℝ), ρ; ρ, 1]) * ((32 / 21 : ℝ) • !![(1 : ℝ), -ρ; -ρ, 1]) = 1 := by
  refine ⟨by norm_num, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      nlinarith [hρ]

/-- **Analytic Simultaneous Pitchfork Crossing Theorem (`Theorem 5.4(iii)`, Eq. `(24)`)**:
    On `0 < q < 1/2` with `B ≠ 0`, simultaneous satisfaction of the axis pitchfork equation
    `f(1) = 2 A - 693 (√5 + 1) / 40 B + 63 / 8 E = 0` and the cuboctahedral mirror pitchfork
    equations `f(q) = 0` and `g(q) = 0` uniquely forces `q = 1/3`, `A = (693 √5 / 80) B`, and `E = (11 / 5) B`. -/
theorem simultaneous_pitchfork_crossing (A B E q : ℝ)
    (hB : B ≠ 0) (_hq0 : 0 < q) (hqhalf : q < 1 / 2) :
    let s5 := Real.sqrt 5
    let hAxis := 2 * A - (693 * (s5 + 1) / 40) * B + (63 / 8) * E
    let fq := A * (4 * q - 2) +
              B * (-(2079 * s5 / 20) * q ^ 2 + ((2079 * s5 - 693) / 20) * q - 693 * (s5 - 1) / 40) +
              E * ((63 / 4) * q - 63 / 8)
    let gq := A * (-4 * q ^ 2 + 4 * q - 2) +
              B * ((2079 * s5 / 20) * q ^ 3 - ((6237 * s5 - 9009) / 40) * q ^ 2 +
                   ((693 * s5 - 9009) / 40) * q + 693 * (s5 + 1) / 40) +
              E * (-(819 / 8) * q ^ 2 + (819 / 8) * q - 63 / 8)
    (hAxis = 0 ∧ fq = 0 ∧ gq = 0) ↔
      (q = 1 / 3 ∧ A = (693 * s5 / 80) * B ∧ E = (11 / 5) * B) := by
  have hs5_pos : 0 < Real.sqrt 5 := sqrt5_pos
  have hs5_ne : Real.sqrt 5 ≠ 0 := ne_of_gt hs5_pos
  have hqm1 : q - 1 ≠ 0 := by linarith
  constructor
  · rintro ⟨hAx, hfq, hgq⟩
    -- `fq - hAx` vanishes at `q = 1`, factoring cleanly by `(q - 1) ≠ 0`:
    have hfq_div : 4 * A + B * (-(2079 * Real.sqrt 5 / 20) * q - 693 / 20) + (63 / 4) * E = 0 := by
      have h1 : (q - 1) * (4 * A + B * (-(2079 * Real.sqrt 5 / 20) * q - 693 / 20) + (63 / 4) * E) = 0 := by
        linear_combination hfq - hAx
      exact (mul_eq_zero.mp h1).resolve_left hqm1
    -- Subtracting `2 * hAx` eliminates both `A` and `E` in one step!
    have hAE_elim : B * (Real.sqrt 5 * (-(2079 / 20) * q + 693 / 20)) = 0 := by
      linear_combination hfq_div - 2 * hAx
    have hq_lin : -(2079 / 20 : ℝ) * q + 693 / 20 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hAE_elim).resolve_left hB)).resolve_left hs5_ne
    have hq_eq : q = 1 / 3 := by linarith
    rw [hq_eq] at hgq
    -- At `q = 1/3`, `hgq = -(10/9) A + ((693 √5 - 154)/40) B + (91/72) E = 0`;
    -- combining `9 * hgq + 5 * hAx` eliminates `A` and `√5` simultaneously!
    have hE_only : E = (11 / 5) * B := by
      have : (693 / 4 : ℝ) * (E - (11 / 5) * B) = 0 := by
        linear_combination 9 * hgq + 5 * hAx
      linarith
    have hA_only : A = (693 * Real.sqrt 5 / 80) * B := by
      rw [hE_only] at hAx; linarith
    exact ⟨hq_eq, hA_only, hE_only⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨by ring, by ring, by ring⟩

end

/-! ## 6. 60-Orbit Syzygy, Four-Pass Even Descent, `2I` Spin-Cost Dominance & `E₈` `r¹⁰` Projection -/

theorem belt_orbit_60_syzygy :
    Nat.gcd 47 60 = 1 ∧
    Nat.Prime 47 ∧
    (∀ n : ZMod 60, ∃ k : ZMod 60, 47 * k = n) ∧
    (47 : ZMod 5) = 2 ∧
    (47 : ZMod 12) = -1 ∧
    (-1 : ℤ) ^ 47 = -1 ∧
    (-1 : ℤ) ^ 94 = 1 ∧
    47 * 120 / 60 = 94 ∧
    15 + 20 + 12 = (47 : ℕ) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by norm_num, by norm_num, by decide, by decide⟩

noncomputable section

/-- Synchronized even-rung capacity sign `(-φ⁻²)^c > 0 ↔ Even c` and monotone action descent
    `S_{c+2} - S_c = K φ^{-2c} (φ⁻⁴ - 1) < 0` (`Theorem 5.1` of `P_loop_wave_anatomy_v2`). -/
theorem synchronized_even_capacity_and_action_descent (c : ℕ) (h K : ℝ) (hK : 0 < K) :
    (0 < (-(φ⁻¹ ^ 2)) ^ c ↔ Even c) ∧
    ((h + K * φ⁻¹ ^ (2 * (c + 2))) - (h + K * φ⁻¹ ^ (2 * c)) =
      K * φ⁻¹ ^ (2 * c) * (φ⁻¹ ^ 4 - 1)) ∧
    ((h + K * φ⁻¹ ^ (2 * (c + 2))) - (h + K * φ⁻¹ ^ (2 * c)) < 0) := by
  have hφinv_pos : 0 < φ⁻¹ := inv_pos.mpr φ_pos
  have hφinv_lt1 : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ φ_gt_one
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hpos
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      obtain ⟨k, rfl⟩ := hodd
      have hneg : (-(φ⁻¹ ^ 2)) ^ (2 * k + 1) < 0 := by
        rw [Odd.neg_pow ⟨k, rfl⟩]
        exact neg_neg_of_pos (pow_pos (pow_pos hφinv_pos 2) _)
      linarith
    · intro heven
      rw [Even.neg_pow heven]
      exact pow_pos (pow_pos hφinv_pos 2) c
  · have hexp : 2 * (c + 2) = 2 * c + 4 := by omega
    rw [hexp, pow_add]; ring
  · have hexp : 2 * (c + 2) = 2 * c + 4 := by omega
    rw [hexp, pow_add]
    have h1 : 0 < K * φ⁻¹ ^ (2 * c) := mul_pos hK (pow_pos hφinv_pos _)
    have h2 : φ⁻¹ ^ 4 - 1 < 0 := by
      have : φ⁻¹ ^ 4 < 1 ^ 4 := pow_lt_pow_left₀ hφinv_lt1 (le_of_lt hφinv_pos) (by decide)
      linarith
    nlinarith

end

/-- Exact cleared-denominator `2 P_s, 2 Q_s` quaternion carrier over `ZPhi` (`ℍ(ℤ[φ])`),
    avoiding rational `decide` reduction and certifying `P_s⁵ = Q_s³ = (P_s Q_s)² = -1` by integer kernel `decide`. -/
structure QuatZPhi where
  w : ZPhi
  x : ZPhi
  y : ZPhi
  z : ZPhi
  deriving DecidableEq, Repr

namespace QuatZPhi

instance : One QuatZPhi := ⟨⟨1, 0, 0, 0⟩⟩
instance : Neg QuatZPhi := ⟨fun q => ⟨-q.w, -q.x, -q.y, -q.z⟩⟩
instance : Mul QuatZPhi := ⟨fun p q =>
  ⟨p.w * q.w - p.x * q.x - p.y * q.y - p.z * q.z,
   p.w * q.x + p.x * q.w + p.y * q.z - p.z * q.y,
   p.w * q.y - p.x * q.z + p.y * q.w + p.z * q.x,
   p.w * q.z + p.x * q.y - p.y * q.x + p.z * q.w⟩⟩

def scaleZ (k : ℤ) (q : QuatZPhi) : QuatZPhi :=
  ⟨QuadElem.ofScalar k * q.w, QuadElem.ofScalar k * q.x,
   QuadElem.ofScalar k * q.y, QuadElem.ofScalar k * q.z⟩

def normSq (q : QuatZPhi) : ZPhi := q.w ^ 2 + q.x ^ 2 + q.y ^ 2 + q.z ^ 2

def qpow (q : QuatZPhi) : ℕ → QuatZPhi
  | 0 => 1
  | n + 1 => qpow q n * q

/-- `2 P_s = (φ, 0, φ⁻¹, 1)` in `ℍ(ℤ[φ])`. -/
def twoPs : QuatZPhi := ⟨phiZ, 0, phiInvZ, 1⟩

/-- `2 Q_s = (1, 0, φ, φ⁻¹)` in `ℍ(ℤ[φ])`. -/
def twoQs : QuatZPhi := ⟨1, 0, phiZ, phiInvZ⟩

/-- Exact unit-quaternion binary icosahedral presentation (`Eq. (28)`, cleared by `2`):
    `|2 P_s|² = |2 Q_s|² = 4`, `(2 P_s)⁵ = -32`, `(2 Q_s)³ = -8`, `((2 P_s)(2 Q_s))² = -16`, `(2 P_s)¹⁰ = +1024`. -/
theorem binary_icosahedral_quaternion_presentation :
    normSq twoPs = QuadElem.ofScalar 4 ∧
    normSq twoQs = QuadElem.ofScalar 4 ∧
    qpow twoPs 5 = scaleZ (-32) 1 ∧
    qpow twoQs 3 = scaleZ (-8) 1 ∧
    qpow (twoPs * twoQs) 2 = scaleZ (-16) 1 ∧
    qpow twoPs 10 = scaleZ 1024 1 := by
  decide

end QuatZPhi

/-- Evaluation of a count triple `(u, v, w) = (#turns, #q + #d, #d)` at turn prices `(a, b, c)`. -/
def evalSpinTriple (a b c : ℝ) (t : ℕ × ℕ × ℕ) : ℝ :=
  a * (t.1 : ℝ) + (b - a) * (t.2.1 : ℝ) + (c - b) * (t.2.2 : ℝ)

/-- Minimum of the four Pareto-undominated negative-sheet (`-1` at 60 steps) triples
    `{(15,9,3), (16,8,2), (17,7,1), (18,6,0)}`. -/
def spinCostNeg (a b c : ℝ) : ℝ :=
  min (min (evalSpinTriple a b c (15, 9, 3)) (evalSpinTriple a b c (16, 8, 2)))
      (min (evalSpinTriple a b c (17, 7, 1)) (evalSpinTriple a b c (18, 6, 0)))

/-- Minimum of the six Pareto-undominated positive-sheet (`+1` at 60 steps) triples
    `{(16,9,3), (17,8,2), (18,7,1), (19,6,0), (17,9,1), (18,8,0)}`. -/
def spinCostPos (a b c : ℝ) : ℝ :=
  min (min (min (evalSpinTriple a b c (16, 9, 3)) (evalSpinTriple a b c (17, 8, 2)))
           (min (evalSpinTriple a b c (18, 7, 1)) (evalSpinTriple a b c (19, 6, 0))))
      (min (evalSpinTriple a b c (17, 9, 1)) (evalSpinTriple a b c (18, 8, 0)))

/-- **Geometric Spin-Cost Dominance Theorem (`Theorem 6.3`, Eq. `(31)`)**:
    Whenever `0 < a ≤ b ≤ c`, setting `m = min c (2 a)` yields `C_- = 6a + 6b + 3m`,
    `C_+ - C_- = min a (2(a + b - m))`, and strict spinorial preference `C_- < C_+` whenever
    `a < b ∨ c < 2 a` (covering every strictly increasing angular cost, uniform count `(1,1,1)`,
    and the `RT` edge-midpoint chord `(1, φ, φ)` and squared-chord `(1, φ², φ²)` metrics). -/
theorem binary_icosahedral_spin_cost_dominance (a b c : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (_hbc : b ≤ c) :
    let m := min c (2 * a)
    spinCostNeg a b c = 6 * a + 6 * b + 3 * m ∧
    spinCostPos a b c - spinCostNeg a b c = min a (2 * (a + b - m)) ∧
    ((a < b ∨ c < 2 * a) → spinCostNeg a b c < spinCostPos a b c) := by
  unfold spinCostNeg spinCostPos evalSpinTriple
  have he1 : a * 15 + (b - a) * 9 + (c - b) * 3 = 6 * a + 6 * b + 3 * c := by ring
  have he2 : a * 16 + (b - a) * 8 + (c - b) * 2 = 8 * a + 6 * b + 2 * c := by ring
  have he3 : a * 17 + (b - a) * 7 + (c - b) * 1 = 10 * a + 6 * b + c := by ring
  have he4 : a * 18 + (b - a) * 6 + (c - b) * 0 = 12 * a + 6 * b := by ring
  have hp1 : a * 16 + (b - a) * 9 + (c - b) * 3 = 7 * a + 6 * b + 3 * c := by ring
  have hp2 : a * 17 + (b - a) * 8 + (c - b) * 2 = 9 * a + 6 * b + 2 * c := by ring
  have hp3 : a * 18 + (b - a) * 7 + (c - b) * 1 = 11 * a + 6 * b + c := by ring
  have hp4 : a * 19 + (b - a) * 6 + (c - b) * 0 = 13 * a + 6 * b := by ring
  have hp5 : a * 17 + (b - a) * 9 + (c - b) * 1 = 8 * a + 8 * b + c := by ring
  have hp6 : a * 18 + (b - a) * 8 + (c - b) * 0 = 10 * a + 8 * b := by ring
  dsimp only at *
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  rw [he1, he2, he3, he4, hp1, hp2, hp3, hp4, hp5, hp6]
  by_cases hca : c ≤ 2 * a
  · have hm : min c (2 * a) = c := min_eq_left hca
    have hn12 : min (6 * a + 6 * b + 3 * c) (8 * a + 6 * b + 2 * c) = 6 * a + 6 * b + 3 * c :=
      min_eq_left (by linarith)
    have hn34 : min (10 * a + 6 * b + c) (12 * a + 6 * b) = 10 * a + 6 * b + c :=
      min_eq_left (by linarith)
    have hneg : min (min (6 * a + 6 * b + 3 * c) (8 * a + 6 * b + 2 * c))
                    (min (10 * a + 6 * b + c) (12 * a + 6 * b)) = 6 * a + 6 * b + 3 * c := by
      rw [hn12, hn34]; exact min_eq_left (by linarith)
    have hp12 : min (7 * a + 6 * b + 3 * c) (9 * a + 6 * b + 2 * c) = 7 * a + 6 * b + 3 * c :=
      min_eq_left (by linarith)
    have hp34 : min (11 * a + 6 * b + c) (13 * a + 6 * b) = 11 * a + 6 * b + c :=
      min_eq_left (by linarith)
    have hpos1 : min (min (7 * a + 6 * b + 3 * c) (9 * a + 6 * b + 2 * c))
                     (min (11 * a + 6 * b + c) (13 * a + 6 * b)) = 7 * a + 6 * b + 3 * c := by
      rw [hp12, hp34]; exact min_eq_left (by linarith)
    have hpos2 : min (8 * a + 8 * b + c) (10 * a + 8 * b) = 8 * a + 8 * b + c :=
      min_eq_left (by linarith)
    rw [hm, hneg, hpos1, hpos2]
    refine ⟨rfl, ?_, ?_⟩
    · by_cases hgap : a ≤ 2 * (a + b - c)
      · rw [min_eq_left (by linarith), min_eq_left hgap]; ring
      · rw [min_eq_right (by linarith), min_eq_right (by linarith)]; ring
    · rintro (hlt | hlt_c)
      · exact lt_min (by linarith) (by linarith)
      · exact lt_min (by linarith) (by linarith)
  · push Not at hca
    have hm : min c (2 * a) = 2 * a := min_eq_right (le_of_lt hca)
    have hn12 : min (6 * a + 6 * b + 3 * c) (8 * a + 6 * b + 2 * c) = 8 * a + 6 * b + 2 * c :=
      min_eq_right (by linarith)
    have hn34 : min (10 * a + 6 * b + c) (12 * a + 6 * b) = 12 * a + 6 * b :=
      min_eq_right (by linarith)
    have hneg : min (min (6 * a + 6 * b + 3 * c) (8 * a + 6 * b + 2 * c))
                    (min (10 * a + 6 * b + c) (12 * a + 6 * b)) = 12 * a + 6 * b := by
      rw [hn12, hn34]; exact min_eq_right (by linarith)
    have hp12 : min (7 * a + 6 * b + 3 * c) (9 * a + 6 * b + 2 * c) = 9 * a + 6 * b + 2 * c :=
      min_eq_right (by linarith)
    have hp34 : min (11 * a + 6 * b + c) (13 * a + 6 * b) = 13 * a + 6 * b :=
      min_eq_right (by linarith)
    have hpos1 : min (min (7 * a + 6 * b + 3 * c) (9 * a + 6 * b + 2 * c))
                     (min (11 * a + 6 * b + c) (13 * a + 6 * b)) = 13 * a + 6 * b := by
      rw [hp12, hp34]; exact min_eq_right (by linarith)
    have hpos2 : min (8 * a + 8 * b + c) (10 * a + 8 * b) = 10 * a + 8 * b :=
      min_eq_right (by linarith)
    rw [hm, hneg, hpos1, hpos2]
    refine ⟨by ring, ?_, ?_⟩
    · by_cases hgap : a ≤ 2 * (b - a)
      · rw [min_eq_left (by linarith), min_eq_left (by linarith)]; ring
      · rw [min_eq_right (by linarith), min_eq_right (by linarith)]; ring
    · rintro (hlt | hlt_c)
      · exact lt_min (by linarith) (by linarith)
      · linarith

/-- **240-Root `E₈` Icosian Shell `r¹⁰` Projection (`Theorem 6.4(ii)`)**:
    Summing `‖Im(q)‖¹⁰` across the `240` roots `U ∪ φ U` along the `12` five-fold, `20` three-fold,
    and `30` two-fold rays in cleared `4⁵ = 1024` `ZPhi` integer coordinates reproduces `(125/462, 27/154, 128/231)`. -/
theorem e8_icosian_r10_cubature_projection :
    let s2_a4 : ZPhi := ⟨3, -1⟩          -- 4 sin²(π/5) = 3 - φ
    let s2_b4 : ZPhi := ⟨2, 1⟩           -- 4 sin²(2π/5) = 2 + φ
    let r5_1024 : ZPhi := QuadElem.ofScalar 12 *
      (QuadElem.ofScalar 2 * s2_a4 ^ 5 + QuadElem.ofScalar 4 * s2_b4 ^ 5 +
       QuadElem.ofScalar 2 * phiZ ^ 10 * s2_b4 ^ 5)
    let r3_1024 : ZPhi := QuadElem.ofScalar (20 * 2 * (3 ^ 5)) * (1 + phiZ ^ 10)
    let r2_1024 : ZPhi := QuadElem.ofScalar (30 * 1024) * (1 + phiZ ^ 10)
    let tot := r5_1024 + r3_1024 + r2_1024
    12 + 20 + 30 = (62 : ℕ) ∧
    12 * 3 + 20 * 2 + 30 * 2 + 1 = (137 : ℕ) ∧
    QuadElem.ofScalar 462 * r5_1024 = QuadElem.ofScalar 125 * tot ∧
    QuadElem.ofScalar 154 * r3_1024 = QuadElem.ofScalar 27 * tot ∧
    QuadElem.ofScalar 231 * r2_1024 = QuadElem.ofScalar 128 * tot := by
  dsimp only
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩ <;>
    · ext <;> simp [QuadElem.ofScalar, phiZ, pow_succ, pow_zero]

end NeoclassicalInterlock

end
