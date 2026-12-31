module

/-
  NeoclassicalInterlock/M04_WholeResponseSchur.lean

  Law 2 of the Inter-Proof: Polymorphic Four-Part Bordered Response `(A, s, q, d)`
  unifying Schur elimination, singular-safe 2-mark determinants, silent radial trace
  nodes, zero-diagonal reciprocal coupling, shared two-port dark poles, covariant
  moving-chart transport, and finite detector loading across SixPapers_v3.
-/

public import NeoclassicalInterlock.M01_GoldenRing
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace NeoclassicalInterlock

open Matrix

/-! ## 1. Block-Partitioned Four-Part Bordered Response & Complete Schur Return -/

/-- Block-partitioned linear response `A x = s, r = d + q_b·x_b + q_i·x_i` over any commutative ring `R`,
    splitting boundary variables `B` from internal variables `I`. -/
structure BlockWholeResponse (R : Type*) (B I : Type*) where
  A_bb : Matrix B B R
  A_bi : Matrix B I R
  A_ib : Matrix I B R
  A_ii : Matrix I I R
  s_b  : B → R
  s_i  : I → R
  q_b  : B → R
  q_i  : I → R
  d    : R

/-- Reduced boundary system `(S, s_e, q_e, d_e)` after eliminating internal block `I`. -/
structure ReducedWholeResponse (R : Type*) (B : Type*) where
  S   : Matrix B B R
  s_e : B → R
  q_e : B → R
  d_e : R

namespace BlockWholeResponse

section GeneralBlockSchur
variable {R : Type*} [CommRing R] {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I]

/-- Full readout `r = d + q_b ⬝ᵥ x_b + q_i ⬝ᵥ x_i`. -/
def evalReadout (W : BlockWholeResponse R B I) (x_b : B → R) (x_i : I → R) : R :=
  W.d + dotProduct W.q_b x_b + dotProduct W.q_i x_i

/-- Complete four-part Schur elimination given explicit inverse `J_ii` of `A_ii`
    (`S = A_bb - A_bi J A_ib`, `s_e = s_b - A_bi J s_i`, `q_e = q_b - q_i J A_ib`,
     and fourth direct return `d_e = d + q_i J s_i`). -/
def schurEliminate (W : BlockWholeResponse R B I) (J_ii : Matrix I I R) :
    ReducedWholeResponse R B where
  S   := W.A_bb - W.A_bi * J_ii * W.A_ib
  s_e := W.s_b - (W.A_bi * J_ii).mulVec W.s_i
  q_e := W.q_b - vecMul (vecMul W.q_i J_ii) W.A_ib
  d_e := W.d + dotProduct W.q_i (J_ii.mulVec W.s_i)

/-- **Master Four-Part Block Schur Elimination Theorem**:
    Whenever `J_ii * A_ii = 1`, any full solution `(x_b, x_i)` satisfies both the reduced
    equation `S x_b = s_e` and exact readout preservation `r = d_e + q_e · x_b`. -/
theorem schur_four_return_forward
    (W : BlockWholeResponse R B I) (J_ii : Matrix I I R)
    (hJ_left : J_ii * W.A_ii = 1)
    (x_b : B → R) (x_i : I → R)
    (hb : W.A_bb.mulVec x_b + W.A_bi.mulVec x_i = W.s_b)
    (hi : W.A_ib.mulVec x_b + W.A_ii.mulVec x_i = W.s_i) :
    let red := W.schurEliminate J_ii
    red.S.mulVec x_b = red.s_e ∧
    W.evalReadout x_b x_i = red.d_e + dotProduct red.q_e x_b := by
  have hxi : x_i = J_ii.mulVec (W.s_i - W.A_ib.mulVec x_b) := by
    have h1 := congrArg (J_ii.mulVec) hi
    rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, hJ_left, one_mulVec] at h1
    rw [mulVec_sub, mulVec_mulVec]
    funext k
    have hk := congrFun h1 k
    simp only [Pi.add_apply, Pi.sub_apply] at hk ⊢
    linear_combination hk
  constructor
  · dsimp [schurEliminate]
    rw [sub_mulVec]
    have hb' : W.A_bb.mulVec x_b = W.s_b - W.A_bi.mulVec x_i := eq_sub_of_add_eq hb
    rw [hb', hxi]
    simp only [mulVec_sub, mulVec_mulVec, Matrix.mul_assoc]
    funext k
    simp only [Pi.sub_apply]
    ring
  · dsimp [schurEliminate, evalReadout]
    rw [hxi, mulVec_sub, dotProduct_sub, sub_dotProduct, dotProduct_mulVec, dotProduct_mulVec, dotProduct_mulVec]
    ring

end GeneralBlockSchur

end BlockWholeResponse

/-! ## 2. Scalar `2×2` Four-Part Schur & Bordered 2-Mark Determinant -/

/-- Explicit `2×2` bordered response eliminating the second scalar coordinate `x₁`. -/
structure Scalar2x2Response (R : Type*) where
  a00 : R
  a01 : R
  a10 : R
  a11 : R
  s0  : R
  s1  : R
  q0  : R
  q1  : R
  d   : R

namespace Scalar2x2Response

section CommRing2x2
variable {R : Type*} [CommRing R]

/-- Four-part Schur elimination of `x₁` given `a11 * inv11 = 1`. -/
def eliminateSecond (W : Scalar2x2Response R) (inv11 : R) : R × R × R × R :=
  (W.a00 - W.a01 * inv11 * W.a10,
   W.s0 - W.a01 * inv11 * W.s1,
   W.q0 - W.q1 * inv11 * W.a10,
   W.d + W.q1 * inv11 * W.s1)

theorem scalar2x2_schur_exact (W : Scalar2x2Response R) (inv11 x0 x1 : R)
    (hinv : inv11 * W.a11 = 1)
    (h0 : W.a00 * x0 + W.a01 * x1 = W.s0)
    (h1 : W.a10 * x0 + W.a11 * x1 = W.s1) :
    let (S, se, qe, de) := W.eliminateSecond inv11
    S * x0 = se ∧ (W.d + W.q0 * x0 + W.q1 * x1 = de + qe * x0) := by
  have hx1 : x1 = inv11 * (W.s1 - W.a10 * x0) := by
    linear_combination inv11 * h1 - x1 * hinv
  dsimp [eliminateSecond]
  constructor
  · linear_combination h0 - W.a01 * hx1
  · linear_combination W.q1 * hx1

/-- Bordered 2-mark determinant `Z(ε) = z₀ + ε z₁` in `QuadElem R (dualInst R)` (`ε² = 0`),
    where `z₀ = det A` and `z₁ = d det A + q adj(A) s`. -/
def borderedMarks (W : Scalar2x2Response R) : QuadElem R (dualInst R) :=
  ⟨W.a00 * W.a11 - W.a01 * W.a10,
   W.d * (W.a00 * W.a11 - W.a01 * W.a10) +
     W.q0 * (W.a11 * W.s0 - W.a01 * W.s1) +
     W.q1 * (-W.a10 * W.s0 + W.a00 * W.s1)⟩

/-- Factorization `Z_full(ε) = a₁₁ · Z_red(ε)` in the dual ring `R[ε]/(ε²)`. -/
theorem borderedMarks_factorization (W : Scalar2x2Response R) (inv11 : R)
    (hinv : W.a11 * inv11 = 1) :
    let (S, se, qe, de) := W.eliminateSecond inv11
    let Z_red : QuadElem R (dualInst R) := ⟨S, de * S + qe * se⟩
    W.borderedMarks = QuadElem.ofScalar W.a11 * Z_red := by
  dsimp [eliminateSecond, borderedMarks, QuadElem.ofScalar]
  ext
  · simp only [QuadElem.mul_a, dualInst]
    linear_combination W.a01 * W.a10 * hinv
  · simp only [QuadElem.mul_b, dualInst]
    linear_combination
      (W.d * W.a01 * W.a10 - W.q1 * W.a00 * W.s1 + W.q0 * W.a01 * W.s1 + W.q1 * W.a10 * W.s0) * hinv

end CommRing2x2

end Scalar2x2Response

/-- **Fourth-Return Schur Witness**: On `A = [[2,1],[1,3]], s = [1,2], q = [1,1], d = 5`,
    retaining all four Schur blocks `(S, s_e, q_e, d_e) = (5/3, 1/3, 2/3, 17/3)` gives `r = 29/5`,
    whereas keeping `S = 5/3` alone with unreduced `(s_0, q_0, d) = (1, 1, 5)` gives `28/5 ≠ 29/5`
    and keeping `(S, s_e, q_e)` while omitting only `d_e - d = +q_i A_ii⁻¹ s_i` gives `77/15 ≠ 29/5`. -/
theorem pin_p06_fourth_return_29_div_5_ne_28_div_5 :
    let W : Scalar2x2Response ℚ := ⟨2, 1, 1, 3, 1, 2, 1, 1, 5⟩
    let r := W.eliminateSecond (1 / 3)
    r = (5 / 3, 1 / 3, 2 / 3, 17 / 3) ∧
    r.2.2.2 + r.2.2.1 * (r.2.1 / r.1) = 29 / 5 ∧
    W.d + W.q0 * (W.s0 / r.1) = 28 / 5 ∧
    W.d + r.2.2.1 * (r.2.1 / r.1) = 77 / 15 ∧
    (29 / 5 : ℚ) ≠ 28 / 5 ∧
    (29 / 5 : ℚ) ≠ 77 / 15 := by
  dsimp only [Scalar2x2Response.eliminateSecond]
  refine ⟨?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  simp only [Prod.mk.injEq]
  norm_num

/-- **Regular & Singular Bordered Marks Witness**:
    Regular `2×2` system gives `(z₀, z₁) = (5, 29)` (`29/5`), while singular
    `A = [[1,2],[2,4]], s = [1,1], q = [1,0], d = 3` gives `z₀ = 0` yet `z₁ = 2 ≠ 0`. -/
theorem pin_p07_regular_and_singular_marks :
    (Scalar2x2Response.borderedMarks (⟨2, 1, 1, 3, 1, 2, 1, 1, 5⟩ : Scalar2x2Response ℚ)) = ⟨5, 29⟩ ∧
    (Scalar2x2Response.borderedMarks (⟨1, 2, 2, 4, 1, 1, 1, 0, 3⟩ : Scalar2x2Response ℚ)) = ⟨0, 2⟩ := by
  constructor <;> ext <;> norm_num [Scalar2x2Response.borderedMarks]

/-! ## 3. Silent Radial Trace Nodes, Zero-Diagonal Stiffness & Balanced Null Ports -/

/-- Three-row radial interior-boundary-trace matrix `[[A_e, 0, -c], [-c, A_R*q_r, B], [0, p, -1]]`. -/
def radialThreeRowMatrix {R : Type*} [CommRing R] (A_e c ARqr B p : R) :
    Matrix (Fin 3) (Fin 3) R :=
  !![A_e, 0, -c; -c, ARqr, B; 0, p, -1]

/-- **Silent Radial Trace Node Regularity**: At trace node `p = 0`, boundary trace `ψ = 0`
    (so `a = ψ / p` divides by zero), yet whole determinant `-A_e * ARqr` stays nonzero and
    interior amplitude `a` remains actively driven (`det = -6, (d, a, ψ) = (2, 3, 0)` witness). -/
theorem radial_trace_node_regular_at_p_zero {R : Type*} [CommRing R] (A_e c ARqr B : R) :
    (radialThreeRowMatrix A_e c ARqr B 0).det = -A_e * ARqr := by
  simp [radialThreeRowMatrix, Matrix.det_fin_three]

theorem pin_p08_driven_interior_witness :
    let M := radialThreeRowMatrix (2 : ℚ) 1 3 5 0
    M.det = -6 ∧ M.mulVec ![2, 3, 0] = ![4, 7, 0] := by
  refine ⟨?_, ?_⟩
  · simp [radial_trace_node_regular_at_p_zero]; norm_num
  · ext i; fin_cases i <;> simp [radialThreeRowMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num

/-- **Zero-Diagonal Reciprocal Stiffness**: `K = [[0, -C], [-C, B]]` has zero first diagonal
    pivot yet `det K = -C² ≠ 0` whenever `C ≠ 0`, and satisfies exact reciprocal power balance. -/
theorem zero_diagonal_reciprocal_regular {K : Type*} [Field K] (C B f0 f1 : K) (hC : C ≠ 0) :
    (!![(0 : K), -C; -C, B]).det = -C ^ 2 ∧
    (!![(0 : K), -C; -C, B]).det ≠ 0 ∧
    (!![(0 : K), -C; -C, B]).mulVec ![(B * f0 + C * f1) / (-C ^ 2), -f0 / C] = ![f0, f1] := by
  have hdet : (!![(0 : K), -C; -C, B]).det = -C ^ 2 := by simp [Matrix.det_fin_two]; ring
  have hC2 : -C ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hC)
  refine ⟨hdet, by rw [hdet]; exact hC2, ?_⟩
  ext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    field_simp [hC]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    field_simp [hC]
    ring

theorem reciprocal_power_balance {R : Type*} [CommRing R] (C psi z vpsi vz : R) :
    C * (vpsi * z + psi * vz) + (-C * z) * vpsi + (-C * psi) * vz = 0 := by ring

/-- **Two-Port Inverse & Balanced Null-Port Pole Theorem**:
    `K = [[κ, -κ λ], [-κ λ, κ λ² + z]]` has exact inverse `diag(κ⁻¹, 0) + (1/z) v vᵀ` (`v = [λ, 1]ᵀ`),
    and any balanced readout functional `q₁ + λ q₀ = 0` decouples from `1/z` without erasing the mode. -/
theorem two_port_inverse_and_balanced_null_port {F : Type*} [Field F]
    (κ lam z q0 q1 f0 f1 : F) (hκ : κ ≠ 0) (hz : z ≠ 0) :
    let K : Matrix (Fin 2) (Fin 2) F := !![κ, -κ * lam; -κ * lam, κ * lam ^ 2 + z]
    let Kinv : Matrix (Fin 2) (Fin 2) F :=
      !![κ⁻¹ + lam ^ 2 / z, lam / z; lam / z, 1 / z]
    K * Kinv = 1 ∧
    dotProduct ![q0, q1] (Kinv.mulVec ![f0, f1]) =
      q0 * f0 / κ + (q1 + lam * q0) * (f1 + lam * f0) / z ∧
    (q1 + lam * q0 = 0 → dotProduct ![q0, q1] (Kinv.mulVec ![f0, f1]) = q0 * f0 / κ) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
        field_simp [hκ, hz]
        ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    field_simp [hκ, hz]
    ring
  · intro hdark
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hq1 : q1 = -lam * q0 := by linear_combination hdark
    rw [hq1]
    field_simp [hκ, hz]
    ring

/-! ## 4. Covariant Moving-Chart Readout Transport & Finite Detector Loading -/

/-- **Moving-Chart Covariant Readout Transport & Bilinear Transpose vs Hermitian Norm**:
    Covariantly transported functional `q U` preserves readout (`3` vs untransported `5`), and cyclic complex
    square uses literal bilinear transpose `(4 + 3 i)² = 7 + 24 i` rather than Hermitian `|4 + 3 i|² = 25`. -/
theorem moving_chart_and_bilinear_transpose_witness :
    let B : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, 2]
    let Binv : Matrix (Fin 2) (Fin 2) ℚ := !![1, -1 / 2; 0, 1 / 2]
    let q : Fin 2 → ℚ := ![1, 1]
    let x : Fin 2 → ℚ := ![2, 1]
    B * Binv = 1 ∧
    dotProduct (vecMul q Binv) (B.mulVec x) = dotProduct q x ∧
    dotProduct q x = 3 ∧
    dotProduct q (B.mulVec x) = 5 ∧
    (⟨4, 3⟩ : QuadElem ℤ (complexInst ℤ)) ^ 2 = ⟨7, 24⟩ ∧
    QuadElem.norm (⟨4, 3⟩ : QuadElem ℤ (complexInst ℤ)) = 25 := by
  refine ⟨?_, ?_, ?_, ?_, by decide, by decide⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · norm_num [vecMul, mulVec, dotProduct, Fin.sum_univ_two]
  · norm_num [dotProduct, Fin.sum_univ_two]
  · norm_num [mulVec, dotProduct, Fin.sum_univ_two]

/-- **Exact Finite Detector/Receiver Loading (`P_impedance_coupling_v2` §2)**:
    When an active detector modifies `A ↦ A + dA`, `s ↦ s + ds`, `q ↦ q + dq`, `d ↦ d + dd`,
    the exact state and readout increments satisfy `(A + dA) dx = ds - dA x` and
    `dr = dd + q·dx + dq·x + dq·dx` (retaining bilinear cross-term `dq·dx`). -/
theorem finite_detector_loading {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    (A dA : Matrix n n R) (x dx s ds q dq : n → R) (d dd : R)
    (hOrig : A.mulVec x = s)
    (hNew  : (A + dA).mulVec (x + dx) = s + ds) :
    (A + dA).mulVec dx = ds - dA.mulVec x ∧
    ((d + dd) + dotProduct (q + dq) (x + dx)) - (d + dotProduct q x) =
      dd + dotProduct q dx + dotProduct dq x + dotProduct dq dx := by
  constructor
  · have hexp : (A + dA).mulVec (x + dx) = A.mulVec x + dA.mulVec x + (A + dA).mulVec dx := by
      rw [mulVec_add, add_mulVec]
    rw [hexp, hOrig] at hNew
    funext i
    have hi := congrFun hNew i
    simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
    linear_combination hi
  · simp [add_dotProduct, dotProduct_add]
    ring

end NeoclassicalInterlock

end
