module

/-
  NeoclassicalInterlock/M01_GoldenRing.lean

  Layer 0 Foundational Algebraic Carrier of the Public SixPapers_v2 Inter-Proof:
  - General two-component quadratic ring `QuadElem R I` over `j² = σ j + τ`
    (covering Golden `(1, 1)`, Split-Complex `(0, 1)`, Complex `(0, -1)`, and Dual `(0, 0)`).
  - Exact Golden Ring `ZPhi` (`ℤ[φ]`) and Golden Field `QPhi` (`ℚ(φ)`), proving:
    * `norm φ = -1`, signed Galois conjugate `bar(φ) = 1 - φ = -φ⁻¹`,
    * why unsigned `φ³ + φ⁻³` is not in `ℤ` while signed `φ³ + bar(φ)³ = 4 ∈ ℤ`,
    * eighth-power pair `φ⁸ = (13, 21)`, `φ⁻⁸ = (34, -21)` solving `X² - 47 X + 1 = 0`,
    * unit elastic backbone `t₁ + t₂₀ = 5 φ⁻⁴ + 3 φ⁻⁵ = (25, -15) + (-24, 15) = (1, 0)`,
    * `√5 = 2 φ - 1` and `√5 φ = φ + 2`, making `c₂` an exact element of `ℤ[φ]`,
    * real embedding `toReal : ZPhi →+* ℝ` and `QPhi.toReal : QPhi →+* ℝ` with a
      certified 30-digit rational enclosure of `φ = (1 + √5) / 2`,
    * continuous-discrete bridge `cos(π/5) = φ/2`, Chebyshev quintic, metric ladder
      `2 cos(π/k)` for `k = 3, 4, 5, 6`, unit uniqueness vs `ℤ[√2]` and `ℤ[√3]`,
      and `h² = φ` frame rationality without adjoining `√φ`.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace NeoclassicalInterlock

/-! ## 1. Polymorphic Two-Component Quadratic Ring `R[j] / (j² - σ j - τ)` -/

/-- Quadratic carrier law `j² = σ j + τ` over a commutative ring `R`. -/
structure QuadInstance (R : Type*) where
  σ : R
  τ : R
  deriving DecidableEq, Repr

/-- Discriminant `Δ = σ² + 4 τ` classifying elliptic (`< 0`), parabolic (`= 0`),
    and hyperbolic (`> 0`) two-component carriers. -/
def QuadInstance.disc {R : Type*} [CommRing R] (I : QuadInstance R) : R :=
  I.σ ^ 2 + 4 * I.τ

/-- Two-component element `a + b j` in `R[j] / (j² - σ j - τ)`. -/
@[ext]
structure QuadElem (R : Type*) (I : QuadInstance R) where
  a : R
  b : R
  deriving DecidableEq, Repr

namespace QuadElem

section CommRingCarrier
variable {R : Type*} [CommRing R] {I : QuadInstance R}

instance : Zero (QuadElem R I) := ⟨⟨0, 0⟩⟩
instance : One (QuadElem R I) := ⟨⟨1, 0⟩⟩
instance : Add (QuadElem R I) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Sub (QuadElem R I) := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Neg (QuadElem R I) := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Mul (QuadElem R I) :=
  ⟨fun x y => ⟨x.a * y.a + I.τ * x.b * y.b, x.a * y.b + x.b * y.a + I.σ * x.b * y.b⟩⟩

@[simp] private theorem zero_a₀ : (0 : QuadElem R I).a = 0 := rfl
@[simp] private theorem zero_b₀ : (0 : QuadElem R I).b = 0 := rfl
@[simp] private theorem one_a₀ : (1 : QuadElem R I).a = 1 := rfl
@[simp] private theorem one_b₀ : (1 : QuadElem R I).b = 0 := rfl
@[simp] private theorem add_a₀ (x y : QuadElem R I) : (x + y).a = x.a + y.a := rfl
@[simp] private theorem add_b₀ (x y : QuadElem R I) : (x + y).b = x.b + y.b := rfl
@[simp] private theorem sub_a₀ (x y : QuadElem R I) : (x - y).a = x.a - y.a := rfl
@[simp] private theorem sub_b₀ (x y : QuadElem R I) : (x - y).b = x.b - y.b := rfl
@[simp] private theorem neg_a₀ (x : QuadElem R I) : (-x).a = -x.a := rfl
@[simp] private theorem neg_b₀ (x : QuadElem R I) : (-x).b = -x.b := rfl
@[simp] private theorem mul_a₀ (x y : QuadElem R I) : (x * y).a = x.a * y.a + I.τ * x.b * y.b := rfl
@[simp] private theorem mul_b₀ (x y : QuadElem R I) :
    (x * y).b = x.a * y.b + x.b * y.a + I.σ * x.b * y.b := rfl

/-- Scalar embedding `r ↦ r + 0·j`. -/
def ofScalar (r : R) : QuadElem R I := ⟨r, 0⟩

/-- The adjoined generator `j = 0 + 1·j`. -/
def gen : QuadElem R I := ⟨0, 1⟩

instance : CommRing (QuadElem R I) where
  add := (· + ·)
  add_assoc x y z := by ext <;> simp <;> ring
  zero := 0
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg := Neg.neg
  sub := (· - ·)
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  neg_add_cancel x := by ext <;> simp
  add_comm x y := by ext <;> simp <;> ring
  mul := (· * ·)
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_assoc x y z := by ext <;> simp <;> ring
  one := 1
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  npow := npowRec
  mul_comm x y := by ext <;> simp <;> ring

@[simp] theorem zero_a : (0 : QuadElem R I).a = 0 := rfl
@[simp] theorem zero_b : (0 : QuadElem R I).b = 0 := rfl
@[simp] theorem one_a : (1 : QuadElem R I).a = 1 := rfl
@[simp] theorem one_b : (1 : QuadElem R I).b = 0 := rfl
@[simp] theorem add_a (x y : QuadElem R I) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : QuadElem R I) : (x + y).b = x.b + y.b := rfl
@[simp] theorem sub_a (x y : QuadElem R I) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : QuadElem R I) : (x - y).b = x.b - y.b := rfl
@[simp] theorem neg_a (x : QuadElem R I) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : QuadElem R I) : (-x).b = -x.b := rfl
@[simp] theorem mul_a (x y : QuadElem R I) : (x * y).a = x.a * y.a + I.τ * x.b * y.b := rfl
@[simp] theorem mul_b (x y : QuadElem R I) :
    (x * y).b = x.a * y.b + x.b * y.a + I.σ * x.b * y.b := rfl

@[simp] theorem natCast_a (n : ℕ) : (n : QuadElem R I).a = (n : R) := by
  induction n with
  | zero => simp
  | succ k ih => simp [Nat.cast_succ, ih]

@[simp] theorem natCast_b (n : ℕ) : (n : QuadElem R I).b = 0 := by
  induction n with
  | zero => simp
  | succ k ih => simp [Nat.cast_succ, ih]

@[simp] theorem intCast_a (z : ℤ) : (z : QuadElem R I).a = (z : R) := by
  cases z <;> simp

@[simp] theorem intCast_b (z : ℤ) : (z : QuadElem R I).b = 0 := by
  cases z <;> simp

/-- Generator satisfies `j² = σ j + τ`. -/
theorem gen_sq : (gen : QuadElem R I) ^ 2 = ofScalar I.τ + ofScalar I.σ * gen := by
  ext <;> simp [sq, gen, ofScalar]

/-- Galois conjugation `overline(a + b j) = (a + σ b) - b j`. -/
def conj (x : QuadElem R I) : QuadElem R I :=
  ⟨x.a + I.σ * x.b, -x.b⟩

/-- Algebraic trace `Tr(a + b j) = 2 a + σ b`. -/
def tr (x : QuadElem R I) : R :=
  2 * x.a + I.σ * x.b

/-- Algebraic norm `Norm(a + b j) = a² + σ a b - τ b²`. -/
def norm (x : QuadElem R I) : R :=
  x.a ^ 2 + I.σ * x.a * x.b - I.τ * x.b ^ 2

theorem conj_involutive (x : QuadElem R I) : conj (conj x) = x := by
  ext <;> simp [conj]

theorem conj_mul (x y : QuadElem R I) : conj (x * y) = conj x * conj y := by
  ext
  · dsimp [conj]; ring
  · dsimp [conj]; ring

theorem add_conj_eq_tr (x : QuadElem R I) : x + conj x = ofScalar (tr x) := by
  ext
  · dsimp [conj, tr, ofScalar]; ring
  · dsimp [conj, tr, ofScalar]; ring

theorem mul_conj_eq_norm (x : QuadElem R I) : x * conj x = ofScalar (norm x) := by
  ext
  · dsimp [conj, norm, ofScalar]; ring
  · dsimp [conj, norm, ofScalar]; ring

theorem norm_mul (x y : QuadElem R I) : norm (x * y) = norm x * norm y := by
  simp only [norm, mul_a, mul_b]
  ring

@[simp] theorem norm_one : norm (1 : QuadElem R I) = 1 := by
  simp [norm]

/-- Left-multiplication `2×2` matrix in the `(1, j)` basis. -/
def mulMatrix (x : QuadElem R I) : Matrix (Fin 2) (Fin 2) R :=
  !![x.a, I.τ * x.b; x.b, x.a + I.σ * x.b]

theorem det_mulMatrix (x : QuadElem R I) : (mulMatrix x).det = norm x := by
  simp [mulMatrix, Matrix.det_fin_two, norm]
  ring

end CommRingCarrier

end QuadElem

/-! ## 2. Canonical Carrier Instances: Golden, Split-Complex, Complex, and Dual -/

/-- Golden carrier `j² = j + 1` (`Δ = +5`). -/
abbrev goldenInst (R : Type*) [One R] : QuadInstance R := ⟨1, 1⟩

/-- Hyperbolic split-complex moving-cavity carrier `j² = +1` (`Δ = +4`). -/
abbrev splitComplexInst (R : Type*) [Zero R] [One R] : QuadInstance R := ⟨0, 1⟩

/-- Elliptic complex carrier `j² = -1` (`Δ = -4`). -/
abbrev complexInst (R : Type*) [Zero R] [One R] [Neg R] : QuadInstance R := ⟨0, -1⟩

/-- Parabolic nilpotent dual / 2-mark jet carrier `ε² = 0` (`Δ = 0`). -/
abbrev dualInst (R : Type*) [Zero R] : QuadInstance R := ⟨0, 0⟩

/-- Exact integer ring `ℤ[φ]` (`φ² = φ + 1`). -/
abbrev ZPhi := QuadElem ℤ (goldenInst ℤ)

/-- Exact rational field `ℚ(φ)` (`φ² = φ + 1`). -/
abbrev QPhi := QuadElem ℚ (goldenInst ℚ)

/-! ## 3. Exact Arithmetic in `ZPhi` (`ℤ[φ]`) -/

/-- Golden unit `φ = (0, 1)` in `ℤ[φ]`. -/
def phiZ : ZPhi := ⟨0, 1⟩

/-- Inverse golden unit `φ⁻¹ = (-1, 1) = φ - 1` in `ℤ[φ]`. -/
def phiInvZ : ZPhi := ⟨-1, 1⟩

/-- Signed Galois conjugate `ψ = bar(φ) = (1, -1) = 1 - φ = -φ⁻¹` in `ℤ[φ]`. -/
def psiZ : ZPhi := QuadElem.conj phiZ

/-- Exact `√5 = 2 φ - 1 = (-1, 2)` inside `ℤ[φ]`. -/
def sqrt5Z : ZPhi := ⟨-1, 2⟩

/-- Eighth power `φ⁸ = 13 + 21 φ` in `ℤ[φ]`. -/
def phi8Z : ZPhi := phiZ ^ 8

/-- Four-pass saddle boundary capacity `β = φ⁻⁸ = 34 - 21 φ` in `ℤ[φ]`. -/
def betaZ : ZPhi := phiInvZ ^ 8

/-- Ninth-power bare scalar leak `p₉ = φ⁻⁹ = -55 + 34 φ` in `ℤ[φ]`. -/
def p9Z : ZPhi := phiInvZ ^ 9

/-- Quadrupolar shear share `t₁ = 5 φ⁻⁴ = 25 - 15 φ` in `ℤ[φ]`. -/
def t1Z : ZPhi := 5 * phiInvZ ^ 4

/-- Unspent sextic curvature share `t₂₀ = 3 φ⁻⁵ = -24 + 15 φ` in `ℤ[φ]`. -/
def t20Z : ZPhi := 3 * phiInvZ ^ 5

/-- Second-order round-trip Cosserat exchange coefficient `c₂ ∈ ℤ[φ]`. -/
def c2Z : ZPhi := -sqrt5Z * p9Z * (1 + 3 * p9Z) * (1 + p9Z)

theorem phiZ_sq : phiZ ^ 2 = phiZ + 1 := by decide
theorem phiZ_mul_phiInvZ : phiZ * phiInvZ = 1 := by decide
theorem norm_phiZ : QuadElem.norm phiZ = -1 := by decide
theorem tr_phiZ : QuadElem.tr phiZ = 1 := by decide

/-- Crucial sign law (`P1_atom_facts_v2` §2): Galois conjugate is `-φ⁻¹`, NOT `+φ⁻¹`. -/
theorem psiZ_eq_neg_phiInvZ : psiZ = -phiInvZ := by decide

/-- At odd exponent `n = 3`, signed `φ³ + ψ³ = (4, 0) ∈ ℤ`, whereas unsigned `φ³ + φ⁻³ = (-2, 4) ∉ ℤ`. -/
theorem signed_vs_unsigned_odd_power_contrast :
    (phiZ ^ 3 + psiZ ^ 3).b = 0 ∧ (phiZ ^ 3 + psiZ ^ 3).a = 4 ∧
    (phiZ ^ 3 + phiInvZ ^ 3).b = 4 := by decide

theorem phi8Z_coords : phi8Z = ⟨13, 21⟩ := by decide
theorem betaZ_coords : betaZ = ⟨34, -21⟩ := by decide
theorem p9Z_coords : p9Z = ⟨-55, 34⟩ := by decide
theorem t1Z_coords : t1Z = ⟨25, -15⟩ := by decide
theorem t20Z_coords : t20Z = ⟨-24, 15⟩ := by decide
theorem c2Z_coords : c2Z = ⟨-2094668, 1294576⟩ := by decide

/-- Exact eighth-order closure in `ℤ[φ]`: `φ⁸ + φ⁻⁸ = 47`, `φ⁸ · φ⁻⁸ = 1`, and `X² - 47 X + 1 = 0`. -/
theorem eighth_power_closure_ZPhi :
    phi8Z + betaZ = 47 ∧
    phi8Z * betaZ = 1 ∧
    QuadElem.tr phi8Z = 47 ∧
    QuadElem.norm phi8Z = 1 ∧
    phi8Z ^ 2 - 47 * phi8Z + 1 = 0 ∧
    betaZ ^ 2 - 47 * betaZ + 1 = 0 := by decide

/-- Exact unit elastic backbone `t₁ + t₂₀ = 5 φ⁻⁴ + 3 φ⁻⁵ = 1` in `ℤ[φ]`. -/
theorem unit_backbone_ZPhi : t1Z + t20Z = 1 := by decide

/-- Exact identity `√5² = 5` and `√5 · φ = φ + 2` in `ℤ[φ]`. -/
theorem sqrt5Z_identities :
    sqrt5Z ^ 2 = 5 ∧ sqrt5Z * phiZ = phiZ + 2 := by decide

/-- Integer-exponent golden power `φ^n` in `ℤ[φ]` for all `n ∈ ℤ`. -/
def zpowPhi (n : ℤ) : ZPhi :=
  if 0 ≤ n then phiZ ^ n.toNat else phiInvZ ^ (-n).toNat

/-- Embedding `ℤ[φ] →+* ℚ(φ)`. -/
def ZPhi.toQPhi : ZPhi →+* QPhi where
  toFun x := ⟨x.a, x.b⟩
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext
    · change (↑(x.a * y.a + 1 * x.b * y.b) : ℚ) = (x.a : ℚ) * y.a + 1 * x.b * y.b
      push_cast; ring
    · change (↑(x.a * y.b + x.b * y.a + 1 * x.b * y.b) : ℚ) =
        (x.a : ℚ) * y.b + x.b * y.a + 1 * x.b * y.b
      push_cast; ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

/-! ## 4. Real Embedding, 30-Digit Rational Bracket, and Continuous-Discrete Bridge -/

noncomputable section

/-- Real golden ratio `φ = (1 + √5) / 2`. -/
def φ : ℝ := (1 + Real.sqrt 5) / 2

/-- Real signed Galois conjugate `ψ = (1 - √5) / 2 = -φ⁻¹`. -/
def ψ : ℝ := (1 - Real.sqrt 5) / 2

theorem sqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)

theorem sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem φ_pos : 0 < φ := by
  unfold φ
  linarith [sqrt5_pos]

theorem φ_gt_one : 1 < φ := by
  unfold φ
  have h1 : (1 : ℝ) < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem φ_ne_zero : φ ≠ 0 := ne_of_gt φ_pos

theorem φ_sq : φ ^ 2 = φ + 1 := by
  unfold φ
  have h5 := sqrt5_sq
  nlinarith [h5]

theorem ψ_sq : ψ ^ 2 = ψ + 1 := by
  unfold ψ
  have h5 := sqrt5_sq
  nlinarith [h5]

theorem φ_mul_ψ : φ * ψ = -1 := by
  unfold φ ψ
  have h5 := sqrt5_sq
  nlinarith [h5]

theorem φ_add_ψ : φ + ψ = 1 := by
  unfold φ ψ; ring

theorem φ_inv_eq_sub_one : φ⁻¹ = φ - 1 := by
  have hne : φ ≠ 0 := φ_ne_zero
  field_simp [hne]
  linear_combination -φ_sq

theorem ψ_eq_neg_φ_inv : ψ = -φ⁻¹ := by
  linarith [φ_add_ψ, φ_inv_eq_sub_one]

/-- Fundamental three-scale golden partition `φ⁻¹ + (φ⁻¹)² = 1`. -/
theorem golden_partition : φ⁻¹ + φ⁻¹ ^ 2 = 1 := by
  rw [φ_inv_eq_sub_one]
  nlinarith [φ_sq]

/-- Exact ring homomorphism `ZPhi →+* ℝ` (`(a, b) ↦ a + b φ`). -/
def ZPhi.toReal : ZPhi →+* ℝ where
  toFun x := (x.a : ℝ) + (x.b : ℝ) * φ
  map_one' := by simp
  map_mul' x y := by
    simp only [QuadElem.mul_a, QuadElem.mul_b, goldenInst, Int.cast_add, Int.cast_mul, Int.cast_one]
    linear_combination -(x.b : ℝ) * (y.b : ℝ) * φ_sq
  map_zero' := by simp
  map_add' x y := by
    simp only [QuadElem.add_a, QuadElem.add_b, Int.cast_add]
    ring

/-- Exact ring homomorphism `QPhi →+* ℝ` (`(a, b) ↦ a + b φ`). -/
def QPhi.toReal : QPhi →+* ℝ where
  toFun x := (x.a : ℝ) + (x.b : ℝ) * φ
  map_one' := by simp
  map_mul' x y := by
    simp only [QuadElem.mul_a, QuadElem.mul_b, goldenInst, Rat.cast_add, Rat.cast_mul, Rat.cast_one]
    linear_combination -(x.b : ℝ) * (y.b : ℝ) * φ_sq
  map_zero' := by simp
  map_add' x y := by
    simp only [QuadElem.add_a, QuadElem.add_b, Rat.cast_add]
    ring

@[simp] theorem ZPhi.toReal_mk (a b : ℤ) : ZPhi.toReal ⟨a, b⟩ = (a : ℝ) + (b : ℝ) * φ := rfl
@[simp] theorem QPhi.toReal_mk (a b : ℚ) : QPhi.toReal ⟨a, b⟩ = (a : ℝ) + (b : ℝ) * φ := rfl

theorem toReal_phiZ : ZPhi.toReal phiZ = φ := by simp [phiZ]

theorem toReal_phiInvZ : ZPhi.toReal phiInvZ = φ⁻¹ := by
  simp [phiInvZ, φ_inv_eq_sub_one]; ring

theorem toReal_psiZ : ZPhi.toReal psiZ = ψ := by
  change ((1 : ℤ) : ℝ) + ((-1 : ℤ) : ℝ) * φ = ψ
  push_cast
  linarith [φ_add_ψ]

theorem toReal_sqrt5Z : ZPhi.toReal sqrt5Z = Real.sqrt 5 := by
  simp [sqrt5Z]; unfold φ; ring

theorem toReal_t1Z : ZPhi.toReal t1Z = 5 * φ⁻¹ ^ 4 := by
  change ZPhi.toReal (5 * phiInvZ ^ 4) = 5 * φ⁻¹ ^ 4
  rw [map_mul, map_ofNat, map_pow, toReal_phiInvZ]

theorem toReal_t20Z : ZPhi.toReal t20Z = 3 * φ⁻¹ ^ 5 := by
  change ZPhi.toReal (3 * phiInvZ ^ 5) = 3 * φ⁻¹ ^ 5
  rw [map_mul, map_ofNat, map_pow, toReal_phiInvZ]

theorem toReal_betaZ : ZPhi.toReal betaZ = φ⁻¹ ^ 8 := by
  change ZPhi.toReal (phiInvZ ^ 8) = φ⁻¹ ^ 8
  rw [map_pow, toReal_phiInvZ]

theorem toReal_p9Z : ZPhi.toReal p9Z = φ⁻¹ ^ 9 := by
  change ZPhi.toReal (phiInvZ ^ 9) = φ⁻¹ ^ 9
  rw [map_pow, toReal_phiInvZ]

theorem belt_identity_real : φ ^ 8 + φ⁻¹ ^ 8 = 47 := by
  have h : ZPhi.toReal (phi8Z + betaZ) = ZPhi.toReal 47 := by
    rw [eighth_power_closure_ZPhi.1]
  unfold phi8Z at h
  rw [map_add, map_pow, toReal_phiZ, toReal_betaZ, map_ofNat] at h
  exact h

/-- Lower 30-digit rational bound on `φ`. -/
def phiRatLo : ℚ := 1618033988749894848204586834365 / 1000000000000000000000000000000

/-- Upper 30-digit rational bound on `φ`. -/
def phiRatHi : ℚ := 1618033988749894848204586834366 / 1000000000000000000000000000000

/-- Certified 30-digit rational enclosure `phiRatLo < φ < phiRatHi`. -/
theorem φ_mem_rat_interval : (phiRatLo : ℝ) < φ ∧ φ < (phiRatHi : ℝ) := by
  unfold φ phiRatLo phiRatHi
  have h5 := sqrt5_sq
  have hpos := sqrt5_pos
  constructor
  · have hsq : ((2 * (1618033988749894848204586834365 / 1000000000000000000000000000000 : ℝ) - 1)) ^ 2 <
        Real.sqrt 5 ^ 2 := by
      rw [h5]; norm_num
    nlinarith [hsq, hpos]
  · have hsq : Real.sqrt 5 ^ 2 <
        ((2 * (1618033988749894848204586834366 / 1000000000000000000000000000000 : ℝ) - 1)) ^ 2 := by
      rw [h5]; norm_num
    nlinarith [hsq, hpos]

/-- Helper tactic lemma: evaluate strict positivity `0 < QPhi.toReal q` from the 30-digit `φ` bracket. -/
theorem QPhi.toReal_pos_of_rat_bounds (q : QPhi)
    (hlo : 0 < q.a + q.b * phiRatLo) (hhi : 0 < q.a + q.b * phiRatHi) :
    0 < QPhi.toReal q := by
  have ⟨h1, h2⟩ := φ_mem_rat_interval
  have hloR : (0 : ℝ) < (q.a : ℝ) + (q.b : ℝ) * (phiRatLo : ℝ) := by exact_mod_cast hlo
  have hhiR : (0 : ℝ) < (q.a : ℝ) + (q.b : ℝ) * (phiRatHi : ℝ) := by exact_mod_cast hhi
  change 0 < (q.a : ℝ) + (q.b : ℝ) * φ
  rcases lt_trichotomy (q.b : ℝ) 0 with hb | hb | hb
  · nlinarith
  · rw [hb] at hloR ⊢; linarith
  · nlinarith

/-! ### Continuous-Discrete Bridge (`cos(π/5) = φ/2`) and Unit Uniqueness -/

/-- Discharged directly from Mathlib (`Real.cos_pi_div_five`): `cos(π/5) = φ/2`. -/
theorem cos_pi_div_five_eq : Real.cos (Real.pi / 5) = φ / 2 := by
  rw [Real.cos_pi_div_five]; unfold φ; ring

/-- Chebyshev quintic lock `16 c⁵ - 20 c³ + 5 c = -1` at `c = φ/2 = cos(π/5)`. -/
theorem chebyshev_quintic_at_half_phi :
    16 * (φ / 2) ^ 5 - 20 * (φ / 2) ^ 3 + 5 * (φ / 2) = -1 := by
  have h2 := φ_sq
  have h3 : φ ^ 3 = 2 * φ + 1 := by nlinarith [h2]
  have h5 : φ ^ 5 = 5 * φ + 3 := by nlinarith [h2, h3]
  linarith [h3, h5]

/-- Polygonal chord-to-edge metric ladder `2 cos(π/k)` for `k = 3, 4, 5, 6`. -/
theorem polygonal_metric_ladder :
    2 * Real.cos (Real.pi / 3) = 1 ∧
    2 * Real.cos (Real.pi / 4) = Real.sqrt 2 ∧
    2 * Real.cos (Real.pi / 5) = φ ∧
    2 * Real.cos (Real.pi / 6) = Real.sqrt 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Real.cos_pi_div_three]; norm_num
  · rw [Real.cos_pi_div_four]; ring
  · rw [cos_pi_div_five_eq]; ring
  · rw [Real.cos_pi_div_six]; ring

/-- Unit uniqueness among polygonal quadratic constants: `φ` has unit norm `-1` (invertible in `ℤ[φ]`),
    whereas `√2` in `ℤ[√2]` has norm `-2` and `√3` in `ℤ[√3]` has norm `-3`, hence no inverse in their integer rings. -/
theorem polygonal_unit_uniqueness :
    (∃ u : ZPhi, phiZ * u = 1) ∧
    (¬ ∃ u : QuadElem ℤ ⟨0, 2⟩, QuadElem.gen * u = 1) ∧
    (¬ ∃ u : QuadElem ℤ ⟨0, 3⟩, QuadElem.gen * u = 1) := by
  refine ⟨⟨phiInvZ, phiZ_mul_phiInvZ⟩, ?_, ?_⟩
  · rintro ⟨u, hu⟩
    have hn := congrArg QuadElem.norm hu
    rw [QuadElem.norm_mul, QuadElem.norm_one] at hn
    have hg : QuadElem.norm (QuadElem.gen : QuadElem ℤ ⟨0, 2⟩) = -2 := by decide
    rw [hg] at hn
    omega
  · rintro ⟨u, hu⟩
    have hn := congrArg QuadElem.norm hu
    rw [QuadElem.norm_mul, QuadElem.norm_one] at hn
    have hg : QuadElem.norm (QuadElem.gen : QuadElem ℤ ⟨0, 3⟩) = -3 := by decide
    rw [hg] at hn
    omega

/-- `h² = φ` frame rationality (`P4_universal_lagrangian_v2` §2): rescaling the third coordinate by `h` (`h² = φ`)
    and dividing coupled stiffness/load matrices by `h` when pairing transverse with axial coordinates
    keeps every matrix entry inside `ℚ(φ)` with zero `√φ` factors. -/
theorem golden_frame_no_sqrt_phi (k11 k33 : QPhi) (h : ℝ) (hh : h ^ 2 = φ) :
    QPhi.toReal k11 + (h ^ 2) * QPhi.toReal k33 =
      QPhi.toReal (k11 + ⟨0, 1⟩ * k33) := by
  rw [hh]
  simp only [map_add, map_mul, QPhi.toReal_mk]
  ring

end

end NeoclassicalInterlock

end
