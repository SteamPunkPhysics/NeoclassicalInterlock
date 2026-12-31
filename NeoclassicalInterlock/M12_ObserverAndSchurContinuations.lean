module

/-
  NeoclassicalInterlock/M12_ObserverAndSchurContinuations.lean

  Observer Reconstruction, Two-Way Four-Part Schur Equivalence, Dark-Pole & Multi-Face
  Susceptibility Bounds, and Collective Slow-Root Dynamics:

  1. `Stations`: Polynomial exhaustion of all 62 critical points of `S₆` on the squared-coordinate
     simplex (`boundary` & `interior`), twofold edge-axis (`+29/120120`) vs. fivefold vertex-axis
     (`+128/375375`) degree-12 cubature excesses (`separate_axes`, `vertex_from_dots`), closed-form
     `62 + 3` unweighted off-critical recovery on the rank-46, three-dimensional rotation kernel of `V₆`
     (`diagonal`, `recovery`, `left_inverse`), and multi-step equivariant station transport (`transport`).
  2. `Belt`: Signed-Fourier `L ≥ 10` 6-ring meridional position-and-velocity decoder from four separated
     boundary observations and known forcing (`recover_one`, `four_observations`), paired with the exact
     `L < 10` sine-five blind-spot witness (`threshold`).
  3. Two-way (`↔`) polymorphic four-part Schur graph equivalence (`four_return_iff`, `unique_interior_iff`,
     `scalar_four_return_iff`), two-port pole characterization (`port_iff`, `port_regular`,
     `pole_single_reading_iff`, `pole_visible`), `Face` finite-`k` multi-face softening ceiling `≤ φ⁻² < 1`
     (`both_charts`, `finite_k`, `independent_faces`), and `Collective` finite-inertia super-cone dispersion,
     unique slow root, and signed gap-range crossing `ε((a ξ²)⁻¹ - 1)` (`above_cone`, `slow_root`,
     `gap_shift`, `disk_and_faces`, `product_minus_slope`).
-/

public import NeoclassicalInterlock.M02_HarmonicsAndDesign
public import NeoclassicalInterlock.M04_WholeResponseSchur
public import NeoclassicalInterlock.M05_P4_UniversalLagrangian
public import NeoclassicalInterlock.M09_RelativityAndFresnel
public import NeoclassicalInterlock.M11_GrandInterlock
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace NeoclassicalInterlock

/-! ## 1. 62-Station Critical Exhaustion, Twofold/Fivefold `ℓ=12` Axes & `62+3` `V₆` Station Transport -/

namespace Stations

noncomputable section

def sixth (s p : ℚ) : ℚ := s ^ 6 - 6 * p * s ^ 4 + 9 * p ^ 2 * s ^ 2 - 2 * p ^ 3

theorem paired_sixth (u v : ℚ) : sixth (u + v) (u * v) = u ^ 6 + v ^ 6 := by
  unfold sixth
  ring

/-- Symmetric sixth-power identity for conjugate pairs of irrational squared projections. -/
theorem sixth_real (u v : ℝ) (s p : ℚ) (hs : u + v = s) (hp : u * v = p) :
    u ^ 6 + v ^ 6 = (sixth s p : ℝ) := by
  unfold sixth
  push_cast
  rw [← hs, ← hp]
  ring

def mean (v f e : ℚ) : ℚ :=
  cubature62OrbitWeights 0 * v + cubature62OrbitWeights 1 * f + cubature62OrbitWeights 2 * e

/-- Fivefold vertex axis: faces carry ten pairs with `(s, p) = (2/3, 1/45)`; edges carry ten pairs
    with `(s, p) = (1, 1/5)` and ten zeros. -/
def vertex : ℚ :=
  mean ((2 + 10 * (1 / 5) ^ 6) / 12) (10 * sixth (2 / 3) (1 / 45) / 20) (10 * sixth 1 (1 / 5) / 30)

/-- Twofold edge axis: the first Cartesian coordinate `(1, 0, 0)` in the cyclic chart of `M02`. -/
def edge : ℚ :=
  mean (4 * sixth 1 (1 / 5) / 12) ((8 / 3 ^ 6 + 4 * sixth 1 (1 / 9)) / 20)
    ((2 + 8 / 4 ^ 6 + 8 * sixth (3 / 4) (1 / 16)) / 30)

theorem separate_axes :
    edge = 713 / 9240 ∧ edge - 1 / 13 = 29 / 120120 ∧
    vertex = 2231 / 28875 ∧ vertex - 1 / 13 = 128 / 375375 ∧ edge < vertex := by
  have w0 : cubature62OrbitWeights 0 = 125 / 462 := rfl
  have w1 : cubature62OrbitWeights 1 = 27 / 154 := rfl
  have w2 : cubature62OrbitWeights 2 = 128 / 231 := rfl
  obtain ⟨_, _, _, _, _, _, _, _, hmean, hex⟩ := cubature_62_design_and_degree12_excess
  have he : edge = 713 / 9240 := by
    rw [← hmean]
    norm_num [edge, mean, w0, w1, w2, sixth]
  rw [he]
  refine ⟨rfl, hex, ?_⟩
  norm_num [vertex, mean, w0, w1, w2, sixth]

/-- Direct evaluation from fivefold squared-dot conjugate pairs without choosing square-root signs. -/
theorem vertex_from_dots (u v w z : ℝ)
    (hf : u + v = 2 / 3) (hp : u * v = 1 / 45) (he : w + z = 1) (hq : w * z = 1 / 5) :
    125 / 462 * ((2 + 10 * (1 / 5) ^ 6) / 12) + 27 / 154 * ((u ^ 6 + v ^ 6) / 2) +
      128 / 231 * ((w ^ 6 + z ^ 6) / 3) - 1 / 13 = 128 / 375375 := by
  rw [sixth_real u v (2 / 3) (1 / 45) (by push_cast; exact hf) (by push_cast; exact hp),
      sixth_real w z 1 (1 / 5) (by push_cast; exact he) (by push_cast; exact hq)]
  norm_num [sixth]

def signedQuartet (x y u v : ℝ) : ℝ :=
  2 * ((x + φ * y) ^ 5 * (u + φ * v) + (x - φ * y) ^ 5 * (u - φ * v))

def turn (a b c : ℝ) : ℝ :=
  6 * (signedQuartet 0 1 (b - c) (-a) + signedQuartet 1 1 (-a) a +
       signedQuartet 1 0 a (b - c)) / (8 * (2 + φ) ^ 3)

def gain : ℝ := 3 * (2 * φ - 1) / 5

theorem gain_pos : 0 < gain := by
  unfold gain
  linarith [φ_gt_one]

theorem one_direction (a b c : ℝ) : turn a b c = gain * a := by
  have h : signedQuartet 0 1 (b - c) (-a) + signedQuartet 1 1 (-a) a +
      signedQuartet 1 0 a (b - c) = 20 * (φ ^ 4 - φ ^ 2) * a := by
    unfold signedQuartet
    ring
  have hφ : 75 * (φ ^ 4 - φ ^ 2) = 3 * (2 * φ - 1) * (2 + φ) ^ 3 := by
    linear_combination (69 * φ ^ 2 + 36 * φ - 24) * φ_sq
  rw [turn, h, gain]
  have hne : 0 < 2 + φ := by linarith [φ_pos]
  field_simp
  linarith only [congrArg (fun t : ℝ => t * a) hφ]

abbrev Triple := Fin 3 → ℝ

/-- Three unweighted off-critical readings at `(0,1,1)/√2`, `(1,0,1)/√2`, `(1,1,0)/√2`. -/
def signals (b : Triple) : Triple :=
  ![turn (b 0) (b 1) (b 2), turn (b 1) (b 2) (b 0), turn (b 2) (b 0) (b 1)]

theorem diagonal (b : Triple) : signals b = gain • b := by
  funext i
  unfold signals
  simp only [one_direction]
  fin_cases i <;> rfl

section Reconstruction
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

def recover (A : V →ₗ[ℝ] Triple) (T : Triple → V) (visible : V) (y : Triple) : V :=
  visible + T (gain⁻¹ • (y - A visible))

/-- Exact closed-form restoration of the 3D rotation kernel from any visible 62-station representative
    under the kernel-spanning (`P z = 0 → ∃ b, T b = z`) and diagonal off-critical gain (`A (T b) = signals b`) laws. -/
theorem recovery (P : V →ₗ[ℝ] W) (A : V →ₗ[ℝ] Triple) (T : Triple → V)
    (hker : ∀ z, P z = 0 → ∃ b, T b = z)
    (hrot : ∀ b, A (T b) = signals b)
    (visible x : V) (h : P visible = P x) :
    recover A T visible (A x) = x := by
  obtain ⟨b, hb⟩ := hker (x - visible) (by rw [map_sub, h, sub_self])
  unfold recover
  rw [← map_sub, ← hb, hrot, diagonal, inv_smul_smul₀ gain_pos.ne', hb]
  abel

end Reconstruction

section Critical

def du (u v w : ℝ) : ℝ :=
  24 * u ^ 2 + (30 - 6 * (2 * φ - 1)) * (2 * u * v + w ^ 2) + (30 + 6 * (2 * φ - 1)) * (v ^ 2 + 2 * u * w)

def grad (p q r : ℝ) : ℝ := 24 * du ((p + 4) / 12) ((q + 4) / 12) ((r + 4) / 12)
def chord (p q : ℝ) : ℝ := q + (2 - 3 * φ) * p
def originOrEdge (p q r : ℝ) : Prop :=
  (p = 0 ∧ q = 0 ∧ r = 0) ∨ (p = -1 ∧ q = 2 - 3 * φ ∧ r = 3 * φ - 1)

/-- Boundary edge `u = 0` critical roots: `v = (3 - φ)/5` (12 vertices) and `v = (1 + φ)/3` (12 faces). -/
theorem boundary (v : ℝ) :
    du v (1 - v) 0 = du (1 - v) 0 v ↔ v = (3 - φ) / 5 ∨ v = (1 + φ) / 3 := by
  have fact : du v (1 - v) 0 - du (1 - v) 0 v =
      36 * (2 * φ - 1) * (v - (3 - φ) / 5) * (v - (1 + φ) / 3) := by
    unfold du
    linear_combination (24 * φ / 5 + 48 * v / 5 - 36 / 5) * φ_sq
  have nz : 36 * (2 * φ - 1) ≠ 0 := by linarith [gain_pos, show gain = 3 * (2 * φ - 1) / 5 by rfl]
  rw [← sub_eq_zero, fact, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  simp only [nz, false_or]

theorem angular_factor (p q r : ℝ) (hs : p + q + r = 0) :
    (p + 2 * q) * (grad p q r - grad r p q) - (2 * p + q) * (grad q r p - grad r p q) =
      -2 * chord p q * chord q r * chord r p := by
  rw [show r = -p - q by linarith]
  unfold grad du chord
  linear_combination (54 * φ * (p ^ 2 * q + p * q ^ 2) + 18 * p ^ 3 - 54 * p * q ^ 2 - 18 * q ^ 3) * φ_sq

theorem on_chord (p q r : ℝ) (hs : p + q + r = 0) (hl : chord p q = 0)
    (hg : grad p q r = grad r p q) : originOrEdge p q r := by
  unfold chord at hl
  have h : grad p q r - grad r p q = 96 * φ * p * (p + 1) := by
    rw [show r = -p - q by linarith, show q = -(2 - 3 * φ) * p by linarith]
    unfold grad du
    linear_combination (54 * φ + 18) * p ^ 2 * φ_sq
  rw [hg, sub_self] at h
  have nz : 96 * φ ≠ 0 := by linarith [φ_pos]
  rcases mul_eq_zero.mp h.symm with h0 | h1
  · have hp := (mul_eq_zero.mp h0).resolve_left nz
    rw [hp] at hl
    left
    exact ⟨hp, by linarith, by linarith⟩
  · have hp : p = -1 := by linarith
    rw [hp] at hl
    right
    exact ⟨hp, by linarith, by linarith⟩

/-- Exhaustion of all open-simplex stationary points: center `(1,1,1)/3` (8 face centers) and the three
    cyclic permutations of `(1, φ⁻², φ²)/4` (24 non-axial edge midpoints). -/
theorem interior (p q r : ℝ) (hs : p + q + r = 0)
    (h₁ : grad p q r = grad q r p) (h₂ : grad q r p = grad r p q) :
    originOrEdge p q r ∨ originOrEdge q r p ∨ originOrEdge r p q := by
  have h := angular_factor p q r hs
  rw [h₁, h₂, sub_self] at h
  have hz : -2 * chord p q * chord q r * chord r p = 0 := by linarith only [h]
  rcases mul_eq_zero.mp hz with h0 | h3
  · rcases mul_eq_zero.mp h0 with h01 | h02
    · exact Or.inl (on_chord p q r hs ((mul_eq_zero.mp h01).resolve_left (by norm_num))
        (h₁.trans h₂))
    · exact Or.inr (Or.inl (on_chord q r p (by linarith) h02 h₁.symm))
  · exact Or.inr (Or.inr (on_chord r p q (by linarith) h3 h₂.symm))

end Critical

section Motion
open Matrix
variable {n m k : Type*} [Fintype n] [Fintype m]

def reader (B : Matrix m n ℝ) (A : Matrix (Fin 3) n ℝ) : Matrix (m ⊕ Fin 3) n ℝ :=
  fromRows B A

def inverseReader (C : Matrix n m ℝ) (T : Matrix n (Fin 3) ℝ)
    (A : Matrix (Fin 3) n ℝ) : Matrix n (m ⊕ Fin 3) ℝ :=
  fromCols (C - (gain⁻¹ • T) * A * C) (gain⁻¹ • T)

variable [DecidableEq n] (B : Matrix m n ℝ) (A : Matrix (Fin 3) n ℝ)
    (C : Matrix n m ℝ) (T : Matrix n (Fin 3) ℝ)

theorem left_inverse (hvis : B * (C * B) = B)
    (hker : ∀ z, B *ᵥ z = 0 → ∃ b, T *ᵥ b = z)
    (hrot : ∀ b, A *ᵥ (T *ᵥ b) = signals b) :
    inverseReader C T A * reader B A = 1 := by
  apply Matrix.mulVec_injective
  funext x
  have hv := congrArg (fun M : Matrix m n ℝ => M *ᵥ x) hvis
  simp only [← mulVec_mulVec] at hv
  have h := recovery B.mulVecLin A.mulVecLin (fun b => T *ᵥ b)
    hker hrot (C *ᵥ (B *ᵥ x)) x hv
  change C *ᵥ (B *ᵥ x) + T *ᵥ (gain⁻¹ • (A *ᵥ x - A *ᵥ (C *ᵥ (B *ᵥ x)))) = x at h
  rw [mulVec_smul, mulVec_sub, smul_sub] at h
  rw [inverseReader, reader, fromCols_mul_fromRows, one_mulVec]
  simp only [add_mulVec, sub_mulVec, ← mulVec_mulVec, smul_mulVec]
  exact Eq.trans (by abel) h

/-- Multi-step equivariant operator transport over the `62 + 3` station reader under the visible
    generalized-inverse (`B * (C * B) = B`), kernel-spanning, and diagonal off-critical gain laws:
    preserves both the full source action and every unloaded linear readout functional across arbitrarily many steps `j`. -/
theorem transport [DecidableEq m] [Fintype k]
    (hvis : B * (C * B) = B)
    (hker : ∀ z, B *ᵥ z = 0 → ∃ b, T *ᵥ b = z)
    (hrot : ∀ b, A *ᵥ (T *ᵥ b) = signals b)
    (D : Matrix n n ℝ) (Q : Matrix k n ℝ) :
    let P := reader B A
    let R := inverseReader C T A
    let Dhat := P * D * R
    let Qhat := Q * R
    ∀ j : ℕ, R * (Dhat ^ j * P) = D ^ j ∧ Qhat * (Dhat ^ j * P) = Q * D ^ j := by
  intro P R Dhat Qhat
  have hr : R * P = 1 := left_inverse B A C T hvis hker hrot
  have hd : Dhat * P = P * D := by
    change P * D * R * P = _
    rw [Matrix.mul_assoc, hr, Matrix.mul_one]
  have hq : Qhat * P = Q := by
    change Q * R * P = _
    rw [Matrix.mul_assoc, hr, Matrix.mul_one]
  intro j
  have hpow : Dhat ^ j * P = P * D ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hd, Matrix.mul_assoc, ← pow_succ']
  exact ⟨by rw [hpow, ← Matrix.mul_assoc, hr, Matrix.one_mul],
         by rw [hpow, ← Matrix.mul_assoc, hq]⟩

end Motion
end
end Stations

/-! ## 2. Signed-Fourier `L ≥ 10` Six-Ring Belt Vector Decoder & `L < 10` Threshold -/

namespace Belt

variable {K : Type*} [Field K] [CharZero K]

def freq (a b : K) (m : ℤ) : K := a + b * (m : K) ^ 2
def react (w : K) (q : ℤ → K) (n : ℤ) : K := w * (q (n - 5) + q (n + 5))
def accel (a b : K) (g q : ℤ → K) (m : ℤ) : K := g m - freq a b m * q m

def recover (L : ℤ) (a b w : K) (g y y₂ : ℤ → K) (m : ℤ) : K :=
  if m ≤ L - 5 ∧ m ≠ -5 then
    let n := m + 5
    (freq a b (n + 5) * y n + y₂ n - react w g n) /
      (w * (freq a b (n + 5) - freq a b (n - 5)))
  else
    let n := m - 5
    (react w g n - y₂ n - freq a b (n - 5) * y n) /
      (w * (freq a b (n + 5) - freq a b (n - 5)))

theorem frequency_gap (a b w : K) (hb : b ≠ 0) (hw : w ≠ 0) (n : ℤ) (hn : n ≠ 0) :
    w * (freq a b (n + 5) - freq a b (n - 5)) ≠ 0 := by
  have h : freq a b (n + 5) - freq a b (n - 5) = 20 * b * (n : K) := by
    simp only [freq, Int.cast_add, Int.cast_sub, Int.cast_ofNat]
    ring
  rw [h]
  exact mul_ne_zero hw (mul_ne_zero (mul_ne_zero (by norm_num) hb) (Int.cast_ne_zero.mpr hn))

theorem recover_one (L : ℤ) (hL : 10 ≤ L) (a b w : K) (hb : b ≠ 0) (hw : w ≠ 0)
    (g q y y₂ : ℤ → K)
    (hy : ∀ n, -L ≤ n → n ≤ L → y n = react w q n ∧
      y₂ n = react w (accel a b g q) n)
    (m : ℤ) (hlo : -L - 5 ≤ m) (hhi : m ≤ L + 5) :
    recover L a b w g y y₂ m = q m := by
  unfold recover
  split
  · obtain ⟨h₁, h₂⟩ := hy (m + 5) (by omega) (by omega)
    apply (div_eq_iff (frequency_gap a b w hb hw (m + 5) (by omega))).mpr
    rw [h₁, h₂]
    simp only [react, accel, add_sub_cancel_right]
    ring
  · obtain ⟨h₁, h₂⟩ := hy (m - 5) (by omega) (by omega)
    apply (div_eq_iff (frequency_gap a b w hb hw (m - 5) (by omega))).mpr
    rw [h₁, h₂]
    simp only [react, accel, sub_add_cancel]
    ring

/-- Full 6-ring signed-Fourier recovery of position `q` and velocity `v` across `-L - 5 ≤ m ≤ L + 5`
    from four separated reaction observations `(y₀, y₁, y₂, y₃)` and known forcing at any `L ≥ 10`. -/
theorem four_observations (L : ℤ) (hL : 10 ≤ L)
    (a b w : Fin 6 → K) (hb : ∀ j, b j ≠ 0) (hw : ∀ j, w j ≠ 0)
    (g g' q v y₀ y₁ y₂ y₃ : Fin 6 → ℤ → K)
    (hy : ∀ j n, -L ≤ n → n ≤ L →
      (y₀ j n = react (w j) (q j) n ∧
       y₂ j n = react (w j) (accel (a j) (b j) (g j) (q j)) n) ∧
      (y₁ j n = react (w j) (v j) n ∧
       y₃ j n = react (w j) (accel (a j) (b j) (g' j) (v j)) n)) :
    ∀ j m, -L - 5 ≤ m → m ≤ L + 5 →
      recover L (a j) (b j) (w j) (g j) (y₀ j) (y₂ j) m = q j m ∧
      recover L (a j) (b j) (w j) (g' j) (y₁ j) (y₃ j) m = v j m := by
  intro j m hl hu
  exact ⟨recover_one L hL _ _ _ (hb j) (hw j) _ _ _ _
    (fun n x z => (hy j n x z).1) m hl hu,
    recover_one L hL _ _ _ (hb j) (hw j) _ _ _ _
    (fun n x z => (hy j n x z).2) m hl hu⟩

omit [CharZero K] in
/-- Sharp `L = 10` threshold: the `sin(5α)` mode (`±5` with opposite signs) cancels identically in both
    reaction maps for all `|n| < 10`, and becomes directly visible at `n = 10`. -/
theorem threshold (a b w d : K) (hw : w ≠ 0) (hd : d ≠ 0) :
    let q : ℤ → K := fun m => if m = 5 then d else if m = -5 then -d else 0
    (∀ n : ℤ, -10 < n → n < 10 →
      react w q n = 0 ∧ react w (accel a b (fun _ => 0) q) n = 0) ∧
      react w q 10 ≠ 0 := by
  intro q
  constructor
  · intro n _hl _hu
    by_cases hn : n = 0
    · subst n
      norm_num [q, react, accel, freq]
    · have h1 : q (n - 5) = 0 := by
        simp [q, show n - 5 ≠ 5 by omega, show n - 5 ≠ -5 by omega]
      have h2 : q (n + 5) = 0 := by
        simp [q, show n + 5 ≠ 5 by omega, show n + 5 ≠ -5 by omega]
      simp [react, accel, h1, h2]
  · norm_num [react, q, hw, hd]

end Belt

/-! ## 3. Two-Way Four-Part Schur Equivalence & Two-Port Dark-Pole Characterization -/

section SchurBlocks
open Matrix
variable {R : Type*} [CommRing R] {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I]

/-- Exact two-way (`↔`) graph equivalence of four-part Schur elimination (even when `S` is singular). -/
theorem four_return_iff (W : BlockWholeResponse R B I) (J : Matrix I I R)
    (hJ : J * W.A_ii = 1) (x : B → R) (y : I → R) (r : R) :
    let U := W.schurEliminate J
    (W.A_bb.mulVec x + W.A_bi.mulVec y = W.s_b ∧
     W.A_ib.mulVec x + W.A_ii.mulVec y = W.s_i ∧
     W.evalReadout x y = r) ↔
    (U.S.mulVec x = U.s_e ∧ y = J.mulVec (W.s_i - W.A_ib.mulVec x) ∧
     U.d_e + dotProduct U.q_e x = r) := by
  intro U
  constructor
  · rintro ⟨hb, hi, hr⟩
    obtain ⟨hs, he⟩ := W.schur_four_return_forward J hJ x y hb hi
    refine ⟨hs, ?_, he.symm.trans hr⟩
    rw [← hi, add_sub_cancel_left, mulVec_mulVec, hJ, one_mulVec]
  · rintro ⟨hs, rfl, hr⟩
    have hJ' : W.A_ii * J = 1 := mul_eq_one_comm.mp hJ
    have hi : W.A_ib.mulVec x + W.A_ii.mulVec (J.mulVec (W.s_i - W.A_ib.mulVec x)) =
        W.s_i := by
      rw [mulVec_mulVec, hJ', one_mulVec, add_sub_cancel]
    have hb : W.A_bb.mulVec x + W.A_bi.mulVec (J.mulVec (W.s_i - W.A_ib.mulVec x)) =
        W.s_b := by
      dsimp only [U, BlockWholeResponse.schurEliminate] at hs
      rw [sub_mulVec] at hs
      rw [mulVec_mulVec, mulVec_sub, mulVec_mulVec]
      funext i
      have hi' := congrFun hs i
      simp only [Pi.add_apply, Pi.sub_apply] at hi' ⊢
      linear_combination hi'
    exact ⟨hb, hi, (W.schur_four_return_forward J hJ x _ hb hi).2.trans hr⟩

/-- Every reduced boundary solution and reading admits a unique interior state lift `y`. -/
theorem unique_interior_iff (W : BlockWholeResponse R B I) (J : Matrix I I R)
    (hJ : J * W.A_ii = 1) (x : B → R) (r : R) :
    let U := W.schurEliminate J
    (∃! y : I → R, W.A_bb.mulVec x + W.A_bi.mulVec y = W.s_b ∧
        W.A_ib.mulVec x + W.A_ii.mulVec y = W.s_i ∧ W.evalReadout x y = r) ↔
    (U.S.mulVec x = U.s_e ∧ U.d_e + dotProduct U.q_e x = r) := by
  intro U
  constructor
  · rintro ⟨y, hy, _⟩
    obtain ⟨h, _, hr⟩ := (four_return_iff W J hJ x y r).mp hy
    exact ⟨h, hr⟩
  · rintro ⟨hs, hr⟩
    refine ⟨J.mulVec (W.s_i - W.A_ib.mulVec x),
      (four_return_iff W J hJ x _ r).mpr ⟨hs, rfl, hr⟩, ?_⟩
    exact fun y hy => ((four_return_iff W J hJ x y r).mp hy).2.1

end SchurBlocks

section SchurScalars
open Matrix
variable {R : Type*} [CommRing R]

def asBlock (W : Scalar2x2Response R) : BlockWholeResponse R Unit Unit :=
  ⟨Matrix.of fun _ _ => W.a00, Matrix.of fun _ _ => W.a01,
   Matrix.of fun _ _ => W.a10, Matrix.of fun _ _ => W.a11,
   fun _ => W.s0, fun _ => W.s1, fun _ => W.q0, fun _ => W.q1, W.d⟩

theorem scalar_four_return_iff (W : Scalar2x2Response R) (j : R)
    (hj : j * W.a11 = 1) (x y r : R) :
    let (S, se, qe, de) := W.eliminateSecond j
    (W.a00 * x + W.a01 * y = W.s0 ∧ W.a10 * x + W.a11 * y = W.s1 ∧
     W.d + W.q0 * x + W.q1 * y = r) ↔
    (S * x = se ∧ y = j * (W.s1 - W.a10 * x) ∧ de + qe * x = r) := by
  let J : Matrix Unit Unit R := Matrix.of fun _ _ => j
  have hJ : J * (asBlock W).A_ii = 1 := by
    ext i k
    cases i; cases k
    simp [Matrix.mul_apply, J, asBlock, hj]
  have h := four_return_iff (asBlock W) J hJ (fun _ => x) (fun _ => y) r
  simpa [asBlock, J, BlockWholeResponse.evalReadout, BlockWholeResponse.schurEliminate,
    Scalar2x2Response.eliminateSecond, Matrix.mulVec, Matrix.vecMul, Matrix.mul_apply,
    dotProduct, funext_iff, mul_assoc, sub_mul] using h

end SchurScalars

section TwoPortPole
variable {F : Type*} [Field F]

def port (κ l z f₀ f₁ q₀ q₁ d x y r : F) : Prop :=
  κ * x + (-κ * l) * y = f₀ ∧
  (-κ * l) * x + (κ * l ^ 2 + z) * y = f₁ ∧
  d + q₀ * x + q₁ * y = r

theorem port_iff (κ l z f₀ f₁ q₀ q₁ d x y r : F) (hκ : κ ≠ 0) :
    port κ l z f₀ f₁ q₀ q₁ d x y r ↔
    (z * y = f₁ + l * f₀ ∧ x = f₀ / κ + l * y ∧
      d + q₀ * f₀ / κ + (q₁ + l * q₀) * y = r) := by
  let W : Scalar2x2Response F :=
    ⟨κ * l ^ 2 + z, -κ * l, -κ * l, κ, f₁, f₀, q₁, q₀, d⟩
  have h := scalar_four_return_iff W κ⁻¹ (inv_mul_cancel₀ hκ) y x r
  have red : W.eliminateSecond κ⁻¹ =
      (z, f₁ + l * f₀, q₁ + l * q₀, d + q₀ * f₀ / κ) := by
    dsimp [W, Scalar2x2Response.eliminateSecond]
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
  have lift : κ⁻¹ * (f₀ - -κ * l * y) = f₀ / κ + l * y := by
    field_simp
    ring
  rw [red] at h
  dsimp only [W] at h
  rw [lift] at h
  rw [← h]
  unfold port
  rw [add_comm (κ * x), add_comm (-κ * l * x), add_right_comm d, and_left_comm]

theorem port_regular (κ l z f₀ f₁ q₀ q₁ d r : F) (hκ : κ ≠ 0) (hz : z ≠ 0) :
    (∃ x y, port κ l z f₀ f₁ q₀ q₁ d x y r) ↔
    d + q₀ * f₀ / κ + (q₁ + l * q₀) * (f₁ + l * f₀) / z = r := by
  constructor
  · rintro ⟨x, y, h⟩
    obtain ⟨hs, _, hr⟩ := (port_iff _ _ _ _ _ _ _ _ _ _ _ hκ).mp h
    rw [← hs, ← hr]
    field_simp
  · intro hr
    let y := (f₁ + l * f₀) / z
    refine ⟨f₀ / κ + l * y, y, (port_iff _ _ _ _ _ _ _ _ _ _ _ hκ).mpr
      ⟨mul_div_cancel₀ _ hz, rfl, ?_⟩⟩
    rw [← hr, mul_div_assoc (q₁ + l * q₀)]

/-- At the pole `z = 0`, an inhabited unique finite reading exists iff both the drive and readout functional are balanced. -/
theorem pole_single_reading_iff (κ l f₀ f₁ q₀ q₁ d : F) (hκ : κ ≠ 0) :
    (∃! r, ∃ x y, port κ l 0 f₀ f₁ q₀ q₁ d x y r) ↔
    (f₁ + l * f₀ = 0 ∧ q₁ + l * q₀ = 0) := by
  constructor
  · rintro ⟨r, ⟨x, y, h⟩, hu⟩
    obtain ⟨hs, _, _⟩ := (port_iff _ _ _ _ _ _ _ _ _ _ _ hκ).mp h
    rw [zero_mul] at hs
    have all (t : F) : d + q₀ * f₀ / κ + (q₁ + l * q₀) * t = r :=
      hu _ ⟨f₀ / κ + l * t, t, (port_iff _ _ _ _ _ _ _ _ _ _ _ hκ).mpr
        ⟨(zero_mul t).trans hs, rfl, rfl⟩⟩
    refine ⟨hs.symm, ?_⟩
    linear_combination all 1 - all 0
  · rintro ⟨hs, hq⟩
    refine ⟨d + q₀ * f₀ / κ, ⟨f₀ / κ + l * 0, 0,
      (port_iff _ _ _ _ _ _ _ _ _ _ _ hκ).mpr ⟨by simp [hs], rfl, by simp⟩⟩, ?_⟩
    rintro r ⟨x, y, h⟩
    obtain ⟨_, _, hr⟩ := (port_iff _ _ _ _ _ _ _ _ _ _ _ hκ).mp h
    simpa [hq] using hr.symm

/-- Every unbalanced second readout functional (`q₁ + l q₀ ≠ 0`) resolves each point of the resonant affine fiber at `z = 0`. -/
theorem pole_visible (κ l f₀ f₁ q₀ q₁ d r : F) (hκ : κ ≠ 0)
    (hf : f₁ + l * f₀ = 0) (hq : q₁ + l * q₀ ≠ 0) :
    ∃! y, ∃ x, port κ l 0 f₀ f₁ q₀ q₁ d x y r := by
  let y := (r - (d + q₀ * f₀ / κ)) / (q₁ + l * q₀)
  refine ⟨y, ⟨f₀ / κ + l * y, (port_iff _ _ _ _ _ _ _ _ _ _ _ hκ).mpr
    ⟨by simp [hf], rfl, ?_⟩⟩, ?_⟩
  · dsimp [y]
    rw [mul_div_cancel₀ _ hq, add_sub_cancel]
  · rintro t ⟨x, h⟩
    obtain ⟨_, _, hr⟩ := (port_iff _ _ _ _ _ _ _ _ _ _ _ hκ).mp h
    apply (eq_div_iff hq).mpr
    linear_combination hr

end TwoPortPole

/-! ## 4. Finite-`k` Multi-Face Ceiling (`φ⁻² < 1`) & Collective Slow-Root Dispersion -/

namespace Face
noncomputable section

structure Clamped where
  κ : ℝ
  l : ℝ
  m2 : ℝ
  T : ℝ
  stiffness : 0 < κ
  gap : 0 < m2
  tension : 0 ≤ T
  matched : κ * l ^ 2 = φ⁻¹ * m2

namespace Clamped
variable (A : Clamped)

def z (k : ℝ) : ℝ := A.m2 + A.T * k ^ 2
def pivot (k : ℝ) : ℝ := A.κ * A.l ^ 2 + A.z k
def influence (k : ℝ) : ℝ := (A.κ * A.l) ^ 2 / A.pivot k

theorem pivot_pos (k : ℝ) : 0 < A.pivot k :=
  add_pos_of_nonneg_of_pos (mul_nonneg A.stiffness.le (sq_nonneg _))
    (add_pos_of_pos_of_nonneg A.gap (mul_nonneg A.tension (sq_nonneg _)))

theorem both_charts (k f₀ f₁ q₀ q₁ d x y r : ℝ) :
    let j := (A.pivot k)⁻¹
    let h := A.κ * A.l
    (A.z k * y = f₁ + A.l * f₀ ∧ x = f₀ / A.κ + A.l * y ∧
      d + q₀ * f₀ / A.κ + (q₁ + A.l * q₀) * y = r) ↔
    ((A.κ - A.influence k) * x = f₀ + h * j * f₁ ∧
      y = j * (f₁ + h * x) ∧
      d + q₁ * j * f₁ + (q₀ + q₁ * j * h) * x = r) := by
  intro j h
  rw [← port_iff _ _ _ _ _ _ _ _ _ _ _ A.stiffness.ne']
  let W : Scalar2x2Response ℝ := ⟨A.κ, -h, -h, A.pivot k, f₀, f₁, q₀, q₁, d⟩
  have H := scalar_four_return_iff W j (inv_mul_cancel₀ (A.pivot_pos k).ne') x y r
  have he : W.eliminateSecond j =
      (A.κ - A.influence k, f₀ + h * j * f₁, q₀ + q₁ * j * h, d + q₁ * j * f₁) := by
    simp only [Scalar2x2Response.eliminateSecond, W, j, h, influence, div_eq_mul_inv,
      Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, trivial⟩ <;> ring
  rw [he] at H
  simpa only [W, h, pivot, port, neg_mul, sub_neg_eq_add] using H

theorem static : A.influence 0 = φ⁻¹ ^ 2 * A.κ := by
  have H : (A.κ * A.l) ^ 2 = A.κ * (φ⁻¹ * A.m2) := by rw [← A.matched]; ring
  apply (div_eq_iff (A.pivot_pos 0).ne').mpr
  rw [H]
  simp only [pivot, z, A.matched, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero]
  linear_combination -A.κ * φ⁻¹ * A.m2 * golden_partition

theorem finite_k (k : ℝ) :
    A.influence k ≤ φ⁻¹ ^ 2 * A.κ ∧
    (A.influence k = φ⁻¹ ^ 2 * A.κ ↔ A.T = 0 ∨ k = 0) := by
  have H : 0 < (A.κ * A.l) ^ 2 := by
    rw [mul_pow, pow_two A.κ, mul_assoc, A.matched]
    exact mul_pos A.stiffness (mul_pos (inv_pos.mpr φ_pos) A.gap)
  rw [← A.static]
  unfold influence
  have step : A.pivot k = A.pivot 0 + A.T * k ^ 2 := by unfold pivot z; ring
  have h0 := A.pivot_pos 0
  have hk := A.pivot_pos k
  constructor
  · apply div_le_div_of_nonneg_left H.le h0
    rw [step]
    exact le_add_of_nonneg_right (mul_nonneg A.tension (sq_nonneg _))
  · rw [div_eq_div_iff hk.ne' h0.ne', mul_right_inj' H.ne', step]
    simp [eq_comm]

end Clamped

/-- Arbitrary weighted collections of independent clamped faces at arbitrary wavenumbers `k i` and
    nonnegative bulk backing `d ≥ 0` stay bounded by `φ⁻² < 1`. -/
theorem independent_faces {ι : Type*} [Fintype ι] (A : ι → Clamped)
    (w k : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (d : ℝ) (hd : 0 ≤ d)
    (hκ : 0 < ∑ i, w i * (A i).κ) :
    let K := ∑ i, w i * (A i).κ
    let B := ∑ i, w i * (A i).influence (k i)
    B / (d + K) ≤ φ⁻¹ ^ 2 ∧
    (0 < d → B / (d + K) < φ⁻¹ ^ 2) ∧
    (∑ i, w i * (A i).influence 0) / K = φ⁻¹ ^ 2 ∧
    φ⁻¹ ^ 2 < 1 := by
  intro K B
  have hp : 0 < φ⁻¹ := inv_pos.mpr φ_pos
  have hφ := pow_pos hp 2
  have hdK : 0 < d + K := add_pos_of_nonneg_of_pos hd hκ
  have hsum : (∑ i, w i * (A i).influence 0) = φ⁻¹ ^ 2 * K := by
    unfold K
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [(A i).static]
    ring
  have hB : B ≤ φ⁻¹ ^ 2 * K := by
    rw [← hsum]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw i)
    rw [(A i).static]
    exact ((A i).finite_k (k i)).1
  refine ⟨(div_le_iff₀ hdK).mpr (hB.trans ?_), ?_, (div_eq_iff hκ.ne').mpr hsum, ?_⟩
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hd) hφ.le
  · intro hd'
    exact (div_lt_iff₀ hdK).mpr (hB.trans_lt (mul_lt_mul_of_pos_left
      (lt_add_of_pos_left _ hd') hφ))
  · linarith only [golden_partition, hp]

end
end Face

namespace Collective
open Set
noncomputable section

def response (m η r d : ℝ) : ℝ := (m - η * d) * (1 - r * d)

theorem change_variables (q w η r : ℝ) :
    (1 + q ^ 2 - η * w ^ 2) * (1 + r * (q ^ 2 - w ^ 2)) =
      response (1 + (1 - η) * q ^ 2) η r (w ^ 2 - q ^ 2) := by
  unfold response
  ring

theorem above_cone {q w η r s : ℝ} (hq : 0 < q) (hη : 0 ≤ η) (hfast : η < 1)
    (hr : 0 < r) (hs : s ≤ 1)
    (h : (1 + q ^ 2 - η * w ^ 2) * (1 + r * (q ^ 2 - w ^ 2)) = s) :
    q ^ 2 < w ^ 2 := by
  by_contra! hw
  have ha : 1 < 1 + q ^ 2 - η * w ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hw hη,
      mul_pos (sub_pos.mpr hfast) (sq_pos_of_pos hq)]
  have hb : 1 ≤ 1 + r * (q ^ 2 - w ^ 2) := le_add_of_nonneg_right
    (mul_nonneg hr.le (sub_nonneg.mpr hw))
  exact (not_lt_of_ge (h.le.trans hs))
    (ha.trans_le (le_mul_of_one_le_right (by linarith) hb))

def lower (m η r s d : ℝ) : Prop :=
  0 < d ∧ d < 1 / r ∧ response m η r d = s

theorem slow_root {m η r s : ℝ} (hη : 0 ≤ η) (hr : 0 < r) (hs : 0 < s) (hm : s < m) :
    ∃! d, lower m η r s d := by
  have h0 : response m η r 0 = m := by simp [response]
  have h1 : response m η r (1 / r) = 0 := by
    unfold response
    rw [mul_one_div_cancel hr.ne', sub_self, mul_zero]
  have hcont : Continuous (response m η r) := by unfold response; fun_prop
  have hpos := one_div_pos.mpr hr
  obtain ⟨d, hd, he⟩ := intermediate_value_Icc' hpos.le hcont.continuousOn
    (show s ∈ Icc (response m η r (1 / r)) (response m η r 0) by rw [h1, h0]; exact ⟨hs.le, hm.le⟩)
  have hn : 0 < d := hd.1.lt_of_ne (by intro h; rw [← h, h0] at he; linarith)
  have hp : d < 1 / r := hd.2.lt_of_ne (by intro h; rw [h, h1] at he; linarith)
  refine ⟨d, ⟨hn, hp, he⟩, ?_⟩
  rintro y ⟨hy, hu, hw⟩
  have hphase : 0 < 1 - r * d := by
    rw [lt_div_iff₀ hr] at hp
    nlinarith
  have hpy : 0 < 1 - r * y := by
    rw [lt_div_iff₀ hr] at hu
    nlinarith
  have hbulk : 0 < m - η * d :=
    pos_of_mul_pos_left (show 0 < (m - η * d) * (1 - r * d) by rw [← response, he]; exact hs)
      hphase.le
  have hden : 0 < r * (m - η * d) + η * (1 - r * y) :=
    add_pos_of_pos_of_nonneg (mul_pos hr hbulk) (mul_nonneg hη hpy.le)
  have hid : (y - d) * (r * (m - η * d) + η * (1 - r * y)) = 0 := by
    unfold response at he hw
    linear_combination he - hw
  exact sub_eq_zero.mp ((mul_eq_zero.mp hid).resolve_right hden.ne')

theorem gap_shift {η r s d : ℝ} (hr : 0 < r) (h : lower 1 η r s d) :
    (1 - s) / r - d = η * d * (1 - r * d) / r ∧
    (0 < η → d < (1 - s) / r) := by
  obtain ⟨hd, hu, he⟩ := h
  unfold response at he
  have hid : (1 - s) / r - d = η * d * (1 - r * d) / r := by
    field_simp
    linarith
  refine ⟨hid, fun hη => ?_⟩
  have hf : 0 < 1 - r * d := by rw [lt_div_iff₀ hr] at hu; nlinarith
  exact sub_pos.mp (hid.symm ▸ (div_pos (mul_pos (mul_pos hη hd) hf) hr) : 0 < (1 - s) / r - d)

theorem disk_and_faces (B : ContinuumSectorBridges canonicalMedium)
    {ι : Type*} [Fintype ι] (A : ι → Face.Clamped) (w k : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (b : ℝ) (hb : 0 ≤ b)
    (hκ : 0 < ∑ i, w i * (A i).κ)
    (q η r : ℝ) (hη : 0 ≤ η) (hfast : η < 1) (hr : 0 < r) :
    (∑ i, w i * (A i).influence (k i)) / (b + ∑ i, w i * (A i).κ) < B.s_disk ∧
    (∃! d, lower (1 + (1 - η) * q ^ 2) η r B.s_disk d) := by
  obtain ⟨hlo, hhi, _⟩ := B.galactic_critical_ring_and_lensing
  have hpos := lt_trans (sq_pos_of_pos (inv_pos.mpr φ_pos)) hlo
  have hm : B.s_disk < 1 + (1 - η) * q ^ 2 :=
    hhi.trans_le (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hfast.le) (sq_nonneg _)))
  exact ⟨(Face.independent_faces A w k hw b hb hκ).1.trans_lt hlo, slow_root hη hr hpos hm⟩

/-- Exact signed difference `product - slope = ε((a ξ²)⁻¹ - 1)`, vanishing iff `a ξ² = 1`. -/
theorem product_minus_slope (L : GoldenCosseratLagrangian)
    (a ξ2 cH2 s ε : ℝ) (ha : 0 < a) (hx : 0 < ξ2) (hc : 0 < cH2)
    (he : 0 < ε) (hs : s = 1 - ε) :
    let product := (cH2 * ε / ξ2) * ((a⁻¹ + s * ξ2) / ε) / cH2
    let slope := 1 + s / (a * ξ2)
    product - slope = ε * ((a * ξ2)⁻¹ - 1) ∧
    (product = slope ↔ a * ξ2 = 1) := by
  intro product slope
  obtain ⟨_, _, _, _, _, hg, _⟩ := stored_load_gravity_collective_and_penning_recoil L 0 1 (by norm_num)
  obtain ⟨hprod, hne⟩ := hg cH2 a ξ2 s ε hc.ne' ha.ne' hx.ne' he.ne' hs
  change product = _ at hprod
  rw [hprod]
  unfold slope
  refine ⟨?_, ⟨fun h => Classical.byContradiction fun hn => hne hn h, ?_⟩⟩
  · rw [hs, div_eq_mul_inv]
    ring
  · intro h
    rw [h]
    ring

end
end Collective

end NeoclassicalInterlock

end
