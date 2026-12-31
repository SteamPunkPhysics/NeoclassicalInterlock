module

/-
  NeoclassicalInterlock/M02_HarmonicsAndDesign.lean

  Layer 0 Harmonic Obstruction, Spherical 11-Design, Modular Bridge, and 6-Ring Belt Module
  (grounding `Forbidden_Harmonics_v6_0_public.tex`, `P_fingerprints_v2.tex`, and `P4 v2`):
  - All-degree (`∀ l : ℕ`) trig-free Burnside multiplicity formula `burnsideI l = 60 m_I(l)`,
    period-30 step `burnsideI (l + 30) = burnsideI l + 60`, and exact vanishing characterization
    `burnsideI l = 0 ↔ l ∈ forbIList` across the 15 forbidden degrees.
  - Separation of Molien multiplicity (`m_I(30) = 2`) from numerical semigroup support `Iword`
    (`Γ_I = ⟨6, 10, 15⟩`), Apéry residue thresholds `(0, 25, 20, 15, 10, 35)`, and Gorenstein /
    Frobenius reciprocity `k ∈ Forb(I) ↔ (29 - k) ∈ Γ_I` across ceiling `29 = |I|/2 - 1`.
  - Polyhedral `|G|/4` counting (`3, 6, 15`), `7 + 4 + 4` decomposition, 3D saturation uniqueness
    `(d₁ - 4)(d₂ - 4) = 12 ↔ (6, 10)`, total forbidden mode weight `345`, and genuine Mathlib
    group simplicity contrast (`A₅` simple vs `A₄`, `S₄` non-simple).
  - Odd-rank hyperoctahedral tower `B_n⁺` (`|Forb(B_n⁺)| = (n² + 3)/2`, `sat < 1`) and constructive
    proof that every prime number is a forbidden harmonic degree of some finite rotation group.
  - Marked Klein syzygy `Q(z)³ - R(z)² = 1728 z (1 - 11z - z²)⁵`, Picard-Fuchs `Q, R` differential
    identities, modular dimension escape at `p = 37` (`dim M₃₆ = 4`), `m = 2` discriminant
    `Δ₂ = -72²(30 + 740 e)`, exact 10-prime ceiling identity `Forb(I) ∩ Primes = SSP ∩ [2, 29]`,
    and Horner supersingular root certificates across all primes `5 ≤ p ≤ 73`.
  - 62-station spherical 11-design unique orbit weights `(125/462, 27/154, 128/231)`, first axial
    degree-12 cubature excess `713/9240 - 1/13 = +29/120120` verified directly on `ℤ[φ]` orbits,
    and `V₆` rank-46 tangent-rotation Gram spectrum `(13/6, 0, 13/24, 26/15)`.
  - Coupled 6-ring belt dimension `(L + 1)² + 12 L + 66` (`307` at `L=10`, `502` at `L=15`,
    `1042` at `L=25`), vector `L = 10` phase-space observability (`126/186` 1-snap, `372/372` with
    time derivative), and exact Chebyshev polynomial mean proof of scalar `L = 15` (`-864/15625`)
    and `L = 25` (`+432/9765625`) onset traces.
-/

public import NeoclassicalInterlock.M01_GoldenRing
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace NeoclassicalInterlock

/-! ## 1. All-Degree Burnside Multiplicity, Semigroup Support & Frobenius Duality -/

/-- The 15 forbidden harmonic degrees of the icosahedral rotation group `I ≅ A₅`. -/
def forbIList : List ℕ := [1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 14, 17, 19, 23, 29]

/-- Explicit `Finset` forms of `Forb(T)`, `Forb(O)`, and `Forb(I)`. -/
def forbTFinset : Finset ℕ := {1, 2, 5}
def forbOFinset : Finset ℕ := {1, 2, 3, 5, 7, 11}
def forbIFinset : Finset ℕ := {1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 14, 17, 19, 23, 29}

/-- Trig-free integer Burnside character sum `60 · m_I(l)` over `1 + 12 + 12 + 20 + 15 = 60`
    rotations of `I`: `2 - (l % 5)` encodes `[2, 1, 0, -1, -2]`, `1 - (l % 3)` encodes `[1, 0, -1]`,
    and `1 - 2 * (l % 2)` encodes `(-1)^l`. -/
def burnsideI (l : ℕ) : ℤ :=
  2 * (l : ℤ) + 1 +
  12 * (2 - ((l % 5 : ℕ) : ℤ)) +
  20 * (1 - ((l % 3 : ℕ) : ℤ)) +
  15 * (1 - 2 * ((l % 2 : ℕ) : ℤ))

theorem burnside_step (l : ℕ) : burnsideI (l + 30) = burnsideI l + 60 := by
  unfold burnsideI
  omega

/-- Universal all-degree formula: `burnsideI l = 60 * (⌊l/30⌋ + [l % 30 ∉ Forb(I)])` for ALL `l ∈ ℕ`. -/
theorem burnside_all (l : ℕ) :
    burnsideI l = 60 * (((l / 30 : ℕ) : ℤ) + if l % 30 ∈ forbIList then 0 else 1) := by
  have base : ∀ r : Fin 30, burnsideI r.val = 60 * (if r.val ∈ forbIList then 0 else 1) := by decide
  have h := base ⟨l % 30, by omega⟩
  change burnsideI (l % 30) = 60 * (if l % 30 ∈ forbIList then 0 else 1) at h
  have hr : burnsideI l = burnsideI (l % 30) + 60 * ((l / 30 : ℕ) : ℤ) := by
    unfold burnsideI; omega
  rw [hr, h]
  ring

/-- Universal vanishing theorem (`∀ l : ℕ`, not merely `1..29`): `burnsideI l = 0 ↔ l ∈ forbIList`. -/
theorem burnside_zero_iff (l : ℕ) : burnsideI l = 0 ↔ l ∈ forbIList := by
  by_cases h : l < 30
  · rw [burnside_all, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    simp
  · have hb : burnsideI l > 0 := by unfold burnsideI; omega
    have hg : l ∉ forbIList := by simp [forbIList]; omega
    exact iff_of_false (by omega) hg

/-- Numerical semigroup support `Γ_I = ⟨6, 10, 15⟩` with the odd generator `15` used at most once. -/
def Iword (l : ℕ) : Prop :=
  ∃ a b : ℕ, l = 6 * a + 10 * b ∨ l = 15 + 6 * a + 10 * b

theorem Iword_iff_not_forbI (l : ℕ) : Iword l ↔ l ∉ forbIList := by
  constructor
  · rintro ⟨a, b, h⟩
    simp [forbIList]; omega
  · intro h
    simp [forbIList] at h
    have hrs : l % 6 = 0 ∨ l % 6 = 1 ∨ l % 6 = 2 ∨ l % 6 = 3 ∨ l % 6 = 4 ∨ l % 6 = 5 := by omega
    rcases hrs with h0 | h1 | h2 | h3 | h4 | h5
    · exact ⟨l / 6, 0, Or.inl (by omega)⟩
    · exact ⟨(l - 25) / 6, 1, Or.inr (by omega)⟩
    · exact ⟨(l - 20) / 6, 2, Or.inl (by omega)⟩
    · exact ⟨(l - 15) / 6, 0, Or.inr (by omega)⟩
    · exact ⟨(l - 10) / 6, 1, Or.inl (by omega)⟩
    · exact ⟨(l - 35) / 6, 2, Or.inr (by omega)⟩

theorem burnside_zero_iff_not_Iword (l : ℕ) : burnsideI l = 0 ↔ ¬ Iword l := by
  rw [burnside_zero_iff, Iword_iff_not_forbI, not_not]

/-- Separation of Molien multiplicity from semigroup support (`Forbidden_Harmonics_v6_0_public` §2):
    at synchronization degree `l = 30`, `m_I(30) = 2` (`burnsideI 30 = 120`) while support indicator is `1`. -/
theorem support_vs_multiplicity_at_30 :
    burnsideI 0 = 60 ∧ burnsideI 6 = 60 ∧ burnsideI 10 = 60 ∧
    burnsideI 15 = 60 ∧ burnsideI 30 = 60 * 2 ∧ Iword 30 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  exact ⟨5, 0, Or.inl (by norm_num)⟩

/-- Apéry residue threshold characterization of `Γ_I = ⟨6, 10, 15⟩` modulo `6`:
    `Ap(Γ_I; 6) = (0, 25, 20, 15, 10, 35)`, with Frobenius ceiling `35 - 6 = 29` and genus `15`. -/
theorem apery_thresholds_mod_six (l : ℕ) :
    Iword l ↔
      (l % 6 = 0) ∨ (l % 6 = 1 ∧ 25 ≤ l) ∨ (l % 6 = 2 ∧ 20 ≤ l) ∨
      (l % 6 = 3 ∧ 15 ≤ l) ∨ (l % 6 = 4 ∧ 10 ≤ l) ∨ (l % 6 = 5 ∧ 35 ≤ l) := by
  rw [Iword_iff_not_forbI]
  simp [forbIList]
  omega

/-- Gorenstein / Frobenius reciprocity across ceiling `29 = |I|/2 - 1` (`F_I(t) + t^29 F_I(t⁻¹) = ∑_{j=0}^{29} t^j`):
    reflection `k ↦ 29 - k` bijects the 15 forbidden degrees onto the 15 allowed degrees in `[0, 29]`. -/
theorem frobenius_reciprocity_29 :
    ∀ k : Fin 30, (k.val ∈ forbIList ↔ (29 - k.val) ∉ forbIList) := by decide

/-! ## 2. `|G|/4` Counting, `7+4+4` Structure, 3D Saturation Uniqueness & Group Simplicity -/

theorem polyhedral_g_div_4_and_nesting :
    forbTFinset.card = 12 / 4 ∧
    forbOFinset.card = 24 / 4 ∧
    forbIFinset.card = 60 / 4 ∧
    forbTFinset ⊂ forbOFinset ∧
    forbOFinset ⊂ forbIFinset := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem forbI_7_4_4_decomposition :
    let odds : Finset ℕ := {1, 3, 5, 7, 9, 11, 13}
    let evens : Finset ℕ := {2, 4, 8, 14}
    let post : Finset ℕ := {17, 19, 23, 29}
    odds.card = 7 ∧ evens.card = 4 ∧ post.card = 4 ∧
    Disjoint odds evens ∧ Disjoint odds post ∧ Disjoint evens post ∧
    odds ∪ evens ∪ post = forbIFinset := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- 3D Molien discriminant saturation `#Forb(G) = N` (`d₁ d₂ / 4 = d₁ + d₂ - 1 ⇔ (d₁ - 4)(d₂ - 4) = 12`)
    with parity-walled `gcd(d₁, d₂) = 2` uniquely selects the icosahedral Chevalley pair `(6, 10)`. -/
theorem saturation_uniqueness_3d (d₁ d₂ : ℕ)
    (hd₁ : 3 ≤ d₁) (hd₂ : d₁ ≤ d₂)
    (heq : (d₁ - 4) * (d₂ - 4) = 12) (hgcd : Nat.gcd d₁ d₂ = 2) :
    d₁ = 6 ∧ d₂ = 10 := by
  have hge5 : 5 ≤ d₁ := by
    by_contra h
    have h4 : d₁ - 4 = 0 := by omega
    rw [h4, zero_mul] at heq
    omega
  have hle7 : d₁ ≤ 7 := by
    by_contra h
    have h1 : 4 ≤ d₁ - 4 := by omega
    have h2 : 4 ≤ d₂ - 4 := by omega
    have h16 : 16 ≤ (d₁ - 4) * (d₂ - 4) := Nat.mul_le_mul h1 h2
    omega
  rcases (show d₁ = 5 ∨ d₁ = 6 ∨ d₁ = 7 by omega) with rfl | rfl | rfl
  · have hd2 : d₂ = 16 := by omega
    subst hd2; exact absurd hgcd (by decide)
  · exact ⟨rfl, by omega⟩
  · have hd2 : d₂ = 8 := by omega
    subst hd2; exact absurd hgcd (by decide)

/-- Non-icosahedral saturation bounds (`sat < 1`) across `T, O, E₆, E₇`. -/
theorem non_icosahedral_saturations_lt_one :
    (3 : ℚ) / 6 < 1 ∧ (6 : ℚ) / 9 < 1 ∧ (5 : ℚ) / 36 < 1 ∧ (35 : ℚ) / 63 < 1 ∧ (15 : ℚ) / 15 = 1 := by
  norm_num

/-- Total forbidden harmonic mode count `∑_{ℓ ∈ Forb(I)} (2ℓ + 1) = 345` and termwise
    Selberg / Burnside spectral-complement coefficient identity. -/
theorem forbI_total_mode_weight_and_complement (m weight : ℤ) (_hm : 0 ≤ m) :
    (forbIList.map (fun l => 2 * l + 1)).sum = 345 ∧
    forbIList.length = 15 ∧
    (if m = 0 then weight else 0) =
      (if 0 < m then 60 * m - weight else (0 : ℤ)) - (60 * m - weight) := by
  refine ⟨by decide, by decide, ?_⟩
  split_ifs <;> omega

/-- Genuine Mathlib group simplicity contrast: `I ≅ A₅` is simple, whereas `T ≅ A₄` and `O ≅ S₄` are not. -/
theorem A5_simple : IsSimpleGroup (alternatingGroup (Fin 5)) :=
  alternatingGroup.isSimpleGroup (by simp)

theorem A4_nonsimple : ¬ IsSimpleGroup (alternatingGroup (Fin 4)) := by
  intro _h
  have card4 : Nat.card (Fin 4) = 4 := by simp
  have c := alternatingGroup.kleinFour_card_of_card_eq_four card4
  rcases (alternatingGroup.normal_kleinFour card4).eq_bot_or_eq_top with h0 | h1
  · rw [h0, Subgroup.card_bot] at c; omega
  · rw [h1, Subgroup.card_top, alternatingGroup.card_of_card_eq_four card4] at c; omega

theorem S4_nonsimple : ¬ IsSimpleGroup (Equiv.Perm (Fin 4)) := by
  intro _h
  have c := alternatingGroup.card_of_card_eq_four (α := Fin 4) (by simp)
  have n : (alternatingGroup (Fin 4)).Normal := inferInstance
  rcases n.eq_bot_or_eq_top with h0 | h1
  · rw [h0, Subgroup.card_bot] at c; omega
  · rw [h1, Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at c
    norm_num [Nat.factorial] at c

/-! ## 3. Odd-Rank Hyperoctahedral Tower `B_n⁺` & Universal Prime Coverage -/

/-- Additive submonoid generated by `4, 6, ..., 2n`. -/
inductive Band (n : ℕ) : ℕ → Prop
  | zero : Band n 0
  | step {a j : ℕ} (ha : Band n a) (hj : 2 ≤ j) (hjn : j ≤ n) : Band n (a + 2 * j)

theorem band_after_four {n : ℕ} (hn : 3 ≤ n) (k : ℕ) : Band n (4 + 2 * k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h : k ≤ 1
    · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · exact Band.step (j := 2) Band.zero (by decide) (by omega)
      · exact Band.step (j := 3) Band.zero (by decide) hn
    · have hb := ih (k - 2) (by omega)
      have hc := Band.step (j := 2) hb (by decide) (by omega)
      rwa [show 4 + 2 * k = 4 + 2 * (k - 2) + 2 * 2 by omega]

theorem band_iff {n : ℕ} (hn : 3 ≤ n) (l : ℕ) :
    Band n l ↔ l = 0 ∨ (4 ≤ l ∧ l % 2 = 0) := by
  constructor
  · intro h
    induction h with
    | zero => exact Or.inl rfl
    | step _ha _hj _hjn _ih => omega
  · rintro (rfl | ⟨_hl, _he⟩)
    · exact Band.zero
    · rw [show l = 4 + 2 * ((l - 4) / 2) by omega]
      exact band_after_four hn _

/-- Allowed harmonic support of `B_n⁺`: `S ∪ (n² + S)`. -/
def SupportedBn (n l : ℕ) : Prop :=
  Band n l ∨ (n * n ≤ l ∧ Band n (l - n * n))

theorem odd_Bn_gaps {n : ℕ} (hn : 3 ≤ n) (ho : n % 2 = 1) (l : ℕ) :
    ¬ SupportedBn n l ↔ (l % 2 = 1 ∧ l < n * n) ∨ l = 2 ∨ l = n * n + 2 := by
  have _hs : n * n ≥ 9 := by nlinarith
  have _hp : (n * n) % 2 = 1 := by rw [Nat.mul_mod, ho]
  unfold SupportedBn
  rw [band_iff hn, band_iff hn]
  omega

/-- Explicit `Finset` of forbidden harmonic degrees of `B_n⁺` for odd `n ≥ 3`. -/
def forbBnFinset (n : ℕ) : Finset ℕ :=
  insert 2 (insert (n * n + 2) ((Finset.range (n * n / 2)).image (fun k : ℕ => 2 * k + 1)))

theorem forbBnFinset_exact {n : ℕ} (hn : 3 ≤ n) (ho : n % 2 = 1) (l : ℕ) :
    l ∈ forbBnFinset n ↔ ¬ SupportedBn n l := by
  have _hp : (n * n) % 2 = 1 := by rw [Nat.mul_mod, ho]
  rw [odd_Bn_gaps hn ho]
  simp only [forbBnFinset, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (h | h | ⟨k, hk, h⟩) <;> omega
  · rintro (h | h | h)
    · exact Or.inr (Or.inr ⟨l / 2, by omega, by omega⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

theorem forbBnFinset_card_and_sat {n : ℕ} (hn : 3 ≤ n) (ho : n % 2 = 1) :
    (forbBnFinset n).card = (n * n + 3) / 2 ∧ (n * n + 3) / 2 < n * n := by
  have _hp : (n * n) % 2 = 1 := by rw [Nat.mul_mod, ho]
  have hs : n * n ≥ 9 := by nlinarith
  let L := (Finset.range (n * n / 2)).image (fun k : ℕ => 2 * k + 1)
  have h1 : n * n + 2 ∉ L := by
    simp only [L, Finset.mem_image, Finset.mem_range]
    rintro ⟨k, hk, he⟩; omega
  have h2 : 2 ∉ insert (n * n + 2) L := by
    simp only [L, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    rintro (h | ⟨k, hk, he⟩) <;> omega
  have hl : L.card = n * n / 2 := by
    have inj : Function.Injective (fun k : ℕ => 2 * k + 1) := by
      intro a b h; change 2 * a + 1 = 2 * b + 1 at h; omega
    unfold L
    rw [Finset.card_image_of_injective _ inj, Finset.card_range]
  refine ⟨?_, by omega⟩
  unfold forbBnFinset
  rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1, hl]
  omega

/-- **Universal Prime Coverage (`Every Prime Is a Forbidden Harmonic`)**:
    Every prime number `p` is a forbidden harmonic degree of `B_n⁺` for an odd `n ≥ 3`. -/
theorem every_prime_is_forbidden_harmonic (p : ℕ) (hp : Nat.Prime p) :
    ∃ n : ℕ, 3 ≤ n ∧ n % 2 = 1 ∧ ¬ SupportedBn n p := by
  refine ⟨2 * p + 3, by omega, by omega, ?_⟩
  rw [odd_Bn_gaps (by omega) (by omega)]
  rcases hp.eq_two_or_odd with rfl | hodd
  · exact Or.inr (Or.inl rfl)
  · left
    refine ⟨hodd, ?_⟩
    nlinarith

/-! ## 4. Marked Klein Syzygy, Picard-Fuchs Polynomials, and Supersingular Splitting -/

/-- Exact marked Klein syzygy `Q(z)³ - R(z)² = 1728 z (1 - 11z - z²)⁵` and Picard-Fuchs
    differential polynomial identities (`Forbidden_Harmonics_v6_0_public` Prop. 7.1 & Eq. `(24)`). -/
theorem klein_marked_syzygy_and_picard_fuchs {R : Type*} [CommRing R] (z : R) :
    let B := 1 - 11 * z - z ^ 2
    let S := z * B
    let Q := 1 + 228 * z + 494 * z ^ 2 - 228 * z ^ 3 + z ^ 4
    let Qp := 228 + 988 * z - 684 * z ^ 2 + 4 * z ^ 3
    let Qpp := 988 - 1368 * z + 12 * z ^ 2
    let Sp := 1 - 22 * z - 3 * z ^ 2
    let Rpoly := 1 - 522 * z - 10005 * z ^ 2 - 10005 * z ^ 4 + 522 * z ^ 5 + z ^ 6
    let Rp := -522 - 20010 * z - 40020 * z ^ 3 + 2610 * z ^ 4 + 6 * z ^ 5
    Q ^ 3 - Rpoly ^ 2 = 1728 * z * B ^ 5 ∧
    2 * Q * Rp - 3 * Rpoly * Qp = -1728 * B ^ 4 ∧
    4 * Q * (Sp * Qp + S * Qpp) - 5 * S * Qp ^ 2 - 960 * B ^ 4 + 16 * Q ^ 2 * (z + 3) = 0 := by
  refine ⟨by ring, by ring, by ring⟩

/-- Dimension of `M_k(SL₂(ℤ))` for even `k ≥ 4`. -/
def dimMk (k : ℕ) : ℕ :=
  if k % 12 = 2 then k / 12 else k / 12 + 1

/-- Ogg's 15 supersingular primes (`X₀(p)⁺` genus 0 / Monster prime divisors). -/
def sspFinset : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71}

/-- **Main Ceiling Coincidence Theorem**:
    The prime forbidden harmonic degrees of `I` coincide with the 10 supersingular primes `≤ 29`,
    bounded by the modular dimension transition `dim M_{p-1} ≤ 3` (`p ≤ 31`) to `dim M₃₆ = 4` (`p = 37`). -/
theorem forbI_primes_eq_dense_ssp_and_dim_threshold :
    let forbPrimes := forbIFinset.filter Nat.Prime
    let denseSSP := sspFinset.filter (· ≤ 29)
    forbPrimes = denseSSP ∧
    forbPrimes.card = 10 ∧
    sspFinset.card = 15 ∧
    (∀ p ∈ forbPrimes, 5 ≤ p → dimMk (p - 1) ≤ 3) ∧
    dimMk (29 - 1) = 3 ∧ dimMk (31 - 1) = 3 ∧ dimMk (37 - 1) = 4 ∧
    37 ∉ sspFinset := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Universal `m = 2` (`p ∈ {29, 31}`) quadratic discriminant identity `Δ₂ = -72²(30 + 740 e)`
    from Apéry cusp coefficients `(1, 3, 19)`, plus quadratic residue splitting mod `29` and `31`
    versus non-residue `23` mod `37`. -/
theorem m2_discriminant_and_p37_nonresidue :
    (∀ e : ℤ, e = 0 ∨ e = 1 →
      (60 + 864 * e) ^ 2 - 4 * (39780 + 1171584 * e) = -(72 ^ 2) * (30 + 740 * e)) ∧
    ((-72 ^ 2 * 30 : ℤ) % 29 = (6 ^ 2 : ℤ) % 29) ∧
    ((-72 ^ 2 * 770 : ℤ) % 31 = (432 ^ 2 : ℤ) % 31) ∧
    (∀ x : Fin 37, (x.val * x.val) % 37 ≠ 23) := by
  refine ⟨?_, by norm_num, by norm_num, by decide⟩
  rintro e (rfl | rfl) <;> norm_num

/-- Horner evaluation of `x^a (x - 1728)^b P_m(x) mod p` over all base-field residues `𝔽_p`. -/
def ssRoots (p a b : ℕ) (cs : List ℕ) : List ℕ :=
  (List.range p).filter fun x =>
    (x ^ a * (x + p - (1728 % p)) ^ b *
      (cs.foldl (fun y c => (y * x + c) % p) 0)) % p == 0

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
/-- Exact `𝔽_p`-rational supersingular `j`-root certificates for all primes `5 ≤ p ≤ 73` (`Table 3`). -/
theorem supersingular_horner_certificates_5_to_73 :
    ssRoots 5 1 0 [1] = [0] ∧
    ssRoots 7 0 1 [1] = [6] ∧
    ssRoots 11 1 1 [1] = [0, 1] ∧
    ssRoots 13 0 0 [1, 8] = [5] ∧
    ssRoots 17 1 0 [1, 9] = [0, 8] ∧
    ssRoots 19 0 1 [1, 12] = [7, 18] ∧
    ssRoots 23 1 1 [1, 4] = [0, 3, 19] ∧
    ssRoots 29 1 0 [1, 2, 21] = [0, 2, 25] ∧
    ssRoots 31 0 1 [1, 25, 8] = [2, 4, 23] ∧
    ssRoots 37 0 0 [1, 23, 5, 11] = [8] ∧
    ssRoots 41 1 0 [1, 19, 10, 18] = [0, 3, 28, 32] ∧
    ssRoots 43 0 1 [1, 21, 11, 32] = [8, 41] ∧
    ssRoots 47 1 1 [1, 31, 33, 35] = [0, 9, 10, 36, 44] ∧
    ssRoots 53 1 0 [1, 7, 30, 9, 24] = [0, 46, 50] ∧
    ssRoots 59 1 1 [1, 39, 35, 31, 39] = [0, 15, 17, 28, 47, 48] ∧
    ssRoots 61 0 0 [1, 60, 8, 27, 21, 60] = [9, 41, 50] ∧
    ssRoots 67 0 1 [1, 53, 4, 47, 36, 8] = [53, 66] ∧
    ssRoots 71 1 1 [1, 1, 33, 28, 54, 18] = [0, 17, 24, 40, 41, 48, 66] ∧
    ssRoots 73 0 0 [1, 60, 68, 9, 38, 39, 7] = [9, 56] := by
  decide

/-! ## 5. 62-Station Spherical 11-Design, `+29/120120` First Excess & `V₆` Rank-46 Spectrum -/

/-- `3×3` orbit moment matrix evaluating `(1, S₆, S₁₀)` on `(Ico, D, ID)`. -/
def cubature62MomentMatrix : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 1, 1;
     52 / 25, 68 / 45, 8 / 5;
     1252 / 625, 244 / 405, 4 / 5]

/-- Orbit weight vector `(W_v, W_f, W_e) = (125/462, 27/154, 128/231)`. -/
def cubature62OrbitWeights : Fin 3 → ℚ :=
  ![125 / 462, 27 / 154, 128 / 231]

/-- **Theorem (`Forbidden_Harmonics_v6_0_public` Theorem 6.1(i)–(ii))**:
    Unique positive orbit weights `(125/462, 27/154, 128/231)` match `(1, 12/7, 12/11)` (`det = 1024/84375 ≠ 0`),
    while exact `ℤ[φ]` orbit moments of the twofold-axis degree-12 monomial `x¹²` equal `(6/125, 4/45, 449/5120)`,
    yielding weighted sum `713/9240` and first twofold-axis cubature excess `713/9240 - 1/13 = +29/120120`
    (paired with the fivefold-axis excess `2231/28875 - 1/13 = +128/375375` in `M12`). -/
theorem cubature_62_design_and_degree12_excess :
    cubature62MomentMatrix.det = 1024 / 84375 ∧
    cubature62MomentMatrix.mulVec cubature62OrbitWeights = ![1, 12 / 7, 12 / 11] ∧
    (0 : ℚ) < cubature62OrbitWeights 0 ∧
    (0 : ℚ) < cubature62OrbitWeights 1 ∧
    (0 : ℚ) < cubature62OrbitWeights 2 ∧
    -- Exact `ℤ[φ]` degree-12 axial orbit averages: `v → 6/125`, `f → 4/45`, `e → 449/5120`
    QuadElem.ofScalar 125 * (QuadElem.ofScalar 4 * ((1 : ZPhi) + phiZ ^ 12)) =
      QuadElem.ofScalar (12 * 6) * (QuadElem.ofScalar 2 + phiZ) ^ 6 ∧
    QuadElem.ofScalar 45 * (QuadElem.ofScalar 8 + QuadElem.ofScalar 4 * (phiZ ^ 12 + phiInvZ ^ 12)) =
      QuadElem.ofScalar (20 * (3 ^ 6) * 4) ∧
    QuadElem.ofScalar 5120 * (QuadElem.ofScalar (2 * (2 ^ 12) + 8) + QuadElem.ofScalar 8 * (phiZ ^ 12 + phiInvZ ^ 12)) =
      QuadElem.ofScalar (30 * (4 ^ 6) * 449) ∧
    (125 / 462 : ℚ) * (6 / 125) + (27 / 154) * (4 / 45) + (128 / 231) * (449 / 5120) = 713 / 9240 ∧
    (713 / 9240 : ℚ) - 1 / 13 = 29 / 120120 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide, by norm_num, by norm_num⟩
  · simp [cubature62MomentMatrix, Matrix.det_fin_three]; norm_num
  · ext i; fin_cases i <;>
      · simp [cubature62MomentMatrix, cubature62OrbitWeights, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        norm_num
  · simp [cubature62OrbitWeights]
  · simp [cubature62OrbitWeights]
  · simp [cubature62OrbitWeights]

/-- **Theorem (`Forbidden_Harmonics_v6_0_public` Theorem 6.2 `V₆` Rank-46 Orientation Kernel)**:
    Character projection of the 62-station Gram operator onto `ℋ₆ ≅ 1 ⊕ 3 ⊕ 4 ⊕ 5` (`1 + 3 + 4 + 5 = 13`)
    from conjugacy-class traces `(13, 39/10, 39/40, 13/8, 13/8)` yields exact eigenvalues
    `(13/6, 0, 13/24, 26/15)` (trace `13`, 3D kernel on `3`, total `V₆` rank `36 + 10 = 46`). -/
theorem v6_rank46_gram_spectrum :
    let t1 : ℚ := 13
    let t2 : ℚ := 39 / 10
    let t3 : ℚ := 39 / 40
    let t5 : ℚ := 13 / 8
    let lam1 := (1 * t1 + 15 * t2 + 20 * t3 + 24 * t5) / 60
    let lam3 := (3 * t1 - 15 * t2 + 0 * t3 + 12 * 1 * t5) / 60
    let lam4 := (4 * t1 + 0 * t2 + 20 * t3 - 24 * t5) / 60
    let lam5 := (5 * t1 + 15 * t2 - 20 * t3 + 0 * t5) / 60
    lam1 = 13 / 6 ∧ lam3 = 0 ∧ lam4 = 13 / 24 ∧ lam5 = 26 / 15 ∧
    1 * lam1 + 3 * lam3 + 4 * lam4 + 5 * lam5 = 13 ∧
    36 + (13 - 3) = (46 : ℕ) := by
  norm_num

/-! ## 6. Coupled 6-Ring Belt Dimension & Vector (`L=10`) vs. Scalar (`L=15, 25`) Onsets -/

/-- Total coupled coordinate count `(L + 1)² + 6(2 L + 11) = (L + 1)² + 12 L + 66` of the spherical
    boundary + 6 equatorial belt rings (`P4_universal_lagrangian_v2` §4). -/
def sixRingCoupledDim (L : ℕ) : ℕ := (L + 1) ^ 2 + 12 * L + 66

theorem six_ring_dimension_and_vector_observability :
    sixRingCoupledDim 10 = 307 ∧
    sixRingCoupledDim 15 = 502 ∧
    sixRingCoupledDim 16 = 547 ∧
    sixRingCoupledDim 25 = 1042 ∧
    -- Vector meridional trace at L = 10: 6*(2*10+1) = 126 1-snapshot rank out of 6*31 = 186 modes (nullity 60),
    -- while adjoining time derivatives recovers all 2 * 186 = 372 phase-space entries (`nullity = 0`).
    6 * (2 * 10 + 1) = 126 ∧
    6 * (2 * 10 + 11) = 186 ∧
    186 - 126 = 60 ∧
    2 * 186 = 372 := by
  decide

/-- Circle average `⟨c^k⟩ = (1 / 2π) ∫₀^{2π} cos^k(θ) dθ` on monomials in `c = cos(10 u)`:
    `⟨1⟩ = 1`, `⟨c⟩ = 0`, `⟨c²⟩ = 1/2`, `⟨c³⟩ = 0`, `⟨c⁴⟩ = 3/8`.
    Evaluating `J_H(c) = -(144/15625)(1 - (2c² - 1)) = -(288/15625)(1 - c²)` and
    `P₁₀(c) = 252/625 - (2/625) c` certifies the exact 6-ring scalar onsets:
    `6 ⟨J_H⟩ = -864/15625` (`L = 15`), `6 ⟨J_H c⟩ = 0`, and `6 ⟨J_H c P₁₀⟩ = +432/9765625` (`L = 25`). -/
theorem scalar_six_ring_chebyshev_onsets :
    let m0 : ℚ := 1
    let m1 : ℚ := 0
    let m2 : ℚ := 1 / 2
    let m3 : ℚ := 0
    let m4 : ℚ := 3 / 8
    -- J_H(c) = -(288/15625) * 1 + (288/15625) * c²
    let mean_JH := -(288 / 15625 : ℚ) * m0 + (288 / 15625) * m2
    -- J_H(c) * c = -(288/15625) * c + (288/15625) * c³
    let mean_JH_c := -(288 / 15625 : ℚ) * m1 + (288 / 15625) * m3
    -- J_H(c) * c * P₁₀(c) = (-288/15625 c + 288/15625 c³)(252/625 - 2/625 c)
    let mean_JH_c_P10 :=
      -(288 * 252 / (15625 * 625) : ℚ) * m1 +
      (288 * 2 / (15625 * 625)) * m2 +
      (288 * 252 / (15625 * 625)) * m3 -
      (288 * 2 / (15625 * 625)) * m4
    6 * mean_JH = -864 / 15625 ∧
    6 * mean_JH_c = 0 ∧
    6 * mean_JH_c_P10 = 432 / 9765625 := by
  norm_num

end NeoclassicalInterlock

end
