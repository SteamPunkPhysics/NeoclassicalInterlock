module

/-
  NeoclassicalInterlock/M13_ContinuousStateAndPassageInterlock.lean

  Continuous Topological Proton Ring Passage, Full-`ℕ` Action-Minimization Selection of `c = 4`,
  Shared Unsquared State `(c, α, u_c)` Across Both `1s` Surfaces and Tangential Traction,
  and End-to-End State Continuity (`Interlock.interproof`):

  1. `Medium`: Shared dimensionless state `p = (α, u_c)` solving `alphaFlux L x = L.beta` and
     `deficitProfile L u x = 1` across every `L : GoldenCosseratLagrangian` (`one_state`), feeding
     that exact state into the 3D tangential traction row `(a₀ u_c) W' + W = 0` (`from_flux_to_traction`),
     separating the `1s` action enclosed by `R_Σ = a₀ u_c` (`0.323317234..0.323317236`) from the Bohr
     sphere `a₀` (`interior_action`), and uniquely identifying `δ_g = 2 U` from wave speed or clock rate
     with universal impedance invariance (`load_identification`).
  2. `Traversal`: Full natural-number minimization of `h + K φ^{-2c}` (`K > 0`) over all `c : ℕ`
     satisfying `0 < (-φ⁻²)^c` and `φ^{2c} + φ^{-2c} < 60`, selecting `c = 4` (`settles_iff_four`),
     capacity `φ⁻⁸`, trace `47`, and unique pre-bridge joint state `(4, α, u_c)` (`unique_joint_state`).
  3. `RingPassage`: Continuous topological escape criterion `1728 π² < 3125 R⁴` in the strict
     half-saturation sublevel `s / (1 + s) < 1 / 2` (`escape_iff`), consuming `M08`'s 36-integer
     degree-35 Bernstein certificate (`coreShapeBernstein18`) via Mathlib `bernsteinPolynomial`
     differentiation (`difference_rule`, `derivative_floor`, `angular_minimum`) and geometric series
     tail control (`passage_from_expansion`, `passage_from_series`).
  4. `Interlock`: Arbitrary nonempty seed-list `15/16` participation (`uniform_fraction`,
     `monodromy_to_boundary`), Form-1 physical `boundaryG` transport and certified SI enclosure under
     both CODATA-2018 and CODATA-2022 `m_e` calibrations (`transport_G`, `two_calibrations`),
     end-to-end pre-bridge state continuity (`common_solution`, `interproof`), and named projections
     of `M11.unconditional_lagrangian_interlock` (keeping `M11` field indices stable).
-/

public import NeoclassicalInterlock.M03_PolyhedralBelt
public import NeoclassicalInterlock.M06_AlphaAndConversion
public import NeoclassicalInterlock.M07_HydrogenAndSpectroscopy
public import NeoclassicalInterlock.M08_BoundaryHopfAndGauge
public import NeoclassicalInterlock.M11_GrandInterlock
public import NeoclassicalInterlock.M12_ObserverAndSchurContinuations
public import Mathlib.Tactic.Positivity
public import Mathlib.RingTheory.Polynomial.Bernstein
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace NeoclassicalInterlock

/-! ## 1. Shared Unsquared State `(α, u_c)`, Both `1s` Surfaces & Unique `δ_g = 2 U` Load Identification -/

namespace Medium

noncomputable section

variable (L : GoldenCosseratLagrangian)

def closes (p : ℝ × ℝ) : Prop :=
  p.1 ∈ Set.Ioc 0 (Real.sqrt L.t20) ∧ alphaFlux L p.1 = L.beta ∧
    0 < p.2 ∧ deficitProfile L p.2 p.1 = 1

theorem profile_iff (x u : ℝ) (hu : 0 < u) :
    deficitProfile L u x = 1 ↔ conversionSextic L x u = 0 := by
  unfold deficitProfile conversionSextic
  field_simp
  constructor <;> intro h <;> linarith

theorem closes_iff (x u : ℝ) :
    closes L (x, u) ↔ x = alphaCanonical ∧ 0 < u ∧
      conversionSextic canonicalMedium alphaCanonical u = 0 := by
  have hc : L.c2 = canonicalMedium.c2 := by
    unfold GoldenCosseratLagrangian.c2 GoldenCosseratLagrangian.c2_alg
    rw [L.hp9, canonicalMedium.hp9]
  have hflux : alphaFlux L x = alphaFlux canonicalMedium x := by
    unfold alphaFlux
    rw [L.t1_eq, L.t20_eq, L.p9_eq, hc, canonicalMedium.t1_eq,
      canonicalMedium.t20_eq, canonicalMedium.p9_eq]
  have hD : deficitProfile L u x = deficitProfile canonicalMedium u x := by
    unfold deficitProfile runningT2
    rw [L.t1_eq, L.t20_eq, canonicalMedium.t1_eq, canonicalMedium.t20_eq]
  have hβ : L.beta = canonicalMedium.beta := L.beta_eq.trans canonicalMedium.beta_eq.symm
  have h₂ : L.t20 = canonicalMedium.t20 := L.t20_eq.trans canonicalMedium.t20_eq.symm
  unfold closes
  dsimp only
  rw [h₂, hflux, hβ, hD]
  have ha := alphaCanonical_spec
  constructor
  · rintro ⟨hx, hf, hu, hd⟩
    have he := alpha_closure_exists_unique_and_15digit_bracket.1.unique
      ⟨hx, hf⟩ ⟨ha.1, ha.2.1⟩
    subst x
    exact ⟨rfl, hu, (profile_iff _ _ _ hu).mp hd⟩
  · rintro ⟨rfl, hu, hs⟩
    exact ⟨ha.1, ha.2.1, hu, (profile_iff _ _ _ hu).mpr hs⟩

/-- One unique dimensionless pair `(α, u_c)` closes every `GoldenCosseratLagrangian` instance. -/
theorem one_state : ∃! p : ℝ × ℝ, ∀ A : GoldenCosseratLagrangian, closes A p := by
  obtain ⟨u, ⟨hu, hs⟩, huniq⟩ := conversion_sextic_exists_unique_and_bracket.1
  refine ⟨(alphaCanonical, u), fun A => (closes_iff A _ _).mpr ⟨rfl, hu, hs⟩, ?_⟩
  rintro ⟨x, v⟩ h
  obtain ⟨hx, hv, ht⟩ := (closes_iff canonicalMedium x v).mp (h canonicalMedium)
  exact Prod.ext hx (huniq v ⟨hv, ht⟩)

/-- Feeds the solved state `(x, u)` directly into the Bohr residual `1 - D(1; x) = x²` and into
    the 3D spherical tangential melting-front traction row at `R_Σ = a₀ u`. -/
theorem from_flux_to_traction {x u : ℝ} (hp : closes L (x, u)) (a₀ W dW Θ : ℝ) :
    (ucRatLo : ℝ) < u ∧ u < (ucRatHi : ℝ) ∧ u < 1 ∧
    1 - deficitProfile L 1 x = x ^ 2 ∧
    (sphericalVortexRow (L.μ * (1 - deficitProfile L u x)) L.κ L.g_tan
      (a₀ * u) W dW Θ = 0 ↔ (a₀ * u) * dW + W = 0) := by
  obtain ⟨_, hu, hs⟩ := (closes_iff L x u).mp hp
  obtain ⟨lo, hi, inward⟩ := conversion_sextic_exists_unique_and_bracket.2 u hu hs
  refine ⟨lo, hi, inward, ?_, ?_⟩
  · simp only [deficitProfile, runningT2, one_pow, div_one]
    linarith only [L.unit_budget]
  · have hd : deficitProfile L u x = 1 := hp.2.2.2
    rw [hd, sub_self, mul_zero]
    exact (melting_front_tangential_closure L _ _ _ _ 0 0).1

/-- Normal impedance is invariant for every `δ`; wave speed or clock rate uniquely pins `δ = 2 U`. -/
theorem load_identification (δ U : ℝ) :
    (L.loadedMedium δ).impedance = L.impedance ∧
    ((L.loadedMedium δ).c_T_sq = L.c_T_sq * Real.exp (-4 * U) ↔ δ = 2 * U) ∧
    ((L.loadedMedium δ).ω0_sq = L.ω0_sq * Real.exp (-2 * U) ↔ δ = 2 * U) := by
  obtain ⟨_, hz, hv, _, hw⟩ := L.loadedMedium_transport_laws δ
  refine ⟨hz, ?_, ?_⟩
  · rw [hv, mul_right_inj' (ne_of_gt L.c_T_sq_pos), Real.exp_eq_exp]
    constructor <;> intro h <;> linarith
  · rw [hw, mul_right_inj' (ne_of_gt L.ω0_sq_pos), Real.exp_eq_exp]
    constructor <;> intro h <;> linarith

/-- Separates the `1s` action enclosed by the conversion sphere `u_c` (`0.323317234..0.323317236`)
    from the Bohr sonic sphere `1` (`1 - 5 e⁻²`), certifying the thin sub-sonic shell increment. -/
theorem interior_action {x u : ℝ} (h : closes L (x, u)) :
    0.323317234 < action1sCDF u ∧ action1sCDF u < 0.323317236 ∧
    0.000006347 < action1sCDF 1 - action1sCDF u ∧
    action1sCDF 1 - action1sCDF u < 0.000006351 := by
  obtain ⟨_, hu', hs⟩ := (closes_iff L x u).mp h
  obtain ⟨hl, hh, _hu⟩ := conversion_sextic_exists_unique_and_bracket.2 u hu' hs
  norm_num [ucRatLo] at hl
  norm_num [ucRatHi] at hh
  have ht0 : 0 < 2 - 2 * u := by linarith
  have ht1 : 2 - 2 * u < 1 := by linarith
  have e₀ := Real.exp_neg_one_gt_d9
  have e₁ := Real.exp_neg_one_lt_d9
  have h₀ : 0.1353352832 < Real.exp (-2) := by
    rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.exp_add]
    nlinarith
  have h₁ : Real.exp (-2) < 0.1353352833 := by
    rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.exp_add]
    nlinarith
  have hi : Real.exp (2 - 2 * u) < 1.00002345490 := by
    apply lt_of_le_of_lt (Real.exp_bound_div_one_sub_of_interval ht0.le ht1)
    rw [div_lt_iff₀ (by linarith : 0 < 1 - (2 - 2 * u))]
    linarith
  have lo : 1.00002345434 < Real.exp (2 - 2 * u) :=
    lt_of_lt_of_le (by linarith) (Real.add_one_le_exp _)
  have he : Real.exp (-2 * u) = Real.exp (-2) * Real.exp (2 - 2 * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hlp : 4.9999296372 < 1 + 2 * u + 2 * u ^ 2 := by nlinarith
  have hhp : 1 + 2 * u + 2 * u ^ 2 < 4.9999296373 := by nlinarith
  have Hlo := mul_lt_mul'' (mul_lt_mul'' h₀ lo (by norm_num) (by norm_num)) hlp
    (by norm_num) (by norm_num)
  have Hhi := mul_lt_mul'' (mul_lt_mul'' h₁ hi (Real.exp_pos _).le (Real.exp_pos _).le) hhp
    (by positivity) (by linarith)
  have h1 := hydrogen_1s_interior_action_and_bounds.2.2.1
  rw [h1]
  unfold action1sCDF
  rw [he]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [h₀, h₁, Hlo, Hhi]

end
end Medium

/-! ## 2. Full-`ℕ` Action-Minimization Selection of `c = 4` & Pre-Bridge Joint State `(4, α, u_c)` -/

namespace Traversal

noncomputable section

def beltTrace (c : ℕ) : ℝ := φ ^ (2 * c) + φ⁻¹ ^ (2 * c)

def fits (c : ℕ) : Prop := 0 < (-(φ⁻¹ ^ 2)) ^ c ∧ beltTrace c < 60

def cost (h K : ℝ) (c : ℕ) : ℝ := h + K * φ⁻¹ ^ (2 * c)

def settles (h K : ℝ) (c : ℕ) : Prop :=
  fits c ∧ ∀ j, fits j → cost h K c ≤ cost h K j

theorem four_fits : fits 4 := by
  have pos := (synchronized_even_capacity_and_action_descent 4 0 1 (by norm_num)).1
  refine ⟨pos.mpr (by decide), ?_⟩
  have he : beltTrace 4 = 47 := belt_identity_real
  rw [he]
  norm_num

theorem fit_bound {c : ℕ} (hc : fits c) : c ≤ 4 := by
  by_contra! h
  have lo : (8 / 5 : ℝ) < φ := by
    have h₁ := φ_gt_one
    nlinarith [φ_sq]
  have hp : (60 : ℝ) < φ ^ 10 :=
    lt_trans (b := (8 / 5 : ℝ) ^ 10) (by norm_num)
      (pow_lt_pow_left₀ lo (by norm_num) (by decide))
  have hi := pow_le_pow_right₀ φ_gt_one.le (show 10 ≤ 2 * c by omega)
  have hx := hc.2
  unfold beltTrace at hx
  linarith [pow_pos (inv_pos.mpr φ_pos) (2 * c)]

/-- Over all `c : ℕ`, minimizing `h + K φ^{-2c}` (`K > 0`) subject to positive capacity and
    two-branch trace `< 60` uniquely selects `c = 4`. -/
theorem settles_iff_four (h K : ℝ) (hK : 0 < K) (c : ℕ) :
    settles h K c ↔ c = 4 := by
  have below : ∀ j, fits j → j ≠ 4 → cost h K 4 < cost h K j := by
    intro j hj hne
    have hev := (synchronized_even_capacity_and_action_descent j h K hK).1.mp hj.1
    obtain ⟨i, hi⟩ := hev
    have hb := fit_bound hj
    have h₂ : cost h K 4 < cost h K 2 :=
      sub_neg.mp (synchronized_even_capacity_and_action_descent 2 h K hK).2.2
    rcases (show j = 0 ∨ j = 2 by omega) with rfl | rfl
    · exact h₂.trans (sub_neg.mp (synchronized_even_capacity_and_action_descent 0 h K hK).2.2)
    · exact h₂
  constructor
  · rintro ⟨hc, hmin⟩
    by_contra ne
    exact (below c hc ne).not_ge (hmin 4 four_fits)
  · rintro rfl
    refine ⟨four_fits, fun j hj => ?_⟩
    by_cases hj4 : j = 4
    · exact hj4 ▸ le_rfl
    · exact (below j hj hj4).le

theorem charge_and_level (L : GoldenCosseratLagrangian) {h K : ℝ} (hK : 0 < K)
    {c : ℕ} (hc : settles h K c) :
    (-(φ⁻¹ ^ 2)) ^ c = L.beta ∧ beltTrace c = 47 := by
  rw [(settles_iff_four h K hK c).mp hc, L.beta_eq]
  exact ⟨by ring, belt_identity_real⟩

def coupled (h K : ℝ) (v : ℕ × ℝ × ℝ) : Prop :=
  settles h K v.1 ∧ ∀ L : GoldenCosseratLagrangian,
    v.2.1 ∈ Set.Ioc 0 (Real.sqrt L.t20) ∧
    alphaFlux L v.2.1 = (-(φ⁻¹ ^ 2)) ^ v.1 ∧
    0 < v.2.2 ∧ deficitProfile L v.2.2 v.2.1 = 1

theorem coupled_iff {h K : ℝ} (hK : 0 < K) (c : ℕ) (p : ℝ × ℝ) :
    coupled h K (c, p) ↔ c = 4 ∧ ∀ L, Medium.closes L p := by
  constructor
  · rintro ⟨hs, hp⟩
    refine ⟨(settles_iff_four h K hK c).mp hs, fun L => ?_⟩
    have hr := hp L
    rw [(charge_and_level L hK hs).1] at hr
    exact hr
  · rintro ⟨rfl, hp⟩
    have hs := (settles_iff_four h K hK 4).mpr rfl
    refine ⟨hs, fun L => ?_⟩
    have hr := hp L
    unfold Medium.closes at hr
    rw [← (charge_and_level L hK hs).1] at hr
    exact hr

theorem unique_joint_state (h K : ℝ) (hK : 0 < K) :
    ∃! v, coupled h K v := by
  obtain ⟨p, hp, hu⟩ := Medium.one_state
  refine ⟨(4, p), (coupled_iff hK 4 p).mpr ⟨rfl, hp⟩, ?_⟩
  rintro ⟨c, z⟩ hz
  obtain ⟨rfl, hz'⟩ := (coupled_iff hK c z).mp hz
  exact Prod.ext rfl (hu z hz')

end
end Traversal

/-! ## 3. Continuous Topological Proton Ring Escape From the Degree-35 Bernstein Certificate -/

namespace RingPassage

section AxialAndEscape
open Set Filter
noncomputable section

def axis (R z : ℝ) : ℝ := 27 * Real.pi ^ 2 * R ^ 4 * z ^ 2 / (4 * (R ^ 2 + z ^ 2) ^ 5)
def peak (R : ℝ) : ℝ := 1728 * Real.pi ^ 2 / (3125 * R ^ 4)
def saturation (s : ℝ) : ℝ := s / (1 + s)

theorem factor (R z : ℝ) :
    6912 * (R ^ 2 + z ^ 2) ^ 5 - 84375 * R ^ 8 * z ^ 2 =
      27 * (4 * z ^ 2 - R ^ 2) ^ 2 *
       (16 * z ^ 6 + 88 * R ^ 2 * z ^ 4 + 203 * R ^ 4 * z ^ 2 + 256 * R ^ 6) ∧
    0 ≤ 6912 * (R ^ 2 + z ^ 2) ^ 5 - 84375 * R ^ 8 * z ^ 2 := by
  constructor
  · ring
  · have h : 6912 * (R ^ 2 + z ^ 2) ^ 5 - 84375 * R ^ 8 * z ^ 2 =
        27 * (4 * z ^ 2 - R ^ 2) ^ 2 *
         (16 * z ^ 6 + 88 * R ^ 2 * z ^ 4 + 203 * R ^ 4 * z ^ 2 + 256 * R ^ 6) := by ring
    rw [h]
    positivity

theorem axis_peak {R : ℝ} (hR : 0 < R) (z : ℝ) :
    axis R z ≤ peak R ∧ (axis R z = peak R ↔ z = R / 2 ∨ z = -R / 2) := by
  let Q := 16 * z ^ 6 + 88 * R ^ 2 * z ^ 4 + 203 * R ^ 4 * z ^ 2 + 256 * R ^ 6
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  let D := 4 * (R ^ 2 + z ^ 2) ^ 5 * (3125 * R ^ 4)
  have hD : 0 < D := by dsimp only [D]; positivity
  have gap : peak R - axis R z =
      Real.pi ^ 2 * (27 * (4 * z ^ 2 - R ^ 2) ^ 2 * Q) / D := by
    dsimp only [Q, D, peak, axis]
    rw [← (factor R z).1]
    field_simp
    ring
  have he : (4 * z ^ 2 - R ^ 2 = 0) ↔ (z = R / 2 ∨ z = -R / 2) := by
    rw [show 4 * z ^ 2 - R ^ 2 = (2 * z - R) * (2 * z + R) by ring, mul_eq_zero]
    constructor <;> rintro (h | h)
    · left; linarith
    · right; linarith
    · left; linarith
    · right; linarith
  constructor
  · apply sub_nonneg.mp
    rw [gap]
    positivity
  · rw [eq_comm, ← sub_eq_zero, gap, ← he]
    simp [hD.ne', Real.pi_ne_zero, hQ.ne']

theorem half_iff {s : ℝ} (hs : 0 ≤ s) : saturation s < 1 / 2 ↔ s < 1 := by
  rw [saturation, div_lt_div_iff₀ (by positivity) (by norm_num)]
  constructor <;> intro h <;> linarith

/-- Topological necessity and sufficiency: a continuous path from the origin to infinity inside the
    strict half-saturation sublevel `s / (1 + s) < 1 / 2` exists iff `1728 π² < 3125 R⁴`. -/
theorem escape_iff {X : Type*} [TopologicalSpace X] {R : ℝ} (hR : 0 < R)
    (radius strain : X → ℝ) (hc : Continuous radius) (hs : ∀ x, 0 ≤ strain x)
    (ray : ℝ → X) (hray : Continuous ray)
    (haxis : ∀ t ≥ 0, radius (ray t) = t ∧ strain (ray t) = axis R t)
    (hsphere : ∀ x, radius x = R / 2 → axis R (R / 2) ≤ strain x) :
    (∃ γ : ℝ → X, ContinuousOn γ (Ici 0) ∧ γ 0 = ray 0 ∧
      Tendsto (radius ∘ γ) atTop atTop ∧ (∀ t ≥ 0, saturation (strain (γ t)) < 1 / 2)) ↔
    1728 * Real.pi ^ 2 < 3125 * R ^ 4 := by
  have hcriterion : peak R < 1 ↔ 1728 * Real.pi ^ 2 < 3125 * R ^ 4 := by
    rw [peak, div_lt_iff₀ (by positivity), one_mul]
  rw [← hcriterion]
  constructor
  · rintro ⟨γ, hγ, h0, ht, hu⟩
    obtain ⟨T, hT, hT'⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      (ht.eventually (eventually_ge_atTop (R / 2)))).exists
    have hstart : (radius ∘ γ) 0 = 0 := by rw [Function.comp_apply, h0, (haxis 0 le_rfl).1]
    obtain ⟨t, hmem, he⟩ := intermediate_value_Icc hT
      ((hc.comp_continuousOn hγ).mono (Icc_subset_Ici_self)) (show R / 2 ∈
        Icc ((radius ∘ γ) 0) ((radius ∘ γ) T) from ⟨by rw [hstart]; positivity, hT'⟩)
    have hbound := hsphere (γ t) he
    rw [((axis_peak hR (R / 2)).2.mpr (Or.inl rfl))] at hbound
    exact hbound.trans_lt ((half_iff (hs _)).mp (hu t hmem.1))
  · intro hp
    refine ⟨ray, hray.continuousOn, rfl, ?_, ?_⟩
    · exact tendsto_id.congr' ((eventually_ge_atTop (0 : ℝ)).mono
        fun t ht => (haxis t ht).1.symm)
    · intro t ht
      rw [half_iff (hs _), (haxis t ht).2]
      exact (axis_peak hR t).1.trans_lt hp

/-- Necessary and sufficient topological escape threshold `1728 π² < 3125 R⁴` for half-saturation,
    stated directly with the explicit axial strain formula (avoiding auxiliary real constant defs). -/
theorem vortex_ring_half_saturation_escape_iff {X : Type*} [TopologicalSpace X] {R : ℝ} (hR : 0 < R)
    (radius strain : X → ℝ) (hc : Continuous radius) (hs : ∀ x, 0 ≤ strain x)
    (ray : ℝ → X) (hray : Continuous ray)
    (haxis : ∀ t ≥ 0, radius (ray t) = t ∧
      strain (ray t) = 27 * Real.pi ^ 2 * R ^ 4 * t ^ 2 / (4 * (R ^ 2 + t ^ 2) ^ 5))
    (hsphere : ∀ x, radius x = R / 2 →
      27 * Real.pi ^ 2 * R ^ 4 * (R / 2) ^ 2 / (4 * (R ^ 2 + (R / 2) ^ 2) ^ 5) ≤ strain x) :
    (∃ γ : ℝ → X, ContinuousOn γ (Ici 0) ∧ γ 0 = ray 0 ∧
      Tendsto (radius ∘ γ) atTop atTop ∧ (∀ t ≥ 0, saturation (strain (γ t)) < 1 / 2)) ↔
    1728 * Real.pi ^ 2 < 3125 * R ^ 4 :=
  escape_iff hR radius strain hc hs ray hray haxis hsphere

end
end AxialAndEscape

section BernsteinAndSeries
open Polynomial Set Filter
noncomputable section

def interpolant (n : ℕ) (c : ℕ → ℝ) : ℝ[X] :=
  ∑ i ∈ Finset.range (n + 1), C (c i) * bernsteinPolynomial ℝ n i

theorem difference_rule (n : ℕ) (c : ℕ → ℝ) :
    derivative (interpolant (n + 1) c) =
      interpolant n (fun i => ((n + 1 : ℕ) : ℝ) * (c (i + 1) - c i)) := by
  let g := fun i => C (c i) * ((n + 1 : ℕ) : ℝ[X]) * bernsteinPolynomial ℝ n i
  let h := fun i => C (c (i + 1)) * ((n + 1 : ℕ) : ℝ[X]) * bernsteinPolynomial ℝ n i
  have last : g (n + 1) = 0 := by
    simp [g, bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_succ_self n)]
  have shift : (∑ i ∈ Finset.range (n + 1), g (i + 1)) + g 0 =
      ∑ i ∈ Finset.range (n + 1), g i := by
    rw [← Finset.sum_range_succ', Finset.sum_range_succ g (n + 1), last, add_zero]
  have lhs : derivative (interpolant (n + 1) c) =
      (∑ i ∈ Finset.range (n + 1), (h i - g (i + 1))) - g 0 := by
    rw [interpolant, Finset.sum_range_succ', map_add, map_sum, sub_eq_add_neg]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      simp only [derivative_mul, derivative_C, zero_mul, zero_add, bernsteinPolynomial.derivative_succ,
        Nat.add_sub_cancel, h, g]
      ring
    · simp only [derivative_mul, derivative_C, zero_mul, zero_add, bernsteinPolynomial.derivative_zero,
        Nat.add_sub_cancel, g]
      ring
  have rhs : interpolant n (fun i => ((n + 1 : ℕ) : ℝ) * (c (i + 1) - c i)) =
      ∑ i ∈ Finset.range (n + 1), (h i - g i) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_mul, map_sub, map_natCast, h, g]
    ring
  rw [lhs, rhs, Finset.sum_sub_distrib, Finset.sum_sub_distrib, sub_sub, shift]

private theorem eval_sum_range (m : ℕ) (f : ℕ → ℝ[X]) (t : ℝ) :
    (∑ i ∈ Finset.range m, f i).eval t = ∑ i ∈ Finset.range m, (f i).eval t := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, eval_add, ih, Finset.sum_range_succ]

theorem above_floor {n : ℕ} {c : ℕ → ℝ} {r t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : ∀ i < n + 1, r ≤ c i) : r ≤ (interpolant n c).eval t := by
  have one : (∑ i ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n i).eval t) = 1 := by
    simpa only [eval_sum_range, eval_one] using
      congrArg (Polynomial.eval t) (bernsteinPolynomial.sum ℝ n)
  calc
    r = ∑ i ∈ Finset.range (n + 1), r * (bernsteinPolynomial ℝ n i).eval t := by
      rw [← Finset.mul_sum, one, mul_one]
    _ ≤ _ := by
      rw [interpolant, eval_sum_range]
      apply Finset.sum_le_sum
      intro i hi
      rw [eval_mul, eval_C]
      apply mul_le_mul_of_nonneg_right (h i (Finset.mem_range.mp hi))
      have ht0 := ht.1
      have ht1 := sub_nonneg.mpr ht.2
      simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_X, eval_sub, eval_one]
      positivity

def denominator : ℤ := (2 : ℤ) ^ 216 * 4011209802600
def coeff (i : ℕ) : ℝ :=
  ((coreShapeBernstein18.2.getD i 0 : ℤ) : ℝ) / (denominator : ℝ)
def partialNorm : ℝ[X] := interpolant 35 coeff
def tailBound : ℝ := 3 * 64 * (37 : ℝ) ^ 2 * 39 * 38 / (2 : ℝ) ^ 37

theorem coefficient_bound (i : ℕ) (hi : i < 35) :
    (22118 / 100000 : ℝ) ≤ 35 * (coeff (i + 1) - coeff i) := by
  let b := coreShapeBernstein18.2
  have hall : ((List.range 35).all fun i =>
      decide (35 * (b.getD (i + 1) 0 - b.getD i 0) * 100000 > 22118 * denominator)) = true :=
    proton_ring_passage_and_bernstein_certificate.2.2.2.2.1
  have h := of_decide_eq_true ((List.all_eq_true.mp hall) i (List.mem_range.mpr hi))
  have hd : 0 < (denominator : ℝ) := by norm_num [denominator]
  have hs : (22118 : ℝ) * denominator <
      35 * ((b.getD (i + 1) 0 : ℝ) - (b.getD i 0 : ℝ)) * 100000 := by
    exact_mod_cast h
  rw [coeff, coeff, ← sub_div, ← mul_div_assoc, div_le_div_iff₀ (by norm_num) hd]
  exact hs.le

theorem derivative_floor {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (22118 / 100000 : ℝ) ≤ partialNorm.derivative.eval t := by
  unfold partialNorm
  rw [difference_rule 34 coeff]
  apply above_floor ht
  intro i hi
  simpa using coefficient_bound i hi

theorem angular_minimum (e : ℝ → ℝ) (hc : ContinuousOn e (Icc 0 1))
    (he : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ e t ∧ |deriv e t| ≤ tailBound) :
    StrictMonoOn (fun t => partialNorm.eval t + e t) (Icc 0 1) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc (0 : ℝ) 1)
    (f' := fun t => partialNorm.derivative.eval t + deriv e t)
  · exact (show Continuous fun t => partialNorm.eval t from
      continuous_iff_continuousAt.mpr fun t => (partialNorm.hasDerivAt t).continuousAt).continuousOn.add hc
  · intro t ht
    rw [interior_Icc] at ht
    exact ((partialNorm.hasDerivAt t).add (he t ht).1.hasDerivAt).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have h := derivative_floor (Ioo_subset_Icc_self ht)
    have hb : tailBound < 22118 / 100000 := by norm_num [tailBound]
    have hl := (abs_le.mp (he t ht).2).1
    linarith only [hl, h, hb]

theorem passage_from_expansion {X : Type*} [TopologicalSpace X] {R : ℝ} (hR : 0 < R)
    (radius strain : X → ℝ) (hc : Continuous radius) (hs : ∀ x, 0 ≤ strain x)
    (ray : ℝ → X) (hray : Continuous ray)
    (haxis : ∀ t ≥ 0, radius (ray t) = t ∧ strain (ray t) = axis R t)
    (e : ℝ → ℝ) (hcont : ContinuousOn e (Icc 0 1))
    (he : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ e t ∧ |deriv e t| ≤ tailBound)
    (hpole : axis R (R / 2) = 2 * Real.pi ^ 2 / R ^ 4 * (partialNorm.eval 0 + e 0))
    (hexpand : ∀ x, radius x = R / 2 → ∃ t ∈ Icc (0 : ℝ) 1,
      strain x = 2 * Real.pi ^ 2 / R ^ 4 * (partialNorm.eval t + e t)) :
    (∃ γ : ℝ → X, ContinuousOn γ (Ici 0) ∧ γ 0 = ray 0 ∧
      Tendsto (radius ∘ γ) atTop atTop ∧ (∀ t ≥ 0, saturation (strain (γ t)) < 1 / 2)) ↔
    1728 * Real.pi ^ 2 < 3125 * R ^ 4 := by
  apply escape_iff hR radius strain hc hs ray hray haxis
  intro x hx
  obtain ⟨t, ht, hval⟩ := hexpand x hx
  rw [hpole, hval]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (angular_minimum e hcont he).monotoneOn (left_mem_Icc.mpr zero_le_one) ht ht.1

def envelope (n : ℕ) : ℝ :=
  64 * ((n : ℝ) + 37) ^ 2 * (n + 39) * (n + 38) / (2 : ℝ) ^ (n + 37)

theorem ratio (n : ℕ) : envelope (n + 1) ≤ (2 / 3) * envelope n := by
  unfold envelope
  rw [show n + 1 + 37 = n + 37 + 1 by omega, pow_succ]
  push_cast
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem envelope_le (n : ℕ) : envelope n ≤ envelope 0 * (2 / 3) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ 2 / 3 * envelope n := ratio n
      _ ≤ 2 / 3 * (envelope 0 * (2 / 3) ^ n) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by ring

theorem total : HasSum (fun n : ℕ => envelope 0 * (2 / 3) ^ n) tailBound := by
  have hs := (hasSum_geometric_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (envelope 0)
  convert hs using 1
  norm_num [envelope, tailBound]

def expansion (e : ℝ → ℝ) (p : ℕ → ℝ[X]) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) 1, HasSum (fun j => (p j).eval t) (e t)) ∧
  ∀ j, ∀ t ∈ Ioo (0 : ℝ) 1, |(p j).derivative.eval t| ≤ envelope j

theorem poly_slope (p : ℝ[X]) {x y : ℝ} (h : x < y) :
    ∃ t ∈ Ioo x y, p.derivative.eval t = (p.eval y - p.eval x) / (y - x) :=
  exists_hasDerivAt_eq_slope (fun u => p.eval u) (fun u => p.derivative.eval u)
    h (continuous_iff_continuousAt.mpr fun u => (p.hasDerivAt u).continuousAt).continuousOn
    (fun t _ => p.hasDerivAt t)

theorem angular_slope {e : ℝ → ℝ} {p : ℕ → ℝ[X]} (he : expansion e p)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (h : x < y) :
    (1 / 10 : ℝ) * (y - x) <
      (partialNorm.eval y + e y) - (partialNorm.eval x + e x) := by
  have hsub : Ioo x y ⊆ Ioo (0 : ℝ) 1 :=
    fun _ ht => ⟨hx.1.trans_lt ht.1, ht.2.trans_le hy.2⟩
  have hb : e x - e y ≤ tailBound * (y - x) := by
    refine hasSum_le ?_ ((he.1 x hx).sub (he.1 y hy)) (total.mul_right _)
    intro j
    obtain ⟨t, ht, ht'⟩ := poly_slope (p j) h
    have hlo := (abs_le.mp (he.2 j t (hsub ht))).1
    rw [ht', le_div_iff₀ (sub_pos.mpr h)] at hlo
    change (p j).eval x - (p j).eval y ≤ _
    have hcomp := mul_le_mul_of_nonneg_right (envelope_le j) (sub_pos.mpr h).le
    linarith only [hlo, hcomp]
  obtain ⟨t, ht, ht'⟩ := poly_slope partialNorm h
  have hf := derivative_floor (Ioo_subset_Icc_self (hsub ht))
  rw [ht', le_div_iff₀ (sub_pos.mpr h)] at hf
  have htiny : 1 / 10 + tailBound < 22118 / 100000 := by norm_num [tailBound]
  linarith only [hb, hf, mul_lt_mul_of_pos_right htiny (sub_pos.mpr h)]

theorem monotone_expansion {e : ℝ → ℝ} {p : ℕ → ℝ[X]} (he : expansion e p) :
    StrictMonoOn (fun t => partialNorm.eval t + e t) (Icc 0 1) := by
  intro x hx y hy h
  exact sub_pos.mp (lt_trans (mul_pos (by norm_num) (sub_pos.mpr h)) (angular_slope he hx hy h))

/-- Connects `M08`'s 36-integer degree-35 Bernstein certificate and per-order geometric series
    bounds directly to continuous topological escape on `X`. -/
theorem passage_from_series {X : Type*} [TopologicalSpace X] {R : ℝ} (hR : 0 < R)
    (radius strain : X → ℝ) (hc : Continuous radius) (hs : ∀ x, 0 ≤ strain x)
    (ray : ℝ → X) (hray : Continuous ray)
    (haxis : ∀ t ≥ 0, radius (ray t) = t ∧ strain (ray t) = axis R t)
    {e : ℝ → ℝ} {p : ℕ → ℝ[X]} (he : expansion e p)
    (hpole : axis R (R / 2) = 2 * Real.pi ^ 2 / R ^ 4 * (partialNorm.eval 0 + e 0))
    (hexpand : ∀ x, radius x = R / 2 → ∃ t ∈ Icc (0 : ℝ) 1,
      strain x = 2 * Real.pi ^ 2 / R ^ 4 * (partialNorm.eval t + e t)) :
    (∃ γ : ℝ → X, ContinuousOn γ (Ici 0) ∧ γ 0 = ray 0 ∧
      Tendsto (radius ∘ γ) atTop atTop ∧ (∀ t ≥ 0, saturation (strain (γ t)) < 1 / 2)) ↔
    1728 * Real.pi ^ 2 < 3125 * R ^ 4 := by
  apply escape_iff hR radius strain hc hs ray hray haxis
  intro x hx
  obtain ⟨t, ht, hval⟩ := hexpand x hx
  rw [hpole, hval]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (monotone_expansion he).monotoneOn (left_mem_Icc.mpr zero_le_one) ht ht.1

end
end BernsteinAndSeries
end RingPassage

/-! ## 4. End-to-End State Continuity (`Interlock.interproof`) & Named Capstone Projections -/

namespace Interlock

noncomputable section

abbrev Bridges := ContinuumSectorBridges canonicalMedium

def planck : ℝ := (662607015 / 100000000 : ℝ) / 10 ^ 34
def light : ℝ := 299792458
def mass22 : ℝ := (91093837139 / 10000000000 : ℝ) / 10 ^ 31
def mass18 : ℝ := (91093837015 / 10000000000 : ℝ) / 10 ^ 31

/-- Form-1 physical boundary expression for Newton's `G` evaluated directly on `B : Bridges`. -/
def boundaryG (B : Bridges) (me : ℝ) : ℝ :=
  let hbar := planck / (2 * Real.pi)
  let α := B.C_coul
  let C := (2 * Real.pi * φ / Real.sqrt 5) * Real.sqrt (B.lam_S ^ B.N_lev)
  let Rm := C * α ^ 2
  let a0 := hbar / (me * light * α)
  let cell := hbar / (φ * Rm * me * light)
  let K0 := me * light ^ 2 / (Real.pi ^ 2 * α ^ 2 * a0 ^ 3)
  let χ := canonicalMedium.beta * (φ / Real.sqrt (1 - α ^ 2) - 1)
  let envelope := cell * α ^ 3 * φ ^ B.N_rt * Real.exp (B.f_rev * χ * Real.log φ)
  B.eta_src * χ * light ^ 4 / (8 * Real.pi * K0 * envelope ^ 2)

/-- Form-3 closed-tower expression for Newton's `G` at `alphaCanonical` and return fraction `fraction`. -/
def towerG (me fraction : ℝ) : ℝ :=
  let α := alphaCanonical
  let χ := canonicalMedium.beta * (φ / Real.sqrt (1 - α ^ 2) - 1)
  let F := Real.exp (fraction * χ * Real.log φ)
  let hbar := planck / (2 * Real.pi)
  (hbar * light / me ^ 2) * (Real.pi ^ 3 * χ * (ZPhi.toReal lam3Z) ^ 47) /
    (10 * α ^ 3 * φ ^ 304 * F ^ 2)

theorem transport_G (B : Bridges) (me : ℝ) (hm : 0 < me) : boundaryG B me = towerG me (15 / 16) := by
  obtain ⟨_, _, h12, h23, _, _⟩ := full_metrology_from_electron_mass B planck light me
    (by norm_num [planck]) (by norm_num [light]) hm
  apply (h12.trans h23).trans
  rw [B.coulomb_alpha_coupling, B.return_map_154_15_16_continuum.2]
  rfl

open ReturnMonodromy

def participation (packet : List PhaseQuad) (quiet : PhaseQuad) : ℝ :=
  1 - (packet.count quiet : ℝ) / packet.length

theorem uniform_fraction (f : PhaseQuad → List PhaseQuad) (hlen : ∀ x, (f x).length = 16)
    (hcnt : ∀ x y, (f x).count y = 1) (xs : List PhaseQuad) (hne : xs ≠ []) (q : PhaseQuad) :
    participation (xs.flatMap f) q = 15 / 16 := by
  obtain ⟨h1, h2⟩ := flatMap_uniform_16 f hlen hcnt xs q
  have h : (xs.length : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (List.length_pos_iff.mpr hne))
  rw [participation, h1, h2]
  push_cast
  field_simp
  ring

theorem monodromy_to_boundary (B : Bridges) (xs : List PhaseQuad) (hne : xs ≠ []) (q : PhaseQuad)
    (me : ℝ) (hm : 0 < me) :
    let a := participation (xs.flatMap temporalPhaseOrbit) q
    let b := participation (xs.flatMap spatialPhaseOrbit) q
    a = B.f_rev ∧ b = B.f_rev ∧
    boundaryG B me = towerG me a ∧ boundaryG B me = towerG me b := by
  have hc := uniform_fraction temporalPhaseOrbit temporalPhaseOrbit_len temporalPhaseOrbit_covers_16_once xs hne q
  have hs := uniform_fraction spatialPhaseOrbit spatialPhaseOrbit_len spatialPhaseOrbit_covers_16_once xs hne q
  dsimp only
  rw [hc, hs]
  have hf := B.return_map_154_15_16_continuum.2.symm
  exact ⟨hf, hf, transport_G B me hm, transport_G B me hm⟩

def enclosed (z : ℝ) : Prop :=
  (66743228 / 10 ^ 18 : ℝ) < z ∧ z < (66743229 / 10 ^ 18 : ℝ)

theorem two_calibrations (B : Bridges) :
    enclosed (boundaryG B mass22) ∧ enclosed (boundaryG B mass18) := by
  rw [transport_G B mass22 (by norm_num [mass22]), transport_G B mass18 (by norm_num [mass18])]
  obtain ⟨_, _, lo22, hi22, lo18, hi18⟩ := newton_G_certified_rational_enclosure
  exact ⟨⟨lo22, hi22⟩, lo18, hi18⟩

def readings (p : ℝ × ℝ) (B : Bridges) : Prop :=
  B.C_coul = p.1 ∧
  alphaFlux canonicalMedium p.1 = (-(φ⁻¹ ^ 2)) ^ B.c_passes ∧
  B.lam_S = ZPhi.toReal (ledgerFromRules canonicalRules) ∧
  B.N_rt = B.N_lev + 60 + B.N_lev ∧
  (0.323317234 < action1sCDF p.2 ∧ action1sCDF p.2 < 0.323317236) ∧
  (∀ L : GoldenCosseratLagrangian, ∀ a₀ W dW Θ : ℝ,
    sphericalVortexRow (L.μ * (1 - deficitProfile L p.2 B.C_coul)) L.κ L.g_tan
      (a₀ * p.2) W dW Θ = 0 ↔ (a₀ * p.2) * dW + W = 0) ∧
  enclosed (boundaryG B mass22) ∧ enclosed (boundaryG B mass18) ∧
  (∀ L : GoldenCosseratLagrangian, ∀ U : ℝ,
    let D := L.loadedMedium (B.delta_g_map U)
    D.impedance = L.impedance ∧
    D.c_T_sq = L.c_T_sq * Real.exp (-4 * U) ∧
    D.ω0_sq = L.ω0_sq * Real.exp (-2 * U))

theorem common_solution :
    Nonempty Bridges ∧ ∃! p : ℝ × ℝ,
      (∀ L : GoldenCosseratLagrangian, Medium.closes L p) ∧ ∀ B : Bridges, readings p B := by
  obtain ⟨⟨x, u⟩, hp, huniq⟩ := Medium.one_state
  refine ⟨sector_bridges_nonempty, (x, u), ⟨hp, ?_⟩, fun q hq => huniq q hq.1⟩
  intro B
  have he := (Medium.closes_iff canonicalMedium x u).mp (hp canonicalMedium)
  have hx : B.C_coul = x := B.coulomb_alpha_coupling.trans he.1.symm
  obtain ⟨a, b⟩ := two_calibrations B
  have hp₀ := hp canonicalMedium
  have htower := seven_rule_walk_ledger_generates_lam3_and_is_rigid.1
  obtain ⟨l, r, _, _⟩ := Medium.interior_action canonicalMedium hp₀
  refine ⟨hx, hp₀.2.1.trans B.traversal_rule_c4.2.symm, ?_, ?_, ⟨l, r⟩, ?_, a, b, ?_⟩
  · rw [htower, B.capture_rule_lambda]
  · rw [B.level_count_47_bridge, B.return_map_154_15_16_continuum.1]
  · intro L a₀ W dW Θ
    rw [hx]
    exact (Medium.from_flux_to_traction L (hp L) a₀ W dW Θ).2.2.2.2
  · intro L U
    obtain ⟨hz, hv, hω⟩ := Medium.load_identification L (B.delta_g_map U) U
    have h := B.stored_load_vortex_winding.1 U
    exact ⟨hz, hv.mpr h, hω.mpr h⟩

def agrees (v : ℕ × ℝ × ℝ) (B : Bridges) : Prop :=
  v.1 = B.c_passes ∧ Traversal.beltTrace v.1 = B.N_lev ∧
  readings v.2 B ∧
  ∀ (xs : List PhaseQuad), xs ≠ [] → ∀ (q : PhaseQuad) (me : ℝ), 0 < me →
    let a := participation (xs.flatMap temporalPhaseOrbit) q
    let b := participation (xs.flatMap spatialPhaseOrbit) q
    a = B.f_rev ∧ b = B.f_rev ∧
    boundaryG B me = towerG me a ∧ boundaryG B me = towerG me b

/-- **Joint State-Continuity & Sector-Bridge Agreement (`Interlock.interproof`)**:
    For `K > 0`, proves `Nonempty Bridges` (`ContinuumSectorBridges canonicalMedium`), proves
    existence and uniqueness of the settled model triple `v = (4, α, u_c) : ℕ × ℝ × ℝ` satisfying
    `Traversal.coupled h K v`, and proves `∀ B : Bridges, agrees v B` (including
    `canonicalSectorBridges`), connecting `v` to all nine model relations in `readings v.2 B`,
    certified rational enclosures of `boundaryG B mass22` and `boundaryG B mass18`, and
    `boundaryG B me = towerG me (15/16)` across every nonempty four-phase monodromy list `xs`. -/
theorem interproof (h K : ℝ) (hK : 0 < K) :
    Nonempty Bridges ∧ ∃! v, Traversal.coupled h K v ∧ ∀ B, agrees v B := by
  obtain ⟨hb, p, ⟨hp₀, hp⟩, _⟩ := common_solution
  obtain ⟨⟨c, z⟩, hv, huv⟩ := Traversal.unique_joint_state h K hK
  refine ⟨hb, (c, z), ⟨hv, ?_⟩, fun w hw => huv w hw.1⟩
  obtain ⟨hc, hz⟩ := (Traversal.coupled_iff hK c z).mp hv
  have hz' : z = p := by
    obtain ⟨q, hq, hqu⟩ := Medium.one_state
    exact (hqu z hz).trans (hqu p hp₀).symm
  intro B
  refine ⟨hc.trans B.traversal_rule_c4.1.symm, ?_, ?_, fun xs ne q me hm =>
    monodromy_to_boundary B xs ne q me hm⟩
  · rw [B.level_count_47_bridge]
    norm_num
    exact (Traversal.charge_and_level canonicalMedium hK hv.1).2
  · change readings z B
    rw [hz']
    exact hp B

/-! ### Named Sector Projections of `M11.unconditional_lagrangian_interlock` -/

theorem proj_golden_and_hinge_backbone :
    canonicalMedium.t1 + canonicalMedium.t20 = 1 ∧
    φ ^ 8 + canonicalMedium.beta = 47 ∧
    canonicalMedium.ell_c_sq = 17 / 300 ∧
    canonicalMedium.c_R_sq = canonicalMedium.c_T_sq :=
  unconditional_lagrangian_interlock.1

theorem proj_harmonics_cubature_and_SL2F5 :
    forbIList.length = 15 ∧
    (∀ ℓ : ℕ, burnsideI ℓ = 0 ↔ ℓ ∈ forbIList) ∧
    (cubature62MomentMatrix.mulVec cubature62OrbitWeights = ![1, 12 / 7, 12 / 11] ∧
     ((125 / 462 : ℚ) * (6 / 125) + (27 / 154) * (4 / 45) + (128 / 231) * (449 / 5120) - 1 / 13 =
       29 / 120120)) ∧
    commutator SL2F5 = ⊤ :=
  unconditional_lagrangian_interlock.2.1

theorem proj_bordered_schur_marks :
    (Scalar2x2Response.borderedMarks (⟨2, 1, 1, 3, 1, 2, 1, 1, 5⟩ : Scalar2x2Response ℚ)) = ⟨5, 29⟩ ∧
    (Scalar2x2Response.borderedMarks (⟨1, 2, 2, 4, 1, 1, 1, 0, 3⟩ : Scalar2x2Response ℚ)) = ⟨0, 2⟩ :=
  unconditional_lagrangian_interlock.2.2.1

theorem proj_alpha_and_sextic_uniqueness :
    (¬ ∃ x ∈ Set.Ioc 0 (Real.sqrt canonicalMedium.t20), alphaFlux canonicalMedium x = 0) ∧
    (∃! α : ℝ, α ∈ Set.Ioc 0 (Real.sqrt canonicalMedium.t20) ∧
       alphaFlux canonicalMedium α = canonicalMedium.beta) ∧
    (137035999084860 / 1000000000000 : ℝ) < alphaCanonical⁻¹ ∧
    alphaCanonical⁻¹ < (137035999084862 / 1000000000000 : ℝ) ∧
    (∃! u_c : ℝ, 0 < u_c ∧ conversionSextic canonicalMedium alphaCanonical u_c = 0) :=
  unconditional_lagrangian_interlock.2.2.2.2.1

end
end Interlock

noncomputable section

/-- Exact pre-slice factorization defect of the coupled `2 × 2` Cosserat dispersion determinant,
    stated directly on explicit `2 × 2` stiffness and micro-inertia matrices. -/
theorem cosserat_dispersion_factorization_exact (μ κ A_R ρ J k z : ℝ) :
    let H : Matrix (Fin 2) (Fin 2) ℝ :=
      !![(μ + κ) * k ^ 2, -2 * κ * k; -2 * κ * k, 4 * κ + A_R * k ^ 2]
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![ρ, 0; 0, ρ * J]
    μ * (H - z • M).det -
      (μ * k ^ 2 - ρ * z) * (A_R * (μ + κ) * k ^ 2 + 4 * κ * μ - A_R * ρ * z) =
    (A_R - μ * J) * ρ * z * ((μ + κ) * k ^ 2 - ρ * z) :=
  cosserat_characteristic_factorization μ κ A_R ρ J k z

/-- **Self-Contained Pure-Real Fine-Structure & Sextic Melting-Front Uniqueness Theorem**:
    Stated directly in terms of `phi = (1 + √5) / 2` over `ℝ` with zero intermediate structures:
    (1) The quadrupolar and sextic golden-rhombohedral elastic shares satisfy `5 phi⁻⁴ + 3 phi⁻⁵ = 1`
        and the four-pass boundary capacity `β = 34 - 21 phi` satisfies `phi⁸ + β = 47`;
    (2) Rounding `phi⁸ → 47` (`β → 0`) leaves zero roots of the couple-traction saturation flux
        `F(x)` on the physical occupancy interval `(0, √(3 phi⁻⁵)]`;
    (3) Retaining `β = 34 - 21 phi` selects a unique root `α ∈ (0, √(3 phi⁻⁵)]` of `F(α) = β`,
        enclosed within `137035999084860 / 10^12 < α⁻¹ < 137035999084862 / 10^12`;
    (4) At that unique `α`, the sextic conversion polynomial `u⁶ - t₁ u² - (t₂₀ - α²) = 0`
        has a unique positive root `u_c > 0`, enclosed within
        `999988272828 / 10^12 < u_c < 999988272829 / 10^12`, with cumulative `1s` action
        `323317234 / 10^9 < 1 - exp(-2 u_c)(1 + 2 u_c + 2 u_c²) < 323317236 / 10^9`. -/
theorem zero_input_alpha_and_sextic_conversion_uniqueness :
    let phi  : ℝ := (1 + Real.sqrt 5) / 2
    let t1   : ℝ := 5 * phi⁻¹ ^ 4
    let t20  : ℝ := 3 * phi⁻¹ ^ 5
    let beta : ℝ := 34 - 21 * phi
    let p9   : ℝ := phi⁻¹ ^ 9
    let c2   : ℝ := -Real.sqrt 5 * p9 * (1 + 3 * p9) * (1 + p9)
    let F    : ℝ → ℝ := fun x =>
      x * (4 * t1 + 6 * (t20 - x ^ 2)) * phi⁻¹ * (1 + 3 * p9) * (1 + c2 * x ^ 2) *
        Real.sqrt (1 - x ^ 2)
    t1 + t20 = 1 ∧
    phi ^ 8 + beta = 47 ∧
    (¬ ∃ x ∈ Set.Ioc 0 (Real.sqrt t20), F x = 0) ∧
    (∃! α : ℝ, α ∈ Set.Ioc 0 (Real.sqrt t20) ∧ F α = beta) ∧
    (∀ α ∈ Set.Ioc 0 (Real.sqrt t20), F α = beta →
      (137035999084860 / 1000000000000 : ℝ) < α⁻¹ ∧
      α⁻¹ < (137035999084862 / 1000000000000 : ℝ) ∧
      (∃! u_c : ℝ, 0 < u_c ∧ u_c ^ 6 - t1 * u_c ^ 2 - (t20 - α ^ 2) = 0) ∧
      (∀ u_c : ℝ, 0 < u_c → u_c ^ 6 - t1 * u_c ^ 2 - (t20 - α ^ 2) = 0 →
        (999988272828 / 1000000000000 : ℝ) < u_c ∧
        u_c < (999988272829 / 1000000000000 : ℝ) ∧
        (323317234 / 1000000000 : ℝ) <
          1 - Real.exp (-2 * u_c) * (1 + 2 * u_c + 2 * u_c ^ 2) ∧
        1 - Real.exp (-2 * u_c) * (1 + 2 * u_c + 2 * u_c ^ 2) <
          (323317236 / 1000000000 : ℝ))) := by
  intro phi t1 t20 beta p9 c2 F
  have hphi : φ = phi := rfl
  have ht1 : canonicalMedium.t1 = t1 := by simpa only [hphi] using canonicalMedium.t1_eq
  have ht20 : canonicalMedium.t20 = t20 := by simpa only [hphi] using canonicalMedium.t20_eq
  have hbeta : canonicalMedium.beta = beta := by
    unfold GoldenCosseratLagrangian.beta
    rw [canonicalMedium.hbeta, betaZ_coords]
    simp only [ZPhi.toReal, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, hphi]
    push_cast
    ring
  have hp9 : canonicalMedium.p9 = p9 := by simpa only [hphi] using canonicalMedium.p9_eq
  have hc2 : canonicalMedium.c2 = c2 := by
    rw [canonicalMedium.c2_two_forms.1, hp9]
  have hF : alphaFlux canonicalMedium = F := by
    funext x
    unfold alphaFlux
    rw [ht1, ht20, hp9, hc2, hphi]
  have hbud : t1 + t20 = 1 := by
    rw [← ht1, ← ht20]
    exact canonicalMedium.unit_budget
  have h47 : phi ^ 8 + beta = 47 := by
    have hb8 : canonicalMedium.beta = φ⁻¹ ^ 8 := canonicalMedium.beta_eq
    have hbelt : phi ^ 8 + phi⁻¹ ^ 8 = 47 := by simpa only [hphi] using belt_identity_real
    rw [hphi] at hb8
    linarith [hbelt, hbeta, hb8]
  have hno0 : ¬ ∃ x ∈ Set.Ioc 0 (Real.sqrt t20), F x = 0 := by
    simpa only [← ht20, ← hF] using (zero_roots_when_capacity_rounded_or_odd_passes 0).1
  have hexu : ∃! α : ℝ, α ∈ Set.Ioc 0 (Real.sqrt t20) ∧ F α = beta := by
    simpa only [← ht20, ← hF, ← hbeta] using alpha_closure_exists_unique_and_15digit_bracket.1
  refine ⟨hbud, h47, hno0, hexu, ?_⟩
  intro α hα_dom hα_eq
  have hα_can : α = alphaCanonical := by
    apply alpha_closure_exists_unique_and_15digit_bracket.1.unique
    · exact ⟨by simpa only [ht20] using hα_dom, by simpa only [hF, hbeta] using hα_eq⟩
    · exact ⟨alphaCanonical_spec.1, alphaCanonical_spec.2.1⟩
  subst hα_can
  have hsext_eq : ∀ u : ℝ,
      u ^ 6 - t1 * u ^ 2 - (t20 - alphaCanonical ^ 2) =
        conversionSextic canonicalMedium alphaCanonical u := by
    intro u
    unfold conversionSextic runningT2
    rw [ht1, ht20]
  refine ⟨alphaCanonical_spec.2.2.2.2.1, alphaCanonical_spec.2.2.2.2.2, ?_, ?_⟩
  · simpa only [hsext_eq] using conversion_sextic_exists_unique_and_bracket.1
  · intro u_c hu_pos hu0
    rw [hsext_eq] at hu0
    obtain ⟨hulo, huhi, _⟩ := conversion_sextic_exists_unique_and_bracket.2 u_c hu_pos hu0
    have hcl : Medium.closes canonicalMedium (alphaCanonical, u_c) :=
      (Medium.closes_iff canonicalMedium alphaCanonical u_c).mpr ⟨rfl, hu_pos, hu0⟩
    obtain ⟨hact_lo, hact_hi, _, _⟩ := Medium.interior_action canonicalMedium hcl
    refine ⟨by linarith [show (999988272828 / 1000000000000 : ℝ) = (ucRatLo : ℝ) by norm_num [ucRatLo]],
            by linarith [show (ucRatHi : ℝ) = (999988272829 / 1000000000000 : ℝ) by norm_num [ucRatHi]],
            ?_, ?_⟩
    · unfold action1sCDF at hact_lo
      linarith [show (323317234 / 1000000000 : ℝ) = 0.323317234 by norm_num]
    · unfold action1sCDF at hact_hi
      linarith [show (0.323317236 : ℝ) = 323317236 / 1000000000 by norm_num]

/-- Symbolic identity `G₁ = G₂ = G₃` of all three gravitational coupling expressions across `a_B²`,
    stated directly in terms of `(1 + √5) / 2` over `ℝ`. -/
theorem three_form_newton_G_equivalence
    (hbar c m_e α Rm lam3_47 chi_B FB : ℝ)
    (hhb : hbar ≠ 0) (hc : c ≠ 0) (hme : m_e ≠ 0) (hα : α ≠ 0)
    (hRm : Rm ≠ 0) (hFB : FB ≠ 0) (hchi : chi_B ≠ 0)
    (hRm2 : Rm ^ 2 = (4 * Real.pi ^ 2 * ((1 + Real.sqrt 5) / 2) ^ 2 / 5) * α ^ 4 * lam3_47) :
    let phi : ℝ := (1 + Real.sqrt 5) / 2
    let a0 := hbar / (m_e * c * α)
    let L_cell := hbar / (phi * Rm * m_e * c)
    let K0 := m_e * c ^ 2 / (Real.pi ^ 2 * α ^ 2 * a0 ^ 3)
    let a_B := L_cell * α ^ 3 * phi ^ 154 * FB
    let G1 := chi_B * c ^ 4 / (8 * Real.pi * K0 * a_B ^ 2)
    let G2 := (hbar * c / m_e ^ 2) * (Real.pi * chi_B * phi ^ 2 * Rm ^ 2) /
                (8 * α ^ 7 * phi ^ 308 * FB ^ 2)
    let G3 := (hbar * c / m_e ^ 2) * (Real.pi ^ 3 * chi_B * lam3_47) /
                (10 * α ^ 3 * phi ^ 304 * FB ^ 2)
    let G_unsquared_typo := chi_B * c ^ 4 / (8 * Real.pi * K0 * a_B)
    G1 = G2 ∧ G2 = G3 ∧ G1 = G3 ∧
    (a_B ≠ 1 → G_unsquared_typo ≠ G1) :=
  newton_G_three_forms_identical hbar c m_e α Rm lam3_47 chi_B FB hhb hc hme hα hRm hFB hchi hRm2

end

end NeoclassicalInterlock

end
