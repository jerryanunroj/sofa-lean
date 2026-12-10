import SofaProof.Paper.Ch10_G107Kin
import SofaProof.Paper.Ch10_P1022

/-!
# Lemma 10.7.3: Guttesen's equation is the balance condition

**Lemma 10.7.3 (Guttesen's equation is the balance condition), Section 10.7.** On an
interval where `q` is `C²`, (g:ode) with indicators `(δ_D, δ_B; δ_q)` holds if and only if
`ρ_β = δ_q F + δ_D (1 − ρ_β)` and `ρ_α = δ_q G + δ_B (1 − ρ_α)`. In particular the phases
`(1,0;0)`, `(1,0;1)`, `(0,0;1)`, `(0,1;1)` and `(0,1;0)` give exactly the columns I–V of the
table in Definition 10.2.1.

## Conventions

* The interval is open, `(a, b)`, and `q` is `C²` there (the hypothesis of the lemma). The
  quantities `F`, `G`, `ρ_α`, `ρ_β` are computed with the velocity `derivWithin q D` for any
  domain `D ⊇ (a, b)` (on `(a, b)` it is the ordinary derivative), so the statement applies to
  the phases of a path given on a larger interval.
* The angle is `0 < θ < π`.

## Main statements

* `odeLHS_eq`: the left side of (g:ode) is
  `((1 + δ_D) ρ_β − δ_D − δ_q F) u_β + ((1 + δ_B) ρ_α − δ_B − δ_q G) u_α` (pointwise).
* `lemma_10_7_3`: the equivalence.
* `Balance`, `lemma_10_7_3_table`: the balance conditions of the five phases are exactly the
  columns I–V of Definition 10.2.1.
* `fiveArms_dI_of_phaseODE`, …, `fiveArms_dV_of_phaseODE`: the link with the repository's arm
  data: in each of the five phases, the arms of a solution of (g:ode) satisfy the arm equations
  (10.1) with the radii of the column, in exactly the form of the clauses `dI`–`dV` of
  `Paper.FiveArms` (`Ch10_P1022.lean`), Definition 10.2.1 at the level of the arms.
* `phaseODE_of_arms`: conversely, if the arms of a path satisfy (10.1) on `(a, b)` with
  continuous radii that satisfy the balance conditions of `P` (for instance a column of the
  table), then the path is `C²` there and solves (g:ode) with phase `P` (Lemmas 10.7.2 and
  10.7.3 combined).
-/

noncomputable section

namespace AngledSofa.Paper.G107

open Real Set Sofa AngledSofa.Acute Filter Topology
open scoped RealInnerProductSpace

variable {θ : ℝ}

/-! ## The rotation `J` -/

theorem rotJ_u (φ : ℝ) : rotJ (u φ) = v φ := by
  rw [rotJ, rot_u, add_comm, u_add_pi_div_two]

theorem rotJ_v (φ : ℝ) : rotJ (v φ) = -u φ := by
  rw [rotJ, ← u_add_pi_div_two, rot_u, show π / 2 + (φ + π / 2) = φ + π by ring, u_add_pi]

/-- `J` is skew: `x·(J p) = −(J x)·p`. -/
theorem inner_rotJ_right (x p : ℝ²) : ⟪x, rotJ p⟫ = -⟪rotJ x, p⟫ := by
  rw [inner_eq, inner_eq]; simp only [rotJ_coord_zero, rotJ_coord_one]; ring

theorem rotJ_add (p p' : ℝ²) : rotJ (p + p') = rotJ p + rotJ p' := rot_add _ _ _

theorem rotJ_smul (r : ℝ) (p : ℝ²) : rotJ (r • p) = r • rotJ p := rot_smul _ _ _

/-- `J q' = −G u_α − F u_β`, with `G = q'·u_β/s`, `F = −q'·u_α/s`. -/
theorem rotJ_frame (h0 : 0 < θ) (h1 : θ < π) (t : ℝ) (p : ℝ²) :
    rotJ p = (-(⟪p, u (be t)⟫ / sin θ)) • u (al θ t) + (-(-⟪p, u (al θ t)⟫ / sin θ)) • u (be t) := by
  conv_lhs => rw [vec_eq_frame h0 h1 t p]
  rw [rotJ_add, rotJ_smul, rotJ_smul, rotJ_v, rotJ_v]
  module

/-- The left side of (g:ode), in the frame `u_β, u_α` (proof of Lemma 10.7.3):
`M q'' + (δ_q J − 2 M J) q' + u_α + u_β =
((1 + δ_D) ρ_β − δ_D − δ_q F) u_β + ((1 + δ_B) ρ_α − δ_B − δ_q G) u_α`. -/
theorem odeLHS_eq (h0 : 0 < θ) (h1 : θ < π) (P : GPhase) (t : ℝ) (q1 q2 : ℝ²) :
    odeLHS θ P t q1 q2 =
      ((1 + ind P.dD) * (1 + ⟪u (be t), q2⟫ + 2 * ⟪v (be t), q1⟫) - ind P.dD -
          ind P.dq * (-⟪q1, u (al θ t)⟫ / sin θ)) • u (be t) +
        ((1 + ind P.dB) * (1 + ⟪u (al θ t), q2⟫ + 2 * ⟪v (al θ t), q1⟫) - ind P.dB -
          ind P.dq * (⟪q1, u (be t)⟫ / sin θ)) • u (al θ t) := by
  simp only [odeLHS, matM, inner_rotJ_right (u _), rotJ_u]
  rw [rotJ_frame h0 h1 t q1]
  module

/-- `A u_β + B u_α = 0` if and only if `A = B = 0` (`u_α`, `u_β` are independent). -/
theorem smul_u_be_add_smul_u_al_eq_zero (h0 : 0 < θ) (h1 : θ < π) (t A B : ℝ) :
    A • u (be t) + B • u (al θ t) = 0 ↔ A = 0 ∧ B = 0 := by
  have hs := (sin_pos_of h0 h1).ne'
  constructor
  · intro h
    have ha := congrArg (fun z => ⟪z, v (al θ t)⟫) h
    have hb := congrArg (fun z => ⟪z, v (be t)⟫) h
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left, inner_u_v,
      real_inner_comm (v (al θ t)) (u (be t)), inner_v_al_u_be, inner_u_al_v_be, mul_zero,
      add_zero, zero_add] at ha hb
    exact ⟨(mul_eq_zero.mp ha).resolve_right hs,
      (mul_eq_zero.mp hb).resolve_right (neg_ne_zero.mpr hs)⟩
  · rintro ⟨rfl, rfl⟩; simp

/-- **The balance conditions** of a phase `P = (δ_D, δ_B; δ_q)` for radii `ρ_α`, `ρ_β` and
`F`, `G` (Lemma 10.7.3): `ρ_β = δ_q F + δ_D (1 − ρ_β)` and
`ρ_α = δ_q G + δ_B (1 − ρ_α)`. -/
def Balance (P : GPhase) (ra rb F G : ℝ) : Prop :=
  rb = ind P.dq * F + ind P.dD * (1 - rb) ∧ ra = ind P.dq * G + ind P.dB * (1 - ra)

/-- (g:ode) at one time, in terms of the velocity `q1` and acceleration `q2`, is the balance
condition. -/
theorem odeLHS_eq_zero_iff (h0 : 0 < θ) (h1 : θ < π) (P : GPhase) (t : ℝ) (q1 q2 : ℝ²) :
    odeLHS θ P t q1 q2 = 0 ↔
      Balance P (1 + ⟪u (al θ t), q2⟫ + 2 * ⟪v (al θ t), q1⟫)
        (1 + ⟪u (be t), q2⟫ + 2 * ⟪v (be t), q1⟫) (-⟪q1, u (al θ t)⟫ / sin θ)
        (⟪q1, u (be t)⟫ / sin θ) := by
  rw [odeLHS_eq h0 h1, smul_u_be_add_smul_u_al_eq_zero h0 h1, Balance]
  constructor
  · rintro ⟨h, h'⟩; exact ⟨by linear_combination h, by linear_combination h'⟩
  · rintro ⟨h, h'⟩; exact ⟨by linear_combination h, by linear_combination h'⟩

/-- On an open set contained in the domain `D`, the velocity `derivWithin q D` is `deriv q`, and
`q'' = deriv (derivWithin q D)` is `deriv (deriv q)`. -/
theorem derivWithin_eq_on_open {D : Set ℝ} {a b : ℝ} (hD : Ioo a b ⊆ D) (q : ℝ → ℝ²) {t : ℝ}
    (ht : t ∈ Ioo a b) :
    derivWithin q D t = deriv q t ∧ deriv (derivWithin q D) t = deriv (deriv q) t := by
  have heq : derivWithin q D =ᶠ[𝓝 t] deriv q := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    exact derivWithin_of_mem_nhds (mem_of_superset (isOpen_Ioo.mem_nhds hx) hD)
  exact ⟨heq.eq_of_nhds, heq.deriv_eq⟩

/-- (g:ode) at a time of an open phase is the balance condition for the quantities of the path
(computed within any domain `D ⊇ (a, b)`). -/
theorem odeLHS_deriv_eq_zero_iff (h0 : 0 < θ) (h1 : θ < π) (P : GPhase) {D : Set ℝ} {a b : ℝ}
    (hD : Ioo a b ⊆ D) (q : ℝ → ℝ²) {t : ℝ} (ht : t ∈ Ioo a b) :
    odeLHS θ P t (deriv q t) (deriv (deriv q) t) = 0 ↔
      Balance P (rhoAl θ D q t) (rhoBe θ D q t) (bigF θ D q t) (bigG θ D q t) := by
  obtain ⟨e1, e2⟩ := derivWithin_eq_on_open hD q ht
  have hs := (sin_pos_of h0 h1).ne'
  rw [odeLHS_eq_zero_iff h0 h1]
  have hF : bigF θ D q t = -⟪deriv q t, u (al θ t)⟫ / sin θ := by
    simp only [bigF, armF, e1]; ring
  have hG : bigG θ D q t = ⟪deriv q t, u (be t)⟫ / sin θ := by
    simp only [bigG, armG, e1]; ring
  rw [hF, hG, rhoAl, rhoBe, e1, e2]

/-- **Lemma 10.7.3 (Guttesen's equation is the balance condition)**, Section 10.7. On
an open interval `(a, b)` where `q` is `C²`, (g:ode) with indicators `P = (δ_D, δ_B; δ_q)` holds
if and only if `ρ_β = δ_q F + δ_D (1 − ρ_β)` and `ρ_α = δ_q G + δ_B (1 − ρ_α)` on `(a, b)`. The
quantities are those of the path with domain `D ⊇ (a, b)`. -/
theorem lemma_10_7_3 (h0 : 0 < θ) (h1 : θ < π) (P : GPhase) {D : Set ℝ} {a b : ℝ}
    (hD : Ioo a b ⊆ D) {q : ℝ → ℝ²} (hq : ContDiffOn ℝ 2 q (Ioo a b)) :
    PhaseODE θ P q a b ↔ ∀ t ∈ Ioo a b,
      rhoBe θ D q t = ind P.dq * bigF θ D q t + ind P.dD * (1 - rhoBe θ D q t) ∧
      rhoAl θ D q t = ind P.dq * bigG θ D q t + ind P.dB * (1 - rhoAl θ D q t) := by
  constructor
  · rintro ⟨-, h⟩ t ht
    exact (odeLHS_deriv_eq_zero_iff h0 h1 P hD q ht).1 (h t ht)
  · intro h
    exact ⟨hq, fun t ht => (odeLHS_deriv_eq_zero_iff h0 h1 P hD q ht).2 (h t ht)⟩

/-! ## The five phases and the table of Definition 10.2.1 -/

/-- **Lemma 10.7.3, "in particular"**: the balance conditions of the phases
`(1,0;0)`, `(1,0;1)`, `(0,0;1)`, `(0,1;1)`, `(0,1;0)` are exactly the columns I–V of the table
of Definition 10.2.1:

  phase | I `(1,0;0)` | II `(1,0;1)` | III `(0,0;1)` | IV `(0,1;1)` | V `(0,1;0)`
  `ρ_α` | `0`         | `G`          | `G`           | `(1 + G)/2`  | `1/2`
  `ρ_β` | `1/2`       | `(1 + F)/2`  | `F`           | `F`          | `0`
-/
theorem lemma_10_7_3_table (ra rb F G : ℝ) :
    (Balance GPhase.p100 ra rb F G ↔ ra = 0 ∧ rb = 1 / 2) ∧
    (Balance GPhase.p101 ra rb F G ↔ ra = G ∧ rb = (1 + F) / 2) ∧
    (Balance GPhase.p001 ra rb F G ↔ ra = G ∧ rb = F) ∧
    (Balance GPhase.p011 ra rb F G ↔ ra = (1 + G) / 2 ∧ rb = F) ∧
    (Balance GPhase.p010 ra rb F G ↔ ra = 1 / 2 ∧ rb = 0) := by
  simp only [Balance, GPhase.p100, GPhase.p101, GPhase.p001, GPhase.p011, GPhase.p010,
    ind_true, ind_false]
  refine ⟨⟨fun ⟨h, h'⟩ => ⟨by linarith, by linarith⟩, fun ⟨h, h'⟩ => ⟨by linarith, by linarith⟩⟩,
    ⟨fun ⟨h, h'⟩ => ⟨by linarith, by linarith⟩, fun ⟨h, h'⟩ => ⟨by linarith, by linarith⟩⟩,
    ⟨fun ⟨h, h'⟩ => ⟨by linarith, by linarith⟩, fun ⟨h, h'⟩ => ⟨by linarith, by linarith⟩⟩,
    ⟨fun ⟨h, h'⟩ => ⟨by linarith, by linarith⟩, fun ⟨h, h'⟩ => ⟨by linarith, by linarith⟩⟩,
    ⟨fun ⟨h, h'⟩ => ⟨by linarith, by linarith⟩, fun ⟨h, h'⟩ => ⟨by linarith, by linarith⟩⟩⟩

/-- On an open phase where `q` solves (g:ode) with phase `P`, the arms satisfy (10.1) with the
radii `ρ_α`, `ρ_β` of the path, which satisfy the balance conditions of `P`
(Lemmas 10.7.2(b) and 10.7.3). -/
theorem arms_of_phaseODE (h0 : 0 < θ) (h1 : θ < π) {P : GPhase} {D : Set ℝ} {a b : ℝ}
    (hD : Ioo a b ⊆ D) {q : ℝ → ℝ²} (hP : PhaseODE θ P q a b) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (armF θ D q) ((armG θ D q t + cos θ * armF θ D q t) / sin θ - rhoAl θ D q t) t ∧
    HasDerivAt (armG θ D q) (rhoBe θ D q t - (armF θ D q t + cos θ * armG θ D q t) / sin θ) t ∧
    Balance P (rhoAl θ D q t) (rhoBe θ D q t) (bigF θ D q t) (bigG θ D q t) := by
  have hZ : (∅ : Set ℝ).Finite := finite_empty
  have hI : t ∈ interior (Ioo a b) \ ∅ := by rw [interior_Ioo, sdiff_empty]; exact ht
  obtain ⟨-, h2, -⟩ := c2_point hZ (by rw [sdiff_empty]; exact hP.1) hI
  have heq : derivWithin q D =ᶠ[𝓝 t] derivWithin q (Ioo a b) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    rw [(derivWithin_eq_on_open hD q hx).1, (derivWithin_eq_on_open le_rfl q hx).1]
  have h2' : DifferentiableAt ℝ (derivWithin q D) t := h2.congr_of_eventuallyEq heq
  exact ⟨hasDerivAt_armF h0 h1 h2', hasDerivAt_armG h0 h1 h2',
    (odeLHS_deriv_eq_zero_iff h0 h1 P hD q ht).1 (hP.2 t ht)⟩

/-- Phase I, `(1,0;0)`: the arms satisfy the clause `dI` of `Paper.FiveArms`,
`f' = (g + cf)/s − 0`, `g' = 1/2 − (f + cg)/s` (column I of Definition 10.2.1). -/
theorem fiveArms_dI_of_phaseODE (h0 : 0 < θ) (h1 : θ < π) {D : Set ℝ} {a b : ℝ}
    (hD : Ioo a b ⊆ D) {q : ℝ → ℝ²} (hP : PhaseODE θ GPhase.p100 q a b) :
    ∀ t ∈ Ioo a b,
      HasDerivAt (armF θ D q) ((armG θ D q t + cos θ * armF θ D q t) / sin θ - 0) t ∧
      HasDerivAt (armG θ D q) (1 / 2 - (armF θ D q t + cos θ * armG θ D q t) / sin θ) t := by
  intro t ht
  obtain ⟨hf, hg, hb⟩ := arms_of_phaseODE h0 h1 hD hP ht
  obtain ⟨ea, eb⟩ := (lemma_10_7_3_table _ _ _ _).1.1 hb
  rw [ea] at hf; rw [eb] at hg; exact ⟨hf, hg⟩

/-- Phase II, `(1,0;1)`: the clause `dII` of `Paper.FiveArms` (column II of
Definition 10.2.1). -/
theorem fiveArms_dII_of_phaseODE (h0 : 0 < θ) (h1 : θ < π) {D : Set ℝ} {a b : ℝ}
    (hD : Ioo a b ⊆ D) {q : ℝ → ℝ²} (hP : PhaseODE θ GPhase.p101 q a b) :
    ∀ t ∈ Ioo a b,
      HasDerivAt (armF θ D q) ((armG θ D q t + cos θ * armF θ D q t) / sin θ -
        (armG θ D q t - tan (θ / 2)) / sin θ) t ∧
      HasDerivAt (armG θ D q) ((1 + (armF θ D q t - tan (θ / 2)) / sin θ) / 2 -
        (armF θ D q t + cos θ * armG θ D q t) / sin θ) t := by
  intro t ht
  obtain ⟨hf, hg, hb⟩ := arms_of_phaseODE h0 h1 hD hP ht
  obtain ⟨ea, eb⟩ := (lemma_10_7_3_table _ _ _ _).2.1.1 hb
  rw [ea] at hf; rw [eb] at hg; exact ⟨hf, hg⟩

/-- Phase III, `(0,0;1)`: the clause `dIII` of `Paper.FiveArms` (column III of
Definition 10.2.1). -/
theorem fiveArms_dIII_of_phaseODE (h0 : 0 < θ) (h1 : θ < π) {D : Set ℝ} {a b : ℝ}
    (hD : Ioo a b ⊆ D) {q : ℝ → ℝ²} (hP : PhaseODE θ GPhase.p001 q a b) :
    ∀ t ∈ Ioo a b,
      HasDerivAt (armF θ D q) ((armG θ D q t + cos θ * armF θ D q t) / sin θ -
        (armG θ D q t - tan (θ / 2)) / sin θ) t ∧
      HasDerivAt (armG θ D q) ((armF θ D q t - tan (θ / 2)) / sin θ -
        (armF θ D q t + cos θ * armG θ D q t) / sin θ) t := by
  intro t ht
  obtain ⟨hf, hg, hb⟩ := arms_of_phaseODE h0 h1 hD hP ht
  obtain ⟨ea, eb⟩ := (lemma_10_7_3_table _ _ _ _).2.2.1.1 hb
  rw [ea] at hf; rw [eb] at hg; exact ⟨hf, hg⟩

/-- Phase IV, `(0,1;1)`: the clause `dIV` of `Paper.FiveArms` (column IV of
Definition 10.2.1). -/
theorem fiveArms_dIV_of_phaseODE (h0 : 0 < θ) (h1 : θ < π) {D : Set ℝ} {a b : ℝ}
    (hD : Ioo a b ⊆ D) {q : ℝ → ℝ²} (hP : PhaseODE θ GPhase.p011 q a b) :
    ∀ t ∈ Ioo a b,
      HasDerivAt (armF θ D q) ((armG θ D q t + cos θ * armF θ D q t) / sin θ -
        (1 + (armG θ D q t - tan (θ / 2)) / sin θ) / 2) t ∧
      HasDerivAt (armG θ D q) ((armF θ D q t - tan (θ / 2)) / sin θ -
        (armF θ D q t + cos θ * armG θ D q t) / sin θ) t := by
  intro t ht
  obtain ⟨hf, hg, hb⟩ := arms_of_phaseODE h0 h1 hD hP ht
  obtain ⟨ea, eb⟩ := (lemma_10_7_3_table _ _ _ _).2.2.2.1.1 hb
  rw [ea] at hf; rw [eb] at hg; exact ⟨hf, hg⟩

/-- Phase V, `(0,1;0)`: the clause `dV` of `Paper.FiveArms` (column V of Definition 10.2.1). -/
theorem fiveArms_dV_of_phaseODE (h0 : 0 < θ) (h1 : θ < π) {D : Set ℝ} {a b : ℝ}
    (hD : Ioo a b ⊆ D) {q : ℝ → ℝ²} (hP : PhaseODE θ GPhase.p010 q a b) :
    ∀ t ∈ Ioo a b,
      HasDerivAt (armF θ D q) ((armG θ D q t + cos θ * armF θ D q t) / sin θ - 1 / 2) t ∧
      HasDerivAt (armG θ D q) (0 - (armF θ D q t + cos θ * armG θ D q t) / sin θ) t := by
  intro t ht
  obtain ⟨hf, hg, hb⟩ := arms_of_phaseODE h0 h1 hD hP ht
  obtain ⟨ea, eb⟩ := (lemma_10_7_3_table _ _ _ _).2.2.2.2.1 hb
  rw [ea] at hf; rw [eb] at hg; exact ⟨hf, hg⟩

/-! ## Lemma 10.7.3 in terms of the arms -/

/-- **Lemma 10.7.3, converse in terms of the arms**. Let `(a, b) ⊆ D` and let `q` be
differentiable on `(a, b)`. If the arms of `q` satisfy (10.1) on `(a, b)` with continuous radii
`R_α`, `R_β` (`f' = (g + cf)/s − R_α`, `g' = R_β − (f + cg)/s`) that satisfy the balance
conditions of the phase `P`, then `q` is `C²` on `(a, b)` and solves (g:ode) with phase `P` there
(and `R_α = ρ_α`, `R_β = ρ_β`). -/
theorem phaseODE_of_arms (h0 : 0 < θ) (h1 : θ < π) (P : GPhase) {D : Set ℝ} {a b : ℝ}
    (hD : Ioo a b ⊆ D) {q : ℝ → ℝ²} (hq : ∀ t ∈ Ioo a b, DifferentiableAt ℝ q t)
    {Ra Rb : ℝ → ℝ} (hRa : ContinuousOn Ra (Ioo a b)) (hRb : ContinuousOn Rb (Ioo a b))
    (hf : ∀ t ∈ Ioo a b, HasDerivAt (armF θ D q)
      ((armG θ D q t + cos θ * armF θ D q t) / sin θ - Ra t) t)
    (hg : ∀ t ∈ Ioo a b, HasDerivAt (armG θ D q)
      (Rb t - (armF θ D q t + cos θ * armG θ D q t) / sin θ) t)
    (hbal : ∀ t ∈ Ioo a b, Balance P (Ra t) (Rb t) (bigF θ D q t) (bigG θ D q t)) :
    PhaseODE θ P q a b := by
  have hs := (sin_pos_of h0 h1).ne'
  set f := armF θ D q
  set g := armG θ D q
  -- the derivative of the velocity `q' = G v_α + F v_β`
  set W : ℝ → ℝ² := fun t =>
    ((Rb t - (f t + cos θ * g t) / sin θ) / sin θ) • v (al θ t) +
      ((g t - tan (θ / 2)) / sin θ) • -u (al θ t) +
      ((((g t + cos θ * f t) / sin θ - Ra t)) / sin θ) • v (be t) +
      ((f t - tan (θ / 2)) / sin θ) • -u (be t) with hW
  have hV : derivWithin q D = fun t => ((g t - tan (θ / 2)) / sin θ) • v (al θ t) +
      ((f t - tan (θ / 2)) / sin θ) • v (be t) := by
    funext t; exact vel_eq_bigG_bigF h0 h1 D q t
  have hVd : ∀ t ∈ Ioo a b, HasDerivAt (derivWithin q D) (W t) t := by
    intro t ht
    rw [hV]
    have H := ((((hg t ht).sub_const (tan (θ / 2))).div_const (sin θ)).smul (hasDerivAt_vAl θ t)).add
      ((((hf t ht).sub_const (tan (θ / 2))).div_const (sin θ)).smul (hasDerivAt_vBe t))
    refine H.congr_deriv ?_
    simp only [hW]
    abel
  -- the radii of `q` are `R_α`, `R_β`
  have hR : ∀ t ∈ Ioo a b, rhoAl θ D q t = Ra t ∧ rhoBe θ D q t = Rb t := by
    intro t ht
    have h2 : DifferentiableAt ℝ (derivWithin q D) t := (hVd t ht).differentiableAt
    have e1 := (hasDerivAt_armF h0 h1 h2).unique (hf t ht)
    have e2 := (hasDerivAt_armG h0 h1 h2).unique (hg t ht)
    constructor <;> linarith
  have hU : IsOpen (Ioo a b) := isOpen_Ioo
  have hEq : ∀ t ∈ Ioo a b, deriv q t = derivWithin q D t := fun t ht =>
    ((derivWithin_eq_on_open hD q ht).1).symm
  -- `q` is `C²` on `(a, b)`
  have hfc : ContinuousOn f (Ioo a b) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hgc : ContinuousOn g (Ioo a b) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hWc : ContinuousOn W (Ioo a b) := by
    have cvA : ContinuousOn (fun t => v (al θ t)) (Ioo a b) :=
      (continuous_v.comp (by unfold al; fun_prop)).continuousOn
    have cvB : ContinuousOn (fun t => v (be t)) (Ioo a b) :=
      (continuous_v.comp (by unfold be; fun_prop)).continuousOn
    have cuA : ContinuousOn (fun t => -u (al θ t)) (Ioo a b) :=
      (continuous_u.comp (by unfold al; fun_prop)).neg.continuousOn
    have cuB : ContinuousOn (fun t => -u (be t)) (Ioo a b) :=
      (continuous_u.comp (by unfold be; fun_prop)).neg.continuousOn
    simp only [hW]
    refine ((((hRb.sub ((hfc.add (continuousOn_const.mul hgc)).div_const _)).div_const _).smul
      cvA).add (((hgc.sub continuousOn_const).div_const _).smul cuA)).add
      ((((((hgc.add (continuousOn_const.mul hfc)).div_const _).sub hRa).div_const _).smul
      cvB)) |>.add (((hfc.sub continuousOn_const).div_const _).smul cuB)
  have hC2 : ContDiffOn ℝ 2 q (Ioo a b) := by
    suffices hh : ContDiffOn ℝ (1 + 1) q (Ioo a b) by rwa [one_add_one_eq_two] at hh
    rw [contDiffOn_succ_iff_deriv_of_isOpen hU]
    refine ⟨fun t ht => (hq t ht).differentiableWithinAt, fun h => by simp at h, ?_⟩
    refine ContDiffOn.congr ?_ hEq
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hU]
    refine ⟨fun t ht => (hVd t ht).differentiableAt.differentiableWithinAt,
      fun h => by simp at h, ?_⟩
    rw [contDiffOn_zero]
    exact hWc.congr fun t ht => (hVd t ht).deriv
  refine ⟨hC2, fun t ht => ?_⟩
  rw [odeLHS_deriv_eq_zero_iff h0 h1 P hD q ht, (hR t ht).1, (hR t ht).2]
  exact hbal t ht

end AngledSofa.Paper.G107
