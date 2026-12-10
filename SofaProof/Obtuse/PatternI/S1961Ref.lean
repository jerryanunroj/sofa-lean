import SofaProof.Obtuse.PatternI.S1961Conc

/-!
# Corollary 19.3.5 and the rigidity step at the reference triple

The reference triple `(K*, B*, D*)` of Section 19.3.1, with `K* = K_{G_θ}`, is described by
**Lemma 19.3.3** (a), (c) and **Lemma 19.3.4**. We package what the proofs of
Corollary 19.3.5 and Theorem 19.6.2 use from them as `RefTriple θ φ B D`:

* `(K*, B, D) ∈ L_θ(φ, θ − φ)` and `Q_θ(K*, B, D) = G(θ)` (Lemma 19.3.3(c));
* both reference arms are positive in the open core `(φ, θ − φ)` (Lemma 19.3.3(a));
* the derivative of `Q_θ` from `(K*, B, D)` toward any triple of `L_θ` is nonpositive
  (Lemma 19.3.4).

From it we prove, for `π/2 < θ < π`:

* `cor1935_of`: **Corollary 19.3.5** (`Cor1935 θ φ`), by the exact quadratic expansion
  `2(G − Q^pen_m) = −2Q̇_θ(0) + Σ_m + s² ∫_φ^m D(F*, F) + s² ∫_m^χ D(G*, G)` with
  `D(x, y) = (y − x)² − (y⁻)²` (`penalty_le`);
* `cor963Ref_of`: the rigidity step `Cor963Ref θ φ` (Lemma 19.3.4, Corollary 19.3.1 and
  Corollary 9.6.3);
* `refCut_of`: `RefCut θ φ` from `0 < φ < θ/2`, `Prop1959 θ φ` and a reference triple.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory Filter Topology AngledSofa.Acute AngledSofa.Obtuse
open AngledSofa.Acute.Conc96
open scoped RealInnerProductSpace Interval

/-- `K* = K_{G_θ}`, the cap of `G_θ`. -/
def Kstar (θ : ℝ) : Set ℝ² := capOf θ (Gobtuse θ)

/-- **Lemma 19.3.3 (a), (c) and Lemma 19.3.4** at the cuts `φ`, `θ − φ`: `(K*, B, D)` is a
triple of `L_θ` with `Q_θ = G(θ)` whose two arms are positive in the open core, and the first
variation of `Q_θ` from it toward any triple of `L_θ` is nonpositive. -/
structure RefTriple (θ φ : ℝ) (B D : Set ℝ²) : Prop where
  mem : InTriplesI θ φ (θ - φ) (Kstar θ) B D
  value : QθI θ φ (θ - φ) (Kstar θ) B D = Gval θ
  armF_pos : ∀ t ∈ Ioo φ (θ - φ), 0 < armF θ (Kstar θ) t
  armG_pos : ∀ t ∈ Ioo φ (θ - φ), 0 < armG θ (Kstar θ) t
  firstVar : ∀ K B' D' : Set ℝ², InTriplesI θ φ (θ - φ) K B' D' → ∀ d : ℝ,
    HasDerivWithinAt (fun l => QθI θ φ (θ - φ) (mix l (Kstar θ) K) (mix l B B') (mix l D D')) d
      (Icc 0 1) 0 → d ≤ 0

/-! ## The penalty comparison `D(x, y) ≥ 0` -/

theorem pen_le {x y : ℝ} (hx : 0 < x) : max (-y) 0 ^ 2 ≤ (y - x) ^ 2 := by
  rcases le_total 0 y with hy | hy
  · rw [max_eq_right (by linarith)]
    have := sq_nonneg (y - x)
    simpa using this
  · rw [max_eq_left (by linarith)]; nlinarith

theorem pen_eq {x y : ℝ} (hx : 0 < x) (h : max (-y) 0 ^ 2 = (y - x) ^ 2) : max (-y) 0 = 0 := by
  rcases le_total 0 y with hy | hy
  · exact max_eq_right (by linarith)
  · exfalso
    rw [max_eq_left (by linarith)] at h
    nlinarith

/-- `D(x, y) = (y − x)² − (y⁻)² ≥ 0` for `x > 0`, integrated, and the equality case: if the
integrals agree, the penalty vanishes. -/
theorem penalty_le {f0 f1 : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hpos : ∀ t ∈ Ioo a b, 0 < f0 t)
    (hi : IntervalIntegrable (fun t => (f1 t - f0 t) ^ 2) volume a b) :
    (∫ t in a..b, max (-f1 t) 0 ^ 2) ≤ ∫ t in a..b, (f1 t - f0 t) ^ 2 ∧
      ((∫ t in a..b, max (-f1 t) 0 ^ 2) = ∫ t in a..b, (f1 t - f0 t) ^ 2 →
        ∫ t in a..b, max (-f1 t) 0 ^ 2 = 0) := by
  by_cases hP : IntervalIntegrable (fun t => max (-f1 t) 0 ^ 2) volume a b
  · refine ⟨intervalIntegral.integral_mono_on_of_le_Ioo hab hP hi
      fun t ht => pen_le (hpos t ht), fun heq => ?_⟩
    have hd : ∫ t in a..b, ((f1 t - f0 t) ^ 2 - max (-f1 t) 0 ^ 2) = 0 := by
      rw [intervalIntegral.integral_sub hi hP, heq, sub_self]
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b)]
        fun t => (f1 t - f0 t) ^ 2 - max (-f1 t) 0 ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae ((countable_singleton b).ae_notMem volume)] with t ht htb
      have := pen_le (y := f1 t) (hpos t ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩)
      simp only [Pi.zero_apply]; linarith
    have hz := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab hnn (hi.sub hP)).1 hd
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hz
    have h0 : ∫ t in a..b, max (-f1 t) 0 ^ 2 = ∫ _ in a..b, (0:ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hz, (countable_singleton b).ae_notMem volume] with t ht htb htI
      rw [uIoc_of_le hab] at htI
      have e := ht htI
      simp only [Pi.zero_apply, sub_eq_zero] at e
      rw [pen_eq (hpos t ⟨htI.1, lt_of_le_of_ne htI.2 htb⟩) e.symm]
      ring
    rw [h0, intervalIntegral.integral_zero]
  · rw [intervalIntegral.integral_undef hP]
    exact ⟨intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _, fun _ => rfl⟩

/-! ## Corollary 19.3.5 -/

variable {θ φ : ℝ} {B0 D0 : Set ℝ²}

section Ref

variable (hθ1 : π / 2 < θ) (hθ2 : θ < π) (hφ0 : 0 < φ) (hφθ : φ < θ / 2)
  (hR : RefTriple θ φ B0 D0)
include hθ1 hθ2 hφ0 hφθ hR

/-- The value at a triple of `L_θ` compared with `G(θ)`, through the reference triple:
`2(G − Q_θ(P)) ≥ s² ∫_φ^m (F − F*)² + s² ∫_m^χ (G − G*)²`, with both squares integrable. -/
theorem ref_expansion {K B D : Set ℝ²} (hP : InTriplesI θ φ (θ - φ) K B D) {m : ℝ}
    (hm : m ∈ Icc φ (θ - φ)) :
    IntervalIntegrable (fun t => (armF θ K t - armF θ (Kstar θ) t) ^ 2) volume φ m ∧
    IntervalIntegrable (fun t => (armG θ K t - armG θ (Kstar θ) t) ^ 2) volume m (θ - φ) ∧
    sin θ ^ 2 * ((∫ t in φ..m, (armF θ K t - armF θ (Kstar θ) t) ^ 2) +
      ∫ t in m..(θ - φ), (armG θ K t - armG θ (Kstar θ) t) ^ 2) ≤
      2 * (Gval θ - QθI θ φ (θ - φ) K B D) := by
  have hpi := pi_pos
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith) hθ2
  have hP0 := hR.mem
  have hKs := hP0.cap
  have hKc := hP.cap
  -- the first variation and the second variation
  have hd := hR.firstVar K B D hP _ (hasDerivWithinAt_QθI_mix hθ1 hθ2 hP0 hP)
  have h2 := two_mul_Qmix_subI hθ1 hθ2 hφ0 hφθ hP0 hP
  obtain ⟨Lx, Ly, Lp, Lr, hx, hy, hp, hr, c1, c2, c3, c4, c5, c6⟩ := triplesI_sos_data hP0 hP
  obtain ⟨iξ, iη, -⟩ := SqI.sosS_eq_m (by linarith) hθ2 hφ0 hφθ hm hx hy hp hr c1 c2 c3 c4 c5 c6
  have hge := SqI.sosS_ge_arms (by linarith) hθ2 hφ0 hφθ hm hx hy hp hr c1 c2 c3 c4 c5 c6
  -- `ξ = s(F − F*)`, `η = s(G − G*)`
  have aξ := ae_xi_eq hs.ne' hKs.isCompact hKs.nonempty hKc.isCompact hKc.nonempty
  have aη := ae_eta_eq hs.ne' hKs.isCompact hKs.nonempty hKc.isCompact hKc.nonempty
  have eξ : ∀ᵐ t, ((dS (Kstar θ) K (be t) - cos θ * dS (Kstar θ) K (al θ t)) / sin θ -
      deriv (fun t => dS (Kstar θ) K (al θ t)) t) ^ 2 =
      sin θ ^ 2 * (armF θ K t - armF θ (Kstar θ) t) ^ 2 := by
    filter_upwards [aξ] with t ht; rw [ht]; ring
  have eη : ∀ᵐ t, (deriv (fun t => dS (Kstar θ) K (be t)) t +
      (dS (Kstar θ) K (al θ t) - cos θ * dS (Kstar θ) K (be t)) / sin θ) ^ 2 =
      sin θ ^ 2 * (armG θ K t - armG θ (Kstar θ) t) ^ 2 := by
    filter_upwards [aη] with t ht; rw [ht]; ring
  have hs2 : sin θ ^ 2 ≠ 0 := by positivity
  have iF : IntervalIntegrable (fun t => (armF θ K t - armF θ (Kstar θ) t) ^ 2) volume φ m := by
    refine (iξ.div_const (sin θ ^ 2)).congr_ae ?_
    filter_upwards [ae_restrict_of_ae eξ] with t ht
    rw [ht]; field_simp
  have iG : IntervalIntegrable (fun t => (armG θ K t - armG θ (Kstar θ) t) ^ 2) volume m
      (θ - φ) := by
    refine (iη.div_const (sin θ ^ 2)).congr_ae ?_
    filter_upwards [ae_restrict_of_ae eη] with t ht
    rw [ht]; field_simp
  refine ⟨iF, iG, ?_⟩
  have kξ := intervalIntegral.integral_congr_ae (a := φ) (b := m)
    (Eventually.mono eξ fun t ht _ => ht)
  have kη := intervalIntegral.integral_congr_ae (a := m) (b := θ - φ)
    (Eventually.mono eη fun t ht _ => ht)
  rw [intervalIntegral.integral_const_mul] at kξ kη
  rw [hR.value] at hd h2
  rw [mul_add, ← kξ, ← kη]
  linarith

/-- **Corollary 19.3.5** at the cuts of a reference triple. -/
theorem cor1935_of : Cor1935 θ φ := by
  intro m hm K B D hP
  have hpi := pi_pos
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith) hθ2
  obtain ⟨iF, iG, hexp⟩ := ref_expansion hθ1 hθ2 hφ0 hφθ hR hP hm
  obtain ⟨pF, eF⟩ := penalty_le hm.1 (fun t ht => hR.armF_pos t ⟨ht.1, ht.2.trans_le hm.2⟩) iF
  obtain ⟨pG, eG⟩ := penalty_le hm.2 (fun t ht => hR.armG_pos t ⟨hm.1.trans_lt ht.1, ht.2⟩) iG
  have nF := intervalIntegral.integral_nonneg (μ := volume) hm.1
    fun t _ => sq_nonneg (max (-armF θ K t) 0)
  have nG := intervalIntegral.integral_nonneg (μ := volume) hm.2
    fun t _ => sq_nonneg (max (-armG θ K t) 0)
  have hs2 : 0 < sin θ ^ 2 := by positivity
  have hh : 0 ≤ sin θ ^ 2 / 2 := by positivity
  have a1 := mul_nonneg hh nF
  have a2 := mul_nonneg hh nG
  have b1 := mul_le_mul_of_nonneg_left pF hh
  have b2 := mul_le_mul_of_nonneg_left pG hh
  set PF := ∫ t in φ..m, max (-armF θ K t) 0 ^ 2
  set PG := ∫ t in m..(θ - φ), max (-armG θ K t) 0 ^ 2
  have hQ : Qpen θ φ (θ - φ) m K B D =
      QθI θ φ (θ - φ) K B D + sin θ ^ 2 / 2 * PF + sin θ ^ 2 / 2 * PG := rfl
  rw [hQ]
  refine ⟨by linarith, by nlinarith, fun heq => ?_⟩
  -- equality: the penalty integrals equal the arm-difference integrals, hence vanish
  set IF := ∫ t in φ..m, (armF θ K t - armF θ (Kstar θ) t) ^ 2
  set IG := ∫ t in m..(θ - φ), (armG θ K t - armG θ (Kstar θ) t) ^ 2
  have hsum : IF + IG ≤ PF + PG := by
    have : sin θ ^ 2 * (IF + IG) ≤ sin θ ^ 2 * (PF + PG) := by nlinarith
    exact le_of_mul_le_mul_left this hs2
  have h1 : PF = IF := le_antisymm pF (by linarith)
  have h2 : PG = IG := le_antisymm pG (by linarith)
  have z1 := eF h1
  have z2 := eG h2
  rw [z1, z2] at heq
  linarith

/-- **The rigidity step of Theorem 19.6.2** at the cuts of a reference triple: a triple of
`L_θ` with `Q_θ = G(θ)` has `h_K ∘ α = h_{K*} ∘ α + v sin(θ − t)` and
`h_K ∘ β = h_{K*} ∘ β − v sin t` on `[0, θ]`. By Lemma 19.3.4 the first variation from the
reference triple is `≤ 0`; by Corollary 19.3.1 (concavity, Theorem 9.6.2) the second variation
is `≤ 0`; the values at both ends are `G(θ)`, so the second variation vanishes, and
Corollary 9.6.3 applies. -/
theorem cor963Ref_of : Cor963Ref θ φ := by
  intro K B D hP hQ
  have hP0 := hR.mem
  have hd := hR.firstVar K B D hP _ (hasDerivWithinAt_QθI_mix hθ1 hθ2 hP0 hP)
  have hge := triplesI_Qmix_ge hθ1 hθ2 hφ0 hφθ hP0 hP
  rw [hR.value] at hd hge
  rw [hQ] at hge
  have h0 : Qmix θ φ (Kstar θ) B0 D0 K B D =
      QθI θ φ (θ - φ) (Kstar θ) B0 D0 + QθI θ φ (θ - φ) K B D := by
    rw [hR.value, hQ]; linarith
  obtain ⟨v, hv⟩ := cor963I hθ1 hθ2 hφ0 hφθ hP0 hP h0
  refine ⟨v, fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hv t ht
  unfold dS at h1 h2
  exact ⟨by unfold Kstar at h1; linarith, by unfold Kstar at h2; linarith⟩

end Ref

/-- `RefCut θ φ` from `0 < φ < θ/2`, Proposition 19.5.9 at `φ`, and a reference triple at the
cuts `φ`, `θ − φ` (Lemmas 19.3.3 and 19.3.4). -/
theorem refCut_of (hθ1 : π / 2 < θ) (hθ2 : θ < π) (hφ0 : 0 < φ) (hφθ : φ < θ / 2)
    (h59 : Prop1959 θ φ) (hR : ∃ B D, RefTriple θ φ B D) : RefCut θ φ := by
  obtain ⟨B, D, hR⟩ := hR
  exact ⟨hφ0, hφθ, h59, cor1935_of hθ1 hθ2 hφ0 hφθ hR, cor963Ref_of hθ1 hθ2 hφ0 hφθ hR⟩

end AngledSofa.Obtuse.PatternI
