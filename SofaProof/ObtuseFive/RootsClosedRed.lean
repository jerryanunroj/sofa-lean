import SofaProof.ObtuseFive.RootEqs

/-!
# `RootsClosed` from two boundary exclusions (Section 16.4.2)

Section 16.4.3: "The Gerver solutions over `[π/2, θ₂]` form a compact set by the preceding bounds
and boundary exclusions."  We pass the two systems to limits of roots through the continuous
residuals of `RootEqs` and treat every edge of the two phase triangles:

* `φ = 0` (both types): the relaxed sign argument (`gerver_relaxed`, `obtuse_relaxed`) gives
  `u > 0`, while `f(0) = 1/s` gives `u = c / s² ≤ 0` (Section 16.4.2: "The phase equation
  excludes `φ = 0`");
* `ψ = θ / 2` for the Gerver type: the limit is a root of obtuse type on the interface;
* the corner `φ = ψ = θ / 2`: the quantitative bound `u ≤ 120 L²` gives `u = 0` in the limit,
  incompatible with `v ≥ 1` at `φ = θ / 2`;
* the diagonal `φ = ψ` (Lemma 16.4.2, second statement): the named statement `GerverDiagExcl`;
* the zero length `ψ = θ - φ` of the obtuse type: the quantitative bounds give `u = 0`, `v = 1`
  in the limit ("The regularized endpoint", Section 16.4.1), and the named statement
  `ZeroLengthExcl` says that the obtuse junction then fails below `θ₂` (there it is the
  three-phase residual `H₃(θ, 2)`, which vanishes only at `θ₂`).
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set Filter Topology
open AngledSofa.FivePhase

/-- **Lemma 16.4.2, second statement**: there is no Gerver match on the diagonal `φ = ψ`,
`0 < φ < θ / 2`. -/
def GerverDiagExcl : Prop :=
  ∀ θ ∈ Ico (π / 2) θ₂, ∀ φ lam, 0 < φ → φ < θ / 2 → ¬ gerverTypeMatch θ φ φ lam

/-- **"The regularized endpoint"** (Section 16.4.1): below `θ₂` the obtuse junction fails at
zero length when the middle arms start at `(U, V) = (0, 1)`, i.e. `f(φ) = τ`, `g(φ) = τ + s`
(the residual is `H₃(θ, 2)`, which vanishes only at `θ₂`). -/
def ZeroLengthExcl : Prop :=
  ∀ θ ∈ Ico (π / 2) θ₂, ∀ φ lam, 0 ≤ φ → φ ≤ θ / 2 → fI θ lam φ = tan (θ / 2) →
    gI θ lam φ = tan (θ / 2) + sin θ → ¬ junctionO θ φ (θ - φ) lam

/-! ## Two elementary contradictions -/

/-- At `φ = 0`, `u = c / s² ≤ 0`. -/
theorem Uf_edge_nonpos {θ lam : ℝ} (h : θ ∈ AngStrip) :
    (fI θ lam 0 - tan (θ / 2)) / sin θ ≤ 0 := by
  have hs := sin_pos_strip h
  obtain ⟨-, -, -, hc0, -⟩ := obtuse_trig h.1 h.2
  rw [tan_half_eq hs.ne', fI]
  simp only [cos_zero, sin_zero, mul_zero, add_zero]
  apply div_nonpos_of_nonpos_of_nonneg _ hs.le
  rw [show (1 + 1) / (2 * sin θ) - (1 - cos θ) / sin θ = cos θ / sin θ by field_simp; ring]
  exact div_nonpos_of_nonpos_of_nonneg hc0 hs.le

/-- At `φ = θ / 2` the arms satisfy `g(φ) < f(φ)`, so `u ≤ 0 ≤ v - 1` is impossible. -/
theorem corner_contra {θ lam : ℝ} (h : θ ∈ AngStrip)
    (hU : (fI θ lam (θ / 2) - tan (θ / 2)) / sin θ ≤ 0)
    (hV : 0 ≤ (gI θ lam (θ / 2) - tan (θ / 2)) / sin θ - 1) : False := by
  have hs := sin_pos_strip h
  obtain ⟨-, -, hc1, -, -⟩ := obtuse_trig h.1 h.2
  have h1 : fI θ lam (θ / 2) - tan (θ / 2) ≤ 0 := by
    have := (div_le_iff₀ hs).mp hU; linarith
  have h2 : sin θ ≤ gI θ lam (θ / 2) - tan (θ / 2) := by
    have : 1 ≤ (gI θ lam (θ / 2) - tan (θ / 2)) / sin θ := by linarith
    have := (le_div_iff₀ hs).mp this; linarith
  have key : gI θ lam (θ / 2) - fI θ lam (θ / 2) =
      -sin (θ / 2) / 2 - (1 + cos θ) * (1 + cos (θ / 2)) / (2 * sin θ) := by
    unfold gI fI
    rw [show θ - θ / 2 = θ / 2 by ring]
    ring
  have hsh : 0 < sin (θ / 2) :=
    sin_pos_of_pos_of_lt_pi (by linarith [pi_pos, h.1]) (by linarith [pi_pos, h.2])
  have hch : 0 < 1 + cos (θ / 2) := by linarith [cos_half_pos_strip h]
  have hpos : 0 < (1 + cos θ) * (1 + cos (θ / 2)) / (2 * sin θ) := by
    have : 0 < 1 + cos θ := by linarith
    positivity
  linarith

/-! ## The facts at the roots -/

/-- The Gerver-type roots on `[π/2, θ₂)`. -/
def SG : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Ico (π / 2) θ₂ ∧ GerverTypeRoot p.1 p.2.1 p.2.2.1 p.2.2.2}

/-- The obtuse-type roots on `[π/2, θ₂)`. -/
def SO : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Ico (π / 2) θ₂ ∧ ObtuseTypeRoot p.1 p.2.1 p.2.2.1 p.2.2.2}

theorem roots_set_eq :
    {p : ℝ × (ℝ × ℝ × ℝ) | p.1 ∈ Ico (π / 2) θ₂ ∧ obtuseTriple p.1 p.2} = SG ∪ SO := by
  ext p
  simp only [mem_ofPred_eq, mem_union, SG, SO, obtuseTriple]
  tauto

theorem SG_subset : SG ⊆ SQ := fun p hp => ⟨hp.1.1, hp.1.2.trans θ₂_lt_two_pi_div_three⟩

theorem SO_subset : SO ⊆ SQ := fun p hp => ⟨hp.1.1, hp.1.2.trans θ₂_lt_two_pi_div_three⟩

theorem SG_facts {p : ℝ × ℝ × ℝ × ℝ} (hp : p ∈ SG) :
    JG p = 0 ∧ MIG p = 0 ∧ MRG p = 0 ∧ 0 < Uf p ∧ 0 < Vf p ∧
      Uf p * 0.2 ≤ 24 * Lf p ^ 2 := by
  obtain ⟨θ, φ, ψ, lam⟩ := p
  obtain ⟨hθ, hφ, hφψ, hψ, hM⟩ := hp
  simp only at hθ hφ hφψ hψ hM
  have hθ₁ : θ < 2 * π / 3 := hθ.2.trans θ₂_lt_two_pi_div_three
  have hθ0 : 0 < θ := by linarith [pi_pos, hθ.1]
  have hπ : θ < π := by linarith [pi_pos]
  obtain ⟨-, hI, hR⟩ := (gerverTypeMatch_iff' hθ0 hπ hφ hφψ hψ).mp hM
  obtain ⟨e1, e2⟩ := moments_eq_split hφ.le hφψ.le hψ.le hM.1
  obtain ⟨a, b, c, -⟩ := gerver_relaxed hθ.1 hθ₁ hφ.le hφψ.le hψ hM.1 hI hR
  refine ⟨sub_eq_zero.mpr hM.1, e1 ▸ hI, e2 ▸ hR, a, b, c⟩

theorem SO_facts {p : ℝ × ℝ × ℝ × ℝ} (hp : p ∈ SO) :
    JOf p = 0 ∧ momentIO p.1 p.2.1 p.2.2.1 p.2.2.2 = 0 ∧ momentRO p.1 p.2.1 p.2.2.1 p.2.2.2 = 0 ∧
      0 < Uf p ∧ 0 < Vf p ∧ Uf p * 0.19 ≤ 24 * Lf p ^ 2 ∧
      Vf p ≤ 3 * Lf p + Uf p * (0.59 * Lf p) := by
  obtain ⟨θ, φ, ψ, lam⟩ := p
  obtain ⟨hθ, hφ, h1, h2, hM⟩ := hp
  simp only at hθ hφ h1 h2 hM
  have hθ₁ : θ < 2 * π / 3 := hθ.2.trans θ₂_lt_two_pi_div_three
  have hπ : θ < π := by linarith [pi_pos]
  obtain ⟨hJ, hI, hR⟩ :=
    (obtuseTypeMatch_iff hθ.1 hπ hφ.le (by linarith) h1 (by linarith)).mp hM
  obtain ⟨a, b, c, d⟩ := obtuse_relaxed hθ.1 hθ₁ hφ.le h1 h2 hI hR
  exact ⟨hJ, hI, hR, a, b, c, d⟩

/-- Inequalities pass to limits. -/
theorem le_of_mem_closure_on {A D : Set (ℝ × ℝ × ℝ × ℝ)} {F G : ℝ × ℝ × ℝ × ℝ → ℝ}
    {x : ℝ × ℝ × ℝ × ℝ} (hF : ContinuousOn F D) (hG : ContinuousOn G D) (hAD : A ⊆ D)
    (hxD : x ∈ D) (hx : x ∈ closure A) (h : ∀ a ∈ A, F a ≤ G a) : F x ≤ G x :=
  ContinuousWithinAt.closure_le hx ((hF x hxD).mono hAD) ((hG x hxD).mono hAD) h

theorem eq_zero_of_mem_closure_on {A D : Set (ℝ × ℝ × ℝ × ℝ)} {F : ℝ × ℝ × ℝ × ℝ → ℝ}
    {x : ℝ × ℝ × ℝ × ℝ} (hF : ContinuousOn F D) (hAD : A ⊆ D) (hxD : x ∈ D)
    (hx : x ∈ closure A) (h : ∀ a ∈ A, F a = 0) : F x = 0 :=
  le_antisymm (le_of_mem_closure_on hF continuousOn_const hAD hxD hx fun a ha => (h a ha).le)
    (le_of_mem_closure_on continuousOn_const hF hAD hxD hx fun a ha => (h a ha).ge)

/-! ## The reduction -/

set_option maxHeartbeats 1000000 in
/-- **`RootsClosed` from the two remaining boundary exclusions** (Sections 16.4.1–16.4.3). -/
theorem rootsClosed_of_excl (hD : GerverDiagExcl) (hZ : ZeroLengthExcl) : RootsClosed := by
  intro θ hθ c hc
  obtain ⟨φ, ψ, lam⟩ := c
  have hθ₁ : θ < 2 * π / 3 := hθ.2.trans θ₂_lt_two_pi_div_three
  have hθS : θ ∈ AngStrip := ⟨hθ.1, hθ₁⟩
  have hx : ((θ, φ, ψ, lam) : ℝ × ℝ × ℝ × ℝ) ∈ SQ := hθS
  have hπ : θ < π := by linarith [pi_pos]
  have hθ0 : 0 < θ := by linarith [pi_pos, hθ.1]
  have hs : sin θ ≠ 0 := (sin_pos_strip hθS).ne'
  have hUc : ContinuousOn Uf SQ := continuousOn_Uf
  have hVc : ContinuousOn Vf SQ := continuousOn_Vf
  have hLc : ContinuousOn Lf SQ := continuous_Lf.continuousOn
  rw [roots_set_eq, closure_union] at hc
  rcases hc with hG | hO
  · -- limits of Gerver-type roots
    have hcl : ((θ, φ, ψ, lam) : ℝ × ℝ × ℝ × ℝ) ∈
        {p : ℝ × ℝ × ℝ × ℝ | 0 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ p.1 / 2} := by
      refine closure_minimal (s := SG)
        (t := {p : ℝ × ℝ × ℝ × ℝ | 0 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ p.1 / 2})
        (fun p hp => ⟨hp.2.1.le, hp.2.2.1.le, hp.2.2.2.1.le⟩) ?_ hG
      have c1 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.1 := continuous_fst
      have c2 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.2.1 := by fun_prop
      have c3 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.1 := by fun_prop
      exact (isClosed_le continuous_const c2).inter ((isClosed_le c2 c3).inter
        (isClosed_le c3 (c1.div_const 2)))
    obtain ⟨h0, h1, h2⟩ := hcl
    simp only at h0 h1 h2
    have hJ := eq_zero_of_mem_closure_on continuousOn_JG SG_subset hx hG
      fun a ha => (SG_facts ha).1
    have hI := eq_zero_of_mem_closure_on continuousOn_MIG SG_subset hx hG
      fun a ha => (SG_facts ha).2.1
    have hR := eq_zero_of_mem_closure_on continuousOn_MRG SG_subset hx hG
      fun a ha => (SG_facts ha).2.2.1
    have hU0 := le_of_mem_closure_on continuousOn_const hUc SG_subset hx hG
      fun a ha => (SG_facts ha).2.2.2.1.le
    have hV0 := le_of_mem_closure_on continuousOn_const hVc SG_subset hx hG
      fun a ha => (SG_facts ha).2.2.2.2.1.le
    have hUL := le_of_mem_closure_on (F := fun p => Uf p * 0.2) (G := fun p => 24 * Lf p ^ 2)
      (by fun_prop) (by fun_prop) SG_subset hx hG fun a ha => (SG_facts ha).2.2.2.2.2
    simp only [Uf, Vf, Lf, JG] at hU0 hV0 hUL hJ
    rcases h1.lt_or_eq with hφψ | hφψ
    rotate_left
    · -- the diagonal and the corner
      subst hφψ
      rcases h2.lt_or_eq with hψ | hψ
      · rcases h0.lt_or_eq with hφ | hφ
        · exfalso
          have hJ' : fIV θ φ φ lam (θ - φ) = gI θ lam φ := sub_eq_zero.mp hJ
          obtain ⟨e1, e2⟩ := moments_eq_split h0 le_rfl h2 hJ'
          refine hD θ hθ φ lam hφ hψ ⟨hJ', ?_⟩
          exact (matching_iff hs (by linarith) (continuous_fivePhaseArm le_rfl (by linarith) hJ')).mpr
            ⟨e1 ▸ hI, e2 ▸ hR⟩
        · exfalso
          subst hφ
          have hJ' : fIV θ 0 0 lam (θ - 0) = gI θ lam 0 := sub_eq_zero.mp hJ
          obtain ⟨e1, e2⟩ := moments_eq_split le_rfl le_rfl h2 hJ'
          obtain ⟨hu, -⟩ := gerver_relaxed hθ.1 hθ₁ le_rfl le_rfl hψ hJ' (e1 ▸ hI) (e2 ▸ hR)
          linarith [Uf_edge_nonpos (lam := lam) hθS]
      · exfalso
        subst hψ
        have hL : θ - θ / 2 - θ / 2 = 0 := by ring
        rw [hL] at hUL
        exact corner_contra hθS (by nlinarith) hV0
    · have hJ' : fIV θ φ ψ lam (θ - φ) = gI θ lam φ := sub_eq_zero.mp hJ
      obtain ⟨e1, e2⟩ := moments_eq_split h0 h1 h2 hJ'
      have hM : innerCorner θ (fivePhaseArm θ φ ψ lam) φ =
          tailB θ (fivePhaseArm θ φ ψ lam) (θ - ψ) :=
        (matching_iff hs (by linarith) (continuous_fivePhaseArm h1 (by linarith) hJ')).mpr
          ⟨e1 ▸ hI, e2 ▸ hR⟩
      rcases h2.lt_or_eq with hψ | hψ
      · rcases h0.lt_or_eq with hφ | hφ
        · exact Or.inl ⟨hφ, hφψ, hψ, hJ', hM⟩
        · exfalso
          subst hφ
          obtain ⟨hu, -⟩ := gerver_relaxed hθ.1 hθ₁ le_rfl h1 hψ hJ' (e1 ▸ hI) (e2 ▸ hR)
          linarith [Uf_edge_nonpos (lam := lam) hθS]
      · subst hψ
        have hO' := (gerverTypeMatch_half_iff hs).mp ⟨hJ', hM⟩
        rcases h0.lt_or_eq with hφ | hφ
        · exact Or.inr ⟨hφ, le_rfl, by linarith, hO'⟩
        · exfalso
          subst hφ
          obtain ⟨-, hI', hR'⟩ :=
            (obtuseTypeMatch_iff hθ.1 hπ le_rfl (by linarith) le_rfl (by linarith)).mp hO'
          obtain ⟨hu, -⟩ := obtuse_relaxed hθ.1 hθ₁ le_rfl le_rfl (by linarith) hI' hR'
          linarith [Uf_edge_nonpos (lam := lam) hθS]
  · -- limits of obtuse-type roots
    have hcl : ((θ, φ, ψ, lam) : ℝ × ℝ × ℝ × ℝ) ∈
        {p : ℝ × ℝ × ℝ × ℝ | 0 ≤ p.2.1 ∧ p.1 / 2 ≤ p.2.2.1 ∧ p.2.2.1 ≤ p.1 - p.2.1} := by
      refine closure_minimal (s := SO)
        (t := {p : ℝ × ℝ × ℝ × ℝ | 0 ≤ p.2.1 ∧ p.1 / 2 ≤ p.2.2.1 ∧ p.2.2.1 ≤ p.1 - p.2.1})
        (fun p hp => ⟨hp.2.1.le, hp.2.2.1, hp.2.2.2.1.le⟩) ?_ hO
      have c1 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.1 := continuous_fst
      have c2 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.2.1 := by fun_prop
      have c3 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.1 := by fun_prop
      exact (isClosed_le continuous_const c2).inter ((isClosed_le (c1.div_const 2) c3).inter
        (isClosed_le c3 (c1.sub c2)))
    obtain ⟨h0, h1, h2⟩ := hcl
    simp only at h0 h1 h2
    have hJ := eq_zero_of_mem_closure_on continuousOn_JOf SO_subset hx hO
      fun a ha => (SO_facts ha).1
    have hI := eq_zero_of_mem_closure_on continuousOn_MIOf SO_subset hx hO
      fun a ha => (SO_facts ha).2.1
    have hR := eq_zero_of_mem_closure_on continuousOn_MROf SO_subset hx hO
      fun a ha => (SO_facts ha).2.2.1
    have hU0 := le_of_mem_closure_on continuousOn_const hUc SO_subset hx hO
      fun a ha => (SO_facts ha).2.2.2.1.le
    have hV0 := le_of_mem_closure_on continuousOn_const hVc SO_subset hx hO
      fun a ha => (SO_facts ha).2.2.2.2.1.le
    have hUL := le_of_mem_closure_on (F := fun p => Uf p * 0.19) (G := fun p => 24 * Lf p ^ 2)
      (by fun_prop) (by fun_prop) SO_subset hx hO fun a ha => (SO_facts ha).2.2.2.2.2.1
    have hVL := le_of_mem_closure_on (F := Vf)
      (G := fun p => 3 * Lf p + Uf p * (0.59 * Lf p))
      hVc (by fun_prop) SO_subset hx hO fun a ha => (SO_facts ha).2.2.2.2.2.2
    simp only [Uf, Vf, Lf] at hU0 hV0 hUL hVL
    simp only at hI hR
    rcases h2.lt_or_eq with hψ | hψ
    · rcases h0.lt_or_eq with hφ | hφ
      · exact Or.inr ⟨hφ, h1, hψ, (obtuseTypeMatch_iff hθ.1 hπ hφ.le (by linarith) h1
          (by linarith)).mpr ⟨hJ, hI, hR⟩⟩
      · exfalso
        subst hφ
        obtain ⟨hu, -⟩ := obtuse_relaxed hθ.1 hθ₁ le_rfl h1 hψ hI hR
        linarith [Uf_edge_nonpos (lam := lam) hθS]
    · exfalso
      subst hψ
      have hL : θ - (θ - φ) - φ = 0 := by ring
      rw [hL] at hUL hVL
      have hU : (fI θ lam φ - tan (θ / 2)) / sin θ = 0 := by nlinarith
      have hV : (gI θ lam φ - tan (θ / 2)) / sin θ - 1 = 0 := by nlinarith
      have hf : fI θ lam φ = tan (θ / 2) := by
        rw [div_eq_zero_iff] at hU
        rcases hU with h | h
        · linarith
        · exact absurd h hs
      have hg : gI θ lam φ = tan (θ / 2) + sin θ := by
        have : (gI θ lam φ - tan (θ / 2)) / sin θ = 1 := by linarith
        rw [div_eq_one_iff_eq hs] at this
        linarith
      exact hZ θ hθ φ lam h0 (by linarith) hf hg hJ

end AngledSofa.ObtuseFive
