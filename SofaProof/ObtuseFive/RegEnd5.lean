import SofaProof.ObtuseFive.RegEnd4

/-!
# Five-phase roots near the zero-length point: `RegularizedEndθ₂`

The sign argument closing Section 16.4.1 at `θ₂`. Let `G(θ, L) = J_O((θ, L), ψ(θ, L))` with the
implicit function `ψ` of `RegEnd4.lean`.

* On the zero-length slice the two moment equations force `f = τ`, `g = τ + s`, hence
  `F₂(θ, φ) = 0`, `φ = t₂(θ)` and `G(θ, 0) = -s Γ₂(θ) > 0` for `π/2 < θ < θ₂`
  (`G_zero_pos`, from `Γ₂ < 0` there).
* Along `θ = θ₂` the derivative at `L = 0` is negative (`dJ_neg`), so `G(θ₂, L₁) < 0` for some
  small `L₁ > 0`, and then `G(θ, L₁) < 0` for `θ` near `θ₂`.
* For `θ < θ₂` near `θ₂` the intermediate value theorem gives a zero `L ∈ (0, L₁)` of
  `G(θ, ·)`. The point `(φ, θ - φ - L, λ)` with `(φ, λ) = ψ(θ, L)` lies in the obtuse region,
  solves the three equations (`I = L² · I/L² = 0`, `R = 0`, `J_O = 0`), hence is an obtuse
  triple, and is close to `endX`.
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set Filter Topology AngledSofa.FivePhase AngledSofa.ThreePhaseMatch

local notation "Q" => (ℝ × ℝ) × (ℝ × ℝ)
local notation "E3" => ℝ × ℝ × ℝ

/-- The junction along the implicit function. -/
def GJ (p : ℝ × ℝ) : ℝ := jq (p, ψ p)

/-- The candidate triple `(φ, θ - φ - L, λ)` with `(φ, λ) = ψ(θ, L)`. -/
def cOf (p : ℝ × ℝ) : E3 := ((ψ p).1, p.1 - (ψ p).1 - p.2, (ψ p).2)

theorem cOf_base : cOf (θ₂, 0) = ObtuseMono.endX := by
  unfold cOf; rw [ψ_self, sub_zero]; rfl

theorem ψ_contAt : ContinuousAt ψ (θ₂, 0) := ψ_diff.continuousAt

/-- The good properties near `(θ₂, 0)`. -/
def Good (ε : ℝ) (p : ℝ × ℝ) : Prop :=
  Mreg (p, ψ p) = 0 ∧ ContinuousAt GJ p ∧ p.1 ∈ AngW ∧ 0 < (ψ p).1 ∧
    (ψ p).1 + p.2 < p.1 / 2 ∧ dist (cOf p) ObtuseMono.endX < ε

theorem eventually_good {ε : ℝ} (hε : 0 < ε) : ∀ᶠ p in 𝓝 ((θ₂, 0) : ℝ × ℝ), Good ε p := by
  have hW : ∀ᶠ p in 𝓝 ((θ₂, 0) : ℝ × ℝ), p.1 ∈ AngW :=
    continuousAt_fst.preimage_mem_nhds (isOpen_Ioo.mem_nhds θ₂_mem_W)
  have hc := ψ_contAt
  have h1 : ∀ᶠ p in 𝓝 ((θ₂, 0) : ℝ × ℝ), 0 < (ψ p).1 :=
    continuousAt_const.eventually_lt (continuousAt_fst.comp hc) (by
      show 0 < (ψ (θ₂, 0)).1; rw [ψ_self]; exact t₂_pos)
  have h2 : ∀ᶠ p in 𝓝 ((θ₂, 0) : ℝ × ℝ), (ψ p).1 + p.2 < p.1 / 2 :=
    ((continuousAt_fst.comp hc).add continuousAt_snd).eventually_lt
      (continuousAt_fst.div_const (2 : ℝ) : ContinuousAt (fun p : ℝ × ℝ => p.1 / 2) (θ₂, 0)) (by
        show (ψ (θ₂, 0)).1 + 0 < θ₂ / 2; rw [ψ_self, add_zero]; exact t₂_lt_half)
  have hcO : ContinuousAt cOf (θ₂, 0) := by
    unfold cOf
    exact (continuousAt_fst.comp hc).prodMk
      (((continuousAt_fst.sub (continuousAt_fst.comp hc)).sub continuousAt_snd).prodMk
        (continuousAt_snd.comp hc))
  have h3 : ∀ᶠ p in 𝓝 ((θ₂, 0) : ℝ × ℝ), dist (cOf p) ObtuseMono.endX < ε := by
    have := hcO.tendsto
    rw [cOf_base] at this
    exact this.eventually (Metric.ball_mem_nhds _ hε)
  filter_upwards [ψ_eq, ψ_cd, hW, h1, h2, h3] with p hM hcd hp hp1 hp2 hp3
  refine ⟨hM, ?_, hp, hp1, hp2, hp3⟩
  have hjq : ContinuousAt jq (p, ψ p) :=
    cd_jq.continuousOn.continuousAt (isOpen_UQ.mem_nhds hp)
  exact ContinuousAt.comp (f := fun p => (p, ψ p)) hjq (continuousAt_id.prodMk hcd.continuousAt)

/-- The zero-length sign: `G(θ, 0) = -s Γ₂(θ) > 0` for `π/2 < θ < θ₂`. -/
theorem G_zero_pos {ε θ : ℝ} (hθ : θ ∈ Ioo (π / 2) θ₂) (hg : Good ε (θ, 0)) : 0 < GJ (θ, 0) := by
  obtain ⟨hM, -, hW, hp1, hp2, -⟩ := hg
  unfold GJ
  rcases hψ : ψ (θ, 0) with ⟨φ, lam⟩
  rw [hψ] at hM hp1 hp2
  simp only at hp1 hp2
  have hs := (sin_pos_W hW).ne'
  have hch := (cos_half_pos_W hW).ne'
  have hI : MIreg ((θ, 0), (φ, lam)) = 0 := congrArg Prod.fst hM
  have hR : MRreg ((θ, 0), (φ, lam)) = 0 := congrArg Prod.snd hM
  rw [MIreg_zero] at hI
  rw [MRreg_zero] at hR
  have hf : fI θ lam φ = tan (θ / 2) := by linarith
  have hg : gI θ lam φ = tan (θ / 2) + sin θ := by
    field_simp at hI; linarith
  have hθπ : θ < π := hθ.2.trans θ₂_lt_pi'
  have hφ := eq_tTwo hθ.1 hθπ hp1.le (by linarith) (F₂_eq_zero_of_uv hs hch hf hg)
  rw [jq_zero_uv hs hf hg, hφ]
  have hΓ := Γ₂_neg_of_lt hθ.1 hθ.2
  unfold Γ₂ at hΓ
  have := sin_pos_W hW
  nlinarith

/-- `G(θ₂, L) < 0` for small `L > 0`. -/
theorem G_line_neg : ∀ᶠ L in 𝓝[>] (0 : ℝ), GJ (θ₂, L) < 0 := by
  have h := hasDerivAt_iff_tendsto_slope.mp hasDerivAt_Jline
  have h' := (h.mono_left (nhdsGT_le_nhdsNE 0)).eventually_lt_const dJ_neg
  filter_upwards [h', self_mem_nhdsWithin] with L hL hL0
  rw [slope_def_field] at hL
  have e0 : jq (γ 0) = 0 := by rw [γ_zero]; exact jq_base
  rw [e0, sub_zero, sub_zero] at hL
  have hpos : (0 : ℝ) < L := hL0
  show jq (γ L) < 0
  by_contra hn
  push Not at hn
  have := div_nonneg hn hpos.le
  linarith

theorem regularizedEndθ₂ : RegularizedEndθ₂ := by
  intro ε hε
  obtain ⟨r, hr, hbox⟩ := Metric.eventually_nhds_iff.mp (eventually_good hε)
  have hbox' : ∀ θ L : ℝ, |θ - θ₂| < r → |L| < r → Good ε (θ, L) := by
    intro θ L h1 h2
    apply hbox
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt h1 h2
  -- choose `L₁ ∈ (0, r)` with `G(θ₂, L₁) < 0`
  obtain ⟨L₁, hL₁, hL₁0, hL₁r⟩ : ∃ L, GJ (θ₂, L) < 0 ∧ 0 < L ∧ L < r := by
    obtain ⟨L, h1, h2⟩ := (G_line_neg.and
      (show ∀ᶠ L in 𝓝[>] (0 : ℝ), L ∈ Ioo 0 r from Ioo_mem_nhdsGT hr)).exists
    exact ⟨L, h1, h2.1, h2.2⟩
  have hgood₁ : Good ε (θ₂, L₁) := hbox' _ _ (by simpa using hr) (by rwa [abs_of_pos hL₁0])
  have hcont₁ : ContinuousAt (fun θ => GJ (θ, L₁)) θ₂ :=
    ContinuousAt.comp (f := fun θ : ℝ => ((θ, L₁) : ℝ × ℝ)) hgood₁.2.1
      (continuousAt_id.prodMk continuousAt_const)
  have hneg : ∀ᶠ θ in 𝓝 θ₂, GJ (θ, L₁) < 0 :=
    hcont₁.eventually_lt continuousAt_const hL₁
  have hnear : ∀ᶠ θ in 𝓝 θ₂, |θ - θ₂| < r := by
    have := Metric.ball_mem_nhds θ₂ hr
    filter_upwards [this] with θ hθ
    rwa [Metric.mem_ball, Real.dist_eq] at hθ
  filter_upwards [eventually_Ioo, nhdsWithin_le_nhds hneg, nhdsWithin_le_nhds hnear] with
    θ hθ hθneg hθr
  have hgood : ∀ L ∈ Icc 0 L₁, Good ε (θ, L) := fun L hL =>
    hbox' θ L hθr (by rw [abs_of_nonneg hL.1]; linarith [hL.2])
  -- the intermediate value theorem on `[0, L₁]`
  have hco : ContinuousOn (fun L => GJ (θ, L)) (Icc 0 L₁) := fun L hL =>
    (ContinuousAt.comp (f := fun L : ℝ => ((θ, L) : ℝ × ℝ)) (hgood L hL).2.1
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have h0 := G_zero_pos hθ (hgood 0 ⟨le_rfl, hL₁0.le⟩)
  obtain ⟨L, hL, hL0⟩ := intermediate_value_Icc' hL₁0.le hco ⟨hθneg.le, h0.le⟩
  have hLpos : 0 < L := by
    rcases hL.1.lt_or_eq with h | h
    · exact h
    · subst h; simp only at hL0; linarith
  obtain ⟨hM, -, hW, hp1, hp2, hdist⟩ := hgood L hL
  refine ⟨cOf (θ, L), ?_, hdist⟩
  have hΩ : (θ, cOf (θ, L)) ∈ ΩO := by
    refine ⟨hp1, ?_, ?_⟩
    · show θ / 2 < θ - (ψ (θ, L)).1 - L
      simp only at hp2; linarith
    · show θ - (ψ (θ, L)).1 - L < θ - (ψ (θ, L)).1
      linarith
  rw [obtuseTriple_iff_O ⟨hθ.1.le, hθ.2⟩ hΩ, phiO_eq_zero_iff]
  simp only [GJ] at hL0
  unfold cOf
  rcases hψ : ψ (θ, L) with ⟨φ, lam⟩
  rw [hψ] at hM hL0
  simp only
  refine ⟨hL0, ?_, congrArg Prod.snd hM⟩
  rw [momentIO_eq, show MIreg ((θ, L), (φ, lam)) = 0 from congrArg Prod.fst hM, mul_zero]

end AngledSofa.ObtuseFive
