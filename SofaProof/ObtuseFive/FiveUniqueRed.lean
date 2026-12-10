import SofaProof.ObtuseFive.RootsClosedRed
import SofaProof.ObtuseFive.LamBound
import SofaProof.PhiStar

/-!
# `FiveUnique` by continuation from the right angle (Section 16.4.3)

Section 16.4.3, "Counting the solutions": the solutions over `[π/2, θ₂)` form a compact set,
each solution continues uniquely by the implicit function theorem (simplicity, Lemma 16.4.2,
and the pivots of Section 16.4.1; across the interface, "Regularity at the switch"), and any
additional solutions would have a limit in the same fiber. Hence the number of solutions is
locally constant in the angle, and it is one at `π/2` ("The length at the right angle").

We prove this counting argument. Its inputs are
* `LocalBranch`: the conclusion of the implicit function theorem at every root;
* `NoObtuseAtRightAngle`: at `π/2` there is no obtuse-type root, so the roots at `π/2` are the
  acute roots counted by `AcuteParameters`;
* `RootsClosed` (reduced in `RootsClosedRed.lean`) and `LamBoundsWeak` (proved in
  `LamBound.lean`), which give compactness.
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set Filter Topology

/-- **The implicit function theorem at every root** (Section 16.4.3, "Counting the solutions",
using Lemma 16.4.2 for Gerver roots, the pivots of Section 16.4.1 for obtuse-type roots, and
"Regularity at the switch" on the interface `ψ = θ / 2`): near a root `c₀` at `θ₀` the roots
are unique, and every nearby angle of `[π/2, θ₂)` has a root near `c₀`. -/
def LocalBranch : Prop :=
  ∀ θ₀ ∈ Ico (π / 2) θ₂, ∀ c₀, obtuseTriple θ₀ c₀ →
    ∃ r > 0,
      (∀ θ ∈ Ico (π / 2) θ₂, |θ - θ₀| < r → ∀ c c', obtuseTriple θ c → obtuseTriple θ c' →
        dist c c₀ < r → dist c' c₀ < r → c = c') ∧
      ∀ ε > 0, ∀ᶠ θ in 𝓝 θ₀, θ ∈ Ico (π / 2) θ₂ → ∃ c, obtuseTriple θ c ∧ dist c c₀ < ε

/-- **No obtuse-type root at the right angle** (Section 16.4.3, "The length at the right
angle": the interface is excluded by `Δ_*(0) < 0`; by Lemma 16.4.1 the obtuse excess `S`
increases in the length and has the sign of `Δ_*` at `M`). -/
def NoObtuseAtRightAngle : Prop := ∀ φ ψ lam, ¬ ObtuseTypeRoot (π / 2) φ ψ lam

/-- The compact box containing every root over `[π/2, θ₂)`. -/
def rootBox : Set (ℝ × ℝ × ℝ) := Icc 0 π ×ˢ (Icc 0 π ×ˢ Icc (-2) 3000)

theorem isCompact_rootBox : IsCompact rootBox :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem root_mem_rootBox {θ : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂) {c : ℝ × ℝ × ℝ}
    (hc : obtuseTriple θ c) : c ∈ rootBox := by
  obtain ⟨h1, h2, h3, h4⟩ := obtuseTriple_bounds hc
  have hπ : θ < π := hθ.2.trans θ₂_lt_pi'
  obtain ⟨l1, l2⟩ := lamBoundsWeak θ hθ c hc
  exact ⟨⟨h1.le, by linarith⟩, ⟨h3.le, by linarith⟩, ⟨l1, l2⟩⟩

/-- **Compactness** (Section 16.4.3): if no root at `θ₀` lies in a closed set `F`, then no root
at a nearby angle lies in `F`. -/
theorem eventually_no_root_in (hC : RootsClosed) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ico (π / 2) θ₂)
    {F : Set (ℝ × ℝ × ℝ)} (hF : IsClosed F) (hno : ∀ c ∈ F, ¬ obtuseTriple θ₀ c) :
    ∀ᶠ θ in 𝓝 θ₀, θ ∈ Ico (π / 2) θ₂ → ∀ c ∈ F, ¬ obtuseTriple θ c := by
  set R : Set (ℝ × (ℝ × ℝ × ℝ)) := {p | p.1 ∈ Ico (π / 2) θ₂ ∧ obtuseTriple p.1 p.2} with hR
  set T : Set (ℝ × (ℝ × ℝ × ℝ)) := closure R ∩ (Icc (π / 2) θ₂ ×ˢ (rootBox ∩ F)) with hT
  have hTc : IsCompact T :=
    (isCompact_Icc.prod (isCompact_rootBox.inter_right hF)).inter_left isClosed_closure
  have hP : IsClosed (Prod.fst '' T) := (hTc.image continuous_fst).isClosed
  have hθ₀P : θ₀ ∉ Prod.fst '' T := by
    rintro ⟨⟨θ, c⟩, ⟨hcl, -, -, hcF⟩, rfl⟩
    exact hno c hcF (hC θ hθ₀ c hcl)
  filter_upwards [hP.isOpen_compl.mem_nhds hθ₀P] with θ hθ hθI c hcF hr
  exact hθ ⟨(θ, c), ⟨subset_closure ⟨hθI, hr⟩, ⟨hθI.1, hθI.2.le⟩,
    root_mem_rootBox hθI hr, hcF⟩, rfl⟩

/-- A unique root continues to a unique root at nearby angles. -/
theorem eventually_unique (hB : LocalBranch) (hC : RootsClosed) {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Ico (π / 2) θ₂) (hU : ∃! c, obtuseTriple θ₀ c) :
    ∀ᶠ θ in 𝓝 θ₀, θ ∈ Ico (π / 2) θ₂ → ∃! c, obtuseTriple θ c := by
  obtain ⟨c₀, h₀, hu₀⟩ := hU
  obtain ⟨r, hr, hloc, hex⟩ := hB θ₀ hθ₀ c₀ h₀
  have hFc : IsClosed {c : ℝ × ℝ × ℝ | r ≤ dist c c₀} :=
    isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hfar := eventually_no_root_in hC hθ₀ hFc fun c hc hrc => by
    rw [hu₀ c hrc, mem_ofPred_eq, dist_self] at hc
    linarith
  have hnear : ∀ᶠ θ in 𝓝 θ₀, |θ - θ₀| < r := by
    have := Metric.ball_mem_nhds θ₀ hr
    filter_upwards [this] with θ hθ
    rwa [Metric.mem_ball, Real.dist_eq] at hθ
  filter_upwards [hfar, hnear, hex r hr] with θ hf hn he hθI
  obtain ⟨c, hc, hcd⟩ := he hθI
  refine ⟨c, hc, fun c' hc' => ?_⟩
  have hd : dist c' c₀ < r := by
    by_contra h
    exact hf hθI c' (not_lt.mp h) hc'
  exact hloc θ hθI hn c' c hc' hc hd hcd

/-- A failure of uniqueness persists at nearby angles. -/
theorem eventually_not_unique (hB : LocalBranch) (hC : RootsClosed) {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Ico (π / 2) θ₂) (hU : ¬ ∃! c, obtuseTriple θ₀ c) :
    ∀ᶠ θ in 𝓝 θ₀, θ ∈ Ico (π / 2) θ₂ → ¬ ∃! c, obtuseTriple θ c := by
  by_cases hE : ∃ c, obtuseTriple θ₀ c
  · obtain ⟨c₀, h₀⟩ := hE
    have : ∃ c₁, obtuseTriple θ₀ c₁ ∧ c₁ ≠ c₀ := by
      by_contra h
      push Not at h
      exact hU ⟨c₀, h₀, h⟩
    obtain ⟨c₁, h₁, hne⟩ := this
    have hε : 0 < dist c₁ c₀ / 2 := half_pos (dist_pos.mpr hne)
    obtain ⟨-, -, -, hex₀⟩ := hB θ₀ hθ₀ c₀ h₀
    obtain ⟨-, -, -, hex₁⟩ := hB θ₀ hθ₀ c₁ h₁
    filter_upwards [hex₀ _ hε, hex₁ _ hε] with θ e₀ e₁ hθI hu
    obtain ⟨a, ha, had⟩ := e₀ hθI
    obtain ⟨b, hb, hbd⟩ := e₁ hθI
    have hab : a = b := hu.unique ha hb
    subst hab
    have := dist_triangle_left c₁ c₀ a
    linarith
  · push Not at hE
    filter_upwards [eventually_no_root_in hC hθ₀ isClosed_univ fun c _ => hE c] with θ h hθI hu
    obtain ⟨c, hc, -⟩ := hu
    exact h hθI c (mem_univ c) hc

/-- **Theorem 13.6.3(b)** (Section 16.4.3, "Counting the solutions"), from the implicit function
theorem at every root, compactness, and the count at the right angle. -/
theorem fiveUnique_of (hA : AcuteParameters) (hN : NoObtuseAtRightAngle) (hB : LocalBranch)
    (hC : RootsClosed) : FiveUnique := by
  set I := Ico (π / 2) θ₂ with hI
  have : PreconnectedSpace I := Subtype.preconnectedSpace isPreconnected_Ico
  set f : I → Prop := fun x => ∃! c, obtuseTriple x c with hf
  have hlc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    rw [nhds_subtype_eq_comap, Filter.eventually_comap]
    by_cases hx : f x
    · filter_upwards [eventually_unique hB hC x.2 hx] with θ hθ y hy
      subst hy
      exact propext ⟨fun _ => hx, fun _ => hθ y.2⟩
    · filter_upwards [eventually_not_unique hB hC x.2 hx] with θ hθ y hy
      subst hy
      exact propext ⟨fun h => absurd h (hθ y.2), fun h => absurd h hx⟩
  have h0 : f ⟨π / 2, pi_div_two_mem⟩ := by
    obtain ⟨c₀, h₀, hu⟩ := hA.fiveUnique (π / 2) φStar_lt_pi_div_two' le_rfl
    refine ⟨c₀, Or.inl h₀, fun c hc => ?_⟩
    rcases hc with hG | hO
    · exact hu c hG
    · exact absurd hO (hN _ _ _)
  intro θ hθ
  have := hlc.apply_eq_of_preconnectedSpace ⟨θ, hθ⟩ ⟨π / 2, pi_div_two_mem⟩
  have hfθ : f ⟨θ, hθ⟩ := this ▸ h0
  exact hfθ

end AngledSofa.ObtuseFive
