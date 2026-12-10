import SofaProof.Acute.PolyGraph
import SofaProof.Acute.CapNiche

/-!
# Theorem 6.4.1: the polyline

**Theorem 6.4.1** (Polyline), `thm641`: for a polygon cap `K ∈ K_Θ` and
`X = ⋃_{t ∈ Θ} W_K(t)` (`wedgeUnion`), so that `N_Θ(K) = Υ ∩ X`, the set `Υ ∖ X` is closed in the
direction `(0, 1)`, and its boundary is the union of three disjoint pieces, from left to right:
the open ray of `∂Υ` left of `V_L`, the polyline `p_K` from `V_L` to `V_R` (`polylineK`), and
the open ray of `{y = 0}` right of `V_R`.

The proof follows the paper. `Υ ∖ X` is the epigraph of
`ϕ = max(max_{φ ∈ Φ} f_φ, max_{t ∈ Θ} min(f_{α(t)}, f_{β(t)}))` (`fan_diff_eq`), where `f_φ` is
the line `ℓ(φ, h_K(φ) − 1)` as a graph (`lineFn`); the frontier of the epigraph of a continuous
function is its graph (`frontier_epigraph`). By Lemma 5.5.1 (`IsCapθ.cornerL_lt`,
`IsCapθ.lt_cornerR`), no wedge reaches above the fan floor outside `[(V_L)₁, (V_R)₁]`
(`roofR_le_floorF`), so `ϕ` is the floor of `Υ` there. Piecewise linearity: away from the
finitely many crossings of the defining lines (`Acute.tieAllθ`), `ϕ` follows a single line,
and by connectedness it follows one line between consecutive break points
(`eq_one_of_select`, `polyline_pieces`).

We use the graph objects of `Acute/PolyGraph.lean` (`floorFθ`, `roofRθ`). The polyline is the
graph of `ϕ = polyRoof` over `[(V_L)₁, (V_R)₁]`, and its segments are the pieces between
consecutive points of a finite set `T` of break points. The lengths `τ_K(φ)` of
Definition 6.4.2 remain defined through Lemma 6.4.3 (`Acute.tauθ`), as before.
-/

noncomputable section

open Real Set Filter Topology Sofa
open scoped RealInnerProductSpace

namespace AngledSofa.Paper.T641

/-! ## Two general facts about graphs -/

/-- The frontier of the epigraph `{p | g(p₁) ≤ p₂}` of a continuous function is its graph. -/
theorem frontier_epigraph {g : ℝ → ℝ} (hg : Continuous g) :
    frontier {p : ℝ² | g (p 0) ≤ p 1} = {p | p 1 = g (p 0)} := by
  have hc0 : Continuous fun p : ℝ² => p 0 := by fun_prop
  have hc1 : Continuous fun p : ℝ² => p 1 := by fun_prop
  apply Subset.antisymm
  · intro p hp
    exact (frontier_le_subset_eq (hg.comp hc0) hc1 hp).symm
  · intro p hp
    rw [mem_ofPred_eq] at hp
    refine ⟨subset_closure (show g (p 0) ≤ p 1 from hp.ge), fun hpi => ?_⟩
    have hcurve : Tendsto (fun r : ℝ => p - r • !₂[(0 : ℝ), 1]) (𝓝 0) (𝓝 p) := by
      have : Continuous fun r : ℝ => p - r • !₂[(0 : ℝ), 1] := by fun_prop
      simpa using this.tendsto 0
    have hev := hcurve.eventually (mem_interior_iff_mem_nhds.1 hpi)
    obtain ⟨r, hr, hr0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have e0 : (p - r • !₂[(0 : ℝ), 1]) 0 = p 0 := by simp
    have e1 : (p - r • !₂[(0 : ℝ), 1]) 1 = p 1 - r := by simp
    rw [e0, e1] at hr
    have : (0 : ℝ) < r := hr0
    linarith

/-- A continuous function that at every point takes the value of one of finitely many continuous
functions, which are pairwise distinct at every point of `(a, b)`, agrees with a single one of
them on `[a, b]`. -/
theorem eq_one_of_select {F : Finset ℝ} {L : ℝ → ℝ → ℝ} (hL : ∀ s ∈ F, Continuous (L s))
    {g : ℝ → ℝ} (hg : Continuous g) (hsel : ∀ x, ∃ s ∈ F, g x = L s x) {a b : ℝ} (hab : a < b)
    (hdist : ∀ x ∈ Ioo a b, ∀ s ∈ F, ∀ s' ∈ F, s ≠ s' → L s x ≠ L s' x) :
    ∃ s ∈ F, ∀ x ∈ Icc a b, g x = L s x := by
  -- locally, the selected function does not change
  have hloc : ∀ x ∈ Ioo a b, ∀ s ∈ F, g x = L s x → ∀ᶠ y in 𝓝 x, g y = L s y := by
    intro x hx s hs hgs
    have hne : ∀ s' ∈ F, s' ≠ s → ∀ᶠ y in 𝓝 x, L s' y ≠ g y := by
      intro s' hs' hss
      have : L s' x ≠ g x := by rw [hgs]; exact hdist x hx s' hs' s hs hss
      exact ((hL s' hs').continuousAt.prodMk hg.continuousAt).eventually
        (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds this)
    have hall : ∀ᶠ y in 𝓝 x, ∀ s' ∈ F, s' ≠ s → L s' y ≠ g y :=
      (Filter.eventually_all_finset F).2 fun s' hs' => by
        by_cases h : s' = s
        · exact Eventually.of_forall fun _ hn => absurd h hn
        · exact (hne s' hs' h).mono fun y hy _ => hy
    filter_upwards [hall] with y hy
    obtain ⟨s'', hs'', he⟩ := hsel y
    by_cases h : s'' = s
    · rw [he, h]
    · exact absurd he.symm (hy s'' hs'' h)
  set m := (a + b) / 2
  have hm : m ∈ Ioo a b := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  obtain ⟨s0, hs0, hgm⟩ := hsel m
  refine ⟨s0, hs0, ?_⟩
  set U : ℝ → Set ℝ := fun s => {x | ∀ᶠ y in 𝓝 x, g y = L s y}
  have hU : ∀ s, IsOpen (U s) := fun s => isOpen_setOfPred_eventually_nhds
  set u := U s0 ∩ Ioo a b
  set v := (⋃ s ∈ F.erase s0, U s) ∩ Ioo a b
  have hsub : Ioo a b ⊆ u := by
    refine IsPreconnected.subset_left_of_subset_union (u := u) (v := v) ((hU s0).inter isOpen_Ioo)
      ((isOpen_biUnion (s := (F.erase s0 : Set ℝ)) fun s _ => hU s).inter isOpen_Ioo) ?_ ?_ ⟨m, hm, hloc m hm s0 hs0 hgm, hm⟩
      isPreconnected_Ioo
    · rw [Set.disjoint_left]
      rintro x ⟨hx0, hx⟩ ⟨hx1, -⟩
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx1
      have h1 := hx0.self_of_nhds
      have h2 := hxs.self_of_nhds
      exact hdist x hx s0 hs0 s (Finset.mem_of_mem_erase hs) (Finset.ne_of_mem_erase hs).symm
        (h1.symm.trans h2)
    · intro x hx
      obtain ⟨s, hs, hgs⟩ := hsel x
      by_cases h : s = s0
      · subst h; exact Or.inl ⟨hloc x hx s hs hgs, hx⟩
      · exact Or.inr ⟨mem_iUnion₂.2 ⟨s, Finset.mem_erase.2 ⟨h, hs⟩, hloc x hx s hs hgs⟩, hx⟩
  have hIoo : ∀ x ∈ Ioo a b, g x = L s0 x := fun x hx => (hsub hx).1.self_of_nhds
  have hcl : IsClosed {x | g x = L s0 x} := isClosed_eq hg (hL s0 hs0)
  intro x hx
  rw [← closure_Ioo hab.ne] at hx
  exact closure_minimal hIoo hcl hx

/-! ## The polyline of a polygon cap -/

open Acute

variable {θ ω : ℝ} {Θ : Finset ℝ} {K : Set ℝ²}

/-- `X = ⋃_{t ∈ Θ} W_K(t)`, so that `N_Θ(K) = Υ ∩ X` (Theorem 6.4.1). -/
def wedgeUnion (θ : ℝ) (Θ : Finset ℝ) (K : Set ℝ²) : Set ℝ² := ⋃ t ∈ Θ, wedgeS θ K t

/-- The lower boundary `ϕ(x) = max(max_{φ ∈ Φ} f_φ(x), max_{t ∈ Θ} min(f_{α(t)}(x), f_{β(t)}(x)))`
of `Υ ∖ X`, with `f_φ` the line `ℓ(φ, h_K(φ) − 1)` written as a graph (proof of Theorem 6.4.1). -/
def polyRoof (θ ω : ℝ) (Θ : Finset ℝ) (hΘ : Θ.Nonempty) (K : Set ℝ²) (x : ℝ) : ℝ :=
  max (floorFθ θ ω (supportFn K) x) (roofRθ θ Θ hΘ (supportFn K) x)

/-- The polyline `p_K`: the graph of `ϕ` over `[(V_L)₁, (V_R)₁]` (Theorem 6.4.1(2)). -/
def polylineK (θ ω : ℝ) (Θ : Finset ℝ) (hΘ : Θ.Nonempty) (K : Set ℝ²) : Set ℝ² :=
  {p | p 0 ∈ Icc (cornerL θ ω K 0) (cornerR θ K 0) ∧ p 1 = polyRoof θ ω Θ hΘ K (p 0)}

lemma eq_lineFn_iff {s : ℝ} (hs : 0 < sin s) (c : ℝ) (p : ℝ²) :
    p 1 = lineFn s c (p 0) ↔ ⟪p, u s⟫ = c := by
  rw [le_antisymm_iff, le_lineFn_iff hs, lineFn_le_iff hs, le_antisymm_iff]

lemma mem_wedgeUnion_iff {p : ℝ²} :
    p ∈ wedgeUnion θ Θ K ↔ ∃ t ∈ Θ, ⟪p, u (al θ t)⟫ < supportFn K (al θ t) - 1 ∧
      ⟪p, u (be t)⟫ < supportFn K (be t) - 1 := by
  simp only [wedgeUnion, mem_iUnion₂, wedgeS, hpLt, mem_inter_iff, mem_ofPred_eq, exists_prop]

section
variable (hP : PolySetupθ θ ω Θ) (hK : IsCapθ θ ω K)
include hP hK

lemma fan_eq_epigraph : fanθ θ ω = {p | floorFθ θ ω (supportFn K) (p 0) ≤ p 1} := by
  rw [fan_eqθ hK.supp_end hK.supp_top]
  ext p
  exact (floorF_le_iffθ hP).symm

/-- `Υ ∖ X` is the epigraph of `ϕ`. -/
theorem fan_diff_eq : fanθ θ ω \ wedgeUnion θ Θ K =
    {p | polyRoof θ ω Θ hP.nonempty K (p 0) ≤ p 1} := by
  ext p
  rw [Set.mem_sdiff, fan_eq_epigraph hP hK, mem_ofPred_eq, mem_ofPred_eq, polyRoof, max_le_iff,
    mem_wedgeUnion_iff, ← (lt_roofR_iffθ hP), not_lt]

omit hK in
/-- `ϕ` is continuous. -/
theorem continuous_polyRoof : Continuous (polyRoof θ ω Θ hP.nonempty K) :=
  (continuous_floorFθ _).max (continuous_roofRθ _ _)

/-- Outside `[(V_L)₁, (V_R)₁]` no wedge reaches above the fan floor (Lemma 5.5.1). -/
theorem roofR_le_floorF {x : ℝ} (hx : x ≤ cornerL θ ω K 0 ∨ cornerR θ K 0 ≤ x) :
    roofRθ θ Θ hP.nonempty (supportFn K) x ≤ floorFθ θ ω (supportFn K) x := by
  by_contra hlt
  push Not at hlt
  set p : ℝ² := !₂[x, (floorFθ θ ω (supportFn K) x + roofRθ θ Θ hP.nonempty (supportFn K) x) / 2]
  have hp0 : p 0 = x := by simp [p]
  have hp1 : p 1 = (floorFθ θ ω (supportFn K) x + roofRθ θ Θ hP.nonempty (supportFn K) x) / 2 := by
    simp [p]
  have hf : floorFθ θ ω (supportFn K) (p 0) < p 1 := by rw [hp0, hp1]; linarith
  have hr : p 1 < roofRθ θ Θ hP.nonempty (supportFn K) (p 0) := by rw [hp0, hp1]; linarith
  have hf' := (floorF_lt_iffθ hP).1 hf
  obtain ⟨t, ht, hal, hbe⟩ := (lt_roofR_iffθ hP).1 hr
  have htm := hP.mem_Θ ht
  have hs := hP.setup
  rcases hx with hx | hx
  · have h1 := hf' (al θ ω) (al_mem_fanθFin θ ω)
    rw [hK.supp_end, sub_self] at h1
    have := hK.cornerL_lt hs ⟨htm.1.le, htm.2.le⟩ htm.1 h1 hbe.le
    rw [hp0] at this; linarith
  · have h1 := hf' (π / 2) (pi_div_two_mem_fanθFin θ ω)
    rw [hK.supp_top, sub_self, inner_u_pi_div_two] at h1
    have := hK.lt_cornerR hs ⟨htm.1.le, htm.2.le⟩ (by linarith [htm.2, hs.ω_le]) h1 hal.le
    rw [hp0] at this; linarith

theorem polyRoof_eq_floorF {x : ℝ} (hx : x ≤ cornerL θ ω K 0 ∨ cornerR θ K 0 ≤ x) :
    polyRoof θ ω Θ hP.nonempty K x = floorFθ θ ω (supportFn K) x :=
  max_eq_left (roofR_le_floorF hP hK hx)

/-- The fan floor vanishes to the right of `V_R`. -/
theorem floorF_eq_zero {x : ℝ} (hx : cornerR θ K 0 ≤ x) : floorFθ θ ω (supportFn K) x = 0 := by
  have hs := hP.setup
  have hR := hK.subset_fanθ (hK.cornerR_mem hs)
  have hR2 := hR.2
  rw [inner_u_al, cornerR_one, zero_mul, add_zero] at hR2
  have hsε : 0 ≤ sin (θ - ω) := hs.sin_ε_nonneg
  have hxs : 0 ≤ x * sin (θ - ω) := by nlinarith
  apply le_antisymm
  · rw [floorFθ, Finset.sup'_le_iff, forall_fanFinθ, hK.supp_end, hK.supp_top, sub_self]
    refine ⟨?_, ?_⟩
    · rw [lineFn, cos_al_eq, sin_al_eq]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hs.cos_ε_pos.le
    · simp [lineFn]
  · refine le_trans ?_ (Finset.le_sup' (fun s => lineFn s (supportFn K s - 1) x)
      (pi_div_two_mem_fanθFin θ ω))
    rw [hK.supp_top, sub_self]
    simp [lineFn]

/-- `V_L` lies on the fan floor. -/
theorem floorF_cornerL : floorFθ θ ω (supportFn K) (cornerL θ ω K 0) = cornerL θ ω K 1 := by
  have hs := hP.setup
  have hL := hK.subset_fanθ (hK.cornerL_mem hs)
  rw [fan_eq_epigraph hP hK] at hL
  apply le_antisymm hL
  have he : cornerL θ ω K 1 = lineFn (al θ ω) (supportFn K (al θ ω) - 1) (cornerL θ ω K 0) := by
    rw [eq_lineFn_iff (hP.sin_pos_fan (al_mem_fanθFin θ ω)), hK.supp_end, sub_self,
      inner_cornerL_u_al]
  rw [he]
  exact Finset.le_sup' (fun s => lineFn s (supportFn K s - 1) (cornerL θ ω K 0))
    (al_mem_fanθFin θ ω)

theorem cornerL_le_cornerR : cornerL θ ω K 0 ≤ cornerR θ K 0 :=
  hK.coord_le_cornerR hP.setup (hK.cornerL_mem hP.setup)

omit hK in
/-- `ϕ` takes the value of one of the lines `ℓ(φ, h_K(φ) − 1)`, `φ ∈ Θ⋄`. -/
theorem polyRoof_select (x : ℝ) : ∃ s ∈ diamondθFin θ ω Θ,
    polyRoof θ ω Θ hP.nonempty K x = lineFn s (supportFn K s - 1) x := by
  rcases max_choice (floorFθ θ ω (supportFn K) x) (roofRθ θ Θ hP.nonempty (supportFn K) x)
    with h | h
  · obtain ⟨s, hs, he⟩ := floorF_memθ (θ := θ) (ω := ω) (supportFn K) x
    exact ⟨s, mem_diamondθFin_of_fan hs, by rw [polyRoof, h, he]⟩
  · obtain ⟨r, hr, -, he⟩ := roofR_mem'θ hP (supportFn K) x
    exact ⟨r, hr, by rw [polyRoof, h, he]⟩

end

/-- The polyline is piecewise linear: there is a finite set `T ⊆ [(V_L)₁, (V_R)₁]` containing
both ends such that, between consecutive points of `T`, `p_K` lies on one line
`ℓ(φ, h_K(φ) − 1)`, `φ ∈ Θ⋄`. -/
theorem polyline_pieces (hP : PolySetupθ θ ω Θ) (hK : IsCapθ θ ω K) :
    ∃ T : Finset ℝ, cornerL θ ω K 0 ∈ T ∧ cornerR θ K 0 ∈ T ∧
      (∀ x ∈ T, x ∈ Icc (cornerL θ ω K 0) (cornerR θ K 0)) ∧
      ∀ a ∈ T, ∀ b ∈ T, a < b → (∀ c ∈ T, c ∉ Ioo a b) →
        ∃ φ ∈ diamondθ θ ω Θ, {p ∈ polylineK θ ω Θ hP.nonempty K | p 0 ∈ Icc a b} ⊆
          line φ (supportFn K φ - 1) := by
  classical
  set VL := cornerL θ ω K 0
  set VR := cornerR θ K 0
  have hLR := cornerL_le_cornerR hP hK
  have hfin := tieAll_finiteθ hP (supportFn K)
  set T : Finset ℝ := insert VL (insert VR (hfin.toFinset.filter (fun x => x ∈ Ioo VL VR)))
  refine ⟨T, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
    ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨le_rfl, hLR⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨hLR, le_rfl⟩
    exact Ioo_subset_Icc_self (Finset.mem_filter.1 hx).2
  intro a ha b hb hab hcons
  have hTI : ∀ x ∈ T, x ∈ Icc VL VR := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨le_rfl, hLR⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨hLR, le_rfl⟩
    exact Ioo_subset_Icc_self (Finset.mem_filter.1 hx).2
  have haI := hTI a ha
  have hbI := hTI b hb
  have hdist : ∀ x ∈ Ioo a b, ∀ s ∈ diamondθFin θ ω Θ, ∀ s' ∈ diamondθFin θ ω Θ, s ≠ s' →
      lineFn s (supportFn K s - 1) x ≠ lineFn s' (supportFn K s' - 1) x := by
    intro x hx s hs s' hs' hne
    have hxt : x ∉ tieAllθ θ ω Θ (supportFn K) := by
      intro hxt
      have hxT : x ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hxt,
          ⟨lt_of_le_of_lt haI.1 hx.1, lt_of_lt_of_le hx.2 hbI.2⟩⟩))
      exact hcons x hxT hx
    exact lineFn_ne_11θ hxt hs hs' hne
  obtain ⟨φ, hφ, heq⟩ := eq_one_of_select (F := diamondθFin θ ω Θ)
    (L := fun s => lineFn s (supportFn K s - 1)) (fun s _ => continuous_lineFn _ _)
    (continuous_polyRoof hP) (polyRoof_select hP) hab hdist
  refine ⟨φ, mem_diamondθFin.1 hφ, ?_⟩
  rintro p ⟨⟨-, hp1⟩, hp0⟩
  have := heq (p 0) hp0
  rw [this] at hp1
  exact (eq_lineFn_iff (hP.sin_pos hφ) _ p).1 hp1

/-- **Theorem 6.4.1** (Polyline). Let `K ∈ K_Θ` and `X = ⋃_{t ∈ Θ} W_K(t)`, so that
`N_Θ(K) = Υ ∩ X`. Then `Υ ∖ X` is closed in the direction `(0, 1)`, and its boundary is the
union of three disjoint pieces, from left to right:
(1) the open ray of `∂Υ` from `V_L` away from `V_R`;
(2) an `x`-monotone polyline `p_K` from `V_L` to `V_R`, each of whose segments lies on a line
`ℓ(φ, h_K(φ) − 1)` with `φ ∈ Θ⋄` (an inner line of some `t ∈ Θ` for `φ ∉ Φ`, or `{y = 0}` or
`ℓ_ε` for `φ ∈ Φ`, where `h_K(φ) − 1 = 0`);
(3) the open ray of `{y = 0}` from `V_R` to the right.

The polyline is the graph of the continuous function `ϕ = polyRoof` over `[(V_L)₁, (V_R)₁]`
(`polylineK`), which makes it `x`-monotone; its segments are given by the finite set `T` of
break points. Only the cap property of `K` is used. -/
theorem thm641 (hP : PolySetupθ θ ω Θ) (hKP : IsPolyCapθ θ ω Θ K) :
    polyNicheθ θ ω Θ K = fanθ θ ω ∩ wedgeUnion θ Θ K ∧
    (∀ p ∈ fanθ θ ω \ wedgeUnion θ Θ K, ∀ r : ℝ, 0 ≤ r →
      p + r • !₂[(0 : ℝ), 1] ∈ fanθ θ ω \ wedgeUnion θ Θ K) ∧
    frontier (fanθ θ ω \ wedgeUnion θ Θ K) =
      ({p | p ∈ frontier (fanθ θ ω) ∧ p 0 < cornerL θ ω K 0} ∪
        polylineK θ ω Θ hP.nonempty K) ∪ {p | p 1 = 0 ∧ cornerR θ K 0 < p 0} ∧
    cornerL θ ω K 0 ≤ cornerR θ K 0 ∧
    Disjoint {p | p ∈ frontier (fanθ θ ω) ∧ p 0 < cornerL θ ω K 0}
      (polylineK θ ω Θ hP.nonempty K) ∧
    Disjoint (polylineK θ ω Θ hP.nonempty K) {p | p 1 = 0 ∧ cornerR θ K 0 < p 0} ∧
    Disjoint {p | p ∈ frontier (fanθ θ ω) ∧ p 0 < cornerL θ ω K 0}
      {p | p 1 = 0 ∧ cornerR θ K 0 < p 0} ∧
    cornerL θ ω K ∈ frontier (fanθ θ ω) ∧
    cornerL θ ω K ∈ polylineK θ ω Θ hP.nonempty K ∧
    cornerR θ K ∈ polylineK θ ω Θ hP.nonempty K ∧
    (∀ φ ∈ pinnedθ θ ω, supportFn K φ - 1 = 0) ∧
    ∃ T : Finset ℝ, cornerL θ ω K 0 ∈ T ∧ cornerR θ K 0 ∈ T ∧
      (∀ x ∈ T, x ∈ Icc (cornerL θ ω K 0) (cornerR θ K 0)) ∧
      ∀ a ∈ T, ∀ b ∈ T, a < b → (∀ c ∈ T, c ∉ Ioo a b) →
        ∃ φ ∈ diamondθ θ ω Θ, {p ∈ polylineK θ ω Θ hP.nonempty K | p 0 ∈ Icc a b} ⊆
          line φ (supportFn K φ - 1) := by
  have hK := hKP.isCapθ
  have hLR := cornerL_le_cornerR hP hK
  have hfr : frontier (fanθ θ ω) = {p | p 1 = floorFθ θ ω (supportFn K) (p 0)} := by
    rw [fan_eq_epigraph hP hK, frontier_epigraph (continuous_floorFθ _)]
  have hLfl := floorF_cornerL hP hK
  have hR0 := floorF_eq_zero hP hK (le_refl (cornerR θ K 0))
  refine ⟨rfl, ?_, ?_, hLR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, polyline_pieces hP hK⟩
  · intro p hp r hr
    rw [fan_diff_eq hP hK] at hp ⊢
    simp only [mem_ofPred_eq] at hp ⊢
    have e0 : (p + r • !₂[(0 : ℝ), 1]) 0 = p 0 := by simp
    have e1 : (p + r • !₂[(0 : ℝ), 1]) 1 = p 1 + r := by simp
    rw [e0, e1]; linarith
  · rw [fan_diff_eq hP hK, frontier_epigraph (continuous_polyRoof hP), hfr]
    ext p
    simp only [mem_union, mem_ofPred_eq, polylineK, mem_Icc]
    constructor
    · intro h
      rcases lt_or_ge (p 0) (cornerL θ ω K 0) with h1 | h1
      · left; left
        exact ⟨by rw [h, polyRoof_eq_floorF hP hK (Or.inl h1.le)], h1⟩
      rcases le_or_gt (p 0) (cornerR θ K 0) with h2 | h2
      · left; right; exact ⟨⟨h1, h2⟩, h⟩
      · right
        refine ⟨?_, h2⟩
        rw [h, polyRoof_eq_floorF hP hK (Or.inr h2.le), floorF_eq_zero hP hK h2.le]
    · rintro ((⟨h, h1⟩ | ⟨-, h⟩) | ⟨h, h2⟩)
      · rw [h, polyRoof_eq_floorF hP hK (Or.inl h1.le)]
      · exact h
      · rw [h, polyRoof_eq_floorF hP hK (Or.inr h2.le), floorF_eq_zero hP hK h2.le]
  · rw [Set.disjoint_left]
    rintro p ⟨-, h1⟩ ⟨⟨h2, -⟩, -⟩
    linarith
  · rw [Set.disjoint_left]
    rintro p ⟨⟨-, h1⟩, -⟩ ⟨-, h2⟩
    linarith
  · rw [Set.disjoint_left]
    rintro p ⟨-, h1⟩ ⟨-, h2⟩
    linarith
  · rw [hfr, mem_ofPred_eq, hLfl]
  · refine ⟨⟨le_rfl, hLR⟩, ?_⟩
    rw [polyRoof_eq_floorF hP hK (Or.inl le_rfl), hLfl]
  · refine ⟨⟨hLR, le_rfl⟩, ?_⟩
    rw [polyRoof_eq_floorF hP hK (Or.inr le_rfl), hR0, cornerR_one]
  · rintro φ (rfl | hφ)
    · rw [hK.supp_end, sub_self]
    · rw [mem_singleton_iff.1 hφ, hK.supp_top, sub_self]

end AngledSofa.Paper.T641
