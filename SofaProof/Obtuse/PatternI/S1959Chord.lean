import SofaProof.Obtuse.PatternI.S1959Defs

/-!
# The floor edge and the top of a chord

Convex-geometry facts for the proof of Lemma 19.5.4 (c):

* `floorSet K = {x : (x, 0) ∈ K}` is a compact interval, and `V_R`, `V_L` lie in `K`
  (`vRI_mem`, `vLI_mem`); every floor point between them lies in `K` (`floor_mem_of_between`).
* `exists_chord_top`: for a line through a floor point of `K` with upward direction `d`, the
  highest point `p` of the chord either lies on the top line, or is a boundary point of `K`
  strictly between the floor and the top line, or is `V_R` or `V_L`. (In the paper: "take the
  upper endpoint `p` of `K ∩ Π_α`. If `p` is on the floor, it must be an endpoint of the floor
  edge, since the nonhorizontal cut line would enter `K` at any relative interior point.")
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa Filter Topology
open scoped RealInnerProductSpace

variable {K : Set ℝ²}

/-- The floor section `{x : (x, 0) ∈ K}`. -/
def floorSet (K : Set ℝ²) : Set ℝ := {x : ℝ | (!₂[x, 0] : ℝ²) ∈ K}

theorem continuous_floorPt : Continuous fun x : ℝ => (!₂[x, 0] : ℝ²) := by fun_prop

theorem floorPt_eq {p : ℝ²} (hp : p 1 = 0) : (!₂[p 0, 0] : ℝ²) = p := by
  ext i; fin_cases i <;> simp [hp]

theorem isClosed_floorSet (hK : IsClosed K) : IsClosed (floorSet K) :=
  hK.preimage continuous_floorPt

theorem bddAbove_floorSet (hK : Bornology.IsBounded K) : BddAbove (floorSet K) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hK
  refine ⟨R, fun x hx => ?_⟩
  have h1 := hR _ hx
  have h2 : |x| ≤ ‖(!₂[x, 0] : ℝ²)‖ := by
    simpa using PiLp.norm_apply_le (!₂[x, 0] : ℝ²) 0
  linarith [le_abs_self x]

theorem bddBelow_floorSet (hK : Bornology.IsBounded K) : BddBelow (floorSet K) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hK
  refine ⟨-R, fun x hx => ?_⟩
  have h1 := hR _ hx
  have h2 : |x| ≤ ‖(!₂[x, 0] : ℝ²)‖ := by
    simpa using PiLp.norm_apply_le (!₂[x, 0] : ℝ²) 0
  linarith [neg_abs_le x]

theorem floorSet_nonempty (hg : IsGrounded K) : (floorSet K).Nonempty := by
  obtain ⟨p, hp, hp1⟩ := hg
  exact ⟨p 0, by unfold floorSet; rw [mem_ofPred_eq, floorPt_eq hp1]; exact hp⟩

theorem convex_floorSet (hK : Convex ℝ K) : Convex ℝ (floorSet K) := by
  intro x hx y hy a b ha hb hab
  have : (!₂[a • x + b • y, 0] : ℝ²) = a • (!₂[x, 0] : ℝ²) + b • (!₂[y, 0] : ℝ²) := by
    ext i; fin_cases i <;> simp
  show (!₂[a • x + b • y, 0] : ℝ²) ∈ K
  rw [this]
  exact hK hx hy ha hb hab

theorem sSup_floorSet_mem (hK : IsCompact K) (hg : IsGrounded K) :
    sSup (floorSet K) ∈ floorSet K :=
  (isClosed_floorSet hK.isClosed).csSup_mem (floorSet_nonempty hg) (bddAbove_floorSet hK.isBounded)

theorem sInf_floorSet_mem (hK : IsCompact K) (hg : IsGrounded K) :
    sInf (floorSet K) ∈ floorSet K :=
  (isClosed_floorSet hK.isClosed).csInf_mem (floorSet_nonempty hg) (bddBelow_floorSet hK.isBounded)

theorem vRI_mem (hK : IsCompact K) (hg : IsGrounded K) : vRI K ∈ K :=
  sSup_floorSet_mem hK hg

theorem vLI_mem (hK : IsCompact K) (hg : IsGrounded K) : vLI K ∈ K :=
  sInf_floorSet_mem hK hg

@[simp] theorem vRI_zero (K : Set ℝ²) : vRI K 0 = sSup (floorSet K) := by simp [vRI, floorSet]
@[simp] theorem vRI_one (K : Set ℝ²) : vRI K 1 = 0 := by simp [vRI]
@[simp] theorem vLI_zero (K : Set ℝ²) : vLI K 0 = sInf (floorSet K) := by simp [vLI, floorSet]
@[simp] theorem vLI_one (K : Set ℝ²) : vLI K 1 = 0 := by simp [vLI]

/-- A floor point between `V_L` and `V_R` lies in `K`. -/
theorem floor_mem_of_between (hK : IsCompact K) (hKc : Convex ℝ K) (hg : IsGrounded K)
    {p : ℝ²} (hp1 : p 1 = 0) (hL : vLI K 0 ≤ p 0) (hR : p 0 ≤ vRI K 0) : p ∈ K := by
  have hoc := (convex_iff_ordConnected.1 (convex_floorSet hKc)).out
    (sInf_floorSet_mem hK hg) (sSup_floorSet_mem hK hg)
  have : p 0 ∈ floorSet K := hoc ⟨by simpa using hL, by simpa using hR⟩
  unfold floorSet at this
  rwa [mem_ofPred_eq, floorPt_eq hp1] at this

/-- A point of `K` above the floor point `p`, on the line through `p` with direction `d`
(`d₂ > 0`), when `p` lies strictly inside the floor edge and `K` reaches the top line. -/
theorem exists_up_of_floor_interior (hK : IsCompact K) (hKc : Convex ℝ K) (hg : IsGrounded K)
    {T : ℝ²} (hT : T ∈ K) (hT1 : T 1 = 1) {d p : ℝ²} (hd : 0 < d 1) (hp1 : p 1 = 0)
    (hL : vLI K 0 < p 0) (hR : p 0 < vRI K 0) :
    ∃ ε : ℝ, 0 < ε ∧ p + ε • d ∈ K := by
  set g : ℝ → ℝ := fun ε => (p 0 + ε * d 0 - ε * d 1 * T 0) / (1 - ε * d 1) with hg'
  have hgc : ContinuousAt g 0 := by
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    norm_num
  have hg0 : g 0 = p 0 := by simp [hg']
  have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), g ε ∈ Ioo (vLI K 0) (vRI K 0) :=
    hgc.eventually (Ioo_mem_nhds (hg0 ▸ hL) (hg0 ▸ hR))
  have h2 : ∀ᶠ ε in 𝓝 (0 : ℝ), ε * d 1 < 1 := by
    have : ContinuousAt (fun ε : ℝ => ε * d 1) 0 := by fun_prop
    exact this.eventually (gt_mem_nhds (by simp))
  have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), g ε ∈ Ioo (vLI K 0) (vRI K 0) ∧ ε * d 1 < 1 :=
    nhdsWithin_le_nhds (h1.and h2)
  obtain ⟨ε, ⟨hgε, hεd⟩, hε⟩ := (h3.and self_mem_nhdsWithin).exists
  refine ⟨ε, hε, ?_⟩
  have hl0 : 0 ≤ ε * d 1 := (mul_pos hε hd).le
  have hM : (!₂[g ε, 0] : ℝ²) ∈ K :=
    floor_mem_of_between hK hKc hg (by simp) (by simpa using hgε.1.le) (by simpa using hgε.2.le)
  have hw := hKc hM hT (by linarith : 0 ≤ 1 - ε * d 1) hl0 (by ring)
  convert hw using 1
  have hne : 1 - ε * d 1 ≠ 0 := by linarith
  ext i; fin_cases i
  · simp [hg']; field_simp; ring
  · simp [hp1, hT1]

/-- **The top of a chord.** Let `K` be a compact convex grounded set reaching the top line
inside the strip, and `L = {⟪z, n⟫ = c}` a line through a point `f ∈ K`, with a direction `d`
(`⟪d, n⟫ = 0`) pointing upward. The highest point `p` of `K ∩ L` (returned with its maximality) lies on the top line, or is a
boundary point of `K` strictly between the floor and the top line, or is `V_R` or `V_L`. -/
theorem exists_chord_top (hK : IsCompact K) (hKc : Convex ℝ K) (hg : IsGrounded K)
    (hP : K ⊆ Hstrip) {T : ℝ²} (hT : T ∈ K) (hT1 : T 1 = 1) {n d f : ℝ²} {c : ℝ}
    (hdn : ⟪d, n⟫ = 0) (hd : 0 < d 1) (hf : f ∈ K) (hfc : ⟪f, n⟫ = c) :
    ∃ p ∈ K, ⟪p, n⟫ = c ∧ (p 1 = 1 ∨ (0 < p 1 ∧ p 1 < 1 ∧ p ∈ frontier K) ∨
      p = vRI K ∨ p = vLI K) ∧ ∀ z ∈ K, ⟪z, n⟫ = c → z 1 ≤ p 1 := by
  set C := K ∩ {z | ⟪z, n⟫ = c} with hC
  have hCc : IsCompact C :=
    hK.inter_right (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
  have hCne : C.Nonempty := ⟨f, hf, hfc⟩
  obtain ⟨p, hpC, hpmax⟩ := hCc.exists_isMaxOn hCne
    ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)).continuousOn
  have hmax : ∀ z ∈ C, z 1 ≤ p 1 := fun z hz => hpmax hz
  -- moving up along the line
  have hup : ∀ ε : ℝ, 0 < ε → p + ε • d ∈ K → False := by
    intro ε hε hw
    have : p + ε • d ∈ C := ⟨hw, by
      show ⟪p + ε • d, n⟫ = c
      rw [inner_add_left, inner_smul_left, hdn, hpC.2]; simp⟩
    have h := hmax _ this
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
    nlinarith [mul_pos hε hd]
  refine ⟨p, hpC.1, hpC.2, ?_, fun z hz hzc => hmax z ⟨hz, hzc⟩⟩
  have hp0 : 0 ≤ p 1 := (hP hpC.1).1
  have hp1 : p 1 ≤ 1 := (hP hpC.1).2
  rcases eq_or_lt_of_le hp1 with h1 | h1
  · exact Or.inl h1
  rcases eq_or_lt_of_le hp0 with h0 | h0
  · -- `p` is on the floor
    right; right
    have hpf : p 0 ∈ floorSet K := by
      unfold floorSet; rw [mem_ofPred_eq, floorPt_eq h0.symm]; exact hpC.1
    have hle : p 0 ≤ vRI K 0 := by
      rw [vRI_zero]; exact le_csSup (bddAbove_floorSet hK.isBounded) hpf
    have hge : vLI K 0 ≤ p 0 := by
      rw [vLI_zero]; exact csInf_le (bddBelow_floorSet hK.isBounded) hpf
    have hR : p = vRI K ∨ p = vLI K → p = vRI K ∨ p = vLI K := id
    apply hR
    by_contra hne
    push Not at hne
    have hR' : p 0 < vRI K 0 := lt_of_le_of_ne hle (fun h => hne.1 (by
      ext i; fin_cases i
      · exact h
      · simp [← h0]))
    have hL' : vLI K 0 < p 0 := lt_of_le_of_ne hge (fun h => hne.2 (by
      ext i; fin_cases i
      · exact h.symm
      · simp [← h0]))
    obtain ⟨ε, hε, hw⟩ := exists_up_of_floor_interior hK hKc hg hT hT1 hd h0.symm hL' hR'
    exact hup ε hε hw
  · -- `p` is between the floor and the top line, hence on the boundary
    right; left
    refine ⟨h0, h1, ?_⟩
    rw [frontier, hK.isClosed.closure_eq]
    refine ⟨hpC.1, fun hint => ?_⟩
    have hcont : ContinuousAt (fun ε : ℝ => p + ε • d) 0 := by fun_prop
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), p + ε • d ∈ K := by
      have := hcont.eventually (isOpen_interior.mem_nhds (by simpa using hint))
      exact this.mono fun ε hε => interior_subset hε
    have hev' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), p + ε • d ∈ K := nhdsWithin_le_nhds hev
    obtain ⟨ε, hεK, hε⟩ := (hev'.and self_mem_nhdsWithin).exists
    exact hup ε hε hεK

end AngledSofa.Obtuse.PatternI
