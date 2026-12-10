import SofaProof.Paper.Ch19T1948Tail

/-!
# Lemma 19.4.5 at `χ`: moving the right cut

The proof of Lemma 19.4.5 ends with "Reflection and reversal of time give the corresponding
estimate at `χ`". The paper describes that estimate as follows: `Γ_D` follows the corner from
`χ'` to `χ` and closes along the two `β`-walls and the floor, and
`n_D = ½ ∫_0^χ (sG⁻)² dt`. This file proves it directly, mirroring the proofs at `φ`
(`Ch19L1944.lean`, `Ch19L1945.lean`).

* `cycD θ K χ' χ` is the cycle `Γ_D = q|[χ',χ] · [q(χ), X_β(χ)] · [X_β(χ), X_β(χ')] · [X_β(χ'), q(χ')]`.
  As oriented cycles, `Γ_core(φ, χ) = Γ_core(φ', χ') + Γ_B + Γ_D`.
* The winding number of `Γ_D` at a generic point is the signed count of crossings of the
  `β`-wall below the corner, each with the sign of `−B_z'` (`wind_cycD_of_generic`). It is
  computed in the frame of the reversed `β`-wall (`cornerFrD`).
* `G < 0` on `(χ', χ]`, so each of these crossings has `B_z' > 0` (19.10) and the winding number
  is `−(number of crossings) ≤ 0`.
* For `z ∈ R_D` with zero winding number, take the last zero `τ` of `B_z` before `χ`. If `z` is
  below the corner at `τ`, then `z` leaves `W(t)` at `τ`, so `τ < χ'` and `z ∈ R_{D'} ∩ N(K)`
  (Lemma 19.4.3 for the `β`-tail, `tailD'_sub_tailD`). Otherwise `τ` is a passage counted by
  `n_D`.
* The area formula for `Ψ(t, λ) = q(t) + λ v_β(t)` gives `∫ n_D` (`lintegral_passD`).

Main declarations: `cycD`, `wind_cycD_of_generic`, `excD`, `volume_excD`, `passD`,
`lintegral_passD`, `moveCutD_of_generic`, `lemma_19_4_5_D`, `lemma_19_4_5_D_adapt`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa Filter Topology Classical MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open AngledSofa.Wind
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²}

/-! ## The cycle `Γ_D` -/

/-- The closed cycle `Γ_D = q|[r,u] · [q(u), X_β(u)] · [X_β(u), X_β(r)] · [X_β(r), q(r)]` of the
mirror of Lemma 19.4.5: the corner from `r = χ'` to `u = χ`, closed along the inner `β`-walls at
both ends and the floor. -/
def cycD (θ : ℝ) (K : Set ℝ²) (r u : ℝ) : Fin 4 → Arc :=
  ![⟨innerC θ K, r, u⟩, Arc.seg (innerC θ K u) (footBe θ K u),
    Arc.seg (footBe θ K u) (footBe θ K r), Arc.seg (footBe θ K r) (innerC θ K r)]

theorem cycD_closed (θ : ℝ) (K : Set ℝ²) (r u : ℝ) : IsClosedCyc (cycD θ K r u) := by
  intro i; fin_cases i <;> simp [cycD, finRotate_apply, Arc.first, Arc.last, Arc.seg]

theorem cycD_good (hK : IsCapI θ K) {r u : ℝ} (hru : r ≤ u) : AllGood (cycD θ K r u) := by
  intro i; fin_cases i
  · exact ⟨hru, (continuous_innerC_of hK).continuousOn⟩
  · exact Arc.seg_good _ _
  · exact Arc.seg_good _ _
  · exact Arc.seg_good _ _

/-- `−B_z'(t) = sG(t) − ⟪z − q(t), v_β(t)⟫`. -/
def rateD (θ : ℝ) (K : Set ℝ²) (z : ℝ²) (t : ℝ) : ℝ :=
  sin θ * armG θ K t - ⟪z - innerC θ K t, v (be t)⟫

/-- The corner path in the frame of the reversed `β`-wall: its coordinates are
`(−B_z(t), −⟪z − q(t), v_β(t)⟫)`. -/
def cornerFrD (θ : ℝ) (K : Set ℝ²) (z : ℝ²) (t : ℝ) : ℝ² := frame (be t + π) (z - innerC θ K t)

theorem frame_add_pi (ψ : ℝ) (w : ℝ²) : frame (ψ + π) w = -frame ψ w := by
  ext i; fin_cases i
  · show frame (ψ + π) w 0 = -(frame ψ w 0)
    rw [frame_apply0, frame_apply0, cos_add_pi, sin_add_pi]; ring
  · show frame (ψ + π) w 1 = -(frame ψ w 1)
    rw [frame_apply1, frame_apply1, cos_add_pi, sin_add_pi]; ring

theorem inner_sub_u_be_add_pi (z p : ℝ²) (t : ℝ) :
    ⟪z - p, u (be t + π)⟫ = -(wallBz θ K z t - wallBz θ K p t) := by
  rw [u_add_pi, inner_neg_right]; unfold wallBz
  rw [← inner_sub_left]; congr 2; abel

theorem cornerFrD_zero (z : ℝ²) (t : ℝ) : cornerFrD θ K z t 0 = -wallBz θ K z t := by
  rw [cornerFrD, frame_zero_coord, u_add_pi, inner_neg_right]; rfl

theorem cornerFrD_one (z : ℝ²) (t : ℝ) :
    cornerFrD θ K z t 1 = -⟪z - innerC θ K t, v (be t)⟫ := by
  rw [cornerFrD, frame_one_coord, show be t + π = (be t + π / 2) + π / 2 by ring,
    v_add_pi_div_two, u_add_pi_div_two, inner_neg_right]

/-- A segment on a line `{⟪·, u_ψ⟫ = c}`, seen from a point off that line. -/
theorem var_seg_line {x y z : ℝ²} {ψ : ℝ} (hxy : ⟪z - x, u ψ⟫ = ⟪z - y, u ψ⟫)
    (hz : ⟪z - x, u ψ⟫ ≠ 0) :
    z ∉ (Arc.seg x y).img ∧ (Arc.seg x y).var z =
      argR (frame ψ (z - y)) - argR (frame ψ (z - x)) := by
  have hp : ∀ s : ℝ, frame ψ (z - (x + s • (y - x))) 0 = ⟪z - x, u ψ⟫ := by
    intro s; rw [frame_zero_coord]
    have : z - (x + s • (y - x)) = (z - x) - s • ((z - x) - (z - y)) := by module
    rw [this, inner_sub_left (z - x), inner_smul_left, inner_sub_left (z - x) (z - y), hxy]; simp
  have hnot : z ∉ (Arc.seg x y).img := by
    rintro ⟨s, -, hs⟩
    have := hp s
    simp only [Arc.seg] at hs
    rw [hs, sub_self] at this
    exact hz (by rw [← this]; simp [frame])
  refine ⟨hnot, ?_⟩
  rw [Arc.var_eq_frame (Arc.seg_good x y) hnot (ψ := fun _ => ψ) continuousOn_const,
    sub_self, add_zero]
  change angleVar (fun s => frame ψ (z - (Arc.seg x y).γ s)) 0 1 = _
  have hc : ContinuousOn (fun s => frame ψ (z - (Arc.seg x y).γ s)) (Icc 0 1) :=
    continuousOn_frame continuousOn_const (continuousOn_const.sub (Arc.seg_good x y).cont)
  rw [angleVar_noCross' (f := fun s => frame ψ (z - (Arc.seg x y).γ s)) zero_le_one hc ?_ ?_]
  · simp [Arc.seg]
  · intro s _ h
    have := hp s
    simp only [Arc.seg] at h
    exact hz (by rw [← this, h]; rfl)
  · intro s _ h
    exact absurd (by rw [← hp s]; exact h) hz

theorem continuousOn_footBe (hK : IsCapI θ K) {s : Set ℝ} (hs : ∀ t ∈ s, sin t ≠ 0) :
    ContinuousOn (footBe θ K) s := by
  have hv : Continuous fun t => v (be t) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_v_be t).continuousAt
  unfold footBe
  have hc : ContinuousOn (fun t => cornerH θ K t / sin t) s :=
    (continuous_cornerH_of hK).continuousOn.div (by fun_prop) hs
  exact (continuous_innerC_of hK).continuousOn.add (hc.smul hv.continuousOn)

/-- **The floor segment of `Γ_D`.** -/
theorem var_floorD (hK : IsCapI θ K) (hθπ : θ < π) {r u : ℝ} (hr : 0 < r) (hru : r ≤ u)
    (hu : u < θ) {z : ℝ²} (hz1 : 0 < z 1) :
    z ∉ (Arc.seg (footBe θ K u) (footBe θ K r)).img ∧
    (Arc.seg (footBe θ K u) (footBe θ K r)).var z =
      -(argR (frame (be u + π) (z - footBe θ K u)) - argR (frame (be r + π) (z - footBe θ K r)) +
        ((be u + π) - (be r + π))) := by
  have hsin : ∀ t ∈ Icc r u, 0 < sin t := fun t ht =>
    sin_pos_of_pos_of_lt_pi (hr.trans_le ht.1) (by linarith [ht.2])
  have hf1 : ∀ t ∈ Icc r u, footBe θ K t 1 = 0 := fun t ht => footBe_one (hsin t ht).ne'
  have hr' : r ∈ Icc r u := ⟨le_rfl, hru⟩
  have hu' : u ∈ Icc r u := ⟨hru, le_rfl⟩
  have hseg : ∀ s : ℝ, (footBe θ K u + s • (footBe θ K r - footBe θ K u)) 1 = 0 := by
    intro s; simp [hf1 r hr', hf1 u hu']
  have hnot : z ∉ (Arc.seg (footBe θ K u) (footBe θ K r)).img := by
    rintro ⟨s, -, hs⟩
    have := hseg s
    simp only [Arc.seg] at hs
    rw [hs] at this; linarith
  refine ⟨hnot, ?_⟩
  rw [var_seg_of_slit]
  swap
  · intro s _
    rw [Complex.mem_slitPlane_iff]; right
    simp only [Wind.toC_im, PiLp.sub_apply, hseg s]; linarith
  set P : Arc := ⟨footBe θ K, r, u⟩
  have hPc : ContinuousOn (footBe θ K) (Icc r u) :=
    continuousOn_footBe hK fun t ht => (hsin t ht).ne'
  have hPg : P.Good := ⟨hru, hPc⟩
  have hPn : z ∉ P.img := by
    rintro ⟨t, ht, hs⟩
    have := hf1 t ht
    simp only [P] at hs
    rw [hs] at this; linarith
  have h1 : P.var z = Complex.arg (Wind.toC (footBe θ K u - z)) -
      Complex.arg (Wind.toC (footBe θ K r - z)) := by
    change angleVar (fun t => footBe θ K t - z) r u = _
    refine angleVar_of_slit hru (hPc.sub continuousOn_const) fun t ht => ?_
    rw [Complex.mem_slitPlane_iff]; right
    simp only [Wind.toC_im, PiLp.sub_apply, hf1 t ht]; linarith
  have h2 := Arc.var_eq_frame hPg hPn (ψ := fun t => be t + π) (by unfold be; fun_prop)
  have h3 : angleVar (fun t => frame (be t + π) (z - P.γ t)) P.a P.b =
      argR (frame (be u + π) (z - footBe θ K u)) - argR (frame (be r + π) (z - footBe θ K r)) := by
    refine angleVar_noCross' (f := fun t => frame (be t + π) (z - footBe θ K t)) hru
      (continuousOn_frame (by unfold be; fun_prop) (continuousOn_const.sub hPc)) ?_ ?_
    · intro t ht h
      rw [frame_eq_zero, sub_eq_zero] at h
      have := hf1 t ht; rw [← h] at this; linarith
    · intro t ht h0
      have hd := frame_decomp (be t + π) (z - footBe θ K t)
      rw [h0, zero_smul, zero_add] at hd
      have hd1 := congrArg (fun w : ℝ² => w 1) hd
      have hv1 : v (be t + π) 1 = sin t := by
        simp only [v_coord_one, be]
        rw [show t + π / 2 + π = t + 3 * π / 2 by ring]
        rw [show t + 3 * π / 2 = (t - π / 2) + 2 * π by ring, cos_add_two_pi,
          cos_sub_pi_div_two]
      simp only [PiLp.sub_apply, hf1 t ht, PiLp.smul_apply, smul_eq_mul, hv1, sub_zero] at hd1
      have hs := hsin t ht
      by_contra hneg; push Not at hneg
      nlinarith
  rw [h3] at h2
  linarith

/-- **The corner piece of `Γ_D`.** -/
theorem var_cornerD (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K) {r u : ℝ}
    (hr : 0 < r) (hru : r ≤ u) (hu : u < θ) {z : ℝ²}
    (hBr : wallBz θ K z r ≠ 0) (hBu : wallBz θ K z u ≠ 0)
    (hq : ∀ t ∈ Icc r u, innerC θ K t ≠ z)
    (hd0 : ∀ t ∈ Icc r u, wallBz θ K z t = 0 → rateD θ K z t ≠ 0) :
    z ∉ (⟨innerC θ K, r, u⟩ : Arc).img ∧
    (rayCross (cornerFrD θ K z) r u).Finite ∧
    (⟨innerC θ K, r, u⟩ : Arc).var z =
      argR (cornerFrD θ K z u) - argR (cornerFrD θ K z r) +
        2 * π * ∑ᶠ t ∈ rayCross (cornerFrD θ K z) r u, (SignType.sign (rateD θ K z t) : ℝ) +
        ((be u + π) - (be r + π)) := by
  set c : Arc := ⟨innerC θ K, r, u⟩
  have hcap := hK.isCap
  have hcg : c.Good := ⟨hru, (continuous_innerC_of hcap).continuousOn⟩
  have hn : z ∉ c.img := by
    rintro ⟨t, ht, h⟩; exact hq t ht h
  have hIoo : ∀ t ∈ Icc r u, wallBz θ K z t = 0 → t ∈ Ioo r u := by
    intro t ht h
    refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
    · rintro rfl; exact hBr h
    · rintro rfl; exact hBu h
  have hderB : ∀ t ∈ Ioo r u, HasDerivAt (fun s => wallBz θ K z s) (-rateD θ K z t) t := by
    intro t ht
    have := hasDerivAt_wallBz_reg hθ1 hθπ hK z ⟨hr.trans ht.1, ht.2.trans hu⟩
    convert this using 1; unfold rateD; ring
  have hder : ∀ t ∈ Ioo r u, HasDerivAt (fun s => cornerFrD θ K z s 0) (rateD θ K z t) t := by
    intro t ht
    have e : (fun s => cornerFrD θ K z s 0) = fun s => -wallBz θ K z s :=
      funext fun s => cornerFrD_zero z s
    rw [e]
    have h := (hderB t ht).neg
    rw [neg_neg] at h
    exact h
  have hfc : ContinuousOn (cornerFrD θ K z) (Icc r u) :=
    continuousOn_frame (by unfold be; fun_prop)
      (continuousOn_const.sub (continuous_innerC_of hcap).continuousOn)
  have hzs : (zeroSet (fun s => wallBz θ K z s) r u).Finite := by
    refine zeroSet_finite (continuous_wallBz hθ1 hθπ hcap.isCompact hcap.nonempty z).continuousOn
      fun t ht => ⟨-rateD θ K z t, hderB t (hIoo t ht.1 ht.2), neg_ne_zero.2 (hd0 t ht.1 ht.2)⟩
  have hsub : rayCross (cornerFrD θ K z) r u ⊆ zeroSet (fun s => wallBz θ K z s) r u := by
    intro t ht
    refine ⟨ht.1, ?_⟩
    have := ht.2.1; rw [cornerFrD_zero, neg_eq_zero] at this; exact this
  have hfin := hzs.subset hsub
  have hB0 : ∀ t ∈ rayCross (cornerFrD θ K z) r u, wallBz θ K z t = 0 := fun t ht => (hsub ht).2
  refine ⟨hn, hfin, ?_⟩
  rw [Arc.var_eq_frame hcg hn (ψ := fun t => be t + π) (by unfold be; fun_prop)]
  change angleVar (cornerFrD θ K z) r u + _ = _
  rw [angleVar_ray (d := rateD θ K z) hru hfc ?_ hfin ?_ ?_]
  · intro t ht h
    rw [cornerFrD, frame_eq_zero, sub_eq_zero] at h
    exact hq t ht h.symm
  · exact fun t ht => hIoo t ht.1 (hB0 t ht)
  · intro t ht
    exact ⟨hder t (hIoo t ht.1 (hB0 t ht)), hd0 t ht.1 (hB0 t ht)⟩

/-- **Winding of `Γ_D` at a generic point**: the signed count of crossings of the `β`-wall
below the corner, with sign `sgn(−B_z')`. -/
theorem wind_cycD_of_generic (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K)
    {r u : ℝ} (hr : 0 < r) (hru : r ≤ u) (hu : u < θ) {z : ℝ²} (hz1 : 0 < z 1)
    (hBr : wallBz θ K z r ≠ 0) (hBu : wallBz θ K z u ≠ 0)
    (hq : ∀ t ∈ Icc r u, innerC θ K t ≠ z)
    (hd0 : ∀ t ∈ Icc r u, wallBz θ K z t = 0 → rateD θ K z t ≠ 0) :
    (rayCross (cornerFrD θ K z) r u).Finite ∧
    wind (cycD θ K r u) z =
      ∑ᶠ t ∈ rayCross (cornerFrD θ K z) r u, (SignType.sign (rateD θ K z t) : ℝ) := by
  obtain ⟨n1, hfin, v1⟩ := var_cornerD hθ1 hθπ hK hr hru hu hBr hBu hq hd0
  have hsu : 0 < sin u := sin_pos_of_pos_of_lt_pi (hr.trans_le hru) (by linarith)
  have hsr : 0 < sin r := sin_pos_of_pos_of_lt_pi hr (by linarith)
  obtain ⟨n2, v2⟩ := var_seg_line (x := innerC θ K u) (y := footBe θ K u) (z := z)
    (ψ := be u + π)
    (by rw [inner_sub_u_be_add_pi (θ := θ) (K := K), inner_sub_u_be_add_pi (θ := θ) (K := K), wallBz_innerC,
      wallBz_footBe])
    (by rw [inner_sub_u_be_add_pi (θ := θ) (K := K), wallBz_innerC, sub_zero]; exact neg_ne_zero.2 hBu)
  obtain ⟨n3, v3⟩ := var_floorD hK.isCap hθπ hr hru hu hz1
  obtain ⟨n4, v4⟩ := var_seg_line (x := footBe θ K r) (y := innerC θ K r) (z := z)
    (ψ := be r + π)
    (by rw [inner_sub_u_be_add_pi (θ := θ) (K := K), inner_sub_u_be_add_pi (θ := θ) (K := K), wallBz_innerC,
      wallBz_footBe])
    (by rw [inner_sub_u_be_add_pi (θ := θ) (K := K), wallBz_footBe, sub_zero]; exact neg_ne_zero.2 hBr)
  refine ⟨hfin, ?_⟩
  have hz : z ∉ supp (cycD θ K r u) := by
    intro h
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    fin_cases i
    · exact n1 hi
    · exact n2 hi
    · exact n3 hi
    · exact n4 hi
  rw [wind_of_notMem hz, Fin.sum_univ_four]
  change ((⟨innerC θ K, r, u⟩ : Arc).var z + (Arc.seg (innerC θ K u) (footBe θ K u)).var z +
    (Arc.seg (footBe θ K u) (footBe θ K r)).var z +
    (Arc.seg (footBe θ K r) (innerC θ K r)).var z) / (2 * π) = _
  rw [v1, v2, v3, v4]
  simp only [cornerFrD]
  field_simp
  ring

/-! ## The exceptional null set -/

/-- The exceptional null set of the mirror of Lemma 19.4.4: the `β`-wall lines at the two cut
times, the corner path, and the envelope `λ = sG` under `Ψ(t, λ) = q(t) + λ v_β(t)`. -/
def excD (θ : ℝ) (K : Set ℝ²) (r u : ℝ) : Set ℝ² :=
  {z | wallBz θ K z r = 0} ∪ {z | wallBz θ K z u = 0} ∪
    fanB θ K '' {p : ℝ² | p 0 ∈ Ioo 0 θ ∧ p 1 = 0} ∪
    fanB θ K '' {p : ℝ² | p 0 ∈ Ioo 0 θ ∧ p 1 = sin θ * armGc θ K (p 0)}

theorem volume_excD (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K) (r u : ℝ) :
    volume (excD θ K r u) = 0 := by
  have hA : ∀ g : ℝ → ℝ, Measurable g →
      volume (fanB θ K '' {p : ℝ² | p 0 ∈ Ioo 0 θ ∧ p 1 = g (p 0)}) = 0 := fun g hg =>
    volume_image_graph_eq_zero measurableSet_Ioo hg fun p hp =>
      (hasFDerivAt_fanB hθ1 hθπ hK hp).differentiableAt
  exact measure_union_null (measure_union_null (measure_union_null (volume_wallBz_zero θ K r)
    (volume_wallBz_zero θ K u)) (hA (fun _ => 0) measurable_const))
    (hA (fun t => sin θ * armGc θ K t)
      (measurable_const.mul (continuous_armGc hθ1 hθπ hK).measurable))

theorem generic_Ioo_of_notMem_excD {r u : ℝ} {z : ℝ²} (hz : z ∉ excD θ K r u) :
    ∀ t ∈ Ioo 0 θ, innerC θ K t ≠ z ∧ (wallBz θ K z t = 0 → rateD θ K z t ≠ 0) := by
  simp only [excD, mem_union, mem_ofPred_eq, not_or] at hz
  obtain ⟨⟨-, h3⟩, h4⟩ := hz
  intro t ht
  refine ⟨fun he => h3 ⟨!₂[t, 0], ⟨ht, by simp⟩, ?_⟩, fun hB hd => h4 ⟨!₂[t, ⟪z - innerC θ K t,
    v (be t)⟫], ⟨ht, ?_⟩, ?_⟩⟩
  · simp [fanB, he]
  · show ⟪z - innerC θ K t, v (be t)⟫ = sin θ * armGc θ K t
    rw [armGc_eq ⟨ht.1.le, ht.2.le⟩]
    unfold rateD at hd; linarith
  · show innerC θ K t + ⟪z - innerC θ K t, v (be t)⟫ • v (be t) = z
    exact (eq_add_v_be_of_wallBz hB).symm

theorem generic_of_notMem_excD {r u : ℝ} (hr : 0 < r) (hu : u < θ) {z : ℝ²}
    (hz : z ∉ excD θ K r u) :
    wallBz θ K z r ≠ 0 ∧ wallBz θ K z u ≠ 0 ∧ (∀ t ∈ Icc r u, innerC θ K t ≠ z) ∧
      ∀ t ∈ Icc r u, wallBz θ K z t = 0 → rateD θ K z t ≠ 0 := by
  have hg := generic_Ioo_of_notMem_excD hz
  simp only [excD, mem_union, mem_ofPred_eq, not_or] at hz
  obtain ⟨⟨⟨h1, h2⟩, -⟩, -⟩ := hz
  exact ⟨h1, h2, fun t ht => (hg t ⟨hr.trans_le ht.1, ht.2.trans_lt hu⟩).1,
    fun t ht => (hg t ⟨hr.trans_le ht.1, ht.2.trans_lt hu⟩).2⟩

/-! ## The passages `n_D` and their integral -/

/-- The passages counted by `n_D(z)`: times `0 < t < χ` with `z = Ψ(t, λ) = q(t) + λ v_β(t)` for
some `sG(t) < λ < 0`, i.e. crossings of the `β`-wall above the corner. -/
def passD (θ : ℝ) (K : Set ℝ²) (χ : ℝ) (z : ℝ²) : Set ℝ :=
  {t ∈ Ioo 0 χ | ∃ l : ℝ, sin θ * armG θ K t < l ∧ l < 0 ∧ z = innerC θ K t + l • v (be t)}

theorem continuous_fanB (hK : IsCapI θ K) : Continuous (fanB θ K) := by
  have hv : Continuous fun t => v (be t) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_v_be t).continuousAt
  have h0 : Continuous fun p : ℝ² => p 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 : Continuous fun p : ℝ² => p 1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  unfold fanB
  exact ((continuous_innerC_of hK).comp h0).add (h1.smul (hv.comp h0))

/-- The parameter region `{0 < t < χ, sG(t) < λ < 0}` of the passages. -/
def slabD (θ : ℝ) (K : Set ℝ²) (χ : ℝ) : Set ℝ² :=
  slab (Ioo 0 χ) (fun t => sin θ * armGc θ K t) (fun _ => 0)

theorem encard_passD {χ : ℝ} (hχθ : χ ≤ θ) (z : ℝ²) :
    (passD θ K χ z).encard = {p ∈ slabD θ K χ | fanB θ K p = z}.encard := by
  have hinj : InjOn (fun p : ℝ² => p 0) {p ∈ slabD θ K χ | fanB θ K p = z} := by
    rintro p ⟨-, hp⟩ p' ⟨-, hp'⟩ h0
    simp only at h0
    unfold fanB at hp hp'
    rw [h0] at hp
    have h1 : p 1 = p' 1 := by
      have e1 := inner_add_v_be_sub θ K (p' 0) (p 1)
      have e2 := inner_add_v_be_sub θ K (p' 0) (p' 1)
      rw [hp] at e1; rw [hp'] at e2
      rw [← e1, ← e2]
    ext i; fin_cases i
    · exact h0
    · exact h1
  rw [← hinj.encard_image]
  congr 1
  ext t; constructor
  · rintro ⟨ht, l, hl0, hl1, rfl⟩
    refine ⟨!₂[t, l], ⟨⟨ht, ?_, hl1⟩, by simp [fanB]⟩, rfl⟩
    show sin θ * armGc θ K t < l
    rw [armGc_eq ⟨ht.1.le, ht.2.le.trans hχθ⟩]; exact hl0
  · rintro ⟨p, ⟨⟨ht, hl0, hl1⟩, hp⟩, rfl⟩
    refine ⟨ht, p 1, ?_, hl1, hp.symm⟩
    rw [← armGc_eq ⟨ht.1.le, ht.2.le.trans hχθ⟩]; exact hl0

/-- **The integral of `n_D`**: `∫ n_D = ½ ∫_0^χ (sG⁻)² dt`. -/
theorem lintegral_passD (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K) {χ : ℝ}
    (hχ : 0 < χ) (hχθ : χ < θ) :
    ∫⁻ z, (((passD θ K χ z).encard : ℕ∞) : ℝ≥0∞) =
      ENNReal.ofReal (1 / 2 * ∫ t in (0 : ℝ)..χ, (sin θ * max (-armG θ K t) 0) ^ 2) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ
  have hGc := continuous_armGc hθ1 hθπ hK
  have hlo : Measurable fun t => sin θ * armGc θ K t := measurable_const.mul hGc.measurable
  have hSm : MeasurableSet (slabD θ K χ) :=
    measurableSet_slab measurableSet_Ioo hlo measurable_const
  have hSI : ∀ p ∈ slabD θ K χ, p 0 ∈ Ioo 0 θ := fun p hp => ⟨hp.1.1, hp.1.2.trans hχθ⟩
  have hdet : ∀ p ∈ slabD θ K χ, (dFanB θ K p).det = sin θ * armGc θ K (p 0) - p 1 := by
    intro p hp
    rw [det_fanB, armGc_eq ⟨(hSI p hp).1.le, (hSI p hp).2.le⟩]
  simp_rw [encard_passD hχθ.le]
  rw [lintegral_encard_fiber (continuous_fanB hK.isCap) hSm
    (fun p hp => (hasFDerivAt_fanB hθ1 hθπ hK (hSI p hp)).hasFDerivWithinAt)
    (fun p hp => by rw [hdet p hp]; have := hp.2.1; linarith)]
  rw [setLIntegral_congr_fun hSm (fun p hp => by rw [hdet p hp])]
  have hJ : Measurable fun p : ℝ² => sin θ * armGc θ K (p 0) - p 1 :=
    (measurable_const.mul (hGc.measurable.comp measurable_p0)).sub measurable_p1
  rw [slabD, setLIntegral_slab measurableSet_Ioo hlo measurable_const hJ.abs.ennreal_ofReal]
  rw [← intervalIntegral.integral_const_mul]
  refine lint_Ioo_eq hχ.le ?_ (fun x _ => by positivity) ?_
  · have hG := (continuousOn_armG_reg hθ1 hθπ hK).mono
      (show Icc 0 χ ⊆ Icc 0 θ from fun t ht => ⟨ht.1, by linarith [ht.2]⟩)
    exact continuousOn_const.mul ((continuousOn_const.mul
      (ContinuousOn.sup hG.neg continuousOn_const)).pow 2)
  · intro x hx
    have hGx : armGc θ K x = armG θ K x := armGc_eq ⟨hx.1.le, by linarith [hx.2]⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hGx]
    rcases le_or_gt 0 (armG θ K x) with hG | hG
    · have he : Ioo (sin θ * armG θ K x) 0 = ∅ := Ioo_eq_empty (by nlinarith)
      rw [he, Measure.restrict_empty, lintegral_zero_measure, max_eq_right (by linarith)]
      simp
    · have e : ∀ y : ℝ, |sin θ * armG θ K x - y| = |-(sin θ * armG θ K x) + y| := fun y => by
        rw [abs_sub_comm]; ring_nf
      simp_rw [e]
      rw [lintegral_abs_add_pos (by nlinarith) (by linarith), max_eq_left (by linarith)]
      congr 1; ring

/-! ## The mirror of Lemma 19.4.5 -/

/-- **The mirror of Lemma 19.4.5 at `χ`, pointwise form.** Let `π/2 < θ < π`, `K` a regular cap,
`0 < χ' ≤ χ < θ`, with `K` admissible (the `β`-half of Definition 19.4.1) at `χ` and at `χ'`,
and `G < 0` on `(χ', χ]`. Then for every `z` above the floor outside the null set `excD`, the
passages `n_D(z)` are finite and
`wind(Γ_D, z) + 1_{R_D}(z) ≤ 1_{R_{D'} ∩ N(K)}(z) + n_D(z)`. -/
theorem moveCutD_of_generic (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K)
    {χ' χ : ℝ} (hχ' : 0 < χ') (hχχ' : χ' ≤ χ) (hχθ : χ < θ) (hadm : AdmBe θ χ K)
    (hadm' : AdmBe θ χ' K) (hG : ∀ t ∈ Ioc χ' χ, armG θ K t < 0) {z : ℝ²} (hz1 : 0 < z 1)
    (hz : z ∉ excD θ K χ' χ) :
    (passD θ K χ z).Finite ∧
      wind (cycD θ K χ' χ) z + (tailD θ χ K).indicator 1 z ≤
        (tailD θ χ' K ∩ nicheI θ K).indicator 1 z + (passD θ K χ z).ncard := by
  have hC := hK.isCap
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ
  obtain ⟨h1, h2, h3, h4⟩ := generic_of_notMem_excD hχ' hχθ hz
  have hgen := generic_Ioo_of_notMem_excD hz
  obtain ⟨hRf, hw⟩ := wind_cycD_of_generic hθ1 hθπ hK hχ' hχχ' hχθ hz1 h1 h2 h3 h4
  set R := rayCross (cornerFrD θ K z) χ' χ with hR
  -- every crossing below the corner during `(χ', χ)` is counted with sign `−1`
  have hRi : ∀ t ∈ R, t ∈ Ioo χ' χ ∧ wallBz θ K z t = 0 ∧ 0 < ⟪z - innerC θ K t, v (be t)⟫ := by
    intro t ht
    have hB : wallBz θ K z t = 0 := by
      have := ht.2.1; rw [cornerFrD_zero, neg_eq_zero] at this; exact this
    have hl : 0 < ⟪z - innerC θ K t, v (be t)⟫ := by
      have := ht.2.2; rw [cornerFrD_one] at this; linarith
    refine ⟨⟨lt_of_le_of_ne ht.1.1 fun e => h1 (e ▸ hB),
      lt_of_le_of_ne ht.1.2 fun e => h2 (e ▸ hB)⟩, hB, hl⟩
  have hsgn : ∀ t ∈ R, (SignType.sign (rateD θ K z t) : ℝ) = -1 := by
    intro t ht
    obtain ⟨htI, -, hl⟩ := hRi t ht
    have hGt := hG t ⟨htI.1, htI.2.le⟩
    have : rateD θ K z t < 0 := by unfold rateD; nlinarith
    rw [sign_neg this]; rfl
  have hwR : wind (cycD θ K χ' χ) z = -(R.ncard : ℝ) := by
    rw [hw, finsum_mem_congr rfl hsgn, finsum_mem_neg_distrib _ hRf,
      finsum_mem_eq_finite_toFinset_sum _ hRf, Finset.sum_const, Set.ncard_eq_toFinset_card R hRf]
    simp
  have hcont : Continuous (wallBz θ K z) := continuous_wallBz hθ1 hθπ hC.isCompact hC.nonempty z
  have hbot : wallBz θ K z 0 = z 1 := wallBz_zero hC hθ1 hθπ z
  -- finiteness of the passages
  have hfin : (passD θ K χ z).Finite := by
    have hzs : (zeroSet (fun s => wallBz θ K z s) 0 χ).Finite := by
      refine zeroSet_finite hcont.continuousOn fun t ht => ?_
      have htI : t ∈ Ioo 0 χ := ⟨lt_of_le_of_ne ht.1.1 (fun h => by
          have h0 : wallBz θ K z t = 0 := ht.2
          rw [← h, hbot] at h0; linarith),
        lt_of_le_of_ne ht.1.2 (fun h => h2 (h ▸ ht.2))⟩
      have ht0 : t ∈ Ioo 0 θ := ⟨htI.1, htI.2.trans hχθ⟩
      exact ⟨_, hasDerivAt_wallBz_reg hθ1 hθπ hK z ht0, fun h0 => (hgen t ht0).2 ht.2 (by
        unfold rateD; linarith)⟩
    refine hzs.subset fun t htp => ?_
    obtain ⟨ht, l, -, -, he⟩ := htp
    refine ⟨Ioo_subset_Icc_self ht, ?_⟩
    show wallBz θ K z t = 0
    rw [he]; exact wallBz_add_v_be θ K t l
  refine ⟨hfin, ?_⟩
  have hI2 : (0 : ℝ) ≤ (tailD θ χ' K ∩ nicheI θ K).indicator 1 z :=
    indicator_nonneg (fun _ _ => zero_le_one) z
  have hnD : (0 : ℝ) ≤ (passD θ K χ z).ncard := Nat.cast_nonneg _
  have hRn : (0 : ℝ) ≤ R.ncard := Nat.cast_nonneg _
  by_cases hzD : z ∉ tailD θ χ K
  · rw [indicator_of_notMem hzD, hwR]; linarith
  push Not at hzD
  rw [indicator_of_mem hzD, Pi.one_apply, hwR]
  rcases R.eq_empty_or_nonempty with hRe | hRne
  swap
  · have : (1 : ℝ) ≤ R.ncard := by exact_mod_cast (ncard_pos hRf).2 hRne
    linarith
  rw [hRe, ncard_empty, Nat.cast_zero, neg_zero, zero_add]
  -- follow the last zero of `B_z` before `χ`
  obtain ⟨hzK, -, hBχ, t0, ht0, hBt0⟩ :=
    tailD_sub hθ1 hθπ hC (hχ'.trans_le hχχ') hχθ hadm hzD
  have hBχ' : 0 < wallBz θ K z χ := lt_of_le_of_ne hBχ (Ne.symm h2)
  obtain ⟨τ, hτ, hBτ, hpos⟩ := exists_last_zero ht0.2.le hcont.continuousOn hBt0.le hBχ'
  have hτI : τ ∈ Ioo 0 θ := ⟨by linarith [hτ.1, ht0.1], by linarith [hτ.2]⟩
  have hzeq := eq_add_v_be_of_wallBz hBτ
  set l := ⟪z - innerC θ K τ, v (be τ)⟫ with hl
  have hD := hasDerivAt_wallBz_reg hθ1 hθπ hK z hτI
  have hDge : 0 ≤ l - sin θ * armG θ K τ := by
    by_contra hc; push Not at hc
    obtain ⟨s, hs1, hsI⟩ := ((ev_right_lt' hD hc).and (Ioo_mem_nhdsGT hτ.2)).exists
    rw [hBτ] at hs1
    have := hpos s ⟨hsI.1, hsI.2.le⟩
    linarith
  have hDgt : 0 < l - sin θ * armG θ K τ := lt_of_le_of_ne hDge (fun h => (hgen τ hτI).2 hBτ
    (by unfold rateD; linarith))
  have hl0 : l ≠ 0 := by
    intro h0; apply (hgen τ hτI).1
    rw [hzeq, h0, zero_smul, add_zero]
  rcases lt_or_gt_of_ne hl0 with hln | hlp
  · -- a passage above the corner
    have hmem : τ ∈ passD θ K χ z := ⟨⟨hτI.1, hτ.2⟩, l, by linarith, hln, hzeq⟩
    have : (1 : ℝ) ≤ (passD θ K χ z).ncard := by
      exact_mod_cast (ncard_pos hfin).2 ⟨τ, hmem⟩
    linarith
  · -- an exit from the wedge; it happens before the new cut
    have hτχ' : τ < χ' := by
      by_contra hc; push Not at hc
      rcases hc.lt_or_eq with hlt | heq
      · have hmem : τ ∈ R := ⟨⟨hlt.le, hτ.2.le⟩, by rw [cornerFrD_zero, hBτ, neg_zero],
          by rw [cornerFrD_one]; linarith⟩
        rw [hRe] at hmem; exact hmem
      · exact h1 (heq ▸ hBτ)
    have hBa : 0 < wallBz θ K z χ' := hpos χ' ⟨hτχ', hχχ'⟩
    have hAτ : wallAz θ K z τ < 0 := by
      rw [hzeq, wallAz_add_v_be]; nlinarith
    have hev := wedge_left_of_crossB hθ1 hθπ hK hτI hBτ hAτ hDgt
    obtain ⟨s, hsW, hsI⟩ := (hev.and (Ioo_mem_nhdsLT hτI.1)).exists
    have hBs : wallBz θ K z s < 0 := ((mem_wedgeS_iff hθ1 hθπ K z s).1 hsW).2
    have hmem : z ∈ tailD θ χ' K ∩ nicheI θ K :=
      ⟨tailD'_sub_tailD hθ1 hθπ hC hχ' (hχχ'.trans_lt hχθ) hadm'
        ⟨hzK, hz1, hBa, s, ⟨hsI.1, hsI.2.trans hτχ'⟩, hBs⟩,
        mem_niche_of_wedge ⟨hsI.1.le, by linarith [hsI.2, hτI.2]⟩ hsW⟩
    rw [indicator_of_mem hmem, Pi.one_apply]; linarith

/-- **The mirror of Lemma 19.4.5 at `χ`** ("Reflection and reversal of time give the
corresponding estimate at `χ`", in the proof of Lemma 19.4.5). Let `π/2 < θ < π`, `K` a regular
cap, `0 < χ' ≤ χ < θ`, `K` admissible (the `β`-half of Definition 19.4.1) at `χ` and at `χ'`,
and `G < 0` on `(χ', χ]`. Put `Γ_D` = the corner from `χ'` to `χ` closed along the two
`β`-walls and the floor (`cycD θ K χ' χ`). For almost every `z` above the floor, `n_D(z)` is
finite and `wind(Γ_D, z) + 1_{R_D}(z) ≤ 1_{R_{D'} ∩ N(K)}(z) + n_D(z)`; moreover
`∫ n_D = ½ ∫_0^χ (sG⁻)² dt`, where `n_D` counts passages `z = Ψ(t, λ)` with `0 < t < χ` and
`sG(t) < λ < 0`. -/
theorem lemma_19_4_5_D (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K)
    {χ' χ : ℝ} (hχ' : 0 < χ') (hχχ' : χ' ≤ χ) (hχθ : χ < θ) (hadm : AdmBe θ χ K)
    (hadm' : AdmBe θ χ' K) (hG : ∀ t ∈ Ioc χ' χ, armG θ K t < 0) :
    (∀ᵐ z ∂(volume : Measure ℝ²), 0 < z 1 →
      (passD θ K χ z).Finite ∧
        wind (cycD θ K χ' χ) z + (tailD θ χ K).indicator 1 z ≤
          (tailD θ χ' K ∩ nicheI θ K).indicator 1 z + (passD θ K χ z).ncard) ∧
    ∫⁻ z, (((passD θ K χ z).encard : ℕ∞) : ℝ≥0∞) =
      ENNReal.ofReal (1 / 2 * ∫ t in (0 : ℝ)..χ, (sin θ * max (-armG θ K t) 0) ^ 2) := by
  refine ⟨?_, lintegral_passD hθ1 hθπ hK (hχ'.trans_le hχχ') hχθ⟩
  filter_upwards [compl_mem_ae_iff.2 (volume_excD hθ1 hθπ hK χ' χ)] with z hz hz1
  exact moveCutD_of_generic hθ1 hθπ hK hχ' hχχ' hχθ hadm hadm' hG hz1 hz

/-- The mirror of Lemma 19.4.5 at the adapted cut `χ' = inf {t ∈ [m, χ] : G < 0 on (t, χ]}` of
Section 19.4, for a split point `m ∈ (0, χ]`. -/
theorem lemma_19_4_5_D_adapt (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K)
    {χ m : ℝ} (hm : 0 < m) (hmχ : m ≤ χ) (hχθ : χ < θ) (hadm : AdmBe θ χ K)
    (hadm' : AdmBe θ (adaptR θ K χ m) K) :
    (∀ᵐ z ∂(volume : Measure ℝ²), 0 < z 1 →
      (passD θ K χ z).Finite ∧
        wind (cycD θ K (adaptR θ K χ m) χ) z + (tailD θ χ K).indicator 1 z ≤
          (tailD θ (adaptR θ K χ m) K ∩ nicheI θ K).indicator 1 z + (passD θ K χ z).ncard) ∧
    ∫⁻ z, (((passD θ K χ z).encard : ℕ∞) : ℝ≥0∞) =
      ENNReal.ofReal (1 / 2 * ∫ t in (0 : ℝ)..χ, (sin θ * max (-armG θ K t) 0) ^ 2) :=
  lemma_19_4_5_D hθ1 hθπ hK (hm.trans_le (adaptR_mem hmχ).1) (adaptR_mem hmχ).2 hχθ hadm hadm'
    fun _ hx => armG_neg_of_adaptR_lt hmχ hx

end AngledSofa.Obtuse.PatternI
