import OMAStatements.S_mo_267356

-- Credit: @max-x-x

open OMA.S_mo_267356

namespace HeckeCharacter

private noncomputable def mob (a b c d : ℝ) (z : ℂ) : ℂ :=
  ((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ))

private theorem denom_ne {a b c d : ℝ} {z : ℂ} (hd : 0 < a * d - b * c)
    (hz : 0 < z.im) : (c : ℂ) * z + (d : ℂ) ≠ 0 := by
  intro h
  have hc : c = 0 := by
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.zero_im] at him
    exact (mul_eq_zero.mp him).resolve_right (ne_of_gt hz)
  have hdz : d = 0 := by simpa [hc] using h
  simp [hc, hdz] at hd

private theorem mob_pos {a b c d : ℝ} {z : ℂ} (hd : 0 < a * d - b * c)
    (hz : 0 < z.im) : 0 < (mob a b c d z).im := by
  unfold mob
  simp only [Complex.div_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.add_re, Complex.mul_re, sub_zero, ← sub_div]
  apply div_pos _ (Complex.normSq_pos.mpr (denom_ne hd hz))
  convert mul_pos hd hz using 1
  ring

private theorem mob_comp {a b c d e f g h : ℝ} {z : ℂ}
    (hi : 0 < e * h - f * g) (hz : 0 < z.im) :
    mob a b c d (mob e f g h z) =
      mob (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) z := by
  have hn := denom_ne hi hz
  let u : ℂ := (e : ℂ) * z + (f : ℂ)
  let v : ℂ := (g : ℂ) * z + (h : ℂ)
  have hv : v ≠ 0 := hn
  have clear (x y : ℂ) : x * (u / v) + y = (x * u + y * v) / v := by
    apply (eq_div_iff hv).2
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hv]
  unfold mob
  change (((a : ℂ) * (u / v)) + b) / (((c : ℂ) * (u / v)) + d) = _
  rw [clear, clear, div_div_div_cancel_right₀ hv]
  simp only [u, v, Complex.ofReal_add, Complex.ofReal_mul]
  congr 1 <;> ring

private noncomputable def shear (z : ℂ) : ℂ := mob 1 0 4 1 z
private noncomputable def step (z : ℂ) : ℂ := mob 1 (-1) 4 (-3) z
private noncomputable def scale (z : ℂ) : ℂ := mob 3 0 0 1 z
private noncomputable def fold (j : ℝ) (z : ℂ) : ℂ := mob 1 j 0 3 z

private theorem shear_pos {z : ℂ} (hz : 0 < z.im) : 0 < (shear z).im :=
  mob_pos (by norm_num) hz

private theorem step_pos {z : ℂ} (hz : 0 < z.im) : 0 < (step z).im :=
  mob_pos (by norm_num) hz

private theorem scale_pos {z : ℂ} (hz : 0 < z.im) : 0 < (scale z).im :=
  mob_pos (by norm_num) hz

private theorem fold_pos (j : ℝ) {z : ℂ} (hz : 0 < z.im) : 0 < (fold j z).im :=
  mob_pos (by norm_num) hz

private theorem shift_pos (r : ℝ) {z : ℂ} (hz : 0 < z.im) :
    0 < (z + (r : ℂ)).im := by simpa using hz

-- These four identities give the permutation of the summands under the shear.
private theorem act_scale {z : ℂ} (hz : 0 < z.im) :
    step (scale (shear z)) = fold 1 z := by
  simp only [step, scale, shear, fold]
  rw [mob_comp (by norm_num) hz]
  norm_num
  rw [mob_comp (by norm_num) hz]
  norm_num [mob]
  ring

private theorem act_fold_zero {z : ℂ} (hz : 0 < z.im) :
    shear (shear (shear (fold 0 z))) = fold 0 (shear z) := by
  simp only [shear, fold]
  rw [mob_comp (by norm_num) hz, mob_comp (by norm_num) hz]
  norm_num
  rw [mob_comp (by norm_num) hz]
  norm_num
  rw [mob_comp (by norm_num) hz]
  norm_num

private theorem act_fold_one {z : ℂ} (hz : 0 < z.im) :
    step (step (step (fold 2 z))) = fold 1 (shear z) := by
  simp only [step, fold, shear]
  rw [mob_comp (by norm_num) hz, mob_comp (by norm_num) hz]
  norm_num
  rw [mob_comp (by norm_num) hz]
  norm_num
  rw [mob_comp (by norm_num) hz]
  norm_num

private theorem act_fold_two {z : ℂ} (hz : 0 < z.im) :
    step (fold 2 (shear z)) = scale z + 1 := by
  simp only [step, fold, shear, scale]
  rw [mob_comp (by norm_num) hz]
  norm_num
  rw [mob_comp (by norm_num) hz]
  norm_num [mob]
  ring

private noncomputable def ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 8)

private theorem zeta_power (n : ℕ) :
    ζ ^ n = Complex.exp (2 * (n : ℂ) * Real.pi * Complex.I / 8) := by
  rw [ζ, ← Complex.exp_nat_mul]
  congr 1
  ring

private theorem zeta_eighth : ζ ^ 8 = 1 := by
  rw [zeta_power, ← Complex.exp_two_pi_mul_I]
  congr 1
  push_cast
  ring

private theorem step_fixed {f : ℂ → ℂ}
    (hT : ∀ w : ℂ, 0 < w.im → f (w + 1) = ζ * f w)
    (hR : ∀ w : ℂ, 0 < w.im → f (shear w) = ζ * f w)
    {w : ℂ} (hw : 0 < w.im) : f (step w) = f w := by
  have hpos : 0 < (w - 1).im := by simpa using hw
  have hs : step w = shear (w - 1) := by
    unfold step shear mob
    push_cast
    congr 1 <;> ring
  have ht := hT (w - 1) hpos
  rw [sub_add_cancel] at ht
  rw [hs, hR _ hpos, ← ht]

private theorem go (f : ℂ → ℂ)
    (hT : ∀ w : ℂ, 0 < w.im → f (w + 1) = ζ * f w)
    (hR : ∀ w : ℂ, 0 < w.im → f (shear w) = ζ * f w)
    {z : ℂ} (hz : 0 < z.im) :
    heckeG f (z + 1) = ζ ^ 3 * heckeG f z ∧
      heckeG f (shear z) = ζ ^ 3 * heckeG f z := by
  have h2 : Complex.exp (4 * Real.pi * Complex.I / 8) = ζ ^ 2 := by
    rw [zeta_power]
    congr 1
    push_cast
    ring
  have h5 : Complex.exp (10 * Real.pi * Complex.I / 8) = ζ ^ 5 := by
    rw [zeta_power]
    congr 1
    push_cast
    ring
  have hformula (w : ℂ) : heckeG f w =
      f (3 * w) + f (w / 3) + ζ ^ 5 * f ((w + 1) / 3) + ζ ^ 2 * f ((w + 2) / 3) := by
    rw [heckeG, h2, h5]
  have hformula' (w : ℂ) : heckeG f w =
      f (scale w) + f (fold 0 w) + ζ ^ 5 * f (fold 1 w) + ζ ^ 2 * f (fold 2 w) := by
    simpa [scale, fold, mob] using hformula w
  constructor
  · have hpos : 0 < (3 * z).im := by simpa [scale, mob] using scale_pos hz
    have hpos' : 0 < (z / 3).im := by simpa [fold, mob] using fold_pos 0 hz
    have h₁ := hT (3 * z) hpos
    have h₂ := hT (3 * z + 1) (by simpa using shift_pos 1 hpos)
    have h₃ := hT (3 * z + 2) (by simpa using shift_pos 2 hpos)
    rw [show (3 * z + 1) + 1 = 3 * z + 2 by ring] at h₂
    rw [h₂, h₁] at h₃
    rw [hformula, hformula,
      show 3 * (z + 1) = (3 * z + 2) + 1 by ring, h₃,
      show ((z + 1) + 1) / 3 = (z + 2) / 3 by ring,
      show ((z + 1) + 2) / 3 = z / 3 + 1 by ring, hT _ hpos']
    linear_combination -(f ((z + 1) / 3)) * zeta_eighth
  · have h₁ : f (scale (shear z)) = f (fold 1 z) := by
      rw [← act_scale hz, step_fixed hT hR (scale_pos (shear_pos hz))]
    have h₂ : f (fold 0 (shear z)) = ζ * (ζ * (ζ * f (fold 0 z))) := by
      have hw := fold_pos 0 hz
      rw [← act_fold_zero hz, hR _ (shear_pos (shear_pos hw)), hR _ (shear_pos hw), hR _ hw]
    have h₃ : f (fold 1 (shear z)) = f (fold 2 z) := by
      have hw := fold_pos 2 hz
      rw [← act_fold_one hz, step_fixed hT hR (step_pos (step_pos hw)),
        step_fixed hT hR (step_pos hw), step_fixed hT hR hw]
    have h₄ : f (fold 2 (shear z)) = ζ * f (scale z) := by
      rw [← step_fixed hT hR (fold_pos 2 (shear_pos hz)), act_fold_two hz, hT _ (scale_pos hz)]
    rw [hformula', hformula', h₁, h₂, h₃, h₄]
    linear_combination -(f (fold 1 z)) * zeta_eighth

theorem solution : type_of% @OMA.S_mo_267356.main := by
  intro f hT hR z hz
  have hR' (w : ℂ) (hw : 0 < w.im) : f (shear w) = ζ * f w := by
    simpa [shear, mob, ζ] using hR w hw
  have h := go f hT hR' hz
  have hpow : ζ ^ 3 = Complex.exp (6 * Real.pi * Complex.I / 8) := by
    rw [zeta_power]
    congr 1
    push_cast
    ring
  simpa [hpow, shear, mob] using h

end HeckeCharacter

theorem OMA.solution : type_of% @OMA.S_mo_267356.main := by
  exact HeckeCharacter.solution
