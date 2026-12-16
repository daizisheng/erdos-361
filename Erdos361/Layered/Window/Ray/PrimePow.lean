import Erdos361.Layered.Window.Ray.KneserTools

/-! # WIN ray-price lemma: hitting a target of order `p` in `ZMod (p^e)`

In `ZMod (p^e)`, if `p^(e-1) ∣ γ.val` (γ of order `p`) and `z ≠ 0`, then `t • z = γ` for some
`1 ≤ t ≤ (p-1)·(o/p)` where `o = addOrderOf z ∣ p^e`, `p ∣ o`; and `o ∣ p^(e-1)` when `p ∣ z.val`. -/

set_option autoImplicit false
namespace Shortcut.WIN.Ray

theorem hit_target {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (z γ : ZMod (p ^ e)) (hz : z ≠ 0)
    (hγ : γ ≠ 0) (hγp : p ^ (e - 1) ∣ γ.val) :
    ∃ t o : ℕ, 1 ≤ t ∧ t • z = γ ∧ o ∣ p ^ e ∧ p ∣ o ∧ t ≤ (p - 1) * (o / p) ∧
      (p ∣ z.val → o ∣ p ^ (e - 1)) := by
  have hp1 := hp.one_lt
  haveI hNZ : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  set o := addOrderOf z with ho
  have hodvd : o ∣ p ^ e := by
    have := addOrderOf_dvd_card (x := z)
    simpa [ZMod.card] using this
  obtain ⟨j, hje, hoj⟩ := (Nat.dvd_prime_pow hp).mp hodvd
  have hj : 1 ≤ j := by
    by_contra h
    have : j = 0 := by omega
    rw [this, pow_zero] at hoj
    exact hz (AddMonoid.addOrderOf_eq_one_iff.mp hoj)
  set x := p ^ (j - 1) • z with hx
  have hx0 : x ≠ 0 := by
    intro h
    have := addOrderOf_dvd_of_nsmul_eq_zero h
    rw [← ho, hoj] at this
    have := Nat.pow_dvd_pow_iff_le_right hp1 |>.mp this
    omega
  have hpx : p • x = 0 := by
    rw [hx, smul_smul, ← pow_succ', show j - 1 + 1 = j by omega, ← hoj, ho]
    exact addOrderOf_nsmul_eq_zero z
  set M := p ^ (e - 1) with hM
  have hpe : p ^ e = M * p := by rw [hM, ← pow_succ, show e - 1 + 1 = e by omega]
  have hMx : M ∣ x.val := by
    have h1 : ((p * x.val : ℕ) : ZMod (p ^ e)) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, hpx]
    rw [ZMod.natCast_eq_zero_iff] at h1
    have h2 : M * p ∣ x.val * p := by rw [← hpe, mul_comm]; exact h1
    exact Nat.dvd_of_mul_dvd_mul_right hp.pos h2
  obtain ⟨i, hi⟩ := hMx
  obtain ⟨s, hs⟩ := hγp
  have hMpos : 0 < M := by positivity
  have hilt : i < p := by
    have := ZMod.val_lt x
    rw [hi, hpe] at this
    exact Nat.lt_of_mul_lt_mul_left this
  have hslt : s < p := by
    have := ZMod.val_lt γ
    rw [hs, hpe] at this
    exact Nat.lt_of_mul_lt_mul_left this
  have hi0 : i ≠ 0 := by
    intro h; apply hx0
    rw [← ZMod.val_eq_zero, hi, h, mul_zero]
  have hs0 : s ≠ 0 := by
    intro h; apply hγ
    rw [← ZMod.val_eq_zero, hs, h, mul_zero]
  haveI hF : Fact p.Prime := ⟨hp⟩
  have hip : (i : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h; exact hi0 (Nat.eq_zero_of_dvd_of_lt h hilt)
  set c := ((s : ZMod p) * (i : ZMod p)⁻¹).val with hc
  have hcp : c < p := ZMod.val_lt _
  have hcis : c * i ≡ s [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, hc, ZMod.natCast_zmod_val, mul_assoc,
      inv_mul_cancel₀ hip, mul_one]
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, zero_mul] at hcis
    have := (Nat.modEq_zero_iff_dvd.mp hcis.symm)
    exact hs0 (Nat.eq_zero_of_dvd_of_lt this hslt)
  refine ⟨c * p ^ (j - 1), o, ?_, ?_, hodvd, ?_, ?_, ?_⟩
  · exact Nat.mul_pos (Nat.pos_of_ne_zero hc0) (by positivity)
  · rw [mul_smul, ← hx]
    rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val γ, nsmul_eq_mul, ← Nat.cast_mul,
      ZMod.natCast_eq_natCast_iff, hi, hs, hpe]
    have := Nat.ModEq.mul_left' M hcis
    calc c * (M * i) = M * (c * i) := by ring
      _ ≡ M * s [MOD M * p] := this
  · rw [hoj]; exact dvd_pow_self p (by omega)
  · rw [hoj, show p ^ j = p ^ (j - 1) * p by rw [← pow_succ, show j - 1 + 1 = j by omega],
      Nat.mul_div_cancel _ hp.pos]
    exact Nat.mul_le_mul_right _ (by omega)
  · intro hzp
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [← ZMod.natCast_zmod_val z, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    have : M * p ∣ M * z.val := Nat.mul_dvd_mul_left M hzp
    rwa [← hpe] at this

end Shortcut.WIN.Ray
