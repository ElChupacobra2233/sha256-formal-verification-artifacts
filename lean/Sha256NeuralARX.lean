/-
  SHA-256 Neural-Distinguisher Symbolic Law Formalization (Lean 4 / BitVec 32)
  Extracted by src/neural_to_lean.py ("THE SHOVEL") from RTX 5060 neural distinguishers.
  Zero duplicates of Sha256ARX.lean & Sha256AutoARX.lean; zero sorry; zero custom axioms.
-/
import Std.Tactic.BVDecide

namespace Sha256NeuralARX

def ch (x y z : BitVec 32) : BitVec 32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

def maj (x y z : BitVec 32) : BitVec 32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def rotr (x : BitVec 32) (n : Nat) : BitVec 32 :=
  x.rotateRight n

def Sigma0 (x : BitVec 32) : BitVec 32 :=
  rotr x 2 ^^^ rotr x 13 ^^^ rotr x 22

def Sigma1 (x : BitVec 32) : BitVec 32 :=
  rotr x 6 ^^^ rotr x 11 ^^^ rotr x 25

structure State where
  a : BitVec 32
  b : BitVec 32
  c : BitVec 32
  d : BitVec 32
  e : BitVec 32
  f : BitVec 32
  g : BitVec 32
  h : BitVec 32
  deriving Repr, DecidableEq

def t1Of (s : State) (w k : BitVec 32) : BitVec 32 :=
  s.h + Sigma1 s.e + ch s.e s.f s.g + k + w

def t2Of (s : State) : BitVec 32 :=
  Sigma0 s.a + maj s.a s.b s.c

def roundStep (s : State) (w k : BitVec 32) : State :=
  let t1 := t1Of s w k
  let t2 := t2Of s
  { a := t1 + t2
    b := s.a
    c := s.b
    d := s.c
    e := s.d + t1
    f := s.e
    g := s.f
    h := s.g }

def addIV (s iv : State) : State :=
  { a := s.a + iv.a
    b := s.b + iv.b
    c := s.c + iv.c
    d := s.d + iv.d
    e := s.e + iv.e
    f := s.f + iv.f
    g := s.g + iv.g
    h := s.h + iv.h }

private theorem State.ext {s t : State}
    (ha : s.a = t.a) (hb : s.b = t.b) (hc : s.c = t.c) (hd : s.d = t.d)
    (he : s.e = t.e) (hf : s.f = t.f) (hg : s.g = t.g) (hh : s.h = t.h) : s = t := by
  cases s; cases t; simp_all

private theorem r1_w0_msb1_state (s : State) (w0 k0 : BitVec 32) :
    roundStep s (w0 ^^^ 0x80000000#32) k0 =
      { (roundStep s w0 k0) with
        a := (roundStep s w0 k0).a ^^^ 0x80000000#32
        e := (roundStep s w0 k0).e ^^^ 0x80000000#32 } := by
  dsimp only [roundStep, t1Of, t2Of, Sigma0, Sigma1, ch, maj, rotr]
  apply State.ext <;> first | rfl | bv_decide

private theorem r1_w0_lsb1_state (s : State) (w0 k0 : BitVec 32) :
    let s1  := roundStep s w0 k0
    let s1' := roundStep s (w0 ^^^ 1#32) k0
    ((s1'.a ^^^ s1.a) &&& 1#32) = 1#32 ∧ ((s1'.e ^^^ s1.e) &&& 1#32) = 1#32 := by
  dsimp only [roundStep, t1Of, t2Of, Sigma0, Sigma1, ch, maj, rotr]
  refine ⟨?_, ?_⟩ <;> bv_decide

/-! ## Family 1: Local-Collision (lc_w0124) Multi-Round Neural-Extracted Laws -/

theorem lc_2r_ae2_low7_zero_leak (s : State) (w0 w1 k0 k1 : BitVec 32) :
    let s2  := roundStep (roundStep s w0 k0) w1 k1
    let s2' := roundStep (roundStep s (w0 ^^^ 0x80000000#32) k0) (w1 ^^^ 0x82100040#32) k1
    ((s2'.a ^^^ s2.a) &&& 0x7F#32) = 0#32 ∧
    ((s2'.e ^^^ s2.e) &&& 0x7F#32) = 0#32 := by
  dsimp only
  rw [r1_w0_msb1_state]
  dsimp only [roundStep, t1Of, t2Of, Sigma0, Sigma1, ch, maj, rotr]
  generalize (s.h + (s.e.rotateRight 6 ^^^ s.e.rotateRight 11 ^^^ s.e.rotateRight 25) +
    ((s.e &&& s.f) ^^^ ((~~~s.e) &&& s.g)) + k0 + w0) = t10
  generalize ((s.a.rotateRight 2 ^^^ s.a.rotateRight 13 ^^^ s.a.rotateRight 22) +
    ((s.a &&& s.b) ^^^ (s.a &&& s.c) ^^^ (s.b &&& s.c))) = t20
  refine ⟨?_, ?_⟩ <;> bv_decide

theorem lc_2r_e2_low20_zero_leak_b6_align (s : State) (w0 w1 k0 k1 : BitVec 32)
    (halign : ((Sigma1 (roundStep s w0 k0).e ^^^ w1) &&& 0x40#32) ≠ 0#32) :
    let s2  := roundStep (roundStep s w0 k0) w1 k1
    let s2' := roundStep (roundStep s (w0 ^^^ 0x80000000#32) k0) (w1 ^^^ 0x82100040#32) k1
    ((s2'.e ^^^ s2.e) &&& 0x000FFFFF#32) = 0#32 := by
  dsimp only at halign ⊢
  rw [r1_w0_msb1_state]
  dsimp only [roundStep, t1Of, Sigma1, ch, rotr] at halign ⊢
  bv_decide

theorem lc_2r_e2_low25_zero_leak_b6_b20_align (s : State) (w0 w1 k0 k1 : BitVec 32)
    (halign : ((Sigma1 (roundStep s w0 k0).e ^^^ w1) &&& 0x00100040#32) = 0x00100040#32) :
    let s2  := roundStep (roundStep s w0 k0) w1 k1
    let s2' := roundStep (roundStep s (w0 ^^^ 0x80000000#32) k0) (w1 ^^^ 0x82100040#32) k1
    ((s2'.e ^^^ s2.e) &&& 0x01FFFFFF#32) = 0#32 := by
  dsimp only at halign ⊢
  rw [r1_w0_msb1_state]
  dsimp only [roundStep, t1Of, Sigma1, ch, rotr] at halign ⊢
  bv_decide

theorem lc_2r_e2_exact_32bit_cancel (s : State) (w0 w1 k0 k1 : BitVec 32)
    (halign : ((Sigma1 (roundStep s w0 k0).e ^^^ w1) &&& 0x02100040#32) = 0x02100040#32)
    (hef : ((s.e ^^^ s.f) &&& 0x80000000#32) ≠ 0#32) :
    let s2  := roundStep (roundStep s w0 k0) w1 k1
    let s2' := roundStep (roundStep s (w0 ^^^ 0x80000000#32) k0) (w1 ^^^ 0x82100040#32) k1
    s2'.e = s2.e := by
  dsimp only at halign ⊢
  rw [r1_w0_msb1_state]
  dsimp only [roundStep, t1Of, Sigma1, ch, rotr] at halign ⊢
  bv_decide

theorem lc_r3_step_e3_exact_when_e2_msb1 (s2 : State) (a2p w2 k2 : BitVec 32)
    (he2 : (s2.e &&& 0x80000000#32) ≠ 0#32) :
    let s2' : State := { s2 with a := a2p, b := s2.b ^^^ 0x80000000#32, f := s2.f ^^^ 0x80000000#32 }
    (roundStep s2' (w2 ^^^ 0x80000000#32) k2).e = (roundStep s2 w2 k2).e := by
  dsimp only [roundStep, t1Of, Sigma1, ch, rotr]
  bv_decide

theorem lc_r4_step_e4_low7_clean_from_a2_low7 (s3 : State) (a3p b3p c3p d3p w3 k3 : BitVec 32)
    (hd : ((d3p ^^^ s3.d) &&& 0x7F#32) = 0#32) :
    let s3' : State := { s3 with a := a3p, b := b3p, c := c3p, d := d3p, g := s3.g ^^^ 0x80000000#32 }
    (((roundStep s3' w3 k3).e ^^^ (roundStep s3 w3 k3).e) &&& 0x7F#32) = 0#32 := by
  dsimp only [roundStep, t1Of, Sigma1, ch, rotr]
  bv_decide

theorem lc_r5_step_e5_exact_when_a3_e4_clean (s4 : State) (a4p b4p c4p w4 k4 : BitVec 32) :
    let s4' : State := { s4 with a := a4p, b := b4p, c := c4p, h := s4.h ^^^ 0x80000000#32 }
    (roundStep s4' (w4 ^^^ 0x80000000#32) k4).e = (roundStep s4 w4 k4).e := by
  dsimp only [roundStep, t1Of, Sigma1, ch, rotr]
  bv_decide

theorem lc_r5_step_e5_low7_when_a3_low7_clean (s4 : State) (a4p b4p c4p d4p w4 k4 : BitVec 32)
    (hd : ((d4p ^^^ s4.d) &&& 0x7F#32) = 0#32) :
    let s4' : State := { s4 with a := a4p, b := b4p, c := c4p, d := d4p, h := s4.h ^^^ 0x80000000#32 }
    (((roundStep s4' (w4 ^^^ 0x80000000#32) k4).e ^^^ (roundStep s4 w4 k4).e) &&& 0x7F#32) = 0#32 := by
  dsimp only [roundStep, t1Of, Sigma1, ch, rotr]
  bv_decide

theorem lc_r5_efgh_clean_4words (s4 : State) (a4p b4p c4p w4 k4 : BitVec 32) :
    let s4' : State := { s4 with a := a4p, b := b4p, c := c4p, h := s4.h ^^^ 0x80000000#32 }
    let s5  := roundStep s4 w4 k4
    let s5' := roundStep s4' (w4 ^^^ 0x80000000#32) k4
    s5'.e = s5.e ∧ s5'.f = s5.f ∧ s5'.g = s5.g ∧ s5'.h = s5.h := by
  dsimp only [roundStep, t1Of, Sigma1, ch, rotr]
  refine ⟨?_, rfl, rfl, rfl⟩
  bv_decide

/-! ## Family 2: Single-Bit LSB (w0_lsb1) Carry-Firewall & Cancellation Laws -/

theorem lsb1_1r_ae_lsb_flip (s : State) (w0 k0 : BitVec 32) :
    let s1  := roundStep s w0 k0
    let s1' := roundStep s (w0 ^^^ 1#32) k0
    ((s1'.a ^^^ s1.a) &&& 1#32) = 1#32 ∧ ((s1'.e ^^^ s1.e) &&& 1#32) = 1#32 :=
  r1_w0_lsb1_state s w0 k0

theorem lsb1_1r_e1_low6_no_carry6 (s : State) (w0 k0 : BitVec 32)
    (hw0 : (w0 &&& 1#32) = 0#32)
    (he1 : ((roundStep s w0 k0).e &&& 0x3F#32) ≠ 0x3F#32) :
    let s1  := roundStep s w0 k0
    let s1' := roundStep s (w0 ^^^ 1#32) k0
    ((s1'.e ^^^ s1.e) &&& 0x40#32) = 0#32 := by
  dsimp only [roundStep, t1Of, Sigma1, ch, rotr] at he1 ⊢
  bv_decide

theorem lsb1_2r_e2_lsb_flip_cond (s : State) (w0 w1 k0 k1 : BitVec 32)
    (hef : ((s.e ^^^ s.f) &&& 1#32) ≠ 0#32)
    (hnc1 : ((roundStep s w0 k0).e &&& 0x3E#32) ≠ 0x3E#32)
    (hnc0 : ((roundStep s w0 k0).e &&& 0x3E#32) ≠ 0#32) :
    let s2  := roundStep (roundStep s w0 k0) w1 k1
    let s2' := roundStep (roundStep s (w0 ^^^ 1#32) k0) w1 k1
    ((s2'.e ^^^ s2.e) &&& 1#32) = 1#32 := by
  dsimp only [roundStep, t1Of, Sigma1, ch, rotr] at hnc1 hnc0 ⊢
  generalize (s.h + (s.e.rotateRight 6 ^^^ s.e.rotateRight 11 ^^^ s.e.rotateRight 25) +
    ((s.e &&& s.f) ^^^ ((~~~s.e) &&& s.g)) + k0) = base at hnc1 hnc0 ⊢
  bv_decide

theorem lsb1_2r_a2_lsb_cancel_sigma_clean (s : State) (w0 w1 k0 k1 : BitVec 32)
    (hef : ((s.e ^^^ s.f) &&& 1#32) ≠ 0#32)
    (hab : ((s.a ^^^ s.b) &&& 1#32) ≠ 0#32)
    (hs1 : ((Sigma1 (roundStep s (w0 ^^^ 1#32) k0).e ^^^ Sigma1 (roundStep s w0 k0).e) &&& 1#32) = 0#32)
    (hs0 : ((Sigma0 (roundStep s (w0 ^^^ 1#32) k0).a ^^^ Sigma0 (roundStep s w0 k0).a) &&& 1#32) = 0#32) :
    let s2  := roundStep (roundStep s w0 k0) w1 k1
    let s2' := roundStep (roundStep s (w0 ^^^ 1#32) k0) w1 k1
    ((s2'.a ^^^ s2.a) &&& 1#32) = 0#32 := by
  dsimp only [roundStep, t1Of, t2Of, Sigma0, Sigma1, ch, maj, rotr] at hs1 hs0 ⊢
  generalize (s.h + (s.e.rotateRight 6 ^^^ s.e.rotateRight 11 ^^^ s.e.rotateRight 25) +
    ((s.e &&& s.f) ^^^ ((~~~s.e) &&& s.g)) + k0) = base at hs1 hs0 ⊢
  generalize ((s.a.rotateRight 2 ^^^ s.a.rotateRight 13 ^^^ s.a.rotateRight 22) +
    ((s.a &&& s.b) ^^^ (s.a &&& s.c) ^^^ (s.b &&& s.c))) = t20 at hs0 ⊢
  generalize hse1 : (s.d + (base + w0)) = e1 at hs1 ⊢
  generalize hse1p : (s.d + (base + (w0 ^^^ 1#32))) = e1p at hs1 ⊢
  generalize hsa1 : (base + w0 + t20) = a1 at hs0 ⊢
  generalize hsa1p : (base + (w0 ^^^ 1#32) + t20) = a1p at hs0 ⊢
  have he_lsb : ((e1p ^^^ e1) &&& 1#32) = 1#32 := by rw [← hse1, ← hse1p]; bv_decide
  have ha_lsb : ((a1p ^^^ a1) &&& 1#32) = 1#32 := by rw [← hsa1, ← hsa1p]; bv_decide
  clear hse1 hse1p hsa1 hsa1p
  bv_decide

/-! ## Family 3: Output-Addition (addIV) Modular vs XOR Saliency Laws -/

theorem output_mod_zero_mask_iv_invariant (x y iv mask : BitVec 32)
    (h : ((y - x) &&& mask) = 0#32) :
    (((y + iv) - (x + iv)) &&& mask) = 0#32 := by
  bv_decide

theorem output_xor_low7_iv_invariant (x y iv : BitVec 32)
    (h : ((y ^^^ x) &&& 0x7F#32) = 0#32) :
    (((y + iv) ^^^ (x + iv)) &&& 0x7F#32) = 0#32 := by
  bv_decide

theorem output_digest_t1_iv_dual_elim (s iv : State) (w k wp kp : BitVec 32) :
    let s1  := roundStep s w k
    let s1' := roundStep s wp kp
    let h1  := addIV s1 iv
    let h2  := addIV s1' iv
    (h2.a - h1.a) - (h2.e - h1.e) = (s1'.a - s1'.e) - (s1.a - s1.e) := by
  dsimp only
  dsimp only [addIV]
  generalize (roundStep s w k).a = a1
  generalize (roundStep s w k).e = e1
  generalize (roundStep s wp kp).a = a2
  generalize (roundStep s wp kp).e = e2
  generalize iv.a = iva
  generalize iv.e = ive
  have ha : (a2 + iva) - (a1 + iva) = a2 - a1 := by bv_decide
  have he : (e2 + ive) - (e1 + ive) = e2 - e1 := by bv_decide
  rw [ha, he]
  bv_decide

theorem output_digest_w_free_d_recovery (s iv : State) (w k : BitVec 32) :
    let hOut := addIV (roundStep s w k) iv
    (hOut.e - iv.e) - (hOut.a - iv.a) + Sigma0 (hOut.b - iv.b) +
      maj (hOut.b - iv.b) (hOut.c - iv.c) (hOut.d - iv.d) = s.d := by
  dsimp only [addIV, roundStep, t1Of, t2Of, Sigma0, maj, rotr]
  bv_decide

/-! ## Axiom Cleanliness Verification -/
#print axioms lc_2r_ae2_low7_zero_leak
#print axioms lc_2r_e2_low20_zero_leak_b6_align
#print axioms lc_2r_e2_low25_zero_leak_b6_b20_align
#print axioms lc_2r_e2_exact_32bit_cancel
#print axioms lc_r3_step_e3_exact_when_e2_msb1
#print axioms lc_r4_step_e4_low7_clean_from_a2_low7
#print axioms lc_r5_step_e5_exact_when_a3_e4_clean
#print axioms lc_r5_step_e5_low7_when_a3_low7_clean
#print axioms lc_r5_efgh_clean_4words
#print axioms lsb1_1r_ae_lsb_flip
#print axioms lsb1_1r_e1_low6_no_carry6
#print axioms lsb1_2r_e2_lsb_flip_cond
#print axioms lsb1_2r_a2_lsb_cancel_sigma_clean
#print axioms output_mod_zero_mask_iv_invariant
#print axioms output_xor_low7_iv_invariant
#print axioms output_digest_t1_iv_dual_elim
#print axioms output_digest_w_free_d_recovery

end Sha256NeuralARX
