/-
  SHA-256 ARX, 2-Adic, Carry-Absorption, & Multi-Round Formal Theorems (Lean 4 / BitVec 32)
  Matches FIPS 180-4 definitions (aligned with sha256_lemmas.lean & src/fips_ref.py).
  Zero sorry, zero extra axioms. Verified with `lean.exe`.
-/
import Std.Tactic.BVDecide

namespace Sha256ARX

/-- SHA-256 Choice function: Ch(x, y, z) = (x AND y) XOR ((NOT x) AND z) -/
def ch (x y z : BitVec 32) : BitVec 32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

/-- SHA-256 Majority function: Maj(x, y, z) = (x AND y) XOR (x AND z) XOR (y AND z) -/
def maj (x y z : BitVec 32) : BitVec 32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- 32-bit right rotation: ROTR^n(x) -/
def rotr (x : BitVec 32) (n : Nat) : BitVec 32 :=
  x.rotateRight n

/-- SHA-256 compression Sigma0: ROTR^2(x) XOR ROTR^13(x) XOR ROTR^22(x) -/
def Sigma0 (x : BitVec 32) : BitVec 32 :=
  rotr x 2 ^^^ rotr x 13 ^^^ rotr x 22

/-- SHA-256 compression Sigma1: ROTR^6(x) XOR ROTR^11(x) XOR ROTR^25(x) -/
def Sigma1 (x : BitVec 32) : BitVec 32 :=
  rotr x 6 ^^^ rotr x 11 ^^^ rotr x 25

/-- SHA-256 message schedule sigma0: ROTR^7(x) XOR ROTR^18(x) XOR (x >> 3) -/
def sigma0 (x : BitVec 32) : BitVec 32 :=
  rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)

/-- SHA-256 message schedule sigma1: ROTR^17(x) XOR ROTR^19(x) XOR (x >> 10) -/
def sigma1 (x : BitVec 32) : BitVec 32 :=
  rotr x 17 ^^^ rotr x 19 ^^^ (x >>> 10)

/-- Exact GF(2)^32 inverse of Sigma0 (17-term circulant polynomial). -/
def Sigma0Inv (y : BitVec 32) : BitVec 32 :=
  rotr y 0 ^^^ rotr y 1 ^^^ rotr y 2 ^^^ rotr y 5 ^^^ rotr y 7 ^^^
  rotr y 8 ^^^ rotr y 9 ^^^ rotr y 10 ^^^ rotr y 12 ^^^ rotr y 16 ^^^
  rotr y 17 ^^^ rotr y 19 ^^^ rotr y 22 ^^^ rotr y 23 ^^^ rotr y 25 ^^^
  rotr y 29 ^^^ rotr y 30

/-- Exact GF(2)^32 inverse of Sigma1 (17-term circulant polynomial). -/
def Sigma1Inv (y : BitVec 32) : BitVec 32 :=
  rotr y 2 ^^^ rotr y 3 ^^^ rotr y 5 ^^^ rotr y 7 ^^^ rotr y 9 ^^^
  rotr y 11 ^^^ rotr y 12 ^^^ rotr y 13 ^^^ rotr y 18 ^^^ rotr y 21 ^^^
  rotr y 22 ^^^ rotr y 23 ^^^ rotr y 24 ^^^ rotr y 26 ^^^ rotr y 27 ^^^
  rotr y 29 ^^^ rotr y 30

/-- 8-word SHA-256 compression state (A, B, C, D, E, F, G, H). -/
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

/-- Single FIPS 180-4 round transition. -/
def roundStep (s : State) (w k : BitVec 32) : State :=
  let t1 := s.h + Sigma1 s.e + ch s.e s.f s.g + k + w
  let t2 := Sigma0 s.a + maj s.a s.b s.c
  { a := t1 + t2
    b := s.a
    c := s.b
    d := s.c
    e := s.d + t1
    f := s.e
    g := s.f
    h := s.g }

/-- Exact W_t recovery from consecutive states (s, sNext) and round constant k. -/
def wFromPair (s sNext : State) (k : BitVec 32) : BitVec 32 :=
  sNext.e - s.d - s.h - Sigma1 s.e - ch s.e s.f s.g - k

/-! ## Helper Rotation & Algebraic Lemmas -/

theorem rotr_xor (x y : BitVec 32) (n : Nat) :
    rotr (x ^^^ y) n = rotr x n ^^^ rotr y n := by
  ext i hi
  simp only [rotr, BitVec.getElem_rotateRight, BitVec.getElem_xor]
  split <;> rfl

theorem rotr_add (x : BitVec 32) (a b : Nat) :
    rotr (rotr x a) b = rotr x ((a + b) % 32) := by
  ext i hi
  simp only [rotr, BitVec.getElem_rotateRight]
  split <;> split <;> split <;> (first | rfl | (congr 1; omega))

theorem rotr_zero (x : BitVec 32) : rotr x 0 = x := by
  dsimp only [rotr]; bv_decide

theorem State.ext {s t : State}
    (ha : s.a = t.a) (hb : s.b = t.b) (hc : s.c = t.c) (hd : s.d = t.d)
    (he : s.e = t.e) (hf : s.f = t.f) (hg : s.g = t.g) (hh : s.h = t.h) : s = t := by
  cases s; cases t; simp_all

theorem ch_same_all (e : BitVec 32) : ch e e e = e := by
  dsimp only [ch]; bv_decide

theorem maj_same_all (a : BitVec 32) : maj a a a = a := by
  dsimp only [maj]; bv_decide

theorem sub_eq_add_neg_bv (x y : BitVec 32) : x - y = x + (-y) := by
  bv_decide

/-! ## Family 1: Eliminated T1/T2 Transitions & Multi-Round W-Free Invariants -/

theorem t1_elim_1step (s : State) (w k : BitVec 32) :
    let s1 := roundStep s w k
    s1.a - s1.e = Sigma0 s.a + maj s.a s.b s.c - s.d := by
  dsimp only [roundStep, Sigma0, maj, rotr]
  bv_decide

theorem back_7of8_w_free (s : State) (w k : BitVec 32) :
    let s1 := roundStep s w k
    let dRec := s1.e - s1.a + Sigma0 s1.b + maj s1.b s1.c s1.d
    s1.b = s.a ∧ s1.c = s.b ∧ s1.d = s.c ∧ dRec = s.d ∧
    s1.f = s.e ∧ s1.g = s.f ∧ s1.h = s.g := by
  dsimp only [roundStep, Sigma0, maj, rotr]
  bv_decide

theorem back_d_w_free (s : State) (w k : BitVec 32) :
    let s1 := roundStep s w k
    s1.e - s1.a + Sigma0 s1.b + maj s1.b s1.c s1.d = s.d :=
  (back_7of8_w_free s w k).2.2.2.1

theorem w_recovery_from_E1 (s : State) (w k : BitVec 32) :
    w = wFromPair s (roundStep s w k) k := by
  dsimp only [wFromPair, roundStep, Sigma1, ch, rotr]
  bv_decide

theorem w_free_4round_upper_recovery (s : State) (w0 w1 w2 w3 k0 k1 k2 k3 : BitVec 32) :
    let s1 := roundStep s w0 k0
    let s2 := roundStep s1 w1 k1
    let s3 := roundStep s2 w2 k2
    let s4 := roundStep s3 w3 k3
    let aRec := s4.e - s4.a + Sigma0 s4.b + maj s4.b s4.c s4.d
    let bRec := s4.f - s4.b + Sigma0 s4.c + maj s4.c s4.d aRec
    let cRec := s4.g - s4.c + Sigma0 s4.d + maj s4.d aRec bRec
    let dRec := s4.h - s4.d + Sigma0 aRec + maj aRec bRec cRec
    aRec = s.a ∧ bRec = s.b ∧ cRec = s.c ∧ dRec = s.d := by
  dsimp only
  have ha : (roundStep (roundStep (roundStep (roundStep s w0 k0) w1 k1) w2 k2) w3 k3).e -
      (roundStep (roundStep (roundStep (roundStep s w0 k0) w1 k1) w2 k2) w3 k3).a +
      Sigma0 (roundStep (roundStep (roundStep (roundStep s w0 k0) w1 k1) w2 k2) w3 k3).b +
      maj (roundStep (roundStep (roundStep (roundStep s w0 k0) w1 k1) w2 k2) w3 k3).b
        (roundStep (roundStep (roundStep (roundStep s w0 k0) w1 k1) w2 k2) w3 k3).c
        (roundStep (roundStep (roundStep (roundStep s w0 k0) w1 k1) w2 k2) w3 k3).d = s.a := by
    simpa [roundStep] using back_d_w_free (roundStep (roundStep (roundStep s w0 k0) w1 k1) w2 k2) w3 k3
  have hb : (roundStep (roundStep (roundStep (roundStep s w0 k0) w1 k1) w2 k2) w3 k3).f -
      (roundStep (roundStep (roundStep (roundStep s w0 k0) w1 k1) w2 k2) w3 k3).b +
      Sigma0 (roundStep (roundStep (roundStep (roundStep s w0 k0) w1 k1) w2 k2) w3 k3).c +
      maj (roundStep (roundStep (roundStep (roundStep s w0 k0) w1 k1) w2 k2) w3 k3).c
        (roundStep (roundStep (roundStep (roundStep s w0 k0) w1 k1) w2 k2) w3 k3).d s.a = s.b := by
    simpa [roundStep] using back_d_w_free (roundStep (roundStep s w0 k0) w1 k1) w2 k2
  have hc : (roundStep (roundStep (roundStep (roundStep s w0 k0) w1 k1) w2 k2) w3 k3).g -
      (roundStep (roundStep (roundStep (roundStep s w0 k0) w1 k1) w2 k2) w3 k3).c +
      Sigma0 (roundStep (roundStep (roundStep (roundStep s w0 k0) w1 k1) w2 k2) w3 k3).d +
      maj (roundStep (roundStep (roundStep (roundStep s w0 k0) w1 k1) w2 k2) w3 k3).d s.a s.b = s.c := by
    simpa [roundStep] using back_d_w_free (roundStep s w0 k0) w1 k1
  have hd : (roundStep (roundStep (roundStep (roundStep s w0 k0) w1 k1) w2 k2) w3 k3).h -
      (roundStep (roundStep (roundStep (roundStep s w0 k0) w1 k1) w2 k2) w3 k3).d +
      Sigma0 s.a + maj s.a s.b s.c = s.d := by
    simpa [roundStep] using back_d_w_free s w0 k0
  refine ⟨ha, ?_, ?_, ?_⟩
  · rw [ha]; exact hb
  · rw [ha, hb]; exact hc
  · rw [ha, hb, hc]; exact hd

theorem pure_AE_4round_invariant (s : State) (w0 w1 w2 w3 k0 k1 k2 k3 : BitVec 32) :
    let s1 := roundStep s w0 k0
    let s2 := roundStep s1 w1 k1
    let s3 := roundStep s2 w2 k2
    let s4 := roundStep s3 w3 k3
    s4.a - s4.e + s.a = Sigma0 s3.a + maj s3.a s2.a s1.a := by
  dsimp only [roundStep, Sigma0, maj, rotr]
  bv_decide

theorem t1_elim_2round_sum (s : State) (w0 w1 k0 k1 : BitVec 32) :
    let s1 := roundStep s w0 k0
    let s2 := roundStep s1 w1 k1
    (s1.a - s1.e) + (s2.a - s2.e) =
      Sigma0 s.a + maj s.a s.b s.c + Sigma0 s1.a + maj s1.a s.a s.b - s.c - s.d := by
  dsimp only
  have h1 := t1_elim_1step s w0 k0
  have h2 := t1_elim_1step (roundStep s w0 k0) w1 k1
  dsimp only at h1 h2
  have hb : (roundStep s w0 k0).b = s.a := rfl
  have hc : (roundStep s w0 k0).c = s.b := rfl
  have hd : (roundStep s w0 k0).d = s.c := rfl
  rw [hb, hc, hd] at h2
  rw [h1, h2]
  bv_decide

theorem t1_elim_3round_sum (s : State) (w0 w1 w2 k0 k1 k2 : BitVec 32) :
    let s1 := roundStep s w0 k0
    let s2 := roundStep s1 w1 k1
    let s3 := roundStep s2 w2 k2
    (s1.a - s1.e) + (s2.a - s2.e) + (s3.a - s3.e) =
      Sigma0 s.a + maj s.a s.b s.c +
      Sigma0 s1.a + maj s1.a s.a s.b +
      Sigma0 s2.a + maj s2.a s1.a s.a - s.b - s.c - s.d := by
  dsimp only
  have h1 := t1_elim_1step s w0 k0
  have h2 := t1_elim_1step (roundStep s w0 k0) w1 k1
  have h3 := t1_elim_1step (roundStep (roundStep s w0 k0) w1 k1) w2 k2
  dsimp only at h1 h2 h3
  have hb1 : (roundStep s w0 k0).b = s.a := rfl
  have hc1 : (roundStep s w0 k0).c = s.b := rfl
  have hd1 : (roundStep s w0 k0).d = s.c := rfl
  have hb2 : (roundStep (roundStep s w0 k0) w1 k1).b = (roundStep s w0 k0).a := rfl
  have hc2 : (roundStep (roundStep s w0 k0) w1 k1).c = s.a := rfl
  have hd2 : (roundStep (roundStep s w0 k0) w1 k1).d = s.b := rfl
  rw [hb1, hc1, hd1] at h2
  rw [hb2, hc2, hd2] at h3
  rw [h1, h2, h3]
  simp only [sub_eq_add_neg_bv]
  ac_rfl

theorem msg_sched_dual_cancel (wm2 wm7 wm15 wm16 : BitVec 32) :
    let wt := sigma1 wm2 + wm7 + sigma0 wm15 + wm16
    wt - wm7 - wm16 = sigma1 wm2 + sigma0 wm15 := by
  dsimp only [sigma0, sigma1, rotr]
  bv_decide

theorem msg_sched_17round_w_free_state_identity
    (s0 s1 s2 s9 s10 s14 s15 s16 s17 : State)
    (w0 w1 w9 w14 k0 k1 k9 k14 k16 : BitVec 32)
    (h0 : s1 = roundStep s0 w0 k0)
    (h1 : s2 = roundStep s1 w1 k1)
    (h9 : s10 = roundStep s9 w9 k9)
    (h14 : s15 = roundStep s14 w14 k14)
    (h16 : s17 = roundStep s16 (sigma1 w14 + w9 + sigma0 w1 + w0) k16) :
    wFromPair s16 s17 k16 =
      sigma1 (wFromPair s14 s15 k14) + wFromPair s9 s10 k9 +
      sigma0 (wFromPair s1 s2 k1) + wFromPair s0 s1 k0 := by
  subst h0 h1 h9 h14 h16
  simp only [← w_recovery_from_E1]

/-! ## Family 2: 2-Adic Carry-Absorption & Add-vs-XOR Collapse -/

theorem add_2adic_decomp (x y : BitVec 32) :
    x + y = (x ^^^ y) + ((x &&& y) <<< 1) := by
  bv_decide

theorem sub_2adic_decomp (x y : BitVec 32) :
    x - y = (x ^^^ y) - (((~~~x) &&& y) <<< 1) := by
  bv_decide

theorem csa_3to2_maj (x y z : BitVec 32) :
    x + y + z = (x ^^^ y ^^^ z) + (maj x y z <<< 1) := by
  dsimp only [maj]
  bv_decide

theorem csa_5to2_exact (x0 x1 x2 x3 x4 : BitVec 32) :
    let s1 := x0 ^^^ x1 ^^^ x2
    let c1 := maj x0 x1 x2 <<< 1
    let s2 := s1 ^^^ x3 ^^^ x4
    let c2 := maj s1 x3 x4 <<< 1
    let s3 := s2 ^^^ c1 ^^^ c2
    let c3 := maj s2 c1 c2 <<< 1
    x0 + x1 + x2 + x3 + x4 = s3 + c3 ∧
    (c3 &&& 3#32) = 0#32 ∧
    ((x0 + x1 + x2 + x3 + x4) &&& 3#32) = (s3 &&& 3#32) := by
  dsimp only
  have h1 : x0 + x1 + x2 = (x0 ^^^ x1 ^^^ x2) + (maj x0 x1 x2 <<< 1) := csa_3to2_maj x0 x1 x2
  have h2 : (x0 ^^^ x1 ^^^ x2) + x3 + x4 =
      ((x0 ^^^ x1 ^^^ x2) ^^^ x3 ^^^ x4) + (maj (x0 ^^^ x1 ^^^ x2) x3 x4 <<< 1) :=
    csa_3to2_maj (x0 ^^^ x1 ^^^ x2) x3 x4
  have h3 : (((x0 ^^^ x1 ^^^ x2) ^^^ x3 ^^^ x4) + (maj x0 x1 x2 <<< 1) +
      (maj (x0 ^^^ x1 ^^^ x2) x3 x4 <<< 1)) =
      ((((x0 ^^^ x1 ^^^ x2) ^^^ x3 ^^^ x4) ^^^ (maj x0 x1 x2 <<< 1) ^^^
        (maj (x0 ^^^ x1 ^^^ x2) x3 x4 <<< 1)) +
       (maj ((x0 ^^^ x1 ^^^ x2) ^^^ x3 ^^^ x4) (maj x0 x1 x2 <<< 1)
         (maj (x0 ^^^ x1 ^^^ x2) x3 x4 <<< 1) <<< 1)) :=
    csa_3to2_maj _ _ _
  have hsum : x0 + x1 + x2 + x3 + x4 =
      ((((x0 ^^^ x1 ^^^ x2) ^^^ x3 ^^^ x4) ^^^ (maj x0 x1 x2 <<< 1) ^^^
        (maj (x0 ^^^ x1 ^^^ x2) x3 x4 <<< 1)) +
       (maj ((x0 ^^^ x1 ^^^ x2) ^^^ x3 ^^^ x4) (maj x0 x1 x2 <<< 1)
         (maj (x0 ^^^ x1 ^^^ x2) x3 x4 <<< 1) <<< 1)) := by
    calc x0 + x1 + x2 + x3 + x4
        = (x0 + x1 + x2) + x3 + x4 := by ac_rfl
      _ = ((x0 ^^^ x1 ^^^ x2) + (maj x0 x1 x2 <<< 1)) + x3 + x4 := by rw [h1]
      _ = ((x0 ^^^ x1 ^^^ x2) + x3 + x4) + (maj x0 x1 x2 <<< 1) := by ac_rfl
      _ = (((x0 ^^^ x1 ^^^ x2) ^^^ x3 ^^^ x4) + (maj (x0 ^^^ x1 ^^^ x2) x3 x4 <<< 1)) +
            (maj x0 x1 x2 <<< 1) := by rw [h2]
      _ = (((x0 ^^^ x1 ^^^ x2) ^^^ x3 ^^^ x4) + (maj x0 x1 x2 <<< 1) +
            (maj (x0 ^^^ x1 ^^^ x2) x3 x4 <<< 1)) := by ac_rfl
      _ = _ := h3
  refine ⟨hsum, ?_, ?_⟩
  · dsimp only [maj]; bv_decide
  · rw [hsum]
    dsimp only [maj]; bv_decide

theorem add_xor_collapse (x y : BitVec 32) (h : (x &&& y) = 0#32) :
    x + y = x ^^^ y := by
  bv_decide

theorem add_or_collapse (x y : BitVec 32) (h : (x &&& y) = 0#32) :
    x + y = x ||| y := by
  bv_decide

theorem add3_xor_collapse (x y z : BitVec 32)
    (h1 : (x &&& y) = 0#32) (h2 : ((x ||| y) &&& z) = 0#32) :
    x + y + z = x ^^^ y ^^^ z := by
  bv_decide

theorem ch_disjoint_add (x y z : BitVec 32) :
    ch x y z = (x &&& y) + ((~~~x) &&& z) := by
  dsimp only [ch]; bv_decide

theorem x_add_notx_and_z_carryfree (x z : BitVec 32) :
    x + ((~~~x) &&& z) = x ^^^ ((~~~x) &&& z) := by
  bv_decide

theorem x_add_notx_and_z_or (x z : BitVec 32) :
    x + ((~~~x) &&& z) = x ||| z := by
  bv_decide

theorem notx_add_x_and_y_carryfree (x y : BitVec 32) :
    (~~~x) + (x &&& y) = (~~~x) ^^^ (x &&& y) := by
  bv_decide

theorem ch_sum_dual_e (e f g : BitVec 32) :
    ch e f g + ch (~~~e) f g = f + g := by
  dsimp only [ch]; bv_decide

theorem ch_sum_swap_fg (e f g : BitVec 32) :
    ch e f g + ch e g f = f + g := by
  dsimp only [ch]; bv_decide

theorem ch_complement_same_e (e f g : BitVec 32) :
    ch e f g + ch e (~~~f) (~~~g) = BitVec.allOnes 32 := by
  dsimp only [ch]; bv_decide

theorem ch_complement_dual_swap (e f g : BitVec 32) :
    ch e f g + ch (~~~e) (~~~g) (~~~f) = BitVec.allOnes 32 := by
  dsimp only [ch]; bv_decide

theorem ch_anti_fg_linear (e f : BitVec 32) :
    ch e f (~~~f) = e ^^^ (~~~f) := by
  dsimp only [ch]; bv_decide

theorem ch_e_zero_g_carryfree (e g : BitVec 32) :
    e + ch e 0#32 g = e ||| g := by
  dsimp only [ch]; bv_decide

theorem maj_sum_flip_a (a b c : BitVec 32) :
    maj a b c + maj (~~~a) b c = b + c := by
  dsimp only [maj]; bv_decide

theorem maj_complement_all_neg (a b c : BitVec 32) :
    maj a b c + maj (~~~a) (~~~b) (~~~c) = BitVec.allOnes 32 := by
  dsimp only [maj]; bv_decide

theorem maj_anti_pair_collapse (a c : BitVec 32) :
    maj a (~~~a) c = c := by
  dsimp only [maj]; bv_decide

theorem lsb_add_exact_xor (x y : BitVec 32) :
    ((x + y) &&& 1#32) = ((x ^^^ y) &&& 1#32) := by
  bv_decide

theorem lsb_t1_exact_gf2 (e f g h k w : BitVec 32) :
    ((h + Sigma1 e + ch e f g + k + w) &&& 1#32) =
    ((h ^^^ Sigma1 e ^^^ ch e f g ^^^ k ^^^ w) &&& 1#32) := by
  dsimp only [Sigma1, ch, rotr]; bv_decide

theorem low_k8_carry_free_prefix (x y : BitVec 32) (h : ((x &&& y) &&& 0xFF#32) = 0#32) :
    ((x + y) &&& 0x1FF#32) = ((x ^^^ y) &&& 0x1FF#32) := by
  bv_decide

theorem carry_firewall_zero_b15 (x y : BitVec 32) (h : ((x ||| y) &&& (1#32 <<< 15)) = 0#32) :
    ((x + y) &&& 0xFFFF0000#32) = (x &&& 0xFFFF0000#32) + (y &&& 0xFFFF0000#32) := by
  bv_decide

theorem carry_firewall_one_b15 (x y : BitVec 32) (h : ((x &&& y) &&& (1#32 <<< 15)) ≠ 0#32) :
    ((x + y) &&& 0xFFFF0000#32) =
      (x &&& 0xFFFF0000#32) + (y &&& 0xFFFF0000#32) + 0x00010000#32 := by
  bv_decide

theorem sigma0_top3_xor2 (x : BitVec 32) :
    (sigma0 x >>> 29) = ((rotr x 7 ^^^ rotr x 18) >>> 29) := by
  dsimp only [sigma0, rotr]; bv_decide

theorem sigma1_top10_xor2 (x : BitVec 32) :
    (sigma1 x >>> 22) = ((rotr x 17 ^^^ rotr x 19) >>> 22) := by
  dsimp only [sigma1, rotr]; bv_decide

/-! ## Family 3: Exact GF(2)^32 Inverses, Carry-Free Bounds, & Conditioned Linearizations -/

theorem Sigma0_exact_gf2_inverse (x : BitVec 32) :
    Sigma0Inv (Sigma0 x) = x := by
  dsimp only [Sigma0Inv, Sigma0]
  simp only [rotr_xor, rotr_add, Nat.reduceAdd, Nat.reduceMod, rotr_zero]
  have h :
      rotr x 2 ^^^ rotr x 13 ^^^ rotr x 22 ^^^ (rotr x 3 ^^^ rotr x 14 ^^^ rotr x 23) ^^^
      (rotr x 4 ^^^ rotr x 15 ^^^ rotr x 24) ^^^ (rotr x 7 ^^^ rotr x 18 ^^^ rotr x 27) ^^^
      (rotr x 9 ^^^ rotr x 20 ^^^ rotr x 29) ^^^ (rotr x 10 ^^^ rotr x 21 ^^^ rotr x 30) ^^^
      (rotr x 11 ^^^ rotr x 22 ^^^ rotr x 31) ^^^ (rotr x 12 ^^^ rotr x 23 ^^^ x) ^^^
      (rotr x 14 ^^^ rotr x 25 ^^^ rotr x 2) ^^^ (rotr x 18 ^^^ rotr x 29 ^^^ rotr x 6) ^^^
      (rotr x 19 ^^^ rotr x 30 ^^^ rotr x 7) ^^^ (rotr x 21 ^^^ x ^^^ rotr x 9) ^^^
      (rotr x 24 ^^^ rotr x 3 ^^^ rotr x 12) ^^^ (rotr x 25 ^^^ rotr x 4 ^^^ rotr x 13) ^^^
      (rotr x 27 ^^^ rotr x 6 ^^^ rotr x 15) ^^^ (rotr x 31 ^^^ rotr x 10 ^^^ rotr x 19) ^^^
      (x ^^^ rotr x 11 ^^^ rotr x 20)
      = x ^^^
      ((x ^^^ rotr x 2 ^^^ rotr x 3 ^^^ rotr x 4 ^^^ rotr x 6 ^^^ rotr x 7 ^^^
        rotr x 9 ^^^ rotr x 10 ^^^ rotr x 11 ^^^ rotr x 12 ^^^ rotr x 13 ^^^ rotr x 14 ^^^
        rotr x 15 ^^^ rotr x 18 ^^^ rotr x 19 ^^^ rotr x 20 ^^^ rotr x 21 ^^^ rotr x 22 ^^^
        rotr x 23 ^^^ rotr x 24 ^^^ rotr x 25 ^^^ rotr x 27 ^^^ rotr x 29 ^^^ rotr x 30 ^^^
        rotr x 31) ^^^
       (x ^^^ rotr x 2 ^^^ rotr x 3 ^^^ rotr x 4 ^^^ rotr x 6 ^^^ rotr x 7 ^^^
        rotr x 9 ^^^ rotr x 10 ^^^ rotr x 11 ^^^ rotr x 12 ^^^ rotr x 13 ^^^ rotr x 14 ^^^
        rotr x 15 ^^^ rotr x 18 ^^^ rotr x 19 ^^^ rotr x 20 ^^^ rotr x 21 ^^^ rotr x 22 ^^^
        rotr x 23 ^^^ rotr x 24 ^^^ rotr x 25 ^^^ rotr x 27 ^^^ rotr x 29 ^^^ rotr x 30 ^^^
        rotr x 31)) := by ac_rfl
  rw [h, BitVec.xor_self, BitVec.xor_zero]

theorem Sigma1_exact_gf2_inverse (x : BitVec 32) :
    Sigma1Inv (Sigma1 x) = x := by
  dsimp only [Sigma1Inv, Sigma1]
  simp only [rotr_xor, rotr_add, Nat.reduceAdd, Nat.reduceMod, rotr_zero]
  have h :
      rotr x 8 ^^^ rotr x 13 ^^^ rotr x 27 ^^^ (rotr x 9 ^^^ rotr x 14 ^^^ rotr x 28) ^^^
      (rotr x 11 ^^^ rotr x 16 ^^^ rotr x 30) ^^^ (rotr x 13 ^^^ rotr x 18 ^^^ x) ^^^
      (rotr x 15 ^^^ rotr x 20 ^^^ rotr x 2) ^^^ (rotr x 17 ^^^ rotr x 22 ^^^ rotr x 4) ^^^
      (rotr x 18 ^^^ rotr x 23 ^^^ rotr x 5) ^^^ (rotr x 19 ^^^ rotr x 24 ^^^ rotr x 6) ^^^
      (rotr x 24 ^^^ rotr x 29 ^^^ rotr x 11) ^^^ (rotr x 27 ^^^ x ^^^ rotr x 14) ^^^
      (rotr x 28 ^^^ rotr x 1 ^^^ rotr x 15) ^^^ (rotr x 29 ^^^ rotr x 2 ^^^ rotr x 16) ^^^
      (rotr x 30 ^^^ rotr x 3 ^^^ rotr x 17) ^^^ (x ^^^ rotr x 5 ^^^ rotr x 19) ^^^
      (rotr x 1 ^^^ rotr x 6 ^^^ rotr x 20) ^^^ (rotr x 3 ^^^ rotr x 8 ^^^ rotr x 22) ^^^
      (rotr x 4 ^^^ rotr x 9 ^^^ rotr x 23)
      = x ^^^
      ((x ^^^ rotr x 1 ^^^ rotr x 2 ^^^ rotr x 3 ^^^ rotr x 4 ^^^ rotr x 5 ^^^
        rotr x 6 ^^^ rotr x 8 ^^^ rotr x 9 ^^^ rotr x 11 ^^^ rotr x 13 ^^^ rotr x 14 ^^^
        rotr x 15 ^^^ rotr x 16 ^^^ rotr x 17 ^^^ rotr x 18 ^^^ rotr x 19 ^^^ rotr x 20 ^^^
        rotr x 22 ^^^ rotr x 23 ^^^ rotr x 24 ^^^ rotr x 27 ^^^ rotr x 28 ^^^ rotr x 29 ^^^
        rotr x 30) ^^^
       (x ^^^ rotr x 1 ^^^ rotr x 2 ^^^ rotr x 3 ^^^ rotr x 4 ^^^ rotr x 5 ^^^
        rotr x 6 ^^^ rotr x 8 ^^^ rotr x 9 ^^^ rotr x 11 ^^^ rotr x 13 ^^^ rotr x 14 ^^^
        rotr x 15 ^^^ rotr x 16 ^^^ rotr x 17 ^^^ rotr x 18 ^^^ rotr x 19 ^^^ rotr x 20 ^^^
        rotr x 22 ^^^ rotr x 23 ^^^ rotr x 24 ^^^ rotr x 27 ^^^ rotr x 28 ^^^ rotr x 29 ^^^
        rotr x 30)) := by ac_rfl
  rw [h, BitVec.xor_self, BitVec.xor_zero]

theorem full_256bit_fixed_point_family (a k : BitVec 32) :
    let e := a - Sigma0 a
    let s : State := ⟨a, a, a, a, e, e, e, e⟩
    let w := 0#32 - Sigma0 a - e - e - Sigma1 e - k
    roundStep s w k = s := by
  dsimp only [roundStep]
  rw [ch_same_all, maj_same_all]
  congr 1 <;> bv_decide

theorem conditioned_2round_ch_collapse (a b c d e h w0 k0 : BitVec 32) :
    let s0 : State := ⟨a, b, c, d, e, e, e, h⟩
    let s1 := roundStep s0 w0 k0
    ch s0.e s0.f s0.g = e ∧ ch s1.e s1.f s1.g = e := by
  dsimp only [roundStep, ch, Sigma1, Sigma0, maj, rotr]
  bv_decide

theorem conditioned_3round_ch_maj_collapse
    (a d e h w0 w1 w2 k0 k1 k2 : BitVec 32)
    (h1 : (roundStep ⟨a, a, a, d, e, e, e, h⟩ w0 k0).a = a ∧
          (roundStep ⟨a, a, a, d, e, e, e, h⟩ w0 k0).e = e)
    (h2 : (roundStep (roundStep ⟨a, a, a, d, e, e, e, h⟩ w0 k0) w1 k1).a = a ∧
          (roundStep (roundStep ⟨a, a, a, d, e, e, e, h⟩ w0 k0) w1 k1).e = e) :
    let s0 : State := ⟨a, a, a, d, e, e, e, h⟩
    let s1 := roundStep s0 w0 k0
    let s2 := roundStep s1 w1 k1
    let s3 := roundStep s2 w2 k2
    maj s0.a s0.b s0.c = a ∧ maj s1.a s1.b s1.c = a ∧ maj s2.a s2.b s2.c = a ∧
    ch s0.e s0.f s0.g = e ∧ ch s1.e s1.f s1.g = e ∧ ch s2.e s2.f s2.g = e ∧
    s3.a = e + Sigma1 e + e + k2 + w2 + Sigma0 a + a ∧
    s3.e = a + e + Sigma1 e + e + k2 + w2 := by
  dsimp only
  have hs1_eq : roundStep ⟨a, a, a, d, e, e, e, h⟩ w0 k0 = ⟨a, a, a, a, e, e, e, e⟩ :=
    State.ext h1.1 rfl rfl rfl h1.2 rfl rfl rfl
  rw [hs1_eq] at h2 ⊢
  have hs2_eq : roundStep ⟨a, a, a, a, e, e, e, e⟩ w1 k1 = ⟨a, a, a, a, e, e, e, e⟩ :=
    State.ext h2.1 rfl rfl rfl h2.2 rfl rfl rfl
  rw [hs2_eq]
  refine ⟨maj_same_all a, maj_same_all a, maj_same_all a,
          ch_same_all e, ch_same_all e, ch_same_all e, ?_, ?_⟩
  · dsimp only [roundStep]; rw [ch_same_all e, maj_same_all a]; bv_decide
  · dsimp only [roundStep]; rw [ch_same_all e]; bv_decide

theorem t2_carryfree_xor_collapse (a b c : BitVec 32)
    (hbc : b = c) (hd : (Sigma0 a &&& b) = 0#32) :
    Sigma0 a + maj a b c = Sigma0 a ^^^ b := by
  dsimp only [Sigma0, maj, rotr] at hd ⊢
  bv_decide

/-! ## Axiom Cleanliness Verification -/
#print axioms t1_elim_1step
#print axioms back_7of8_w_free
#print axioms w_recovery_from_E1
#print axioms w_free_4round_upper_recovery
#print axioms pure_AE_4round_invariant
#print axioms t1_elim_2round_sum
#print axioms t1_elim_3round_sum
#print axioms msg_sched_dual_cancel
#print axioms msg_sched_17round_w_free_state_identity
#print axioms csa_3to2_maj
#print axioms csa_5to2_exact
#print axioms ch_sum_dual_e
#print axioms maj_sum_flip_a
#print axioms carry_firewall_zero_b15
#print axioms Sigma0_exact_gf2_inverse
#print axioms Sigma1_exact_gf2_inverse
#print axioms full_256bit_fixed_point_family
#print axioms conditioned_3round_ch_maj_collapse

end Sha256ARX
