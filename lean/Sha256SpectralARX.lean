/-
  SHA-256 Hybrid Walsh-Hadamard, 2-Adic (Z/2^k Z), Zero-Correlation,
  Rotational-Modular, & Multi-Round Spectral Theorems (Lean 4 / BitVec 32).
  Zero duplicates vs Sha256ARX.lean and Sha256AutoARX.lean.
  Zero sorry, zero custom axioms. Verified with `lean.exe`.
-/
import Std.Tactic.BVDecide

namespace Sha256SpectralARX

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

def sigma0 (x : BitVec 32) : BitVec 32 :=
  rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)

def sigma1 (x : BitVec 32) : BitVec 32 :=
  rotr x 17 ^^^ rotr x 19 ^^^ (x >>> 10)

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

private theorem step_ae_elim_maj (s : State) (w k : BitVec 32) :
    (roundStep s w k).a - (roundStep s w k).e - Sigma0 s.a =
    maj s.a s.b s.c - s.d := by
  dsimp only [roundStep, t1Of, t2Of]
  generalize Sigma0 s.a = s0a
  generalize maj s.a s.b s.c = mabc
  generalize Sigma1 s.e = s1e
  generalize ch s.e s.f s.g = cefg
  bv_decide

private theorem step_ae_elim (s : State) (w k : BitVec 32) :
    (roundStep s w k).a - (roundStep s w k).e - Sigma0 s.a - maj s.a s.b s.c = -s.d := by
  rw [step_ae_elim_maj]
  generalize maj s.a s.b s.c = mabc
  bv_decide

private theorem add_sub_cancel_bv (x y : BitVec 32) : (x + y) - y = x := by bv_decide
private theorem sub_add_assoc_bv (x y z : BitVec 32) : x - y - z = x - (y + z) := by bv_decide

private theorem step_b_eq (s : State) (w k : BitVec 32) : (roundStep s w k).b = s.a := rfl
private theorem step_c_eq (s : State) (w k : BitVec 32) : (roundStep s w k).c = s.b := rfl
private theorem step_d_eq (s : State) (w k : BitVec 32) : (roundStep s w k).d = s.c := rfl
private theorem step_f_eq (s : State) (w k : BitVec 32) : (roundStep s w k).f = s.e := rfl
private theorem step_g_eq (s : State) (w k : BitVec 32) : (roundStep s w k).g = s.f := rfl

/-! ## Family 1: Component-Level Hybrid (+, ^) Spectral Bias Identities -/

theorem maj_xor_a_eq_and (a b c : BitVec 32) :
    maj a b c ^^^ a = (a ^^^ b) &&& (a ^^^ c) := by
  dsimp only [maj]; bv_decide

theorem maj_xor_b_eq_and (a b c : BitVec 32) :
    maj a b c ^^^ b = (b ^^^ a) &&& (b ^^^ c) := by
  dsimp only [maj]; bv_decide

theorem maj_xor_c_eq_and (a b c : BitVec 32) :
    maj a b c ^^^ c = (c ^^^ a) &&& (c ^^^ b) := by
  dsimp only [maj]; bv_decide

theorem ch_xor_f_eq_and (e f g : BitVec 32) :
    ch e f g ^^^ f = (~~~e) &&& (f ^^^ g) := by
  dsimp only [ch]; bv_decide

theorem ch_xor_g_eq_and (e f g : BitVec 32) :
    ch e f g ^^^ g = e &&& (f ^^^ g) := by
  dsimp only [ch]; bv_decide

theorem hybrid_t2_sub_sigma0_xor_a (a b c : BitVec 32) :
    ((Sigma0 a + maj a b c) - Sigma0 a) ^^^ a = (a ^^^ b) &&& (a ^^^ c) := by
  dsimp only [maj]
  generalize Sigma0 a = s0a
  bv_decide

theorem hybrid_t1_sub_xor_f (s : State) (w k : BitVec 32) :
    (t1Of s w k - s.h - Sigma1 s.e - k - w) ^^^ s.f = (~~~s.e) &&& (s.f ^^^ s.g) := by
  dsimp only [t1Of]
  have hsub : s.h + Sigma1 s.e + ch s.e s.f s.g + k + w - s.h - Sigma1 s.e - k - w =
      ch s.e s.f s.g := by
    rw [sub_add_assoc_bv, sub_add_assoc_bv, sub_add_assoc_bv]
    have hsum : s.h + Sigma1 s.e + ch s.e s.f s.g + k + w =
        ch s.e s.f s.g + (s.h + Sigma1 s.e + k + w) := by ac_rfl
    have hsubsum : s.h + (Sigma1 s.e + (k + w)) = s.h + Sigma1 s.e + k + w := by ac_rfl
    rw [hsum, hsubsum, add_sub_cancel_bv]
  rw [hsub]
  exact ch_xor_f_eq_and s.e s.f s.g

theorem hybrid_t1_sub_xor_g (s : State) (w k : BitVec 32) :
    (t1Of s w k - s.h - Sigma1 s.e - k - w) ^^^ s.g = s.e &&& (s.f ^^^ s.g) := by
  dsimp only [t1Of]
  have hsub : s.h + Sigma1 s.e + ch s.e s.f s.g + k + w - s.h - Sigma1 s.e - k - w =
      ch s.e s.f s.g := by
    rw [sub_add_assoc_bv, sub_add_assoc_bv, sub_add_assoc_bv]
    have hsum : s.h + Sigma1 s.e + ch s.e s.f s.g + k + w =
        ch s.e s.f s.g + (s.h + Sigma1 s.e + k + w) := by ac_rfl
    have hsubsum : s.h + (Sigma1 s.e + (k + w)) = s.h + Sigma1 s.e + k + w := by ac_rfl
    rw [hsum, hsubsum, add_sub_cancel_bv]
  rw [hsub]
  exact ch_xor_g_eq_and s.e s.f s.g

theorem hybrid_w_sched_sub_exact (wm2 wm7 wm15 wm16 : BitVec 32) :
    ((sigma1 wm2 + wm7 + sigma0 wm15 + wm16) - wm7 - wm16) = sigma1 wm2 + sigma0 wm15 := by
  generalize sigma1 wm2 = s1
  generalize sigma0 wm15 = s0
  bv_decide

/-! ## Family 2: 2-Adic (Z/2^k Z) & Wallen Consecutive-Bit Carry Spectral Laws -/

theorem wallen_carry_lsb_zero (x y : BitVec 32) :
    (((x + y) ^^^ x ^^^ y) &&& 1#32) = 0#32 := by
  bv_decide

theorem wallen_carry_step_eq_and (x y : BitVec 32) :
    let c := (x + y) ^^^ x ^^^ y
    c ^^^ (c <<< 1) = ((x ^^^ c) &&& (y ^^^ c)) <<< 1 := by
  dsimp only; bv_decide

theorem wallen_w_sched_2term_step (wm2 wm7 wm15 wm16 : BitVec 32) :
    let z := (sigma1 wm2 + wm7 + sigma0 wm15 + wm16) - wm7 - wm16
    let c := z ^^^ sigma1 wm2 ^^^ sigma0 wm15
    c ^^^ (c <<< 1) = ((sigma1 wm2 ^^^ c) &&& (sigma0 wm15 ^^^ c)) <<< 1 := by
  dsimp only
  rw [hybrid_w_sched_sub_exact]
  exact wallen_carry_step_eq_and (sigma1 wm2) (sigma0 wm15)

theorem two_adic_feedforward_diff_exact (a b h0 : BitVec 32) :
    (a + h0) - (b + h0) = a - b := by
  bv_decide

theorem two_adic_low4_residue_hom (x y : BitVec 32) :
    ((x + y) &&& 0xF#32) = (((x &&& 0xF#32) + (y &&& 0xF#32)) &&& 0xF#32) := by
  bv_decide

theorem two_adic_low8_residue_hom (x y : BitVec 32) :
    ((x + y) &&& 0xFF#32) = (((x &&& 0xFF#32) + (y &&& 0xFF#32)) &&& 0xFF#32) := by
  bv_decide

theorem two_adic_low16_residue_hom (x y : BitVec 32) :
    ((x + y) &&& 0xFFFF#32) = (((x &&& 0xFFFF#32) + (y &&& 0xFFFF#32)) &&& 0xFFFF#32) := by
  bv_decide

/-! ## Family 3: Exact Zero-Correlation Spectral Involutions & Multi-Round Independence -/

theorem ch_zero_corr_involution (e f g ue ufg : BitVec 32) :
    ch e (~~~f) (~~~g) ^^^ (ue &&& e) ^^^ (ufg &&& (f ^^^ g)) =
    ~~~(ch e f g ^^^ (ue &&& e) ^^^ (ufg &&& (f ^^^ g))) := by
  dsimp only [ch]; bv_decide

theorem maj_zero_corr_involution (a b c ua ub : BitVec 32) :
    maj (~~~a) (~~~b) (~~~c) ^^^ (ua &&& (a ^^^ b)) ^^^ (ub &&& (b ^^^ c)) =
    ~~~(maj a b c ^^^ (ua &&& (a ^^^ b)) ^^^ (ub &&& (b ^^^ c))) := by
  dsimp only [maj]; bv_decide

theorem t1_5term_bit2_zero_corr_involution (x0 x1 x2 x3 x4 : BitVec 32) :
    let y0 := x0 ^^^ 3#32
    let y1 := x1 ^^^ 3#32
    let y2 := x2 ^^^ 3#32
    let y3 := x3 ^^^ 3#32
    let y4 := x4 ^^^ 3#32
    (((y0 + y1 + y2 + y3 + y4) ^^^ y0 ^^^ y1 ^^^ y2 ^^^ y3 ^^^ y4) &&& 4#32) =
    ((((x0 + x1 + x2 + x3 + x4) ^^^ x0 ^^^ x1 ^^^ x2 ^^^ x3 ^^^ x4) &&& 4#32) ^^^ 4#32) := by
  dsimp only; bv_decide

theorem multiround_7r_last4_w_independence
    (s0 : State) (w0 w1 w2 w3 w4 w5 w6 w3' w4' w5' w6' k0 k1 k2 k3 k4 k5 k6 : BitVec 32) :
    let s1 := roundStep s0 w0 k0
    let s2 := roundStep s1 w1 k1
    let s3 := roundStep s2 w2 k2
    let s4 := roundStep s3 w3 k3
    let s5 := roundStep s4 w4 k4
    let s6 := roundStep s5 w5 k5
    let s7 := roundStep s6 w6 k6
    let s4' := roundStep s3 w3' k3
    let s5' := roundStep s4' w4' k4
    let s6' := roundStep s5' w5' k5
    let s7' := roundStep s6' w6' k6
    s7.a - s7.e - Sigma0 s7.b - maj s7.b s7.c s7.d =
    s7'.a - s7'.e - Sigma0 s7'.b - maj s7'.b s7'.c s7'.d := by
  dsimp only
  have hl : (roundStep (roundStep (roundStep (roundStep (roundStep (roundStep (roundStep s0 w0 k0) w1 k1) w2 k2) w3 k3) w4 k4) w5 k5) w6 k6).a -
      (roundStep (roundStep (roundStep (roundStep (roundStep (roundStep (roundStep s0 w0 k0) w1 k1) w2 k2) w3 k3) w4 k4) w5 k5) w6 k6).e -
      Sigma0 (roundStep (roundStep (roundStep (roundStep (roundStep (roundStep (roundStep s0 w0 k0) w1 k1) w2 k2) w3 k3) w4 k4) w5 k5) w6 k6).b -
      maj (roundStep (roundStep (roundStep (roundStep (roundStep (roundStep (roundStep s0 w0 k0) w1 k1) w2 k2) w3 k3) w4 k4) w5 k5) w6 k6).b
          (roundStep (roundStep (roundStep (roundStep (roundStep (roundStep (roundStep s0 w0 k0) w1 k1) w2 k2) w3 k3) w4 k4) w5 k5) w6 k6).c
          (roundStep (roundStep (roundStep (roundStep (roundStep (roundStep (roundStep s0 w0 k0) w1 k1) w2 k2) w3 k3) w4 k4) w5 k5) w6 k6).d =
      -(roundStep (roundStep (roundStep s0 w0 k0) w1 k1) w2 k2).a := by
    rw [step_b_eq, step_c_eq, step_d_eq]
    rw [step_ae_elim, step_d_eq, step_c_eq, step_b_eq]
  have hr : (roundStep (roundStep (roundStep (roundStep (roundStep (roundStep (roundStep s0 w0 k0) w1 k1) w2 k2) w3' k3) w4' k4) w5' k5) w6' k6).a -
      (roundStep (roundStep (roundStep (roundStep (roundStep (roundStep (roundStep s0 w0 k0) w1 k1) w2 k2) w3' k3) w4' k4) w5' k5) w6' k6).e -
      Sigma0 (roundStep (roundStep (roundStep (roundStep (roundStep (roundStep (roundStep s0 w0 k0) w1 k1) w2 k2) w3' k3) w4' k4) w5' k5) w6' k6).b -
      maj (roundStep (roundStep (roundStep (roundStep (roundStep (roundStep (roundStep s0 w0 k0) w1 k1) w2 k2) w3' k3) w4' k4) w5' k5) w6' k6).b
          (roundStep (roundStep (roundStep (roundStep (roundStep (roundStep (roundStep s0 w0 k0) w1 k1) w2 k2) w3' k3) w4' k4) w5' k5) w6' k6).c
          (roundStep (roundStep (roundStep (roundStep (roundStep (roundStep (roundStep s0 w0 k0) w1 k1) w2 k2) w3' k3) w4' k4) w5' k5) w6' k6).d =
      -(roundStep (roundStep (roundStep s0 w0 k0) w1 k1) w2 k2).a := by
    rw [step_b_eq, step_c_eq, step_d_eq]
    rw [step_ae_elim, step_d_eq, step_c_eq, step_b_eq]
  rw [hl, hr]

/-! ## Family 4: Multi-Round Hybrid (+, ^) Compression, R+ Alignment, & Integral Parity -/

theorem hybrid_3round_output_only_maj (s0 : State) (w0 w1 w2 k0 k1 k2 : BitVec 32) :
    let s1 := roundStep s0 w0 k0
    let s2 := roundStep s1 w1 k1
    let s3 := roundStep s2 w2 k2
    (s3.a - s3.e - Sigma0 s3.b + s0.b) ^^^ s3.b =
    (s3.b ^^^ s1.a) &&& (s3.b ^^^ s0.a) := by
  dsimp only
  have hae : (roundStep (roundStep (roundStep s0 w0 k0) w1 k1) w2 k2).a -
      (roundStep (roundStep (roundStep s0 w0 k0) w1 k1) w2 k2).e -
      Sigma0 (roundStep (roundStep (roundStep s0 w0 k0) w1 k1) w2 k2).b =
      maj (roundStep (roundStep s0 w0 k0) w1 k1).a (roundStep s0 w0 k0).a s0.a - s0.b := by
    rw [step_b_eq, step_ae_elim_maj, step_d_eq, step_c_eq, step_b_eq, step_c_eq, step_b_eq]
  rw [hae, step_b_eq]
  generalize (roundStep (roundStep s0 w0 k0) w1 k1).a = a2
  generalize (roundStep s0 w0 k0).a = a1
  dsimp only [maj]
  bv_decide

theorem hybrid_4round_output_only_exact (s0 : State) (w0 w1 w2 w3 k0 k1 k2 k3 : BitVec 32) :
    let s1 := roundStep s0 w0 k0
    let s2 := roundStep s1 w1 k1
    let s3 := roundStep s2 w2 k2
    let s4 := roundStep s3 w3 k3
    s4.a - s4.e - Sigma0 s4.b - maj s4.b s4.c s4.d + s0.a = 0#32 := by
  dsimp only
  rw [step_b_eq, step_c_eq, step_d_eq, step_ae_elim, step_d_eq, step_c_eq, step_b_eq]
  bv_decide

theorem hybrid_6round_output_only_maj
    (s0 : State) (w0 w1 w2 w3 w4 w5 k0 k1 k2 k3 k4 k5 : BitVec 32) :
    let s1 := roundStep s0 w0 k0
    let s2 := roundStep s1 w1 k1
    let s3 := roundStep s2 w2 k2
    let s4 := roundStep s3 w3 k3
    let s5 := roundStep s4 w4 k4
    let s6 := roundStep s5 w5 k5
    (s6.c - s6.g - Sigma0 s6.d + s0.a) ^^^ s6.d =
    (s6.d ^^^ s2.a) &&& (s6.d ^^^ s1.a) := by
  dsimp only
  have hae : (roundStep (roundStep (roundStep (roundStep (roundStep (roundStep s0 w0 k0) w1 k1) w2 k2) w3 k3) w4 k4) w5 k5).c -
      (roundStep (roundStep (roundStep (roundStep (roundStep (roundStep s0 w0 k0) w1 k1) w2 k2) w3 k3) w4 k4) w5 k5).g -
      Sigma0 (roundStep (roundStep (roundStep (roundStep (roundStep (roundStep s0 w0 k0) w1 k1) w2 k2) w3 k3) w4 k4) w5 k5).d =
      maj (roundStep (roundStep (roundStep s0 w0 k0) w1 k1) w2 k2).a
          (roundStep (roundStep s0 w0 k0) w1 k1).a
          (roundStep s0 w0 k0).a - s0.a := by
    rw [step_c_eq, step_g_eq, step_d_eq, step_b_eq, step_f_eq, step_c_eq, step_b_eq]
    rw [step_ae_elim_maj, step_d_eq, step_c_eq, step_b_eq, step_c_eq, step_b_eq, step_b_eq]
  rw [hae, step_d_eq, step_c_eq, step_b_eq]
  generalize (roundStep (roundStep (roundStep s0 w0 k0) w1 k1) w2 k2).a = a3
  generalize (roundStep (roundStep s0 w0 k0) w1 k1).a = a2
  generalize (roundStep s0 w0 k0).a = a1
  dsimp only [maj]
  bv_decide

theorem hybrid_7round_w0_maj
    (s0 : State) (w0 w1 w2 w3 w4 w5 w6 k0 k1 k2 k3 k4 k5 k6 : BitVec 32) :
    let c_a1 := s0.h + Sigma1 s0.e + ch s0.e s0.f s0.g + k0 + Sigma0 s0.a + maj s0.a s0.b s0.c
    let s1 := roundStep s0 w0 k0
    let s2 := roundStep s1 w1 k1
    let s3 := roundStep s2 w2 k2
    let s4 := roundStep s3 w3 k3
    let s5 := roundStep s4 w4 k4
    let s6 := roundStep s5 w5 k5
    let s7 := roundStep s6 w6 k6
    (s7.c - s7.g - Sigma0 s7.d + w0 + c_a1) ^^^ s7.d =
    (s7.d ^^^ s3.a) &&& (s7.d ^^^ s2.a) := by
  dsimp only
  have hae : (roundStep (roundStep (roundStep (roundStep (roundStep (roundStep (roundStep s0 w0 k0) w1 k1) w2 k2) w3 k3) w4 k4) w5 k5) w6 k6).c -
      (roundStep (roundStep (roundStep (roundStep (roundStep (roundStep (roundStep s0 w0 k0) w1 k1) w2 k2) w3 k3) w4 k4) w5 k5) w6 k6).g -
      Sigma0 (roundStep (roundStep (roundStep (roundStep (roundStep (roundStep (roundStep s0 w0 k0) w1 k1) w2 k2) w3 k3) w4 k4) w5 k5) w6 k6).d =
      maj (roundStep (roundStep (roundStep (roundStep s0 w0 k0) w1 k1) w2 k2) w3 k3).a
          (roundStep (roundStep (roundStep s0 w0 k0) w1 k1) w2 k2).a
          (roundStep (roundStep s0 w0 k0) w1 k1).a - (roundStep s0 w0 k0).a := by
    rw [step_c_eq, step_g_eq, step_d_eq, step_b_eq, step_f_eq, step_c_eq, step_b_eq]
    rw [step_ae_elim_maj, step_d_eq, step_c_eq, step_b_eq, step_c_eq, step_b_eq, step_b_eq]
  have hs1a : (roundStep s0 w0 k0).a =
      w0 + (s0.h + Sigma1 s0.e + ch s0.e s0.f s0.g + k0 + Sigma0 s0.a + maj s0.a s0.b s0.c) := by
    dsimp only [roundStep, t1Of, t2Of]
    generalize Sigma1 s0.e = s1e
    generalize ch s0.e s0.f s0.g = cefg
    generalize Sigma0 s0.a = s0a
    generalize maj s0.a s0.b s0.c = mabc
    bv_decide
  rw [hae, hs1a, step_d_eq, step_c_eq, step_b_eq]
  generalize (roundStep (roundStep (roundStep (roundStep s0 w0 k0) w1 k1) w2 k2) w3 k3).a = a4
  generalize (roundStep (roundStep (roundStep s0 w0 k0) w1 k1) w2 k2).a = a3
  generalize (roundStep (roundStep s0 w0 k0) w1 k1).a = a2
  generalize (s0.h + Sigma1 s0.e + ch s0.e s0.f s0.g + k0 + Sigma0 s0.a + maj s0.a s0.b s0.c) = ca1
  dsimp only [maj]
  bv_decide

theorem rplus_round0_exact_align (s0 : State) (w0 k0 : BitVec 32) (r : Nat) :
    let c_a1 := s0.h + Sigma1 s0.e + ch s0.e s0.f s0.g + k0 + Sigma0 s0.a + maj s0.a s0.b s0.c
    let w0' := rotr (w0 + c_a1) r - c_a1
    (roundStep s0 w0' k0).a = rotr (roundStep s0 w0 k0).a r := by
  dsimp only [roundStep, t1Of, t2Of]
  generalize Sigma1 s0.e = s1e
  generalize ch s0.e s0.f s0.g = cefg
  generalize Sigma0 s0.a = s0a
  generalize maj s0.a s0.b s0.c = mabc
  have hsum : s0.h + s1e + cefg + k0 + w0 + (s0a + mabc) =
      w0 + (s0.h + s1e + cefg + k0 + s0a + mabc) := by ac_rfl
  rw [hsum]
  generalize rotr (w0 + (s0.h + s1e + cefg + k0 + s0a + mabc)) r = rt
  bv_decide

theorem even_add_bit0_flip_invariance (x c : BitVec 32) (hc : (c &&& 1#32) = 0#32) :
    ((x ^^^ 1#32) + c) >>> 1 = (x + c) >>> 1 := by
  bv_decide

/-! ## Axiom Cleanliness Verification -/
#print axioms maj_xor_a_eq_and
#print axioms maj_xor_b_eq_and
#print axioms maj_xor_c_eq_and
#print axioms ch_xor_f_eq_and
#print axioms ch_xor_g_eq_and
#print axioms hybrid_t2_sub_sigma0_xor_a
#print axioms hybrid_t1_sub_xor_f
#print axioms hybrid_t1_sub_xor_g
#print axioms hybrid_w_sched_sub_exact
#print axioms wallen_carry_lsb_zero
#print axioms wallen_carry_step_eq_and
#print axioms wallen_w_sched_2term_step
#print axioms two_adic_feedforward_diff_exact
#print axioms two_adic_low4_residue_hom
#print axioms two_adic_low8_residue_hom
#print axioms two_adic_low16_residue_hom
#print axioms ch_zero_corr_involution
#print axioms maj_zero_corr_involution
#print axioms t1_5term_bit2_zero_corr_involution
#print axioms multiround_7r_last4_w_independence
#print axioms hybrid_3round_output_only_maj
#print axioms hybrid_4round_output_only_exact
#print axioms hybrid_6round_output_only_maj
#print axioms hybrid_7round_w0_maj
#print axioms rplus_round0_exact_align
#print axioms even_add_bit0_flip_invariance

end Sha256SpectralARX
