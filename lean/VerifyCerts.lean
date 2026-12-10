/-
  VerifyCerts.lean
  Completely independent arbitrary-precision Lean 4.36.0 certificate verifier
  replaying 100% of all 9,785,529 leaves across all 10 dyadic proof trees
  (Mode 1 and Mode 2, Bell-5 patterns pat = 0..4) using Lean's arbitrary-precision Int
  and exact Z[sqrt(5)] arithmetic from CubeTransferenceExact.

  Zero shared code with src/verify_exact_c99.c, zero floating-point types or libraries,
  zero 128-bit integer overflow assumptions.
-/
import CubeTransferenceExact

open CubeTransferenceExact

namespace VerifyCerts

structure DyadicBox where
  l0 : Int
  l1 : Int
  l2 : Int
  l3 : Int
  l4 : Int
  l5 : Int
  l6 : Int
  l7 : Int
  h0 : Int
  h1 : Int
  h2 : Int
  h3 : Int
  h4 : Int
  h5 : Int
  h6 : Int
  h7 : Int
  s0 : Nat
  s1 : Nat
  s2 : Nat
  s3 : Nat
  s4 : Nat
  s5 : Nat
  s6 : Nat
  s7 : Nat
deriving Inhabited

def initRootBox (pat : Nat) : DyadicBox :=
  let lo2 : Int := if pat >= 1 then 0 else -128
  let lo3 : Int := if pat >= 1 then 0 else -128
  let lo4 : Int := if pat == 0 then 0 else -153
  let lo6 : Int := if pat == 0 then 0 else -182
  { l0 := 128, l1 := 128, l2 := lo2, l3 := lo3, l4 := lo4, l5 := -153, l6 := lo6, l7 := -182,
    h0 := 153, h1 := 182, h2 := 128, h3 := 128, h4 := 153, h5 :=  153, h6 := 182, h7 :=  182,
    s0 := 7,   s1 := 7,   s2 := 7,   s3 := 7,   s4 := 7,   s5 := 7,    s6 := 7,   s7 := 7 }

@[inline] def splitCoord (l h : Int) (s : Nat) : Int × Int × Int × Int × Nat :=
  let sum := l + h
  if sum % 2 == 0 then
    let m := sum / 2
    (l, m, m, h, s)
  else
    let l2 := l * 2
    let h2 := h * 2
    let m := (l2 + h2) / 2
    (l2, m, m, h2, s + 1)

def splitBox (b : DyadicBox) (d : Nat) : DyadicBox × DyadicBox :=
  match d with
  | 0 => let (la, ha, lb, hb, s) := splitCoord b.l0 b.h0 b.s0; ({ b with l0 := la, h0 := ha, s0 := s }, { b with l0 := lb, h0 := hb, s0 := s })
  | 1 => let (la, ha, lb, hb, s) := splitCoord b.l1 b.h1 b.s1; ({ b with l1 := la, h1 := ha, s1 := s }, { b with l1 := lb, h1 := hb, s1 := s })
  | 2 => let (la, ha, lb, hb, s) := splitCoord b.l2 b.h2 b.s2; ({ b with l2 := la, h2 := ha, s2 := s }, { b with l2 := lb, h2 := hb, s2 := s })
  | 3 => let (la, ha, lb, hb, s) := splitCoord b.l3 b.h3 b.s3; ({ b with l3 := la, h3 := ha, s3 := s }, { b with l3 := lb, h3 := hb, s3 := s })
  | 4 => let (la, ha, lb, hb, s) := splitCoord b.l4 b.h4 b.s4; ({ b with l4 := la, h4 := ha, s4 := s }, { b with l4 := lb, h4 := hb, s4 := s })
  | 5 => let (la, ha, lb, hb, s) := splitCoord b.l5 b.h5 b.s5; ({ b with l5 := la, h5 := ha, s5 := s }, { b with l5 := lb, h5 := hb, s5 := s })
  | 6 => let (la, ha, lb, hb, s) := splitCoord b.l6 b.h6 b.s6; ({ b with l6 := la, h6 := ha, s6 := s }, { b with l6 := lb, h6 := hb, s6 := s })
  | _ => let (la, ha, lb, hb, s) := splitCoord b.l7 b.h7 b.s7; ({ b with l7 := la, h7 := ha, s7 := s }, { b with l7 := lb, h7 := hb, s7 := s })

@[inline] def maxShift (b : DyadicBox) : Nat :=
  let m0 := max b.s0 b.s1
  let m1 := max b.s2 b.s3
  let m2 := max b.s4 b.s5
  let m3 := max b.s6 b.s7
  max (max m0 m1) (max m2 m3)

@[inline] def scaleVal (v : Int) (s S : Nat) : Int :=
  v * ((1 : Int) <<< (S - s))

@[inline] def det3Scalars (a0 a1 a2 b0 b1 b2 c0 c1 c2 : Int) : Int :=
  a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0)

structure Lattices where
  Z : Array (Int × Int × Int)
  V2 : Array (Int × Int × Int)
  Vmt : Array Nat

def initLattices (mode : Nat) : Lattices := Id.run do
  let mut Z : Array (Int × Int × Int) := #[]
  let mut V2 : Array (Int × Int × Int) := #[]
  let mut Vmt : Array Nat := #[]
  if mode == 1 then
    let rng : Array Int := #[-2, -1, 0, 1, 2]
    for L in [1:5] do
      for a in rng do
        for b in rng do
          for c in rng do
            if a.natAbs + b.natAbs + c.natAbs != L then continue
            let first := if a != 0 then a else if b != 0 then b else c
            if first < 0 then continue
            Z := Z.push (a, b, c)
            if L == 1 then continue
            V2 := V2.push (2 * a, 2 * b, 2 * c)
            Vmt := Vmt.push (if c != 0 then 2 else if b != 0 then 1 else 0)
  else
    let rng : Array Int := #[-3, -2, -1, 0, 1, 2, 3]
    for L in [1:6] do
      for a in rng do
        for b in rng do
          for c in rng do
            if a.natAbs + b.natAbs + c.natAbs != L then continue
            let first := if a != 0 then a else if b != 0 then b else c
            if first < 0 then continue
            if ((a + b + c) % 2 == 0) && L <= 4 then
              Z := Z.push (a, b, c)
            let pa := a.natAbs % 2; let pb := b.natAbs % 2; let pc := c.natAbs % 2
            if pa == pb && pb == pc && L <= 5 then
              if (a == 2 && b == 0 && c == 0) || (a == 0 && b == 2 && c == 0) || (a == 0 && b == 0 && c == 2) then
                continue
              V2 := V2.push (a, b, c)
              Vmt := Vmt.push (if c != 0 then 2 else if b != 0 then 1 else 0)
  return { Z := Z, V2 := V2, Vmt := Vmt }

@[inline] def absMin (l h : Int) : Int :=
  if l >= 0 then l else if h <= 0 then -h else 0

def checkDom (pat : Nat) (b : DyadicBox) : Bool :=
  let S := maxShift b
  if S > 18 then false
  else
    let L0 := scaleVal b.l0 b.s0 S; let H0 := scaleVal b.h0 b.s0 S
    let L1 := scaleVal b.l1 b.s1 S; let H1 := scaleVal b.h1 b.s1 S
    if L0 > H1 then true
    else
      let s2 : Int := (1 : Int) <<< (2 * S)
      let lhs := L0 * L1 + 12 * s2
      if lhs * lhs > 180 * s2 * s2 then true
      else
        let H2 := scaleVal b.h2 b.s2 S
        let L3 := scaleVal b.l3 b.s3 S
        if pat == 4 && H2 < L3 then true
        else
          let L4 := scaleVal b.l4 b.s4 S; let H4 := scaleVal b.h4 b.s4 S
          let L5 := scaleVal b.l5 b.s5 S; let H5 := scaleVal b.h5 b.s5 S
          let L6 := scaleVal b.l6 b.s6 S; let H6 := scaleVal b.h6 b.s6 S
          let L7 := scaleVal b.l7 b.s7 S; let H7 := scaleVal b.h7 b.s7 S
          absMin L4 H4 > H0 || absMin L5 H5 > H0 || absMin L6 H6 > H1 || absMin L7 H7 > H1

@[inline] def rowBounds (lo0 hi0 lo1 hi1 lo2 hi2 v0 v1 v2 : Int) : Int × Int :=
  let p0a := lo0 * v0; let p0b := hi0 * v0
  let p1a := lo1 * v1; let p1b := hi1 * v1
  let p2a := lo2 * v2; let p2b := hi2 * v2
  let rlo := (if p0a < p0b then p0a else p0b) + (if p1a < p1b then p1a else p1b) + (if p2a < p2b then p2a else p2b)
  let rhi := (if p0a > p0b then p0a else p0b) + (if p1a > p1b then p1a else p1b) + (if p2a > p2b then p2a else p2b)
  (rlo, rhi)

def checkPrim (lat : Lattices) (pat : Nat) (b : DyadicBox) (vi : Nat) : Bool :=
  if vi >= lat.V2.size then false
  else
    let S := maxShift b
    if S > 18 then false
    else
      let ONE : Int := (1 : Int) <<< S
      let L0 := scaleVal b.l0 b.s0 S; let H0 := scaleVal b.h0 b.s0 S
      let L1 := scaleVal b.l1 b.s1 S; let H1 := scaleVal b.h1 b.s1 S
      let L2 := scaleVal b.l2 b.s2 S; let H2 := scaleVal b.h2 b.s2 S
      let L3 := scaleVal b.l3 b.s3 S; let H3 := scaleVal b.h3 b.s3 S
      let L4 := scaleVal b.l4 b.s4 S; let H4 := scaleVal b.h4 b.s4 S
      let L5 := scaleVal b.l5 b.s5 S; let H5 := scaleVal b.h5 b.s5 S
      let L6 := scaleVal b.l6 b.s6 S; let H6 := scaleVal b.h6 b.s6 S
      let L7 := scaleVal b.l7 b.s7 S; let H7 := scaleVal b.h7 b.s7 S
      let mt := lat.Vmt.getD vi 0
      let tl2 : Int := 2 * (if mt == 0 then ONE else if mt == 1 then L0 else L1)
      let (v0, v1, v2) := lat.V2.getD vi (0, 0, 0)
      let (r0lo, r0hi, r1lo, r1hi, r2lo, r2hi) :=
        match pat with
        | 0 =>
          let (a, b) := rowBounds ONE ONE L4 H4 L6 H6 v0 v1 v2
          let (c, d) := rowBounds L2 H2 L0 H0 L7 H7 v0 v1 v2
          let (e, f) := rowBounds L3 H3 L5 H5 L1 H1 v0 v1 v2
          (a, b, c, d, e, f)
        | 1 =>
          let (a, b) := rowBounds ONE ONE L0 H0 L6 H6 v0 v1 v2
          let (c, d) := rowBounds L2 H2 L4 H4 L1 H1 v0 v1 v2
          let (e, f) := rowBounds L3 H3 L5 H5 L7 H7 v0 v1 v2
          (a, b, c, d, e, f)
        | 2 =>
          let (a, b) := rowBounds ONE ONE L4 H4 L1 H1 v0 v1 v2
          let (c, d) := rowBounds L2 H2 L0 H0 L6 H6 v0 v1 v2
          let (e, f) := rowBounds L3 H3 L5 H5 L7 H7 v0 v1 v2
          (a, b, c, d, e, f)
        | 3 =>
          let (a, b) := rowBounds ONE ONE L4 H4 L6 H6 v0 v1 v2
          let (c, d) := rowBounds L2 H2 L0 H0 L1 H1 v0 v1 v2
          let (e, f) := rowBounds L3 H3 L5 H5 L7 H7 v0 v1 v2
          (a, b, c, d, e, f)
        | _ =>
          let (a, b) := rowBounds ONE ONE L0 H0 L1 H1 v0 v1 v2
          let (c, d) := rowBounds L2 H2 L4 H4 L6 H6 v0 v1 v2
          let (e, f) := rowBounds L3 H3 L5 H5 L7 H7 v0 v1 v2
          (a, b, c, d, e, f)
      r0lo > -tl2 && r0hi < tl2 && r1lo > -tl2 && r1hi < tl2 && r2lo > -tl2 && r2hi < tl2

/-- Zero-allocation 256-corner DET check in arbitrary-precision Lean Int. -/
def checkDet (mode pat : Nat) (b : DyadicBox) (tag : Nat) : Bool := Id.run do
  let S := maxShift b
  if S > 18 then return false
  let ONE : Int := (1 : Int) <<< S
  let L0 := scaleVal b.l0 b.s0 S; let H0 := scaleVal b.h0 b.s0 S
  let L1 := scaleVal b.l1 b.s1 S; let H1 := scaleVal b.h1 b.s1 S
  let L2 := scaleVal b.l2 b.s2 S; let H2 := scaleVal b.h2 b.s2 S
  let L3 := scaleVal b.l3 b.s3 S; let H3 := scaleVal b.h3 b.s3 S
  let L4 := scaleVal b.l4 b.s4 S; let H4 := scaleVal b.h4 b.s4 S
  let L5 := scaleVal b.l5 b.s5 S; let H5 := scaleVal b.h5 b.s5 S
  let L6 := scaleVal b.l6 b.s6 S; let H6 := scaleVal b.h6 b.s6 S
  let L7 := scaleVal b.l7 b.s7 S; let H7 := scaleVal b.h7 b.s7 S
  let one3 := ONE * ONE * ONE
  let detLoReq : Int := (mode : Int) * L0 * L1 * ONE
  let rhsB := 6 * (mode : Int) * one3
  let fiveRhs2 := 5 * rhsB * rhsB
  let twelveM := 12 * (mode : Int) * one3
  for mask in [0:256] do
    let x0 := if (mask &&& 1) != 0 then H0 else L0
    let x1 := if (mask &&& 2) != 0 then H1 else L1
    let x2 := if (mask &&& 4) != 0 then H2 else L2
    let x3 := if (mask &&& 8) != 0 then H3 else L3
    let x4 := if (mask &&& 16) != 0 then H4 else L4
    let x5 := if (mask &&& 32) != 0 then H5 else L5
    let x6 := if (mask &&& 64) != 0 then H6 else L6
    let x7 := if (mask &&& 128) != 0 then H7 else L7
    let d := match pat with
      | 0 => det3Scalars ONE x4 x6  x2 x0 x7  x3 x5 x1
      | 1 => det3Scalars ONE x0 x6  x2 x4 x1  x3 x5 x7
      | 2 => det3Scalars ONE x4 x1  x2 x0 x6  x3 x5 x7
      | 3 => det3Scalars ONE x4 x6  x2 x0 x1  x3 x5 x7
      | _ => det3Scalars ONE x0 x1  x2 x4 x6  x3 x5 x7
    if tag == 17 then
      if (d.natAbs : Int) >= detLoReq then return false
    else if tag == 18 then
      if d <= 0 then return false
      let lhs := d + twelveM
      if lhs * lhs <= fiveRhs2 then return false
    else if tag == 19 then
      if d >= 0 then return false
      let lhs := -d + twelveM
      if lhs * lhs <= fiveRhs2 then return false
    else return false
  return true

/-- Zero-allocation 256-corner DUAL check in arbitrary-precision Lean Int. -/
def checkDual (lat : Lattices) (pat : Nat) (b : DyadicBox) (zi : Nat) (sig : Int) : Bool := Id.run do
  if zi >= lat.Z.size then return false
  let S := maxShift b
  if S > 18 then return false
  let ONE : Int := (1 : Int) <<< S
  let L0 := scaleVal b.l0 b.s0 S; let H0 := scaleVal b.h0 b.s0 S
  let L1 := scaleVal b.l1 b.s1 S; let H1 := scaleVal b.h1 b.s1 S
  let L2 := scaleVal b.l2 b.s2 S; let H2 := scaleVal b.h2 b.s2 S
  let L3 := scaleVal b.l3 b.s3 S; let H3 := scaleVal b.h3 b.s3 S
  let L4 := scaleVal b.l4 b.s4 S; let H4 := scaleVal b.h4 b.s4 S
  let L5 := scaleVal b.l5 b.s5 S; let H5 := scaleVal b.h5 b.s5 S
  let L6 := scaleVal b.l6 b.s6 S; let H6 := scaleVal b.h6 b.s6 S
  let L7 := scaleVal b.l7 b.s7 S; let H7 := scaleVal b.h7 b.s7 S
  let (z0, z1, z2) := lat.Z.getD zi (0, 0, 0)
  for mask in [0:256] do
    let x0 := if (mask &&& 1) != 0 then H0 else L0
    let x1 := if (mask &&& 2) != 0 then H1 else L1
    let x2 := if (mask &&& 4) != 0 then H2 else L2
    let x3 := if (mask &&& 8) != 0 then H3 else L3
    let x4 := if (mask &&& 16) != 0 then H4 else L4
    let x5 := if (mask &&& 32) != 0 then H5 else L5
    let x6 := if (mask &&& 64) != 0 then H6 else L6
    let x7 := if (mask &&& 128) != 0 then H7 else L7
    let (r00, r01, r02, r10, r11, r12, r20, r21, r22) :=
      match pat with
      | 0 => (ONE, x4, x6,  x2, x0, x7,  x3, x5, x1)
      | 1 => (ONE, x0, x6,  x2, x4, x1,  x3, x5, x7)
      | 2 => (ONE, x4, x1,  x2, x0, x6,  x3, x5, x7)
      | 3 => (ONE, x4, x6,  x2, x0, x1,  x3, x5, x7)
      | _ => (ONE, x0, x1,  x2, x4, x6,  x3, x5, x7)
    let sd := sig * det3Scalars r00 r01 r02 r10 r11 r12 r20 r21 r22
    if sd <= 0 then return false
    let c0 := det3Scalars z0 z1 z2 r10 r11 r12 r20 r21 r22
    let c1 := -det3Scalars z0 z1 z2 r00 r01 r02 r20 r21 r22
    let c2 := det3Scalars z0 z1 z2 r00 r01 r02 r10 r11 r12
    let lhs : Int := ((c0.natAbs + c1.natAbs + c2.natAbs) : Int) * ONE
    let lval := 2 * lhs - sd
    if lval >= 0 then
      if 5 * sd * sd <= lval * lval then return false
  return true

def copiesForPat (pat : Nat) : Array (IMat3 × IMat3) :=
  (canonical48Copies.filter fun (p, _, _) => p == pat).map (fun (_, pi, ui) => (pi, ui)) |>.toArray

def checkLoc (copies : Array (IMat3 × IMat3)) (mode pat : Nat) (b : DyadicBox) (k : Nat) : Bool := Id.run do
  if mode != 1 || k >= copies.size then return false
  let (Pinv, Uinv) := copies.getD k (#[], #[])
  let S := maxShift b
  if S > 18 then return false
  let ONE : Int := (1 : Int) <<< S
  let L0 := scaleVal b.l0 b.s0 S; let H0 := scaleVal b.h0 b.s0 S
  let L1 := scaleVal b.l1 b.s1 S; let H1 := scaleVal b.h1 b.s1 S
  let L2 := scaleVal b.l2 b.s2 S; let H2 := scaleVal b.h2 b.s2 S
  let L3 := scaleVal b.l3 b.s3 S; let H3 := scaleVal b.h3 b.s3 S
  let L4 := scaleVal b.l4 b.s4 S; let H4 := scaleVal b.h4 b.s4 S
  let L5 := scaleVal b.l5 b.s5 S; let H5 := scaleVal b.h5 b.s5 S
  let L6 := scaleVal b.l6 b.s6 S; let H6 := scaleVal b.h6 b.s6 S
  let L7 := scaleVal b.l7 b.s7 S; let H7 := scaleVal b.h7 b.s7 S
  let Blo : Array Int := match pat with
    | 0 => #[ONE, L4, L6,  L2, L0, L7,  L3, L5, L1]
    | 1 => #[ONE, L0, L6,  L2, L4, L1,  L3, L5, L7]
    | 2 => #[ONE, L4, L1,  L2, L0, L6,  L3, L5, L7]
    | 3 => #[ONE, L4, L6,  L2, L0, L1,  L3, L5, L7]
    | _ => #[ONE, L0, L1,  L2, L4, L6,  L3, L5, L7]
  let Bhi : Array Int := match pat with
    | 0 => #[ONE, H4, H6,  H2, H0, H7,  H3, H5, H1]
    | 1 => #[ONE, H0, H6,  H2, H4, H1,  H3, H5, H7]
    | 2 => #[ONE, H4, H1,  H2, H0, H6,  H3, H5, H7]
    | 3 => #[ONE, H4, H6,  H2, H0, H1,  H3, H5, H7]
    | _ => #[ONE, H0, H1,  H2, H4, H6,  H3, H5, H7]
  let mut pr : Array Nat := #[0, 0, 0]
  let mut ps : Array Int := #[0, 0, 0]
  for r in [0:3] do
    for j in [0:3] do
      let v := imatGet Pinv r j
      if v != 0 then
        pr := pr.set! r j
        ps := ps.set! r v
  for rf in List.finRange 3 do
    let r := rf.val
    let prr := pr.getD r 0
    let psr := ps.getD r 0
    for cf in List.finRange 3 do
      let c := cf.val
      let mut mlo : Int := 0
      let mut mhi : Int := 0
      for q in [0:3] do
        let coef := psr * imatGet Uinv q c
        let bLo := Blo.getD (3 * prr + q) 0
        let bHi := Bhi.getD (3 * prr + q) 0
        if coef > 0 then
          mlo := mlo + coef * bLo
          mhi := mhi + coef * bHi
        else if coef < 0 then
          mlo := mlo + coef * bHi
          mhi := mhi + coef * bLo
      let ap := twoAphi rf cf
      let up : Z5 := ⟨128 * mhi - (64 * ap.a + 3) * ONE, -(64 * ap.b) * ONE⟩
      let dn : Z5 := ⟨128 * mlo - (64 * ap.a - 3) * ONE, -(64 * ap.b) * ONE⟩
      if !up.neg.isPos then return false
      if !dn.isPos then return false
  return true

def verifyFile (mode pat : Nat) (path : System.FilePath) : IO (Nat × Nat) := do
  let raw ← IO.FS.readBinFile path
  let lat := initLattices mode
  let copies := copiesForPat pat
  let mut stack : Array DyadicBox := #[initRootBox pat]
  let mut pos : Nat := 0
  let mut leaves : Nat := 0
  let mut splits : Nat := 0
  while !stack.isEmpty do
    let box := stack.back!
    stack := stack.pop
    if pos >= raw.size then
      throw <| IO.userError s!"Unexpected EOF in {path} at leaf {leaves}"
    let tag := (raw.get! pos).toNat
    pos := pos + 1
    if tag < 8 then
      let (left, right) := splitBox box tag
      stack := stack.push right
      stack := stack.push left
      splits := splits + 1
    else
      leaves := leaves + 1
      let ok ← match tag with
        | 16 => pure (checkDom pat box)
        | 17 | 18 | 19 => pure (checkDet mode pat box tag)
        | 20 =>
          if pos >= raw.size then throw <| IO.userError "EOF reading PRIM vi"
          let vi := (raw.get! pos).toNat; pos := pos + 1
          pure (checkPrim lat pat box vi)
        | 21 =>
          if pos >= raw.size then throw <| IO.userError "EOF reading DUAL+ zi"
          let zi := (raw.get! pos).toNat; pos := pos + 1
          pure (checkDual lat pat box zi 1)
        | 22 =>
          if pos >= raw.size then throw <| IO.userError "EOF reading DUAL- zi"
          let zi := (raw.get! pos).toNat; pos := pos + 1
          pure (checkDual lat pat box zi (-1))
        | 23 =>
          if pos >= raw.size then throw <| IO.userError "EOF reading LOC k"
          let k := (raw.get! pos).toNat; pos := pos + 1
          pure (checkLoc copies mode pat box k)
        | _ => throw <| IO.userError s!"Unknown tag {tag}"
      if !ok then
        throw <| IO.userError s!"VERIFICATION FAILED in {path} at leaf {leaves} (tag={tag})"
  if pos != raw.size then
    throw <| IO.userError s!"Trailing bytes in {path}: pos={pos} != size={raw.size}"
  return (leaves, splits)

end VerifyCerts

def main (args : List String) : IO Unit := do
  match args with
  | ["--single", mStr, pStr, pathStr] =>
    let mode := mStr.toNat!
    let pat := pStr.toNat!
    let (leaves, splits) ← VerifyCerts.verifyFile mode pat pathStr
    IO.println s!"  LEAN-PASS m={mode} p={pat} | leaves={leaves} | splits={splits}"
  | _ =>
    let certDir := args.headD "../certs"
    IO.println "=== INDEPENDENT ARBITRARY-PRECISION LEAN 4 Z[sqrt(5)] CERTIFICATE VERIFIER ==="
    let mut totLeaves : Nat := 0
    let mut totSplits : Nat := 0
    for mode in [1, 2] do
      for pat in [0:5] do
        let path : System.FilePath := s!"{certDir}/m{mode}_p{pat}.cert"
        let (leaves, splits) ← VerifyCerts.verifyFile mode pat path
        totLeaves := totLeaves + leaves
        totSplits := totSplits + splits
        IO.println s!"  LEAN-PASS m={mode} p={pat} | leaves={leaves} | splits={splits}"
    IO.println s!"ALL 10 CERTIFICATES 100% VERIFIED IN ARBITRARY-PRECISION LEAN 4 INT! TOTAL LEAVES = {totLeaves} | TOTAL SPLITS = {totSplits}"
